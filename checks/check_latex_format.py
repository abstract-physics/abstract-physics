#!/usr/bin/env python3
"""Test the format of the generated LaTeX and of the PDF made from it.

    python3 -I checks/check_latex_format.py [--self-test]

Run build_latex.py first. For the article and the supplement of each paper:

page        rules of arXiv (info.arxiv.org/help/policies/format_requirements.html, /help/submit_tex.html,
            /help/prep.html): letter paper, margins of at least one inch, type of 10 to 14 point, single spacing,
            no \\today, no line numbers or watermark, one self-contained source, title and abstract in ASCII,
            abstract of at most 1920 characters
log         no error, no line wider than the page, no undefined or doubled label or citation, no missing
            character, no substituted or bitmap font, no unfinished cross-reference
source      no Markdown left over, no straight double quotation mark, no citation in the form (Name [n]), every
            citation in the list and every entry cited, numbered in the order of citation, figures referred to
pages       measured on the printed page (page_layout.swift): no ink outside the margins, no page half empty, no
            heading as the last line of a page
contents    every chapter of contents.md is a heading and in the list of contents; every numbered statement,
            displayed formula, table row and figure of the chapters is in the LaTeX source

--self-test damages a good source or log in known ways and requires that each damage is found.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import build_latex

ROOT = pathlib.Path(__file__).resolve().parent.parent
IDENT = r"\b(?:IV|III|II|I|ATG)\.\d+[ab]?\.[A-Z]\d+\b"

def page_problems(tex, log):
    out = []
    one = log.replace("\n", "")
    g = re.search(r"GEOM ([\d.]+)pt ([\d.]+)pt ([\d.]+)pt ([\d.]+)pt (-?[\d.]+)pt (-?[\d.]+)pt", one)
    h = re.search(r"GEOH ([\d.]+)pt ([\d.]+)pt", one)
    b = re.search(r"GEOB ([\d.]+)pt ([\d.]+)", log)
    if not (g and h and b):
        out.append("the page was not measured")
    else:
        pw, ph, tw, th, osm, tm = (float(x) / 72.27 for x in g.groups())
        hh, hs = (float(x) / 72.27 for x in h.groups())
        left, top = 1 + osm, 1 + tm + hh + hs
        margins = left, pw - left - tw, top, ph - top - th
        if abs(pw - 8.5) > 0.01 or abs(ph - 11) > 0.01:
            out.append("not letter paper")
        if min(margins) < 0.995:
            out.append("a margin under one inch: %.2f %.2f %.2f %.2f" % margins)
        base, size = map(float, b.groups())
        if not 10 <= size <= 14:
            out.append("type of %s point" % size)
        if base > 1.3 * size:
            out.append("not single spaced: %.1f point for type of %.1f point" % (base, size))
    if re.search(r"\\today|\\linenumbers|\\doublespacing|\\onehalfspacing|draftwatermark|\\marginpar|\\linespread|\\pdfoutput", tex):
        out.append("a command that arXiv does not want")
    if re.search(r"\\(?:input|include|includegraphics|bibliography)\b\s*(?:\[[^\]]*\])?\{", tex):
        out.append("the source needs another file")
    return out


def log_problems(log):
    out = []
    for name, pat in (("error", r"(?m)^! .*"), ("undefined", r"(?i)(?:reference|citation) [^\n]* undefined|undefined references"),
                      ("defined twice", r"multiply[- ]defined"), ("missing character", r"Missing character"),
                      ("substituted font", r"Font shape [^\n]*(?:undefined|not available)|size substitutions"),
                      ("bitmap font", r"\.\d+pk>"), ("unfinished cross-reference", r"Label\(s\) may have changed|Rerun to get"),
                      ("character lost in a bookmark", r"Token not allowed in a PDF string")):
        n = len(re.findall(pat, log))
        if n:
            out.append("%s: %d" % (name, n))
    for w, where in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)([^\n]*)", log):
        if float(w) > 2.5:
            out.append("a line %s point too wide%s" % (w, where))
    for w in re.findall(r"Overfull \\vbox \(([\d.]+)pt too high\)", log):
        if float(w) > 2.5:
            out.append("a page %s point too high" % w)
    return out


def text_only(tex):
    """The text without mathematics, file names, comments and code."""
    t = tex[tex.index("\\begin{document}"):]
    t = re.sub(r"\\\[.*?\\\]|\\\(.*?\\\)|\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}|(?<!\\)\$[^$\n]+\$", " ", t, flags=re.S)
    return re.sub(r"\\url\{[^}]*\}|\\texttt\{(?:[^{}]|\{\}|\\[{}])*\}", " ", t)


def source_problems(tex, article=True):
    out = []
    t = text_only(tex)
    for name, pat in (("Markdown bold", r"\*\*"), ("Markdown link", r"\]\([^)\s]+\.md\)"), ("Markdown code", r"(?<!`)`(?!`)[a-z_]+`"),
                      ("Markdown table", r"\|\s*-{3,}"), ("Markdown heading", r"(?m)^\\?#"), ("straight quotation mark", r'"'),
                      ("HTML comment", r"<!--"), ("internal mark", r"\.unnumbered|\\#toc|toc-\d+ "), ("dollar sign", r"(?<!\\)\$"), ("citation in the form (Name [n])", r"\([A-Z][^()]{1,50}[ ~]\\cite\{\w+\}\)")):
        n = [m for m in re.finditer(pat, t)]
        if n:
            out.append("%s: %d, first at: %s" % (name, len(n), t[max(0, n[0].start() - 30):n[0].end() + 30].replace("\n", " ")))
    if article:
        cited = [k for g in re.findall(r"\\cite\{([\w,]+)\}", tex) for k in g.split(",")]
        items = re.findall(r"\\bibitem\{(\w+)\}", tex)
        for k in sorted(set(cited) - set(items)):
            out.append("cited and not listed: " + k)
        for k in items:
            if k not in cited:
                out.append("listed and not cited: " + k)
        if items != [k for k in dict.fromkeys(cited) if k in items]:
            out.append("the references are not in the order of citation")
        for l in re.findall(r"\\label\{(fig:\w+)\}", tex):
            if "\\ref{%s}" % l not in tex:
                out.append("figure not referred to: " + l)
    for env in set(re.findall(r"\\begin\{(\w+\*?)\}", tex)):
        if tex.count("\\begin{%s}" % env) != tex.count("\\end{%s}" % env):
            out.append("environment %s not closed" % env)
    return out


def squeeze(s):
    s = re.sub(r"\s*\\qquad\s*\\text\{(\((?:[^{}]|\{[^{}]*\})*\))\}\s*$", r"\\tag*{\1}", s)   # as the build writes them
    s = build_latex.tidy_math(s)
    return re.sub(r"\s+", "", s)


def content_problems(paper, tex):
    """What is in the chapters must be in the source."""
    out = []
    files = [f for f in dict.fromkeys(re.findall(r"\]\(([^)/]+\.md)\)", (paper / "contents.md").read_text()))
             if (paper / f).exists() and f not in ("claims.md", "formal_map.md", "references.md", "front_matter.md", "contents.md", "manuscript.md")]
    listed = set(f for f in files) | {"claims.md", "formal_map.md", "references.md", "front_matter.md", "contents.md", "manuscript.md"}
    for f in sorted(p.name for p in paper.glob("*.md")):
        if f not in listed:
            out.append("chapter not in contents.md: " + f)
    front = (paper / "front_matter.md").read_text()
    md = front[front.index("## Abstract"):] + "\n\n" + "\n\n".join((paper / f).read_text() for f in files)
    # an identifier beside a displayed formula is a link in the source
    flat = re.sub(r"\\sref\{([^{}]+)\}", r"\1", squeeze(tex))
    a, b = {}, {}
    # captions and the list of contents repeat identifiers
    once = re.sub(r"\\addcontentsline\{toc\}[^\n]*|(?m:^\\caption(?:of\{table\})?\{.*$)", "", tex)
    once = re.sub(r"\\endfirsthead.*?\\endhead", "", once, flags=re.S)
    for t, d in ((md, a), (once, b)):
        for i in re.findall(IDENT, t):
            d[i] = d.get(i, 0) + 1
    for i in sorted(a):
        if a[i] != b.get(i, 0):
            out.append("%s: %d times in the chapters, %d in the source" % (i, a[i], b.get(i, 0)))
    for f in re.findall(r"\$\$(.+?)\$\$", md, re.S):
        if squeeze(f) not in flat:
            out.append("formula not in the source: " + squeeze(f)[:60])
    for f in re.findall(r"(?<!\$)\$([^$\n]+)\$(?!\$)", md):
        if squeeze(build_latex.inline_math(f)).replace("\\|", "|") not in flat.replace("\\|", "|"):
            out.append("inline formula not in the source: " + f[:60])
    heads = re.findall(r"\\section\*\{(.*)\}\\label\{toc-", tex)
    if len(heads) != len(files) + 1:
        out.append("%d chapters and %d headings" % (len(files) + 1, len(heads)))
    if tex.count("\\addcontentsline{toc}{section}") < len(files) + 1 or "\\tableofcontents" not in tex:
        out.append("the list of contents is not complete")
    rows = cells = 0
    lines = md.split("\n")
    for i, l in enumerate(lines):
        if re.match(r"^\|[-:| ]+\|$", l):
            j = i + 1
            while j < len(lines) and lines[j].startswith("|"):
                rows += 1
                j += 1
            cells += 1
    if tex.count("\\begin{longtable}") + tex.count("\\begin{tabular}") != cells:
        out.append("%d tables in the chapters, %d in the source" % (cells, tex.count("\\begin{longtable}") + tex.count("\\begin{tabular}")))
    got = 0
    for t in re.findall(r"\\endfoot\n(.*?)\\end\{longtable\}", tex, re.S) + re.findall(r"\\midrule\n((?:(?!\\midrule|\\end\{tabular).)*?)\\bottomrule\n\\end\{tabular\}", tex, re.S):
        got += len(re.findall(r"\\\\\*?(?:\\addlinespace\[[37]pt\])?\n", t))
    if got != rows:
        out.append("%d table rows in the chapters, %d in the source" % (rows, got))
    n = len(re.findall(r"<!-- figure: \w+ -->", md))
    if n != tex.count("\\begin{figure}"):
        out.append("%d figures in the chapters, %d in the source" % (n, tex.count("\\begin{figure}")))
    abstract = " ".join(re.search(r"^## Abstract\n\n(.*?)\n\n## ", front, re.S | re.M).group(1).split())
    if len(abstract) > 1920:
        out.append("abstract of %d characters" % len(abstract))
    if any(ord(c) > 127 for c in abstract + front.split("\n")[0]):
        out.append("title or abstract not in ASCII")
    return out


def self_test(paper):
    """Each damage must be found."""
    tex = (paper / "tex" / "main.tex").read_text()
    log = (paper / "tex" / "main.log").read_text(errors="replace")
    first = re.search(r"\\cite\{(\w+)", tex).group(1)
    ident = re.findall(IDENT, tex)[40]
    formula = re.search(r"\\\[(.+?)\\\]", tex, re.S).group(0)
    row = re.search(r"\\endfoot\n(.*?\\\\\\addlinespace\[3pt\]\n)", tex, re.S).group(1)
    geom = re.search(r"GEOB [\d.]+pt", log).group(0)
    cases = [
        ("double spacing", page_problems, (tex, log.replace(geom, "GEOB 27.2pt"))),
        ("small type", page_problems, (tex, re.sub(r"(GEOB [\d.]+pt) [\d.]+", r"\1 9", log))),
        ("narrow margin", page_problems, (tex, re.sub(r"(GEOM [\d.]+pt [\d.]+pt) [\d.]+pt", r"\1 500.0pt", log))),
        ("\\today", page_problems, (tex + "\\today", log)),
        ("another file", page_problems, (tex + "\\input{x}", log)),
        ("wide line", log_problems, (log + "\nOverfull \\hbox (12.0pt too wide) in paragraph at lines 1--2\n",)),
        ("undefined citation", log_problems, (log + "\nLaTeX Warning: Citation `x' on page 1 undefined on input line 3.\n",)),
        ("missing character", log_problems, (log + "\nMissing character: There is no x in font y!\n",)),
        ("reference not cited", source_problems, (tex.replace("\\end{thebibliography}", "\\bibitem{zz} Z.\n\\end{thebibliography}"),)),
        ("citation not listed", source_problems, (tex.replace("\\bibitem{%s}" % first, "\\bibitem{other}"),)),
        ("citation (Name [n])", source_problems, (tex.replace("\\end{document}", "(Klein \\cite{%s})\\end{document}" % first),)),
        ("Markdown left", source_problems, (tex.replace("\\end{document}", "**bold**\\end{document}"),)),
        ("internal mark", source_problems, (tex.replace("\\end{document}", "x \\{\\#toc-4 .unnumbered\\}\\end{document}"),)),
        ("statement lost", content_problems, (paper, tex.replace(ident, "", 1))),
        ("formula lost", content_problems, (paper, tex.replace(formula, "", 1))),
        ("table row lost", content_problems, (paper, tex.replace(row, "", 1))),
        ("chapter lost", content_problems, (paper, tex.replace("\\label{toc-2}", "", 1))),
    ]
    missed = 0
    for name, f, args in cases:
        good = {"page_problems": (tex, log), "log_problems": (log,), "source_problems": (tex,), "content_problems": (paper, tex)}[f.__name__]
        if len(f(*args)) <= len(f(*good)):
            missed += 1
            print("  not found: " + name)
    print("self-test: %d damages, %d not found" % (len(cases), missed))
    return missed


def main(argv):
    papers = sorted(p for p in (ROOT / "papers").iterdir() if (p / "contents.md").exists())
    total = 0
    for paper in papers:
        made = min((paper / "tex" / f).stat().st_mtime for f in ("main.tex", "main.pdf", "supplement.tex", "supplement.pdf"))
        late = [f.name for f in list(paper.glob("*.md")) + list((paper / "figures").glob("*")) if f.name != "manuscript.md" and f.stat().st_mtime > made]
        if late:
            total += 1
            print("%s: older than %s; run build_latex.py" % (paper.name, ", ".join(late)))
        for name in ("main", "supplement"):
            tex = (paper / "tex" / (name + ".tex")).read_text()
            log = (paper / "tex" / (name + ".log")).read_text(errors="replace")
            out = page_problems(tex, log) + log_problems(log) + source_problems(tex, name == "main")
            if name == "main":
                out += content_problems(paper, tex)
            total += len(out)
            print("%s %s: %d problems" % (paper.name, name, len(out)))
            for o in out[:25]:
                print("  " + o)
    if shutil.which("swiftc"):          # the printed pages (macOS only)
        with tempfile.TemporaryDirectory() as t:
            subprocess.run(["swiftc", "-O", str(ROOT / "checks" / "page_layout.swift"), "-o", t + "/page_layout"], check=True)
            runs = [(p, subprocess.Popen([t + "/page_layout", str(p)], stdout=subprocess.PIPE, text=True))
                    for paper in papers for p in ((paper / "tex" / "main.pdf"), (paper / "tex" / "supplement.pdf"))]
            for p, r in runs:
                lines = [l for l in r.communicate()[0].split("\n") if l.startswith("  page")]
                total += len(lines)
                if lines:
                    print("%s %s\n%s" % (p.parent.parent.name, p.name, "\n".join(lines)))
    else:
        print("the printed pages were not measured (no swiftc)")
    print("check_latex_format: %d documents, %d problems" % (2 * len(papers), total))
    if "--self-test" in argv:
        total += self_test(papers[0])
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
