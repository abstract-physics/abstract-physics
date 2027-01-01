#!/usr/bin/env python3
"""The contents, the headings, the links and the spacing of the typeset papers agree with one another.

contents   every line of the contents leads to the page that it prints, and the heading found there is the same;
           the contents and the headings of the text are the same list in the same order
bookmarks  every bookmark leads to its heading
lint       chktex, for the warnings listed in LINT
links      a citation [n] leads to the reference [n]; the identifier of a statement leads to that statement
opening    principles, introduction, equations, in this order in every paper; no heading without content
mentions   every chapter, section, appendix and table named in the text exists
spacing    a run-in heading, a proof and a statement have their space; no formulas displayed one under the other as separate
           displays; an identifier stands at the margin as a tag; no table with an empty column head; no table that
           repeats the heading above it; no obsolete font command; a formula that ends a sentence has its full stop

usage: check_pdf_structure.py [paper ...]      prints "check_pdf_structure: N papers, M problems"
"""
import concurrent.futures
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import build_latex

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPERS = ["foundations", "classical-physics", "quantum-physics", "unified-theory", "arithmetic-tensor-geometry"]

LINT = (2, 4, 5, 6, 10, 14, 15, 16, 18, 19, 20, 23, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 42, 43, 45)   # chktex: the warnings that are always defects


def key(s, n=28):
    s = re.sub(r"\\[a-zA-Z]+\*?|[{}$~]", " ", s)
    return re.sub(r"[^0-9A-Za-z]", "", s)[:n]


def known():
    """The identifiers of all numbered statements."""
    return set(i for p in PAPERS for i in re.findall(r"(?m)^\| ((?:IV|III|II|I|ATG)\.\d+\.[A-Z]\d+)", (ROOT / "papers" / p / "claims.md").read_text()))


def apps_order(body):
    a = re.findall(r"\\section\*\{Appendix[~ ]([A-Z])", body) or re.findall(r"\\section\*\{([A-Z])\. ", body)
    return a != sorted(a)


def source(tex):
    out = []
    body = tex[tex.index("\\begin{document}"):]
    heads = re.findall(r"(?m)^\\(?:section\*|paperpart)\{(.*?)\}(?:\\label\{[^}]*\})?$", body)
    for name, pat in (("run-in heading without its space", r"\n\n\\textbf\{"), ("proof or remark without its space", r"\n\n\\emph\{(?!\()(?:[^{}\n]|\{[^{}\n]*\}){1,160}\.\}"),
                      ("displays one after another", r"\\\]\n\n?\\\["), ("identifier inside a formula", r"\\qquad\s*\\text\{\((?:\\sref|[IVATG]+\.\d)"),
                      ("obsolete font command", r"\\(?:rm|bf|it|tt|sl)\b(?!family|series|shape)"), ("empty column head", r"\\toprule\n\s*&|\\toprule\n[^\n]*&\s*&[^\n]*\\\\"),
                      ("$$ in the source", r"\$\$")):
        m = re.findall(pat, body)
        if m:
            out.append("%s: %d" % (name, len(m)))
    head = ""                            # a table does not repeat the heading under which it stands
    for l in body.split("\n"):
        m = re.match(r"\\(?:sub)*section\*\{(?:(?:[A-Z]\.)?[\d.]+\\quad )?(.*?)\}(?:\\label\{[^}]*\})?$", l)
        head = key(m.group(1), 200) if m else head
        c = re.search(r"\\caption(?:of\{table\})?\{(.*?)\.?\}(?:\\\\.*)?$", l)
        if c and key(c.group(1), 200) == head:
            out.append("a table repeats the heading above it: " + c.group(1)[:70])
    for h in heads:
        if re.search(r"(?:^|\. |\\quad )(?:Opening|Closing|Miscellaneous|Overview|General)$", h):
            out.append("a heading without content: " + h)
    top = [h for h in heads][:3]
    if top[:2] != ["Principles of Abstract Physics", "Introduction"] or not re.search("equations|geometry", top[2] if len(top) > 2 else ""):
        out.append("the opening is not in the order principles, introduction, equations: " + " / ".join(top))
    for d in re.findall(r"(?:\\\[|\\begin\{gather\*\})((?:(?!\\\[|\\begin\{gather).)*?)(?:\\\]|\\end\{gather\*\})\n\n+(?=\\?\(?[A-Z]|\\(?:runin|statement|(?:sub)*section)|\\\()", body, re.S):
        if not re.search(r"[.,;:?](?:\s|\\[,;!]|\\\]|\\end\{\w+\*?\}|\}|\)|\\right)*(?:\\tag\*?\{(?:[^{}]|\{[^{}]*\})*\})?\s*$", d):
            out.append("a formula at the end of a sentence without its full stop: ..." + " ".join(d.split())[-60:])
    for spec, cells in re.findall(r"\\begin\{(?:longtable|tabular)\}\{@\{\}(.*?)@\{\}\}\n(.*?)\\end\{(?:longtable|tabular)\}", body, re.S):
        wide = [float(x) for x in re.findall(r"p\{([\d.]+)pt\}", spec)]
        for row in re.split(r"\\\\(?:\*)?", cells.split("\\endlastfoot")[-1]):
            row = re.sub(r"\\(?:addlinespace\[\w+\]|toprule|midrule|bottomrule)|\[3pt\]", "", row)
            for w, c in zip(wide, build_latex.split_cells(row)):
                if "multicolumn" not in c and w < 75 and 10 * build_latex.text_width(c) / w > 12:
                    out.append("a narrow column with a tall cell (%d lines): %s" % (10 * build_latex.text_width(c) / w, " ".join(c.split())[:60]))
    inline = " ".join(re.findall(r"\\\((.*?)\\\)", body, re.S))
    for name, pat in (("large fraction", r"\\dfrac|\\displaystyle"), ("large matrix", r"\\begin\{pmatrix\}")):
        if re.search(pat, inline):
            out.append("a %s inside a line of text: %d" % (name, len(re.findall(pat, inline))))
    for name, pat in (("sign of the end of a proof in the source", "∎"), ("reference by the title of a section that has a number", r"Appendix~A\.\d+ \([A-Z](?!\d)"),
                      ("identifier alone after a formula", r"\\\]\n\((?:\\sref\{)?[IVATG]+\.\d+\.[A-Z]\d+\}?\)"), ("name broken without a sign", r"[a-z]\\allowbreak\{\}[A-Z]"),
                      ("dash at the beginning of a line", r"\n---|(?<!~)--- "), ("letter of an appendix separated", r"Appendix [A-Z]\b"),
                      ("two names joined by a hyphen", r"(?:Cauchy-Schwarz|Hahn-Banach|Euler-Lagrange|Hilbert-Schmidt)"), ("space by hand before an inequality", r"\\[ ;]\s*\\[gl]e(?![a-zA-Z])")):
        m = re.findall(pat, body)
        if m:
            out.append("%s: %d, first %s" % (name, len(m), m[0]))
    if apps_order(body):
        out.append("the appendices are not in alphabetical order")
    # what the text names exists
    numbers = set(re.findall(r"\\(?:sub)*section\*\{((?:[A-Z]\.)?\d+(?:\.\d+)*)\.?\\quad", body))
    apps = set(re.findall(r"\\section\*\{Appendix[~ ]([A-Z])", body))
    for s in set(re.findall(r"(?<![\w.])[Ss]ection~?\s?(\d+\.\d+)(?![\d.]*\d)", body)):
        if s not in numbers:
            out.append("section %s is named and does not exist" % s)
    for s in set(re.findall(r"Appendix~?\s?([A-Z])\.(\d+(?:\.\d+)?)", body)):
        if s[0] in apps and "%s.%s" % s not in numbers:
            out.append("Appendix %s.%s is named and does not exist" % s)
    for s in sorted(set(re.findall(r"(?<![\w.])((?:IV|III|II|I|ATG)\.\d+[ab]?\.[A-Z]\d+)", tex)) - known()):
        out.append("statement %s is named and does not exist" % s)
    cited = {k: n for n, k in enumerate(re.findall(r"\\bibitem\{(\w+)\}", tex))}
    for g in re.findall(r"\\cite\{([\w,]+,[\w,]+)\}", tex):
        if [cited[k] for k in g.split(",")] != sorted(cited[k] for k in g.split(",")):
            out.append("numbers of a citation not in order: " + g)
    tables = len(re.findall(r"\\caption(?:of\{table\})?\{", body))
    for s in set(re.findall(r"Table~(\d+)", body)):
        if int(s) > tables:
            out.append("Table %s is named and does not exist" % s)
    return heads, out


def pdf(name, tool):
    folder = ROOT / "papers" / name / "tex"
    heads, out = source((folder / "main.tex").read_text())
    rows = [l.split("\t") for l in subprocess.run([tool, str(folder / "main.pdf")], capture_output=True, text=True, check=True).stdout.splitlines()]
    toc, links, marks = [], 0, 0
    for r in rows:
        if r[0] == "TOC":
            m = re.match(r"(.*?)[ .]*\s(\d+)\s*$", r[1])
            toc.append(key(m.group(1)))
            if int(m.group(2)) != int(r[2]):
                out.append("contents: '%s' prints page %s and leads to page %s" % (m.group(1)[:50], m.group(2), r[2]))
            if key(m.group(1)) not in key(r[3], 400) and key(re.sub(r"^\d+\. ", "", m.group(1))) not in key(r[3], 400):
                out.append("contents: '%s' leads to '%s'" % (m.group(1)[:50], r[3][:50]))
        elif r[0] == "MARK":
            marks += 1
            if key(r[1], 14) not in key(r[3], 400) and key(re.sub(r"^(?:[A-Z]\.)?[\d.]+ ", "", r[1]), 14) not in key(r[3], 400):
                out.append("bookmark: '%s' leads to '%s' on page %s" % (r[1][:50], r[3][:50], r[2]))
        else:
            links += 1
            a = r[2].strip()
            n, i = re.fullmatch(r"\[?(\d+)[\],]?", a), re.fullmatch(r"\(?((?:IV|III|II|I|ATG)\.\d+\.[A-Z]\d+)[),.;]?", a)
            if n and not r[5].strip().startswith(("Figure", "Table")) and "[%s]" % n.group(1) not in r[4]:
                out.append("page %s: the citation [%s] leads to '%s'" % (r[1], n.group(1), r[4][:40]))
            if i and i.group(1) not in r[4]:
                out.append("page %s: %s leads to '%s'" % (r[1], i.group(1), r[4][:40]))
    lint = subprocess.run(["chktex", "-q", "-n", "all"] + [x for w in LINT for x in ("-w", str(w))] + ["-f", "%n line %l: %m!", "main.tex"], cwd=folder, capture_output=True, text=True).stdout if shutil.which("chktex") else ""
    out += ["chktex " + " ".join(w.split()) for w in lint.split("!") if w.strip()]
    text = [key(h) for h in heads if key(h)]
    for x in [h for h in text if h not in toc]:
        out.append("heading of the text not in the contents: " + x)
    for x in [h for h in toc if h not in text and h not in ("References",)]:
        out.append("line of the contents without a heading in the text: " + x)
    if [h for h in toc if h in text] != [h for h in text if h in toc]:
        out.append("the contents are not in the order of the text")
    if not toc:
        out.append("no contents found")
    return name, "%d lines of contents, %d bookmarks, %d links" % (len(toc), marks, links), out


def main(argv):
    total, names = 0, argv or PAPERS
    with tempfile.TemporaryDirectory() as t:
        subprocess.run(["swiftc", "-O", str(ROOT / "checks" / "pdf_structure.swift"), "-o", t + "/tool"], check=True)
        with concurrent.futures.ThreadPoolExecutor(5) as pool:
            for name, what, problems in pool.map(lambda n: pdf(n, t + "/tool"), names):
                print("%s: %s, %d problems" % (name, what, len(problems)))
                for p in problems[:40]:
                    print("  " + p)
                total += len(problems)
    print("check_pdf_structure: %d papers, %d problems" % (len(names), total))
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
