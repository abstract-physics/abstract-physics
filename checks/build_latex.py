#!/usr/bin/env python3
"""Typeset each paper with LaTeX (class article, 11 point, letter paper, margins of one inch, single spacing).

    python3 -I checks/build_latex.py [paper-folder ...] [--no-pdf]

For each paper of `papers/` the chapters are taken in the order of `contents.md` and converted with pandoc to
LaTeX: `papers/<paper>/tex/main.tex` (the article) and `supplement.tex` (the table of statements and the map of
formal statements, as supplemental material).  Citations by author and year become numbered citations, tables
get numbered captions, figures are taken from `papers/<paper>/figures/`.  Then `latexmk` makes the PDF files.
The widths of the columns of a table are computed from its cells.  Needs pandoc and a TeX distribution with
the packages of PREAMBLE; nothing is downloaded.
"""
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
_released = re.search(r'date-released: "(\d{4})-(\d\d)-(\d\d)"', (HERE / "CITATION.cff").read_text())   # the date of the title pages
DATE = "%s %d, %s" % ("January February March April May June July August September October November December".split()[int(_released.group(2)) - 1],
                      int(_released.group(3)), _released.group(1))
_address = re.search(r'^repository-code: "([^"]+)"', (HERE / "CITATION.cff").read_text(), re.M)   # named once the repository has an address
REPOSITORY = ":\\\\ \\url{%s}" % _address.group(1) if _address else ""
PANDOC = shutil.which("pandoc") or str(pathlib.Path.home() / ".local/bin/pandoc")
COMPANIONS = {"I": ("foundations", "Abstract Physics I: Foundations"),
              "II": ("classical-physics", "Abstract Physics II: Classical Physics"),
              "III": ("quantum-physics", "Abstract Physics III: Quantum Physics"),
              "IV": ("unified-theory", "Abstract Physics IV: Shared Structures and Correspondences")}
SKIP = {"claims.md", "formal_map.md", "references.md", "front_matter.md", "contents.md", "manuscript.md"}

PREAMBLE = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,bm,mathrsfs}
\usepackage{microtype}
\usepackage{array,booktabs,longtable}
\usepackage{enumitem}
\usepackage[font=small,labelfont=bf,labelsep=period,hypcap=false]{caption}
\captionsetup[table]{position=top,skip=6pt}
\usepackage{needspace,xurl}
\usepackage{pgfplots}
\pgfplotsset{compat=1.18}
\usetikzlibrary{positioning}
\usepackage[colorlinks=true,allcolors=blue,linktoc=page,bookmarksdepth=3]{hyperref}
\DeclareUnicodeCharacter{220E}{\ensuremath{\square}}
\DeclareUnicodeCharacter{2192}{\ensuremath{\to}}
\DeclareUnicodeCharacter{2081}{\ensuremath{{}_1}}
\DeclareUnicodeCharacter{2082}{\ensuremath{{}_2}}
\newcommand{\proofend}{{\unskip\nobreak\hfil\penalty50\hskip1em\null\nobreak\hfil$\square$\parfillskip=0pt\finalhyphendemerits=0\par}\addvspace{6pt plus 2pt minus 1pt}}
\setlist{topsep=4pt plus 1pt,itemsep=2pt plus 1pt,parsep=0pt}
\makeatletter\AtBeginDocument{\typeout{GEOM \the\paperwidth\space\the\paperheight\space\the\textwidth\space\the\textheight\space\the\oddsidemargin\space\the\topmargin}\typeout{GEOH \the\headheight\space\the\headsep}\typeout{GEOB \the\baselineskip\space\f@size}}\makeatother
\providecommand{\tightlist}{}
\providecommand{\pandocbounded}[1]{#1}
\makeatletter
\newcommand{\leadspace}[1]{\par\if@nobreak\else\addvspace{#1}\fi\noindent}  % no second space under a heading
\makeatother
\newcommand{\statement}{\leadspace{9pt plus 2pt minus 1pt}}
\newcommand{\runin}{\leadspace{6pt plus 2pt minus 1pt}}
\newcommand{\sdef}[1]{\leavevmode\raisebox{1.6ex}[0pt][0pt]{\hypertarget{#1}{}}#1}
\newcommand{\sref}[1]{\hyperlink{#1}{\textcolor{black}{#1}}}
\newcommand{\contentsgap}{\par\addvspace{6pt}}
\makeatletter
\newcommand{\paperpart}[1]{\par\Needspace{17\baselineskip}\addvspace{26pt plus 6pt}{\centering\phantomsection\normalfont\LARGE\bfseries #1\par}\addcontentsline{toc}{paperpart}{#1}\nobreak\vspace{14pt}\@nobreaktrue}
\newcommand*{\l@paperpart}[2]{\par\addvspace{6pt}{\noindent\bfseries #1\nobreak\hfill\nobreak\hb@xt@\@pnumwidth{\hss #2}\par}\nobreak}
\newcommand{\toclevel@paperpart}{1}
\makeatother
\let\plaintexttt\texttt
\renewcommand{\texttt}[1]{{\upshape\plaintexttt{#1}}}
\setcounter{tocdepth}{1}
\makeatletter
\renewcommand\section{\@startsection{section}{1}{\z@}{-3.5ex \@plus -1ex \@minus -.2ex}{2.3ex \@plus.2ex}{\normalfont\Large\bfseries\raggedright\hyphenpenalty=10000 }}
\renewcommand\subsection{\@startsection{subsection}{2}{\z@}{-3.25ex\@plus -1ex \@minus -.2ex}{1.5ex \@plus .2ex}{\normalfont\large\bfseries\raggedright\hyphenpenalty=10000 }}
\renewcommand\subsubsection{\@startsection{subsubsection}{3}{\z@}{-3.25ex\@plus -1ex \@minus -.2ex}{1.5ex \@plus .2ex}{\normalfont\normalsize\bfseries\raggedright\hyphenpenalty=10000 }}
\renewcommand*{\l@section}{\@dottedtocline{1}{0pt}{0pt}}
\@beginparpenalty=10000
\makeatother
\AtBeginDocument{\setlength{\abovedisplayskip}{9pt plus 2pt minus 3pt}\setlength{\belowdisplayskip}{9pt plus 2pt minus 3pt}%
  \setlength{\abovedisplayshortskip}{7pt plus 2pt minus 2pt}\setlength{\belowdisplayshortskip}{9pt plus 2pt minus 3pt}}  % the same space above and below a formula
\AtBeginDocument{\setlength{\LTcapwidth}{\textwidth}\setlength{\LTpre}{10pt plus 2pt minus 2pt}\setlength{\LTpost}{10pt plus 2pt minus 2pt}}
\hyphenation{Appendix Appendices}\AtBeginDocument{\lineskiplimit=1.5pt\lineskip=1.5pt}
\newcommand{\formalnote}[1]{{\par\nobreak\vskip 2pt\small\raggedright\noindent #1\par}\addvspace{5pt plus 1pt minus 1pt}}   % the note on the formal proof: a paragraph of its own, in small type
\setlength{\emergencystretch}{3em}
\clubpenalty=10000 \widowpenalty=10000 \displaywidowpenalty=10000 \postdisplaypenalty=2000   % a formula stays with the line that explains it
\frenchspacing   % one space after a full stop, as after an abbreviation
\let\origunderscore\_
\renewcommand{\_}{\origunderscore\allowbreak}
"""


def pandoc(md, extra=()):
    r = subprocess.run([PANDOC, "-f", "markdown-auto_identifiers-fancy_lists+raw_tex+tex_math_dollars+pipe_tables+table_captions",
                        "-t", "latex", "--wrap=preserve"] + list(extra), input=md, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(r.stderr)
    return r.stdout


def text_width(t):
    """Estimated width of a piece of LaTeX text, in em."""
    t = re.sub(r"\\cite\{[^}]*\}", "[00]", t).replace("~", " ")          # a citation is printed as a number
    t = re.sub(r"\\(?:begin|end)\{\w+\}", "", t)
    t = re.sub(r"\\(?:allowbreak|strut)(?:\{\})?", "", t)
    t = re.sub(r"\\(?:mathbf|mathcal|mathrm|mathsf|mathfrak|text|texttt|textbf|emph|bar|hat|dot|ddot|tilde|vec|bm|left|right|big|Big|bigl|bigr|displaystyle|,|;|!|\(|\))(?![A-Za-z])", "", t)
    t = re.sub(r"\\d?frac", "", t)
    t = re.sub(r"\\_", "_", t)
    t = re.sub(r"\\[A-Za-z]+|\\.", "M", t)
    w = 0.0
    for c in t:
        w += 0 if c in "{}^$" else 0.33 if c in " iljtfrI.,;:'()[]|!" else 0.85 if c in "mwMW" else 0.72 if c.isupper() else 0.52
    return w


def least_width(cell):
    """Width of the longest piece of a cell that cannot be broken, in em."""
    cell = re.sub(r"~?\\cite\{[^}]*\}", " [00]", cell)
    maths = re.findall(r"\\\((.*?)\\\)", cell)
    tied = ["Appendix A.0.0"] if re.search(r"Appendix[ ~][A-Z]\.\d", cell) else []      # its number has three parts after the numbering of the sections
    rest = re.sub(r"\\\(.*?\\\)", " ", cell)
    names = re.findall(r"\\texttt\{((?:[^{}]|\\_)*)\}", rest)
    rest = re.sub(r"\\texttt\{((?:[^{}]|\\_)*)\}", " ", rest)
    pieces = [text_width(x) for x in re.split(r"[\s\-–—]+", rest)]
    for n in names:
        for x in re.split(r"(?<=\\_)|\s+|(?<=\.)" + ("" if "\\_" in n else r"|(?<=[a-z])(?=[A-Z][a-z])"), n):
            pieces.append(0.525 * len(x.replace("\\_", "_")))
    for m, unit in re.findall(r"\\\((.*?)\\\)(?:[~ ](k?Hz|[MG]Hz|[kM]?eV|[nµ]?m|K|T|Pa|J|W)\b)?", cell):
        if unit:
            pieces.append(min(18, text_width(re.split(r"(?<=[=+<>])", m)[-1] + " " + unit) + 0.8))
    for m in maths:
        for x in re.split(r"(?<=[=+<>])|(?=\\(?:le|ge|ne|in|to|mapsto|subseteq|doteq|approx|(?:cdot|times)(?!\s*10\^)|pm|mp)\b)", m):
            pieces.append(min(16, text_width(x)))
    return max(pieces + [text_width(x) for x in tied] + [1.0]) + 0.4


def column_widths(rows, avail, heads=0):
    """Widths in em that keep the table low: start from the least widths, then exchange width between columns."""
    n = len(rows[0])
    low = [max(least_width(r[j]) * (1.14 if i < heads else 1) for i, r in enumerate(rows)) for j in range(n)]      # the heads are bold
    full = [[text_width(r[j]) for j in range(n)] for r in rows]
    natural = [max(r[j] for r in full) + 0.8 for j in range(n)]
    natural = [max(a, b) for a, b in zip(natural, low)]
    if sum(natural) <= avail:
        return natural
    if sum(low) > avail:
        return [x * avail / sum(low) for x in low]

    def cost(w):
        # the height of every row, smoothed: a narrow column with one long cell is seen also where another column is as high
        high = [max(1.12 * r[j] / w[j] + 0.45 for j in range(n)) for r in full]
        return sum(0.15 * max(0.0, h - 5) ** 2 for h in high) + sum(sum((max(1.0, 1.12 * r[j] / w[j] + 0.45) if r[j] > w[j] else 1.0) ** 5 for j in range(n)) ** 0.2 for r in full)
    extra = avail - sum(low)
    share = [max(0.0, a - b) for a, b in zip(natural, low)]
    w = [a + extra * x / sum(share) for a, x in zip(low, share)]
    best = cost(w)
    for step in (4.0, 2.0, 1.0, 0.5):
        moved = True
        while moved:
            moved = False
            for i in range(n):
                for j in range(n):
                    if i != j and w[i] - step >= low[i] and w[j] + step <= natural[j] + step:
                        v = list(w)
                        v[i] -= step
                        v[j] += step
                        c = cost(v)
                        if c < best - 1e-6:
                            w, best, moved = v, c, True
    return w


def fix_tables(tex, small="\\small", size=10.0, line=468.0):
    """Every table with columns of a width computed from its cells, the head repeated on each page."""
    def table(m):
        body = m.group(2)
        cap = re.search(r"\\caption\{(.*)\}\\tabularnewline", body)
        body = re.sub(r"\\caption\{.*\}\\tabularnewline", "", body)
        body = re.sub(r"\\(?:toprule|midrule|bottomrule)?\\noalign\{\}|\\(?:toprule|midrule|bottomrule)", "", body)
        first = re.split(r"\\endfirsthead|\\endhead", body)[0]
        rest = body[body.index("\\endlastfoot") + len("\\endlastfoot"):] if "\\endlastfoot" in body else re.split(r"\\endhead", body)[-1]
        def rows_of(t):
            out, buf = [], []
            for l in t.split("\n"):
                if not l.strip() and not buf:
                    continue
                buf.append(l.strip())
                if l.rstrip().endswith("\\\\"):
                    row = " ".join(buf)[:-2]
                    row = re.sub(r"\\begin\{minipage\}\[[bt]\]\{\\linewidth\}\\raggedright", "", row).replace("\\end{minipage}", "").replace("\\strut", "")
                    out.append(split_cells(row))
                    buf = []
            if buf:
                raise SystemExit("a table row was not read: " + " ".join(buf)[:100])
            return out
        head, rows = rows_of(first), rows_of(rest)
        n = max(len(r) for r in head + rows)
        head, rows = [[r + [""] * (n - len(r)) for r in x] for x in (head, rows)]
        below = None
        if n >= 7 and head and head[0][-1] == "Evidence":          # a table of many columns: the evidence stands below each row, over the whole width
            below = [r[-1] for r in rows]
            head, rows, n = [r[:-1] for r in head], [r[:-1] for r in rows], n - 1
        font, pt, sep = (small, size, 12.0) if n < 6 else ("\\footnotesize", min(size, 9.0), 9.0)
        avail = (line - sep * (n - 1)) / pt
        w = column_widths(head + rows, avail, len(head))
        lines = sum(max(int(1.1 * text_width(c) / x) + 1 for c, x in zip(r, w)) for r in rows)
        need = min(lines, 4) + 4
        spec = "".join(">{\\raggedright\\arraybackslash}p{%.1fpt}" % (x * pt) for x in w)
        h = " & ".join("\\textbf{\\boldmath %s}" % (c[:1].upper() + c[1:]) if c else "" for c in head[0]) + " \\\\\n" if head else ""
        if lines <= 5:
            tab = ["\\Needspace{%d\\baselineskip}" % (lines + 4), "\\par\\addvspace{10pt plus 2pt minus 2pt}\\noindent\\begin{minipage}{\\linewidth}\\centering%s\\setlength{\\tabcolsep}{%.1fpt}" % (font, sep / 2)]
            if cap:
                tab.append("\\captionof{table}{%s}" % cap.group(1))
            tab += ["\\begin{tabular}{@{}%s@{}}" % spec, "\\toprule", h + "\\midrule"]
            tab += [" & ".join(r) + (" \\\\\\addlinespace[3pt]" if i + 1 < len(rows) else " \\\\") for i, r in enumerate(rows)]
            return "\n".join(tab + ["\\bottomrule", "\\end{tabular}\\end{minipage}\\par\\addvspace{10pt plus 2pt minus 2pt}"])
        out = ["\\Needspace{%d\\baselineskip}" % need, "{%s\\setlength{\\tabcolsep}{%.1fpt}" % (font, sep / 2),
               "\\begin{longtable}{@{}%s@{}}" % spec]
        if cap:
            out.append("\\caption{%s}\\\\" % cap.group(1))
        out += ["\\toprule", h + "\\midrule", "\\endfirsthead"] + (["\\multicolumn{%d}{@{}l@{}}{\\small\\textbf{Table~\\thetable} (continued)}\\\\\\addlinespace[3pt]" % n] if cap else []) + ["\\toprule", h + "\\midrule", "\\endhead", "\\bottomrule", "\\endfoot", "\\bottomrule", "\\endlastfoot"]
        if below is not None:
            rows = [r[:-1] + [r[-1] + " \\\\*\\addlinespace[1pt]\n\\multicolumn{%d}{@{}p{\\dimexpr\\linewidth\\relax}@{}}{\\raggedright\\emph{Evidence:} %s}" % (n, e)] for r, e in zip(rows, below)]
        # the last row does not stand alone on a page: no break before it
        gap = 7 if below else 3
        out += [" & ".join(r) + (" \\\\\\addlinespace[%dpt]" % gap if i + 2 < len(rows) else " \\\\*\\addlinespace[%dpt]" % gap if i + 1 < len(rows) else " \\\\") for i, r in enumerate(rows)]
        out += ["\\end{longtable}}"]
        return "\n".join(out)
    return re.sub(r"\\begin\{longtable\}\[\]\{@\{\}(.*?)@\{\}\}(.*?)\\end\{longtable\}", table, tex, flags=re.S)


def split_tall_row(line, most=520):
    """A row of the table of statements cannot be broken over two pages; one with a very long cell is given as two rows."""
    if not line.startswith("| ") or line.startswith("| Identifier") or line.startswith("|---"):
        return [line]
    c = line.strip().strip("|").split(" | ")
    if len(c) != 5 or max(len(c[3]), len(c[4])) <= most:
        return [line]

    def halves(s):
        if len(s) <= most // 2:
            return s, ""
        cuts = [m.end() for m in re.finditer(r"`, |; |, ", s) if s[:m.end()].count("`") % 2 == 0 and s[:m.end()].count("$") % 2 == 0]
        if not cuts:
            return s, ""
        # best at a semicolon outside parentheses, then at any place outside parentheses
        level = [k for k in cuts if s[:k].count("(") == s[:k].count(")") and 0.35 * len(s) < k < 0.65 * len(s)]
        cuts = [k for k in level if s[:k].endswith("; ")] or level or cuts
        k = min(cuts, key=lambda i: abs(i - len(s) / 2))
        return s[:k].rstrip(), s[k:].lstrip()
    (e1, e2), (s1, s2) = halves(c[3]), halves(c[4])
    first = "| " + " | ".join([c[0].strip(), c[1], c[2], e1, s1]) + " |"
    second = "| " + " | ".join([c[0].strip().replace(" (continued)", "") + " (continued)", "", "", e2, s2]) + " |"
    if not (e2 or s2):
        return [line]
    return split_tall_row(first, most) + split_tall_row(second, most)


def tidy_math(s):
    """One way of writing a formula: applied by the build, and by the check to the formulas of the chapters."""
    s = re.sub(r"\{\\rm\s+([^{}]*)\}", r"{\\mathrm{\1}}", s)
    s = re.sub(r"\\[ ;]\s*(?=\\[gl]e(?![a-zA-Z]))", "", s)                     # no space by hand around an inequality
    s = re.sub(r"(\\[gl]e)\\[ ;]", r"\1 ", s)
    s = re.sub(r"\\cdot\s*(?=10\^)", r"\\times", s)
    return re.sub(r"\\times\s*(?=10\^)", r"\\times\\nobreak ", s)


def inline_math(s):
    """A formula in the text does not open the lines."""
    s = tidy_math(s).replace("\\dfrac", "\\tfrac").replace("\\displaystyle", "")
    return s.replace("\\begin{pmatrix}", "\\bigl(\\begin{smallmatrix}").replace("\\end{pmatrix}", "\\end{smallmatrix}\\bigr)")


BRACED = r"(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*"
IDENTS = r"(?:\\sref\{[IVATG]+\.\d+\.[A-Z]\d+\}|[IVATG]+\.\d+\.[A-Z]\d+)"


def typography(tex):
    """The last pass over the article."""
    at = tex.index("\\begin{document}")
    pre, t = tex[:at], tex[at:]
    # the identifier that follows a displayed formula stands beside it
    t = re.sub(r"\\\[((?:(?!\\\]|\\tag).)*?)\s*\\\]\n(\(%s(?:, %s)*\))([.,;:]?)[ \n]+" % (IDENTS, IDENTS),
               lambda m: "\\[%s%s\\tag*{%s}\\]\n" % (m.group(1), " " + m.group(3) if m.group(3) and not re.search(r"[.,;:]\s*(?:\\end\{aligned\})?$", m.group(1)) else "", m.group(2)), t, flags=re.S)
    # mathematics
    t = re.sub(r"\\\[.*?\\\]|\\begin\{gather\*\}.*?\\end\{gather\*\}", lambda m: tidy_math(m.group(0)), t, flags=re.S)
    t = re.sub(r"\\\(.*?\\\)", lambda m: inline_math(m.group(0)), t, flags=re.S)
    # the note on the formal proof: after the proof, in a paragraph of its own
    def split_note(m):                                                          # "(Proof: Appendix M.8. Formal: ...)" is two notes
        c = m.group(1)
        i = c.find(". Formal")
        return m.group(0) if c.startswith("Formal") or i < 0 else "\\emph{(%s.)} \\emph{(%s)}" % (c[:i], c[i + 2:])
    t = re.sub(r"\\emph\{\((%s)\)\}" % BRACED, split_note, t)
    t = re.sub(r"\n\n\{\\raggedright\\hspace\*\{1\.5em\}(\\emph\{\(Formal%s\})\\par\}" % BRACED, r"\n\n\\formalnote{\1}", t)
    t = re.sub(r"(?<=\S)[ \n](\\emph\{\(Formal%s\})(\\proofend)?(?=\n\n)" % BRACED, lambda m: (m.group(2) or "") + "\n\n\\formalnote{%s}" % m.group(1), t)
    # the note stands after the proof in every paper
    t = re.sub(r"(\\formalnote\{[^\n]*\}\n\n)(\\runin\s*\\emph\{Proof(?:(?!\\statement|\\(?:sub)*section\*|\\formalnote|\\paperpart).)*?\\proofend[^\n]*\n)", r"\2\n\1", t, flags=re.S)
    # the third level of Appendix A is numbered, and a reference gives the number
    title = lambda s: re.sub(r"[^0-9A-Za-z]", "", re.sub(r"\\[a-zA-Z]+\*?", "", s))
    out, cur, k, number = [], None, 0, {}
    for l in t.split("\n"):
        m = re.match(r"\\(section|subsection|subsubsection)\*\{(.*)\}(\\label\{[^}]*\})?$", l)
        if m and m.group(1) != "subsubsection":
            n = re.match(r"(A\.\d+)\\quad", m.group(2))
            cur, k = (n.group(1) if n else None), 0
        elif m and cur:
            k += 1
            number[cur, title(m.group(2))] = "%s.%d" % (cur, k)
            l = "\\subsubsection*{%s.%d\\quad %s}" % (cur, k, m.group(2))
        elif cur and l.startswith("\\addcontentsline{toc}{subsubsection}{"):
            l = l.replace("{subsubsection}{", "{subsubsection}{%s.%d " % (cur, k), 1)
        out.append(l)
    t = "\n".join(out)
    t = re.sub(r"Appendix~(A\.\d+) \(((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)(?! of Paper)",
               lambda m: "Appendix~" + number[m.group(1), title(m.group(2))] if (m.group(1), title(m.group(2))) in number else m.group(0), t)
    # a heading followed by a formula keeps the line that explains it
    t = re.sub(r"((?:\\(?:sub)*section\*\{[^\n]*\n(?:\\addcontentsline[^\n]*\n)?\n*)+)(?=\\\[|\\begin\{gather)", r"\\Needspace{12\\baselineskip}\n\1", t)
    t = re.sub(r" --- ", "~--- ", t)
    t = re.sub(r"[ \n]*∎", r"~\\(\\square\\)", t)                              # inside an item of a list
    t = re.sub(r"(?m)^(  )(?=(?:\\texttt\{(?:[^{}]|\{\})*\}[:;,. ]*){4,}$)", r"\1\\raggedright ", t)      # a list of names of modules
    t = re.sub(r"(?<=[\d)]) (?=(?:Hz|eV|keV|MeV|K|W|J|T|Wb|kg|cm|nm|mm|km)\b)", "~", t)
    return pre + t


def citations(tex):
    """'(Name [n])' made by the replacement of author and year becomes 'Name [n]' where the name is part of the sentence, '[n]' where it is not."""
    words = {"of", "in", "to", "by", "and", "after", "from", "see", "is", "also", "for", "example", "with"}
    pat = re.compile(r"\((?P<name>[^()\n\\]{2,60}?)(?P<sp>[ ~])\\cite\{(?P<key>\w+)\}\)")
    out, pos, last, mode = [], 0, -9, None
    for m in pat.finditer(tex):
        before = tex[max(0, m.start() - 60):m.start()]
        chained = m.start() - last <= 2 and tex[last:m.start()].strip() == ","
        word = re.search(r"([A-Za-z]+)[ \n~]$", before)
        inside = before.rfind("(") > before.rfind(")") and before[before.rfind("(") - 1:before.rfind("(")] != "\\"
        if chained:
            pass
        elif (m.group("key") == "Schrdinger1930" or inside or (word and word.group(1).lower() in words) or re.search(r"[.}:;][ \n]$", before)
              ):   # after a colon or a semicolon the name begins a clause
            mode = "text"
        else:
            mode = "number"
        gap = tex[pos:m.start()]
        if mode == "text":
            out += [gap, "%s~\\cite{%s}" % (m.group("name"), m.group("key"))]
        else:
            out += [re.sub(r",?[ \n]$", "", gap), ("~\\cite{%s}" if not chained else "\\cite{%s}") % m.group("key")]
        pos = last = m.end()
    out.append(tex[pos:])
    tex = "".join(out)
    while re.search(r"\\cite\{([\w,]+)\}\\cite\{([\w,]+)\}", tex):
        tex = re.sub(r"\\cite\{([\w,]+)\}\\cite\{([\w,]+)\}", r"\\cite{\1,\2}", tex)
    return tex


def paragraphs(tex):
    """A displayed formula belongs to the sentence around it; a numbered statement starts with a small space."""
    tex = re.sub(r"(?m)^((?!\\(?:sub)*section|\\begin|\\end|\\item|\\\]|\\statement)[^\n%][^\n]*)\n\n(?=\\\[)", r"\1\n", tex)
    tex = re.sub(r"\\\]\n\n(?=\(?[a-z]|\((?:I|II|III|IV|ATG)\.\d)", "\\\\]\n", tex)
    ident = r"(?:I|II|III|IV|ATG)\.\d+[ab]?\.[A-Z]\d+"
    tex = re.sub(r"\n\n(?=\\textbf\{(?:%s[ .]|(?:[^{}\n]|\{[^{}\n]*\})*\(%s))" % (ident, ident), "\n\n\\\\statement\n", tex)
    # a heading, or a short line, stays with the table that follows it
    head = r"\\(?:sub)*section\*\{[^\n]*\n(?:\\addcontentsline[^\n]*\n)?\n?"
    lead = r"(?:\\statement\n)?(?:\\textbf\{[^\n]{0,200}|[^\n\\][^\n]{0,300})\n\n"
    tex = re.sub(r"((?:%s)+(?:%s)?|(?:\\statement\n)?\\textbf\{[^\n]{0,200}\n\n)\\Needspace\{(\d+)\\baselineskip\}\n" % (head, lead),
                 lambda m: "\\Needspace{%d\\baselineskip}\n" % (int(m.group(2)) + 3 * m.group(1).count("section*") + 2) + m.group(1), tex)
    # mathematics in a heading, as plain letters in the bookmarks
    tex = re.sub(r"(?m)^(\\addcontentsline[^\n]*?)\\\((\w)\\\)", r"\1\\texorpdfstring{\\(\2\\)}{\2}", tex)
    # a paragraph of formal names is set ragged; a number stays with its word
    tex = re.sub(r"\n\n(\\emph\{\(Formal(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})(?=\n\n)", r"\n\n{\\raggedright\\hspace*{1.5em}\1\\par}", tex)
    tex = re.sub(r"\b([Cc]hapters?|[Ss]ections?|Papers?|Appendix|Theorem|Table|Figure|statements?|items?) (?=(?:\d|I|V|[A-Z]\b))", r"\1~", tex)
    # the end of a proof: the open square at the right margin, after the note on the formal proof if there is one
    tex = re.sub(r"[ \n]*∎ (\\emph\{\((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})(?=\n\n)", r" \1\\proofend", tex)
    tex = re.sub(r"[ \n]*∎(?=\n\n)", r"\\proofend", tex)
    # a paragraph that begins with a heading of its own in bold type, a proof or a remark: a small space before it and no indentation
    tex = re.sub(r"(\n\n|\\Needspace\{[^\n]*\}\n)(?=\\textbf\{|\\emph\{(?!\()(?:[^{}\n]|\{[^{}\n]*\}){1,200}[.:]\})", r"\1\\runin\n", tex)
    # formulas displayed one after another are one display
    while re.search(r"\\\]\n\n?\\\[", tex):
        tex = re.sub(r"\\\[((?:(?!\\\]).)*)\\\](?:\n\n?\\\[((?:(?!\\\]).)*)\\\])+",
                     lambda m: "\\begin{gather*}\n" + "\\\\[3pt]\n".join(x.strip() for x in re.findall(r"\\\[(.*?)\\\]", m.group(0), re.S)) + "\n\\end{gather*}", tex, flags=re.S)
    # the identifier beside a displayed formula stands at the right margin
    tex = re.sub(r"\s*\\qquad\s*\\text\{(\((?:[^{}]|\{[^{}]*\})*\))\}(?=\s*(?:\\\]|\\end\{gather\*\}|\\\\\[3pt\]))", r"\\tag*{\1}", tex)
    tex = re.sub(r"\{\\rm\s+([^{}]*)\}", r"{\\mathrm{\1}}", tex)
    tex = re.sub(r"\b(of|in|from|and|on|by) (\(\d\))(?=[\s.,;:])", r"\1~\2", tex)   # the number of an equation stays with its word
    # the number of a heading, set off from its text
    tex = re.sub(r"(?m)^(\\(?:sub)*section\*\{(?:[A-Z]\.)?\d+(?:\.\d+)*\.?) ", r"\1\\quad ", tex)
    # the table under "The equations of chapter n, with their domains" does not repeat the heading
    return re.sub(r"(\\caption(?:of\{table\})?\{)The equations of chapter[~ ](\d+), with[^{}]*\}", r"\1Relations of chapter~\2 and their domains.}", tex)


def link_statements(tex):
    """The identifier of a statement leads to the statement, where it is in the same paper."""
    ident = r"(?:IV|III|II|I|ATG)\.\d+[ab]?\.[A-Z]\d+"
    known = set()

    def first(m):
        if m.group(1) in known:
            return m.group(0)
        known.add(m.group(1))
        return "\\textbf{\\sdef{%s} (" % m.group(1)
    tex = re.sub(r"(?<=\\statement\n)\\textbf\{(%s) \(" % ident, first, tex)
    out = []
    for line in tex.split("\n"):
        if not re.match(r"\\(?:(?:sub)*section|addcontentsline|addtocontents|caption|captionof|bibitem|title)", line):
            line = re.sub(r"(?<!\\sdef\{)(?<![\w.])(%s)(?![\w])" % ident, lambda m: "\\sref{%s}" % m.group(1) if m.group(1) in known else m.group(1), line)
        out.append(line)
    return "\n".join(out)


def split_cells(row):
    """Split a row at the column separators, not at an & inside mathematics."""
    cells, cur, depth, i = [], "", 0, 0
    while i < len(row):
        two = row[i:i + 2]
        if two in ("\\(", "\\["):
            depth += 1
        elif two in ("\\)", "\\]"):
            depth = max(0, depth - 1)
        if row[i] == "&" and depth == 0 and (i == 0 or row[i - 1] != "\\"):
            cells.append(cur.strip()); cur = ""
        else:
            cur += row[i]
        i += 1
    cells.append(cur.strip())
    return cells


def plain(s):
    s = re.sub(r"\$[^$]*\$", "", s)
    s = re.sub(r"[*`_\\]", "", s)
    return re.sub(r"\s+", " ", s).strip(" .:;,")


def breakable_names(tex, capitals=True):
    """Long formal names in typewriter type may break after a dot; in the supplement, which says so, also before a capital; in the article no name does."""
    def name(m):
        t = re.sub(r"\.(?=[A-Za-z\\])", ".\\\\allowbreak{}", m.group(1))
        return "\\texttt{" + (re.sub(r"(?<=[a-z])(?=[A-Z][a-z])", r"\\allowbreak{}", t) if capitals and "\\_" not in t else t) + "}"
    return re.sub(r"\\texttt\{((?:[^{}\\]|\\[^A-Za-z])*)\}", name, tex)


# the captions of tables whose heading would otherwise be repeated: (heading, first column) -> caption
CAPTIONS = {
    ("The connections made in the paper", "Connection"): "Connections between the chapters, with what is shown for each",
    ("Three readings: rest energy, mass, charge", "Reading"): "Units, references and degeneracies of the three readings",
    ("Families of transformations", ""): "Branches of the quadratic relation and their members",
    ("The original forms", "Original form"): "The original forms and where they are stated",
    ("The register of choices and inputs", "Choice or input"): "Choices and inputs, and the results that rest on them",
    ("Representation", "In the paper"): "Notation of the paper and its representation in Lean",
    ("Reproduction", "Item"): "Versions and settings of the build",
    ("Where each longer argument of the paper stands", "Subject"): "Longer arguments: the statement and the place of the proof",
    ("What the programs are", "Program (code)"): "Programs and the statements they check",
    ("The programs", "Program (code)"): "Programs and the statements they check",
    ("Symbols of Paper II", "Symbol"): "Principal symbols of the paper",
    ("Symbols of Paper III", "Symbol"): "Principal symbols of the paper",
    ("Symbols of Paper IV", "Symbol"): "Principal symbols of the paper",
    ("Symbols of this paper", "Symbol"): "Principal symbols of the paper",
    ("The constitutive choices of this paper", "Choice"): "Constitutive choices, and the results that rest on them",
    ("The generator and the three branches", ""): "The three branches, their members and invariants",
    ("Constants", "Constant"): "Constants of the paper and what fixes them",
    ("Signs", "Quantity"): "Conventions of sign",
    ("Sources and exchange terms", "Pair"): "Exchange terms, pair by pair",
    ("Readings", "Reading"): "Readings, their definitions and units",
    ("Representation: what the formal statements of this paper are about", "Subject"): "Subjects of the paper and their representation in Lean",
    ("Scope", "State"): "States of formal verification and numbers of statements",
    ("Operator domains used in the paper", "Operator"): "Operators of the paper, with domains and properties",
    ("Parameters of the worked cases", "Case"): "Parameters and values of the worked cases",
    ("The classes of relation", "Class"): "Relations between descriptions, by class",
    ("The readings and their constitutive relations", "Reading"): "Readings of a branch and their constitutive relations",
    ("The criterion applied to actual maps", "Map"): "Thirteen maps between descriptions, with the evidence for each",
    ("Quantum systems and deformation", "Item"): "Backgrounds of the quantum branch: assumed or derived",
    ("The inputs, traced", "Input"): "Inputs of the geometric and the statistical accounts of gravitation",
    ("Two static sectors of one form", "quantity"): "The two static sectors compared",
    ("The classification", "Relation"): "Classification of the relations examined",
    ("The two sides of each study", "Study"): "Cross-branch studies: the two sides and what they share",
    ("The cross-branch studies", "Study"): "Cross-branch studies: what was constructed and what remains",
    ("Principal formal statements", "Identifier"): "Principal statements and their formal counterparts",
    ("Procedures for computing the numbers again", "Number"): "Procedures for recomputing the numbers of the paper",
    ("The numbers of the paper", "Number"): "Procedures for recomputing the numbers of the paper",
    ("Table of statements", "Identifier"): "Statements of the paper, their evidence and formal state",
    ("Map of formal statements", "Statement"): "Statements and the formal declarations that prove them",
    ("The branches and where each is reviewed", "Branch"): "The eight branches and the relations that concern them",
    ("The conversion of light into charge", "Label"): "Labels in the conversion of light into charge, and how each is kept",
}


def caption_tables(md):
    out, lines, i, head, n, seen, chap = [], md.split("\n"), 0, "", 0, set(), ""
    while i < len(lines):
        l = lines[i]
        if l.startswith("#"):
            head = plain(re.sub(r"\s*\{[^{}]*\.unnumbered\}\s*$", "", l.lstrip("# ")))
            if l.startswith("# "):
                chap = head
        if l.startswith("|") and i + 1 < len(lines) and re.match(r"^\|[-:| ]+\|$", lines[i + 1]):
            j = i
            while j < len(lines) and lines[j].startswith("|"):
                j += 1
            prev = ""
            for k in range(len(out) - 1, -1, -1):
                if out[k].strip():
                    prev = out[k]
                    break
            m = re.match(r"^\*\*([^*]{3,120})\*\*", prev)
            explicit = re.match(r"^<!-- caption: (.+) -->$", prev.strip())      # a caption given in the source
            if explicit:
                while out and not out[-1].strip():
                    out.pop()
                out.pop()
                out.append("")
            cols = [plain(c) for c in l.strip("|").split("|")]
            h = re.sub(r"^[0-9A-Z][0-9a-z]*(?:\.[0-9]+)*\.? ", "", head) if re.match(r"^[0-9]|^[A-Z]\.[0-9]", head) else head
            cap = plain(m.group(1)) if m and not prev.startswith("**I") else h
            if cap == h and not explicit and not cap.startswith("The equations of chapter"):   # the heading is not repeated: the columns are named
                named = [] if (h, cols[0]) in CAPTIONS else [c.strip("* ") for c in cols if c.strip("* ") and "$" not in c]
                cap = CAPTIONS.get((h, cols[0]), cap)
                if named:
                    sys.exit("caption missing: table %r under %r would only name its columns" % (cols, h))
                named = named[:1] + [c if re.match(r"(?:Lean|Paper)\b|[A-Z]{2}", c) else c[0].lower() + c[1:] for c in named[1:]]
                if len(named) > 1:
                    cap = ", ".join(named[:-1]) + " and " + named[-1]
            if explicit:
                cap = plain(explicit.group(1))
            if cap in ("Scope", "Covered") and cols[0] == "State":
                cap = "States of formal verification and numbers of statements"
            if cap in ("Equations and their domain", "Results and limits") and chap:
                num = re.match(r"(\d+[ab]?)\. ", chap)
                cap = "%s, %s" % (cap, "chapter " + num.group(1) if num else chap)
            if cap in seen:
                num = re.match(r"(\d+[ab]?)\. ", chap)
                base, k = ("%s, chapter %s" % (cap, num.group(1)) if num else "%s (%s)" % (cap, chap)) if chap else cap, 2
                cap = base
                while cap in seen:
                    cap, k = "%s, %d" % (base, k), k + 1
            seen.add(cap)
            # a line that only repeats the caption is left out
            if re.match(r"^\*\*[^*]+\*\*$", prev.strip()) and not re.search(r"\b(?:[IV]+|ATG)\.\d+[ab]?\.[A-Z]\d", prev) and plain(prev) == cap:
                while out and not out[-1].strip():
                    out.pop()
                out.pop()
            out.extend(lines[i:j])
            out.extend(["", "Table: " + cap[0].upper() + cap[1:] + ".", ""])
            i = j
            n += 1
            continue
        out.append(l)
        i += 1
    return "\n".join(out)


def figures(md, paper):
    def rep(m):
        name = m.group(2)
        src = (paper / "figures" / (name + ".tex")).read_text()
        cap = re.match(r"% caption: (.*)\n", src).group(1)
        body = src.split("\n", 1)[1]
        sent = re.sub(r"^The figure(?: below)?", lambda _: "Figure \\ref{fig:%s}" % name, m.group(1))
        return "%s\n\n```{=latex}\n\\begin{figure}[htbp]\n\\centering\\hyphenpenalty=10000 \\exhyphenpenalty=10000\n%s\\caption{%s}\n\\label{fig:%s}\n\\end{figure}\n```\n" % (sent, body, cap, name)
    return re.sub(r"(The figure[^\n]*)\n\n<!-- figure: (\w+) -->", rep, md)


def build(paper, pdf=True):
    files = list(dict.fromkeys(f for f in re.findall(r"\]\(([^)/]+\.md)\)", (paper / "contents.md").read_text()) if (paper / f).exists()))
    named = set(re.findall(r"\]\(([^)/]+\.md)\)", (paper / "contents.md").read_text())) | SKIP
    wrong = sorted(named - SKIP - set(files)) + sorted(f.name for f in paper.glob("*.md") if f.name not in named)
    if wrong:
        raise SystemExit("%s: missing, or not in contents.md: %s" % (paper.name, ", ".join(wrong)))
    front = (paper / "front_matter.md").read_text()
    title = front.splitlines()[0].lstrip("# ").strip()
    author = re.search(r"^\*\*([^*\n]+)\*\*$", front, re.M).group(1)
    abstract = re.search(r"^## Abstract\n\n(.*?)\n\n## ", front, re.S | re.M).group(1)
    if "## 1. " in front:
        intro = front[front.index("## 1. "):]
        intro = re.sub(r"^## \d+\. (.*)$", r"## \1 {.unnumbered}", intro, flags=re.M)
        parts = ["# Introduction {#toc-intro .unnumbered}\n\n" + intro]
    else:
        # after the abstract stand the opening page and the introduction, each a section of its own
        rest = front[front.index("\n## ", front.index("## Abstract") + 5) + 1:]
        rest = re.sub(r"^## Introduction$", "# Introduction {#toc-intro .unnumbered}", rest, flags=re.M)
        rest = re.sub(r"^### (.*)$", r"@@SUB@@ \1 {.unnumbered}", rest, flags=re.M)   # subsections of the opening
        rest = re.sub(r"^## (.*)$", r"# \1 {.unnumbered}", rest, flags=re.M)
        rest = rest.replace("@@SUB@@", "##")
        parts = [rest]
    appendix = False
    toc_ids = {}
    for f in files:
        if f in SKIP:
            continue
        t = (paper / f).read_text().rstrip() + "\n"
        m = re.search(r"^\*(?:Paper (?:I|II|III|IV)|Topical paper), chapter ([0-9]+[ab]?)[^\n]*\*\n", t, re.M)
        if m:
            c = m.group(1)
            note = re.match(r"\*(?:Paper [IV]+|Topical paper), chapter [0-9]+[ab]?\. (.+)\*\n", m.group(0))
            t = t.replace(m.group(0), "*%s*\n" % note.group(1) if note else "")
            t = re.sub(r"^# (.*)$", lambda mm: "# %s. %s" % (c, mm.group(1)), t, count=1, flags=re.M)
            t = re.sub(r"^(#{2,3}) (\d+(?:\.\d+)*)\.? ", lambda mm: "%s %s.%s " % (mm.group(1), c, mm.group(2)), t, flags=re.M)
        else:
            t = re.sub(r"^\*(?:Paper|Topical paper) [^\n]*\*\n", "", t, flags=re.M)
        if f.startswith("appendix_") and not appendix:
            appendix = True
            parts.append("```{=latex}\n\\appendix\n```\n")
        toc_ids[f] = "toc-%d" % len(toc_ids)
        t = re.sub(r"^(# [^\n{]*)$", lambda mm: "%s {#%s .unnumbered}" % (mm.group(1), toc_ids[f]), t, count=1, flags=re.M)
        t = re.sub(r"^(#{1,4} [^\n{]*)$", r"\1 {.unnumbered}", t, flags=re.M)
        parts.append(t)
    md = "\n\n".join(parts)
    md = re.sub(r"\[([^\]\[]+)\]\(([^)]+\.md)\)", r"\1", md)            # links between files

    # references
    refs, keys = [], {}
    for l in (paper / "references.md").read_text().splitlines():
        if l.startswith("- ") and " — " in l:
            label, full = l[2:].split(" — ", 1)
            key = re.sub(r"[^A-Za-z0-9]", "", label)
            keys[label] = key
            refs.append((key, full))
        elif l.startswith("- "):
            refs.append(("ref%d" % len(refs), l[2:]))
    for label in sorted(keys, key=len, reverse=True):
        name = label[:label.rindex(" (")]
        md = re.sub(r"(?<![(\w])" + re.escape(label) + r"(?!\))", lambda m, name=name, key=keys[label]: "(%s \\cite{%s})" % (name, key), md)
        md = md.replace(label, "%s \\cite{%s}" % (name, keys[label]))
        year = label[label.rindex(" (") + 2:-1]
        md = md.replace("(%s %s)" % (name, year), "\\cite{%s}" % keys[label])
    for k, full in refs:
        m = re.search(r"\*([^*]+)\*, preprint", full)
        if m and k.startswith("ref"):
            md = md.replace("*%s*" % m.group(1), "*%s* \\cite{%s}" % (m.group(1), k), 1)
    # the topical papers of the series, cited at first mention
    own = paper.name
    for num, (folder, ctitle) in COMPANIONS.items():
        if folder == own:
            continue
        key = "companion" + num
        md, n = re.subn(r"\bPaper %s\b" % num, lambda m: "%s \\cite{%s}" % (m.group(0), key), md, count=1)
        if not n:
            md, n = re.subn(r"\bPapers I (to|and) (II|III|IV)\b", lambda m: "%s \\cite{%s}" % (m.group(0), key), md, count=1)
        if n or own != "arithmetic-tensor-geometry":       # the topical paper lists the papers it cites
            refs.append((key, "Z. Xie, %s, Paper %s of the series Abstract Physics (2026)." % (ctitle, num)))
    md = re.sub(r"(?m)^(?!- )([^\n]+)\n(- )", r"\1\n\n\2", md)        # a list needs a blank line before it
    md = re.sub(r"(?m)^<!-- keep: (\d+) -->$", lambda m: "\\needspace{%s\\baselineskip}" % m.group(1), md)   # room asked for in the source
    md = figures(md, paper)
    md = caption_tables(md)
    body = link_statements(paragraphs(citations(fix_tables(pandoc(md)))))
    # the parts of contents.md, as headings in the list of contents
    group, parts_seen = None, 0
    for l in (paper / "contents.md").read_text().splitlines():
        m = re.match(r"\*\*(.+)\*\*$", l.strip())
        if m:
            group = pandoc(m.group(1)).strip()
        m = re.match(r"- \[(.+)\]\(([^)/]+\.md)\)", l.strip())
        if m and m.group(2) in toc_ids and group:
            mark = "\\label{%s}" % toc_ids[m.group(2)]
            line = re.search(r"(?m)^\\section\*\{[^\n]*" + re.escape(mark), body)
            if not line:
                raise SystemExit("no heading for " + m.group(2))
            if re.search(r"\\section\*\{\d+\.", line.group(0)):     # a part of the paper: a heading in the text, and the same line in the contents
                parts_seen += 1
                mark = "\\paperpart{Part %s. %s}\n\n" % ("I II III IV V VI VII VIII IX X".split()[parts_seen - 1], group)
            else:                                                 # closing sections and appendices: only a space in the contents
                mark = "\\addtocontents{toc}{\\protect\\contentsgap}\n"
            body = body[:line.start()] + mark + body[line.start():]
            group = None
    toc = "{\\small\\tableofcontents}\n\\clearpage\n\n"
    if "## 1. " not in front:
        # the reader meets the opening page and the introduction before the table of contents
        first = re.search(r"(?m)^\\section\{", body)
        if first:
            body = body[:first.start()] + "\\clearpage\n" + toc + body[first.start():]
            toc = ""
    order = list(dict.fromkeys(k for g in re.findall(r"\\cite\{([\w,]+)\}", body) for k in g.split(",")))
    body = re.sub(r"\\cite\{([\w,]+,[\w,]+)\}", lambda m: "\\cite{%s}" % ",".join(sorted(m.group(1).split(","), key=order.index)), body)   # [2, 3, 11]
    refs = sorted(refs, key=lambda kf: order.index(kf[0]) if kf[0] in order else len(order))
    bib = "\n".join("\\bibitem{%s} %s" % (k, re.sub(r"(?<!\{)https?://[^\s,;)]+?(?=\.?(?:[\s,;)]|$))", lambda m: "\\url{%s}" % m.group(0).replace("\\_", "_"), pandoc(full).strip())) for k, full in refs)
    tex = (PREAMBLE + "\\begin{document}\n\\hypersetup{pdftitle={%s},pdfauthor={%s}}\n\\title{%s}\n\\author{%s\\\\[2pt] \\normalsize Independent Researcher\\\\ \\normalsize ORCID: 0000-0002-9361-1358}\n\\date{@DATE@}\n\\maketitle\n\\begin{abstract}\n%s\n\\end{abstract}\n\\clearpage\n\n"
           % (pandoc(title).strip(), author, (pandoc(title).strip().replace(": ", ":\\\\ ", 1).replace(" in Abstract Physics", "\\\\ in Abstract Physics") if len(title) > 50 else pandoc(title).strip()), author, pandoc(abstract).strip()) + toc + body +
           "\n\\addtocontents{toc}{\\protect\\addvspace{6pt}}\n\\section*{Acknowledgments}\n\\addcontentsline{toc}{section}{Acknowledgments}\nThe contribution of an AI system (Claude, Anthropic) to this work, which includes the detailed derivations, the formal proofs in Lean 4, the programs and the text, is stated in the section ``Role of AI''. The author takes responsibility for the content.\n\n"
           "\\section*{Data and code availability}\n\\addcontentsline{toc}{section}{Data and code availability}\n" + ("No new experimental or observational data were produced; the published measured values that are used for comparison are quoted with their sources." if (paper / "appendix_observations.md").exists() else "No experimental or observational data were used or produced.") + " The Lean 4 sources of the formal statements, the programs of the computations with their stored outputs, and the table of statements with the map of formal statements (Supplemental Material, the ancillary file \\texttt{supplement.pdf}) are available in the repository of this work" + REPOSITORY + ".\n\n"
           "\\begin{thebibliography}{99}\n\\addcontentsline{toc}{section}{References}\n\\setlength{\\itemsep}{2pt}\\setlength{\\parsep}{0pt}\n\\small\n" + bib + "\n\\end{thebibliography}\n\\end{document}\n")
    out = paper / "tex"
    out.mkdir(exist_ok=True)
    tex = re.sub(r"(?<=[\w.)}]) (?=\\(?:cite|ref)\{)", "~", tex)            # a number stays with its word
    tex = re.sub(r"(?m)^(?=[^\n]*&)[^\n]*$", lambda m: re.sub(r"(?<=[A-Za-z])~(?=\\cite\{)", r"\\ ", m.group(0)), tex)     # except in a row of a table
    tex = typography(tex)
    (out / "main.tex").write_text(breakable_names(tex, False).replace("@DATE@", DATE))
    # supplemental material
    sup = "# Supplemental Material: table of statements and map of formal statements {.unnumbered}\n\n"
    for f in ("claims.md", "formal_map.md"):
        t = (paper / f).read_text()
        t = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", t)
        if f == "claims.md":                        # citations by number, as in the article
            t0 = t
            for label in sorted(keys, key=len, reverse=True):
                t = t.replace(label, "%s [%d]" % (label[:label.rindex(" (")], [k for k, _ in refs].index(keys[label]) + 1))
            if t != t0:
                t = t.replace("\n\n| Identifier", " A number in square brackets refers to the references of the paper.\n\n| Identifier", 1)
        if f == "claims.md":                        # the identifier names the chapter: the column of chapter titles is left out, which keeps the rows low
            t = "\n".join(l.rsplit("|", 2)[0] + "|" if l.startswith("|") and l.count("|") >= 7 else l for l in t.split("\n"))
            t = "\n".join(x for l in t.split("\n") for x in split_tall_row(l))
        sup += re.sub(r"^# ", "## ", t, flags=re.M).replace("\n## ", "\n## ", 1) + "\n\n"
    sup = re.sub(r"^(#{1,4} [^\n{]*)$", lambda m: m.group(1) if "{.unnumbered}" in m.group(1) else m.group(1) + " {.unnumbered}", sup, flags=re.M)
    sup = sup.split("\n", 2)[2]                     # the title of the document says the same
    stex = (PREAMBLE + "\\begin{document}\n\\hypersetup{pdftitle={Supplemental Material for %s},pdfauthor={%s}}\n\\title{Supplemental Material for\\\\ %s}\n\\author{%s}\n\\date{@DATE@}\n\\maketitle\n" % (pandoc(title).strip(), author, pandoc(title).strip().replace(": ", ":\\\\ ", 1), author)
            + fix_tables(pandoc(caption_tables(sup)), "\\footnotesize", 9.0) + "\n\\end{document}\n")
    (out / "supplement.tex").write_text(breakable_names(stex).replace("@DATE@", DATE))
    res = []
    if pdf:
        for name in ("main", "supplement"):
            for ext in ("aux", "toc", "out", "bbl", "blg", "fls", "fdb_latexmk"):   # nothing left from an earlier run
                (out / (name + "." + ext)).unlink(missing_ok=True)
            (out / (name + "Notes.bib")).unlink(missing_ok=True)
            r = subprocess.run(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "-quiet", name + ".tex"], cwd=str(out), capture_output=True, text=True)
            log = (out / (name + ".log")).read_text(errors="replace") if (out / (name + ".log")).exists() else ""
            pages = re.search(r"Output written on [^(]*\((\d+) pages", log)
            res.append("%s.pdf: %s" % (name, (pages.group(1) + " pages") if pages and r.returncode == 0 else "FAILED"))
            if r.returncode:
                err = re.findall(r"^! .*(?:\n.*){0,3}", log, re.M)
                res.append("   " + (err[0].replace("\n", " | ") if err else r.stdout[-300:]))
    print("%s: %s" % (paper.name, "; ".join(res) if res else "tex written"))
    return not any("FAILED" in r for r in res)


def main(argv):
    names = [a for a in argv if not a.startswith("--")]
    ok = True
    for paper in sorted(p for p in (HERE / "papers").iterdir() if (p / "contents.md").exists()):
        if names and paper.name not in names:
            continue
        ok = build(paper, pdf="--no-pdf" not in argv) and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
