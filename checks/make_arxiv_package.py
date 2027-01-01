#!/usr/bin/env python3
"""Prepare the arXiv submission package of each paper from the generated LaTeX.

For each paper, in papers/submission/arxiv/: <name>/main.tex (one self-contained source, figures and references
in the source), <name>/anc/supplement.pdf (the table of statements and the map of formal statements, an ancillary
file), <name>.tar.gz of the two, <name>.pdf made from the unpacked archive in an empty folder with pdflatex alone,
and <name>_metadata.txt for the form. The source and the log of that run must pass every test of
check_latex_format.py. The papers are treated at the same time. Run build_latex.py first.

Rules: info.arxiv.org/help/submit_tex.html, /help/policies/format_requirements.html, /help/prep.html,
/help/ancillary_files.html (read 24 December 2026). arXiv accepts two new submissions of one author in a month.
"""
import concurrent.futures
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_latex_format as check  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "papers" / "submission" / "arxiv"
PAPERS = [("foundations", "abstract-physics-1", "I"), ("classical-physics", "abstract-physics-2", "II"),
          ("quantum-physics", "abstract-physics-3", "III"), ("unified-theory", "abstract-physics-4", "IV"),
          ("arithmetic-tensor-geometry", "abstract-physics-topics-arithmetic-tensor-geometry", "")]


def package(item):
    folder, name, num = item
    paper = ROOT / "papers" / folder
    src = paper / "tex"
    problems = []
    made = min((src / f).stat().st_mtime for f in ("main.tex", "supplement.tex", "supplement.pdf"))
    late = [f.name for f in list(paper.glob("*.md")) + list((paper / "figures").glob("*")) if f.name != "manuscript.md" and f.stat().st_mtime > made]
    if late:
        problems.append("the LaTeX is older than " + ", ".join(late))
    d = OUT / name
    (d / "anc").mkdir(parents=True)
    shutil.copy(src / "main.tex", d / "main.tex")
    shutil.copy(src / "supplement.pdf", d / "anc" / "supplement.pdf")
    for f in d.rglob("*"):
        if not re.fullmatch(r"[A-Za-z0-9_+\-.,=]+", f.name):
            problems.append("file name " + f.name)
    archive = OUT / (name + ".tar.gz")
    with tarfile.open(archive, "w:gz") as tar:
        for f in ("main.tex", "anc/supplement.pdf"):
            tar.add(d / f, arcname=f, filter=lambda t: (setattr(t, "uname", ""), setattr(t, "gname", ""), t)[2])
    tex = (d / "main.tex").read_text()
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        with tarfile.open(archive) as tar:
            tar.extractall(t)
        for _ in range(4):
            r = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"], cwd=str(t), capture_output=True)
            log = (t / "main.log").read_text(errors="replace")
            if r.returncode or not re.search(r"Rerun to get|may have changed", log):
                if r.returncode or _ >= 2:
                    break
        if r.returncode or not (t / "main.pdf").exists():
            return name, "failed", problems + ["does not compile in an empty folder"]
        shutil.copy(t / "main.pdf", OUT / (name + ".pdf"))
    problems += check.page_problems(tex, log) + check.log_problems(log) + check.source_problems(tex) + check.content_problems(paper, tex)
    pages = int(re.search(r"Output written on main.pdf \((\d+) pages", log).group(1))
    figures = tex.count("\\begin{figure}")
    front = (paper / "front_matter.md").read_text()
    abstract = " ".join(re.search(r"^## Abstract\n\n(.*?)\n\n## ", front, re.S | re.M).group(1).split())
    (OUT / (name + "_metadata.txt")).write_text((
        "Title: %s\n\nAuthors: Zhoumin Xie\n\nAbstract: %s\n\nComments: %d pages, %d figures. %s. "
        "Ancillary file: table of statements and map of formal statements\n" % (front.split("\n")[0].lstrip("# "), abstract, pages, figures, "Paper %s of the series Abstract Physics" % num if num else "A paper of the series Abstract Physics Topics; the architecture of the theory is the series Abstract Physics (Papers I to IV)")
        ))
    return name, "%d pages, %d figures, abstract of %d characters" % (pages, figures, len(abstract)), problems


def main():
    if OUT.exists():
        shutil.rmtree(OUT)
    total = 0
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for name, text, problems in pool.map(package, PAPERS):
            print("%s: %s, %d problems" % (name, text, len(problems)))
            for p in problems[:25]:
                print("  " + p)
            total += len(problems)
    print("make_arxiv_package: %d papers, %d problems" % (len(PAPERS), total))
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
