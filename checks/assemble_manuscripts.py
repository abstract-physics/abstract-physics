#!/usr/bin/env python3
"""Assemble each paper into one manuscript file.

    python3 -I checks/assemble_manuscripts.py            writes papers/<paper>/manuscript.md
    python3 -I checks/assemble_manuscripts.py --check    fails if a manuscript is not the one computed

The order is that of `papers/<paper>/contents.md` (lines `- [title](file.md)`), which begins with the front
matter and ends with the references and appendices.  The title of every file after the first is lowered by one
level, and links between files of the paper become links inside the manuscript.  Standard library only.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent


def anchor(title):
    a = re.sub(r"[^\w\- ]", "", title.lower()).strip().replace(" ", "-")
    return a


def main(argv):
    ok = True
    for paper in sorted(p for p in (HERE / "papers").iterdir() if (p / "contents.md").exists()):
        files = [f for f in re.findall(r"\]\(([^)/]+\.md)\)", (paper / "contents.md").read_text()) if (paper / f).exists()]
        files = list(dict.fromkeys(files))
        titles = {}
        for f in files:
            x = (paper / f).read_text()
            m = re.search(r"^\*(?:Paper (?:I|II|III|IV)|Topical paper), chapter ([0-9]+[ab]?)", x, re.M)
            h = x.splitlines()[0].lstrip("# ").strip()
            titles[f] = ("%s. %s" % (m.group(1), h)) if m and not h.startswith(m.group(1) + ". ") else h
        parts = []
        for i, f in enumerate(files):
            t = (paper / f).read_text().rstrip() + "\n"
            m = re.search(r"^\*(?:Paper (?:I|II|III|IV)|Topical paper), chapter ([0-9]+[ab]?)", t, re.M)
            if m:
                # a chapter: its number goes into the title and into the numbers of its sections
                c = m.group(1)
                t = re.sub(r"^# (?!%s\. )" % re.escape(c), "# %s. " % c, t, count=1, flags=re.M)
                t = re.sub(r"^(#{2,3}) (\d+(?:\.\d+)*\.?) ", lambda mm: "%s %s.%s " % (mm.group(1), c, mm.group(2).rstrip(".")), t, flags=re.M)
            if i:
                t = re.sub(r"^(#+ )", r"#\1", t, flags=re.M)
            t = re.sub(r"\]\(([^)/]+\.md)\)", lambda m: "](#%s)" % anchor(titles[m.group(1)]) if m.group(1) in titles else m.group(0), t)
            parts.append(t)
        text = "\n\n".join(parts)
        out = paper / "manuscript.md"
        if "--check" in argv:
            if not out.exists() or out.read_text() != text:
                ok = False
                print("not in step: %s" % out.relative_to(HERE))
        else:
            out.write_text(text)
            print("%s: %d files, %d words" % (out.relative_to(HERE), len(files), len(text.split())))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
