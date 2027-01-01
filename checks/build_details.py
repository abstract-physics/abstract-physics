#!/usr/bin/env python3
"""Appendix A of a paper, "Derivations in detail", from the files `papers/<paper>/details/<chapter>.md`.

    python3 -I checks/build_details.py

A file of details belongs to the chapter file of the same name.  It begins with a title line `# ...` that names
its subject; its sections are `## ...`.  The appendix has one section for each chapter that has such a file, in
the order of `contents.md`, numbered A.<number of the chapter>.  Standard library only.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent


def main():
    for paper in sorted(p for p in (HERE / "papers").iterdir() if (p / "details").is_dir()):
        files = [f for f in re.findall(r"\]\(([^)/]+\.md)\)", (paper / "contents.md").read_text())]
        parts = ["# Appendix A: derivations in detail\n\nThe sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.\n"]
        n = 0
        for f in dict.fromkeys(files):
            d = paper / "details" / f
            if not d.exists():
                continue
            ch = (paper / f).read_text()
            m = re.search(r"^\*(?:Paper (?:I|II|III|IV)|Topical paper), chapter ([0-9]+[ab]?)", ch, re.M)
            t = d.read_text().strip() + "\n"
            title = re.match(r"# (.+)\n", t)
            head = re.match(r"# (.+)\n", ch)        # the section carries the title of its chapter
            if not (m and title and head):
                print("build_details: %s has no chapter number or no title" % d.relative_to(HERE))
                return 1
            body = t[title.end():]
            body = re.sub(r"^(#+ )", r"#\1", body, flags=re.M)
            parts.append("## A.%s %s\n%s" % (m.group(1), head.group(1), body))
            n += 1
        (paper / "appendix_details.md").write_text("\n".join(parts))
        print("%s: appendix of details, %d chapters" % (paper.name, n))
    return 0


if __name__ == "__main__":
    sys.exit(main())
