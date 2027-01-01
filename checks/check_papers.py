#!/usr/bin/env python3
"""Checks of the manuscripts in `papers/`: form of a chapter, identifiers, locators.

    python3 -I checks/check_papers.py

For every chapter (a file of a paper's folder that carries a line "*Paper ..., chapter ...*"):
  1. the four sections are present, in order; for a chapter with sections of its own (one with a file of details,
     `details/<chapter>.md`) the sections have titles of their own and the chapter is read with its details;
  2. every identifier of a statement in the text is in the table of statements of the chapter
     (`statements/<chapter>.md` of the paper's folder), and conversely;
  3. the letter of an identifier agrees with the class given in the table;
  4. every formal locator (a name in code type in the column of evidence, or after "Formal:") is in the index
     `papers/common/lean_index.tsv`;
  5. the formal state is one of L0, L1, L2, L3, NA;
  6. the numbers of formal statements in an abstract and in the appendix of formal verification are those of the table;
  7. the heading of a statement, also where another paper reprints it, says "formal" exactly where its state is L3.
Standard library only.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
SECTIONS = ["Setting", "Propositions and derivations", "Equations and their domain", "Closing"]
CLASS = {"F": "Original form", "D": "Definition", "T": "Theorem", "P": "Proposition", "C": "Conditional theorem", "I": "Input",
         "H": "Choice", "X": ("Example", "Counterexample"), "N": "Numerical result", "K": "Known result", "Q": "Open question"}
ID = re.compile(r"\b((?:I|II|III|IV|ATG)\.\d\d[ab]?\.[FDTPCIHXNKQ]\d\d)\b")


def states_and_counts(bad):
    """Points 6 and 7."""
    state, papers = {}, sorted(p.parent for p in (HERE / "papers").glob("*/claims.md"))
    for d in papers:
        count = {}
        for l in (d / "claims.md").read_text().splitlines():
            c = [x.strip() for x in l.split("|")[1:-1]] if l.startswith("| ") else []
            if len(c) >= 5 and ID.fullmatch(c[0]):
                s = re.match(r"L\d|NA", c[4]).group(0)
                state[c[0]] = s
                count[s] = count.get(s, 0) + 1
        t = (d / "appendix_formal_verification.md").read_text()
        for s, k in re.findall(r"^\| (L3|L2|L0|NA) \|[^|\n]*\| (\d+) \|", t, re.M):
            if int(k) != count.get(s, 0):
                bad.append("%s: the appendix counts %s statements %s, the table has %d" % (d.name, k, s, count.get(s, 0)))
        m = re.search(r"(\d+) are verified in full in Lean 4 and (\d+) in part", (d / "front_matter.md").read_text())
        if m and (int(m.group(1)), int(m.group(2))) != (count.get("L3", 0), count.get("L2", 0)):
            bad.append("%s: the abstract counts %s and %s, the table has %d and %d" % (d.name, m.group(1), m.group(2), count.get("L3", 0), count.get("L2", 0)))
    for d in papers:
        for p in sorted(d.glob("*.md")):
            if p.name in ("manuscript.md", "claims.md", "formal_map.md"):
                continue
            for i, h in re.findall(r"^\*\*((?:I|II|III|IV|ATG)\.\d\d[ab]?\.[A-Z]\d\d) \((.*?)\)\.\*\*", p.read_text(), re.M):
                full = bool(re.search(r"\bformal$", h.strip()))
                if state.get(i) in ("L2", "L3") and full != (state[i] == "L3"):
                    bad.append("%s: the heading of %s says %s, its state is %s" % (p.relative_to(HERE), i, h[-40:], state[i]))


def main():
    index = set(l.split("\t")[0] for l in (HERE / "papers" / "common" / "lean_index.tsv").read_text().splitlines()[1:])
    bad, n = [], 0
    for p in sorted((HERE / "papers").glob("*/*.md")):
        if p.name == "manuscript.md":
            continue
        t = p.read_text()
        if not re.search(r"^\*(Paper (I|II|III|IV)|Topical paper), chapter", t, re.M):
            continue
        n += 1
        name = str(p.relative_to(HERE))
        heads = re.findall(r"^## \d+\. (.+)$", t, re.M)
        details = p.parent / "details" / p.name
        if details.exists():
            # sections with titles of their own; the statements not stated in the chapter,
            # the proofs and the formal declarations are in the chapter's section of Appendix A
            if not heads:
                bad.append("%s: no numbered section" % name)
                continue
            if len(set(heads)) != len(heads) or set(heads) & set(SECTIONS):
                bad.append("%s: a section title is repeated or is a template title: %s" % (name, heads))
            body = t + "\n" + details.read_text()
        else:
            if heads != SECTIONS:
                bad.append("%s: sections are %s" % (name, heads))
                continue
            body = t
        st = p.parent / "statements" / p.name
        if not st.exists():
            bad.append("%s: no table of statements" % name)
            continue
        claims = st.read_text()
        rows = [[c.strip() for c in l.split("|")[1:-1]] for l in claims.splitlines() if l.startswith("| ") and not l.startswith("| Identifier") and not l.startswith("|---")]
        ids_table = [r[0] for r in rows]
        ids_text = set(ID.findall(body))
        own = re.search(r"\b((?:I|II|III|IV|ATG)\.\d\d[ab]?)\.", ids_table[0]).group(1) if ids_table else ""
        for i in sorted(x for x in ids_text if x.startswith(own + ".")):
            if i not in ids_table:
                bad.append("%s: %s is in the text and not in the table of claims" % (name, i))
        for r in rows:
            if len(r) != 5:
                bad.append("%s: a row of the table of claims has %d cells: %s" % (name, len(r), r[0])); continue
            i, cls, claim, ev, state = r
            if i not in ids_text:
                bad.append("%s: %s is in the table of claims and not in the text" % (name, i))
            elif i.split(".")[-1][0] != "Q" and i != "I.22.D01" and not re.search(r"^\*\*" + re.escape(i) + r"[ ,(]", body, re.M):
                # an open question is stated in the list of the closing part, and I.22.D01 is the three registers
                bad.append("%s: %s is in the table of claims and is cited in the text, but its statement is not there" % (name, i))
            if ids_table.count(i) > 1:
                bad.append("%s: %s occurs twice in the table" % (name, i))
            want = CLASS[i.split(".")[-1][0]]
            if not any(cls.startswith(w) for w in ((want,) if isinstance(want, str) else want)):
                bad.append("%s: %s has class '%s'" % (name, i, cls))
            if not re.match(r"^(L[0-3]|NA)\b", state):
                bad.append("%s: %s has formal state '%s'" % (name, i, state))
            for x in re.findall(r"`([A-Za-z_][A-Za-z0-9_'₀-₉.]*)`", ev + " " + state):
                if x.split(".")[-1] not in index:
                    bad.append("%s: %s names `%s`, which is not in the index of formal statements" % (name, i, x))
        for x in re.findall(r"Formal: ([^)]*)\)", body):
            for y in re.findall(r"`([A-Za-z_][A-Za-z0-9_'₀-₉.]*)`", x):
                if y.split(".")[-1] not in index:
                    bad.append("%s: `%s` after 'Formal:' is not in the index of formal statements" % (name, y))
    states_and_counts(bad)
    print("check_papers: %d chapters, %d problems" % (n, len(bad)))
    for b in bad:
        print("  " + b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
