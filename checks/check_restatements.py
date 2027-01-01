"""Statements that appear in more than one paper.

A pair is formed when a statement says that it restates another, or when two statements of
different papers cite a common formal declaration. The table papers/common/restatements.tsv
keeps, for each pair, a digest of the text of both statements. The check fails when the text of
a member of a pair has changed since the pair was compared, when a pair is new, and when a
recorded pair is no longer formed: the pair must then be read again, and the table brought up
to date with --accept.

    python3 -I checks/check_restatements.py            check
    python3 -I checks/check_restatements.py --accept   record the present text as compared
"""
import hashlib, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent / "papers"
PAPERS = ["foundations", "classical-physics", "quantum-physics", "unified-theory", "arithmetic-tensor-geometry"]
HOME = dict(zip(["I", "II", "III", "IV", "ATG"], PAPERS))
SKIP = {"manuscript.md", "claims.md", "formal_map.md", "contents.md", "references.md"}
ID = r"(?:I|II|III|IV|ATG)\.\d\d[ab]?\.[A-Z]\d\d"
HEAD = re.compile(r"^\*\*(" + ID + r") \(")


def statements():
    text, names = {}, {}
    for paper in PAPERS:
        # the statements of a chapter stand in its file of details
        for f in sorted(list((ROOT / paper).glob("*.md")) + list((ROOT / paper / "details").glob("*.md"))):
            if f.name in SKIP or f.name.startswith("appendix"):
                continue
            lines = f.read_text().split("\n")
            i = 0
            while i < len(lines):
                m = HEAD.match(lines[i])
                if not m:
                    i += 1
                    continue
                j = i + 1
                while j < len(lines) and not HEAD.match(lines[j]) and not lines[j].startswith("#"):
                    j += 1
                if HOME[m.group(1).split(".")[0]] == paper:      # the statement in its own paper; a later paper restates it
                    text[m.group(1)] = "\n".join(lines[i:j]).strip()
                i = j
        for f in sorted((ROOT / paper / "statements").glob("*.md")):
            for row in f.read_text().split("\n"):
                c = [x.strip() for x in row.split("|")]
                if len(c) > 5 and re.fullmatch(ID, c[1]):
                    names[c[1]] = set(re.findall(r"`([A-Za-z_][\w.']*)`", c[4] + " " + c[5]))
    return text, names


def pairs(text, names):
    out = set()
    for a, t in text.items():
        head = t.split("\n")[0]
        for b in re.findall(r"restates ((?:" + ID + r")(?:, " + ID + r")*)", head):
            for x in re.findall(ID, b):
                if x in text and x != a:
                    out.add(tuple(sorted((a, x))))
    ids = sorted(names)
    for i, a in enumerate(ids):
        for b in ids[i + 1:]:
            if a.split(".")[0] != b.split(".")[0] and names[a] & names[b]:
                out.add((a, b))
    return sorted(out)


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()[:12]


def main():
    text, names = statements()
    table = ROOT / "common" / "restatements.tsv"
    now = {p: (digest(text.get(p[0], "")), digest(text.get(p[1], ""))) for p in pairs(text, names)}
    if "--accept" in sys.argv:
        table.write_text("first\tsecond\tdigest_first\tdigest_second\n" +
                         "".join("%s\t%s\t%s\t%s\n" % (a, b, x, y) for (a, b), (x, y) in sorted(now.items())))
        print("check_restatements: %d pairs recorded" % len(now))
        return 0
    old = {}
    if table.exists():
        for l in table.read_text().split("\n")[1:]:
            c = l.split("\t")
            if len(c) == 4:
                old[(c[0], c[1])] = (c[2], c[3])
    bad = []
    for p, (x, y) in now.items():
        if p not in old:
            bad.append("%s / %s: a new pair, not yet compared" % p)
        elif (x != old[p][0]) != (y != old[p][1]):
            bad.append("%s / %s: one of the two has changed and the other has not" % p)
        elif x != old[p][0]:
            bad.append("%s / %s: both have changed since they were compared" % p)
    for p in sorted(set(old) - set(now)):
        bad.append("%s / %s: a recorded pair is no longer formed" % p)
    print("check_restatements: %d pairs, %d to read again" % (len(now), len(bad)))
    for b in bad:
        print("  " + b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
