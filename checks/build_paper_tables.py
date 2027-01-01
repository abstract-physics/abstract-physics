#!/usr/bin/env python3
"""Assemble, for each paper, the table of claims and the map of formal statements from its chapters.

    python3 -I checks/build_paper_tables.py            writes papers/<paper>/claims.md and formal_map.md
    python3 -I checks/build_paper_tables.py --check    fails if they are not the ones computed

The chapters are taken in the order of `papers/<paper>/contents.md` (lines `- [title](file.md)`).  The lines of the table for a
chapter are in `papers/<paper>/statements/<chapter>.md`; the formal locators in them are resolved by
`papers/common/lean_index.tsv` to module and full name.  Standard library only.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
NAME = re.compile(r"`([A-Za-z_][A-Za-z0-9_'₀-₉.]*)`")


def main(argv):
    index = {}
    for l in (HERE / "papers" / "common" / "lean_index.tsv").read_text().splitlines()[1:]:
        c = l.split("\t")
        index.setdefault(c[0], []).append((c[1], c[2]))
    # a short name declared more than once: the declaration meant, where one is meant
    meant = dict(l.split("\t") for l in (HERE / "papers" / "common" / "lean_resolve.tsv").read_text().splitlines()[1:])
    out, ok = {}, True
    for paper in sorted(p for p in (HERE / "papers").iterdir() if (p / "contents.md").exists()):
        files = re.findall(r"\]\(([^)]+\.md)\)", (paper / "contents.md").read_text())
        rows, counts = [], {}
        for f in files:
            if not (paper / f).exists():
                continue
            if not (paper / "statements" / f).exists():
                continue
            title = (paper / f).read_text().splitlines()[0].lstrip("# ").strip()
            for l in (paper / "statements" / f).read_text().splitlines():
                if l.startswith("| ") and not l.startswith("| Identifier") and not l.startswith("|---"):
                    c = [x.strip() for x in l.split("|")[1:-1]]
                    rows.append((f, title, c))
                    k = re.match(r"^(L[0-3]|NA)", c[4]).group(1)
                    counts[k] = counts.get(k, 0) + 1
        claims = ["# Table of statements", "", "This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).", "",
                  "Formal state of the %d statements: %s." % (len(rows), ", ".join("%s: %d" % (k, counts[k]) for k in sorted(counts))),
                  "An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).", "",
                  "| Identifier | Class | Claim | Evidence | Formal state | Chapter |", "|---|---|---|---|---|---|"]
        fmap = ["# Map of formal statements", "", "For every statement of the paper that names a formal declaration: "
                "the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. ", "",
                "| Statement | Declaration | Module |", "|---|---|---|"]
        for f, title, c in rows:
            claims.append("| %s | %s | %s | %s | %s | [%s](%s) |" % (c[0], c[1], c[2], c[3], c[4], title, f))
            for n in dict.fromkeys(NAME.findall(c[3] + " " + c[4])):
                for full, mod in sorted(index.get(n.split(".")[-1], [])):
                    if "." in n:
                        # a name cited with part of its namespace: only the declarations whose full name ends so
                        if not full.endswith("." + n):
                            continue
                    elif n in meant and full != meant[n]:
                        continue
                    fmap.append("| %s | `%s` | `%s` |" % (c[0], full, mod))
        out[paper / "claims.md"] = "\n".join(claims) + "\n"
        out[paper / "formal_map.md"] = "\n".join(fmap) + "\n"
    for p, text in out.items():
        if "--check" in argv:
            if not p.exists() or p.read_text() != text:
                ok = False; print("not in step: %s" % p.relative_to(HERE))
        else:
            p.write_text(text)
    if "--check" not in argv:
        write_counts()
    print("build_paper_tables: %d files %s" % (len(out), "in step" if ok and "--check" in argv else ("written" if "--check" not in argv else "NOT in step")))
    return 0 if ok else 1


def write_counts():
    """The numbers of formal statements in the appendix of formal verification and in an abstract, from the table."""
    for claims in sorted((HERE / "papers").glob("*/claims.md")):
        c = dict(re.findall(r"(L[0-3]|NA): (\d+)", next(l for l in claims.read_text().splitlines() if l.startswith("Formal state of the"))))
        c = {k: c.get(k, "0") for k in ("L3", "L2", "L0", "NA")}
        f = claims.parent / "appendix_formal_verification.md"
        t = f.read_text()
        for k, v in c.items():
            t = re.sub(r"(?m)^(\| %s \|[^|\n]*\| )\d+( \|)" % k, lambda m: m.group(1) + v + m.group(2), t)
        f.write_text(re.sub(r"L3: \d+; L2: \d+; L0: \d+; NA: \d+", "L3: %(L3)s; L2: %(L2)s; L0: %(L0)s; NA: %(NA)s" % c, t))
        f = claims.parent / "front_matter.md"
        f.write_text(re.sub(r"\d+ are verified in full in Lean 4 and \d+ in part", "%(L3)s are verified in full in Lean 4 and %(L2)s in part" % c, f.read_text()))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
