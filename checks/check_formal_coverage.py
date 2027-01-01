#!/usr/bin/env python3
"""Completeness of the formal verification of the papers.

For every numbered statement the tables of statements give a formal state:
L3 (the statement as worded is formal), L2 (formal in part), L0 (by hand or by
program only), NA (a definition, premise, input, cited result, register or open question: nothing to
prove).  This program checks, without building Lean:

1. every statement has exactly one of the four states;
2. every statement in state L3 or L2 names at least one Lean declaration, and
   every name it gives is found as a declaration in the Lean sources of this
   repository (in the module the index gives for it);
3. no source file contains `sorry`, `admit`, an added `axiom` (also a private one), `native_decide`, or `unsafe`,
   `implemented_by`, `extern`, `opaque` (a declaration that the kernel does not check); a cited theorem that is
   missing or changed is found by `check_lean_axioms.py` after the package has been built again;
4. every module that holds a cited declaration is imported by a root file of a
   library that the package builds by default;
5. every statement in state L0 or L2 is listed with what remains by hand.

It writes papers/common/formal_coverage.md (the coverage, paper by paper, and
the list of statements not fully formal) and exits with status 1 when a check
of 1 to 4 fails.  Run from the root of the repository:  python3 -I checks/check_formal_coverage.py
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPERS = [("I", "foundations"), ("II", "classical-physics"),
          ("III", "quantum-physics"), ("IV", "unified-theory"),
          ("ATG", "arithmetic-tensor-geometry")]
STATES = ("L3", "L2", "L0", "NA")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)", re.M)


def rows():
    for num, folder in PAPERS:
        for f in sorted((ROOT / "papers" / folder / "statements").glob("*.md")):
            for line in f.read_text().splitlines():
                c = [x.strip() for x in line.split("|")]
                if len(c) >= 7 and re.match(r"^(I|II|III|IV|ATG)\.\w+\.[A-Z]+\d+$", c[1]):
                    yield num, f.stem, c[1], c[2], c[3], c[4], c[5]


def load_index():
    """short name -> list of (full name, module)."""
    idx = {}
    for line in (ROOT / "papers/common/lean_index.tsv").read_text().splitlines()[1:]:
        p = line.split("\t")
        if len(p) >= 3:
            parts = p[1].split(".")
            for k in range(len(parts)):  # every suffix of the full name names it
                idx.setdefault(".".join(parts[k:]), []).append((p[1], p[2]))
    resolve = {}
    f = ROOT / "papers/common/lean_resolve.tsv"
    if f.exists():
        for line in f.read_text().splitlines()[1:]:
            p = line.split("\t")
            if len(p) >= 2:
                resolve[p[0]] = p[1]
    return idx, resolve


def lean_sources():
    """module name -> text, and module -> set of declared last names."""
    text, names = {}, {}
    for f in (ROOT / "lean").rglob("*.lean"):
        if ".lake" in f.parts:
            continue
        mod = ".".join(f.relative_to(ROOT / "lean").with_suffix("").parts)
        t = f.read_text()
        text[mod] = t
        names[mod] = {m.group(2).split(".")[-1] for m in DECL.finditer(strip_comments(t))}   # a declaration inside a comment is none
    return text, names


def strip_comments(t):
    """The text without comments; block comments of Lean nest."""
    out, depth, i = [], 0, 0
    while i < len(t):
        two = t[i:i + 2]
        if two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif depth:
            if t[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < len(t) and t[i] != "\n":
                i += 1
        else:
            out.append(t[i]); i += 1
    return "".join(out)


def reachable(text):
    """Modules imported, directly or not, by the default targets of the package."""
    lake = (ROOT / "lean/lakefile.toml").read_text()
    m = re.search(r"defaultTargets\s*=\s*\[([^\]]*)\]", lake)
    todo = [x.strip().strip('"') for x in m.group(1).split(",")] if m else []
    seen = set()
    while todo:
        mod = todo.pop()
        if mod in seen or mod not in text:
            continue
        seen.add(mod)
        todo += re.findall(r"^import\s+(\S+)", text[mod], flags=re.M)
    return seen


def main():
    idx, resolve = load_index()
    text, declared = lean_sources()
    built = reachable(text)
    problems = []
    count = {n: dict.fromkeys(STATES, 0) for n, _ in PAPERS}
    open_rows = []
    cited = set()
    all_rows = list(rows())
    named = {r[2]: bool(re.search(r"`[A-Za-z_][\w.']*`", r[5] + " " + r[6])) for r in all_rows}
    for num, chapter, ident, klass, claim, evidence, state in all_rows:
        found = [s for s in STATES if re.search(r"\b%s\b" % s, state)]
        if len(found) != 1:
            problems.append("%s: formal state not one of L3, L2, L0, NA: %r" % (ident, state))
            continue
        st = found[0]
        count[num][st] += 1
        names = re.findall(r"`([^`]+)`", evidence + " " + state)
        names = [n for n in names if re.match(r"^[A-Za-z_][\w.']*$", n)]
        # a restatement is formal through the statement it restates
        restated = [i for i in re.findall(r"\b(?:I|II|III|IV|ATG)\.\w+\.[A-Z]+\d+\b", evidence + " " + state)
                    if i != ident and named.get(i)]
        if st in ("L3", "L2") and not names and not restated:
            problems.append("%s: state %s but no Lean declaration is named" % (ident, st))
        for n in names:
            full = resolve.get(n)
            cands = [c for c in idx.get(n, []) if full is None or c[0] == full]
            if not cands:
                if st in ("L3", "L2"):
                    problems.append("%s: `%s` is not in the index of declarations" % (ident, n))
                continue
            ok = False
            for fullname, mod in cands:
                if mod in declared and fullname.split(".")[-1] in declared[mod]:
                    ok = True
                    cited.add((fullname, mod))
                    if mod not in built:
                        problems.append("%s: `%s` is in module %s, which the default build does not reach" % (ident, n, mod))
                    break
            if not ok:
                problems.append("%s: `%s` not found as a declaration in the Lean sources" % (ident, n))
        if st in ("L0", "L2"):
            open_rows.append((num, ident, klass, st, claim, evidence))
    for mod, t in sorted(text.items()):
        body = strip_comments(t)
        for word in ("sorry", "admit", "native_decide", "sorryAx", "unsafe", "implemented_by", "extern", "opaque", "skipKernelTC"):
            if re.search(r"\b%s\b" % word, body):
                problems.append("module %s contains `%s`" % (mod, word))
        if re.search(r"\+native\b", body):
            problems.append("module %s contains `native_decide` (as an option of decide)" % mod)
        if re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*axiom\s", body):
            problems.append("module %s adds an axiom" % mod)

    out = ["# Coverage of the statements by the formal verification", "",
           "Written by `checks/check_formal_coverage.py`; do not edit by hand.", "",
           "States: L3, the statement as worded is formal in Lean 4; L2, formal in part "
           "(the part is named in the statement and in its row); L0, by hand or by program only; "
           "NA, a definition, premise, input, cited result, register or open question, with nothing to prove (a definition may carry an immediate remark).", "",
           "| Paper | Statements | L3 | L2 | L0 | NA | Formal in whole or in part, of those with something to prove |",
           "|---|---|---|---|---|---|---|"]
    tot = dict.fromkeys(STATES, 0)
    for num, _ in PAPERS:
        c = count[num]
        n = sum(c.values())
        prov = n - c["NA"]
        out.append("| %s | %d | %d | %d | %d | %d | %d of %d |" % (num, n, c["L3"], c["L2"], c["L0"], c["NA"], c["L3"] + c["L2"], prov))
        for s in STATES:
            tot[s] += c[s]
    n = sum(tot.values())
    out.append("| all | %d | %d | %d | %d | %d | %d of %d |" % (n, tot["L3"], tot["L2"], tot["L0"], tot["NA"], tot["L3"] + tot["L2"], n - tot["NA"]))
    out += ["", "Declarations cited by the statements and found in the sources: %d, in %d modules. "
            "Source files read: %d. Placeholders (`sorry`, `admit`), added axioms, `native_decide`: %s." % (
                len(cited), len({m for _, m in cited}), len(text),
                "none" if not any("contains" in p or "adds an axiom" in p for p in problems) else "see the problems below"),
            "", "## Statements not formal as worded", "",
            "| Paper | Identifier | Class | State | Claim | Evidence |", "|---|---|---|---|---|---|"]
    for num, ident, klass, st, claim, evidence in open_rows:
        out.append("| %s | %s | %s | %s | %s | %s |" % (num, ident, klass, st, claim, evidence))
    if problems:
        out += ["", "## Problems", ""] + ["- " + p for p in problems]
    (ROOT / "papers/common/formal_coverage.md").write_text("\n".join(out) + "\n")
    for p in problems:
        print("  " + p)
    print("check_formal_coverage: %d statements; L3 %d, L2 %d, L0 %d, NA %d; %d cited declarations found; %d problems"
          % (n, tot["L3"], tot["L2"], tot["L0"], tot["NA"], len(cited), len(problems)))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
