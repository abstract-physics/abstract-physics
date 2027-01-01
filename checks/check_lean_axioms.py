#!/usr/bin/env python3
"""Automatic test of the formal statements: the axioms of every declaration that the papers cite.

For every Lean declaration named in the tables of statements of the papers, Lean is asked
which axioms its proof depends on.  The test passes when every declaration exists in the compiled
package and depends on no axiom other than the three of Lean's standard library with Mathlib
(`propext`, `Classical.choice`, `Quot.sound`); in particular none depends on `sorryAx`.

The package must have been built (`lake build` in `lean/`); the test stops when the compiled files are
not up to date with the sources (`lake build --no-build`).  Nothing is built or downloaded here:
a file of `#print axioms` commands is written to a temporary folder and run with `lake env lean`.

    python3 -I checks/check_lean_axioms.py        (from the root of the repository)

The result is written to papers/common/lean_axioms.tsv.  Exit status 1 when the test fails.
"""
import importlib.util
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def cited():
    spec = importlib.util.spec_from_file_location("cov", ROOT / "checks/check_formal_coverage.py")
    cov = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cov)
    idx, resolve = cov.load_index()
    text, declared = cov.lean_sources()
    out = {}
    for num, chapter, ident, klass, claim, evidence, state in cov.rows():
        for n in re.findall(r"`([^`]+)`", evidence + " " + state):
            if not re.match(r"^[A-Za-z_][\w.']*$", n):
                continue
            full = resolve.get(n)
            for fullname, mod in idx.get(n, []):
                if (full is None or fullname == full) and mod in declared and fullname.split(".")[-1] in declared[mod]:
                    out.setdefault((fullname, mod), set()).add(ident)   # every declaration of that name
    return out


def main():
    fresh = subprocess.run(["lake", "build", "--no-build"], cwd=ROOT / "lean", capture_output=True, text=True)
    if fresh.returncode != 0:      # the compiled files are older than the sources: the answers would be about another text
        print("check_lean_axioms: the compiled package is not up to date with the sources; run `lake build` in lean/ first")
        return 1
    decls = cited()
    mods = sorted({m for _, m in decls})
    names = sorted(decls)
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "Axioms.lean"
        src.write_text("".join("import %s\n" % m for m in mods)
                       + "".join("#print axioms %s\n" % n for n, _ in names))
        run = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT / "lean",
                             capture_output=True, text=True)
    text = run.stdout + run.stderr
    result, problems = {}, []
    for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text.replace("\n", " ")):
        result[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'(\S+)' does not depend on any axioms", text):
        result[m.group(1)] = set()
    rows = ["declaration\tmodule\taxioms\tcited by"]
    for (n, mod) in names:
        if n not in result:
            problems.append("%s: no answer from Lean (not compiled, or the name is not a constant)" % n)
            continue
        extra = result[n] - STANDARD
        if extra:
            problems.append("%s: depends on %s" % (n, ", ".join(sorted(extra))))
        rows.append("%s\t%s\t%s\t%s" % (n, mod, ", ".join(sorted(result[n])) or "none", ", ".join(sorted(decls[(n, mod)]))))
    (ROOT / "papers/common/lean_axioms.tsv").write_text("\n".join(rows) + "\n")
    quoted = re.search(r"\((\d+) declarations in (\d+) modules, no failure", (ROOT / "papers/foundations/appendix_formal_verification.md").read_text())
    if not quoted or (int(quoted.group(1)), int(quoted.group(2))) != (len(names), len(mods)):
        problems.append("Appendix L of Paper I does not quote %d declarations in %d modules" % (len(names), len(mods)))
    for p in problems[:40]:
        print("  " + p)
    print("check_lean_axioms: %d declarations in %d modules; %d without any axiom; %d problems"
          % (len(names), len(mods), sum(1 for n, _ in names if result.get(n) == set()), len(problems)))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
