#!/usr/bin/env python3
"""Run the programs of `computations/` and compare each output with the stored one.

    python3 -I checks/run_computations.py [name-prefix ...]

A program is run with `python3 -I` (standard library only) in its folder.  A program without a stored output
is reported.  Numbers smaller than 1e-12 in an output are rounding errors, which depend on the version of Python
(from 3.12 on the sum of floating-point numbers is compensated); they are compared as zero.  The stored outputs
were made with Python 3.9.  A run that finds no program is a failure.  Standard library only.
"""
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys

TINY = re.compile(r"(?<![\w.])[-+]?\d(?:\.\d+)?e-(?:1[2-9]|[2-9]\d)\b|(?<![\w.])[-+]?0(?:\.0+)?(?:e[-+]00)?(?![\w.])")


def same(a, b):
    return TINY.sub("0", a) == TINY.sub("0", b)

HERE = pathlib.Path(__file__).resolve().parent.parent


def run(p):
    """The problem found with one program, or None."""
    r = subprocess.run([sys.executable, "-I", str(p)], capture_output=True, text=True, cwd=str(p.parent))
    want = HERE / "computations" / "expected" / (p.stem + ".out")
    if r.returncode != 0:
        return "%s: exit code %d" % (p.name, r.returncode)
    if not want.exists():
        return "%s: no stored output to compare with (computations/expected/%s.out)" % (p.name, p.stem)
    if not same(r.stdout, want.read_text()):
        return "%s: output differs from the stored one" % p.name
    return None


def main(argv):
    programs = [p for p in sorted((HERE / "computations").glob("*.py")) if not argv or any(p.name.startswith(a) for a in argv)]
    n = len(programs)
    # each program is a process of its own and writes no file; half of the processors are left free
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) // 2)) as pool:
        bad = [x for x in pool.map(run, programs) if x]
    print("run_computations: %d programs, each compared with its stored output, %d problems" % (n, len(bad)))
    for b in bad:
        print("  " + b)
    if not n:
        print("  no program found")
    return 1 if bad or not n else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
