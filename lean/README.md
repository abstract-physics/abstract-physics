# Formal proofs

One Lake package for Lean 4 with Mathlib. The versions are pinned in `lean-toolchain` and `lake-manifest.json`.

    lake build

The first build compiles Mathlib and takes a long time, unless its compiled files are first fetched with `lake exe cache get`.

## Which declaration supports which statement

For every statement of the papers that names a formal declaration, the file `formal_map.md` in the folder of that paper (`papers/<paper>/formal_map.md`, also in the supplement of the paper) gives the module and the full name of each declaration. `papers/common/lean_index.tsv` lists every declaration of this package with its module.

## Labels in the comments

The comments of the sources carry labels of the research text from which the formal statements were written. They are not the identifiers of the papers and are not needed to read a declaration:

| Label | Meaning |
|---|---|
| `M1-D…`, `M2-T…`, `M3-T…`, `M4-T…` | a definition (D) or theorem (T) of one of four parts of the research text |
| `QU-T…`, `CL-T…` | a theorem of the quantum or of the classical part |
| `EM (n)`, `QM (n)`, `MS (n)`, `DC (n)` | the equation with that number in the electromagnetic, quantum-mechanical, kinematic or deformation part |
| `SR §n` | a section of the part on transformations between descriptions |
| a letter with two digits, such as `P12` or `K04`, sometimes with "st. n" | a group of statements; the program of the same code is in `computations/` |

The statement of the papers that a declaration supports is found through `formal_map.md`, not through these labels.

## Tests

The folders whose names end in `Test` and the modules named `Tests` apply the theorems to instances. They test that the hypotheses can be met; they are not a second proof.
