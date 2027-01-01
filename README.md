# Abstract Physics

Four papers on the theory of Abstract Physics and one topical paper, with the formal proofs and the computations that the papers cite.

Author: Zhoumin Xie (ORCID 0000-0002-9361-1358).

Archived at Zenodo, the whole collection: version 1.0, [doi:10.5281/zenodo.25860076](https://doi.org/10.5281/zenodo.25860076); all versions, [doi:10.5281/zenodo.25860075](https://doi.org/10.5281/zenodo.25860075).

| Paper | DOI |
|---|---|
| Abstract Physics I: Foundations | [10.5281/zenodo.25860444](https://doi.org/10.5281/zenodo.25860444) |
| Abstract Physics II: Classical Physics | [10.5281/zenodo.25860476](https://doi.org/10.5281/zenodo.25860476) |
| Abstract Physics III: Quantum Physics | [10.5281/zenodo.25860512](https://doi.org/10.5281/zenodo.25860512) |
| Abstract Physics IV: Shared Structures and Correspondences | [10.5281/zenodo.25860551](https://doi.org/10.5281/zenodo.25860551) |
| Abstract Physics Topics I: Arithmetic Structures in Electromagnetic Systems | [10.5281/zenodo.25860556](https://doi.org/10.5281/zenodo.25860556) |

## The papers

| | Paper | Folder |
|---|---|---|
| I | Abstract Physics I: Foundations | `papers/foundations/` |
| II | Abstract Physics II: Classical Physics | `papers/classical-physics/` |
| III | Abstract Physics III: Quantum Physics | `papers/quantum-physics/` |
| IV | Abstract Physics IV: Shared Structures and Correspondences | `papers/unified-theory/` |
| Topical paper | Abstract Physics Topics I: Arithmetic Structures in Electromagnetic Systems | `papers/arithmetic-tensor-geometry/` |

In each folder: `tex/main.pdf` is the paper and `tex/supplement.pdf` its supplement (the table of statements and the map of formal statements); `tex/main.tex` is the LaTeX source (class article), built from the chapter files in the folder; `manuscript.md` is the whole paper in one text file; `contents.md` lists the chapters in the order of reading.

Papers II, III and IV rest on Paper I and each restates what it uses, so that the argument of each can be followed alone; some proofs are in the paper cited. Paper IV rests on Papers I to III. Papers I to IV are the series Abstract Physics. The topical paper belongs to a second series, Abstract Physics Topics, whose papers each develop one subject from the theory: it joins Abstract Physics with arithmetic tensor geometry and derives results on tensor structures, cycles, electromagnetism, charge and superconductivity; its further physical premises are named in it. It rests on Paper I, uses single statements of Papers II to IV, and rests on three cited works on arithmetic tensor geometry; none of Papers I to IV rests on it. It keeps apart what it proves, what it cites and what follows under a condition.

## How a statement is supported

Every numbered statement (for example I.02.T02) has one class (theorem, conditional theorem, proposition, definition, input, example and so on; see `papers/common/conventions.md`) and one state of formal verification:

| State | Meaning |
|---|---|
| L3 | the formal declarations cited state the whole claim with its hypotheses |
| L2 | part of the claim is formal; the statement says which part is by hand or cited |
| L0 | not formal; proved by hand in the paper, an example, or a result by program |
| NA | a definition, an input or a choice: nothing to prove |

The table of statements of each paper gives, for every statement, its evidence; the map of formal statements gives the module and the full name of every Lean declaration cited.

## Layout

| Path | Content |
|---|---|
| `papers/` | the four papers and the topical paper; `papers/common/` has the conventions, the notation, the index of formal declarations, and the table of statements that appear in more than one paper |
| `lean/` | the formal proofs: one Lake package for Lean 4 with Mathlib, versions pinned in `lean/lean-toolchain` and `lean/lake-manifest.json` |
| `computations/` | the programs (Python, standard library only) and, in `computations/expected/`, their stored outputs |
| `checks/` | programs that check the repository |

## Checking

All programs use the Python standard library only.

| Command, from the root of the repository | What it checks |
|---|---|
| `python3 checks/check_papers.py` | every chapter has numbered sections with titles of their own; every statement cited exists; every formal declaration named is in the index |
| `python3 checks/check_cross_references.py` | every identifier of a statement used in the text or in a table is defined |
| `python3 checks/check_restatements.py` | a statement that appears in two papers has not changed in one of them alone |
| `python3 checks/check_formal_coverage.py` | completeness of the formal verification: every statement has one formal state; every Lean declaration it cites is found in the sources, in a module the build reaches; no placeholder, added axiom or `native_decide`. Writes `papers/common/formal_coverage.md`, with the list of statements that are not formal as worded |
| `python3 checks/check_lean_axioms.py` | automatic test, after `lake build`: Lean prints the axioms of every cited declaration; none depends on more than `propext`, `Classical.choice`, `Quot.sound`. Writes `papers/common/lean_axioms.tsv` |
| `python3 checks/run_computations.py` | every program reproduces its stored output (made with Python 3.9; numbers below 1e-12, which are rounding errors that depend on the version of Python, are compared as zero; about five minutes) |
| `cd lean && lake build` | the formal proofs (needs Lean 4 and the pinned Mathlib; the first build takes a long time, unless the compiled files of Mathlib are first fetched with `lake exe cache get`) |

The check of formal coverage reads the sources; the test of axioms asks the compiled package, and stops when the compiled files are older than the sources. The format test needs the files written by `checks/build_latex.py`, so that program is run first in a fresh copy; the measurement of the printed pages works on macOS only.

`python3 checks/build_paper_tables.py`, `checks/assemble_manuscripts.py` and `checks/build_latex.py` rebuild the tables of statements, the one-file texts and the LaTeX sources from the chapter files (the last needs pandoc and a TeX installation). `checks/check_latex_format.py` tests the format of the result, with a test of itself (`--self-test`), and `checks/make_arxiv_package.py` makes the submission packages.

## What is and is not claimed

Each paper says, chapter by chapter, what is proved, what is conditional, what is only a representation, and what is not shown. The papers report no new measurement; Appendix O of Papers II, III and IV and of the topical paper compares results with classical observations. A comparison with an established result is a comparison of results within a stated domain. The formal proofs were built by the author's tools; no check independent of this repository has been made.

## Licence

The papers (everything in `papers/`) are under the Creative Commons Attribution 4.0 International License (CC BY 4.0): see `papers/LICENSE`. The formal proofs, the programs and the checks are under the Apache License, Version 2.0: see `LICENSE` and `NOTICE`. The packages the formal proofs depend on are fetched by the build and keep their own licences, named in `NOTICE`.

## Role of AI

The ideas, concepts, names and research direction of the theory are due to the author. The detailed derivations, the formal proofs, the programs and the formal text were developed with an AI system (Claude, Anthropic) under the author's direction and reviewed by the author. ChatGPT (OpenAI) was used as an independent reviewer of all five papers; in the topical paper some arguments also arose in exchanges with it. Every finding and contribution was verified before use. Each paper states the role of AI in its section "Role of AI".
