# Conventions of the papers

These conventions hold in every chapter of Papers I to IV and of the topical papers and are checked by the programs in `checks/`.

## A chapter and its section of Appendix A

Each chapter opens with its equation and shows at most three results, each with its identifier and its condition. The section of Appendix A with the number of the chapter gives the statements in full, with their conditions, proofs, examples and formal declarations, the equations with their domains, and the conditions and open points.

The numbered statements of a chapter, each with its evidence and its state of formal verification, are listed in the paper's table of statements (an appendix, assembled by program from the files of `statements/`).

## Classes of statements

Every numbered statement carries one class.

| Class | Letter in the identifier | Meaning |
|---|---|---|
| Original form | F | a basic form of the theory; not derived |
| Definition | D | fixes a term |
| Theorem | T | proved; the statement says which steps are checked formally, which are by hand and which are cited |
| Proposition | P | proved; the statement says which steps are checked formally and which are by hand; or a table or classification assembled from the statements that it cites (the statement says which) |
| Conditional theorem | C | proved under a condition that is named and not derived |
| Input | I | taken, not derived |
| Choice | H | a selection among alternatives that remain possible |
| Counterexample or example | X | exact, or with its program |
| Numerical result | N | found by computation, not proved |
| Known result | K | a result of the literature, used or compared |
| Open question | Q | asked and not shown |

An identifier has the form `I.03.T02`: paper, chapter, class, number within the chapter. It is never reused. The chapters are numbered in the order of reading.

## Known results

A result of the literature is named as known, with its reference, in the paragraph *Known results* of the section of Appendix A in which it is used.

## Evidence

Each claim points to its evidence by one or more locators.

| Kind | Form of the locator |
|---|---|
| formal statement | the name of the Lean declaration, resolved by `papers/common/lean_index.tsv` to its module and full name |
| program | its name, with the number of its checks and its stored output |
| literature | the entry of the references |

The state of formal verification of a claim is one of L0 (not formalized), L2 (selected lemmas or cases checked; the gap to the claim is said), L3 (the whole claim checked at a fixed revision), NA (outside formal proof). An entry L3 is one for which the declarations cited, read with their types, hypotheses and definitions, state the claim; the note of the statement names them, and the appendix of formal verification gives the rule.

## Standing rules of content

- Established theory is a comparison, not the standard by which a result is admitted.
- Velocity is not used as a basic quantity, and no universal bound of speed is asserted.
- Gravitation is treated as a phenomenon; no independent gravitational force is presupposed.
- No general equivalence of discrete and continuous descriptions is claimed. A correspondence is stated for one family or one branch, under its condition.
- A chosen representation does not make its structure necessary in the theory.
- A result that has not been compared with observation carries no empirical claim.
