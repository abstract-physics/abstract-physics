# Statements, verification and the role of AI

## The numbered statements and how to read them

Each chapter opens with its equation and shows its main results, others being named in a sentence; the statements in full, with their conditions, proofs and formal declarations, are in Appendix A, section by section. A numbered statement carries the paper, the chapter, a letter for its class (F a basic form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number. A statement marked *formal* has been verified in Lean 4, in full or, where marked *formal in part*, for the part named; *formal at a point* and *formal in a model* are cases of *formal in part*, in which the formal part concerns values at one point or one model. The Supplemental Material lists every statement with its evidence and the formal declarations. Where a statement restates one of Paper I, its section of Appendix A names the chapter or the statements of Paper I at its beginning; the pairs are listed in the file `papers/common/restatements.tsv` of the repository.

Chapters 1 and 11 assemble material of the other chapters and prove little of their own.

**Principal and supporting statements.** The principal results rest on the following statements, which can be read first. One geometry for the kinematic and the static gravitational branch: II.02.T06, II.03.T06, II.03.T07, II.03.T08; kinematics from reciprocity and closure: II.02.T01, II.02.C01, II.02.C02, II.02.T02, II.02.T05, II.02.C03; gravitation as a property of readings: II.03.T02, II.03.T01, II.03.T05, II.03.C01; the field equations and the balances: II.06.T01, II.06.C01, II.06.T04, II.06.T06, II.07.T01, II.07.T03, II.07.T04; mechanics: II.04.T02, II.04.T01, II.05.T04; equilibrium and the laws of thermodynamics: II.08.C01, II.08.C02, II.09.T01, II.10.C01, II.10.T02, II.10.C05, II.10.T03, II.10.C08. The other numbered statements are supporting material: definitions, examples and counterexamples, statements of detail, and comparisons. A statement of detail holds within the range and under the conditions that it names. A comparison with an established result compares results only, within the stated domain, and is not a verdict on either side.

## Derivations from individuals and from collective rules

Derivations that start from collective rules are retained beside those that start from individuals: the Gibbs form is obtained from a principle of selection (II.08.C01) and appears again, for mean occupations, as the form of the strictly positive occupations at which the rate of $\sum_af_a\ln f_a$ is zero under a collision equation, when number, momentum, energy and their linear combinations are the only quantities that the collisions conserve (II.08.C06); detailed balance is assumed in one model (II.08.C02) and derived, for the kernel of one joint step, in another (II.10.C02).

## Known results and existing work

Most of the equations derived here have the form of those of established classical physics, and they are named as such where they appear: the Lorentz transformations along one direction (chapter 2); Einstein's equation with a cosmological constant (chapter 3); the equations of Newton, Euler–Lagrange, Hamilton and Hamilton–Jacobi, and Liouville's theorem (chapters 4, 5); Maxwell's equations, the Lorentz force and the Poynting flux (chapters 6, 7); the Gibbs weights and Boltzmann's theorem on the functional of the collision equation (chapter 8); the laws of thermodynamics (chapters 9 and 10). Established theory is a comparison and not the standard by which a result is admitted here.

What this paper adds is an account of the premises on which each equation rests within one foundation:

- the characteristic constant defined without velocity, from the closure of a family of maps written in frequency and wave number (II.02.T05);
- universality of free fall from one energy reading with one clock rate and one constant $c_*$ (II.03.T02), kept separate from the field equation;
- the inventory of premises: one list of the principal constitutive choices (II.01.H01) and one set of tables of constants, signs and readings (Appendix A.11);
- finite-model counterparts of the laws of thermodynamics, with each premise stated (chapter 10).

The original publications are given in Appendix A under *Known results* and in the references. No priority is claimed for the results named as known. Many of the other statements are elementary or standard; the contribution here is their place in one foundation, the statement of the premises of each, and their formal verification.

## Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by both.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program used for the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.
