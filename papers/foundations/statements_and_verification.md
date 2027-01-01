# Statements, verification and the role of AI

## The numbered statements

A numbered statement carries the paper, the chapter, a letter for its class (F a basic form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number; a number that is missing is not in use. A statement marked *formal* has been verified in Lean 4, in full or, where marked *formal in part*, for the part named. A part described as proved by hand has a conventional written proof that is not formalized. Where a statement marked *formal* gives only the names of declarations, the formal proof is its proof. The Supplemental Material lists every statement with its evidence and the formal declarations.

## The connections made in the paper

Five connections are made; the table states each of them and the chapters in which it is made, and its last row names the register that collects them.

| Connection | What is shown | Chapters |
|---|---|---|
| From action to dynamics | if equivalent objects have equivalent images, the action descends to classes; this one result covers equality transformations, the projection of scale, and evolution across representations | 3 (descent along a map), 6 (evolution on a quotient), 16, 18 |
| From constitutive relations to mechanics and fields | in a differentiable integrable branch the response is $dS$; the second principle is equivalent to stationarity under stated conditions; the original relation is retained where these fail | 4, 5, 7, 8 |
| From geometry to physical actions | readings of time, space and scale; when a parameter represents time, a label a position, a family a change of scale | 6, 7, 9, 10, 11, 12 |
| From quantum action to statistics | amplitudes and the space of a state before composition; restriction to a subsystem; sectors of exchange | 14, 15 |
| Shared classical and quantum statistics | in a shared diagonal basis $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$; changes of weights and of energy structure separated | 13, 15 |
| Register | the forms, the choices and the inputs, with the results that rest on them | 22 |

Chapters 1 and 2 supply the two principles, and chapters 19 and 20 the comparison at finite resolution and the variation at zero reading; they are used by the connections and have no row of their own. Chapters 17 and 21 are partial: each states exactly what is proved and what remains open. Chapter 1 leaves one question open (which classes of objects are admissible as scopes), and chapter 2 leaves one open (I.02.Q01, the reason for the quadratic form).

## Known results

Established theory is used here as a comparison and not as the standard by which a result is admitted. Where a statement of this paper is a known result of mathematics, it is named as known, with its reference: the spectral theorem and the unitary group of a self-adjoint operator (chapters 6 and 14), the theorem on periods of closed one-forms (chapter 4), the decomposition of a completely reducible action (chapter 14), the comparison theorems of arithmetic tensor geometry (chapter 21, cited from a preprint and not verified). The inequality behind the minimum of the free energy is the classical one of Gibbs (1902) and of Klein (1931). The update rule singled out in chapter 15 is the projection rule of Lüders (1951), for non-degenerate outcomes that of von Neumann (1932), here obtained from two conditions on operations; the bound on correlations there is the inequality of Clauser et al. (1969), and the criterion of entanglement for mixed states is the necessary condition of the partial transpose, due to Peres (1996) and Horodecki et al. (1996). The construction of a space from a state in chapter 14 is that of Gelfand and Naimark (1943) and Segal (1947). The transformations of the hyperbolic branch of chapter 12 have the form of the Lorentz transformations along one direction, obtained from reciprocity and closure as in the derivations that go back to von Ignatowsky (1910); the field equation there has the form of Einstein's with a cosmological constant, and the route to it from a relation on horizons, which is in Paper II, is of the kind given by Jacobson (1995). The relation of chapter 2 between a first-order and a second-order equation is, for functions of one variable, the classical passage between a linear equation and its Riccati equation. What is new is not these facts but the place they take: each is obtained or, where so marked, cited inside one language of actions, with the conditions under which it holds stated and tested at their limits.

The original publications are given in Appendix A under *Known results* and in the references. No priority is claimed for the results named as known. Many of the other individual statements are elementary or standard in mathematics (factorization through a quotient, the composition of induced maps, Lagrange multipliers, unique factorization, the identity for a variance, the state without phases between sectors); what is offered here is their arrangement in one language, the conditions of each, and their formal verification.

## Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by the author and the AI system.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program of the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.
