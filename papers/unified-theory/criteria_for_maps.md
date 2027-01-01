# Existence of reduced dynamics

*Paper IV, chapter 2.*

## 1. When a reduced evolution exists

$$\exists\,V:\ F\,U=V\,F\quad\Longleftrightarrow\quad\big(\forall\,x,y:\ F(x)=F(y)\ \Rightarrow\ F(Ux)=F(Uy)\big) .\qquad\text{(IV.02.T02)}$$

$F$ is a map of the states of one description onto those of another, $U$ the evolution of the first and $V$ an evolution of the second: a reduced evolution exists exactly when equal images stay equal. The statement is that of Paper I (I.16.T01, I.16.T02). The construction is one line,

$$V(F(x))=F(Ux),$$

which is well defined on the image of $F$ under the condition, and the condition is necessary because $V(F(x))$ depends on $F(x)$ only. For $F$ onto, $V$ is unique, and for a family $U_t$ that composes, the $V_t$ compose as well. A single pair of states whose images are equal before the evolution and different after it shows that no reduced evolution exists.

The relation $F\,U=V\,F$ is an instance of the first principle. The object is the map $F$, and the two actions on maps $H$ between the two sets of states are $H\mapsto H\,U$ and $H\mapsto V\,H$; where the second description has at least two states and $U$ or $V$ is not the identity, these are distinct actions, and they have the same outcome on $F$. (If they agreed on every $H$, the constant maps would give $V=\mathrm{id}$, and the maps that separate two states $U=\mathrm{id}$.)

## 2. Agreement of readings under a map

Let $O_1$, $O_2$ be readings in common units. If a map intertwines the evolutions and preserves the readout, the readings agree at every $t$ at which both evolutions are defined (IV.02.T01, restating I.18.T01):

$$F\,U_t=V_t\,F,\quad O_1=O_2\,F\ \Longrightarrow\ O_1\,U_t=O_2\,F\,U_t=O_2\,V_t\,F .$$

The converse fails (IV.02.X01): two evolutions can differ in a component that is not read, so agreement of the chosen readings at all times does not show that the map intertwines the evolutions, and still less that the two descriptions are equivalent. The converse holds when the readings separate states (IV.02.T08): for a family $O_2^\alpha$ that separates the states of the second description, with $O_1^\alpha=O_2^\alpha F$,

$$O_1^\alpha U_t=O_2^\alpha V_tF\ \text{ for every }\alpha\ \Longrightarrow\ F\,U_t=V_t\,F .$$

## 3. Reduction, embedding and two-way equivalence

A map with the two hypotheses of IV.02.T01 is a *reduction* when it is not one-to-one and an *embedding* when it is one-to-one and not onto. It is a *two-way equivalence* when it has an inverse, on the specified structures or on declared classes of states that no admitted reading separates, and the inverse satisfies the two hypotheses as well. Where only the conclusion of IV.02.T01 is known, for the readings named, the relation is an *equality of selected readings* (IV.02.D01). Of the maps examined in these terms (IV.02.T06), two are two-way: a positive semidefinite matrix $R\ne0$ of size two with its readings of shape and size, and a state of two components with the vector $r$ of its readings, $\rho=\tfrac12(1+r\cdot\sigma)$, $\lvert r\rvert\le1$, with $\sigma$ the Pauli matrices. The projection that forgets the scale, the map from a wave to its mean place and momentum, the map from a state of a mode to its mean amplitude, the removal of a reservoir and the passage to uniform coefficients are reductions, each under a stated condition. None of the maps between two branches of physics is a two-way equivalence.

Appendix A.2 holds the proofs, the thirteen maps with their domains and losses (IV.02.T06), and agreement to a tolerance (IV.02.T05).
