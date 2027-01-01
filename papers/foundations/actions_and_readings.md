# Actions and observable equivalence

*Paper I, chapter 1.*

## 1. Two actions that agree on a class of objects

$$AG=BG\ \ (G\in K)\quad\Longrightarrow\quad o(AG)=o(BG)\ \ (G\in K,\ \text{every map }o) . \qquad\text{(I.01.T02)}$$

$A$ and $B$ are two distinct actions, $G$ is an object, $AG$ and $BG$ are the outcomes, $K$ is a class of objects and $o$ is any map of the outcomes; in this chapter the letter $K$ denotes the class, and in chapter 2 the source of the second principle. No observation of the outcomes on an object of the class distinguishes the two actions.

This is the first principle, $AG\doteq BG$ with $A\neq B$, asserted over a class and with equality of the outcomes. Where a weaker equivalence is declared by a map of observation, the agreement is that of the declared observation (section 1.3). For a total action, write $A\sim_KB$ when $AG=BG$ for every $G\in K$. The relation is an equivalence of actions, and its classes act on the objects of the class by

$$[A]\,G=AG ,$$

faithfully: two classes with the same outcome on every object of $K$ are equal. The two distinct actions are thereby replaced by one class. For $K\subseteq K'$ the assertion on $K'$ implies that on $K$, so the larger class gives the stronger statement. For a partial action the same holds for the actions that are defined on every object of $K$. The class must be specified independently of the equality; a class obtained from the equality itself gives the assertion no content; which classes are admissible is open (I.01.Q01).

## 2. Action, object and outcome

The operation by which an action acts on an object, taken binary and single-valued, has two inputs and one output (I.01.D01):

$$c:S\times M\rightharpoonup N,\qquad AG=c(A,G),$$

with $S$ the type of actions, $M$ of objects, $N$ of outcomes, and $c$ a partial map on a specified domain of admissibility. An instance of the first principle is a triple $(A,B,G)$ with $AG$ and $BG$ both defined, $AG=BG$ and $A\neq B$ (I.01.D02). The form requires no primitive time, space, derivative, linearity, associativity, commutativity, unit, inverse or scalar field, and one element may stand in the place of an action in one instance and of an object in another. The combination $c$ need not be associative, while the composition of the partial maps of objects that actions induce is associative wherever it is defined (I.01.T01, I.01.X01).

## 3. Readings and realizations

A reading is a map from outcomes to values (I.01.D04); the value itself is also called the reading, and the map is then called the readout. Where physical equivalence is weaker than equality, a map of observation $o$ is declared and the first principle reads $o(AG)=o(BG)$; this is the same definition for the action $o\circ c$ (I.01.D03). A realization consists of a mathematical representation, which preserves the specified operations on their domains, and a physical interpretation (I.01.D06). The definition proposed here for its mathematical part is a map $f=(f_S,f_M,f_N)$ between two structures of actions, which sends a defined outcome to the defined outcome of the images (I.01.D07); it preserves agreement (I.01.T03):

$$AG=BG\ \Longrightarrow\ f_S(A)\,f_M(G)=f_S(B)\,f_M(G) .$$

It preserves an instance when the images of the two actions stay distinct, and it reflects instances when $f_N$ and $f_S$ are injective and $f$ reflects definedness. A realization that preserves and reflects instances is called faithful.

Appendix A.1 gives the proofs, the definition of equivalent realizations (I.01.D06), and a map that preserves one instance and fails to reflect another (I.01.X02).
