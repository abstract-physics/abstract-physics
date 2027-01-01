# From first to second order

*Paper I, chapter 2.*

## 1. The quadratic term from the product rule

$$\nabla G=BG\ \Longrightarrow\ \nabla^2G=(DB+B^2)\,G . \qquad\text{(I.02.T02)}$$

$D$ is a derivation of an associative algebra, an additive map with $D(ab)=D(a)\,b+a\,D(b)$; $\nabla$ is an additive map of a module of the algebra with $\nabla(aG)=D(a)\,G+a\,\nabla G$; $B$ is an element of the algebra and $G$ of the module. For functions of one variable the relation reads $G'=XG\Rightarrow G''=(X'+X^2)\,G$.

One differentiation gives the relation, which Appendix A calls the bridge:

$$\nabla^2G=\nabla(BG)=D(B)\,G+B\,\nabla G=(DB+B^2)\,G .$$

No division is used, and $G$ need not be invertible.

## 2. Where the two principles meet

The relation $\nabla G=BG$ is an instance of the first principle when the map $\nabla$ and multiplication by $B$ are distinct actions: the two have the same outcome on $G$. The relation $DB+B^2=K$ is the second principle with $\mathcal L=D$, $\mathcal R=\mathrm{id}$ and $X=B$; this choice is the product realization. Together,

$$\nabla G=BG,\qquad DB+B^2=K\qquad\Longrightarrow\qquad\nabla^2G=KG .$$

The element $X$ of the second principle is then the action $B$ of the first. A solution determines its source (I.04.T04): where $K$ is defined afterwards from the solution chosen, the second principle restricts nothing; it can have content only when the source, or a law for it, is given independently of the solution.

## 3. Recovering the second principle and the first-order relation

From second order to the second principle, $G$ must be cancelled. In the algebra acting on itself, with $DG=BG$ and $G$ invertible, so that $aG=0$ implies $a=0$ (I.02.T03),

$$DB+B^2=K\iff D^2G=KG .$$

From second order to first order, one value suffices. For real functions on the line, with $X$ differentiable, the defect $Y=G'-XG$ of a solution of $G''=(X'+X^2)\,G$ obeys (I.02.T04)

$$Y'=-XY ,$$

so a defect that vanishes at one parameter vanishes at all. In every product realization $(\nabla+B)(\nabla-B)\,G=\nabla^2G-(DB+B^2)\,G$: the second-order relation $\nabla^2G=(DB+B^2)\,G$ is equivalent to the equation $\nabla Y=-BY$ of the defect $Y=\nabla G-BG$, and only the step from one zero to all uses the real line.

Appendix A.2 gives the proofs, the instances of the two principles taken separately, and, for each reverse step, an example in which it fails without its hypothesis (I.02.X03, I.02.X04).
