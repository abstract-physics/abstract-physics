import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Entropic response

Node of the theory: `ClassicalPhysics.Thermodynamics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

section

open Matrix Finset

variable {R : Type*} [CommRing R] (Db Dy : R →+ R)
  (hb : ∀ a b, Db (a * b) = Db a * b + a * Db b)

include hb in
/-- CL-T009. Entropy response of the Gibbs state. With `L = log Z`, `B = ∂_β L`,
`S = k (L − β B)`: `∂_β S = −k β ∂_β B = −k β Var(H)`. -/
theorem gibbs_entropy_response (β L k : R) (hβ : Db β = 1) (hk : Db k = 0) :
    Db (k * (L - β * Db L)) = -(k * β * Db (Db L)) := by
  simp only [hb, map_sub, hβ, hk]; ring

include hb in
/-- CL-T009. The entropic component of the generalized force. With `β f_S = ∂_y S / k
= ∂_y L − β ∂_y B`: `∂_β(β f_S) = −β ∂_y ∂_β B = −β ∂_y Var(H)`. -/
theorem gibbs_entropic_force (hc : ∀ a, Dy (Db a) = Db (Dy a)) (β L : R) (hβ : Db β = 1) :
    Db (Dy L - β * Dy (Db L)) = -(β * Dy (Db (Db L))) := by
  simp only [hb, map_sub, hβ, hc]; ring

/-- CL-T009. Free energy: with `E = −B`, `S = k (L − β B)` and `k β T = 1`:
`β (E − T S) = −L`, that is `F = −L/β`. -/
theorem gibbs_free_energy (β L k T B : R) (hT : k * β * T = 1) :
    β * (-B - T * (k * (L - β * B))) = -L := by
  linear_combination (-(L - β * B)) * hT

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics
