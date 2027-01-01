import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Star.Basic

/-!
# Kms relation

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

/-- QU-T013. The boundary relation of an equilibrium state (KMS), algebraic form. Let `τ` be an
additive map with `τ(XY) = τ(YX)` (a trace), and `E`, `Ei` with `Ei E = 1` (`E = e^{−βH}`).
Then `τ(E · A · (E B Ei)) = τ(E · B · A)`: moving `B` through the imaginary parameter `iβ`
exchanges the order of `A` and `B` under the weight `E`. -/
theorem kms_relation {A R : Type*} [Ring A] [AddCommGroup R] (τ : A →+ R)
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (E Ei a b : A) (h : Ei * E = 1) :
    τ (E * a * (E * b * Ei)) = τ (E * b * a) := by
  have e1 : E * a * (E * b * Ei) = (E * a * E * b) * Ei := by noncomm_ring
  rw [e1, hτ, ← mul_assoc, ← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, hτ, mul_assoc]

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
