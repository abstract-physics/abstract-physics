import AbstractPhysics.AbstractStructure.Dynamics.BracketGeneration
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Algebra.Basic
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
# Canonical mechanics

Node of the theory: `ClassicalPhysics.Mechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Mechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {A : Type*} [CommRing A] (D₁ D₂ : A →+ A)
  (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
  (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
  (hc : ∀ a, D₂ (D₁ a) = D₁ (D₂ a))

/-- CL-T001. Hamilton's equations as the action of the generator on canonical coordinates:
`D_H q = ∂_p H`, `D_H p = −∂_q H`. -/
theorem hamilton_equations (q p H : A) (hq1 : D₁ q = 1) (hq2 : D₂ q = 0)
    (hp1 : D₁ p = 0) (hp2 : D₂ p = 1) :
    (poissonBracket D₁ D₂ h₁ h₂ hc).gen H q = D₂ H ∧
    (poissonBracket D₁ D₂ h₁ h₂ hc).gen H p = -D₁ H := by
  constructor
  · rw [_root_.AbstractPhysics.AbstractStructure.Dynamics.Bracket.gen, poissonBracket_br, hq1, hq2]; ring
  · rw [_root_.AbstractPhysics.AbstractStructure.Dynamics.Bracket.gen, poissonBracket_br, hp1, hp2]; ring

/-- CL-T002. The energy function is conserved by its own generator. -/
theorem energy_conserved (H : A) : (poissonBracket D₁ D₂ h₁ h₂ hc).gen H H = 0 := by
  rw [_root_.AbstractPhysics.AbstractStructure.Dynamics.Bracket.gen, poissonBracket_br]; ring

include hc in
/-- CL-T002. The flow of a Hamiltonian is divergence-free (conservation of phase volume):
`∂_q(∂_p H) + ∂_p(−∂_q H) = 0`. -/
theorem hamiltonian_divergence_free (H : A) : D₁ (D₂ H) + D₂ (-D₁ H) = 0 := by
  rw [map_neg, hc]; ring

end

end AbstractPhysics.ClassicalPhysics.Mechanics

namespace AbstractPhysics.ClassicalPhysics.Mechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

/-- CL-T002. For any bracket, the bracket of two conserved elements is conserved. -/
theorem conserved_bracket {A : Type*} [Ring A] (𝓑 : _root_.AbstractPhysics.AbstractStructure.Dynamics.Bracket A) (H F F' : A)
    (hF : 𝓑.gen H F = 0) (hF' : 𝓑.gen H F' = 0) : 𝓑.gen H (𝓑.br F F') = 0 := by
  have h0l : ∀ x, 𝓑.br 0 x = 0 := fun x => by
    have := 𝓑.add_left 0 0 x
    simpa using this
  have h0r : ∀ x, 𝓑.br x 0 = 0 := fun x => by rw [𝓑.antisymm, h0l, neg_zero]
  rw [𝓑.gen_bracket, hF, hF', h0l, h0r, add_zero]

/-- CL-T002 (c). For any bracket, the product of two conserved elements is conserved. -/
theorem conserved_product {A : Type*} [Ring A] (𝓑 : _root_.AbstractPhysics.AbstractStructure.Dynamics.Bracket A) (H F F' : A)
    (hF : 𝓑.gen H F = 0) (hF' : 𝓑.gen H F' = 0) : 𝓑.gen H (F * F') = 0 := by
  rw [𝓑.gen_mul, hF, hF', zero_mul, mul_zero, add_zero]

end

end AbstractPhysics.ClassicalPhysics.Mechanics

namespace AbstractPhysics.ClassicalPhysics.Mechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

open Matrix

/-- CL-T012. The rigid body. For the equation `L̇ = L × ω` of the angular momentum in the
body frame, the rate of `|L|²/2` is `L · (L × ω) = 0`. -/
theorem rigid_body_momentum (L ω : Fin 3 → ℝ) : L ⬝ᵥ (L ⨯₃ ω) = 0 := dot_self_cross L ω

/-- CL-T012. With `L = I ω`, `I` constant and symmetric, the rate of the energy `ω · I ω / 2`
is `ω · L̇ = ω · (L × ω) = 0`. The statement proved is the identity `ω · (L × ω) = 0`. -/
theorem rigid_body_energy (L ω : Fin 3 → ℝ) : ω ⬝ᵥ (L ⨯₃ ω) = 0 := dot_cross_self L ω

/-- CL-T012. For a symmetric inertia matrix, `d/dt (ω · I ω) = 2 ω · I ω̇`: the two halves of
the rate of the energy agree. -/
theorem rigid_body_energy_rate (I : Matrix (Fin 3) (Fin 3) ℝ) (hI : I.transpose = I)
    (ω ω' : Fin 3 → ℝ) : ω' ⬝ᵥ I *ᵥ ω + ω ⬝ᵥ I *ᵥ ω' = 2 * (ω ⬝ᵥ I *ᵥ ω') := by
  have h : ω' ⬝ᵥ I *ᵥ ω = ω ⬝ᵥ I *ᵥ ω' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hI, dotProduct_comm]
  rw [h]; ring

end

end AbstractPhysics.ClassicalPhysics.Mechanics

namespace AbstractPhysics.ClassicalPhysics.Mechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- CL-T013. The first variation of the integrand of the action, exactly: with
`δH = H_q δq + H_p δp` and `δ(q̇) = D(δq)`,
`δ(p q̇ − H) = δp (q̇ − H_p) − δq (ṗ + H_q) + D(p δq)`. -/
theorem action_variation_identity (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (q p dq dp Hq Hp : R) :
    (dp * D q + p * D dq) - (Hq * dq + Hp * dp)
      = dp * (D q - Hp) - dq * (D p + Hq) + D (p * dq) := by
  rw [hD]; ring

/-- CL-T013. The differential of the Legendre transform: with `p = L_v`,
`δ(p v − L) = v δp − L_q δq`, so `H_p = v` and `H_q = −L_q`. -/
theorem legendre_differential (p v dq dv dp Lq Lv : R) (hp : p = Lv) :
    (dp * v + p * dv) - (Lq * dq + Lv * dv) = v * dp - Lq * dq := by
  rw [hp]; ring

/-- CL-T013. The quadratic case, written without division: for `2L = m v² − 2V` and `p = m v`,
`m · 2(p v − L) = p² + 2 m V`, that is `H = p²/(2m) + V`. -/
theorem legendre_quadratic (m v p V : R) (hp : p = m * v) :
    m * (2 * (p * v) - (m * v * v - 2 * V)) = p * p + 2 * m * V := by
  rw [hp]; ring

/-- CL-T013. The gradient of the Hamilton–Jacobi expression: with commuting derivations and
the chain rule `∂_x [H(q, ∂_x s)] = H_q + H_p ∂_x² s`,
`∂_x (∂_t s + H) = (∂_t ∂_x s + ∂_x² s · H_p) + H_q`. -/
theorem hamilton_jacobi_gradient (Dt Dx : R →+ R) (hc : ∀ a, Dx (Dt a) = Dt (Dx a))
    (s Hs Hq Hp : R) (hchain : Dx Hs = Hq + Hp * Dx (Dx s)) :
    Dx (Dt s + Hs) = (Dt (Dx s) + Dx (Dx s) * Hp) + Hq := by
  rw [map_add, hc, hchain]; ring

/-- CL-T013. Hence the graph `p = ∂_x s` is carried by the flow (`−H_q = ∂_t p + ∂_x p · H_p`
on it) exactly when the gradient of `∂_t s + H` vanishes. -/
theorem hamilton_jacobi_iff (Dt Dx : R →+ R) (hc : ∀ a, Dx (Dt a) = Dt (Dx a))
    (s Hs Hq Hp : R) (hchain : Dx Hs = Hq + Hp * Dx (Dx s)) :
    Dx (Dt s + Hs) = 0 ↔ -Hq = Dt (Dx s) + Dx (Dx s) * Hp := by
  rw [hamilton_jacobi_gradient Dt Dx hc s Hs Hq Hp hchain]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

end

end AbstractPhysics.ClassicalPhysics.Mechanics
