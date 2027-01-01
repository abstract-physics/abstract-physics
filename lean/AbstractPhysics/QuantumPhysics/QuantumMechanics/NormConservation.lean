import Mathlib

/-!
# Norm conservation

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open MeasureTheory Filter Topology

/-- §9.4: along a solution of `ψ' = −i T ψ` with `T` symmetric on a subspace that contains the
solution, the squared norm has derivative nought. -/
theorem norm_conserved {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ[ℂ] H) (ψ : ℝ → H)
    (D : Submodule ℂ H) (hs : ∀ x ∈ D, ∀ y ∈ D, inner ℂ (T x) y = inner ℂ x (T y))
    (hd : ∀ t, ψ t ∈ D) (hψ : ∀ t, HasDerivAt ψ (-Complex.I • T (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => inner ℂ (ψ t) (ψ t)) (0:ℂ) t := by
  have := (hψ t).inner ℂ (hψ t)
  convert this using 1
  rw [inner_smul_right, inner_smul_left, hs _ (hd t) _ (hd t)]; simp

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
