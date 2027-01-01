import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Uncertainty bound

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **QM (21):** the inner product of two solutions is constant: its rate vanishes. -/
theorem inner_rate_zero (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ) (φ ψ : E) :
    inner ℂ ((-(Complex.I / a)) • H φ) ψ + inner ℂ φ ((-(Complex.I / a)) • H ψ) = 0 := by
  rw [inner_smul_left, inner_smul_right, hH φ ψ]
  simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **QM (29), the identity:** `⟨x,[A,B]x⟩ = 2 i Im⟨Ax,Bx⟩` for symmetric `A`, `B`. -/
theorem commutator_expectation (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (x : E) :
    inner ℂ x (A (B x) - B (A x)) = (2 * (inner ℂ (A x) (B x)).im : ℝ) * Complex.I := by
  rw [inner_sub_right, ← hA x (B x), ← hB x (A x), ← inner_conj_symm (B x) (A x)]
  exact Complex.sub_conj _

/-- **QM (29):** `|⟨x,[A,B]x⟩| ≤ 2 ‖Ax‖ ‖Bx‖`. -/
theorem commutator_bound (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : E) :
    ‖inner ℂ x (A (B x) - B (A x))‖ ≤ 2 * (‖A x‖ * ‖B x‖) := by
  rw [commutator_expectation A B hA hB x]
  have h1 : |(inner ℂ (A x) (B x)).im| ≤ ‖A x‖ * ‖B x‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_two]
  linarith

/-- **QM (30):** if `[A,B]x = i a x` with `a ≥ 0` and `‖x‖ = 1`, then `a/2 ≤ ‖Ax‖ ‖Bx‖`. -/
theorem canonical_bound (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : E)
    (a : ℝ) (ha : 0 ≤ a) (hx : ‖x‖ = 1) (hc : A (B x) - B (A x) = (Complex.I * a) • x) :
    a / 2 ≤ ‖A x‖ * ‖B x‖ := by
  have h := commutator_bound A B hA hB x
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hx] at h
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    one_mul, Complex.ofReal_one, one_pow, mul_one, norm_one] at h
  norm_num at h
  linarith

/-- Centring: `A − α` is symmetric for symmetric `A` and real `α`. -/
theorem centred_symmetric (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (α : ℝ) :
    (A - (α : ℂ) • LinearMap.id).IsSymmetric := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA x y]

/-- Centring leaves the commutator unchanged: `[A − α, B − β] x = [A, B] x`. With
`centred_symmetric`, the bounds hold for the widths `‖(A − ⟨A⟩)x‖`, `‖(B − ⟨B⟩)x‖`. -/
theorem centred_commutator (A B : E →ₗ[ℂ] E) (α β : ℂ) (x : E) :
    (A - α • (LinearMap.id : E →ₗ[ℂ] E)) ((B - β • (LinearMap.id : E →ₗ[ℂ] E)) x)
        - (B - β • (LinearMap.id : E →ₗ[ℂ] E)) ((A - α • (LinearMap.id : E →ₗ[ℂ] E)) x)
      = A (B x) - B (A x) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
  module

/-- **QM (29)–(30) for the widths:** if `[A, B]x = i a x`, `‖x‖ = 1`, then for all real
`α, β`: `a/2 ≤ ‖(A − α)x‖ ‖(B − β)x‖`. -/
theorem centred_bound (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : E)
    (a : ℝ) (ha : 0 ≤ a) (hx : ‖x‖ = 1) (hc : A (B x) - B (A x) = (Complex.I * a) • x)
    (α β : ℝ) :
    a / 2 ≤ ‖(A - (α : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)) x‖
        * ‖(B - (β : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)) x‖ :=
  canonical_bound _ _ (centred_symmetric A hA α) (centred_symmetric B hB β) x a ha hx
    (by rw [centred_commutator A B α β x]; exact hc)

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
