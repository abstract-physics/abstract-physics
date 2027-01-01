import Mathlib
import AbstractPhysics.AbstractStructure.Action.ScaleWeights

/-!
# Scale pairings

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The family acts on each weight space by the power of the ratio. -/
theorem scaleFamily_mul_projection (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (r : K) (j : ℤ) (hj : j ∈ s) :
    scaleFamily s P r * P j = r ^ j • P j := by
  classical
  unfold scaleFamily
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.smul_mul, hP j hj j hj]; simp
  · intro i hi hne
    rw [Matrix.smul_mul, hP i hi j hj]; simp [hne]
  · intro h'; exact absurd hj h'

/-- A pairing deformed by the family scales, between the weight spaces `i` and `j`, by the power
`i + j` of the ratio. -/
theorem pairing_scales (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (g₀ : Matrix n n K) (r : K)
    (hr : r ≠ 0) (i j : ℤ) (hi : i ∈ s) (hj : j ∈ s) :
    (P i).transpose * ((scaleFamily s P r).transpose * g₀ * scaleFamily s P r) * P j
      = r ^ (i + j) • ((P i).transpose * g₀ * P j) := by
  have e1 := scaleFamily_mul_projection s P hP r j hj
  have e2 : (P i).transpose * (scaleFamily s P r).transpose = r ^ i • (P i).transpose := by
    rw [← Matrix.transpose_mul, scaleFamily_mul_projection s P hP r i hi, Matrix.transpose_smul]
  calc (P i).transpose * ((scaleFamily s P r).transpose * g₀ * scaleFamily s P r) * P j
      = ((P i).transpose * (scaleFamily s P r).transpose) * g₀ * (scaleFamily s P r * P j) := by
        simp only [Matrix.mul_assoc]
    _ = r ^ (i + j) • ((P i).transpose * g₀ * P j) := by
        rw [e1, e2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zpow_add₀ hr]

/-- Sufficiency: if the reference pairing joins only weight spaces of opposite weights, every scale
keeps it. -/
theorem isometry_of_opposite_weights (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (g₀ : Matrix n n K)
    (hopp : ∀ i ∈ s, ∀ j ∈ s, i + j ≠ 0 → (P i).transpose * g₀ * P j = 0) (r : K) (hr : r ≠ 0) :
    (scaleFamily s P r).transpose * g₀ * scaleFamily s P r = g₀ := by
  have split : ∀ M : Matrix n n K, M = ∑ i ∈ s, ∑ j ∈ s, (P i).transpose * M * P j := by
    intro M
    have h1t : ∑ k ∈ s, (P k).transpose = 1 := by
      rw [← Matrix.transpose_sum, h1, Matrix.transpose_one]
    calc M = (∑ i ∈ s, (P i).transpose) * M * (∑ j ∈ s, P j) := by
          rw [h1, h1t, Matrix.one_mul, Matrix.mul_one]
      _ = ∑ i ∈ s, ∑ j ∈ s, (P i).transpose * M * P j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  rw [split ((scaleFamily s P r).transpose * g₀ * scaleFamily s P r)]
  conv_rhs => rw [split g₀]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [pairing_scales s P hP g₀ r hr i j hi hj]
  by_cases h0 : i + j = 0
  · rw [h0, zpow_zero, one_smul]
  · rw [hopp i hi j hj h0, smul_zero]

/-- Necessity: if one ratio none of whose non-zero powers is one keeps the pairing, the pairing joins
only opposite weights. -/
theorem opposite_weights_of_isometry (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (g₀ : Matrix n n K) (r : K)
    (hr : r ≠ 0) (hrm : ∀ m : ℤ, m ≠ 0 → r ^ m ≠ 1)
    (hiso : (scaleFamily s P r).transpose * g₀ * scaleFamily s P r = g₀) :
    ∀ i ∈ s, ∀ j ∈ s, i + j ≠ 0 → (P i).transpose * g₀ * P j = 0 := by
  intro i hi j hj h0
  have h := pairing_scales s P hP g₀ r hr i j hi hj
  rw [hiso] at h
  have h' : (1 - r ^ (i + j)) • ((P i).transpose * g₀ * P j) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  rcases smul_eq_zero.mp h' with hc | hm
  · exact absurd (sub_eq_zero.mp hc).symm (hrm (i + j) h0)
  · exact hm

/-- One action, two pairings: the reciprocal block keeps the pairing that joins the two directions and
deforms the diagonal one. -/
theorem reciprocal_block_two_pairings (r : K) (hr : r ≠ 0) :
    (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).transpose * !![0, 1; 1, 0] * !![r, 0; 0, r⁻¹]
        = !![0, 1; 1, 0] ∧
    (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).transpose * !![1, 0; 0, -1] * !![r, 0; 0, r⁻¹]
        = !![r ^ 2, 0; 0, -(r⁻¹) ^ 2] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- Necessity from all ratios: over an infinite field (roots of unity allowed), a pairing kept at every
ratio of an infinite set of non-zero ratios has no block between weights that are not opposite. -/
theorem opposite_weights_of_isometry_on (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (g₀ : Matrix n n K)
    (hiso : ∀ r ∈ S, (scaleFamily s P r).transpose * g₀ * scaleFamily s P r = g₀) :
    ∀ i ∈ s, ∀ j ∈ s, i + j ≠ 0 → (P i).transpose * g₀ * P j = 0 := by
  classical
  intro i hi j hj h0
  set B := (P i).transpose * g₀ * P j with hB
  have key := laurent_matrix_coefficients_zero_on S hS hS0 ({0, i + j} : Finset ℤ)
    (fun k => if k = 0 then -B else B) (fun r hr => by
      have h := pairing_scales s P hP g₀ r (hS0 r hr) i j hi hj
      rw [hiso r hr] at h
      rw [Finset.sum_pair (Ne.symm h0)]
      simp only [if_true, zpow_zero, one_smul, if_neg h0]
      rw [← hB] at h
      rw [← h]
      exact neg_add_cancel B)
  have := key (i + j) (by simp)
  simpa [h0] using this

/-- A simultaneous change of basis of the form and of the action does not alter isometry. -/
theorem isometry_basis_change (F g S Si : Matrix n n K) (hS : S * Si = 1)
    (h : F.transpose * g * F = g) :
    (Si * F * S).transpose * (S.transpose * g * S) * (Si * F * S) = S.transpose * g * S := by
  have hT : Si.transpose * S.transpose = 1 := by
    rw [← Matrix.transpose_mul, hS, Matrix.transpose_one]
  calc (Si * F * S).transpose * (S.transpose * g * S) * (Si * F * S)
      = S.transpose * F.transpose * (Si.transpose * S.transpose) * g * (S * Si) * F * S := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = S.transpose * (F.transpose * g * F) * S := by
        rw [hT, hS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = S.transpose * g * S := by rw [h]

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

open Finset

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {K : Type*} [Field K]

/-- For a linear aggregation `A`, the kernel is kept by every member of the family exactly when it is
kept by every projection: the aggregation then respects the decomposition by weights. -/
theorem kernel_invariant_iff_projections [Infinite K] (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (A : Matrix m n K) :
    (∀ r : K, r ≠ 0 → ∀ x : n → K, A.mulVec x = 0 → A.mulVec ((scaleFamily s P r).mulVec x) = 0)
      ↔ ∀ k ∈ s, ∀ x : n → K, A.mulVec x = 0 → A.mulVec ((P k).mulVec x) = 0 := by
  constructor
  · intro h k hk x hx
    funext a
    have hall : ∀ r : K, r ≠ 0 → ∑ j ∈ s, (A.mulVec ((P j).mulVec x)) a * r ^ j = 0 := by
      intro r hr
      have := congrFun (h r hr x hx) a
      unfold scaleFamily at this
      rw [Matrix.sum_mulVec, Matrix.mulVec_sum] at this
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact laurent_coefficients_zero s (fun j => (A.mulVec ((P j).mulVec x)) a) hall k hk
  · intro h r _ x hx
    unfold scaleFamily
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, h k hk x hx, smul_zero]

/-- Where closure fails: the sum of the two components is the same for `(1, 0)` and `(0, 1)`, and after
the reciprocal block it is `r` and `r⁻¹`. -/
theorem aggregation_not_closed (r : K) :
    ((1 : K) + 0 = 0 + 1) ∧
    ((!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec ![1, 0] 0
        + (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec ![1, 0] 1 = r) ∧
    ((!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec ![0, 1] 0
        + (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec ![0, 1] 1 = r⁻¹) := by
  refine ⟨by ring, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For a linear aggregation and a linear map, equal aggregates stay equal exactly when the kernel of
the aggregation is invariant. -/
theorem equal_aggregates_iff_kernel (A : Matrix m n K) (F : Matrix n n K) :
    (∀ x y : n → K, A.mulVec x = A.mulVec y → A.mulVec (F.mulVec x) = A.mulVec (F.mulVec y))
      ↔ ∀ x : n → K, A.mulVec x = 0 → A.mulVec (F.mulVec x) = 0 := by
  constructor
  · intro h x hx
    have := h x 0 (by rw [hx, Matrix.mulVec_zero])
    simpa using this
  · intro h x y hxy
    have h0 := h (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h0
    exact h0

/-- The sum of the two components has no quotient action under the reciprocal block when the ratio is
not its own inverse: no function of the aggregate gives the aggregate of the transformed vector. -/
theorem no_quotient_action (r : K) (hr : r ≠ r⁻¹) :
    ¬ ∃ U : K → K, ∀ x : Fin 2 → K,
      (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec x 0
        + (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec x 1 = U (x 0 + x 1) := by
  rintro ⟨U, hU⟩
  have h1 := hU ![1, 0]
  have h2 := hU ![0, 1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
  exact hr (h1.trans h2.symm)

end

end AbstractPhysics.AbstractStructure.Action
