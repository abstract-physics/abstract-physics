import Mathlib

/-!
# Weighted means

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open Matrix

open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- IV.04.T01. The weighted mean of a finite family commutes with every action of first degree. -/
theorem weighted_mean_affine {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (a b : ℝ) (hw : ∑ i ∈ s, w i ≠ 0) :
    (∑ i ∈ s, w i * (a * x i + b)) / ∑ i ∈ s, w i = a * ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) + b := by
  have e : ∑ i ∈ s, w i * (a * x i + b) = a * ∑ i ∈ s, w i * x i + b * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [e]
  field_simp

/-- A failure case: the mean of two values with equal weights does not commute with squaring. -/
theorem weighted_mean_not_square :
    ((1 : ℝ) * 0 ^ 2 + 1 * 2 ^ 2) / (1 + 1) ≠ (((1 : ℝ) * 0 + 1 * 2) / (1 + 1)) ^ 2 := by norm_num

end

end AbstractPhysics.AbstractStructure.Statistics
