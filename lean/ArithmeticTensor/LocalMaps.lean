import Mathlib

/-!
# Local maps, quotients of readings, and averaging

The topical paper on arithmetic tensor geometry, chapters 2 and 3.

* `descends_iff` — a linear map descends to the quotient by the differences that no selected reading
  sees exactly when it keeps that subspace; the descended map is then unique.
* `swap_average_not_multiplicative` — the swap-invariant average on pairs does not keep products.
* `circle_average_not_multiplicative` — nor does the uniform average over a circle:
  the mean of `(1 + cos θ)²` is `3/2`, that of `1 + cos θ` is `1`.
* `average_multiplicative_iff_constant` — for finitely many values with positive weights of total
  one, the mean of the square is the square of the mean exactly when the values are equal.
-/

namespace ArithmeticTensor

open Real

theorem descends_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ V)
    (U : V →ₗ[ℝ] V) :
    (∃! Ubar : V ⧸ N →ₗ[ℝ] V ⧸ N, Ubar ∘ₗ N.mkQ = N.mkQ ∘ₗ U) ↔ N ≤ N.comap U := by
  constructor
  · rintro ⟨Ubar, hU, -⟩ v hv
    have := congrArg (fun L => L v) hU
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at this
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hv, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero N).mp this.symm
  · intro h
    refine ⟨N.mapQ N U h, ?_, ?_⟩
    · ext v
      simp
    · intro W hW
      apply Submodule.linearMap_qext
      rw [hW]
      ext v
      simp

theorem swap_average_not_multiplicative :
    let M : ℝ × ℝ → ℝ := fun z => (z.1 + z.2) / 2
    let u : ℝ × ℝ := (1, 0)
    M (u.1 * u.1, u.2 * u.2) = 1 / 2 ∧ M u ^ 2 = 1 / 4 ∧ M (u.2, u.1) = M u := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem circle_average_not_multiplicative :
    (∫ θ in (0 : ℝ)..(2 * π), (1 + Real.cos θ) ^ 2) / (2 * π) = 3 / 2 ∧
      (∫ θ in (0 : ℝ)..(2 * π), (1 + Real.cos θ)) / (2 * π) = 1 := by
  have hpi : (2 * π) ≠ 0 := by positivity
  constructor
  · have h : ∀ θ : ℝ, (1 + Real.cos θ) ^ 2 = 1 + 2 * Real.cos θ + Real.cos θ ^ 2 := fun θ => by ring
    simp_rw [h]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    · simp
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_add, integral_cos]
    · simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem average_multiplicative_iff_constant {ι : Type*} [Fintype ι] (t x : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1) :
    ∑ i, t i * x i ^ 2 = (∑ i, t i * x i) ^ 2 ↔ ∀ i, x i = ∑ j, t j * x j := by
  set μ := ∑ j, t j * x j with hμ
  have hvar : ∑ i, t i * (x i - μ) ^ 2 = ∑ i, t i * x i ^ 2 - μ ^ 2 := by
    have : ∀ i, t i * (x i - μ) ^ 2 = t i * x i ^ 2 - 2 * μ * (t i * x i) + μ ^ 2 * t i := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hμ]
    ring
  constructor
  · intro h i
    have h0 : ∑ i, t i * (x i - μ) ^ 2 = 0 := by rw [hvar, h]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (ht j).le (sq_nonneg _)).mp h0 i
      (Finset.mem_univ i)
    have : (x i - μ) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h (ne_of_gt (ht i))
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro h
    have h0 : ∑ i, t i * (x i - μ) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i]
      simp
    rw [hvar] at h0
    linarith

end ArithmeticTensor
