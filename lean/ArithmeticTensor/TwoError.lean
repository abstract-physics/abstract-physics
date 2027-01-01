import ArithmeticTensor.Evaluations

/-!
# The two-error estimate: the steps proved here

The topical paper on arithmetic tensor geometry, chapter 7. The inequality (D) of the chapter is a cited result; these are the steps from it.

* `entropy_le_log_card` — the entropy of weights of total one on `m` classes is at most `log m`.
* `two_error_from_D` — from (D), the bounds of the two correction terms by the cost of moving all
  legs to one point, and the bound of the entropy of three classes: equation (1.1) of the cited work.
* `asymptotic_lower_bound` — the consequence for powers: if both error fractions tend to zero, the
  value per copy of the approximants is eventually above `w - ε` for every `ε > 0`.
-/

namespace ArithmeticTensor

open Real Finset Filter

theorem entropy_le_log_card {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i = 1) : ∑ i, Real.negMulLog (t i) ≤ Real.log (Fintype.card ι) := by
  have h := soft_variational 1 one_pos (fun _ => (0 : ℝ)) t ht hsum
  simpa [soft] using h

theorem two_error_from_D (α β d KL KG Δ h diam logD c3 : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hΔ : 0 ≤ Δ) (hD : (1 - α - β) * d ≤ α * KL + β * KG + Δ * h)
    (hKL : KL ≤ diam * logD) (hKG : KG ≤ diam * logD) (hh : h ≤ c3) :
    (1 - α - β) * d ≤ (α + β) * (diam * logD) + Δ * c3 := by
  nlinarith [mul_le_mul_of_nonneg_left hKL hα, mul_le_mul_of_nonneg_left hKG hβ,
    mul_le_mul_of_nonneg_left hh hΔ]

theorem asymptotic_lower_bound (α β P : ℕ → ℝ) (w c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hα0 : Tendsto α atTop (nhds 0)) (hβ0 : Tendsto β atTop (nhds 0))
    (hbound : ∀ n : ℕ, (1 - α n - β n) * (n * w - P n) ≤ (α n + β n) * (n * c) + C)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, w - ε ≤ P n / n := by
  -- choose δ with 2 δ c ≤ ε / 4 and δ ≤ 1 / 4
  set δ : ℝ := min (1 / 4) (ε / (8 * (c + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδc : δ * c ≤ ε / 8 := by
    have h1 : δ ≤ ε / (8 * (c + 1)) := min_le_right _ _
    have h2 : δ * (8 * (c + 1)) ≤ ε := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have e1 : ∀ᶠ n in atTop, α n < δ := hα0.eventually (gt_mem_nhds hδpos)
  have e2 : ∀ᶠ n in atTop, β n < δ := hβ0.eventually (gt_mem_nhds hδpos)
  have e3 : ∀ᶠ n : ℕ in atTop, 4 * C / ε < n := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop _)
  have e4 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [e1, e2, e3, e4] with n h1 h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  have hb := hbound n
  have hfac : 1 / 2 ≤ 1 - α n - β n := by linarith
  have hC' : 4 * C < ε * n := by
    rw [div_lt_iff₀ hε] at h3
    linarith
  rw [le_div_iff₀ hn]
  by_contra hlt
  rw [not_le] at hlt
  -- then n w - P n > ε n, while the bound gives at most 2 ((α + β) n c + C)
  have hbig : ε * n < n * w - P n := by nlinarith
  have h5 : (1 / 2) * (n * w - P n) ≤ (1 - α n - β n) * (n * w - P n) :=
    mul_le_mul_of_nonneg_right hfac (by nlinarith)
  have h6 : (α n + β n) * (n * c) ≤ 2 * δ * (n * c) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h7 : 2 * δ * (n * c) ≤ ε / 4 * n := by nlinarith
  nlinarith

end ArithmeticTensor
