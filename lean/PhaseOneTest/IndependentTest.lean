import PhaseOne.IndependentTest

namespace PhaseOneTest

open PhaseOne

/-- The field of a source as the sum of its two components. -/
theorem test_additive_account_agrees_linear (c₁ c₂ : ℝ) (h₁ : c₁ = (3 : ℝ) + 4) (h₂ : c₂ = (1 : ℝ) + 2) :
    c₁ + c₂ = ((3 : ℝ) + 1) + (4 + 2) :=
  additive_account_agrees_linear (AddMonoidHom.fst ℝ ℝ + AddMonoidHom.snd ℝ ℝ) (3, 4) (1, 2) c₁ c₂ h₁ h₂

theorem test_exact_exterior :
    ((1 : ℝ) / Real.sqrt (2 ^ 4 - 1 ^ 2)) / Real.sqrt (1 + ((1 : ℝ) / Real.sqrt (2 ^ 4 - 1 ^ 2)) ^ 2) = 1 / 2 ^ 2 :=
  exact_exterior 1 2 (by norm_num)

theorem test_flux_additive : (1 : ℝ) / 3 ^ 2 + 2 / 3 ^ 2 = (1 + 2) / 3 ^ 2 := flux_additive 1 2 3

theorem test_gradient_not_additive :
    (1 : ℝ) / Real.sqrt (2 ^ 4 - 1 ^ 2) + 1 / Real.sqrt (2 ^ 4 - 1 ^ 2) < 2 * 1 / Real.sqrt (2 ^ 4 - (2 * 1) ^ 2) :=
  gradient_not_additive 1 2 (by norm_num) (by norm_num)

theorem test_ratio_of_gradients :
    ((2 * 1 / Real.sqrt ((2 : ℝ) ^ 4 - (2 * 1) ^ 2)) / (2 * 1 / Real.sqrt ((2 : ℝ) ^ 4 - 1 ^ 2))) ^ 2
      = ((2 : ℝ) ^ 4 - 1 ^ 2) / (2 ^ 4 - 4 * 1 ^ 2) :=
  ratio_of_gradients 1 2 (by norm_num) (by norm_num)

/-- At `r = 10` and `κ = 1` the squared ratio exceeds one by at most a thousandth. -/
theorem test_agreement_region : ((10 : ℝ) ^ 4 - 1 ^ 2) / (10 ^ 4 - 4 * 1 ^ 2) - 1 ≤ 1 / 1000 :=
  agreement_region 1 10 (1 / 1000) (by norm_num) (by norm_num) (by norm_num)

theorem test_mean_relative_displacement (v₁ v₂ : ℝ) :
    ((1 : ℝ) + v₁ * 2 + 3 * 2 ^ 2 / 2) - (v₂ * 2 + 5 * 2 ^ 2 / 2) = (1 + (3 - 5) * 2 ^ 2 / 2) + (v₁ - v₂) * 2 :=
  mean_relative_displacement 1 v₁ v₂ 3 5 2

theorem test_variance_relative_displacement : ((7 : ℝ) - 2 * 0 + 7) * 3 ^ 2 = 2 * 7 * 3 ^ 2 :=
  variance_relative_displacement 7 7 0 7 3 rfl rfl rfl

theorem test_kernel_shortfall : (1 : ℝ) / 2 ^ 2 < 1 / Real.sqrt (2 ^ 4 - 1 ^ 2) :=
  kernel_shortfall 1 2 (by norm_num) (by norm_num)

theorem test_kernel_ratio : (((1 : ℝ) / Real.sqrt (2 ^ 4 - 1 ^ 2)) / (1 / 2 ^ 2)) ^ 2 = 2 ^ 4 / (2 ^ 4 - 1 ^ 2) :=
  kernel_ratio 1 2 (by norm_num) (by norm_num)

/-- With `β = 1`, `E₀ = 50` at `N = 1`: the rate is `-51.5` and the entropy part `-1.5`. -/
theorem test_rate_slow_body :
    HasDerivAt (fun x : ℝ => -((1 : ℝ) * 50 * x) - 3 / 2 * Real.log x) (-((1 : ℝ) * 50) - 3 / (2 * 1)) 1 :=
  rate_slow_body 1 50 1 (by norm_num)

theorem test_entropy_part_slow_body :
    HasDerivAt (fun x : ℝ => (-((1 : ℝ) * 50 * x) - 3 / 2 * Real.log x) + 1 * (50 * x + 3 / (2 * 1)))
      (-(3 / (2 * 1))) 1 :=
  entropy_part_slow_body 1 50 1 (by norm_num) (by norm_num)

end PhaseOneTest
#print axioms PhaseOne.additive_account_agrees_linear
#print axioms PhaseOne.exact_exterior
#print axioms PhaseOne.flux_additive
#print axioms PhaseOne.gradient_not_additive
#print axioms PhaseOne.ratio_of_gradients
#print axioms PhaseOne.agreement_region
#print axioms PhaseOne.mean_relative_displacement
#print axioms PhaseOne.variance_relative_displacement
#print axioms PhaseOne.kernel_shortfall
#print axioms PhaseOne.kernel_ratio
#print axioms PhaseOne.rate_slow_body
#print axioms PhaseOne.entropy_part_slow_body
