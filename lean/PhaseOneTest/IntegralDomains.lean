import PhaseOne.IntegralDomains

namespace PhaseOneTest

open PhaseOne MeasureTheory

/-- The weight of an oscillator coordinate at parameter three is integrable; at parameter nought it is
not. -/
theorem test_gaussian_weight_integrable_iff :
    Integrable (fun x : ℝ => Real.exp (-3 * x ^ 2)) ∧ ¬ Integrable (fun x : ℝ => Real.exp (-0 * x ^ 2)) :=
  ⟨(gaussian_weight_integrable_iff 3).mpr (by norm_num),
   fun h => absurd ((gaussian_weight_integrable_iff 0).mp h) (lt_irrefl 0)⟩

theorem test_constant_weight_not_integrable : ¬ Integrable (fun _ : ℝ => (2 : ℝ)) :=
  constant_weight_not_integrable 2 (by norm_num)

/-- The same constant weight on the box from `−1` to `4`. -/
theorem test_continuous_weight_integrable_on_box : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc (-1) 4) :=
  continuous_weight_integrable_on_box _ continuous_const (-1) 4

theorem test_normalized_weight_integral :
    ∫ x : ℝ, Real.exp (-3 * x ^ 2) / ∫ y : ℝ, Real.exp (-3 * y ^ 2) = 1 :=
  normalized_weight_integral _ (by rw [integral_gaussian]; positivity)

theorem test_mean_may_not_exist : ¬ Integrable (fun x : ℝ => x ^ 2 * (1 + x ^ 2)⁻¹) :=
  mean_may_not_exist.2

/-- The simplest case: two constant readings on a box with a constant weight. -/
theorem test_correlation_integrable :
    Integrable (fun _x : ℝ => (1 : ℝ) * 2 * 3) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  correlation_integrable (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ => 3) (fun _ => 1) (fun _ => 2)
    (fun _ => by norm_num) (integrable_const _) (integrable_const _)
    (aestronglyMeasurable_const)

/-- A box of length one half: the entropy is `log (1/2)`, which is negative. -/
theorem test_entropy_uniform_box :
    ∫ _x in (0 : ℝ)..(1 / 2), Real.negMulLog (1 / (1 / 2)) = Real.log (1 / 2) ∧ Real.log (1 / 2 : ℝ) < 0 :=
  ⟨entropy_uniform_box (1 / 2) (by norm_num), Real.log_neg (by norm_num) (by norm_num)⟩

end PhaseOneTest

#print axioms PhaseOne.gaussian_weight_integrable_iff
#print axioms PhaseOne.constant_weight_not_integrable
#print axioms PhaseOne.continuous_weight_integrable_on_box
#print axioms PhaseOne.normalized_weight_integral
#print axioms PhaseOne.mean_may_not_exist
#print axioms PhaseOne.correlation_integrable
#print axioms PhaseOne.entropy_uniform_box
