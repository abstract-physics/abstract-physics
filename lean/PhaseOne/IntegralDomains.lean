import Mathlib

/-!
# Domains of integrals for weights on a continuous set

Statements of the four papers of phase one:

* `gaussian_weight_integrable_iff` (a restatement of the library's lemma), `constant_weight_not_integrable`,
  `continuous_weight_integrable_on_box`, `normalized_weight_integral`, `mean_may_not_exist`,
  `correlation_integrable`, `entropy_uniform_box`.
-/

namespace PhaseOne

open MeasureTheory

/-- The Gaussian weight on the line is integrable exactly for a positive parameter. -/
theorem gaussian_weight_integrable_iff (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) ↔ 0 < b :=
  integrable_exp_neg_mul_sq_iff

/-- A constant weight on the whole line is not integrable unless it is nought. -/
theorem constant_weight_not_integrable (c : ℝ) (hc : c ≠ 0) : ¬ Integrable (fun _ : ℝ => c) := by
  intro h
  rw [integrable_const_iff] at h
  rcases h with h | h
  · exact hc h
  · have hfin := h.measure_univ_lt_top
    rw [Real.volume_univ] at hfin
    exact lt_irrefl _ hfin

/-- On a bounded interval every continuous weight is integrable. -/
theorem continuous_weight_integrable_on_box (w : ℝ → ℝ) (hw : Continuous w) (a b : ℝ) :
    IntegrableOn w (Set.Icc a b) :=
  hw.integrableOn_Icc

/-- An integrable weight with non-zero integral, divided by its integral, has integral one. -/
theorem normalized_weight_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : α → ℝ)
    (hZ : ∫ x, w x ∂μ ≠ 0) : ∫ x, w x / ∫ y, w y ∂μ ∂μ = 1 := by
  rw [integral_div, div_self hZ]

/-- The domain of a mean is narrower than the domain of the weight: the weight `1 / (1 + x²)` is
integrable on the line, and the reading `x²` has no mean in it. -/
theorem mean_may_not_exist :
    Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) ∧ ¬ Integrable (fun x : ℝ => x ^ 2 * (1 + x ^ 2)⁻¹) := by
  refine ⟨integrable_inv_one_add_sq, fun h => ?_⟩
  have h1 : Integrable (fun x : ℝ => x ^ 2 * (1 + x ^ 2)⁻¹ + (1 + x ^ 2)⁻¹) := h.add integrable_inv_one_add_sq
  have e : (fun x : ℝ => x ^ 2 * (1 + x ^ 2)⁻¹ + (1 + x ^ 2)⁻¹) = fun _ => (1 : ℝ) := by
    funext x
    have : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h1
  exact constant_weight_not_integrable 1 one_ne_zero h1

/-- A correlation exists where both variances do: if `Q² w` and `Q'² w` are integrable for a non-negative
weight `w`, so is `Q Q' w` (measurability of the product assumed). -/
theorem correlation_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} (w Q Q' : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : Integrable (fun x => Q x ^ 2 * w x) μ)
    (h2 : Integrable (fun x => Q' x ^ 2 * w x) μ)
    (hm : AEStronglyMeasurable (fun x => Q x * Q' x * w x) μ) :
    Integrable (fun x => Q x * Q' x * w x) μ := by
  refine Integrable.mono' (h1.add h2) hm (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x), abs_mul]
  simp only [Pi.add_apply]
  have h := abs_nonneg (Q x)
  have h' := abs_nonneg (Q' x)
  have e1 : Q x ^ 2 = |Q x| ^ 2 := (sq_abs _).symm
  have e2 : Q' x ^ 2 = |Q' x| ^ 2 := (sq_abs _).symm
  rw [e1, e2]
  nlinarith [sq_nonneg (|Q x| - |Q' x|), hw x, mul_nonneg (sq_nonneg (|Q x| - |Q' x|)) (hw x)]

/-- The entropy of a continuous weight is relative to the measure: the uniform density on a box of
length `L` has the entropy `log L`, which changes with the unit of length and is negative for `L < 1`. -/
theorem entropy_uniform_box (L : ℝ) (hL : 0 < L) :
    ∫ _x in (0 : ℝ)..L, Real.negMulLog (1 / L) = Real.log L := by
  rw [intervalIntegral.integral_const, Real.negMulLog, smul_eq_mul, one_div, Real.log_inv]
  field_simp
  ring

end PhaseOne
