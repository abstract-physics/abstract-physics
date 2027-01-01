import Mathlib
import PhaseOne.CoverageFoundationsCompletion
import PhaseOne.DenseScales
import PhaseOne.IntegralDomains

/-!
# Foundations: formal statements for the remaining steps of derivations

Statements of the paper on the foundations, each for one clause of a numbered statement or one
step of its proof that the other modules of the package left to a written proof. The docstring of
each theorem names the statement and the clause.

## Theorems by statement

* I.05.T07 — `circle_response_closed`, `circle_action_differential`,
  `circle_stationarity_iff_equation`.
* I.05.X04 — `circle_history_has_lift`, `one_constant_for_each_class`.
* I.13.T04 (2) — `covariance_exists_of_measurable`.
* I.13.X01 — `density_without_finite_entropy`.
* I.14.X02 — `min_zero_multiplicity_in_L2`, `min_zero_weight_of_level_zero`.
* I.14.T05 — `multiplicationDomain`, `multiplicationOperator`, `multiplicationOperator_ae`,
  `multiplication_by_coordinate_continuous_type`, `multiplication_by_min_zero_mixed_type`.
* I.14.X03 — `siteSpin`, `totalSpin`, `total_spin_square_is_quadInv`,
  `total_spin_commutes_with_permutations`, `mixed_block_is_two_copies`,
  `built_from_action_acts_on_carrier`, `invariant_does_not_separate_copies`.
* I.21.C02 — `loss_integrable_of_mean_bound`, `loss_response_lipschitz_into_L1`.
* I.09.P01 — `model_domain_three_not_any_complex_ball`.
* I.09.P02 (2) — `axis_angle_conjugation_is_rotation`.
* I.17.C01 — `sectorsFrom`, `mixtureValue`, `sectorsFrom_ground`, `mixture_term_two_routes`,
  `mixture_correlations_two_routes`.
-/

open MeasureTheory

namespace PhaseOne.CoverageFoundationsRemainder

section Statistics

/-- **I.13.T04 (2)**, without a hypothesis of measurability on the product: for a measurable
non-negative integrable weight `w` and measurable readings `Q`, `Q'` with variances (`Q² w` and
`Q'² w` integrable), both means exist and the product `Q Q' w` is integrable, so the two readings
have a covariance. The product of measurable functions is measurable, and
`|Q| w ≤ (Q² + 1) w`, `|Q Q'| w ≤ ½ (Q² + Q'²) w`. -/
theorem covariance_exists_of_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w Q Q' : α → ℝ) (hwm : Measurable w) (hQ : Measurable Q) (hQ' : Measurable Q')
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    (h1 : Integrable (fun x => Q x ^ 2 * w x) μ) (h2 : Integrable (fun x => Q' x ^ 2 * w x) μ) :
    Integrable (fun x => Q x * w x) μ ∧ Integrable (fun x => Q' x * w x) μ ∧
      Integrable (fun x => Q x * Q' x * w x) μ := by
  have mean : ∀ R : α → ℝ, Measurable R → Integrable (fun x => R x ^ 2 * w x) μ →
      Integrable (fun x => R x * w x) μ := by
    intro R hR hR2
    refine Integrable.mono' (hR2.add hwi) (hR.mul hwm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
    simp only [Pi.add_apply]
    have e1 : R x ^ 2 = |R x| ^ 2 := (sq_abs _).symm
    rw [e1]
    nlinarith [sq_nonneg (|R x| - 1), hw x, abs_nonneg (R x),
      mul_nonneg (sq_nonneg (|R x| - 1)) (hw x), mul_nonneg (abs_nonneg (R x)) (hw x)]
  exact ⟨mean Q hQ h1, mean Q' hQ' h2,
    PhaseOne.correlation_integrable w Q Q' hw h1 h2 ((hQ.mul hQ').mul hwm).aestronglyMeasurable⟩

end Statistics

section Loss

/-- **I.21.C02**, integrability from (H3): a measurable loss `L ≥ 0` at the scale `λ > 0` whose
integral is at most `λ h` is integrable, and its integral as a real number is at most `λ h`. The
hypothesis (H3) is stated with the integral of non-negative functions with values in `[0, ∞]`, so
that it does not presuppose integrability. -/
theorem loss_integrable_of_mean_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → ℝ) (lam h : ℝ) (hlam : 0 < lam) (hh : 0 ≤ h) (hm : Measurable L)
    (h0 : ∀ ω, 0 ≤ L ω)
    (hH3 : ∫⁻ ω, ENNReal.ofReal (L ω) ∂μ ≤ ENNReal.ofReal (lam * h)) :
    Integrable L μ ∧ ∫ ω, L ω ∂μ ≤ lam * h := by
  refine ⟨⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).mpr
      (lt_of_le_of_lt hH3 ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
    hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hlam.le hh) hH3

/-- **I.21.C02**, "the response is a Lipschitz map from the positive scales into the space of
integrable functions, with constant `h`": for a family of measurable losses on the positive
scales with (H1) `L ≥ 0` and non-decreasing in the scale, (H2) `L(λ)/λ` non-increasing, and (H3)
`∫ L(λ) ≤ λ h`, every `L(λ)` is integrable; the distance of the classes of `L(b)` and `L(a)` in
the space of integrable functions is `∫ |L(b) − L(a)|`; it is at most `(b − a) h` for `a < b`;
and the map `λ ↦ L(λ)` from the positive scales into that space is Lipschitz with constant `h`. -/
theorem loss_response_lipschitz_into_L1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℝ → Ω → ℝ) (h : NNReal)
    (hm : ∀ lam, 0 < lam → Measurable (L lam))
    (H1 : ∀ lam, 0 < lam → ∀ ω, 0 ≤ L lam ω)
    (H1' : ∀ a b, 0 < a → a ≤ b → ∀ ω, L a ω ≤ L b ω)
    (H2 : ∀ a b, 0 < a → a ≤ b → ∀ ω, L b ω / b ≤ L a ω / a)
    (H3 : ∀ lam, 0 < lam → ∫⁻ ω, ENNReal.ofReal (L lam ω) ∂μ ≤ ENNReal.ofReal (lam * h)) :
    ∃ hI : ∀ lam : Set.Ioi (0 : ℝ), Integrable (L lam) μ,
      (∀ a b : Set.Ioi (0 : ℝ),
        dist ((hI b).toL1 (L b)) ((hI a).toL1 (L a)) = ∫ ω, |L b ω - L a ω| ∂μ) ∧
      (∀ a b : Set.Ioi (0 : ℝ), a < b →
        dist ((hI b).toL1 (L b)) ((hI a).toL1 (L a)) ≤ ((b : ℝ) - (a : ℝ)) * h) ∧
      LipschitzWith h (fun lam : Set.Ioi (0 : ℝ) => (hI lam).toL1 (L lam)) := by
  have hI : ∀ lam : Set.Ioi (0 : ℝ), Integrable (L lam) μ := fun lam =>
    (loss_integrable_of_mean_bound μ (L lam) lam h lam.2 h.2 (hm lam lam.2) (H1 lam lam.2)
      (H3 lam lam.2)).1
  have hd : ∀ a b : Set.Ioi (0 : ℝ),
      dist ((hI b).toL1 (L b)) ((hI a).toL1 (L a)) = ∫ ω, |L b ω - L a ω| ∂μ := by
    intro a b
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Integrable.coeFn_toL1 ((hI b).sub (hI a))] with ω hω
    rw [hω, Real.norm_eq_abs]; rfl
  have hb : ∀ a b : Set.Ioi (0 : ℝ), a < b →
      dist ((hI b).toL1 (L b)) ((hI a).toL1 (L a)) ≤ ((b : ℝ) - (a : ℝ)) * h := by
    intro a b hab
    rw [hd]
    exact PhaseOne.mean_scale_change μ (L a) (L b) a b h a.2 hab (H1' a b a.2 (le_of_lt hab))
      (H2 a b a.2 (le_of_lt hab)) (hI a) (hI b)
      (loss_integrable_of_mean_bound μ (L a) a h a.2 h.2 (hm a a.2) (H1 a a.2) (H3 a a.2)).2
  refine ⟨hI, hd, hb, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [dist_comm, Subtype.dist_eq, dist_comm (x : ℝ), Real.dist_eq,
      abs_of_pos (sub_pos.mpr (show (x : ℝ) < y from hxy)), mul_comm]
    exact hb x y hxy
  · subst hxy; simp
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (show (y : ℝ) < x from hxy)),
      mul_comm]
    exact hb y x hxy

end Loss

section Multiplicity

/-- **I.14.X02**, the infinite multiplicity of the value zero in the space of square-integrable
functions, where functions equal almost everywhere are identified: the classes of the indicator
functions of the intervals `(k, k + 1]`, `k = 0, 1, 2, …`, are eigenfunctions of the
multiplication by `min(x, 0)` for the value zero, and they are linearly independent as elements
of that space (they are orthogonal and not zero, each interval having length one). -/
theorem min_zero_multiplicity_in_L2 :
    (∀ k : ℕ, (fun x : ℝ => ((min x 0 : ℝ) : ℂ)
        * (indicatorConstLp 2 (measurableSet_Ioc (a := (k : ℝ)) (b := k + 1))
            (by simp [Real.volume_Ioc]) (1 : ℂ) : Lp ℂ 2 (volume : Measure ℝ)) x) =ᵐ[volume] 0) ∧
    LinearIndependent ℂ (fun k : ℕ =>
      (indicatorConstLp 2 (measurableSet_Ioc (a := (k : ℝ)) (b := k + 1))
        (by simp [Real.volume_Ioc]) (1 : ℂ) : Lp ℂ 2 (volume : Measure ℝ))) := by
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Ioc (a := (k : ℝ)) (b := k + 1))
      (hμs := by simp [Real.volume_Ioc]) (c := (1 : ℂ))] with x hx
    rw [hx]
    by_cases hxk : x ∈ Set.Ioc (k : ℝ) (k + 1)
    · have h0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg k) hxk.1
      rw [min_eq_right h0.le]; simp
    · rw [Set.indicator_of_notMem hxk]; simp
  · refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun k => ?_) (fun i j hij => ?_)
    · rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [Real.volume_real_Ioc]
    · show inner ℂ _ _ = 0
      rw [L2.inner_indicatorConstLp_one]
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioc (i : ℝ) (i + 1) →
          (indicatorConstLp 2 (measurableSet_Ioc (a := (j : ℝ)) (b := j + 1))
            (by simp [Real.volume_Ioc]) (1 : ℂ) : Lp ℂ 2 (volume : Measure ℝ)) x = 0 := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
          (hs := measurableSet_Ioc (a := (j : ℝ)) (b := j + 1))
          (hμs := by simp [Real.volume_Ioc]) (c := (1 : ℂ))] with x hx hxi
        rw [hx]
        refine Set.indicator_of_notMem (fun hxj => hij ?_) _
        have h1 : (i : ℝ) < j + 1 := lt_of_lt_of_le hxi.1 hxj.2
        have h2 : (j : ℝ) < i + 1 := lt_of_lt_of_le hxj.1 hxi.2
        have h1' : i < j + 1 := by exact_mod_cast h1
        have h2' : j < i + 1 := by exact_mod_cast h2
        omega
      rw [setIntegral_congr_ae measurableSet_Ioc hae]
      simp

end Multiplicity

section Entropy

open Real Set

/-- **I.13.X01**, the density without a finite entropy: on the interval `(0, 1/e)` the function
`ρ(x) = 1/(x ln² x)` is positive and integrable with integral one, and `ρ ln ρ` is not
integrable there. (With `u = −ln x`, `ρ ln ρ ≥ 1/(4 x u)`, whose integrals over `(ε, 1/e)` are
`¼ ln(−ln ε)` and are not bounded.) -/
theorem density_without_finite_entropy :
    (∀ x ∈ Ioo (0 : ℝ) (exp (-1)), 0 < 1 / (x * log x ^ 2)) ∧
    IntegrableOn (fun x : ℝ => 1 / (x * log x ^ 2)) (Ioo 0 (exp (-1))) ∧
    ∫ x in Ioo (0 : ℝ) (exp (-1)), 1 / (x * log x ^ 2) = 1 ∧
    ¬ IntegrableOn (fun x : ℝ => 1 / (x * log x ^ 2) * log (1 / (x * log x ^ 2)))
      (Ioo 0 (exp (-1))) := by
  have he : (0 : ℝ) < exp (-1) := exp_pos _
  have hlog : ∀ x ∈ Ioo (0 : ℝ) (exp (-1)), log x < -1 := fun x hx => by
    have := log_lt_log hx.1 hx.2
    rwa [log_exp] at this
  have hpos : ∀ x ∈ Ioo (0 : ℝ) (exp (-1)), 0 < 1 / (x * log x ^ 2) := fun x hx => by
    have := hlog x hx
    have h2 : 0 < log x ^ 2 := by nlinarith
    exact one_div_pos.mpr (mul_pos hx.1 h2)
  -- the primitive `-1 / log x`
  have hG : ∀ x ∈ Ioo (0 : ℝ) (exp (-1)),
      HasDerivAt (fun x : ℝ => -(log x)⁻¹) (1 / (x * log x ^ 2)) x := fun x hx => by
    have hl : log x ≠ 0 := by have := hlog x hx; linarith
    have h := ((hasDerivAt_log hx.1.ne').inv hl).neg
    convert h using 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => -(log x)⁻¹) (Icc 0 (exp (-1))) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      have ht : Filter.Tendsto (fun x : ℝ => -(log x)⁻¹) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have := (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero).neg
        simpa using this
      have h0v : -(log (0 : ℝ))⁻¹ = 0 := by simp
      have : ContinuousWithinAt (fun x : ℝ => -(log x)⁻¹) (Ici 0) 0 := by
        rw [ContinuousWithinAt, h0v]
        have e : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
          ext y; simp [le_iff_eq_or_lt, eq_comm]
        rw [e, nhdsWithin_insert, Filter.tendsto_sup]
        exact ⟨by simpa using (tendsto_pure_nhds (fun x : ℝ => -(log x)⁻¹) 0), ht⟩
      exact this.mono Icc_subset_Ici_self
    · have hl : log x ≠ 0 := by
        have := log_le_log h0 hx.2
        rw [log_exp] at this; linarith
      exact (((continuousAt_log h0.ne').inv₀ hl).neg).continuousWithinAt
  have hint : IntegrableOn (fun x : ℝ => 1 / (x * log x ^ 2)) (Ioc 0 (exp (-1))) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hG (fun x hx => (hpos x hx).le)
  have hval : ∫ x in Ioc (0 : ℝ) (exp (-1)), 1 / (x * log x ^ 2) = 1 := by
    rw [← intervalIntegral.integral_of_le he.le,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le he.le hcont
        (fun x hx => (hG x hx).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).mpr hint)]
    simp
  refine ⟨hpos, (integrableOn_Ioc_iff_integrableOn_Ioo).mp hint, ?_, ?_⟩
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]; exact hval
  · intro hI
    -- comparison function `1 / (x (-log x))`
    have hcmp : ∀ x ∈ Ioo (0 : ℝ) (exp (-1)),
        1 / (4 * (x * -log x)) ≤ 1 / (x * log x ^ 2) * log (1 / (x * log x ^ 2)) := by
      intro x hx
      have hl := hlog x hx
      set u : ℝ := -log x with hu
      have hu1 : 1 < u := by linarith
      have hsq : log x ^ 2 = u ^ 2 := by rw [hu]; ring
      have hlu : log u ≤ u * exp (-1) := by
        have h1 := log_le_sub_one_of_pos (show 0 < u * exp (-1) by positivity)
        rw [log_mul (by positivity) he.ne', log_exp] at h1
        linarith
      have he1 : exp (-1) < 3 / 8 := by
        have := exp_one_gt_d9
        rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
        linarith
      have hlr : log (1 / (x * log x ^ 2)) = u - 2 * log u := by
        rw [one_div, log_inv, log_mul hx.1.ne'
          (by have : 0 < log x ^ 2 := by nlinarith
              exact this.ne'), hsq, log_pow, hu]
        push_cast; ring
      rw [hlr, hsq]
      have hu0 : 0 < u := by linarith
      have key : u / 4 ≤ u - 2 * log u := by nlinarith
      have hx0 := hx.1
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hx0.le (mul_nonneg hu0.le (mul_nonneg hu0.le
        (sub_nonneg.mpr key)))]
    have hhm : Measurable (fun x : ℝ => 1 / (4 * (x * -log x))) := by fun_prop
    have hh0 : ∀ x ∈ Ioo (0 : ℝ) (exp (-1)), 0 ≤ 1 / (4 * (x * -log x)) := fun x hx => by
      have := hlog x hx
      have hx0 := hx.1
      have : 0 < x * -log x := mul_pos hx0 (by linarith)
      positivity
    have hhI : IntegrableOn (fun x : ℝ => 1 / (4 * (x * -log x))) (Ioo 0 (exp (-1))) := by
      refine MeasureTheory.Integrable.mono' hI hhm.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (hh0 x hx)]
      exact hcmp x hx
    set M : ℝ := ∫ x in Ioo (0 : ℝ) (exp (-1)), 1 / (4 * (x * -log x)) with hM
    have hbound : ∀ n : ℕ, (n : ℝ) / 4 ≤ M := by
      intro n
      set ε : ℝ := exp (-exp n) with hε
      have hε0 : 0 < ε := exp_pos _
      have hεe : ε ≤ exp (-1) := by
        rw [hε]; apply exp_le_exp.mpr
        have : (1 : ℝ) ≤ exp n := one_le_exp (Nat.cast_nonneg n)
        linarith
      have hder : ∀ x ∈ uIcc ε (exp (-1)),
          HasDerivAt (fun x : ℝ => -log (-log x) / 4) (1 / (4 * (x * -log x))) x := by
        intro x hx
        rw [uIcc_of_le hεe] at hx
        have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
        have hl : log x ≤ -1 := by
          have := log_le_log hx0 hx.2
          rwa [log_exp] at this
        have hl0 : log x ≠ 0 := by linarith
        have h1 : HasDerivAt (fun y : ℝ => -log y) (-(x⁻¹)) x := (hasDerivAt_log hx0.ne').neg
        have h := (h1.log (by show -log x ≠ 0; linarith)).neg.div_const 4
        convert h using 1
        field_simp
      have hci : IntervalIntegrable (fun x : ℝ => 1 / (4 * (x * -log x))) MeasureTheory.volume
          ε (exp (-1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεe]
        exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hhI).mono_set
          (Ioc_subset_Ioc_left hε0.le)
      have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci
      rw [intervalIntegral.integral_of_le hεe] at hv
      have hv' : ∫ x in Ioc ε (exp (-1)), 1 / (4 * (x * -log x)) = n / 4 := by
        rw [hv, hε]; simp; ring
      rw [← hv', hM, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_set
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hhI) ?_
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hε0.le))
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ exp (-1) := by
        simp [MeasureTheory.ae_iff]
      filter_upwards [hne] with x hxne hx
      exact hh0 x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * M)
    have := hbound n
    linarith

end Entropy

section CircleResponse

open Real Set

private lemma hasDerivAt_parametric_integral (G G' : ℝ → ℝ → ℝ) (a b : ℝ)
    (hG : Continuous (Function.uncurry G))
    (hd : ∀ ε t, HasDerivAt (fun e => G e t) (G' ε t) ε)
    (hG' : Continuous (Function.uncurry G')) (ε₀ : ℝ) :
    HasDerivAt (fun ε => ∫ t in a..b, G ε t) (∫ t in a..b, G' ε₀ t) ε₀ := by
  have hfd : ∀ ε t, fderiv ℝ (fun e => G e t) ε
      = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' ε t) :=
    fun ε t => (hd ε t).hasFDerivAt.fderiv
  have hc : Continuous fun x : ℝ × ℝ =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' x.1 x.2) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hG'
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := MeasureTheory.volume) (f := G) (x₀ := ε₀) (u := Set.univ) Filter.univ_mem
    (a := a) (b := b) hG.continuousOn
    (fun t _ => fun ε _ => (hd ε t).differentiableAt.differentiableWithinAt)
    (by simp_rw [hfd]; exact hc.continuousOn)
  have h1 := h.hasDerivAt
  convert h1 using 1
  simp_rw [hfd]
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · simp
  · exact (hc.comp (Continuous.prodMk_right ε₀)).intervalIntegrable _ _

private lemma circle_response_derivative (f f' q q2 u u1 u2 v v1 : ℝ → ℝ) (m T : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hq : Continuous q)
    (hq2 : Continuous q2)
    (hu : ∀ t, HasDerivAt u (u1 t) t) (hu1 : ∀ t, HasDerivAt u1 (u2 t) t) (hu2 : Continuous u2)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : Continuous v1)
    (hu1T : u1 T = u1 0) (hvT : v T = v 0) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..T, (f (q t + ε * u t) - m * (q2 t + ε * u2 t)) * v t)
      (∫ t in (0 : ℝ)..T, (f' (q t) * u t * v t + m * (u1 t * v1 t))) 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hu1c : Continuous u1 := continuous_iff_continuousAt.mpr fun x => (hu1 x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have h := hasDerivAt_parametric_integral
    (fun ε t => (f (q t + ε * u t) - m * (q2 t + ε * u2 t)) * v t)
    (fun ε t => (f' (q t + ε * u t) * u t - m * u2 t) * v t) 0 T
    (by
      show Continuous fun p : ℝ × ℝ => (f (q p.2 + p.1 * u p.2) - m * (q2 p.2 + p.1 * u2 p.2)) * v p.2
      fun_prop)
    (fun ε t => by
      have h1 : HasDerivAt (fun e : ℝ => q t + e * u t) (u t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (u t)).const_add (q t)
      have h2 := (hf (q t + ε * u t)).comp ε h1
      have h3 : HasDerivAt (fun e : ℝ => m * (q2 t + e * u2 t)) (m * u2 t) ε := by
        simpa using (((hasDerivAt_id ε).mul_const (u2 t)).const_add (q2 t)).const_mul m
      exact (h2.sub h3).mul_const (v t))
    (by
      show Continuous fun p : ℝ × ℝ => (f' (q p.2 + p.1 * u p.2) * u p.2 - m * u2 p.2) * v p.2
      fun_prop) 0
  convert h using 1
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (u := v) (v := u1) (u' := v1) (v' := u2) (fun x _ => hv x) (fun x _ => hu1 x)
    (hv1.intervalIntegrable _ _) (hu2.intervalIntegrable _ _)
  rw [hu1T, hvT, sub_self, zero_sub] at hparts
  have e1 : ∀ t, (f' (q t + 0 * u t) * u t - m * u2 t) * v t
      = f' (q t) * u t * v t - m * (v t * u2 t) := fun t => by rw [zero_mul, add_zero]; ring
  have e2 : ∀ t, f' (q t) * u t * v t + m * (u1 t * v1 t)
      = f' (q t) * u t * v t + m * (v1 t * u1 t) := fun t => by ring
  simp_rw [e1, e2]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => f' (q t) * u t * v t)
      |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => m * (v t * u2 t)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun t => f' (q t) * u t * v t)
      |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => m * (v1 t * u1 t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hparts]
  ring

/-- **I.05.T07**, "the response is closed": for the response
`α_q(v) = ∫₀ᵀ (f(q) − m q̈) v dt` of a particle on a circle, with a force `f` of class `C¹`, and
for directions `u`, `v` of class `C²` that are periodic together with their rates, the derivative
of `α_{q + ε u}(v)` in `ε` at zero is `∫₀ᵀ (f'(q) u v + m u̇ v̇) dt`, and so is the derivative of
`α_{q + ε v}(u)`: the derivative of the response is symmetric. Here `q2` stands for `q̈`, `u1`,
`u2` and `v1`, `v2` for the first and second rates of `u` and `v`; of the periodicity only the
equality of the values at `0` and `T` is used. -/
theorem circle_response_closed (f f' q q2 u u1 u2 v v1 v2 : ℝ → ℝ) (m T : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hq : Continuous q)
    (hq2 : Continuous q2)
    (hu : ∀ t, HasDerivAt u (u1 t) t) (hu1 : ∀ t, HasDerivAt u1 (u2 t) t) (hu2 : Continuous u2)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : ∀ t, HasDerivAt v1 (v2 t) t) (hv2 : Continuous v2)
    (huT : u T = u 0) (hu1T : u1 T = u1 0) (hvT : v T = v 0) (hv1T : v1 T = v1 0) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..T, (f (q t + ε * u t) - m * (q2 t + ε * u2 t)) * v t)
        (∫ t in (0 : ℝ)..T, (f' (q t) * u t * v t + m * (u1 t * v1 t))) 0 ∧
      HasDerivAt
        (fun ε : ℝ => ∫ t in (0 : ℝ)..T, (f (q t + ε * v t) - m * (q2 t + ε * v2 t)) * u t)
        (∫ t in (0 : ℝ)..T, (f' (q t) * u t * v t + m * (u1 t * v1 t))) 0 := by
  have hu1c : Continuous u1 := continuous_iff_continuousAt.mpr fun x => (hu1 x).continuousAt
  have hv1c : Continuous v1 := continuous_iff_continuousAt.mpr fun x => (hv1 x).continuousAt
  refine ⟨circle_response_derivative f f' q q2 u u1 u2 v v1 m T hf hf' hq hq2 hu hu1 hu2 hv hv1c
    hu1T hvT, ?_⟩
  have h := circle_response_derivative f f' q q2 v v1 v2 u u1 m T hf hf' hq hq2 hv hv1 hv2 hu hu1c
    hv1T huT
  convert h using 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **I.05.T07**, "`S[q] = ∫₀ᵀ (F(q) + ½ m q̇²) dt` has `dS = α`": with `F(x) = ∫₀ˣ f` the
primitive of a continuous force, a history `q` of class `C²` whose rate is periodic, and a
variation `v` of class `C¹` that is periodic, the derivative of `S[q + ε v]` in `ε` at zero is the
response `α_q(v) = ∫₀ᵀ (f(q) − m q̈) v dt`. No condition on `∮ f` is used: this is the local
action; when `∮ f = 0` the primitive `F` has the period `2π` (`force_primitive_periodic_iff`) and
the action is single-valued on the circle. -/
theorem circle_action_differential (f q q1 q2 v v1 : ℝ → ℝ) (m T : ℝ)
    (hf : Continuous f)
    (hq : ∀ t, HasDerivAt q (q1 t) t) (hq1 : ∀ t, HasDerivAt q1 (q2 t) t) (hq2 : Continuous q2)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : Continuous v1)
    (hq1T : q1 T = q1 0) (hvT : v T = v 0) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..T,
        ((∫ x in (0 : ℝ)..(q t + ε * v t), f x) + m / 2 * (q1 t + ε * v1 t) ^ 2))
      (∫ t in (0 : ℝ)..T, (f (q t) - m * q2 t) * v t) 0 := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  have hq1c : Continuous q1 := continuous_iff_continuousAt.mpr fun x => (hq1 x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hF : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..x, f y :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hFd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..x, f y) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h := hasDerivAt_parametric_integral
    (fun ε t => (fun x : ℝ => ∫ y in (0 : ℝ)..x, f y) (q t + ε * v t)
      + m / 2 * (q1 t + ε * v1 t) ^ 2)
    (fun ε t => f (q t + ε * v t) * v t + m * (q1 t + ε * v1 t) * v1 t) 0 T
    (by
      show Continuous fun p : ℝ × ℝ => (fun x : ℝ => ∫ y in (0 : ℝ)..x, f y) (q p.2 + p.1 * v p.2)
        + m / 2 * (q1 p.2 + p.1 * v1 p.2) ^ 2
      exact (hF.comp (by fun_prop)).add (by fun_prop))
    (fun ε t => by
      have h1 : HasDerivAt (fun e : ℝ => q t + e * v t) (v t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (v t)).const_add (q t)
      have h2 := (hFd (q t + ε * v t)).comp ε h1
      have h3 : HasDerivAt (fun e : ℝ => q1 t + e * v1 t) (v1 t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (v1 t)).const_add (q1 t)
      have h4 : HasDerivAt (fun e : ℝ => m / 2 * (q1 t + e * v1 t) ^ 2)
          (m * (q1 t + ε * v1 t) * v1 t) ε := by
        have h5 := (h3.pow 2).const_mul (m / 2)
        convert h5 using 1
        simp; ring
      exact h2.add h4)
    (by
      show Continuous fun p : ℝ × ℝ => f (q p.2 + p.1 * v p.2) * v p.2
        + m * (q1 p.2 + p.1 * v1 p.2) * v1 p.2
      fun_prop) 0
  convert h using 1
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (u := v) (v := q1) (u' := v1) (v' := q2) (fun x _ => hv x) (fun x _ => hq1 x)
    (hv1.intervalIntegrable _ _) (hq2.intervalIntegrable _ _)
  rw [hq1T, hvT, sub_self, zero_sub] at hparts
  have e1 : ∀ t, f (q t + 0 * v t) * v t + m * (q1 t + 0 * v1 t) * v1 t
      = f (q t) * v t + m * (v1 t * q1 t) := fun t => by simp only [zero_mul, add_zero]; ring
  have e2 : ∀ t, (f (q t) - m * q2 t) * v t = f (q t) * v t - m * (v t * q2 t) :=
    fun t => by ring
  simp_rw [e1, e2]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => f (q t) * v t)
      |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => m * (v t * q2 t)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun t => f (q t) * v t)
      |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => m * (v1 t * q1 t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hparts]
  ring

end CircleResponse

section CircleEquation

open Real Set

private lemma periodic_test_detects (g : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (hg : Continuous g)
    (hgper : Function.Periodic g T)
    (h : ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → Function.Periodic v T → ∫ t in (0 : ℝ)..T, g t * v t = 0)
    (t₀ : ℝ) : ¬ 0 < g t₀ := by
  intro hpos
  -- a neighbourhood on which `g` is positive
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ t, |t - t₀| < δ → 0 < g t := by
    have := hg.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨δ, hδ, fun t ht => hball (by rwa [Real.dist_eq])⟩
  set η : ℝ := min (π / 2) (π * δ / T) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηpi : η ≤ π / 2 := min_le_left _ _
  have hηδ : η ≤ π * δ / T := min_le_right _ _
  set r : ℝ := η * T / (2 * π) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by
    have h1 : r ≤ π * δ / T * T / (2 * π) := by
      rw [hr]; gcongr
    have h2 : π * δ / T * T / (2 * π) = δ / 2 := by field_simp
    linarith
  have hrT : r ≤ T / 4 := by
    have h1 : r ≤ π / 2 * T / (2 * π) := by rw [hr]; gcongr
    have h2 : π / 2 * T / (2 * π) = T / 4 := by field_simp; ring
    linarith
  set v : ℝ → ℝ := fun t => expNegInvGlue (cos (2 * π * (t - t₀) / T) - cos η) with hv
  have hvs : ContDiff ℝ 2 v := expNegInvGlue.contDiff.comp (by fun_prop)
  have hvper : Function.Periodic v T := by
    intro t
    simp only [hv]
    have e : 2 * π * (t + T - t₀) / T = 2 * π * (t - t₀) / T + 2 * π := by field_simp; ring
    rw [e, cos_add_two_pi]
  have hv0 : ∀ t, 0 ≤ v t := fun t => expNegInvGlue.nonneg _
  have hθ : ∀ t, |2 * π * (t - t₀) / T| = 2 * π * |t - t₀| / T := fun t => by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hT]
  -- outside the neighbourhood, within half a period, the test vanishes
  have hzero : ∀ t ∈ Icc (t₀ - T / 2) (t₀ + T / 2), δ ≤ |t - t₀| → v t = 0 := by
    intro t ht hd
    apply expNegInvGlue.zero_of_nonpos
    rw [sub_nonpos, ← cos_abs (2 * π * (t - t₀) / T), hθ]
    have habs : |t - t₀| ≤ T / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine cos_le_cos_of_nonneg_of_le_pi hη0.le ?_ ?_
    · rw [div_le_iff₀ hT]; nlinarith [pi_pos]
    · have h1 : π * δ / T ≤ 2 * π * |t - t₀| / T := by
        gcongr; nlinarith [pi_pos]
      linarith
  have hposv : ∀ t, |t - t₀| < r → 0 < v t := by
    intro t ht
    apply expNegInvGlue.pos_of_pos
    rw [sub_pos, ← cos_abs (2 * π * (t - t₀) / T), hθ]
    refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_
    have h1 : 2 * π * |t - t₀| / T < 2 * π * r / T := by gcongr
    have h2 : 2 * π * r / T = η := by rw [hr]; field_simp
    linarith
  have hcont : Continuous fun t => g t * v t := hg.mul hvs.continuous
  have hper : Function.Periodic (fun t => g t * v t) T := fun t => by
    simp only [hgper t, hvper t]
  have hnonneg : ∀ t ∈ Icc (t₀ - T / 2) (t₀ + T / 2), 0 ≤ g t * v t := by
    intro t ht
    rcases lt_or_ge (|t - t₀|) δ with hlt | hge
    · exact mul_nonneg (hδg t hlt).le (hv0 t)
    · rw [hzero t ht hge, mul_zero]
  have hsmall : 0 < ∫ t in (t₀ - r)..(t₀ + r), g t * v t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun t ht => ?_) (by linarith)
    have habs : |t - t₀| < r := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_pos (hδg t (habs.trans hrδ)) (hposv t habs)
  have hmono : ∫ t in (t₀ - r)..(t₀ + r), g t * v t
      ≤ ∫ t in (t₀ - T / 2)..(t₀ + T / 2), g t * v t := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
      (hcont.intervalIntegrable _ _)
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => hnonneg t ⟨ht.1.le, ht.2⟩
  have hshift : ∫ t in (t₀ - T / 2)..(t₀ + T / 2), g t * v t = ∫ t in (0 : ℝ)..T, g t * v t := by
    have := hper.intervalIntegral_add_eq (t₀ - T / 2) 0
    rw [zero_add] at this
    rw [← this]; congr 1; ring
  rw [hshift, h v hvs hvper] at hmono
  linarith

/-- **I.05.T07**, "the condition `α_q = 0` is still the equation `m q̈ = f(q)`": for a continuous
force of period `2π` and a history of class `C²` that is closed on the circle after the duration
`T > 0` (`q(t + T) = q(t) + 2π w` with an integer `w`), the response
`α_q(v) = ∫₀ᵀ (f(q) − m q̈) v dt` vanishes on every variation of class `C²` and period `T` exactly
when `m q̈ = f(q)` at every time. No condition on `∮ f` is used. -/
theorem circle_stationarity_iff_equation (f q q1 q2 : ℝ → ℝ) (m T : ℝ) (hT : 0 < T)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π))
    (hq : ∀ t, HasDerivAt q (q1 t) t) (hq1 : ∀ t, HasDerivAt q1 (q2 t) t) (hq2 : Continuous q2)
    (hclosed : ∃ w : ℤ, ∀ t, q (t + T) = q t + w * (2 * π)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 2 v → Function.Periodic v T →
        ∫ t in (0 : ℝ)..T, (f (q t) - m * q2 t) * v t = 0)
      ↔ ∀ t, m * q2 t = f (q t) := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  obtain ⟨w, hw⟩ := hclosed
  have hq1per : Function.Periodic q1 T := by
    intro t
    have h1 : HasDerivAt (fun s => q (s + T)) (q1 (t + T)) t := (hq (t + T)).comp_add_const t T
    have h2 : HasDerivAt (fun s => q (s + T)) (q1 t) t := by
      have e : (fun s => q (s + T)) = fun s => q s + w * (2 * π) := funext hw
      rw [e]; exact (hq t).add_const _
    exact h1.unique h2
  have hq2per : Function.Periodic q2 T := by
    intro t
    have h1 : HasDerivAt (fun s => q1 (s + T)) (q2 (t + T)) t := (hq1 (t + T)).comp_add_const t T
    have h2 : HasDerivAt (fun s => q1 (s + T)) (q2 t) t := by
      have e : (fun s => q1 (s + T)) = q1 := funext hq1per
      rw [e]; exact hq1 t
    exact h1.unique h2
  have hgc : Continuous fun t => f (q t) - m * q2 t := by fun_prop
  have hgper : Function.Periodic (fun t => f (q t) - m * q2 t) T := by
    intro t
    simp only [hq2per t, hw t]
    rw [(hper.int_mul w) (q t)]
  constructor
  · intro h t
    have h1 := periodic_test_detects _ T hT hgc hgper h t
    have h2 := periodic_test_detects (fun t => -(f (q t) - m * q2 t)) T hT hgc.neg (fun t => by simp only [hq2per t, hw t]; rw [(hper.int_mul w) (q t)])
      (fun v hv hvp => by
        have := h v hv hvp
        simp only [neg_mul]
        rw [intervalIntegral.integral_neg, this, neg_zero]) t
    have h1' := not_lt.mp h1
    have h2' : ¬ 0 < -(f (q t) - m * q2 t) := h2
    linarith [not_lt.mp h2']
  · intro h v _ _
    have e : ∀ t, (f (q t) - m * q2 t) * v t = 0 := fun t => by rw [h t, sub_self, zero_mul]
    simp [e]

end CircleEquation

section CircleHistories

open unitInterval

/-- **I.05.X04**, "every history on the circle is written so": a continuous history on the circle
`ℝ / 2π ℤ` over the unit interval of times, from the point of `a` to the point of `b`, is the
image of a continuous function `q` on the line with `q 0 = a` and `q 1 = b + 2π w` for an integer
`w`; the function and the integer are determined by the history. The winding number is thus
defined for every continuous history with the given ends. -/
theorem circle_history_has_lift (a b : ℝ) (γ : C(I, AddCircle (2 * Real.pi)))
    (h0 : γ 0 = (a : AddCircle (2 * Real.pi))) (h1 : γ 1 = (b : AddCircle (2 * Real.pi))) :
    (∃ (q : C(I, ℝ)) (w : ℤ), (∀ t, ((q t : ℝ) : AddCircle (2 * Real.pi)) = γ t) ∧ q 0 = a ∧
        q 1 = b + 2 * Real.pi * w) ∧
      (∀ (q q' : C(I, ℝ)) (w w' : ℤ), (∀ t, ((q t : ℝ) : AddCircle (2 * Real.pi)) = γ t) →
        (∀ t, ((q' t : ℝ) : AddCircle (2 * Real.pi)) = γ t) → q 0 = a → q' 0 = a →
        q 1 = b + 2 * Real.pi * w → q' 1 = b + 2 * Real.pi * w' → q = q' ∧ w = w') := by
  have cov := AddCircle.isCoveringMap_coe (2 * Real.pi)
  constructor
  · obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts γ a h0
    have hΓt : ∀ t, ((Γ t : ℝ) : AddCircle (2 * Real.pi)) = γ t := fun t => congrFun hΓ t
    have hend : ((Γ 1 - b : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, hΓt, h1, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hend
    refine ⟨Γ, n, hΓt, hΓ0, ?_⟩
    rw [zsmul_eq_mul] at hn
    linarith
  · intro q q' w w' hq hq' hq0 hq'0 hq1 hq'1
    have heq : (q : I → ℝ) = q' :=
      cov.eq_of_comp_eq q.continuous q'.continuous
        (funext fun t => by simp only [Function.comp_apply]; rw [hq, hq']) 0 (by rw [hq0, hq'0])
    have hqq : q = q' := DFunLike.coe_injective heq
    refine ⟨hqq, ?_⟩
    subst hqq
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : (2 * Real.pi) * (w : ℝ) = (2 * Real.pi) * (w' : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpi this

private lemma constant_on_translates {H V : Type*} [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : V →+ H) (q₀ : H) (C : H → Prop)
    (hC : ∀ v : V, C (q₀ + ι v)) (S S' : H → ℝ) (α : H → V →L[ℝ] ℝ)
    (hS : ∀ q : H, C q → HasFDerivAt (fun v : V => S (q + ι v)) (α q) 0)
    (hS' : ∀ q : H, C q → HasFDerivAt (fun v : V => S' (q + ι v)) (α q) 0) (v : V) :
    S (q₀ + ι v) - S' (q₀ + ι v) = S q₀ - S' q₀ := by
  have hd : ∀ (T : H → ℝ), (∀ q : H, C q → HasFDerivAt (fun v : V => T (q + ι v)) (α q) 0) →
      ∀ v₁ : V, HasFDerivAt (fun v : V => T (q₀ + ι v)) (α (q₀ + ι v₁)) v₁ := by
    intro T hT v₁
    have h := hT (q₀ + ι v₁) (hC v₁)
    have h2 : HasFDerivAt (fun v : V => v - v₁) (ContinuousLinearMap.id ℝ V) v₁ :=
      (hasFDerivAt_id v₁).sub_const v₁
    have h3 := HasFDerivAt.comp (g := fun u : V => T (q₀ + ι v₁ + ι u)) v₁
      (by rw [sub_self]; exact h) h2
    rw [ContinuousLinearMap.comp_id] at h3
    convert h3 using 2 with v
    simp only [Function.comp_apply, map_sub]
    congr 1; abel
  have hconst := is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (f := fun v : V => S (q₀ + ι v) - S' (q₀ + ι v))
      (fun v => ((hd S hS v).fun_sub (hd S' hS' v)).differentiableAt)
      (fun v => by
        have := ((hd S hS v).fun_sub (hd S' hS' v)).fderiv
        rw [this, sub_self]) v 0
  simpa using hconst

/-- **I.05.X04**, "the response fixes the action up to one constant for each class": let the
histories form a real normed space `H` (for instance functions of class `C¹` with their norm),
with the two continuous linear readings `e₀`, `e₁` of the ends, and let `V` be the space of the
variations that vanish at both ends. A class of histories is given by the values `a` and `c` of
the two ends (for the class of winding number `w`, `c = b + 2π w`). If two functionals `S`, `S'`
have the same differential `α_q` along the variations at every history `q` of the class, they
differ on the class by one constant. The class is an affine space over `V`, which is the
contractibility used. -/
theorem one_constant_for_each_class {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e₀ e₁ : H →L[ℝ] ℝ) (a c : ℝ) (V : Submodule ℝ H)
    (hV : ∀ v : H, v ∈ V ↔ e₀ v = 0 ∧ e₁ v = 0) (S S' : H → ℝ) (α : H → V →L[ℝ] ℝ)
    (hS : ∀ q : H, e₀ q = a → e₁ q = c → HasFDerivAt (fun v : V => S (q + (v : H))) (α q) 0)
    (hS' : ∀ q : H, e₀ q = a → e₁ q = c → HasFDerivAt (fun v : V => S' (q + (v : H))) (α q) 0) :
    ∃ k : ℝ, ∀ q : H, e₀ q = a → e₁ q = c → S q = S' q + k := by
  by_cases hne : ∃ q₀ : H, e₀ q₀ = a ∧ e₁ q₀ = c
  swap
  · exact ⟨0, fun q h0 h1 => absurd ⟨q, h0, h1⟩ hne⟩
  obtain ⟨q₀, h0, h1⟩ := hne
  refine ⟨S q₀ - S' q₀, fun q hq0 hq1 => ?_⟩
  have hv : q - q₀ ∈ V := by
    rw [hV, map_sub, map_sub, hq0, hq1, h0, h1, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  have hC : ∀ v : V, e₀ (q₀ + V.subtype.toAddMonoidHom v) = a
      ∧ e₁ (q₀ + V.subtype.toAddMonoidHom v) = c := fun v => by
    show e₀ (q₀ + (v : H)) = a ∧ e₁ (q₀ + (v : H)) = c
    rw [map_add, map_add, ((hV v).mp v.2).1, ((hV v).mp v.2).2, h0, h1, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have h := constant_on_translates V.subtype.toAddMonoidHom q₀ (fun q => e₀ q = a ∧ e₁ q = c) hC
    S S' α (fun q hq => hS q hq.1 hq.2) (fun q hq => hS' q hq.1 hq.2) ⟨q - q₀, hv⟩
  have e : q₀ + V.subtype.toAddMonoidHom ⟨q - q₀, hv⟩ = q := by
    show q₀ + (q - q₀) = q
    abel
  rw [e] at h
  linarith

end CircleHistories

section MultiplicationOperators

open PhaseOne.CoverageFoundationsCompletion

/-- The domain of the multiplication by a real function `g` on the square-integrable functions of
the line: the classes `ψ` for which `g ψ` is again square-integrable. -/
def multiplicationDomain (g : ℝ → ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {ψ | MemLp (fun x => ((g x : ℝ) : ℂ) * ψ x) 2 volume}
  zero_mem' := by
    show MemLp _ 2 volume
    refine (MemLp.zero (ε := ℂ) (α := ℝ)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    rw [hx]; simp
  add_mem' := by
    intro a b ha hb
    refine (MemLp.add ha hb).ae_eq ?_
    filter_upwards [Lp.coeFn_add a b] with x hx
    rw [hx]; simp [mul_add]
  smul_mem' := by
    intro c a ha
    refine (MemLp.const_mul ha c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c a] with x hx
    rw [hx]; simp; ring

/-- The multiplication by a real function `g`, as an operator from its domain into the
square-integrable functions of the line. -/
noncomputable def multiplicationOperator (g : ℝ → ℝ) :
    multiplicationDomain g →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun ψ := MemLp.toLp (fun x => ((g x : ℝ) : ℂ) * (ψ : Lp ℂ 2 (volume : Measure ℝ)) x)
    (show MemLp (fun x => ((g x : ℝ) : ℂ) * (ψ : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume from ψ.2)
  map_add' := by
    intro a b
    have ha : MemLp (fun x => ((g x : ℝ) : ℂ) * (a : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume := a.2
    have hb : MemLp (fun x => ((g x : ℝ) : ℂ) * (b : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume := b.2
    rw [← MemLp.toLp_add ha hb]
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
    filter_upwards [Lp.coeFn_add (a : Lp ℂ 2 (volume : Measure ℝ)) b] with x hx
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [hx]; simp [mul_add]
  map_smul' := by
    intro c a
    have ha : MemLp (fun x => ((g x : ℝ) : ℂ) * (a : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume := a.2
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c ha]
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
    filter_upwards [Lp.coeFn_smul c (a : Lp ℂ 2 (volume : Measure ℝ))] with x hx
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [hx]; simp; ring

/-- The multiplication operator acts by multiplication almost everywhere. -/
theorem multiplicationOperator_ae (g : ℝ → ℝ) (ψ : multiplicationDomain g) :
    (multiplicationOperator g ψ : ℝ → ℂ) =ᵐ[volume]
      fun x => ((g x : ℝ) : ℂ) * (ψ : Lp ℂ 2 (volume : Measure ℝ)) x :=
  MemLp.coeFn_toLp
    (show MemLp (fun x => ((g x : ℝ) : ℂ) * (ψ : Lp ℂ 2 (volume : Measure ℝ)) x) 2 volume from ψ.2)

private lemma eigen_ae (g : ℝ → ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hψ : ψ ∈ multiplicationDomain g) (c : ℂ)
    (h : multiplicationOperator g ⟨ψ, hψ⟩ = c • ψ) :
    ∀ᵐ x : ℝ, ((g x : ℝ) : ℂ) * ψ x = c * ψ x := by
  have h1 := multiplicationOperator_ae g ⟨ψ, hψ⟩
  rw [h] at h1
  filter_upwards [h1, Lp.coeFn_smul c ψ] with x hx hx2
  rw [← hx, hx2]; simp

/-- **I.14.T05**, the last statement, the continuous type: the multiplication by `x`, with its
domain in the square-integrable functions of the line, has no eigenvector, so the closed span
`K` of its eigenvectors is zero. -/
theorem multiplication_by_coordinate_continuous_type :
    eigenvectorClosure (multiplicationDomain fun x => x) (multiplicationOperator fun x => x)
      = ⊥ := by
  refine no_eigenvector_continuous_type _ _ fun ψ hψ c hc => ?_
  have h := eigen_ae _ ψ hψ c hc
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hne : ∀ᵐ x : ℝ, x ≠ c.re := by simp [ae_iff]
  filter_upwards [h, hne] with x hx hxc
  have h2 : (((x : ℝ) : ℂ) - c) * ψ x = 0 := by rw [sub_mul, hx, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by rw [← sub_eq_zero.mp h3]; simp) hxc
  · exact h3

/-- **I.14.T05**, the last statement, the mixed type: for the multiplication by `min(x, 0)`, with
its domain in the square-integrable functions of the line, neither the closed span `K` of the
eigenvectors nor its orthogonal complement is zero (the indicator function of `(0, 1]` is an
eigenvector for the value zero, and the indicator function of `(−1, 0]` is orthogonal to every
eigenvector), and some unit vector has a weight on levels strictly between zero and one. -/
theorem multiplication_by_min_zero_mixed_type :
    eigenvectorClosure (multiplicationDomain fun x => min x 0)
        (multiplicationOperator fun x => min x 0) ≠ ⊥ ∧
      (eigenvectorClosure (multiplicationDomain fun x => min x 0)
        (multiplicationOperator fun x => min x 0))ᗮ ≠ ⊥ ∧
      ∃ ψ : Lp ℂ 2 (volume : Measure ℝ), ‖ψ‖ = 1 ∧
        0 < ‖(eigenvectorClosure (multiplicationDomain fun x => min x 0)
          (multiplicationOperator fun x => min x 0)).starProjection ψ‖ ^ 2 ∧
        ‖(eigenvectorClosure (multiplicationDomain fun x => min x 0)
          (multiplicationOperator fun x => min x 0)).starProjection ψ‖ ^ 2 < 1 := by
  set g : ℝ → ℝ := fun x => min x 0 with hg
  set eP : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp [Real.volume_Ioc])
      (1 : ℂ) with heP
  set eM : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioc (a := (-1 : ℝ)) (b := 0)) (by simp [Real.volume_Ioc])
      (1 : ℂ) with heM
  have hnP : eP ≠ 0 := by
    rw [← norm_ne_zero_iff, heP, norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Real.volume_real_Ioc]
  have hnM : eM ≠ 0 := by
    rw [← norm_ne_zero_iff, heM, norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Real.volume_real_Ioc]
  -- `eP` is an eigenvector for the value zero
  have hz : ∀ᵐ x : ℝ, ((g x : ℝ) : ℂ) * eP x = 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
      (hμs := by simp [Real.volume_Ioc]) (c := (1 : ℂ))] with x hx
    rw [heP, hx]
    by_cases hxk : x ∈ Set.Ioc (0 : ℝ) 1
    · simp [hg, min_eq_right hxk.1.le]
    · rw [Set.indicator_of_notMem hxk]; simp
  have hdom : eP ∈ multiplicationDomain g := by
    show MemLp _ 2 volume
    exact (MemLp.zero (ε := ℂ) (α := ℝ)).ae_eq (by filter_upwards [hz] with x hx; rw [hx]; rfl)
  have heig : multiplicationOperator g ⟨eP, hdom⟩ = (0 : ℂ) • eP := by
    rw [zero_smul, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [multiplicationOperator_ae g ⟨eP, hdom⟩, hz] with x hx hx2
    rw [hx]; exact hx2
  have hKP : eP ∈ eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨hdom, 0, heig⟩)
  -- `eM` is orthogonal to every eigenvector
  have hKM : eM ∈ (eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g))ᗮ := by
    have hle : eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g)
        ≤ (Submodule.span ℂ {eM})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_orthogonal _)
      rintro u ⟨hu, c, hc⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, heM,
        L2.inner_indicatorConstLp_one]
      have h := eigen_ae g u hu c hc
      have hneg : ∀ᵐ x : ℝ, x < 0 → u x = 0 := by
        by_cases hc0 : c = 0
        · subst hc0
          exact AbstractPhysics.Unification.FurtherStatements.min_zero_eigen_support u
            (by filter_upwards [h] with x hx; rw [hx, zero_mul])
        · filter_upwards [AbstractPhysics.Unification.FurtherStatements.min_zero_no_other_value
            u c hc0 h] with x hx _
          exact hx
      have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
      have hae : ∀ᵐ x : ℝ, x ∈ Set.Ioc (-1 : ℝ) 0 → u x = 0 := by
        filter_upwards [hneg, hne] with x hx hx0 hxm
        exact hx (lt_of_le_of_ne hxm.2 hx0)
      rw [setIntegral_congr_ae measurableSet_Ioc hae]
      simp
    rw [Submodule.mem_orthogonal']
    intro u hu
    have := hle hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact this
  have h1 : eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g) ≠ ⊥ :=
    fun hb => hnP (by rw [hb] at hKP; exact (Submodule.mem_bot ℂ).mp hKP)
  have h2 : (eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g))ᗮ ≠ ⊥ :=
    fun hb => hnM (by rw [hb] at hKM; exact (Submodule.mem_bot ℂ).mp hKM)
  exact ⟨h1, h2, (energy_type_criteria _ _).2.2.mp ⟨h1, h2⟩⟩

/-- **I.14.X02**, "the value zero with the weight `∫_{x>0} |ψ|²`": for the multiplication by
`min(x, 0)` on the square-integrable functions of the line, the projection on the closed span of
the eigenvectors (all of which belong to the value zero) sends `ψ` to its restriction to the
positive half line, and the weight `‖P ψ‖²` is `∫_{x>0} |ψ|²`. The projection is that on the
eigenspace; its identification with the spectral projection of the cited spectral theorem is not
part of this statement. -/
theorem min_zero_weight_of_level_zero (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ((eigenvectorClosure (multiplicationDomain fun x => min x 0)
        (multiplicationOperator fun x => min x 0)).starProjection ψ : ℝ → ℂ)
        =ᵐ[volume] (Set.Ioi (0 : ℝ)).indicator ψ ∧
      ‖(eigenvectorClosure (multiplicationDomain fun x => min x 0)
        (multiplicationOperator fun x => min x 0)).starProjection ψ‖ ^ 2
        = ∫ x in Set.Ioi (0 : ℝ), ‖ψ x‖ ^ 2 := by
  set g : ℝ → ℝ := fun x => min x 0 with hg
  have hmem : MemLp ((Set.Ioi (0 : ℝ)).indicator ψ) 2 volume :=
    (Lp.memLp ψ).indicator measurableSet_Ioi.nullMeasurableSet
  set v : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _ with hv
  have hvae : (v : ℝ → ℂ) =ᵐ[volume] (Set.Ioi (0 : ℝ)).indicator ψ := hmem.coeFn_toLp
  have hz : ∀ᵐ x : ℝ, ((g x : ℝ) : ℂ) * v x = 0 := by
    filter_upwards [hvae] with x hx
    rw [hx]
    by_cases hxk : x ∈ Set.Ioi (0 : ℝ)
    · have h0 : (0 : ℝ) ≤ x := le_of_lt (Set.mem_Ioi.mp hxk)
      simp only [hg, min_eq_right h0]; simp
    · rw [Set.indicator_of_notMem hxk]; simp
  have hdom : v ∈ multiplicationDomain g := by
    show MemLp _ 2 volume
    exact (MemLp.zero (ε := ℂ) (α := ℝ)).ae_eq (by filter_upwards [hz] with x hx; rw [hx]; rfl)
  have heig : multiplicationOperator g ⟨v, hdom⟩ = (0 : ℂ) • v := by
    rw [zero_smul, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [multiplicationOperator_ae g ⟨v, hdom⟩, hz] with x hx hx2
    rw [hx]; exact hx2
  have hK : v ∈ eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨hdom, 0, heig⟩)
  have hdiff : ∀ᵐ x : ℝ, 0 < x → (ψ - v : Lp ℂ 2 (volume : Measure ℝ)) x = 0 := by
    filter_upwards [Lp.coeFn_sub ψ v, hvae] with x hx hx2 hpos
    rw [hx, Pi.sub_apply, hx2, Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), sub_self]
  have hle : eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g)
      ≤ (Submodule.span ℂ {ψ - v})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro u ⟨hu, c, hc⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_def]
    have h := eigen_ae g u hu c hc
    have hneg : ∀ᵐ x : ℝ, x < 0 → u x = 0 := by
      by_cases hc0 : c = 0
      · subst hc0
        exact AbstractPhysics.Unification.FurtherStatements.min_zero_eigen_support u
          (by filter_upwards [h] with x hx; rw [hx, zero_mul])
      · filter_upwards [AbstractPhysics.Unification.FurtherStatements.min_zero_no_other_value
          u c hc0 h] with x hx _
        exact hx
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
    filter_upwards [hneg, hdiff, hne] with x h1 h2 h3
    rcases lt_or_gt_of_ne h3 with hx | hx
    · rw [h1 hx]; simp
    · rw [h2 hx]; simp
  have hproj : (eigenvectorClosure (multiplicationDomain g) (multiplicationOperator g)).starProjection
      ψ = v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hK fun w hw => ?_
    have := hle hw
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  rw [hproj]
  refine ⟨hvae, ?_⟩
  have hn : ‖v‖ ^ 2 = RCLike.re (inner ℂ v v) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hn, L2.inner_def, ← integral_re (L2.integrable_inner v v),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [hvae] with x hx
  rw [hx]
  by_cases hxk : x ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hxk, Set.indicator_of_mem hxk, inner_self_eq_norm_sq_to_K]; norm_cast
  · rw [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxk]; simp

end MultiplicationOperators

section ThreeSystems

open Matrix AbstractPhysics.AbstractStructure.Action
open AbstractPhysics.Unification.FurtherStatements

/-- The component `a` of the system at the place `i`, `s = σ/2`, acting on the functions of three
two-valued labels. -/
noncomputable def siteSpin (a i : Fin 3) (f : (Fin 3 → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun x => ∑ y : Fin 2, ((1 / 2 : ℂ) • dirMatrix (Pi.single a 1)) (x i) y * f (Function.update x i y)

/-- The component `a` of the action of three two-component systems: the sum over the three
places. -/
noncomputable def totalSpin (a : Fin 3) (f : (Fin 3 → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun x => ∑ i : Fin 3, siteSpin a i f x

/-- **I.14.X03**, the invariant of three systems: with `S_a = Σᵢ s_a⁽ⁱ⁾` the components of the
action of three two-component systems, `s = σ/2`, the quadratic invariant `Σ_a S_a²` is
`¾ + P₀₁ + P₀₂ + P₁₂` with the three exchanges, which is `quadInv`. -/
theorem total_spin_square_is_quadInv (f : (Fin 3 → Fin 2) → ℂ) :
    (fun x => ∑ a : Fin 3, totalSpin a (totalSpin a f) x) = quadInv f := by
  obtain ⟨F, hF⟩ : ∃ F : Fin 2 → Fin 2 → Fin 2 → ℂ, ∀ g, f g = F (g 0) (g 1) (g 2) :=
    ⟨fun p q r => f ![p, q, r], fun g => by
      congr 1; funext i; fin_cases i <;> rfl⟩
  funext x
  have s010 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have s011 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have s012 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have s020 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have s021 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have s022 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have s120 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s121 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s122 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  simp only [quadInv, totalSpin, siteSpin, hF, Function.comp_apply, s010, s011, s012, s020, s021,
    s022, s120, s121, s122, Fin.sum_univ_three, Fin.sum_univ_two, Function.update_apply]
  generalize hp : x 0 = p
  generalize hq : x 1 = q
  generalize hr : x 2 = r
  fin_cases p <;> fin_cases q <;> fin_cases r <;>
    simp [dirMatrix] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **I.14.X03**, "a further operator that commutes with the whole action": every permutation of
the three systems, and so the exchange of the first two, commutes with each component `S_a` of
the action, not only with the quadratic invariant. -/
theorem total_spin_commutes_with_permutations (a : Fin 3) (σ : Equiv.Perm (Fin 3))
    (f : (Fin 3 → Fin 2) → ℂ) (x : Fin 3 → Fin 2) :
    totalSpin a (fun y => f (y ∘ σ)) x = totalSpin a f (x ∘ σ) := by
  simp only [totalSpin, siteSpin]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  have e : Function.update x (σ i) y ∘ σ = Function.update (x ∘ σ) i y := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (σ.injective h))]
  rw [Function.comp_apply, e]

/-- **I.14.X03**, the two copies in the block with the value `¾`: (1) the block on which the three
exchanges sum to zero is kept by every component `S_a` of the action; (2) so is each of its two
parts on which the exchange of the first two systems has the value `1` and the value `−1`
(stated for any value `ε`); (3) every function of the block is the sum of a function of the
first part and one of the second; (4) the two parts have only zero in common. The block is thus
the direct sum of two subspaces, each kept by the whole action, and the exchange, with the values
`1` and `−1`, separates them. That each part has dimension two is not part of this statement. -/
theorem mixed_block_is_two_copies :
    (∀ (a : Fin 3) (f : (Fin 3 → Fin 2) → ℂ),
      (∀ x, f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2) = 0) →
      ∀ x, totalSpin a f (x ∘ Equiv.swap 0 1) + totalSpin a f (x ∘ Equiv.swap 0 2)
        + totalSpin a f (x ∘ Equiv.swap 1 2) = 0) ∧
    (∀ (a : Fin 3) (f : (Fin 3 → Fin 2) → ℂ) (ε : ℂ),
      (∀ x, f (x ∘ Equiv.swap 0 1) = ε * f x) →
      ∀ x, totalSpin a f (x ∘ Equiv.swap 0 1) = ε * totalSpin a f x) ∧
    (∀ f : (Fin 3 → Fin 2) → ℂ,
      (∀ x, f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2) = 0) →
      ∃ fp fm : (Fin 3 → Fin 2) → ℂ, f = fp + fm ∧
        (∀ x, fp (x ∘ Equiv.swap 0 1) + fp (x ∘ Equiv.swap 0 2) + fp (x ∘ Equiv.swap 1 2) = 0) ∧
        (∀ x, fm (x ∘ Equiv.swap 0 1) + fm (x ∘ Equiv.swap 0 2) + fm (x ∘ Equiv.swap 1 2) = 0) ∧
        (∀ x, fp (x ∘ Equiv.swap 0 1) = 1 * fp x) ∧ (∀ x, fm (x ∘ Equiv.swap 0 1) = -1 * fm x)) ∧
    (∀ f : (Fin 3 → Fin 2) → ℂ, (∀ x, f (x ∘ Equiv.swap 0 1) = 1 * f x) →
      (∀ x, f (x ∘ Equiv.swap 0 1) = -1 * f x) → f = 0) := by
  have e1 : ∀ y : Fin 3 → Fin 2, (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = y := by
    intro y; funext i; fin_cases i <;> simp [Function.comp]
  have e2 : ∀ y : Fin 3 → Fin 2,
      (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 = (y ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1 := by
    intro y; funext i; fin_cases i <;> rfl
  have e3 : ∀ y : Fin 3 → Fin 2,
      (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2 = (y ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 1 := by
    intro y; funext i; fin_cases i <;> rfl
  refine ⟨fun a f h x => ?_, fun a f ε h x => ?_, fun f h => ?_, fun f hp hm => ?_⟩
  · rw [← total_spin_commutes_with_permutations, ← total_spin_commutes_with_permutations,
      ← total_spin_commutes_with_permutations]
    simp only [totalSpin, siteSpin]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← mul_add, ← mul_add, h, mul_zero]
  · rw [← total_spin_commutes_with_permutations]
    simp only [totalSpin, siteSpin, h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · refine ⟨fun x => (f x + f (x ∘ Equiv.swap 0 1)) / 2,
      fun x => (f x - f (x ∘ Equiv.swap 0 1)) / 2, ?_, fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => ?_⟩
    · funext x; simp only [Pi.add_apply]; ring
    · have hh := h (x ∘ Equiv.swap 0 1)
      rw [e1, e2, e3] at hh
      simp only [e1]
      linear_combination (1 / 2 : ℂ) * h x + (1 / 2 : ℂ) * hh
    · have hh := h (x ∘ Equiv.swap 0 1)
      rw [e1, e2, e3] at hh
      simp only [e1]
      linear_combination (1 / 2 : ℂ) * h x - (1 / 2 : ℂ) * hh
    · simp only [e1]; ring
    · simp only [e1]; ring
  · funext x
    have h1 := hp x
    have h2 := hm x
    rw [h1] at h2
    simp only [Pi.zero_apply]
    linear_combination (1 / 2 : ℂ) * h2

end ThreeSystems

section CopiesInBlock

open Matrix Kronecker

/-- **I.14.X03**, the first sentence, the form of an invariant built from the action: on a block
`V ⊗ M` on which the action is by the operators `Aᵢ ⊗ 1`, every operator in the algebra
generated by the action (sums, products and multiples of the `Aᵢ ⊗ 1` and of the identity) is
again of the form `B ⊗ 1`. -/
theorem built_from_action_acts_on_carrier {V M ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype M] [DecidableEq M] (A : ι → Matrix V V ℂ) (C : Matrix (V × M) (V × M) ℂ)
    (hC : C ∈ Algebra.adjoin ℂ (Set.range fun i => A i ⊗ₖ (1 : Matrix M M ℂ))) :
    ∃ B : Matrix V V ℂ, C = B ⊗ₖ (1 : Matrix M M ℂ) := by
  induction hC using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨A i, rfl⟩
  | algebraMap r =>
    refine ⟨r • 1, ?_⟩
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy =>
    obtain ⟨B, rfl⟩ := hx; obtain ⟨B', rfl⟩ := hy
    exact ⟨B + B', (Matrix.add_kronecker _ _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨B, rfl⟩ := hx; obtain ⟨B', rfl⟩ := hy
    exact ⟨B * B', by rw [← Matrix.mul_kronecker_mul, mul_one]⟩

/-- **I.14.X03**, the first sentence: "an invariant built from the action itself never separates
the copies inside one block". On a block `V ⊗ M` on which the action is by the operators
`Aᵢ ⊗ 1`, if an operator `C` of the algebra generated by the action has the value `c` on a
vector `v ⊗ m₀` with `m₀ ≠ 0`, it has the same value `c` on `v ⊗ m` for every `m`: the value
does not depend on the copy. Stated for spaces of finite dimension with a basis, the operators
as matrices. -/
theorem invariant_does_not_separate_copies {V M ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype M] [DecidableEq M] (A : ι → Matrix V V ℂ) (C : Matrix (V × M) (V × M) ℂ)
    (hC : C ∈ Algebra.adjoin ℂ (Set.range fun i => A i ⊗ₖ (1 : Matrix M M ℂ)))
    (v : V → ℂ) (m₀ : M → ℂ) (hm₀ : m₀ ≠ 0) (c : ℂ)
    (h : C *ᵥ (fun p : V × M => v p.1 * m₀ p.2) = c • fun p : V × M => v p.1 * m₀ p.2)
    (m : M → ℂ) :
    C *ᵥ (fun p : V × M => v p.1 * m p.2) = c • fun p : V × M => v p.1 * m p.2 := by
  obtain ⟨B, rfl⟩ := built_from_action_acts_on_carrier A C hC
  have key : ∀ m' : M → ℂ, (B ⊗ₖ (1 : Matrix M M ℂ)) *ᵥ (fun p : V × M => v p.1 * m' p.2)
      = fun p : V × M => (B *ᵥ v) p.1 * m' p.2 := by
    intro m'
    funext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp; ring
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hm₀
  rw [key] at h ⊢
  have hBv : B *ᵥ v = c • v := by
    funext i
    have := congrFun h (i, j₀)
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    have h2 : ((B *ᵥ v) i - c * v i) * m₀ j₀ = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hj₀
  rw [hBv]
  funext p
  simp; ring

end CopiesInBlock

section Ball

open Matrix
open scoped ComplexOrder

private lemma diagonal_three_complex_facts (c : Matrix (Fin 3) (Fin 3) ℂ) (u v w : ℝ)
    (h0 : u + v + w = 0) (h2 : u ^ 2 + v ^ 2 + w ^ 2 = 3 / 5) :
    (Matrix.diagonal ![(u : ℂ), v, w]).IsHermitian ∧ (Matrix.diagonal ![(u : ℂ), v, w]).trace = 0 ∧
      (Matrix.diagonal ![(u : ℂ), v, w] * Matrix.diagonal ![(u : ℂ), v, w]).trace.re ≤ 1 ∧
      ((Matrix.diagonal ![(u : ℂ), v, w]
          + ((Real.sqrt ((1 - (Matrix.diagonal ![(u : ℂ), v, w]
              * Matrix.diagonal ![(u : ℂ), v, w]).trace.re) / (3 : ℕ)) : ℝ) : ℂ)
            • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef
        ↔ 0 ≤ u + Real.sqrt (2 / 15) ∧ 0 ≤ v + Real.sqrt (2 / 15) ∧ 0 ≤ w + Real.sqrt (2 / 15)) ∧
      ((Matrix.diagonal ![(u : ℂ), v, w] - c)ᴴ * (Matrix.diagonal ![(u : ℂ), v, w] - c)).trace.re
        = 3 / 5 - 2 * ((c 0 0).re * u + (c 1 1).re * v + (c 2 2).re * w) + (cᴴ * c).trace.re := by
  have htr2 : (Matrix.diagonal ![(u : ℂ), v, w] * Matrix.diagonal ![(u : ℂ), v, w]).trace.re
      = 3 / 5 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
    rw [← h2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  · rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h0
  · rw [htr2]; norm_num
  · rw [htr2]
    have e : ((1 : ℝ) - 3 / 5) / (3 : ℕ) = 2 / 15 := by norm_num
    rw [e]
    have e2 : Matrix.diagonal ![(u : ℂ), v, w]
          + ((Real.sqrt (2 / 15) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        = Matrix.diagonal fun i => ((![u, v, w] i + Real.sqrt (2 / 15) : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [e2, Matrix.posSemidef_diagonal_iff]
    constructor
    · intro h
      have a := h 0; have b := h 1; have d := h 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at a b d
      exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast d⟩
    · rintro ⟨a, b, d⟩ i
      fin_cases i
      · simpa using (by exact_mod_cast a : (0 : ℂ) ≤ ((u + Real.sqrt (2 / 15) : ℝ) : ℂ))
      · simpa using (by exact_mod_cast b : (0 : ℂ) ≤ ((v + Real.sqrt (2 / 15) : ℝ) : ℂ))
      · simpa using (by exact_mod_cast d : (0 : ℂ) ≤ ((w + Real.sqrt (2 / 15) : ℝ) : ℂ))
  · have e : ∀ i j, (Matrix.diagonal ![(u : ℂ), v, w] - c) i j
        = (if i = j then ![(u : ℂ), v, w] i else 0) - c i j := by
      intro i j; rw [Matrix.sub_apply, Matrix.diagonal_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, e,
      Fin.sum_univ_three]
    simp [Complex.mul_re]
    nlinarith

/-- **I.09.P01**, three components, among complex self-adjoint `x`: there are no centre `c` (any
complex matrix) and radius such that, among the traceless self-adjoint complex `x` of size three
with `Tr x² ≤ 1`, the matrix `Q(x) = x + √((1 − Tr x²)/3) · 1` is positive semidefinite exactly
on the closed ball `Tr((x − c)ᴴ(x − c)) ≤ ρ`; nor exactly on the open ball. The proof uses the
six matrices `±diag(2, −1, −1)/√10` and those with the entries permuted. -/
theorem model_domain_three_not_any_complex_ball (c : Matrix (Fin 3) (Fin 3) ℂ) (ρ : ℝ) :
    (¬ ∀ x : Matrix (Fin 3) (Fin 3) ℂ, x.IsHermitian → x.trace = 0 → (x * x).trace.re ≤ 1 →
        ((x + ((Real.sqrt ((1 - (x * x).trace.re) / (3 : ℕ)) : ℝ) : ℂ)
            • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef
          ↔ ((x - c)ᴴ * (x - c)).trace.re ≤ ρ)) ∧
    (¬ ∀ x : Matrix (Fin 3) (Fin 3) ℂ, x.IsHermitian → x.trace = 0 → (x * x).trace.re ≤ 1 →
        ((x + ((Real.sqrt ((1 - (x * x).trace.re) / (3 : ℕ)) : ℝ) : ℂ)
            • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef
          ↔ ((x - c)ᴴ * (x - c)).trace.re < ρ)) := by
  set s : ℝ := 1 / Real.sqrt 10 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hss : s * s = 1 / 10 := by
    rw [hs, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hq1 : s < Real.sqrt (2 / 15) := by
    rw [Real.lt_sqrt hs0.le]; nlinarith
  have hq2 : Real.sqrt (2 / 15) < 2 * s := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have k₁ := diagonal_three_complex_facts c (2 * s) (-s) (-s) (by ring) (by nlinarith)
  have k₂ := diagonal_three_complex_facts c (-s) (2 * s) (-s) (by ring) (by nlinarith)
  have k₃ := diagonal_three_complex_facts c (-s) (-s) (2 * s) (by ring) (by nlinarith)
  have l₁ := diagonal_three_complex_facts c (-(2 * s)) s s (by ring) (by nlinarith)
  have l₂ := diagonal_three_complex_facts c s (-(2 * s)) s (by ring) (by nlinarith)
  have l₃ := diagonal_three_complex_facts c s s (-(2 * s)) (by ring) (by nlinarith)
  have in₁ := k₁.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have in₂ := k₂.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have in₃ := k₃.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have out₁ : ¬ _ := fun h => by have := (l₁.2.2.2.1.mp h).1; linarith
  have out₂ : ¬ _ := fun h => by have := (l₂.2.2.2.1.mp h).2.1; linarith
  have out₃ : ¬ _ := fun h => by have := (l₃.2.2.2.1.mp h).2.2; linarith
  constructor
  · intro h
    have a₁ := (h _ k₁.1 k₁.2.1 k₁.2.2.1).mp in₁
    have a₂ := (h _ k₂.1 k₂.2.1 k₂.2.2.1).mp in₂
    have a₃ := (h _ k₃.1 k₃.2.1 k₃.2.2.1).mp in₃
    have b₁ := fun hb => out₁ ((h _ l₁.1 l₁.2.1 l₁.2.2.1).mpr hb)
    have b₂ := fun hb => out₂ ((h _ l₂.1 l₂.2.1 l₂.2.2.1).mpr hb)
    have b₃ := fun hb => out₃ ((h _ l₃.1 l₃.2.1 l₃.2.2.1).mpr hb)
    rw [k₁.2.2.2.2] at a₁
    rw [k₂.2.2.2.2] at a₂
    rw [k₃.2.2.2.2] at a₃
    rw [l₁.2.2.2.2] at b₁
    have b₁ := not_le.mp b₁
    rw [l₂.2.2.2.2] at b₂
    have b₂ := not_le.mp b₂
    rw [l₃.2.2.2.2] at b₃
    have b₃ := not_le.mp b₃
    linarith
  · intro h
    have a₁ := (h _ k₁.1 k₁.2.1 k₁.2.2.1).mp in₁
    have a₂ := (h _ k₂.1 k₂.2.1 k₂.2.2.1).mp in₂
    have a₃ := (h _ k₃.1 k₃.2.1 k₃.2.2.1).mp in₃
    have b₁ := fun hb => out₁ ((h _ l₁.1 l₁.2.1 l₁.2.2.1).mpr hb)
    have b₂ := fun hb => out₂ ((h _ l₂.1 l₂.2.1 l₂.2.2.1).mpr hb)
    have b₃ := fun hb => out₃ ((h _ l₃.1 l₃.2.1 l₃.2.2.1).mpr hb)
    rw [k₁.2.2.2.2] at a₁
    rw [k₂.2.2.2.2] at a₂
    rw [k₃.2.2.2.2] at a₃
    rw [l₁.2.2.2.2] at b₁
    have b₁ := not_lt.mp b₁
    rw [l₂.2.2.2.2] at b₂
    have b₂ := not_lt.mp b₂
    rw [l₃.2.2.2.2] at b₃
    have b₃ := not_lt.mp b₃
    linarith

end Ball

section AxisAngle

open Matrix AbstractPhysics.AbstractStructure.Action

private lemma half_angle_conjugation (n v : Fin 3 → ℝ) (c s : ℝ) :
    (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • dirMatrix n)ᴴ
        * ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • dirMatrix n)
      = (((c ^ 2 + s ^ 2 * (n ⬝ᵥ n) : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • dirMatrix n).det
      = ((c ^ 2 + s ^ 2 * (n ⬝ᵥ n) : ℝ) : ℂ) ∧
    ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • dirMatrix n)
        * dirMatrix v
        * ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • dirMatrix n)ᴴ
      = dirMatrix ((c ^ 2 - s ^ 2 * (n ⬝ᵥ n)) • v + (2 * c * s) • (n ⨯₃ v)
          + (2 * s ^ 2 * (n ⬝ᵥ v)) • n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dirMatrix, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three,
        Matrix.conjTranspose_apply, Matrix.one_apply] <;>
      ring_nf <;> simp [Complex.I_sq]
    ring
  · simp [dirMatrix, Matrix.det_fin_two, dotProduct, Fin.sum_univ_three]
    ring_nf; simp [Complex.I_sq]
  · simp only [dirMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three,
        Matrix.conjTranspose_apply, Matrix.one_apply, cross_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **I.09.P02 (2)**, the formula in the parenthesis: for a unit vector `n` and an angle `θ` the
matrix `U = cos(θ/2) − i sin(θ/2) n·σ` is unitary of determinant one, and conjugation by it is
the rotation by the angle `θ` about `n`: `U (v·σ) Uᴴ = (R v)·σ` with
`R v = cos θ · v + sin θ · n × v + (1 − cos θ)(n·v) n`. That every rotation of the three
coordinates is of this form is not part of this statement. -/
theorem axis_angle_conjugation_is_rotation (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (Complex.I * (Real.sin (θ / 2) : ℂ)) • dirMatrix n)ᴴ
        * ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (Complex.I * (Real.sin (θ / 2) : ℂ)) • dirMatrix n) = 1) ∧
    ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (Complex.I * (Real.sin (θ / 2) : ℂ)) • dirMatrix n).det = 1 ∧
    ∀ v : Fin 3 → ℝ,
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (Complex.I * (Real.sin (θ / 2) : ℂ)) • dirMatrix n) * dirMatrix v
        * ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          - (Complex.I * (Real.sin (θ / 2) : ℂ)) • dirMatrix n)ᴴ
        = dirMatrix (Real.cos θ • v + Real.sin θ • (n ⨯₃ v)
            + ((1 - Real.cos θ) * (n ⬝ᵥ v)) • n) := by
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq' (θ / 2)
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith
  have hsin : Real.sin θ = 2 * Real.cos (θ / 2) * Real.sin (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have one : (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 * (n ⬝ᵥ n) : ℝ) = 1 := by
    rw [hn, mul_one, hcs]
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [(half_angle_conjugation n n _ _).1, one]; simp
  · rw [(half_angle_conjugation n n _ _).2.1, one]; simp
  · rw [(half_angle_conjugation n v _ _).2.2, hn, mul_one]
    congr 2
    · congr 1
      · rw [hcos]
      · rw [hsin]
    · congr 1
      have e : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by rw [hcos]; linarith
      rw [e]

end AxisAngle

section MixtureRoutes

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory PhaseOne.CoverageFoundations

/-- The sum over the sectors for a preparation with occupations `(a, b)`: the weights
`|⟨n, m| v⟩|²` with the phases of the energy differences `E_{nm} − E_{ab}`. For `a = b = 0` this
is the sum `sectors` of the state without quanta. -/
noncomputable def sectorsFrom (ε₁ ε₂ g θ : ℝ) (a b : ℕ) (v : Occ) : ℂ :=
  ∑' p : ℕ × ℕ, ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ) * ph (θ * (en ε₁ ε₂ g p.1 p.2 - en ε₁ ε₂ g a b))

/-- The value of a correlation in the diagonal mixture with the weights `p`: the trace of the
diagonal state against the operator, `Σ p_{nm} ⟨n, m| A |n, m⟩`, with `c n m` the diagonal
element. -/
noncomputable def mixtureValue (p : ℕ × ℕ → ℝ) (c : ℕ → ℕ → ℂ) : ℂ :=
  ∑' x : ℕ × ℕ, (p x : ℂ) * c x.1 x.2

/-- For the state without quanta the sum over sectors is the one of the package. -/
theorem sectorsFrom_ground (ε₁ ε₂ g θ : ℝ) (v : Occ) :
    sectorsFrom ε₁ ε₂ g θ 0 0 v = sectors ε₁ ε₂ g θ v := rfl

private lemma sectorsFrom_single (ε₁ ε₂ g θ : ℝ) (a b a' b' : ℕ) (c : ℂ) (v : Occ)
    (hv : ∀ n m, v n m = if n = a' ∧ m = b' then c else 0) :
    sectorsFrom ε₁ ε₂ g θ a b v
      = ((‖c‖ ^ 2 : ℝ) : ℂ) * ph (θ * (en ε₁ ε₂ g a' b' - en ε₁ ε₂ g a b)) := by
  unfold sectorsFrom
  rw [tsum_eq_single (a', b')]
  · simp [hv]
  · rintro ⟨n, m⟩ h
    have : ¬ (n = a' ∧ m = b') := fun e => h (by rw [e.1, e.2])
    simp [hv, this]

private lemma norm_sqrt_sq (k : ℕ) : ((‖((Real.sqrt (k + 1) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) + 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  push_cast; ring

/-- **I.17.C01**, the two routes for each term of a mixture: for the preparation with occupations
`(a, b)` the sum over sectors, with the weights `|⟨n, m| B† |a, b⟩|²` and the phases of the
energy differences, equals the value of the direct route (ordered products of evolved
operators), for `C₁` (`B† = a₁†`), for `C₂` (`B† = a₂†`) and for `D` (`B† = a₂† a₁†`). -/
theorem mixture_term_two_routes (ε₁ ε₂ g θ : ℝ) (a b : ℕ) :
    sectorsFrom ε₁ ε₂ g θ a b (raise₁ (basis a b))
        = heis ε₁ ε₂ g θ lower₁ (raise₁ (basis a b)) a b ∧
      sectorsFrom ε₁ ε₂ g θ a b (raise₂ (basis a b))
        = heis ε₁ ε₂ g θ lower₂ (raise₂ (basis a b)) a b ∧
      sectorsFrom ε₁ ε₂ g θ a b (raise₂ (raise₁ (basis a b)))
        = heis ε₁ ε₂ g θ lower₁ (heis ε₁ ε₂ g θ lower₂ (raise₂ (raise₁ (basis a b)))) a b := by
  have r1 : ∀ n m, raise₁ (basis a b) n m
      = if n = a + 1 ∧ m = b then ((Real.sqrt (a + 1) : ℝ) : ℂ) else 0 := by
    intro n m
    rcases n with _ | k
    · simp [raise₁]
    · by_cases h : k = a ∧ m = b
      · obtain ⟨rfl, rfl⟩ := h; simp [raise₁, basis]
      · have h' : ¬ (k + 1 = a + 1 ∧ m = b) := fun e => h ⟨by omega, e.2⟩
        simp [raise₁, basis, h]
  have r2 : ∀ n m, raise₂ (basis a b) n m
      = if n = a ∧ m = b + 1 then ((Real.sqrt (b + 1) : ℝ) : ℂ) else 0 := by
    intro n m
    rcases m with _ | k
    · simp [raise₂]
    · by_cases h : n = a ∧ k = b
      · obtain ⟨rfl, rfl⟩ := h; simp [raise₂, basis]
      · have h' : ¬ (n = a ∧ k + 1 = b + 1) := fun e => h ⟨e.1, by omega⟩
        simp [raise₂, basis, h]
  have r21 : ∀ n m, raise₂ (raise₁ (basis a b)) n m
      = if n = a + 1 ∧ m = b + 1
          then ((Real.sqrt (a + 1) * Real.sqrt (b + 1) : ℝ) : ℂ) else 0 := by
    intro n m
    rcases m with _ | k
    · simp [raise₂]
    · show (Real.sqrt (k + 1) : ℂ) * raise₁ (basis a b) n k = _
      rw [r1]
      by_cases h : n = a + 1 ∧ k = b
      · obtain ⟨rfl, rfl⟩ := h; simp; ring
      · have h' : ¬ (n = a + 1 ∧ k + 1 = b + 1) := fun e => h ⟨e.1, by omega⟩
        simp [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [mixture_two_point, sectorsFrom_single _ _ _ _ a b (a + 1) b _ _ r1, norm_sqrt_sq]
    congr 2; simp only [en]; push_cast; ring
  · rw [mixture_two_point_second, sectorsFrom_single _ _ _ _ a b a (b + 1) _ _ r2, norm_sqrt_sq]
    congr 2; simp only [en]; push_cast; ring
  · rw [mixture_four_point, sectorsFrom_single _ _ _ _ a b (a + 1) (b + 1) _ _ r21]
    have hn : ((‖((Real.sqrt (a + 1) * Real.sqrt (b + 1) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)
        = ((a : ℂ) + 1) * ((b : ℂ) + 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    rw [hn]
    congr 2; simp only [en]; push_cast; ring

/-- **I.17.C01**, "for a diagonal mixture with weights `p_{nm}` both routes give the same series":
the correlation in the diagonal mixture, `Σ p_{nm} ⟨n, m| · |n, m⟩`, computed by the direct route
and by the route of spectral sums, is for `C₁` the series `Σ p_{nm} (n + 1) e^{−iθ(ε₁ + g m)}`,
for `C₂` the series `Σ p_{nm} (m + 1) e^{−iθ(ε₂ + g n)}`, and for `D` the series
`Σ p_{nm} (n + 1)(m + 1) e^{−iθ(ε₁ + ε₂ + g(n + m + 1))}`. The equalities are of the series term
by term and hold for any weights; the summability is the subject of `mixture_summable`,
`mixture_two_point_second_summable` and `mixture_four_point_summable`. -/
theorem mixture_correlations_two_routes (ε₁ ε₂ g θ : ℝ) (p : ℕ × ℕ → ℝ) :
    (mixtureValue p (fun a b => heis ε₁ ε₂ g θ lower₁ (raise₁ (basis a b)) a b)
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.1 : ℂ) + 1) * ph (θ * (ε₁ + g * x.2))) ∧
      mixtureValue p (fun a b => sectorsFrom ε₁ ε₂ g θ a b (raise₁ (basis a b)))
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.1 : ℂ) + 1) * ph (θ * (ε₁ + g * x.2)))) ∧
    (mixtureValue p (fun a b => heis ε₁ ε₂ g θ lower₂ (raise₂ (basis a b)) a b)
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.2 : ℂ) + 1) * ph (θ * (ε₂ + g * x.1))) ∧
      mixtureValue p (fun a b => sectorsFrom ε₁ ε₂ g θ a b (raise₂ (basis a b)))
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.2 : ℂ) + 1) * ph (θ * (ε₂ + g * x.1)))) ∧
    (mixtureValue p (fun a b =>
          heis ε₁ ε₂ g θ lower₁ (heis ε₁ ε₂ g θ lower₂ (raise₂ (raise₁ (basis a b)))) a b)
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.1 : ℂ) + 1) * ((x.2 : ℂ) + 1)
            * ph (θ * (ε₁ + ε₂ + g * (x.1 + x.2 + 1)))) ∧
      mixtureValue p (fun a b => sectorsFrom ε₁ ε₂ g θ a b (raise₂ (raise₁ (basis a b))))
        = ∑' x : ℕ × ℕ, (p x : ℂ) * (((x.1 : ℂ) + 1) * ((x.2 : ℂ) + 1)
            * ph (θ * (ε₁ + ε₂ + g * (x.1 + x.2 + 1))))) := by
  unfold mixtureValue
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact tsum_congr fun x => by
      simp only []
      rw [mixture_two_point]
  · exact tsum_congr fun x => by
      simp only []
      rw [(mixture_term_two_routes ε₁ ε₂ g θ x.1 x.2).1, mixture_two_point]
  · exact tsum_congr fun x => by
      simp only []
      rw [mixture_two_point_second]
  · exact tsum_congr fun x => by
      simp only []
      rw [(mixture_term_two_routes ε₁ ε₂ g θ x.1 x.2).2.1, mixture_two_point_second]
  · exact tsum_congr fun x => by
      simp only []
      rw [mixture_four_point]
  · exact tsum_congr fun x => by
      simp only []
      rw [(mixture_term_two_routes ε₁ ε₂ g θ x.1 x.2).2.2, mixture_four_point]

end MixtureRoutes

end PhaseOne.CoverageFoundationsRemainder
