import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Logarithmic and time means

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open Real Filter Topology Finset

/-- For `t ≥ 1`: `log t ≥ 2 (t − 1)/(t + 1)`. -/
theorem log_ge_of_one_le (t : ℝ) (ht : 1 ≤ t) : 2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let f : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hf : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt f (1 / x - 4 / (x + 1) ^ 2) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
    have hx1 : x + 1 ≠ 0 := by linarith
    have h1 := Real.hasDerivAt_log hx0.ne'
    have a := ((hasDerivAt_id' x).sub_const 1).const_mul (2 : ℝ)
    have b := (hasDerivAt_id' x).add_const (1 : ℝ)
    have h2 := a.div b hx1
    have := h1.sub h2
    convert this using 1
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) ?_
    · rw [interior_Ici] at hx
      exact (hf x (show (1 : ℝ) ≤ x from le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (1 : ℝ) ≤ x := le_of_lt hx
      rw [(hf x hx').deriv]
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx'
      have e : 1 / x - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp; ring
      rw [e]; positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [f, Real.log_one, sub_self, mul_zero, zero_div] at h
  linarith

/-- QU-T012. The logarithmic mean is at most the arithmetic mean: for `0 < a < b`,
`(b − a)/(log b − log a) ≤ (a + b)/2`. -/
theorem logMean_le_arith (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (b - a) / (Real.log b - Real.log a) ≤ (a + b) / 2 := by
  have hb : 0 < b := lt_trans ha hab
  have ht : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have h := log_ge_of_one_le (b / a) ht
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hpos : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have e : 2 * (b / a - 1) / (b / a + 1) = 2 * (b - a) / (a + b) := by
    field_simp; ring
  rw [e] at h
  rw [div_le_iff₀ hpos]
  have hs : 0 < a + b := by linarith
  rw [div_le_iff₀ hs] at h
  nlinarith

/-- QU-T012. The integral of the interpolation `a^{1−u} b^u = a e^{u (log b − log a)}` over
`[0, 1]` is the logarithmic mean. -/
theorem integral_interpolation (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∫ u in (0 : ℝ)..1, a * Real.exp (u * (Real.log b - Real.log a))
      = (b - a) / (Real.log b - Real.log a) := by
  set c := Real.log b - Real.log a with hc
  have hc0 : c ≠ 0 := by
    rw [hc, sub_ne_zero]
    intro h
    exact hab (Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h.symm)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => a * Real.exp (u * c) / c) (a * Real.exp (u * c)) u := by
    intro u _
    have h := (((hasDerivAt_id' u).mul_const c).exp.const_mul a).div_const c
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.intervalIntegrable (by fun_prop)) _ _)]
  have e : Real.exp (1 * c) = b / a := by
    rw [one_mul, hc, Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
  rw [e]; simp only [zero_mul, Real.exp_zero, mul_one]
  field_simp

/-- QU-T012. A sum of non-negative coefficients times logarithmic means is at most the same
sum with arithmetic means. -/
theorem bkm_le {ι : Type*} (s : Finset ι) (c L p q : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hL : ∀ i ∈ s, L i ≤ (p i + q i) / 2) :
    ∑ i ∈ s, c i * L i ≤ ∑ i ∈ s, c i * ((p i + q i) / 2) :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hL i hi) (hc i hi)

/-- M4-T028. The time mean of `e^{iωt}` over `[0, T]`. -/
noncomputable def timeMean (ω T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)

theorem timeMean_zero (T : ℝ) (hT : T ≠ 0) : timeMean 0 T = 1 := by
  simp [timeMean, hT]

/-- M4-T028. For `ω ≠ 0` and `T > 0`: `|mean| ≤ 2/(|ω| T)`. -/
theorem norm_timeMean_le (ω T : ℝ) (hω : ω ≠ 0) (hT : 0 < T) :
    ‖timeMean ω T‖ ≤ 2 / (|ω| * T) := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω)
  have hint : ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)
      = (Complex.exp (Complex.I * ω * T) - 1) / (Complex.I * ω) := by
    rw [integral_exp_mul_complex hc]; simp
  rw [timeMean, hint, norm_mul, norm_div, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT]
  have h1 : ‖Complex.exp (Complex.I * ω * T) - 1‖ ≤ 2 := by
    have e : Complex.I * (ω : ℂ) * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
    calc ‖Complex.exp (Complex.I * ω * T) - 1‖ ≤ ‖Complex.exp (Complex.I * ω * T)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [e, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hω' : 0 < |ω| := abs_pos.mpr hω
  rw [show T⁻¹ * (‖Complex.exp (Complex.I * ω * T) - 1‖ / |ω|)
    = ‖Complex.exp (Complex.I * ω * T) - 1‖ / (|ω| * T) by field_simp]
  exact div_le_div_of_nonneg_right h1 (mul_pos hω' hT).le

/-- M4-T028. For `ω ≠ 0` the time mean tends to zero. -/
theorem tendsto_timeMean (ω : ℝ) (hω : ω ≠ 0) : Tendsto (timeMean ω) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hω' : 0 < |ω| := abs_pos.mpr hω
  have hlim : Tendsto (fun T : ℝ => 2 / (|ω| * T)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 / |ω|)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun T : ℝ => (2 / |ω|) / T) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    refine h2.congr fun T => ?_
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact norm_timeMean_le ω T hω hT

/-- M4-T028. The long-time mean square of a finite sum of oscillations with distinct
frequencies: `Σ_{k,l} conj(C_k) C_l · mean(e^{i(ω_l − ω_k)t}) → Σ_k |C_k|²`. -/
theorem tendsto_mean_square {ι : Type*} [DecidableEq ι] (s : Finset ι) (C : ι → ℂ) (ω : ι → ℝ)
    (hinj : ∀ k ∈ s, ∀ l ∈ s, ω k = ω l → k = l) :
    Tendsto (fun T : ℝ => ∑ k ∈ s, ∑ l ∈ s,
        (starRingEnd ℂ) (C k) * C l * timeMean (ω l - ω k) T) atTop
      (𝓝 (∑ k ∈ s, ((Complex.normSq (C k) : ℝ) : ℂ))) := by
  have key : ∀ k ∈ s, Tendsto (fun T : ℝ => ∑ l ∈ s,
      (starRingEnd ℂ) (C k) * C l * timeMean (ω l - ω k) T) atTop
      (𝓝 ((Complex.normSq (C k) : ℝ) : ℂ)) := by
    intro k hk
    have e : ((Complex.normSq (C k) : ℝ) : ℂ)
        = ∑ l ∈ s, if l = k then (starRingEnd ℂ) (C k) * C k else 0 := by
      rw [sum_ite_eq' s k, if_pos hk, Complex.normSq_eq_conj_mul_self]
    rw [e]
    refine tendsto_finsetSum s fun l hl => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [if_pos rfl]
      have : ∀ᶠ T : ℝ in atTop, (starRingEnd ℂ) (C l) * C l * timeMean (ω l - ω l) T
          = (starRingEnd ℂ) (C l) * C l := by
        filter_upwards [eventually_gt_atTop 0] with T hT
        rw [sub_self, timeMean_zero T hT.ne', mul_one]
      exact (tendsto_congr' this).mpr tendsto_const_nhds
    · rw [if_neg hlk]
      have hne : ω l - ω k ≠ 0 := fun h => hlk (hinj l hl k hk (sub_eq_zero.mp h))
      have := (tendsto_timeMean (ω l - ω k) hne).const_mul ((starRingEnd ℂ) (C k) * C l)
      simpa using this
  exact tendsto_finsetSum s key

end

end AbstractPhysics.AbstractStructure.Statistics
