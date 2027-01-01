import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumMechanics.NormConservation

/-!
# Scalar hamiltonian

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open MeasureTheory Filter Topology ComplexConjugate Set Real intervalIntegral

theorem li_ii {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : LocallyIntegrable f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (h.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- If `F` and `h` are integrable on the line and `F b - F a = ∫_a^b h`, then `∫ h = 0`. -/
theorem integral_zero_of_primitive (F h : ℝ → ℝ) (hF : Integrable F) (hh : Integrable h)
    (hp : ∀ x, F x = F 0 + ∫ t in (0:ℝ)..x, h t) : ∫ t, h t = 0 := by
  have hT : Tendsto F atTop (𝓝 (F 0 + ∫ t in Ioi (0:ℝ), h t)) := by
    have := (intervalIntegral_tendsto_integral_Ioi 0 hh.integrableOn tendsto_id).const_add (F 0)
    exact this.congr fun x => (hp x).symm
  have hB : Tendsto F atBot (𝓝 (F 0 - ∫ t in Iic (0:ℝ), h t)) := by
    have := (intervalIntegral_tendsto_integral_Iic 0 hh.integrableOn tendsto_id).const_sub (F 0)
    refine this.congr fun x => ?_
    rw [hp x, intervalIntegral.integral_symm x 0]; simp [sub_eq_add_neg]
  have e1 : F 0 + ∫ t in Ioi (0:ℝ), h t = 0 := by
    apply IntegrableAtFilter.eq_zero_of_tendsto (hF.integrableAtFilter atTop) ?_ hT
    intro s hs
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    apply top_unique; rw [← Real.volume_Ici (a := b)]; exact measure_mono hb
  have e2 : F 0 - ∫ t in Iic (0:ℝ), h t = 0 := by
    apply IntegrableAtFilter.eq_zero_of_tendsto (hF.integrableAtFilter atBot) ?_ hB
    intro s hs
    obtain ⟨b, hb⟩ := mem_atBot_sets.mp hs
    apply top_unique; rw [← Real.volume_Iic (a := b)]; exact measure_mono hb
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hh.integrableOn hh.integrableOn]; linarith

/-- Real function with a locally integrable weak derivative. -/
theorem primitive_x_sq (u u' : ℝ → ℝ) (hu' : LocallyIntegrable u')
    (hu : ∀ x, u x = u 0 + ∫ t in (0:ℝ)..x, u' t) (x : ℝ) :
    x * (u x * u x) = ∫ t in (0:ℝ)..x, (u t * u t + 2 * (t * u t * u' t)) := by
  have ii : ∀ a b, IntervalIntegrable u' volume a b := li_ii hu'
  have ac : AbsolutelyContinuousOnInterval u 0 x := by
    have h1 := (ii 0 x).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u 0) 0 x :=
      (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    have := h2.fun_add h1
    rwa [show (fun y => u 0 + ∫ t in (0:ℝ)..y, u' t) = u from funext fun y => (hu y).symm] at this
  have aid : AbsolutelyContinuousOnInterval (fun y : ℝ => y) 0 x :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have aF := aid.fun_mul (ac.fun_mul ac)
  have key := aF.integral_deriv_eq_sub
  simp only [zero_mul, sub_zero] at key
  rw [← key]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hu'] with y hy _
  have hd : HasDerivAt u (u' y) y := by
    have := (hy 0).const_add (u 0)
    rwa [show (fun y => u 0 + ∫ t in (0:ℝ)..y, u' t) = u from funext fun y => (hu y).symm] at this
  have hF : HasDerivAt (fun i => i * (u i * u i)) (1 * (u y * u y) + y * (u' y * u y + u y * u' y)) y :=
    (hasDerivAt_id' y).mul (hd.mul hd)
  rw [hF.deriv]; ring

/-- The identity on the whole common domain on the line: `ψ`, `xψ`, `ψ'` square-integrable, `ψ` the
continuous representative (a primitive of its weak derivative `ψ'`). -/
theorem position_momentum_identity_domain (ψ ψ' : ℝ → ℂ)
    (h0 : MemLp ψ 2) (hx : MemLp (fun x : ℝ => (x : ℂ) * ψ x) 2) (h1 : MemLp ψ' 2)
    (hψ : ∀ x, ψ x = ψ 0 + ∫ t in (0:ℝ)..x, ψ' t) :
    (∫ x : ℝ, conj ((x : ℂ) * ψ x) * ψ' x) + ∫ x : ℝ, conj (ψ' x) * ((x : ℂ) * ψ x)
      = -∫ x : ℝ, conj (ψ x) * ψ x := by
  have hl : LocallyIntegrable ψ' := h1.locallyIntegrable (by norm_num)
  have i1 : Integrable fun x : ℝ => conj ((x : ℂ) * ψ x) * ψ' x := (hx.star).integrable_mul h1
  have i2 : Integrable fun x : ℝ => conj (ψ' x) * ((x : ℂ) * ψ x) := (h1.star).integrable_mul hx
  have i3 : Integrable fun x : ℝ => conj (ψ x) * ψ x := (h0.star).integrable_mul h0
  have i4 : Integrable fun x : ℝ => conj (ψ x) * ((x : ℂ) * ψ x) := (h0.star).integrable_mul hx
  have lr : LocallyIntegrable fun x => (ψ' x).re := locallyIntegrable_iff.mpr fun k hk => (hl.integrableOn_isCompact hk).re
  have li : LocallyIntegrable fun x => (ψ' x).im := locallyIntegrable_iff.mpr fun k hk => (hl.integrableOn_isCompact hk).im
  have hii : ∀ x, IntervalIntegrable ψ' volume 0 x := fun x => li_ii hl 0 x
  have pr : ∀ x, (ψ x).re = (ψ 0).re + ∫ t in (0:ℝ)..x, (ψ' t).re := by
    intro x
    have := Complex.reCLM.intervalIntegral_comp_comm (hii x)
    simp only [Complex.reCLM_apply] at this
    rw [this, ← Complex.add_re, ← hψ x]
  have pim : ∀ x, (ψ x).im = (ψ 0).im + ∫ t in (0:ℝ)..x, (ψ' t).im := by
    intro x
    have := Complex.imCLM.intervalIntegral_comp_comm (hii x)
    simp only [Complex.imCLM_apply] at this
    rw [this, ← Complex.add_im, ← hψ x]
  let h : ℝ → ℝ := fun t => (conj (ψ t) * ψ t + (conj ((t : ℂ) * ψ t) * ψ' t + conj (ψ' t) * ((t : ℂ) * ψ t))).re
  let F : ℝ → ℝ := fun t => (conj (ψ t) * ((t : ℂ) * ψ t)).re
  have itot := i3.add (i1.add i2)
  have hh : Integrable h := itot.re
  have hF : Integrable F := i4.re
  have eh : ∀ t, h t = ((ψ t).re * (ψ t).re + 2 * (t * (ψ t).re * (ψ' t).re))
      + ((ψ t).im * (ψ t).im + 2 * (t * (ψ t).im * (ψ' t).im)) := by
    intro t; simp [h]; ring
  have prim : ∀ x, F x = F 0 + ∫ t in (0:ℝ)..x, h t := by
    intro x
    have a := primitive_x_sq _ _ lr pr x
    have b := primitive_x_sq _ _ li pim x
    have cψ : Continuous ψ := by
      have : ψ = fun x => ψ 0 + ∫ t in (0:ℝ)..x, ψ' t := funext hψ
      rw [this]
      exact continuous_const.add (intervalIntegral.continuous_primitive (li_ii hl) 0)
    have ia : IntervalIntegrable (fun t => (ψ t).re * (ψ t).re + 2 * (t * (ψ t).re * (ψ' t).re)) volume 0 x :=
      ((by fun_prop : Continuous fun t => (ψ t).re * (ψ t).re).intervalIntegrable _ _).add
        (((li_ii lr 0 x).continuousOn_mul
          (by fun_prop : Continuous fun t : ℝ => t * (ψ t).re).continuousOn).const_mul 2)
    have ib : IntervalIntegrable (fun t => (ψ t).im * (ψ t).im + 2 * (t * (ψ t).im * (ψ' t).im)) volume 0 x :=
      ((by fun_prop : Continuous fun t => (ψ t).im * (ψ t).im).intervalIntegrable _ _).add
        (((li_ii li 0 x).continuousOn_mul
          (by fun_prop : Continuous fun t : ℝ => t * (ψ t).im).continuousOn).const_mul 2)
    simp_rw [eh]
    rw [intervalIntegral.integral_add ia ib, ← a, ← b]
    simp [F]; ring
  have z := integral_zero_of_primitive F h hF hh prim
  have hre : ∀ t, ((h t : ℝ) : ℂ) = conj (ψ t) * ψ t + (conj ((t : ℂ) * ψ t) * ψ' t + conj (ψ' t) * ((t : ℂ) * ψ t)) := by
    intro t
    apply Complex.ext
    · simp [h]
    · simp; ring
  have zc : ∫ t : ℝ, (conj (ψ t) * ψ t + (conj ((t : ℂ) * ψ t) * ψ' t + conj (ψ' t) * ((t : ℂ) * ψ t))) = 0 := by
    simp_rw [← hre]; rw [integral_complex_ofReal, z]; simp
  have s1 := integral_add i3 (i1.add i2)
  have s2 := integral_add i1 i2
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2] at zc
  linear_combination zc

/-- P06, statement 3 in the form of the two operators: with `X ψ = x ψ` and `P ψ = −iħ ψ′`,
`∫ conj(Xψ) Pψ − ∫ conj(Pψ) Xψ = iħ ∫ conj ψ ψ`, from the identity of `PhaseOne.Scalar`
(given here as the hypothesis `hid`, so that this file stands alone). -/
theorem commutator_form (ψ ψ' : ℝ → ℂ) (ħ : ℝ)
    (hid : (∫ x : ℝ, (x : ℂ) * conj (ψ x) * ψ' x) + ∫ x : ℝ, (x : ℂ) * conj (ψ' x) * ψ x
      = -∫ x : ℝ, conj (ψ x) * ψ x) :
    (∫ x : ℝ, conj ((x : ℂ) * ψ x) * (-(Complex.I * ħ) * ψ' x))
      - ∫ x : ℝ, conj (-(Complex.I * ħ) * ψ' x) * ((x : ℂ) * ψ x)
      = Complex.I * ħ * ∫ x : ℝ, conj (ψ x) * ψ x := by
  have e1 : (∫ x : ℝ, conj ((x : ℂ) * ψ x) * (-(Complex.I * ħ) * ψ' x))
      = -(Complex.I * ħ) * ∫ x : ℝ, (x : ℂ) * conj (ψ x) * ψ' x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]; ring
  have e2 : (∫ x : ℝ, conj (-(Complex.I * ħ) * ψ' x) * ((x : ℂ) * ψ x))
      = (Complex.I * ħ) * ∫ x : ℝ, (x : ℂ) * conj (ψ' x) * ψ x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [e1, e2]
  linear_combination (-(Complex.I * ħ)) * hid

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open MeasureTheory ComplexConjugate

theorem position_momentum_identity (ψ ψ' : ℝ → ℂ) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h1 : Integrable fun x : ℝ => (x : ℂ) * conj (ψ x) * ψ' x)
    (h2 : Integrable fun x : ℝ => (x : ℂ) * conj (ψ' x) * ψ x)
    (h3 : Integrable fun x : ℝ => conj (ψ x) * ψ x)
    (h4 : Integrable fun x : ℝ => (x : ℂ) * conj (ψ x) * ψ x) :
    (∫ x : ℝ, (x : ℂ) * conj (ψ x) * ψ' x) + ∫ x : ℝ, (x : ℂ) * conj (ψ' x) * ψ x
      = -∫ x : ℝ, conj (ψ x) * ψ x := by
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ) * conj (ψ y)) (1 * conj (ψ x) + (x : ℂ) * conj (ψ' x)) x := by
    intro x
    have ha : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
    have hb : HasDerivAt (fun y : ℝ => conj (ψ y)) (conj (ψ' x)) x := (hψ x).star
    exact ha.mul hb
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => (y : ℂ) * conj (ψ y)) (u' := fun x : ℝ => 1 * conj (ψ x) + (x : ℂ) * conj (ψ' x))
    (v := ψ) (v' := ψ') (fun x _ => hu x) (fun x _ => hψ x) h1
    (by
      have := h3.add h2
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply]; ring)
    h4
  have hsplit : (∫ x : ℝ, (1 * conj (ψ x) + (x : ℂ) * conj (ψ' x)) * ψ x)
      = (∫ x : ℝ, conj (ψ x) * ψ x) + ∫ x : ℝ, (x : ℂ) * conj (ψ' x) * ψ x := by
    rw [← integral_add h3 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [key, hsplit]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open MeasureTheory ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem vector_uncertainty (u v ψ : E) (c : ℝ)
    (h : inner ℂ u v - inner ℂ v u = Complex.I * c * (‖ψ‖ ^ 2 : ℝ)) :
    |c| * ‖ψ‖ ^ 2 ≤ 2 * (‖u‖ * ‖v‖) := by
  have h1 : ‖inner ℂ u v - inner ℂ v u‖ ≤ ‖u‖ * ‖v‖ + ‖v‖ * ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm u v) (norm_inner_le_norm v u))
  rw [h] at h1
  have h2 : ‖Complex.I * (c : ℂ) * ((‖ψ‖ ^ 2 : ℝ) : ℂ)‖ = |c| * ‖ψ‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ‖ ^ 2)]
  rw [h2] at h1
  linarith

theorem uncertainty_with_means (u v ψ : E) (a b c : ℝ)
    (hu : inner ℂ u ψ = inner ℂ ψ u) (hv : inner ℂ v ψ = inner ℂ ψ v)
    (h : inner ℂ u v - inner ℂ v u = Complex.I * c * (‖ψ‖ ^ 2 : ℝ)) :
    |c| * ‖ψ‖ ^ 2 ≤ 2 * (‖u - (a : ℂ) • ψ‖ * ‖v - (b : ℂ) • ψ‖) := by
  apply vector_uncertainty
  rw [← h]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [hu, hv]; ring

theorem norm_conserved_with_potential (T : E →ₗ[ℂ] E) (B : E →L[ℂ] E) (ψ : ℝ → E) (D : Submodule ℂ E)
    (hs : ∀ x ∈ D, ∀ y ∈ D, inner ℂ (T x) y = inner ℂ x (T y))
    (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y))
    (hd : ∀ t, ψ t ∈ D) (hψ : ∀ t, HasDerivAt ψ (-Complex.I • (T (ψ t) + B (ψ t))) t) (t : ℝ) :
    HasDerivAt (fun t => inner ℂ (ψ t) (ψ t)) (0 : ℂ) t :=
  AbstractPhysics.QuantumPhysics.QuantumMechanics.norm_conserved (T + B.toLinearMap) ψ D
    (fun x hx y hy => by simp [inner_add_left, inner_add_right, hs x hx y hy, hB x y]) hd
    (fun t => by simpa using hψ t) t

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
