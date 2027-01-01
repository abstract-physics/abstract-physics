import Mathlib

/-!
# Periods

Node of the theory: `AbstractStructure.Variation`.
-/

namespace AbstractPhysics.AbstractStructure.Variation

section

open MeasureTheory Filter Topology ComplexConjugate Set Real intervalIntegral

/-- Euler–Lagrange expression of `a(q) q̇`, with the partial derivatives as derivatives of the Lagrangian. -/
theorem euler_lagrange_of_closed_term (a a' : ℝ → ℝ) (ha : ∀ x, HasDerivAt a (a' x) x)
    (q q' : ℝ → ℝ) (hq : ∀ t, HasDerivAt q (q' t) t) (t : ℝ) :
    deriv (fun x => a x * q' t) (q t) - deriv (fun s => deriv (fun v => a (q s) * v) (q' s)) t = 0 := by
  have h1 : deriv (fun x => a x * q' t) (q t) = a' (q t) * q' t := ((ha (q t)).mul_const _).deriv
  have h2 : (fun s => deriv (fun v => a (q s) * v) (q' s)) = fun s => a (q s) := by
    funext s; simpa using ((hasDerivAt_id (q' s)).const_mul (a (q s))).deriv
  have h3 : deriv (fun s => a (q s)) t = a' (q t) * q' t := ((ha (q t)).comp t (hq t)).deriv
  rw [h1, h2, h3, sub_self]

/-- A particle on the circle with a force `f` of period `2π`. Closed histories; response in the direction
`v` is `∫ (f(q) − m q̈) v dt`. Shifting a closed history once round the circle (`v = 1`) gives a loop of
histories; the integral of the response along it is `T ∮ f`. -/
theorem response_period_of_force (f q p p' : ℝ → ℝ) (m T : ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) (hq : Continuous q)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hclosed : p T = p 0) :
    ∫ s in (0:ℝ)..2 * π, ∫ t in (0:ℝ)..T, (f (q t + s) - m * p' t) * 1 = T * ∫ x in (0:ℝ)..2 * π, f x := by
  have hk : ∫ t in (0:ℝ)..T, m * p' t = 0 := by
    rw [intervalIntegral.integral_const_mul,
      integral_eq_sub_of_hasDerivAt (fun t _ => hp t) (hp'.intervalIntegrable _ _), hclosed]; simp
  have h1 : ∀ s, ∫ t in (0:ℝ)..T, (f (q t + s) - m * p' t) * 1 = ∫ t in (0:ℝ)..T, f (q t + s) := by
    intro s
    simp only [mul_one]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => f (q t + s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => m * p' t).intervalIntegrable _ _), hk, sub_zero]
  simp_rw [h1]
  rw [intervalIntegral_intervalIntegral_swap]
  · have h2 : ∀ t, ∫ s in (0:ℝ)..2 * π, f (q t + s) = ∫ x in (0:ℝ)..2 * π, f x := by
      intro t
      rw [intervalIntegral.integral_comp_add_left (fun x => f x) (q t), add_zero]
      simpa using hper.intervalIntegral_add_eq (q t) 0
    simp_rw [h2]; simp
  · exact ((by fun_prop : Continuous (Function.uncurry fun s t => f (q t + s))).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- Statement 5 with its quantifier over all windings. -/
theorem all_windings_iff (P ħ : ℝ) (hħ : ħ ≠ 0) :
    (∀ w : ℤ, Complex.exp (Complex.I * (w * P / ħ : ℝ)) = 1) ↔ ∃ n : ℤ, P = 2 * π * ħ * n := by
  have key : ∀ Q : ℝ, Complex.exp (Complex.I * (Q / ħ : ℝ)) = 1 ↔ ∃ n : ℤ, Q = 2 * π * ħ * n := by
    intro Q
    rw [Complex.exp_eq_one_iff]
    refine exists_congr fun n => ?_
    rw [show (n : ℂ) * (2 * π * Complex.I) = Complex.I * ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring,
      mul_right_inj' Complex.I_ne_zero, Complex.ofReal_inj, div_eq_iff hħ]
    constructor <;> intro h <;> linarith
  constructor
  · intro h; exact (key P).mp (by simpa using h 1)
  · rintro ⟨n, rfl⟩ w
    exact (key _).mpr ⟨w * n, by push_cast; ring⟩

/-- P05, statement 4, with the Lagrangian term named: for `L x v = a x * v`,
`∂L/∂x` at `(q t, q' t)` and `d/dt (∂L/∂v)(q s, q' s)` at `t` exist and are the same number. -/
theorem closed_term_euler_lagrange (a a' q q' : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (a' (q t)) (q t)) (hq : HasDerivAt q (q' t) t) :
    let L : ℝ → ℝ → ℝ := fun x v => a x * v
    (∀ x v, HasDerivAt (fun w => L x w) (a x) v) ∧
    ∃ e : ℝ, HasDerivAt (fun x => L x (q' t)) e (q t) ∧ HasDerivAt (fun s => a (q s)) e t := by
  intro L
  refine ⟨fun x v => ?_, a' (q t) * q' t, ha.mul_const _, ha.comp t hq⟩
  simpa using (hasDerivAt_id v).const_mul (a x)

/-- P05, statement 4: the added action along a history that advances by `w` periods. -/
theorem added_action_of_winding (a q q' : ℝ → ℝ) (T : ℝ) (w : ℤ) (ha : Continuous a)
    (hper : Function.Periodic a T) (hq : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : ContinuousOn q' (Set.uIcc (0 : ℝ) 1)) (hw : q 1 = q 0 + w • T) :
    ∫ t in (0 : ℝ)..1, a (q t) * q' t = w • ∫ u in (0 : ℝ)..T, a u := by
  have h1 : ∫ t in (0 : ℝ)..1, (a ∘ q) t * q' t = ∫ u in q 0..q 1, a u :=
    intervalIntegral.integral_comp_mul_deriv hq hq' ha
  have h2 := hper.intervalIntegral_add_zsmul_eq w (q 0) (fun t₁ t₂ => ha.intervalIntegrable t₁ t₂)
  have h3 := hper.intervalIntegral_add_eq (q 0) 0
  simp only [Function.comp] at h1
  rw [h1, hw, h2, h3, zero_add]

/-- P05, statement 3: the angle form has no primitive on the punctured plane. -/
theorem angle_form_no_primitive :
    ¬ ∃ F : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, p ≠ 0 →
      HasFDerivAt F ((-p.2 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (p.1 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rintro ⟨F, hF⟩
  have hc : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Real.cos s, Real.sin s)) (-Real.sin t, Real.cos t) t :=
    fun t => (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (Real.cos s, Real.sin s) - s) 0 t := by
    intro t
    have hne : ((Real.cos t, Real.sin t) : ℝ × ℝ) ≠ 0 := by
      intro h
      have h1 : Real.cos t = 0 := congrArg Prod.fst h
      have h2 : Real.sin t = 0 := congrArg Prod.snd h
      have := Real.cos_sq_add_sin_sq t
      rw [h1, h2] at this; norm_num at this
    have h := (hF _ hne).comp_hasDerivAt t (hc t)
    have h' := h.sub (hasDerivAt_id t)
    have hval : ((-(Real.cos t, Real.sin t).2 / ((Real.cos t, Real.sin t).1 ^ 2 + (Real.cos t, Real.sin t).2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((Real.cos t, Real.sin t).1 / ((Real.cos t, Real.sin t).1 ^ 2 + (Real.cos t, Real.sin t).2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (-Real.sin t, Real.cos t) - 1 = 0 := by
      have := Real.cos_sq_add_sin_sq t
      simp [this]
      nlinarith
    rw [hval] at h'
    exact h'
  have hconst := is_const_of_deriv_eq_zero (f := fun s : ℝ => F (Real.cos s, Real.sin s) - s)
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 0 (2 * π)
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi] at hconst
  have : (0 : ℝ) < π := Real.pi_pos
  linarith

end

end AbstractPhysics.AbstractStructure.Variation

namespace AbstractPhysics.AbstractStructure.Variation

section

open Real MeasureTheory intervalIntegral

theorem period_of_winding (a : ℝ → ℝ) (T : ℝ) (ha : Function.Periodic a T)
    (hint : ∀ t₁ t₂, IntervalIntegrable a volume t₁ t₂) (x : ℝ) (w : ℤ) :
    ∫ u in x..x + w • T, a u = w • ∫ u in x..x + T, a u :=
  ha.intervalIntegral_add_zsmul_eq w x hint

theorem angle_form_closed (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + y ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x
    ∧ HasDerivAt (fun s : ℝ => -s / (x ^ 2 + s ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => s / (s ^ 2 + y ^ 2))
        ((1 * (x ^ 2 + y ^ 2) - x * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2) x := (hasDerivAt_id' x).div h1 h
    convert h2 using 1
    ring
  · have h1 : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_add (x ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => -s / (x ^ 2 + s ^ 2))
        ((-1 * (x ^ 2 + y ^ 2) - -y * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2) y := ((hasDerivAt_id' y).neg).div h1 h
    convert h2 using 1
    ring

/-- Along `(cos t, sin t)` the form `(−y dx + x dy)/(x² + y²)` is `sin² t + cos² t`. -/
theorem angle_form_period :
    ∫ t in (0 : ℝ)..2 * π,
      ((-Real.sin t) * (-Real.sin t) + Real.cos t * Real.cos t) / (Real.cos t ^ 2 + Real.sin t ^ 2) = 2 * π := by
  have e : ∀ t : ℝ, ((-Real.sin t) * (-Real.sin t) + Real.cos t * Real.cos t) / (Real.cos t ^ 2 + Real.sin t ^ 2) = 1 := by
    intro t
    have h := Real.cos_sq_add_sin_sq t
    rw [div_eq_one_iff_eq (by rw [h]; norm_num)]
    nlinarith
  simp_rw [e]
  simp

theorem phase_single_valued_iff (P ħ : ℝ) (hħ : ħ ≠ 0) :
    Complex.exp (Complex.I * (P / ħ : ℝ)) = 1 ↔ ∃ n : ℤ, P = 2 * π * ħ * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((P / ħ : ℝ) : ℂ) = (n : ℂ) * (2 * π) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have : Complex.I * ((P / ħ : ℝ) : ℂ) = Complex.I * ((n : ℂ) * (2 * π)) := by rw [hn]; ring
      exact mul_left_cancel₀ hI this
    have h3 : P / ħ = n * (2 * π) := by exact_mod_cast h2
    field_simp at h3
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : P / ħ = n * (2 * π) := by rw [hn]; field_simp
    rw [this]; push_cast; ring

end

end AbstractPhysics.AbstractStructure.Variation
