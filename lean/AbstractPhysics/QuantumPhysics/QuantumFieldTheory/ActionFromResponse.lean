import Mathlib
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Action from response

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory

open scoped ComplexConjugate ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

noncomputable def F (ħ : ℝ) (T : V →L[ℂ] V) (c : ℝ → V) (t : ℝ) : V :=
  (Complex.I * ħ) • deriv c t - T (c t)

noncomputable def α (ħ : ℝ) (T : V →L[ℂ] V) (c h : ℝ → V) : ℝ :=
  2 * (∫ t, inner ℂ (h t) (F ħ T c t)).re

structure Hist (c : ℝ → V) : Prop where
  sm : ContDiff ℝ 1 c
  cs : HasCompactSupport c

lemma contF (ħ : ℝ) (T : V →L[ℂ] V) {c : ℝ → V} (hc : ContDiff ℝ 1 c) : Continuous (F ħ T c) := by
  unfold F
  exact ((hc.continuous_deriv le_rfl).const_smul _).sub (T.continuous.comp hc.continuous)

lemma intg {u : ℝ → V} (hu : Continuous u) (hs : HasCompactSupport u) {w : ℝ → V} (hw : Continuous w) :
    Integrable fun t => inner ℂ (u t) (w t) := by
  apply (hu.inner hw).integrable_of_hasCompactSupport
  apply hs.mono
  intro t ht h0
  simp only [Function.mem_support] at ht
  exact ht (by simp only [h0, inner_zero_left])

lemma parts {u v : ℝ → V} (hu : Hist u) (hv : Hist v) :
    ∫ t, inner ℂ (v t) (deriv u t) = - ∫ t, inner ℂ (deriv v t) (u t) := by
  have hdu := hu.sm.continuous_deriv le_rfl
  have hdv := hv.sm.continuous_deriv le_rfl
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let L : V →L[ℝ] V →L[ℝ] ℂ := LinearMap.mkContinuous₂
    { toFun := fun x => { toFun := fun y => inner ℂ x y
                          map_add' := fun a b => inner_add_right x a b
                          map_smul' := fun r a => by simp [inner_smul_right_eq_smul] }
      map_add' := fun a b => by ext y; exact inner_add_left a b y
      map_smul' := fun r a => by ext y; simp [inner_smul_left_eq_smul] } 1
    (fun x y => by simpa using norm_inner_le_norm (𝕜 := ℂ) x y)
  exact integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := L)
    (fun x _ => (hv.sm.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hu.sm.differentiable (by norm_num) x).hasDerivAt)
    (intg hv.sm.continuous hv.cs hdu)
    (intg hdv hv.cs.deriv hu.sm.continuous) (intg hv.sm.continuous hv.cs hu.sm.continuous)

/-- row 6.1: the derivative of the response is symmetric (the response is linear in the history) -/
theorem response_symmetric (ħ : ℝ) (T : V →L[ℂ] V) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    {u v : ℝ → V} (hu : Hist u) (hv : Hist v) : α ħ T u v = α ħ T v u := by
  have key : ∫ t, inner ℂ (v t) (F ħ T u t) = conj (∫ t, inner ℂ (u t) (F ħ T v t)) := by
    rw [← integral_conj]
    have e1 : (fun t => inner ℂ (v t) (F ħ T u t)) =
        fun t => (Complex.I * ħ) * inner ℂ (v t) (deriv u t) - inner ℂ (v t) (T (u t)) := by
      funext t; simp [F, inner_sub_right, inner_smul_right]
    have e2 : (fun t => conj (inner ℂ (u t) (F ħ T v t))) =
        fun t => -(Complex.I * ħ) * inner ℂ (deriv v t) (u t) - inner ℂ (v t) (T (u t)) := by
      funext t; rw [inner_conj_symm]; simp [F, inner_sub_left, inner_smul_left, hT]
    have i3 : Integrable fun t => inner ℂ (v t) (T (u t)) := intg hv.sm.continuous hv.cs (T.continuous.comp hu.sm.continuous)
    rw [e1, e2, integral_sub ((intg hv.sm.continuous hv.cs (hu.sm.continuous_deriv le_rfl)).const_mul _) i3,
      integral_sub ((intg (hv.sm.continuous_deriv le_rfl) hv.cs.deriv hu.sm.continuous).const_mul _) i3,
      integral_const_mul, integral_const_mul, parts hu hv]
    ring
  unfold α; rw [key, Complex.conj_re]

noncomputable def S (ħ : ℝ) (T : V →L[ℂ] V) (c : ℝ → V) : ℝ := (∫ t, inner ℂ (c t) (F ħ T c t)).re

lemma F_line (ħ : ℝ) (T : V →L[ℂ] V) {c h : ℝ → V} (hc : Hist c) (hh : Hist h) (τ : ℝ) (t : ℝ) :
    F ħ T (fun s => c s + (τ:ℂ) • h s) t = F ħ T c t + (τ:ℂ) • F ħ T h t := by
  have h1 := (hc.sm.differentiable (by norm_num) t).hasDerivAt
  have h2 := (hh.sm.differentiable (by norm_num) t).hasDerivAt
  have := (h1.add (h2.const_smul (τ:ℂ))).deriv
  unfold F
  have e : (fun s => c s + (τ:ℂ) • h s) = c + (τ:ℂ) • h := rfl
  rw [e, this]; simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add, smul_sub]
  rw [smul_comm (τ:ℂ) (Complex.I * ħ)]; abel

/-- row 6.2: radial integral -/
theorem action_radial_integral (ħ : ℝ) (T : V →L[ℂ] V) {c : ℝ → V} (hc : Hist c) :
    ∫ τ in (0:ℝ)..1, α ħ T (fun s => (τ:ℂ) • c s) c = S ħ T c := by
  have z : Hist (fun _ : ℝ => (0:V)) := ⟨contDiff_const, HasCompactSupport.zero⟩
  have : ∀ τ : ℝ, α ħ T (fun s => (τ:ℂ) • c s) c = τ * (2 * S ħ T c) := by
    intro τ
    have e : (fun t => inner ℂ (c t) (F ħ T (fun s => (τ:ℂ) • c s) t)) = fun t => (τ:ℂ) * inner ℂ (c t) (F ħ T c t) := by
      funext t
      have := F_line ħ T z hc τ t
      simp only [zero_add] at this
      rw [this]
      simp [F, inner_smul_right]
    unfold α S; rw [e, integral_const_mul, Complex.re_ofReal_mul]; ring
  simp_rw [this]; rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- row 6.2: the variation of the action is the response -/
theorem action_variation_is_response (ħ : ℝ) (T : V →L[ℂ] V) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    {c h : ℝ → V} (hc : Hist c) (hh : Hist h) :
    HasDerivAt (fun τ : ℝ => S ħ T (fun s => c s + (τ:ℂ) • h s)) (α ħ T c h) 0 := by
  have q : ∀ τ : ℝ, S ħ T (fun s => c s + (τ:ℂ) • h s) = S ħ T c + τ * α ħ T c h + τ^2 * S ħ T h := by
    intro τ
    have sy := response_symmetric ħ T hT hc hh
    have e : (fun t => inner ℂ (c t + (τ:ℂ) • h t) (F ħ T (fun s => c s + (τ:ℂ) • h s) t)) = fun t =>
       (inner ℂ (c t) (F ħ T c t) + (τ:ℂ) * inner ℂ (c t) (F ħ T h t))
        + ((τ:ℂ) * inner ℂ (h t) (F ħ T c t) + (τ:ℂ)^2 * inner ℂ (h t) (F ħ T h t)) := by
      funext t; rw [F_line ħ T hc hh]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
    have i {a b : ℝ → V} (ha : Hist a) (hb : Hist b) := intg ha.sm.continuous ha.cs (contF ħ T hb.sm)
    have a1 : Integrable fun t => inner ℂ (c t) (F ħ T c t) + (τ:ℂ) * inner ℂ (c t) (F ħ T h t) := (i hc hc).add ((i hc hh).const_mul _)
    have a2 : Integrable fun t => (τ:ℂ) * inner ℂ (h t) (F ħ T c t) + (τ:ℂ)^2 * inner ℂ (h t) (F ħ T h t) :=
      ((i hh hc).const_mul _).add ((i hh hh).const_mul _)
    unfold S; rw [e, integral_add a1 a2,
      integral_add (i hc hc) ((i hc hh).const_mul _), integral_add ((i hh hc).const_mul _) ((i hh hh).const_mul _)]
    simp only [integral_const_mul, Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    unfold α at sy ⊢; linarith [congrArg (fun x => τ * x) sy]
  simp_rw [q]
  have := (((hasDerivAt_id (0:ℝ)).mul_const (α ħ T c h)).const_add (S ħ T c)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (S ħ T h))
  convert this using 1
  · funext τ; simp
  · simp

/-- row 6.3: interior tests recover the equation on an open set of times; c needs no compact support -/
theorem interior_tests_recover_equation (ħ : ℝ) (T : V →L[ℂ] V) {c : ℝ → V} (hc : ContDiff ℝ 1 c) {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ v : ℝ → V, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U → α ħ T c v = 0) :
    ∀ t ∈ U, (Complex.I * ħ) • deriv c t = T (c t) := by
  have hF := contF ħ T hc
  have key : ∀ w : V, ∀ t ∈ U, inner ℂ w (F ħ T c t) = 0 := by
    intro w
    have hcw : Continuous fun t => inner ℂ w (F ħ T c t) := continuous_const.inner hF
    have ae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (hcw.locallyIntegrable.locallyIntegrableOn U) (fun g hg hgc hgU => by
        have test : ∀ z : V, (∫ t, (g t : ℂ) * inner ℂ z (F ħ T c t)).re = 0 := by
          intro z
          have := h (fun t => g t • z) (hg.smul contDiff_const) hgc.smul_right
            ((tsupport_smul_subset_left g _).trans hgU)
          unfold α at this
          have e : (fun t => inner ℂ (g t • z) (F ħ T c t)) = fun t => (g t : ℂ) * inner ℂ z (F ħ T c t) := by
            funext t; rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
          rw [e] at this; linarith
        have a := test w
        have b := test (Complex.I • w)
        have e : (fun t => (g t : ℂ) * inner ℂ (Complex.I • w) (F ħ T c t)) =
            fun t => (-Complex.I) * ((g t : ℂ) * inner ℂ w (F ħ T c t)) := by
          funext t; rw [inner_smul_left, Complex.conj_I]; ring
        rw [e, integral_const_mul] at b
        simp only [Complex.real_smul]
        apply Complex.ext
        · simpa using a
        · simpa using b)
    have r : (fun t => inner ℂ w (F ħ T c t)) =ᵐ[volume.restrict U] fun _ => (0:ℂ) :=
      (ae_restrict_iff' hU.measurableSet).2 ae
    exact Measure.eqOn_open_of_ae_eq r hU hcw.continuousOn continuousOn_const
  intro t ht
  have := key (F ħ T c t) t ht
  exact sub_eq_zero.mp (inner_self_eq_zero.mp this)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- row 6.4 for the action itself: `H(ℓ) = T + g(ℓ) Q` -/
theorem action_coupling (ħ : ℝ) (T Q : V →L[ℂ] V) {c : ℝ → V} (hc : Hist c) (g : ℝ → ℝ) (g' l : ℝ)
    (hg : HasDerivAt g g' l) :
    HasDerivAt (fun x => S ħ (T + (g x : ℂ) • Q) c) (-(g' * (∫ t, inner ℂ (c t) (Q (c t))).re)) l := by
  have i1 := intg hc.sm.continuous hc.cs (contF ħ T hc.sm)
  have i2 := intg hc.sm.continuous hc.cs (show Continuous fun t => Q (c t) from Q.continuous.comp hc.sm.continuous)
  have q : ∀ x, S ħ (T + (g x : ℂ) • Q) c = S ħ T c - g x * (∫ t, inner ℂ (c t) (Q (c t))).re := by
    intro x
    have e : (fun t => inner ℂ (c t) (F ħ (T + (g x : ℂ) • Q) c t))
        = fun t => inner ℂ (c t) (F ħ T c t) - (g x : ℂ) * inner ℂ (c t) (Q (c t)) := by
      funext t; simp [F, inner_sub_right, inner_add_right, inner_smul_right]; ring
    unfold S
    rw [e, integral_sub i1 (i2.const_mul _), integral_const_mul, Complex.sub_re, Complex.re_ofReal_mul]
  simp_rw [q]
  simpa using (hg.mul_const _).const_sub (S ħ T c)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 6.4: the action is affine in the coupling at a fixed history -/
theorem action_affine_in_coupling (A : ℝ) (N : ℝ → ℝ) (g : ℝ → ℝ) (g' l : ℝ) (hg : HasDerivAt g g' l) :
    HasDerivAt (fun x => A - ∫ t, g x * N t) (-∫ t, g' * N t) l := by
  simp only [integral_const_mul]
  simpa using (hg.mul_const (∫ t, N t)).const_sub A

example : (2:ℝ) * 1 = 2 * (2 - 1) := by norm_num

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
