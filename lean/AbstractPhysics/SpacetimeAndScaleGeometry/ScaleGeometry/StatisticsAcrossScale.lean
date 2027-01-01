import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statistics across scale

Node of the theory: `SpacetimeAndScaleGeometry.ScaleGeometry`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry

section

open Finset

variable {S Ξ Ω : Type} [Fintype S] [Fintype Ξ] [Fintype Ω]

/-- §19.3, the first boxed identity. Scale law `μ`, conditional laws `ν s` (each summing to
one), readout `X s ξ`, fixed-scale means `m s = Σ_ξ X ν`, and any centre `Xbar`:
`Σ_s Σ_ξ μ ν (X - Xbar)² = Σ_s μ Σ_ξ ν (X - m)² + Σ_s μ (m - Xbar)²`. -/
theorem variance_decomposition_scale (μ : S → ℝ) (ν : S → Ξ → ℝ) (X : S → Ξ → ℝ)
    (hν : ∀ s, ∑ ξ, ν s ξ = 1) (Xbar : ℝ) :
    let m : S → ℝ := fun s => ∑ ξ, ν s ξ * X s ξ
    ∑ s, ∑ ξ, μ s * ν s ξ * (X s ξ - Xbar) ^ 2
      = ∑ s, μ s * ∑ ξ, ν s ξ * (X s ξ - m s) ^ 2 + ∑ s, μ s * (m s - Xbar) ^ 2 := by
  intro m
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have expand : ∀ ξ, μ s * ν s ξ * (X s ξ - Xbar) ^ 2
      = μ s * (ν s ξ * (X s ξ - m s) ^ 2) + 2 * μ s * (m s - Xbar) * (ν s ξ * X s ξ - m s * ν s ξ)
        + μ s * (m s - Xbar) ^ 2 * ν s ξ := fun ξ => by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hν s]
  simp only [m]
  ring

/-- §19.3, the second boxed identity. Samples `ω` with probabilities `P`, a scale field
`X s ω`, means `m s = Σ_ω P X_s`, the aggregate `Y = Σ_s μ(s) X_s`:
`Σ_ω P (Y - Σ_s μ m)² = Σ_s Σ_u C(s,u) μ(s) μ(u)`, `C(s,u) = Σ_ω P (X_s - m_s)(X_u - m_u)`. -/
theorem variance_of_aggregate (P : Ω → ℝ) (μ : S → ℝ) (X : S → Ω → ℝ) :
    let m : S → ℝ := fun s => ∑ ω, P ω * X s ω
    let C : S → S → ℝ := fun s u => ∑ ω, P ω * ((X s ω - m s) * (X u ω - m u))
    ∑ ω, P ω * (∑ s, μ s * X s ω - ∑ s, μ s * m s) ^ 2 = ∑ s, ∑ u, C s u * μ s * μ u := by
  intro m C
  have h1 : ∀ ω, (∑ s, μ s * X s ω - ∑ s, μ s * m s) ^ 2
      = ∑ s, ∑ u, (X s ω - m s) * (X u ω - m u) * μ s * μ u := by
    intro ω
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- §21. The two readouts `x₁ = x₁₀ e^{-(a+b)t}`, `x₂ = x₂₀ e^{-(a-b)t}` solve the two scale
equations; their mean is `e^{-at}[m₀ cosh(bt) - d₀ sinh(bt)]`; the mean and the contrast obey
`ṁ = -a m - b d`, `ḋ = -b m - a d`, hence `m̈ + 2a ṁ + (a² - b²) m = 0`; and for `b ≠ 0` the
contrast is `d = -(ṁ + a m)/b`. -/
theorem two_scale_model_closed_form (a b x10 x20 : ℝ) :
    let x1 : ℝ → ℝ := fun t => x10 * Real.exp (-(a + b) * t)
    let x2 : ℝ → ℝ := fun t => x20 * Real.exp (-(a - b) * t)
    let m : ℝ → ℝ := fun t => (x1 t + x2 t) / 2
    let d : ℝ → ℝ := fun t => (x1 t - x2 t) / 2
    let mdot : ℝ → ℝ := fun t => -a * m t - b * d t
    (∀ t, HasDerivAt x1 (-(a + b) * x1 t) t ∧ HasDerivAt x2 (-(a - b) * x2 t) t) ∧
    (∀ t, m t = Real.exp (-a * t)
        * ((x10 + x20) / 2 * Real.cosh (b * t) - (x10 - x20) / 2 * Real.sinh (b * t))) ∧
    (∀ t, HasDerivAt m (mdot t) t ∧ HasDerivAt d (-b * m t - a * d t) t ∧
      HasDerivAt mdot (-2 * a * mdot t - (a ^ 2 - b ^ 2) * m t) t) ∧
    (b ≠ 0 → ∀ t, d t = -(mdot t + a * m t) / b) := by
  intro x1 x2 m d mdot
  have aux : ∀ (c x0 t : ℝ),
      HasDerivAt (fun t => x0 * Real.exp (c * t)) (c * (x0 * Real.exp (c * t))) t := by
    intro c x0 t
    have h := ((hasDerivAt_id t).const_mul c).exp.const_mul x0
    simp only [id, mul_one] at h
    have e : c * (x0 * Real.exp (c * t)) = x0 * (Real.exp (c * t) * c) := by ring
    rw [e]
    exact h
  have h1 : ∀ t, HasDerivAt x1 (-(a + b) * x1 t) t := fun t => aux (-(a + b)) x10 t
  have h2 : ∀ t, HasDerivAt x2 (-(a - b) * x2 t) t := fun t => aux (-(a - b)) x20 t
  have hm : ∀ t, HasDerivAt m (mdot t) t := by
    intro t
    have h := ((h1 t).add (h2 t)).div_const 2
    have e : mdot t = (-(a + b) * x1 t + -(a - b) * x2 t) / 2 := by
      simp only [mdot, m, d]
      ring
    rw [e]
    exact h
  have hd : ∀ t, HasDerivAt d (-b * m t - a * d t) t := by
    intro t
    have h := ((h1 t).sub (h2 t)).div_const 2
    have e : -b * m t - a * d t = (-(a + b) * x1 t - -(a - b) * x2 t) / 2 := by
      simp only [m, d]
      ring
    rw [e]
    exact h
  refine ⟨fun t => ⟨h1 t, h2 t⟩, fun t => ?_, fun t => ⟨hm t, hd t, ?_⟩, fun hb t => ?_⟩
  · simp only [m, x1, x2]
    rw [Real.cosh_eq, Real.sinh_eq]
    have e1 : Real.exp (-(a + b) * t) = Real.exp (-a * t) * Real.exp (-(b * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(a - b) * t) = Real.exp (-a * t) * Real.exp (b * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]
    ring
  · have h := ((hm t).const_mul (-a)).sub ((hd t).const_mul b)
    have e : -2 * a * mdot t - (a ^ 2 - b ^ 2) * m t
        = -a * mdot t - b * (-b * m t - a * d t) := by
      simp only [mdot]
      ring
    rw [e]
    exact h
  · simp only [mdot]
    field_simp
    ring

/-- §21: "Take `a = 2, b = 1, m₀ = 1, t = ln 2`. With `d₀ = 1` the initial pair is `(2, 0)` and
the result is `1/8`. With `d₀ = -1` the initial pair is `(0, 2)` and the result is `1/2`. Both
have the same initial mean and the same two-scale population variance". -/
theorem two_scale_distinguishing_pair :
    let mean : ℝ × ℝ → ℝ := fun x => (x.1 + x.2) / 2
    let var : ℝ × ℝ → ℝ := fun x => ((x.1 - mean x) ^ 2 + (x.2 - mean x) ^ 2) / 2
    let evolve : ℝ × ℝ → ℝ × ℝ := fun x =>
      (x.1 * Real.exp (-(2 + 1) * Real.log 2), x.2 * Real.exp (-(2 - 1) * Real.log 2))
    mean (2, 0) = mean (0, 2) ∧ var (2, 0) = var (0, 2) ∧ var (2, 0) = 1 ∧
    mean (evolve (2, 0)) = 1 / 8 ∧ mean (evolve (0, 2)) = 1 / 2 := by
  intro mean var evolve
  have e3 : Real.exp (-(2 + 1) * Real.log 2) = 1 / 8 := by
    have : -(2 + 1) * Real.log 2 = -(((3 : ℕ) : ℝ) * Real.log 2) := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    norm_num
  have e1 : Real.exp (-(2 - 1) * Real.log 2) = 1 / 2 := by
    have : -(2 - 1) * Real.log 2 = -Real.log 2 := by ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨by simp [mean], by simp only [var, mean]; norm_num, by simp only [var, mean]; norm_num, ?_, ?_⟩
  · simp only [mean, evolve, e3]; norm_num
  · simp only [mean, evolve, e1]; norm_num

end

end AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry
