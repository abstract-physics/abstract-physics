import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reciprocity and collinear group

Node of the theory: `SpacetimePhysics.Kinematics`.
-/

namespace AbstractPhysics.SpacetimePhysics.Kinematics

section

open Matrix

/-- §10.1. `Rf J Rf = J⁻¹` with `Rf = diag(1, -1)` (as `(Rf J Rf) J = 1`): `(det J)² = 1`; and
if `det J = 1` and `a ≠ 0`: `d = a`, and the time ratio `R_t = a` times the length ratio
`R_x = d - c b / a` is one. -/
theorem reciprocity_gives_unit_product (a b c d : ℝ)
    (h : (!![1, 0; 0, -1] * !![a, b; c, d] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)
      * !![a, b; c, d] = 1) :
    (a * d - b * c) ^ 2 = 1 ∧
    (a * d - b * c = 1 → a ≠ 0 → d = a ∧ a * (d - c * b / a) = 1) := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01 h10
  have hb : b * (a - d) = 0 := by linarith
  have hc : c * (a - d) = 0 := by linarith
  have hsq : (a * d - b * c) ^ 2 = 1 := by
    by_cases had : a = d
    · subst had
      have : a * a - b * c = 1 := by linarith
      rw [this]; norm_num
    · have had' : a - d ≠ 0 := sub_ne_zero.mpr had
      have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right had'
      have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right had'
      subst hb0; subst hc0
      have ha2 : a * a = 1 := by linarith
      have hd2 : d * d = 1 := by linarith
      have : (a * d - 0 * 0) ^ 2 = (a * a) * (d * d) := by ring
      rw [this, ha2, hd2]; norm_num
  refine ⟨hsq, fun hdet ha => ?_⟩
  have hd : d = a := by
    have : a * (d - a) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ha
    · linarith
  refine ⟨hd, ?_⟩
  field_simp
  nlinarith

/-- §10.1, in substance (the theory's sentence with its formulas written in Lean notation, not
verbatim): for a closed collinear family, equal diagonal entries of `J₂ J₁` imply
`b₂ c₁ = c₂ b₁`; if some member has `c ≠ 0`, the family obeys `b = K c`. Members are triples
`(a, b, c)` standing for `[[a, b], [c, a]]`. -/
theorem closure_gives_K (S : Set (ℝ × ℝ × ℝ))
    (hclosed : ∀ m₁ ∈ S, ∀ m₂ ∈ S,
      m₂.1 * m₁.1 + m₂.2.1 * m₁.2.2 = m₂.2.2 * m₁.2.1 + m₂.1 * m₁.1)
    (m₀ : ℝ × ℝ × ℝ) (h₀ : m₀ ∈ S) (hc : m₀.2.2 ≠ 0) :
    (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₂.2.1 * m₁.2.2 = m₂.2.2 * m₁.2.1) ∧
    ∀ m ∈ S, m.2.1 = (m₀.2.1 / m₀.2.2) * m.2.2 := by
  have h1 : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₂.2.1 * m₁.2.2 = m₂.2.2 * m₁.2.1 := by
    intro m₁ h1 m₂ h2
    have := hclosed m₁ h1 m₂ h2
    linarith
  refine ⟨h1, fun m hm => ?_⟩
  have := h1 m₀ h₀ m hm
  field_simp
  linarith

/-- §10.1, §10.2. The maps `[[a, K c], [c, a]]` with `a² - K c² = 1` are closed under
composition (the composite has `a₃ = a₂ a₁ + K c₂ c₁`, `c₃ = c₂ a₁ + a₂ c₁`); with `v = c/a`
the composite has `v₃₁ = (v₃₂ + v₂₁)/(1 + K v₃₂ v₂₁)`; and for `K c_*² = 1` the velocities
`± c_*` are fixed by composition with any `v`. -/
theorem collinear_group (K a₁ c₁ a₂ c₂ : ℝ) (h₁ : a₁ ^ 2 - K * c₁ ^ 2 = 1)
    (h₂ : a₂ ^ 2 - K * c₂ ^ 2 = 1) :
    ((!![a₂, K * c₂; c₂, a₂] : Matrix (Fin 2) (Fin 2) ℝ) * !![a₁, K * c₁; c₁, a₁]
      = !![a₂ * a₁ + K * c₂ * c₁, K * (c₂ * a₁ + a₂ * c₁); c₂ * a₁ + a₂ * c₁, a₂ * a₁ + K * c₂ * c₁]) ∧
    (a₂ * a₁ + K * c₂ * c₁) ^ 2 - K * (c₂ * a₁ + a₂ * c₁) ^ 2 = 1 ∧
    (a₁ ≠ 0 → a₂ ≠ 0 → a₂ * a₁ + K * c₂ * c₁ ≠ 0 →
      (c₂ * a₁ + a₂ * c₁) / (a₂ * a₁ + K * c₂ * c₁)
        = (c₂ / a₂ + c₁ / a₁) / (1 + K * (c₂ / a₂) * (c₁ / a₁))) ∧
    (∀ cs v : ℝ, K * cs ^ 2 = 1 → 1 + K * v * cs ≠ 0 → (v + cs) / (1 + K * v * cs) = cs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · nlinarith [h₁, h₂]
  · intro ha1 ha2 h3
    have h4 : 1 + K * (c₂ / a₂) * (c₁ / a₁) ≠ 0 := by
      intro h
      apply h3
      field_simp at h
      linarith
    field_simp
  · intro cs v hK hne
    rw [div_eq_iff hne]
    linear_combination (-v) * hK

/-- §10.1: for the one-parameter group `e^{ξ B}`, `B = [[0, p], [q, 0]]`: with `p q < 0` the
time factor `cos(√(-pq) ξ)` is `-1` at `ξ = π/√(-pq)`, "violates global `a > 0`"; with
`p q > 0` the constant `K = p/q` is positive. -/
theorem sign_of_K (p q : ℝ) :
    (p * q < 0 → Real.cos (Real.sqrt (-(p * q)) * (Real.pi / Real.sqrt (-(p * q)))) = -1) ∧
    (0 < p * q → 0 < p / q) := by
  constructor
  · intro h
    have hs : Real.sqrt (-(p * q)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [mul_div_cancel₀ _ hs, Real.cos_pi]
  · intro h
    have hq : q ≠ 0 := by rintro rfl; simp at h
    have : p / q = p * q / q ^ 2 := by field_simp
    rw [this]
    positivity

end

end AbstractPhysics.SpacetimePhysics.Kinematics

namespace AbstractPhysics.SpacetimePhysics.Kinematics

section

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- §10.2, the last display. The map of events in space of any dimension, with time entry `γ`
and vector `g`: `dt₂ = γ dt₁ + K g·dx₁`, `dx₂ = dt₁ g + dx₁ + (K (g·dx₁)/(γ+1)) g`. At a common
time `dt₂ = 0`: `dx₂ = dx₁ - (K (g·dx₁)/(γ (γ+1))) g`, which is `P⊥ + γ⁻¹ P∥`: along `g` the
factor is `1/γ`, across `g` it is one. -/
theorem effective_deformation (K γ : ℝ) (g dx : n → ℝ) (dt : ℝ) (hγ : 0 < γ)
    (hg : K * (g ⬝ᵥ g) = γ ^ 2 - 1) (hcommon : γ * dt + K * (g ⬝ᵥ dx) = 0) :
    let dx₂ : n → ℝ := dt • g + dx + (K * (g ⬝ᵥ dx) / (γ + 1)) • g
    dx₂ = dx - (K * (g ⬝ᵥ dx) / (γ * (γ + 1))) • g ∧ g ⬝ᵥ dx₂ = (g ⬝ᵥ dx) / γ ∧
      ∀ w : n → ℝ, w ⬝ᵥ g = 0 → w ⬝ᵥ dx₂ = w ⬝ᵥ dx := by
  intro dx₂
  have h1 : γ + 1 ≠ 0 := by linarith
  have hdt : dt = -(K * (g ⬝ᵥ dx)) / γ := by
    field_simp
    linarith
  have e : dx₂ = dx - (K * (g ⬝ᵥ dx) / (γ * (γ + 1))) • g := by
    ext i
    simp only [dx₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdt]
    field_simp
    ring
  refine ⟨e, ?_, fun w hw => ?_⟩
  · rw [e, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have : K * (g ⬝ᵥ dx) / (γ * (γ + 1)) * (g ⬝ᵥ g) = (g ⬝ᵥ dx) * (γ - 1) / γ := by
      have hK : K * (g ⬝ᵥ g) = (γ - 1) * (γ + 1) := by rw [hg]; ring
      field_simp
      linear_combination (g ⬝ᵥ dx) * hK
    rw [this]
    field_simp
    ring
  · rw [e, dotProduct_sub, dotProduct_smul, hw]
    simp

/-- §10.3. The spectral pair transforms by the inverse transpose:
`ω₂ = γ ω₁ + g·k₁`, `k₂ = k₁ + (K (g·k₁)/(γ+1)) g + K ω₁ g`. Then
`ω₂² - |k₂|²/K = ω₁² - |k₁|²/K` (`c_*² = 1/K`), and the phase is kept:
`ω₂ dt₂ - k₂·dx₂ = ω₁ dt₁ - k₁·dx₁`. -/
theorem spectral_invariant (K γ ω₁ : ℝ) (g k₁ : n → ℝ) (hK : K ≠ 0) (hγ : γ + 1 ≠ 0)
    (hg : K * (g ⬝ᵥ g) = γ ^ 2 - 1) :
    let ω₂ : ℝ := γ * ω₁ + g ⬝ᵥ k₁
    let k₂ : n → ℝ := k₁ + (K * (g ⬝ᵥ k₁) / (γ + 1)) • g + (K * ω₁) • g
    ω₂ ^ 2 - (k₂ ⬝ᵥ k₂) / K = ω₁ ^ 2 - (k₁ ⬝ᵥ k₁) / K ∧
    ∀ (dt : ℝ) (dx : n → ℝ),
      ω₂ * (γ * dt + K * (g ⬝ᵥ dx)) - k₂ ⬝ᵥ (dt • g + dx + (K * (g ⬝ᵥ dx) / (γ + 1)) • g)
        = ω₁ * dt - k₁ ⬝ᵥ dx := by
  intro ω₂ k₂
  have hgg : g ⬝ᵥ g = (γ ^ 2 - 1) / K := by field_simp; linarith
  have hkg : k₁ ⬝ᵥ g = g ⬝ᵥ k₁ := dotProduct_comm _ _
  constructor
  · simp only [ω₂, k₂, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hgg, hkg]
    field_simp
    ring
  · intro dt dx
    have hdg : dx ⬝ᵥ g = g ⬝ᵥ dx := dotProduct_comm _ _
    simp only [ω₂, k₂, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hgg, hkg, hdg]
    field_simp
    ring

/-- §10.3, the boxed law. Along a path with `dx₁ = dt₁ u`, the ratio of times is
`γ + K g·u` and the ratio of frequencies `γ + g·k₁/ω₁`. For a matched mode, `k₁ = K ω₁ u`,
they are equal, so `dt₂/ω₂ = dt₁/ω₁`. If they are equal for every `g`, then `k₁ = K ω₁ u`.
The relabelling `t₂ = a t₁` with the phase kept has `ω₂ = ω₁/a`: the ratios `a` and `1/a`
differ unless `a² = 1`. -/
theorem temporal_law_matched_modes (K ω₁ : ℝ) (u k₁ : n → ℝ) (hω : ω₁ ≠ 0) :
    (k₁ = (K * ω₁) • u → ∀ (γ : ℝ) (g : n → ℝ) (dt₁ : ℝ),
      (γ * dt₁ + K * (g ⬝ᵥ (dt₁ • u))) * ω₁ = dt₁ * (γ * ω₁ + g ⬝ᵥ k₁)) ∧
    ((∀ g : n → ℝ, K * (g ⬝ᵥ u) = (g ⬝ᵥ k₁) / ω₁) → k₁ = (K * ω₁) • u) ∧
    (∀ a : ℝ, a ≠ 0 → (a = (ω₁ / a) / ω₁ ↔ a ^ 2 = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk γ g dt₁
    rw [hk, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · intro h
    funext i
    have := h (Pi.single i 1)
    simp only [single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp at this
    linarith
  · intro a ha
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      field_simp
      nlinarith

/-- §10.4. For a correspondence `t₂ = T(t₁)` with continuous derivative and continuous positive
frequencies: the local law `T'/ω₂(T) = 1/ω₁` gives equal accumulated quantities on every
matched interval; and equality on every interval from a fixed start gives the local law. -/
theorem accumulated_temporal_law (T T' w₁ w₂ : ℝ → ℝ) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hT' : Continuous T') (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hp₁ : ∀ s, 0 < w₁ s)
    (hp₂ : ∀ t, 0 < w₂ t) :
    ((∀ s, T' s / w₂ (T s) = 1 / w₁ s) →
      ∀ a b, ∫ t in T a..T b, (w₂ t)⁻¹ = ∫ s in a..b, (w₁ s)⁻¹) ∧
    ((∀ b, ∫ t in T 0..T b, (w₂ t)⁻¹ = ∫ s in (0 : ℝ)..b, (w₁ s)⁻¹) →
      ∀ b, T' b / w₂ (T b) = 1 / w₁ b) := by
  have hg₂ : Continuous fun t => (w₂ t)⁻¹ := hw₂.inv₀ fun t => (hp₂ t).ne'
  have hg₁ : Continuous fun s => (w₁ s)⁻¹ := hw₁.inv₀ fun s => (hp₁ s).ne'
  constructor
  · intro law a b
    have h := intervalIntegral.integral_comp_mul_deriv (f := T) (f' := T')
      (g := fun t => (w₂ t)⁻¹) (a := a) (b := b) (fun x _ => hT x) hT'.continuousOn hg₂
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have := law s
    simp only [Function.comp_apply]
    rw [inv_mul_eq_div, this, one_div]
  · intro asp b
    have hG : HasDerivAt (fun x => ∫ t in T 0..x, (w₂ t)⁻¹) ((w₂ (T b))⁻¹) (T b) :=
      (hg₂.integral_hasStrictDerivAt (T 0) (T b)).hasDerivAt
    have hH : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, (w₁ s)⁻¹) ((w₁ b)⁻¹) b :=
      (hg₁.integral_hasStrictDerivAt 0 b).hasDerivAt
    have hcomp : HasDerivAt (fun x => ∫ t in T 0..T x, (w₂ t)⁻¹) ((w₂ (T b))⁻¹ * T' b) b :=
      hG.comp b (hT b)
    have heq : (fun x => ∫ t in T 0..T x, (w₂ t)⁻¹) = fun x => ∫ s in (0 : ℝ)..x, (w₁ s)⁻¹ :=
      funext asp
    rw [heq] at hcomp
    have := hcomp.unique hH
    rw [div_eq_mul_inv, mul_comm, this, one_div]

/-- The clause `d = a` of `reciprocity_gives_unit_product` without the hypothesis `a ≠ 0` (which is
needed there only for the length ratio). -/
theorem reciprocity_gives_equal_diagonal (a b c d : ℝ)
    (h : (!![1, 0; 0, -1] * !![a, b; c, d] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)
      * !![a, b; c, d] = 1) (hdet : a * d - b * c = 1) : d = a := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01 h10
  nlinarith [h00, h11, h01, h10, hdet, sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]

end

end AbstractPhysics.SpacetimePhysics.Kinematics
