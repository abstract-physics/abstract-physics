import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Common model

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- Equation (12): with `c = cosh 2u > 0` and `s = ½ log c`: `√c e^{s} = c` and
`√c e^{-s} = 1` (the two values of `y₁y₂`). -/
theorem aggregation_identity (c : ℝ) (hc : 0 < c) :
    Real.sqrt c * Real.exp (Real.log c / 2) = c ∧ Real.sqrt c * Real.exp (-(Real.log c / 2)) = 1 := by
  have h1 : Real.exp (Real.log c / 2) = Real.sqrt c := by
    have hsq : Real.exp (Real.log c / 2) * Real.exp (Real.log c / 2) = c := by
      rw [← Real.exp_add, show Real.log c / 2 + Real.log c / 2 = Real.log c by ring,
        Real.exp_log hc]
    have h2 := Real.sqrt_mul_self (Real.exp_pos (Real.log c / 2)).le
    rw [hsq] at h2
    exact h2.symm
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  refine ⟨by rw [h1, hs], ?_⟩
  rw [Real.exp_neg, h1]
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'

/-- Equation (11), the step that removes the mixed term: with `Tr Q² = 1` and `Tr(Q dQ) = 0`,
`Tr (ds·Q + dQ)² = ds² + Tr dQ²`. -/
theorem aggregate_metric_split {n : ℕ} (Q dQ : Matrix (Fin n) (Fin n) ℝ) (ds : ℝ)
    (h1 : (Q * Q).trace = 1) (h0 : (Q * dQ).trace = 0) :
    ((ds • Q + dQ) * (ds • Q + dQ)).trace = ds ^ 2 + (dQ * dQ).trace := by
  have hc : (dQ * Q).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h0
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, h1, h0, hc]
  ring

/-- Equation (13) for one reading: with `dx = C dθ + c ds` and `C ≠ 0`,
`C dθ² + 2c dθ ds + q ds² = dx²/C + (q − c²/C) ds²`: the cross term is gone. -/
theorem fisher_orthogonal (C c q dθ ds : ℝ) (hC : C ≠ 0) :
    C * dθ ^ 2 + 2 * c * dθ * ds + q * ds ^ 2
      = (C * dθ + c * ds) ^ 2 / C + (q - c ^ 2 / C) * ds ^ 2 := by
  field_simp
  ring

/-- Equation (17), with frames in place of square roots: for `g₀ = E₀ᵀE₀`, `g = EᵀE`, `E₀`
invertible and `OᵀO = 1`, the frame `F = E₀⁻¹ O E` satisfies `Fᵀ g₀ F = g`. -/
theorem frame_solutions {n : ℕ} (E₀ E O : Matrix (Fin n) (Fin n) ℝ) (h₀ : IsUnit E₀.det)
    (hO : Oᵀ * O = 1) :
    (E₀⁻¹ * O * E)ᵀ * (E₀ᵀ * E₀) * (E₀⁻¹ * O * E) = Eᵀ * E := by
  have h1 : E₀ * (E₀⁻¹ * O * E) = O * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E₀ h₀, Matrix.one_mul]
  have h2 : (E₀⁻¹ * O * E)ᵀ * E₀ᵀ = (O * E)ᵀ := by
    rw [← Matrix.transpose_mul, h1]
  calc (E₀⁻¹ * O * E)ᵀ * (E₀ᵀ * E₀) * (E₀⁻¹ * O * E)
      = ((E₀⁻¹ * O * E)ᵀ * E₀ᵀ) * (E₀ * (E₀⁻¹ * O * E)) := by
        simp only [Matrix.mul_assoc]
    _ = (O * E)ᵀ * (O * E) := by rw [h1, h2]
    _ = Eᵀ * (Oᵀ * O) * E := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Eᵀ * E := by rw [hO, Matrix.mul_one]

/-- Equation (17), completeness: every frame `F` with `Fᵀ g₀ F = g` (for `g₀ = E₀ᵀE₀`,
`g = EᵀE`, `E` invertible) is of that form: `O = E₀ F E⁻¹` satisfies `OᵀO = 1`. -/
theorem frame_solutions_complete {n : ℕ} (E₀ E F : Matrix (Fin n) (Fin n) ℝ) (hE : IsUnit E.det)
    (h : Fᵀ * (E₀ᵀ * E₀) * F = Eᵀ * E) :
    (E₀ * F * E⁻¹)ᵀ * (E₀ * F * E⁻¹) = 1 := by
  calc (E₀ * F * E⁻¹)ᵀ * (E₀ * F * E⁻¹)
      = (E⁻¹)ᵀ * (Fᵀ * (E₀ᵀ * E₀) * F) * E⁻¹ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (E⁻¹)ᵀ * (Eᵀ * E) * E⁻¹ := by rw [h]
    _ = ((E⁻¹)ᵀ * Eᵀ) * (E * E⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv E hE, Matrix.transpose_one,
          Matrix.one_mul]

/-- Equation (18) and the A1 realization of 7.3 at a point. Let `B = F₁F⁻¹` be the generator
(`F' = F₁`), and let `B'` satisfy the differentiated relation `F'' = B'F + BF'`, that is
`B' F + B F₁ = F₂`. Then `F₂ = (B' + B²) F`. (The product rule is the hypothesis; the step
proved is that `B F₁ = B² F` for the generator `B = F₁F⁻¹`.) -/
theorem deformation_identity {n : ℕ} (F F₁ F₂ B' : Matrix (Fin n) (Fin n) ℝ) (hF : IsUnit F.det)
    (hB' : B' * F + F₁ * F⁻¹ * F₁ = F₂) :
    (B' + F₁ * F⁻¹ * (F₁ * F⁻¹)) * F = F₂ := by
  have h1 : F₁ * F⁻¹ * (F₁ * F⁻¹) * F = F₁ * F⁻¹ * F₁ := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul F hF, Matrix.mul_one]
  rw [Matrix.add_mul, h1, hB']

/-- Equation (20): if `Jᵀ P' = P` then `P' · (J dZ) = P · dZ`. -/
theorem phase_covector {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (P P' dZ : Fin n → ℝ)
    (h : Jᵀ *ᵥ P' = P) : P' ⬝ᵥ (J *ᵥ dZ) = P ⬝ᵥ dZ := by
  rw [← h, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Equation (23): the difference of the frequency ratio and the time ratio. -/
theorem time_frequency_difference (η c ω k u : ℝ) (hc : c ≠ 0) (hω : ω ≠ 0) :
    (Real.cosh η * ω + c * Real.sinh η * k) / ω - (Real.cosh η + Real.sinh η * u / c)
      = Real.sinh η * (c * k / ω - u / c) := by
  field_simp
  ring

/-- Under the matching condition `k = ω u / c²` the two ratios are equal: equation (24). -/
theorem conservation_under_matching (η c ω u : ℝ) (hc : c ≠ 0) (hω : ω ≠ 0) :
    (Real.cosh η * ω + c * Real.sinh η * (ω * u / c ^ 2)) / ω = Real.cosh η + Real.sinh η * u / c := by
  field_simp

/-- The invariant of the dual transformation of (22): `ω'² − c²k'² = ω² − c²k²` for
`ω' = cosh η ω + c sinh η k`, `k' = cosh η k + sinh η ω / c`. -/
theorem dispersion_invariant (η c ω k : ℝ) (hc : c ≠ 0) :
    (Real.cosh η * ω + c * Real.sinh η * k) ^ 2 - c ^ 2 * (Real.cosh η * k + Real.sinh η * ω / c) ^ 2
      = ω ^ 2 - c ^ 2 * k ^ 2 := by
  have h := Real.cosh_sq η
  field_simp
  nlinarith [h]

/-- The invariant of the event transformation of (22): `c²dt'² − dx'² = c²dt² − dx²`. -/
theorem event_interval_invariant (η c dt dx : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (Real.cosh η * dt + Real.sinh η * dx / c) ^ 2 - (c * Real.sinh η * dt + Real.cosh η * dx) ^ 2
      = c ^ 2 * dt ^ 2 - dx ^ 2 := by
  have h := Real.cosh_sq η
  field_simp
  nlinarith [h]

/-- 11.3: the relabelling `t' = a t` with the phase kept: `ω' = ω/a`; the product `ω' dt'` is
kept, while the two ratios `dt'/dt = a` and `ω'/ω = 1/a` differ unless `a = 1`. -/
theorem relabelling_counterexample (a ω dt : ℝ) (ha : 0 < a) (hω : ω ≠ 0) (hdt : dt ≠ 0) :
    (ω / a) * (a * dt) = ω * dt ∧ ((a * dt) / dt = (ω / a) / ω ↔ a = 1) := by
  constructor
  · field_simp
  · rw [mul_div_assoc, div_self hdt, mul_one, div_div, mul_comm a ω, ← div_div, div_self hω]
    constructor
    · intro h
      have h2 : a * a = 1 := by field_simp at h; nlinarith [h]
      nlinarith [h2]
    · rintro rfl
      norm_num

/-- **Equation (27): dynamics on the quotient.** A reduced evolution `U` with
`P ∘ Û = U ∘ P` exists exactly when states with the same reading have the same reading after
the evolution. -/
theorem quotient_dynamics {α β : Type*} (P : α → β) (Uh : α → α) :
    (∃ U : β → β, ∀ G, P (Uh G) = U (P G)) ↔ (∀ G₁ G₂, P G₁ = P G₂ → P (Uh G₁) = P (Uh G₂)) := by
  constructor
  · rintro ⟨U, hU⟩ G₁ G₂ h
    rw [hU, hU, h]
  · intro h
    classical
    refine ⟨fun b => if hb : ∃ G, P G = b then P (Uh (Classical.choose hb)) else b, fun G => ?_⟩
    have hb : ∃ G', P G' = P G := ⟨G, rfl⟩
    simp only [hb, dite_true]
    exact (h _ _ (Classical.choose_spec hb)).symm

/-- Section 12: the squared residual of `y² − 1` is stationary at `y = 0`, where the residual is
`−1`. -/
theorem residual_counterexample :
    HasDerivAt (fun y : ℝ => (y ^ 2 - 1) ^ 2 / 2) 0 0 ∧ ((0 : ℝ) ^ 2 - 1 ≠ 0) := by
  constructor
  · have h : HasDerivAt (fun y : ℝ => (y ^ 2 - 1) ^ 2 / 2)
        (2 * ((0 : ℝ) ^ 2 - 1) ^ 1 * (2 * (0 : ℝ) ^ 1 * 1 - 0) / 2) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * (0 : ℝ) ^ 1 * 1 - 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).pow 2).sub (hasDerivAt_const _ _)
      have h2 := (h1.pow 2).div_const 2
      simpa using h2
    simpa using h
  · norm_num

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
