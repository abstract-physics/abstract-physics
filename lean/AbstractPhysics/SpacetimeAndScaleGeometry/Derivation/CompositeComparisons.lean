import Mathlib
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry

/-!
# Composite comparisons

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

open scoped MatrixOrder

/-- UM 7.1, the converse: a positive semidefinite (in particular a positive definite) real matrix
`R` has a self-adjoint square root `B`, `R = B Bᴴ` with `Bᴴ = B`: the columns of `B`, as local
vectors, realize `R`. -/
theorem aggregate_factor_exists {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : R.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, Bᴴ = B ∧ R = B * Bᴴ := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ R := Matrix.nonneg_iff_posSemidef.mpr h
  refine ⟨CFC.sqrt R, ?_, ?_⟩
  · have hs : IsSelfAdjoint (CFC.sqrt R) := (CFC.sqrt_nonneg R).isSelfAdjoint
    exact hs
  · have hs : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg R).isSelfAdjoint
    rw [hs]
    exact (CFC.sqrt_mul_sqrt_self R h0).symm

/-- The composite of two comparisons along directions `n₁`, `n₂` (unit vectors) with half
parameters whose hyperbolic cosine and sine are `c₁, s₁` and `c₂, s₂`: with
`A = c₁c₂ + s₁s₂ n₁·n₂` and `C = s₁s₂ n₂ × n₁`,
`A² + |C|² = c₁²c₂² + s₁²s₂² + 2 c₁c₂s₁s₂ n₁·n₂`. -/
theorem composite_norm (c₁ s₁ c₂ s₂ : ℝ) (n₁ n₂ : Fin 3 → ℝ) (h₁ : n₁ ⬝ᵥ n₁ = 1)
    (h₂ : n₂ ⬝ᵥ n₂ = 1) :
    (c₁ * c₂ + s₁ * s₂ * (n₁ ⬝ᵥ n₂)) ^ 2
        + ((s₁ * s₂) • (n₂ ⨯₃ n₁)) ⬝ᵥ ((s₁ * s₂) • (n₂ ⨯₃ n₁))
      = c₁ ^ 2 * c₂ ^ 2 + s₁ ^ 2 * s₂ ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ * (n₁ ⬝ᵥ n₂) := by
  have hl : (n₂ ⨯₃ n₁) ⬝ᵥ (n₂ ⨯₃ n₁) = (n₂ ⬝ᵥ n₂) * (n₁ ⬝ᵥ n₁) - (n₁ ⬝ᵥ n₂) ^ 2 := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hl, h₁, h₂]
  ring

/-- In the full parameters: with `c² = (1 + ch)/2`, `s² = (ch − 1)/2`, `2cs = sh`, the quantity
of `composite_norm` is `(1 + ch₁ ch₂ + sh₁ sh₂ n₁·n₂)/2`: the composite comparison has
`cosh η₃ = cosh η₁ cosh η₂ + sinh η₁ sinh η₂ n₁·n₂`. -/
theorem composite_parameter (η₁ η₂ p : ℝ) :
    Real.cosh (η₁ / 2) ^ 2 * Real.cosh (η₂ / 2) ^ 2 + Real.sinh (η₁ / 2) ^ 2 * Real.sinh (η₂ / 2) ^ 2
        + 2 * Real.cosh (η₁ / 2) * Real.cosh (η₂ / 2) * Real.sinh (η₁ / 2) * Real.sinh (η₂ / 2) * p
      = (1 + Real.cosh η₁ * Real.cosh η₂ + Real.sinh η₁ * Real.sinh η₂ * p) / 2 := by
  have e1 : Real.cosh η₁ = 2 * Real.cosh (η₁ / 2) ^ 2 - 1 := by
    have := Real.cosh_two_mul (η₁ / 2)
    have h := Real.cosh_sq (η₁ / 2)
    rw [show 2 * (η₁ / 2) = η₁ by ring] at this
    nlinarith [this, h]
  have e2 : Real.cosh η₂ = 2 * Real.cosh (η₂ / 2) ^ 2 - 1 := by
    have := Real.cosh_two_mul (η₂ / 2)
    have h := Real.cosh_sq (η₂ / 2)
    rw [show 2 * (η₂ / 2) = η₂ by ring] at this
    nlinarith [this, h]
  have f1 : Real.sinh η₁ = 2 * Real.sinh (η₁ / 2) * Real.cosh (η₁ / 2) := by
    have := Real.sinh_two_mul (η₁ / 2)
    rw [show 2 * (η₁ / 2) = η₁ by ring] at this
    exact this
  have f2 : Real.sinh η₂ = 2 * Real.sinh (η₂ / 2) * Real.cosh (η₂ / 2) := by
    have := Real.sinh_two_mul (η₂ / 2)
    rw [show 2 * (η₂ / 2) = η₂ by ring] at this
    exact this
  have g1 := Real.cosh_sq (η₁ / 2)
  have g2 := Real.cosh_sq (η₂ / 2)
  rw [e1, e2, f1, f2]
  nlinarith [g1, g2]

/-- No turning exactly for collinear directions: `s₁ s₂ (n₂ × n₁) = 0` with `s₁, s₂ ≠ 0` iff
`n₂ × n₁ = 0`. -/
theorem no_turning_iff (s₁ s₂ : ℝ) (n₁ n₂ : Fin 3 → ℝ) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    (s₁ * s₂) • (n₂ ⨯₃ n₁) = 0 ↔ n₂ ⨯₃ n₁ = 0 := by
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero h₁ h₂)
  · intro h
    rw [h, smul_zero]

/-- Strict positivity of the aggregate `R = V Vᵀ` (the columns of `V` are the local vectors):
its quadratic form is positive on every non-zero vector exactly when `Vᵀ` has trivial kernel,
that is when the columns span. -/
theorem aggregate_positive_iff {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((V * Vᵀ) *ᵥ v)) ↔
      (∀ v : Fin n → ℝ, Vᵀ *ᵥ v = 0 → v = 0) := by
  have key : ∀ v : Fin n → ℝ, v ⬝ᵥ ((V * Vᵀ) *ᵥ v) = (Vᵀ *ᵥ v) ⬝ᵥ (Vᵀ *ᵥ v) := by
    intro v
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  constructor
  · intro h v hv
    by_contra hne
    have := h v hne
    rw [key, hv, dotProduct_zero] at this
    exact lt_irrefl _ this
  · intro h v hv
    rw [key]
    have hne : Vᵀ *ᵥ v ≠ 0 := fun h0 => hv (h v h0)
    have h0 : 0 ≤ (Vᵀ *ᵥ v) ⬝ᵥ (Vᵀ *ᵥ v) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 (fun heq => hne (dotProduct_self_eq_zero.mp heq.symm))

/-- A configuration that depends on time: with `dρ = ρ_t dt + ∇ρ·dx` in the place of `ρ ds`,
the squared length of a displacement of the state is
`ρ²(|dx|² + (x·dx)²/(1 − |x|²)) + (ρ_t dt + ∇ρ·dx)²`: the term that mixes `dt` and `dx` is
`2 ρ_t (∇ρ·dx) dt`. -/
theorem time_dependent_configuration {m : ℕ} (x dx gρ : Fin m → ℝ) (w ρ ρt dt : ℝ) (hw : w ≠ 0)
    (h : w ^ 2 = 1 - x ⬝ᵥ x) :
    (ρ • dx + (ρt * dt + gρ ⬝ᵥ dx) • x) ⬝ᵥ (ρ • dx + (ρt * dt + gρ ⬝ᵥ dx) • x)
        + ((ρt * dt + gρ ⬝ᵥ dx) * w - ρ * (x ⬝ᵥ dx) / w) ^ 2
      = ρ ^ 2 * (dx ⬝ᵥ dx + (x ⬝ᵥ dx) ^ 2 / (1 - x ⬝ᵥ x)) + ρt ^ 2 * dt ^ 2
        + 2 * ρt * (gρ ⬝ᵥ dx) * dt + (gρ ⬝ᵥ dx) ^ 2 := by
  rw [combination_square]
  have hx : x ⬝ᵥ x = 1 - w ^ 2 := by linarith
  rw [hx]
  have h2 : (1 : ℝ) - (1 - w ^ 2) = w ^ 2 := by ring
  rw [h2]
  field_simp
  ring

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
