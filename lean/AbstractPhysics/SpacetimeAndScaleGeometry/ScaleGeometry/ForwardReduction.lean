import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Forward reduction

Node of the theory: `SpacetimeAndScaleGeometry.ScaleGeometry`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry

section

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- §5. For every displacement `v` within a slice-graph, with the scale increment `p·v`:
`vᵀ g v + h (p·v)² = vᵀ (g + h p pᵀ) v`. If `g` is positive on nonzero vectors and `h ≥ 0`, so
is `q`. -/
theorem reduced_metric (g : Matrix n n ℝ) (h : ℝ) (p : n → ℝ) :
    (∀ v : n → ℝ, v ⬝ᵥ (g + h • vecMulVec p p) *ᵥ v = v ⬝ᵥ g *ᵥ v + h * (p ⬝ᵥ v) ^ 2) ∧
    ((∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ g *ᵥ v) → 0 ≤ h →
      ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (g + h • vecMulVec p p) *ᵥ v) := by
  have hmv : ∀ v : n → ℝ, vecMulVec p p *ᵥ v = (p ⬝ᵥ v) • p := by
    intro v
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∀ v : n → ℝ,
      v ⬝ᵥ (g + h • vecMulVec p p) *ᵥ v = v ⬝ᵥ g *ᵥ v + h * (p ⬝ᵥ v) ^ 2 := by
    intro v
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hmv, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm v p]
    ring
  refine ⟨key, fun hg hh v hv => ?_⟩
  rw [key v]
  have := hg v hv
  have := mul_nonneg hh (sq_nonneg (p ⬝ᵥ v))
  linarith

/-- §5.2. With `r > 0`, `r² = 1 + |p|²`: `U = 1 + (1 / (1 + r)) p pᵀ` is symmetric and
`U * U = 1 + p pᵀ` ("Squaring with `(p pᵀ)² = |p|² p pᵀ`"). -/
theorem sqrt_of_rank_one_update (p : n → ℝ) (r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = 1 + p ⬝ᵥ p) :
    let U := (1 : Matrix n n ℝ) + (1 / (1 + r)) • vecMulVec p p
    Uᵀ = U ∧ U * U = 1 + vecMulVec p p := by
  intro U
  have hsq : vecMulVec p p * vecMulVec p p = (p ⬝ᵥ p) • vecMulVec p p := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · simp only [U, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]
  · have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    have hpp : p ⬝ᵥ p = r ^ 2 - 1 := by linarith
    have hc : (1 / (1 + r)) + (1 / (1 + r)) + (1 / (1 + r)) * (1 / (1 + r)) * (p ⬝ᵥ p) = 1 := by
      rw [hpp]; field_simp; ring
    have e : U * U = 1 + ((1 / (1 + r)) + (1 / (1 + r)) + (1 / (1 + r)) * (1 / (1 + r)) * (p ⬝ᵥ p))
        • vecMulVec p p := by
      simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul]
      module
    rw [e, hc, one_smul]

/-- §5.2: "Since `rank E ≤ 1`, arbitrary strain is unavailable." -/
theorem strain_rank_le_one (p : n → ℝ) : ((1 / 2 : ℝ) • vecMulVec p p).rank ≤ 1 := by
  have h : (1 / 2 : ℝ) • vecMulVec p p = vecMulVec ((1 / 2 : ℝ) • p) p := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [h]
  exact rank_vecMulVec_le _ _

end

end AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry
