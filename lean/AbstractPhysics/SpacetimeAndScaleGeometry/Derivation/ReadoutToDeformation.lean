import Mathlib

/-!
# Readout to deformation

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- Equation (16): on a graph `ds = ∇f · dx` the length `dxᵀ g dx + h ds²` is
`dxᵀ (g + h ∇f ∇fᵀ) dx`. -/
theorem effective_metric_on_graph {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (p dx : Fin n → ℝ) :
    dx ⬝ᵥ (g *ᵥ dx) + h * (p ⬝ᵥ dx) ^ 2
      = dx ⬝ᵥ ((g + h • Matrix.vecMulVec p p) *ᵥ dx) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
  have : dx ⬝ᵥ (Matrix.vecMulVec p p *ᵥ dx) = (p ⬝ᵥ dx) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, smul_eq_mul]

/-- Restriction is not averaging: for weights `μ` summing to one, the average of the squares
minus the square of the average is the variance. -/
theorem restriction_is_not_average {n : ℕ} (μ G : Fin n → ℝ) (hμ : ∑ i, μ i = 1) :
    ∑ i, μ i * G i ^ 2 - (∑ i, μ i * G i) ^ 2 = ∑ i, μ i * (G i - ∑ j, μ j * G j) ^ 2 := by
  set m := ∑ j, μ j * G j with hm
  have h1 : ∑ i, μ i * (G i - m) ^ 2
      = ∑ i, μ i * G i ^ 2 - 2 * m * ∑ i, μ i * G i + m ^ 2 * ∑ i, μ i := by
    have e : ∀ i, μ i * (G i - m) ^ 2 = μ i * G i ^ 2 - 2 * m * (μ i * G i) + m ^ 2 * μ i :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, hμ, ← hm]
  ring

/-- With positive weights the variance vanishes only if all values are equal to the average. -/
theorem average_equals_restriction_iff {n : ℕ} (μ G : Fin n → ℝ) (hpos : ∀ i, 0 < μ i)
    (hμ : ∑ i, μ i = 1) :
    ∑ i, μ i * G i ^ 2 = (∑ i, μ i * G i) ^ 2 ↔ ∀ i, G i = ∑ j, μ j * G j := by
  have key := restriction_is_not_average μ G hμ
  constructor
  · intro h
    have h0 : ∑ i, μ i * (G i - ∑ j, μ j * G j) ^ 2 = 0 := by rw [← key, h, sub_self]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ μ i * (G i - ∑ j, μ j * G j) ^ 2 :=
      fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
    have : (G i - ∑ j, μ j * G j) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hi with h' | h'
      · exact absurd h' (hpos i).ne'
      · exact h'
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro h
    have h0 : ∑ i, μ i * (G i - ∑ j, μ j * G j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← h i]; ring
    linarith [key]

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
