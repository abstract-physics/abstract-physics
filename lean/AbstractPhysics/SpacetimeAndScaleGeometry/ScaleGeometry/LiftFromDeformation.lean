import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lift from deformation

Node of the theory: `SpacetimeAndScaleGeometry.ScaleGeometry`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry

section

open Matrix

variable {n : Type} [Fintype n]

/-- §7.1. `q` symmetric and positive, `u = q⁻¹ p` (given by `q u = p`), `x = pᵀ q⁻¹ p = p · u`.
The inequality "follows from Cauchy–Schwarz". -/
theorem lift_positive_definite (q : Matrix n n ℝ) (hq : qᵀ = q)
    (hpos : ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ q *ᵥ v) (p u : n → ℝ) (hu : q *ᵥ u = p) (h0 : ℝ)
    (hh : 0 ≤ h0) :
    (∀ w : n → ℝ, (1 - h0 * (p ⬝ᵥ u)) * (w ⬝ᵥ q *ᵥ w)
        ≤ w ⬝ᵥ (q - h0 • vecMulVec p p) *ᵥ w) ∧
    (h0 * (p ⬝ᵥ u) < 1 → ∀ w : n → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (q - h0 • vecMulVec p p) *ᵥ w) := by
  have hmv : ∀ v : n → ℝ, vecMulVec p p *ᵥ v = (p ⬝ᵥ v) • p := by
    intro v
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∀ w : n → ℝ,
      w ⬝ᵥ (q - h0 • vecMulVec p p) *ᵥ w = w ⬝ᵥ q *ᵥ w - h0 * (p ⬝ᵥ w) ^ 2 := by
    intro w
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hmv, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm w p]
    ring
  have hsym : ∀ v w : n → ℝ, v ⬝ᵥ q *ᵥ w = w ⬝ᵥ q *ᵥ v := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, hq, dotProduct_comm]
  have hnn : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ q *ᵥ v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  -- Cauchy–Schwarz for the form of q: (p·w)² ≤ (p·u)(w·q w)
  have cs : ∀ w : n → ℝ, (p ⬝ᵥ w) ^ 2 ≤ (p ⬝ᵥ u) * (w ⬝ᵥ q *ᵥ w) := by
    intro w
    have hpu : p ⬝ᵥ u = u ⬝ᵥ q *ᵥ u := by rw [hu, dotProduct_comm]
    have hpw : p ⬝ᵥ w = u ⬝ᵥ q *ᵥ w := by rw [hsym u w, hu, dotProduct_comm]
    set a := u ⬝ᵥ q *ᵥ u
    set b := u ⬝ᵥ q *ᵥ w
    set c := w ⬝ᵥ q *ᵥ w
    rw [hpu, hpw]
    have hv := hnn (a • w - b • u)
    have e : (a • w - b • u) ⬝ᵥ q *ᵥ (a • w - b • u) = a * (a * c - b ^ 2) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [hsym w u]
      ring
    rw [e] at hv
    have ha : 0 ≤ a := hnn u
    rcases ha.eq_or_lt with h | h
    · have hu0 : u = 0 := by
        by_contra hne
        exact (hpos u hne).ne' h.symm
      have hb : b = 0 := by simp [b, hu0]
      rw [hb, ← h]; simp
    · have hd : 0 ≤ a * c - b ^ 2 := by
        by_contra hneg
        have hneg' : a * c - b ^ 2 < 0 := not_le.mp hneg
        have := mul_neg_of_pos_of_neg h hneg'
        linarith
      linarith
  have main : ∀ w : n → ℝ, (1 - h0 * (p ⬝ᵥ u)) * (w ⬝ᵥ q *ᵥ w)
      ≤ w ⬝ᵥ (q - h0 • vecMulVec p p) *ᵥ w := by
    intro w
    rw [key w]
    nlinarith [mul_le_mul_of_nonneg_left (cs w) hh]
  refine ⟨main, fun hlt w hw => ?_⟩
  have h1 : 0 < (1 - h0 * (p ⬝ᵥ u)) * (w ⬝ᵥ q *ᵥ w) := mul_pos (by linarith) (hpos w hw)
  exact lt_of_lt_of_le h1 (main w)

/-- §7.1, the boxed recovery. `S` is a square root of `g_* = q₀ - h₀ p pᵀ`, and `E` any family
with `E 0 = 1` (the theory's `exp[(s - f) C]`): at `s = f` the lifted data reduce to `q₀`
and `N₀`. -/
theorem lift_recovers_metric [DecidableEq n] (q0 S : Matrix n n ℝ) (p : n → ℝ) (h0 N0 b f : ℝ)
    (hS : S * S = q0 - h0 • vecMulVec p p) (E : ℝ → Matrix n n ℝ) (hE : E 0 = 1) :
    S * E (f - f) * S + h0 • vecMulVec p p = q0 ∧ N0 * Real.exp ((f - f) * b) = N0 := by
  constructor
  · rw [sub_self, hE, Matrix.mul_one, hS, sub_add_cancel]
  · simp

omit [Fintype n] in
/-- §7.1: "Distinct `C, b` give distinct extensions." Two extensions of the same data
(`C = 0, b = 0` and `C = 1, b = 1`): equal at `s = f`, different at `s = f + 1`. -/
theorem lift_not_unique (gstar : Matrix n n ℝ) (hg : gstar ≠ 0) (N0 f : ℝ) (hN : N0 ≠ 0) :
    let g1 : ℝ → Matrix n n ℝ := fun _ => gstar
    let g2 : ℝ → Matrix n n ℝ := fun s => Real.exp (s - f) • gstar
    let N1 : ℝ → ℝ := fun _ => N0
    let N2 : ℝ → ℝ := fun s => N0 * Real.exp (s - f)
    g1 f = g2 f ∧ N1 f = N2 f ∧ g1 (f + 1) ≠ g2 (f + 1) ∧ N1 (f + 1) ≠ N2 (f + 1) := by
  intro g1 g2 N1 N2
  have he : Real.exp 1 ≠ 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  refine ⟨by simp [g1, g2], by simp [N1, N2], ?_, ?_⟩
  · simp only [g1, g2, add_sub_cancel_left]
    intro h
    have h2 : (Real.exp 1 - 1) • gstar = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact he (by linarith)
    · exact hg h3
  · simp only [N1, N2, add_sub_cancel_left]
    intro h
    have : N0 * (Real.exp 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact hN h3
    · exact he (by linarith)

/-- §7.3. From `AᵀA + b bᵀ = 1`: `AᵀA` has the eigenvalue `1 - |b|²` on `b` and `1` on every
vector orthogonal to `b`; and `|b|² ≤ 1`. The singular values of `A` are the square roots. -/
theorem rigid_projection_singular_values [DecidableEq n] (A : Matrix n n ℝ) (b : n → ℝ)
    (h : Aᵀ * A + vecMulVec b b = 1) :
    (Aᵀ * A) *ᵥ b = (1 - b ⬝ᵥ b) • b ∧
    (∀ v : n → ℝ, b ⬝ᵥ v = 0 → (Aᵀ * A) *ᵥ v = v) ∧ b ⬝ᵥ b ≤ 1 := by
  have hmv : ∀ v : n → ℝ, vecMulVec b b *ᵥ v = (b ⬝ᵥ v) • b := by
    intro v
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : Aᵀ * A = 1 - vecMulVec b b := eq_sub_of_add_eq h
  have e1 : (Aᵀ * A) *ᵥ b = (1 - b ⬝ᵥ b) • b := by
    rw [hA, sub_mulVec, one_mulVec, hmv, sub_smul, one_smul]
  refine ⟨e1, fun v hv => ?_, ?_⟩
  · rw [hA, sub_mulVec, one_mulVec, hmv, hv, zero_smul, sub_zero]
  · -- |A b|² = (1 - |b|²)|b|² ≥ 0
    have h2 : (A *ᵥ b) ⬝ᵥ (A *ᵥ b) = (1 - b ⬝ᵥ b) * (b ⬝ᵥ b) := by
      have : b ⬝ᵥ (Aᵀ * A) *ᵥ b = (A *ᵥ b) ⬝ᵥ (A *ᵥ b) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [← this, e1, dotProduct_smul, smul_eq_mul]
    have h3 : 0 ≤ (A *ᵥ b) ⬝ᵥ (A *ᵥ b) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h4 : 0 ≤ b ⬝ᵥ b := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [h2] at h3
    by_contra hc
    have hc' : 1 < b ⬝ᵥ b := not_le.mp hc
    nlinarith

end

end AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry
