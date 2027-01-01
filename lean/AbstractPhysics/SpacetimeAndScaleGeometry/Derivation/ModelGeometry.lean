import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Model geometry

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- Equation (8): for a traceless `x` with `Tr x² ≤ 1`, the reading
`Q(x) = x + √((1 − Tr x²)/n)·1` has `Tr Q² = 1` and traceless part `x`. -/
theorem model_inverse {n : ℕ} (hn : 0 < n) (x : Matrix (Fin n) (Fin n) ℝ) (hx : x.trace = 0)
    (h1 : (x * x).trace ≤ 1) :
    let c := Real.sqrt ((1 - (x * x).trace) / n)
    ((x + c • 1) * (x + c • 1)).trace = 1 ∧
      (x + c • (1 : Matrix (Fin n) (Fin n) ℝ)) - (((x + c • 1).trace) / n) • 1 = x := by
  intro c
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : c * c = (1 - (x * x).trace) / n :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (by positivity))
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, hx, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, smul_smul]
    have : c * c * (n : ℝ) = 1 - (x * x).trace := by rw [hc]; field_simp
    linarith
  · have ht : (x + c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = c * n := by
      simp [Matrix.trace_add, hx, Matrix.trace_smul]
    rw [ht]
    have : c * (n : ℝ) / n = c := by field_simp
    rw [this]
    abel

/-- The domain of (8) for `n = 2`: with `w² = 1 − |x|²`, `w > 0`, the smaller eigenvalue
`(w − |x|)/√2` is positive exactly when `|x|² < 1/2`. In squares: -/
theorem model_domain_two (s w : ℝ) (hw : 0 < w) (h : w ^ 2 = 1 - s) :
    (Real.sqrt s < w ↔ s < 1 / 2) := by
  rw [Real.sqrt_lt' hw, h]
  constructor <;> intro h' <;> linarith

/-- A combination `p·dx + q·x` has square `p²|dx|² + 2pq x·dx + q²|x|²`. -/
theorem combination_square {m : ℕ} (x dx : Fin m → ℝ) (p q : ℝ) :
    (p • dx + q • x) ⬝ᵥ (p • dx + q • x)
      = p ^ 2 * (dx ⬝ᵥ dx) + 2 * p * q * (x ⬝ᵥ dx) + q ^ 2 * (x ⬝ᵥ x) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm dx x]
  ring

/-- Equation (11) as a flat metric: the map `(x, s) ↦ y = ρ·(x, w)`, `ρ = e^s`,
`w = √(1 − |x|²)`, into a Euclidean space of one more dimension has differential
`dy = ρ(dx + ds·x)`, `dy₀ = ρ(w ds − x·dx / w)`, and
`|dy|² + dy₀² = ρ²(|dx|² + (x·dx)²/(1 − |x|²) + ds²)`: no mixed term. -/
theorem model_metric_orthogonal {m : ℕ} (x dx : Fin m → ℝ) (w ρ ds : ℝ) (hw : w ≠ 0)
    (h : w ^ 2 = 1 - x ⬝ᵥ x) :
    (ρ • dx + (ρ * ds) • x) ⬝ᵥ (ρ • dx + (ρ * ds) • x) + (ρ * (w * ds - (x ⬝ᵥ dx) / w)) ^ 2
      = ρ ^ 2 * (dx ⬝ᵥ dx + (x ⬝ᵥ dx) ^ 2 / (1 - x ⬝ᵥ x) + ds ^ 2) := by
  rw [combination_square]
  have hx : x ⬝ᵥ x = 1 - w ^ 2 := by linarith
  rw [hx]
  have h2 : (1 : ℝ) - (1 - w ^ 2) = w ^ 2 := by ring
  rw [h2]
  field_simp
  ring

/-- The slice `s = const` lies on the sphere of radius `ρ`. -/
theorem model_slice_is_sphere {m : ℕ} (x : Fin m → ℝ) (w ρ : ℝ) (h : w ^ 2 = 1 - x ⬝ᵥ x) :
    (ρ • x) ⬝ᵥ (ρ • x) + (ρ * w) ^ 2 = ρ ^ 2 := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hx : x ⬝ᵥ x = 1 - w ^ 2 := by linarith
  rw [hx]
  ring

/-- The graph `e^f = 1/w` (the slice of fixed trace): with `y = x/w`,
`dy = dx/w + (x·dx/w³) x`, and `|dy|²` is the effective metric (16) of the model:
`(1/w²)(|dx|² + (x·dx)²/w² + (x·dx)²/w⁴)`. -/
theorem model_flat_graph {m : ℕ} (x dx : Fin m → ℝ) (w : ℝ) (hw : w ≠ 0)
    (h : w ^ 2 = 1 - x ⬝ᵥ x) :
    ((1 / w) • dx + ((x ⬝ᵥ dx) / w ^ 3) • x) ⬝ᵥ ((1 / w) • dx + ((x ⬝ᵥ dx) / w ^ 3) • x)
      = (1 / w ^ 2) * (dx ⬝ᵥ dx + (x ⬝ᵥ dx) ^ 2 / w ^ 2 + (x ⬝ᵥ dx) ^ 2 / w ^ 4) := by
  rw [combination_square]
  have hx : x ⬝ᵥ x = 1 - w ^ 2 := by linarith
  rw [hx]
  field_simp
  ring

/-- The update of 7.1: with `R = S·S` and `R' = S'·S'` (symmetric roots), `L = S' S⁻¹`
carries `R` to `R'`. -/
theorem model_update {n : ℕ} (S S' Si : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (hS' : S'ᵀ = S')
    (hi : Si * S = 1) (hiT : Siᵀ = Si) :
    (S' * Si) * (S * S) * (S' * Si)ᵀ = S' * S' := by
  have hi2 : S * Si = 1 := by
    have := congrArg Matrix.transpose hi
    rw [Matrix.transpose_mul, hS, hiT, Matrix.transpose_one] at this
    exact this
  rw [Matrix.transpose_mul, hS', hiT]
  calc S' * Si * (S * S) * (Si * S') = S' * (Si * S) * (S * Si) * S' := by
        simp only [Matrix.mul_assoc]
    _ = S' * S' := by rw [hi, hi2, Matrix.mul_one, Matrix.mul_one]

/-- With the choice `L = S' S⁻¹` the matrices of successive updates telescope: the product
for `R_a → R_b → R_d` is the matrix of `R_a → R_d`, whatever the intermediate state. -/
theorem model_updates_telescope {n : ℕ} (Sb Sd Sai Sbi : Matrix (Fin n) (Fin n) ℝ)
    (hb : Sbi * Sb = 1) : (Sd * Sbi) * (Sb * Sai) = Sd * Sai := by
  calc Sd * Sbi * (Sb * Sai) = Sd * (Sbi * Sb) * Sai := by simp only [Matrix.mul_assoc]
    _ = Sd * Sai := by rw [hb, Matrix.mul_one]

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
