import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Collinear matrix

Node of the theory: `SpacetimePhysics.Kinematics`.
-/

namespace AbstractPhysics.SpacetimePhysics.Kinematics

section

open Matrix

/-- SR §2.2: the spatial reflection. -/
def refl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- **SR (6):** `R K R = −K` if and only if the diagonal of `K` vanishes. -/
theorem generator_form (k00 k01 k10 k11 : ℝ) :
    refl * !![k00, k01; k10, k11] * refl = -!![k00, k01; k10, k11] ↔ k00 = 0 ∧ k11 = 0 := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [refl, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    subst h0 h1
    ext i j; fin_cases i <;> fin_cases j <;> simp [refl, Matrix.mul_apply, Fin.sum_univ_two]

/-- **SR (7):** `K² = ab·I`. -/
theorem generator_square (a b : ℝ) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, a; b, 0] = (a * b) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **SR (11):** the hyperbolic matrix. -/
noncomputable def hyp (c η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, Real.sinh η / c; c * Real.sinh η, Real.cosh η]

/-- SR §2.2: `M(0) = I`. -/
theorem hyp_zero (c : ℝ) : hyp c 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hyp]

/-- **SR §2.2:** `M(η₁ + η₂) = M(η₁) M(η₂)`. -/
theorem hyp_add (c η₁ η₂ : ℝ) (hc : c ≠ 0) : hyp c (η₁ + η₂) = hyp c η₁ * hyp c η₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyp, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;>
    field_simp <;> ring

/-- SR §2.2: `M(−η) M(η) = I`. -/
theorem hyp_inverse (c η : ℝ) (hc : c ≠ 0) : hyp c (-η) * hyp c η = 1 := by
  rw [← hyp_add c (-η) η hc]; simp [hyp_zero]

/-- **SR §2.2:** `R M(η) R = M(−η)`. -/
theorem hyp_reflection (c η : ℝ) : refl * hyp c η * refl = hyp c (-η) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyp, refl, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_neg, Real.sinh_neg] <;> ring

/-- **SR (5), (8):** `dM/dη = M K` with `K = [[0, 1/c], [c, 0]]`, entry by entry. -/
theorem hyp_deriv (c η : ℝ) (hc : c ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun x => hyp c x i j) ((hyp c η * !![0, 1 / c; c, 0]) i j) η := by
  fin_cases i <;> fin_cases j <;>
    simp [hyp, Matrix.mul_apply, Fin.sum_univ_two]
  · have h := Real.hasDerivAt_cosh η
    convert h using 1; field_simp
  · have h := (Real.hasDerivAt_sinh η).div_const c
    convert h using 1; ring
  · have h := (Real.hasDerivAt_sinh η).const_mul c
    convert h using 1; ring
  · have h := Real.hasDerivAt_cosh η
    convert h using 1; field_simp

/-- **SR (9), branch selection:** the time factor of the hyperbolic branch exceeds one for
`η ≠ 0`; the factor `cos` of the rotational branch never does. -/
theorem time_factor_branches (η μq : ℝ) (hη : η ≠ 0) :
    1 < Real.cosh η ∧ Real.cos μq ≤ 1 :=
  ⟨Real.one_lt_cosh.mpr hη, Real.cos_le_one _⟩

/-- **SR (10):** with `λ = √(ab)` and `c_* = √(b/a)` for `a, b > 0`: `a/λ = 1/c_*`,
`b/λ = c_*`. -/
theorem characteristic_constant (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (a * b) = 1 / Real.sqrt (b / a) ∧ b / Real.sqrt (a * b) = Real.sqrt (b / a) := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have ha' : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hb' : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  rw [Real.sqrt_mul ha.le, Real.sqrt_div hb.le]
  constructor
  · field_simp; nlinarith [hsa]
  · field_simp; nlinarith [hsb]

/-- **SR (14)–(15):** `sinh²η = cosh²η − 1`, so `|sinh η| = √((ω/ω₀)² − 1)` for
`cosh η = ω/ω₀`. -/
theorem sinh_from_frequency (η r : ℝ) (h : Real.cosh η = r) :
    |Real.sinh η| = Real.sqrt (r ^ 2 - 1) := by
  have h1 : Real.sinh η ^ 2 = r ^ 2 - 1 := by rw [← h]; linarith [Real.cosh_sq η]
  rw [← h1, Real.sqrt_sq_eq_abs]

/-- **SR §8.1:** `c²t² − x² = c²t₀² − x₀²` under SR (12)–(13). -/
theorem quadratic_form_kept (c η t₀ x₀ : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (t₀ * Real.cosh η + x₀ / c * Real.sinh η) ^ 2
        - (x₀ * Real.cosh η + c * t₀ * Real.sinh η) ^ 2 = c ^ 2 * t₀ ^ 2 - x₀ ^ 2 := by
  have h := Real.cosh_sq η
  field_simp
  linear_combination (c ^ 2 * t₀ ^ 2 - x₀ ^ 2) * h

/-- **SR (32):** a path with `x₀ = c t₀` is mapped to one with `x = c t`. -/
theorem invariant_slope (c η t₀ : ℝ) (hc : c ≠ 0) :
    c * t₀ * Real.cosh η + c * t₀ * Real.sinh η
      = c * (t₀ * Real.cosh η + c * t₀ / c * Real.sinh η) := by
  field_simp

end

end AbstractPhysics.SpacetimePhysics.Kinematics
