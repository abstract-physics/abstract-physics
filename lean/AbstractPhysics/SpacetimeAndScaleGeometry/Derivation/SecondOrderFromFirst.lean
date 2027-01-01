import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Second order from first

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

/-- (2) of the theory. -/
theorem m1_second_order {A : Type*} [Ring A] (D : A → A)
    (hL : ∀ a b, D (a * b) = D a * b + a * D b) (G B : A) (h : D G = B * G) :
    D (D G) = (D B + B * B) * G := by
  rw [h, hL, h]; noncomm_ring

/-- (5) of the theory. -/
theorem m1_common {A : Type*} [Ring A] (D : A → A)
    (hL : ∀ a b, D (a * b) = D a * b + a * D b) (G B K : A) (h : D G = B * G)
    (hK : D B + B * B = K) : D (D G) = K * G := by
  rw [m1_second_order D hL G B h, hK]

/-- Section 5.1: the combination `W = g₁' g₂ - g₁ g₂'` is constant. -/
theorem t1_wronskian {A : Type*} [CommRing A] (D : A → A)
    (hL : ∀ a b, D (a * b) = D a * b + a * D b) (hS : ∀ a b, D (a - b) = D a - D b)
    (g₁ g₂ κ : A) (h₁ : D (D g₁) = κ * g₁) (h₂ : D (D g₂) = κ * g₂) :
    D (D g₁ * g₂ - g₁ * D g₂) = 0 := by
  rw [hS, hL, hL, h₁, h₂]; ring

/-- The rate of the quotient: where `g₂ ≠ 0`, `(g₁ / g₂)' = (g₁' g₂ - g₁ g₂') / g₂²`. With
`W = g₁' g₂ - g₁ g₂' = 0` the rate of the quotient is zero. -/
theorem t1_ratio_rate (g₁ g₂ : ℝ → ℝ) (d₁ d₂ x : ℝ) (h₁ : HasDerivAt g₁ d₁ x)
    (h₂ : HasDerivAt g₂ d₂ x) (hne : g₂ x ≠ 0) :
    HasDerivAt (fun y => g₁ y / g₂ y) ((d₁ * g₂ x - g₁ x * d₂) / g₂ x ^ 2) x :=
  h₁.div h₂ hne

/-- With the combination `W` equal to zero the quotient has rate zero. -/
theorem t1_ratio_rate_zero (g₁ g₂ : ℝ → ℝ) (d₁ d₂ x : ℝ) (h₁ : HasDerivAt g₁ d₁ x)
    (h₂ : HasDerivAt g₂ d₂ x) (hne : g₂ x ≠ 0) (hW : d₁ * g₂ x - g₁ x * d₂ = 0) :
    HasDerivAt (fun y => g₁ y / g₂ y) 0 x := by
  have h := t1_ratio_rate g₁ g₂ d₁ d₂ x h₁ h₂ hne
  rwa [hW, zero_div] at h

/-- (19) of the theory. -/
theorem t2_invariant_iff (a b c d β : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = β • ![1, 1]
      ↔ a + b = β ∧ c + d = β := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]

/-- Section 6.3: under (19), `g₁' - g₂' = (a - c)(g₁ - g₂)`. -/
theorem t2_difference (a b c d g₁ g₂ : ℝ) (h : a + b = c + d) :
    (a * g₁ + b * g₂) - (c * g₁ + d * g₂) = (a - c) * (g₁ - g₂) := by
  have hb : b - d = -(a - c) := by linarith
  have : (a * g₁ + b * g₂) - (c * g₁ + d * g₂) = (a - c) * g₁ + (b - d) * g₂ := by ring
  rw [this, hb]; ring

/-- (22) of the theory, for matrices of any size and a fixed vector `e`. -/
theorem t2_second_order_on_mode {n : Type*} [Fintype n] [DecidableEq n]
    (B B' : Matrix n n ℝ) (e : n → ℝ) (β β' : ℝ)
    (h : B.mulVec e = β • e) (h' : B'.mulVec e = β' • e) :
    (B' + B * B).mulVec e = (β' + β ^ 2) • e := by
  rw [Matrix.add_mulVec, h', ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul,
    ← add_smul, pow_two]

/-- Section 6.5: the example of a generation matrix that is not scalar. -/
theorem example_6_5 :
    (!![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = (3 : ℝ) • ![1, 1]
    ∧ (!![2, 1; 0, 3] * !![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) = !![4, 5; 0, 9]
    ∧ (!![4, 5; 0, 9] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = (9 : ℝ) • ![1, 1]
    ∧ (!![0, 1; 1, 0] * !![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ)
        ≠ !![2, 1; 0, 3] * !![0, 1; 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Section 7.5, pointwise: the diagonal entries of `B' + B²` for `B = diag(tanh ξ, 2 tanh 2ξ)`. -/
theorem counterexample_7_5 (t u : ℝ) :
    (1 - t ^ 2) + t ^ 2 = 1 ∧ 2 * (2 * (1 - u ^ 2)) + (2 * u) ^ 2 = 4 := by
  constructor <;> ring

/-- Section 7.5 with the functions themselves: the two components `cosh ξ`, `cosh 2ξ` have the
rates `tanh ξ · cosh ξ` and `2 tanh 2ξ · cosh 2ξ` (so `G' = B G` with the diagonal `B`), both equal
`1` at `0`, and they differ at `ξ = 1`: the ratio is not one. -/
theorem counterexample_7_5_solution (ξ : ℝ) :
    HasDerivAt Real.cosh (Real.tanh ξ * Real.cosh ξ) ξ ∧
    HasDerivAt (fun y => Real.cosh (2 * y)) (2 * Real.tanh (2 * ξ) * Real.cosh (2 * ξ)) ξ ∧
    Real.cosh 0 = 1 ∧ Real.cosh (2 * 0) = 1 ∧ Real.cosh 1 ≠ Real.cosh (2 * 1) := by
  refine ⟨?_, ?_, Real.cosh_zero, by simp, ?_⟩
  · have h := Real.hasDerivAt_cosh ξ
    have e : Real.tanh ξ * Real.cosh ξ = Real.sinh ξ := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos ξ).ne']
    rwa [e]
  · have h := (Real.hasDerivAt_cosh (2 * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul 2)
    have e : 2 * Real.tanh (2 * ξ) * Real.cosh (2 * ξ) = Real.sinh (2 * ξ) * (2 * 1) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (2 * ξ)).ne']
    rw [e]; exact h
  · have h : Real.cosh 1 < Real.cosh (2 * 1) := Real.cosh_lt_cosh.mpr (by norm_num)
    exact h.ne

/-- Section 7.5, the remaining statements for the functions themselves: `tanh` has the rate
`1 - tanh²` (so that with `counterexample_7_5` the diagonal entries of `B' + B²` are `1` and `4`);
the initial rate of the first component is zero, `tanh 0 · cosh 0 = 0`, and of the second,
`2 tanh 0 · cosh 0 = 0`; and for every `ξ ≠ 0` the two components differ, `cosh ξ < cosh 2ξ`. -/
theorem counterexample_7_5_rates (ξ : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh ξ ^ 2) ξ ∧
    Real.tanh 0 * Real.cosh 0 = 0 ∧ 2 * Real.tanh (2 * 0) * Real.cosh (2 * 0) = 0 ∧
    (ξ ≠ 0 → Real.cosh ξ < Real.cosh (2 * ξ)) := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · have hc : Real.cosh ξ ≠ 0 := (Real.cosh_pos ξ).ne'
    have h := (Real.hasDerivAt_sinh ξ).div (Real.hasDerivAt_cosh ξ) hc
    have hf : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
      funext y; exact Real.tanh_eq_sinh_div_cosh y
    have e : 1 - Real.tanh ξ ^ 2
        = (Real.cosh ξ * Real.cosh ξ - Real.sinh ξ * Real.sinh ξ) / Real.cosh ξ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [e, hf]; exact h
  · intro h
    apply Real.cosh_lt_cosh.mpr
    rw [abs_mul, abs_two]
    have := abs_pos.mpr h
    linarith

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
