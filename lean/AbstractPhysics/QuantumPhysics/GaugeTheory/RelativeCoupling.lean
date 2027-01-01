import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Relative coupling

Node of the theory: `QuantumPhysics.GaugeTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.GaugeTheory

section

open Finset

/-- 15.3: "`K = W_qq = Z_q²/Z² - Z_qq/Z = ⟨S_qq⟩ - Var(S_q)`" with "`Z_q = -Z⟨S_q⟩`,
`Z_qq = Z⟨S_q² - S_qq⟩`". -/
theorem second_response_formula (Z m1 m2 sqq : ℝ) (hZ : Z ≠ 0) :
    (-Z * m1) ^ 2 / Z ^ 2 - Z * (m2 - sqq) / Z = sqq - (m2 - m1 ^ 2) := by
  field_simp
  ring

/-- 15.3: "`∂g_K²/∂Var(J) = (K₀ - Var(J))⁻² > 0`" for `g_K² = 1/(K₀ - v)`. -/
theorem response_coupling_derivative (K0 v : ℝ) (h : K0 - v ≠ 0) :
    HasDerivAt (fun x => 1 / (K0 - x)) (1 / (K0 - v) ^ 2) v ∧ 0 < 1 / (K0 - v) ^ 2 := by
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => K0 - x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub K0
    have h2 := h1.inv h
    have e : (fun x : ℝ => 1 / (K0 - x)) = fun x => (K0 - x)⁻¹ := by funext x; rw [one_div]
    rw [e]
    convert h2 using 1
    field_simp
  · positivity

/-- 15.5: "`K̄_{k-1} = K̄_k - V_k`, `K̄₀ = K̄_n - Σ V_k`". -/
theorem layerwise_variance_sum (K V : ℕ → ℝ) (n : ℕ) (h : ∀ k, k < n → K k = K (k + 1) - V (k + 1)) :
    K 0 = K n - ∑ k ∈ range n, V (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]
    ring

/-- 15.5: "`g₀/g_n = (1 - g_n² Σ V_k)^{-1/2} ≥ 1`": with `K₀ = K_n - V`, `K₀ > 0`, `V ≥ 0`
and `g = K^{-1/2}`: `g₀²/g_n² = K_n/K₀ = 1/(1 - V/K_n) ≥ 1`. -/
theorem layerwise_coupling_ratio (K0 Kn V : ℝ) (h : K0 = Kn - V) (hK0 : 0 < K0) (hV : 0 ≤ V) :
    Kn / K0 = 1 / (1 - V / Kn) ∧ 1 ≤ Kn / K0 := by
  have hKn : 0 < Kn := by linarith
  have h1 : 1 - V / Kn = K0 / Kn := by rw [h]; field_simp
  constructor
  · rw [h1]; field_simp
  · rw [le_div_iff₀ hK0]; linarith

/-- 16.2: "`a₄⁽¹⁾ = (-4/12+2)C_AF² = (5/3)C_AF²`, `a₄⁽⁰⁾ = -(1/12)C_AF²`,
`½a₄⁽¹⁾ - a₄⁽⁰⁾ = (11/12)C_AF²`"; the factor of `ΔΓ`: `(4π)⁻²·(11/12)·2 = 11/(96π²)`
(written without `π²`); and `4·11/96 = 11/24`, half of which is `11/48`. -/
theorem eleven_twelfths :
    ((-4 / 12 : ℚ) + 2 = 5 / 3) ∧ ((1 / 2 : ℚ) * (5 / 3) - (-1 / 12) = 11 / 12)
      ∧ ((1 / 16 : ℚ) * (11 / 12) * 2 = 11 / 96) ∧ ((4 : ℚ) * (11 / 96) = 11 / 24)
      ∧ ((1 / 2 : ℚ) * (11 / 24) = 11 / 48) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- 16.3: "`𝒯_r(g) = g/√(1+cg² ln r)`" has `1/𝒯² = 1/g² + c ln r`, so that
"`g₃⁻² = g₁⁻² + c ln r₁ + c ln r₂ = g₁⁻² + c ln(r₁r₂)`": the composition. -/
theorem one_loop_composition (g c r1 r2 : ℝ) (hg : 0 < g) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : 0 < 1 + c * g ^ 2 * Real.log r1) :
    (1 / (g / Real.sqrt (1 + c * g ^ 2 * Real.log r1)) ^ 2 = 1 / g ^ 2 + c * Real.log r1)
      ∧ (1 / g ^ 2 + c * Real.log r1 + c * Real.log r2 = 1 / g ^ 2 + c * Real.log (r1 * r2)) := by
  constructor
  · rw [div_pow, Real.sq_sqrt h1.le]
    have hg' : g ≠ 0 := hg.ne'
    field_simp
  · rw [Real.log_mul hr1.ne' hr2.ne']; ring

/-- 16.3: "`-2g⁻³ dg/d ln r = c`" gives `dg/d ln r = -(c/2) g³`. -/
theorem beta_from_inverse_square (g dg c : ℝ) (hg : g ≠ 0) (h : -2 * g⁻¹ ^ 3 * dg = c) :
    dg = -(c / 2) * g ^ 3 := by
  rw [← h]
  field_simp

/-- 17.2: "`d ln g_F/d ln r = Ξ - 2`" from "`d ln g_F/d ln t = 1 - tD/(2E)`" and
`d ln t/d ln r = -2`. -/
theorem flow_coupling_slope (Ξ : ℝ) : -2 * (1 - Ξ / 2) = Ξ - 2 := by ring

/-- 17.3: "`ẋ = 1 - x²`, `x_t = (x₀ + tanh t)/(1 + x₀ tanh t)`": for any function `h` with
`h' = 1 - h²` at `t` (the hyperbolic tangent is one) and `1 + x₀h(t) ≠ 0`, the function
`(x₀ + h)/(1 + x₀h)` has the derivative `1 - x²` there. -/
theorem single_loop_flow_solution (h : ℝ → ℝ) (x0 t : ℝ) (hh : HasDerivAt h (1 - h t ^ 2) t)
    (hd : 1 + x0 * h t ≠ 0) :
    HasDerivAt (fun s => (x0 + h s) / (1 + x0 * h s))
      (1 - ((x0 + h t) / (1 + x0 * h t)) ^ 2) t := by
  have hn : HasDerivAt (fun s => x0 + h s) (1 - h t ^ 2) t := by simpa using hh.const_add x0
  have hden : HasDerivAt (fun s => 1 + x0 * h s) (x0 * (1 - h t ^ 2)) t := by
    simpa using (hh.const_mul x0).const_add 1
  have := hn.div hden hd
  convert this using 1
  field_simp
  ring

/-- 17.4: law A at `x = 0`, law B with equal mass at `±1/2`:
"`E_A = E_B = 1`, `D_A = 1`, `D_B = 3/4`", hence equal `g² = t²E` and slopes
`Ξ_A = t`, `Ξ_B = 3t/4` (`Ξ = tD/E`). -/
theorem equal_coupling_unequal_slopes (t : ℚ) :
    ((1 : ℚ) - 0 = 1) ∧ ((1 / 2 : ℚ) * (1 - 1 / 2) + (1 / 2) * (1 - (-1 / 2)) = 1)
      ∧ ((1 : ℚ) - 0 ^ 2 = 1) ∧ ((1 / 2 : ℚ) * (1 - (1 / 2) ^ 2) + (1 / 2) * (1 - (-1 / 2) ^ 2) = 3 / 4)
      ∧ (t * 1 / 1 - 2 = t - 2) ∧ (t * (3 / 4) / 1 - 2 = 3 * t / 4 - 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end

end AbstractPhysics.QuantumPhysics.GaugeTheory
