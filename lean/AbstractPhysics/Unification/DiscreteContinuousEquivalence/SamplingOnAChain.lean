import Mathlib

/-!
# Sampling on achain

Node of the theory: `Unification.DiscreteContinuousEquivalence`.
-/

namespace AbstractPhysics.Unification.DiscreteContinuousEquivalence

section

open Matrix Finset

/-- The second difference of a wave sampled with spacing `a` is the wave times `−2 (1 − cos (k a))`. -/
theorem sample_second_difference (k a x : ℝ) :
    Real.cos (k * (x + a)) + Real.cos (k * (x - a)) - 2 * Real.cos (k * x)
      = -(2 * (1 - Real.cos (k * a))) * Real.cos (k * x) := by
  have e1 : k * (x + a) = k * x + k * a := by ring
  have e2 : k * (x - a) = k * x - k * a := by ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]
  ring

/-- `x − x³/6 ≤ sin x` for `x ≥ 0`. -/
theorem sin_cubic_lower (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ y, HasDerivAt (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6))
      (Real.cos y - (1 - y ^ 2 / 2)) y := by
    intro y
    have h1 := Real.hasDerivAt_sin y
    have h2 := (hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)
    have := h1.sub h2
    convert this using 1
    · funext z; simp
    · simp; ring
  have hm : Monotone (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6)) := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have := hm hx
  simp at this
  linarith

/-- `cos x ≤ 1 − x²/2 + x⁴/24` for `x ≥ 0`. -/
theorem cos_quartic_upper (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y, HasDerivAt (fun y : ℝ => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
      (Real.sin y - (y - y ^ 3 / 6)) y := by
    intro y
    have h2 := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)
    convert h2 using 1
    · funext z; simp
    · simp; ring
  have hm : MonotoneOn (fun y : ℝ => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    linarith [sin_cubic_lower y hy.le]
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp at this
  linarith

/-- For every wave number and every spacing the factor of the chain, `2 (1 − cos (k a)) / a²`, differs
from the factor `k²` of the line by at most `k⁴ a² / 12`. -/
theorem chain_symbol_bound (k a : ℝ) (ha : a ≠ 0) :
    |2 * (1 - Real.cos (k * a)) / a ^ 2 - k ^ 2| ≤ 1 / 12 * k ^ 4 * a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := k * a)
  have h2 := cos_quartic_upper |k * a| (abs_nonneg _)
  rw [Real.cos_abs, sq_abs,
    show |k * a| ^ 4 = (k * a) ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h2
  have e : 2 * (1 - Real.cos (k * a)) / a ^ 2 - k ^ 2
      = -2 * (Real.cos (k * a) - (1 - (k * a) ^ 2 / 2)) / a ^ 2 := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2, abs_le]
  constructor <;> nlinarith

/-- The inverse on the first band: for wave numbers with `0 ≤ k a ≤ π` the sample next to the origin
fixes the wave number. -/
theorem sampling_injective (k l a : ℝ) (ha : a ≠ 0) (hk0 : 0 ≤ k * a) (hk : k * a ≤ Real.pi)
    (hl0 : 0 ≤ l * a) (hl : l * a ≤ Real.pi) (h : Real.cos (k * a) = Real.cos (l * a)) : k = l := by
  have := Real.injOn_cos ⟨hk0, hk⟩ ⟨hl0, hl⟩ h
  exact mul_right_cancel₀ ha this

/-- The loss: two waves whose wave numbers differ by `2π / a` have the same samples on the chain. -/
theorem sampling_alias (k a : ℝ) (ha : a ≠ 0) (n : ℤ) :
    Real.cos ((k + 2 * Real.pi / a) * (n * a)) = Real.cos (k * (n * a)) := by
  have e : (k + 2 * Real.pi / a) * (n * a) = k * (n * a) + n * (2 * Real.pi) := by
    field_simp
  rw [e, Real.cos_add_int_mul_two_pi]

end

end AbstractPhysics.Unification.DiscreteContinuousEquivalence
