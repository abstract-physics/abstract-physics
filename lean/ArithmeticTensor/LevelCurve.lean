import Mathlib

/-!
# The level curve of an equality of two block sums

The topical paper on arithmetic tensor geometry, chapter 10. For two end points at distance `D` and a third point with distances `a`, `b`
to them, write `u = a + b` and `v = a - b`. The equality of the two block sums is `levelFn D u v = 0`.

* `two_pow_sum_le_three` — `2^x + 2^(1-x) ≤ 3` on `[0, 1]`.
* `level_at_D_nonpos` — at `u = D` the function is non-positive.
* `level_strictMono` — it increases strictly in `u` on `u ≥ D`.
* `level_root_unique` — for each `v` there is at most one `u ≥ D` on the curve.
-/

namespace ArithmeticTensor

open Real

/-- The difference of the two sides of the equality, as a function of `u = a + b` and `v = a - b`. -/
noncomputable def levelFn (D u v : ℝ) : ℝ :=
  (2 : ℝ) ^ ((u + v) / (u + D)) + (2 : ℝ) ^ ((u - v) / (u + D)) - 1 - (2 : ℝ) ^ (2 * D / (u + D))

theorem two_pow_sum_le_three (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (2 : ℝ) ^ x + (2 : ℝ) ^ (1 - x) ≤ 3 := by
  have hy1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) h0
  have hy2 : (2 : ℝ) ^ x ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    simpa using this
  have hpos : 0 < (2 : ℝ) ^ x := by linarith
  have e : (2 : ℝ) ^ (1 - x) = 2 / (2 : ℝ) ^ x := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [e, ← sub_nonneg]
  have : 3 - ((2 : ℝ) ^ x + 2 / (2 : ℝ) ^ x) = ((2 : ℝ) ^ x - 1) * (2 - (2 : ℝ) ^ x) / (2 : ℝ) ^ x := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le

theorem level_at_D_nonpos (D v : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D) :
    levelFn D D v ≤ 0 := by
  unfold levelFn
  have hDD : D + D ≠ 0 := by linarith
  have e1 : (D - v) / (D + D) = 1 - (D + v) / (D + D) := by field_simp; ring
  have e2 : 2 * D / (D + D) = 1 := by field_simp; ring
  rw [e1, e2, Real.rpow_one]
  have h := two_pow_sum_le_three ((D + v) / (D + D)) (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
  linarith

theorem level_strictMono (D v u1 u2 : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D)
    (hu1 : D ≤ u1) (h12 : u1 < u2) : levelFn D u1 v < levelFn D u2 v := by
  unfold levelFn
  have p1 : 0 < u1 + D := by linarith
  have p2 : 0 < u2 + D := by linarith
  have a : (u1 + v) / (u1 + D) ≤ (u2 + v) / (u2 + D) := by
    rw [div_le_div_iff₀ p1 p2]
    nlinarith
  have b : (u1 - v) / (u1 + D) ≤ (u2 - v) / (u2 + D) := by
    rw [div_le_div_iff₀ p1 p2]
    nlinarith
  have c : 2 * D / (u2 + D) < 2 * D / (u1 + D) := by
    rw [div_lt_div_iff₀ p2 p1]
    nlinarith
  have ha := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) a
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) b
  have hc := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) c
  linarith

theorem level_root_unique (D v u1 u2 : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D)
    (hu1 : D ≤ u1) (hu2 : D ≤ u2) (h1 : levelFn D u1 v = 0) (h2 : levelFn D u2 v = 0) : u1 = u2 := by
  rcases lt_trichotomy u1 u2 with h | h | h
  · have := level_strictMono D v u1 u2 hD hv1 hv2 hu1 h
    linarith
  · exact h
  · have := level_strictMono D v u2 u1 hD hv1 hv2 hu2 h
    linarith

end ArithmeticTensor
