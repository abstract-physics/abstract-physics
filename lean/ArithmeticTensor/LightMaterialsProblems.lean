import Mathlib

/-! Key steps of four problems on light in materials. -/

namespace ArithmeticTensor.LightMaterialsProblems

/-- Light with the common label `g` gives a mean field in a material of the order `k`
(an order `m` with `g ∣ m` and `m ≡ 1` modulo `k`) exactly when `g` and `k` have no common factor. -/
theorem mean_field_iff (g k : ℤ) : (∃ m, g ∣ m ∧ k ∣ m - 1) ↔ IsCoprime g k := by
  constructor
  · rintro ⟨m, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨c, -d, by linarith⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a * g, ⟨a, by ring⟩, ⟨-b, by linarith⟩⟩

/-- The same for the other sense. -/
theorem mean_field_other_sense (g k : ℤ) : (∃ m, g ∣ m ∧ k ∣ m + 1) ↔ IsCoprime g k := by
  constructor
  · rintro ⟨m, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨-c, d, by linarith⟩
  · rintro ⟨a, b, h⟩
    exact ⟨-(a * g), ⟨-a, by ring⟩, ⟨b, by linarith⟩⟩

/-- Light of pairs in a material of even order gives no mean field at any order. -/
theorem pairs_even_order (k m : ℤ) (hk : 2 ∣ k) (hm : 2 ∣ m) : ¬ k ∣ m - 1 ∧ ¬ k ∣ m + 1 := by
  constructor <;> intro h <;> have := dvd_trans hk h <;> omega

/-- A pattern of patches of the order `k` whose orientation turns by `c / k` round a centre:
a turn of the whole by `d` changes the orientation at every place by `d * (k - c) / k`. -/
theorem defect_turn (c k φ d : ℝ) (hk : k ≠ 0) :
    c / k * (φ - d) + d - c / k * φ = d * (k - c) / k := by
  field_simp; ring

/-- An invariant of the third degree under a turn of the order `k` (a product of three factors,
each of the label one or minus one, whose total label is a multiple of `k`) exists only for `k = 3`. -/
theorem cubic_invariant_only_three (k d : ℤ) (hk : 2 ≤ k)
    (hd : d = 3 ∨ d = 1 ∨ d = -1 ∨ d = -3) (h : k ∣ d) : k = 3 := by
  rcases hd with rfl | rfl | rfl | rfl
  · have := Int.le_of_dvd (by norm_num) h
    interval_cases k <;> omega
  · have := Int.le_of_dvd (by norm_num) h
    omega
  · have := Int.le_of_dvd (by norm_num) ((Int.dvd_neg).mp h)
    omega
  · have := Int.le_of_dvd (by norm_num) ((Int.dvd_neg).mp h)
    interval_cases k <;> omega

/-- With a term of the third degree the order sets in suddenly: at `a = c ^ 2 / (4 d)` the state
`m = c / (2 d)`, which is not zero, has the value of the state without order. -/
theorem sudden_onset (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    c ^ 2 / (4 * d) * (c / (2 * d)) ^ 2 - c * (c / (2 * d)) ^ 3 + d * (c / (2 * d)) ^ 4 = 0
      ∧ c / (2 * d) ≠ 0 := by
  refine ⟨by field_simp; ring, by positivity⟩

/-- Above that value the state without order is the only lowest one. -/
theorem no_order_above (a c d m : ℝ) (hd : 0 < d) (ha : c ^ 2 / (4 * d) < a) (hm : m ≠ 0) :
    0 < a * m ^ 2 - c * m ^ 3 + d * m ^ 4 := by
  have h4 : c ^ 2 < 4 * a * d := by
    rw [div_lt_iff₀ (by positivity)] at ha; linarith
  have hq : 0 < a - c * m + d * m ^ 2 := by nlinarith [sq_nonneg (2 * d * m - c)]
  have hm2 : 0 < m ^ 2 := by positivity
  have : a * m ^ 2 - c * m ^ 3 + d * m ^ 4 = m ^ 2 * (a - c * m + d * m ^ 2) := by ring
  rw [this]; positivity

/-- Without the term of the third degree nothing competes with the state without order
as long as `a` is not negative: the onset is gradual. -/
theorem gradual_without_cubic (a d m : ℝ) (hd : 0 < d) (ha : 0 ≤ a) : 0 ≤ a * m ^ 2 + d * m ^ 4 := by
  positivity

/-- The norm of a label `a + b τ` of the golden ring is `a ^ 2 + a b - b ^ 2`; it vanishes only
for the label zero, so its size is at least one. -/
theorem golden_norm_ne_zero (a b : ℤ) (h : a ^ 2 + a * b - b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hsq : (2 * a + b) ^ 2 = 5 * b ^ 2 := by linear_combination 4 * h
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hx : (|((2 * a + b : ℤ) : ℝ) / (b : ℝ)|) ^ 2 = 5 := by
      rw [sq_abs, div_pow, div_eq_iff (by positivity)]
      exact_mod_cast hsq
    have hs : Real.sqrt ((5 : ℕ) : ℝ) = |((2 * a + b : ℤ) : ℝ) / (b : ℝ)| := by
      rw [show ((5 : ℕ) : ℝ) = (|((2 * a + b : ℤ) : ℝ) / (b : ℝ)|) ^ 2 by rw [hx]; norm_num]
      exact Real.sqrt_sq (abs_nonneg _)
    have hirr := Nat.prime_five.irrational_sqrt
    apply hirr
    refine ⟨|((2 * a + b : ℤ) : ℚ) / (b : ℚ)|, ?_⟩
    rw [hs]; push_cast; rfl

theorem golden_norm_ge_one (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) : 1 ≤ |a ^ 2 + a * b - b ^ 2| := by
  have : a ^ 2 + a * b - b ^ 2 ≠ 0 := fun h0 => h (golden_norm_ne_zero a b h0)
  exact Int.one_le_abs this

end ArithmeticTensor.LightMaterialsProblems
