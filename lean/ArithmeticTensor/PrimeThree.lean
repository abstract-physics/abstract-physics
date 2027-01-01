import Mathlib

/-!
# The prime three in the labels of matter: a first arithmetic statement

Constituents with the charges `2/3` and `-1/3` of the unit (net numbers `a` and `b`, which may be
negative for the opposite kinds).

* `whole_charge_iff` — the total charge is a whole number exactly when the net number of constituents
  is a multiple of three: the common label of the free bodies is three.
* `six_is_first_with_both` — the least positive label divisible by two and by three is six.
* `sixths` — charges that are multiples of `1/2` and of `1/3` of a unit generate the multiples of `1/6`.
-/

namespace ArithmeticTensor.PrimeThree

theorem whole_charge_iff (a b : ℤ) : (3 : ℤ) ∣ 2 * a - b ↔ (3 : ℤ) ∣ a + b := by
  constructor <;> intro h <;> omega

/-- The total charge in units: `(2a - b) / 3` is an integer exactly when three divides `a + b`. -/
theorem whole_charge_rat (a b : ℤ) :
    (∃ n : ℤ, (2 * a - b : ℚ) / 3 = n) ↔ (3 : ℤ) ∣ a + b := by
  rw [← whole_charge_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (2 * a - b : ℚ) = 3 * n := by field_simp at hn; linarith
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (2 * a - b : ℚ) = 3 * n := by exact_mod_cast hn
    rw [this]; field_simp

theorem six_is_first_with_both {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (h3 : 3 ∣ n) : 6 ≤ n := by omega

theorem sixths (k : ℤ) : ∃ x y : ℤ, (k : ℚ) / 6 = x / 2 + y / 3 := by
  refine ⟨k, -k, ?_⟩
  push_cast; ring

end ArithmeticTensor.PrimeThree
