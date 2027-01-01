import Mathlib

/-!
# The primes two and three and their combinations: structural statements

The quarter turn `i` (`i² = -1`) and the third of a turn `w` (`w² + w + 1 = 0`).

* `two_from_quarter_turn`, `three_from_third_turn` — `2 = -i (1 + i)²` and `3 = -w² (1 - w)²`: each prime
  is, up to a turn, the square of one element in the ring of its turn.
* `three_whole_in_square`, `two_whole_in_triangle` — in the ring of the other turn the prime does not
  split: `a² + b² = 3` and `a² - a b + b² = 2` have no solutions in whole numbers.
* `two_in_square`, `three_in_triangle` — the sizes that do occur.
* `square_mod_24` — a whole number prime to two and to three has a square that is one modulo `24`.
* `six_classes` — a residue modulo two and one modulo three are one residue modulo six.
* `twelve_turns` — the two turns together return after twelve steps and not before.
-/

namespace ArithmeticTensor.PrimesTwoThree

theorem two_from_quarter_turn {R : Type*} [CommRing R] {i : R} (h : i ^ 2 = -1) :
    (2 : R) = -i * (1 + i) ^ 2 := by linear_combination (i + 2) * h

theorem three_from_third_turn {R : Type*} [CommRing R] {w : R} (h : w ^ 2 + w + 1 = 0) :
    (3 : R) = -w ^ 2 * (1 - w) ^ 2 := by
  linear_combination (w ^ 2 - 3 * w + 3) * h

/-- The third of a turn returns after three steps. -/
theorem third_turn_cube {R : Type*} [CommRing R] {w : R} (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * h

theorem three_whole_in_square : ¬∃ a b : ℤ, a ^ 2 + b ^ 2 = 3 := by
  rintro ⟨a, b, h⟩
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp at h

theorem two_whole_in_triangle : ¬∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = 2 := by
  rintro ⟨a, b, h⟩
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * b - a)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * a - b)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp at h

theorem two_in_square : (1 : ℤ) ^ 2 + 1 ^ 2 = 2 := by norm_num

theorem three_in_triangle : (2 : ℤ) ^ 2 - 2 * 1 + 1 ^ 2 = 3 := by norm_num

theorem square_mod_24 {n : ℤ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) : n ^ 2 % 24 = 1 := by
  have h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨
      n % 24 = 19 ∨ n % 24 = 23 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]

theorem six_classes {l m : ℕ} (hl : l < 6) (hm : m < 6) (h2 : l % 2 = m % 2) (h3 : l % 3 = m % 3) :
    l = m := by omega

/-- A turn by a quarter and a turn by a third: the least common return. -/
theorem twelve_turns : Nat.lcm 4 3 = 12 ∧ Nat.lcm 4 6 = 12 ∧ Nat.lcm 2 3 = 6 := by decide

end ArithmeticTensor.PrimesTwoThree
