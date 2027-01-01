import Mathlib

/-!
# Shells, and the conversion of light into charges

* `cost_split` — the cost of a shell is that of the equal division plus that of the differences.
* `whole_channels` — if the readings of the channels are whole numbers the cost is at least the number
  itself, whatever the number of channels: the dependence on the distance is lost.
* `equal_division_least` — the least cost of a shell of `M` channels is `N² / M`.
* `pair_from_light` — total charge zero and even kind: parts of the odd kind come in an even number.
* `net_number_six` — from light, the net number of constituents with charges in thirds is a multiple of
  six; `net_number_six_with_units` — with carriers of a whole unit present: the net number of the
  thirds is a multiple of three, and together with the net number of the units it is even.
* `net_number_general` — the rule with carriers of a whole unit and with neutral parts of the odd kind.
* `free_order_counts_nothing` — an order without source contributes zero to the count of every block.
-/

namespace ArithmeticTensor.Conversion

open Finset

theorem cost_split {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) :
    ∑ i, x i ^ 2 = (∑ i, x i) ^ 2 / M + ∑ i, (x i - (∑ j, x j) / M) ^ 2 := by
  have h : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set s := ∑ j, x j with hs
  have e : ∑ i, (x i - s / M) ^ 2 = ∑ i, x i ^ 2 - 2 * (s / M) * s + M * (s / M) ^ 2 := by
    have : ∀ i, (x i - s / M) ^ 2 = x i ^ 2 - 2 * (s / M) * x i + (s / M) ^ 2 := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hs]
  rw [e]; field_simp; ring

theorem equal_division_least {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) :
    (∑ i, x i) ^ 2 / M ≤ ∑ i, x i ^ 2 := by
  rw [cost_split hM x]
  have : 0 ≤ ∑ i, (x i - (∑ j, x j) / M) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem whole_channels {M : ℕ} (x : Fin M → ℤ) : |∑ i, x i| ≤ ∑ i, x i ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · have h1 : 1 ≤ |x i| := Int.one_le_abs h
    nlinarith [sq_abs (x i), abs_nonneg (x i)]

/-- `k` parts of the odd kind have together the sign `(-1)^k` under a full turn of the scale. If they
come from light, which is unchanged, `k` is even. -/
theorem pair_from_light {k : ℕ} (h : (-1 : ℤ) ^ k = 1) : Even k := by
  rcases Nat.even_or_odd k with h1 | h1
  · exact h1
  · rw [h1.neg_one_pow] at h; norm_num at h

/-- Net numbers `a` of the charge `2/3` and `b` of the charge `-1/3`. The total charge is zero and the
number of parts, which has the parity of `a + b`, is even. -/
theorem net_number_six {a b : ℤ} (hQ : 2 * a - b = 0) (hp : Even (a + b)) : (6 : ℤ) ∣ a + b := by
  obtain ⟨m, hm⟩ := hp; omega

theorem net_number_six_with_units {a b c : ℤ} (hQ : 2 * a - b - 3 * c = 0) (hp : Even (a + b + c)) :
    (3 : ℤ) ∣ a + b ∧ Even a := by
  obtain ⟨m, hm⟩ := hp
  refine ⟨by omega, ?_⟩
  exact ⟨m - (a - c) + 0, by omega⟩

/-- A block in which the source is zero at every point has the count zero. -/
theorem free_order_counts_nothing {B : Type*} (s : Finset B) (ρ : B → ℤ) (h : ∀ x ∈ s, ρ x = 0) :
    ∑ x ∈ s, ρ x = 0 ∧ (∑ x ∈ s, ρ x) ^ 2 = 0 := by
  have := sum_eq_zero h
  exact ⟨this, by rw [this]; norm_num⟩

/-- The general rule. `a`, `b`, `c` are the net numbers of the charges `2/3`, `-1/3` and `-1`, and `m` is the
number of parts of the odd kind without charge. -/
theorem net_number_general {a b c m : ℤ} (hQ : 2 * a - b - 3 * c = 0) (hp : Even (a + b + c + m)) :
    (6 : ℤ) ∣ a + b - 3 * (c + m) ∧ (2 : ℤ) ∣ a - m := by
  obtain ⟨k, hk⟩ := hp; omega

end ArithmeticTensor.Conversion
