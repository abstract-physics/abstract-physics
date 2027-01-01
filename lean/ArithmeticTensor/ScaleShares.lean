import Mathlib

/-!
# Whole numbers on `M` scales, their common share and their differences

`x i` is a whole number at the scale `i` of a closed scale direction of `M` steps. The common share is
the mean `(∑ x) / M`; the reading of the scale `i` relative to the whole is `x i - (∑ x) / M`.

* `unit_reading` — one unit at one scale reads `(M - 1) / M` there and `-1 / M` at the others:
  `1/2, -1/2` for two scales and `2/3, -1/3, -1/3` for three (`two_scales`, `three_scales`).
* `readings_sum_zero` — the readings of one configuration add to zero.
* `reading_multiple` — every reading is a whole multiple of `1 / M`.
* `readings_whole_iff` — the readings are whole numbers exactly when `M` divides the total.
* `unit_product` — the readings of two units compared.
-/

namespace ArithmeticTensor.ScaleShares

open Finset

variable {M : ℕ}

/-- The reading of the scale `i` relative to the common share. -/
def reading (x : Fin M → ℤ) (i : Fin M) : ℚ := x i - (∑ j, (x j : ℚ)) / M

theorem readings_sum_zero (hM : 0 < M) (x : Fin M → ℤ) : ∑ i, reading x i = 0 := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [reading, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem reading_multiple (hM : 0 < M) (x : Fin M → ℤ) (i : Fin M) :
    (M : ℚ) * reading x i = ((M * x i - ∑ j, x j : ℤ) : ℚ) := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [reading]
  push_cast
  field_simp

theorem readings_whole_iff (hM : 0 < M) (x : Fin M → ℤ) (i : Fin M) :
    (∃ n : ℤ, reading x i = n) ↔ (M : ℤ) ∣ ∑ j, x j := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨x i - n, ?_⟩
    have e : (∑ j, (x j : ℚ)) = M * (x i - n) := by
      simp only [reading] at hn
      field_simp at hn
      linarith
    exact_mod_cast e
  · rintro ⟨k, hk⟩
    refine ⟨x i - k, ?_⟩
    have e : (∑ j, (x j : ℚ)) = M * k := by exact_mod_cast hk
    simp only [reading, e]
    push_cast
    field_simp

/-- One unit at the scale `j`. -/
def unit (j : Fin M) : Fin M → ℤ := fun i => if i = j then 1 else 0

theorem unit_reading (hM : 0 < M) (j i : Fin M) :
    reading (unit j) i = if i = j then ((M : ℚ) - 1) / M else -1 / M := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hs : (∑ k, ((unit j k : ℤ) : ℚ)) = 1 := by
    simp [unit, Finset.sum_ite_eq']
  simp only [reading, hs]
  by_cases hij : i = j
  · simp [unit, hij]; field_simp
  · simp [unit, hij]; field_simp

theorem two_scales (j i : Fin 2) :
    reading (unit j) i = if i = j then 1 / 2 else -1 / 2 := by
  rw [unit_reading (by norm_num)]; split_ifs <;> norm_num

theorem three_scales (j i : Fin 3) :
    reading (unit j) i = if i = j then 2 / 3 else -1 / 3 := by
  rw [unit_reading (by norm_num)]; split_ifs <;> norm_num

/-- The readings of two units compared: `u_j · u_k = δ_jk - 1 / M`. -/
theorem unit_product (hM : 0 < M) (j k : Fin M) :
    ∑ i, reading (unit j) i * reading (unit k) i = (if j = k then 1 else 0) - 1 / (M : ℚ) := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hs : ∀ l : Fin M, (∑ m, ((unit l m : ℤ) : ℚ)) = 1 := fun l => by
    simp [unit, Finset.sum_ite_eq']
  simp only [reading, hs]
  have e : ∀ i : Fin M, ((unit j i : ℤ) : ℚ) * (unit k i : ℤ) = if i = j then (if j = k then 1 else 0) else 0 := by
    intro i
    by_cases hij : i = j
    · by_cases hjk : j = k
      · simp [unit, hij, hjk]
      · simp [unit, hij, hjk]
    · simp [unit, hij]
  calc ∑ i, (((unit j i : ℤ) : ℚ) - 1 / M) * (((unit k i : ℤ) : ℚ) - 1 / M)
      = ∑ i, (((unit j i : ℤ) : ℚ) * (unit k i : ℤ)) - (1 / M) * ∑ i, ((unit j i : ℤ) : ℚ)
          - (1 / M) * ∑ i, ((unit k i : ℤ) : ℚ) + ∑ _i : Fin M, (1 / (M : ℚ)) * (1 / M) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = (if j = k then 1 else 0) - 1 / (M : ℚ) := by
        rw [hs, hs]
        simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

/-- The readings of two configurations against their means, compared: only the totals enter besides the
integers themselves. -/
theorem contrast_pairing (hM : 0 < M) (x y : Fin M → ℤ) :
    ∑ i, reading x i * reading y i
      = ∑ i, (x i : ℚ) * y i - (∑ i, (x i : ℚ)) * (∑ i, (y i : ℚ)) / M := by
  have h : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  set p := ∑ i, (x i : ℚ) with hp
  set q := ∑ i, (y i : ℚ) with hq
  have e : ∀ i, reading x i * reading y i
      = (x i : ℚ) * y i - q / M * x i - p / M * y i + p / M * (q / M) := fun i => by
    simp only [reading, ← hp, ← hq]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← hp, ← hq]
  field_simp
  ring

end ArithmeticTensor.ScaleShares
