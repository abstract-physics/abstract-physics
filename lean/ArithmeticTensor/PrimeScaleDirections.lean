import Mathlib

/-! Primes as independent directions of steps of the scale (PD.T1 to PD.T3):
the sums that give the strength of the order of a prime, and the labels of the lattice of steps. -/

namespace ArithmeticTensor.PrimeScaleDirections

theorem geometric_sum (x : ℝ) (hx : 1 < x) : ∑' i : ℕ, (1 / x ^ 2) ^ i = x ^ 2 / (x ^ 2 - 1) := by
  have h0 : (0:ℝ) ≤ 1 / x ^ 2 := by positivity
  have h1 : 1 / x ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  rw [tsum_geometric_of_lt_one h0 h1]
  have : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hx0 : x ≠ 0 := by linarith
  field_simp

/-- Order of the prime `p` (here `x`), label `m / p ^ s` with `s` odd: the classes `j = s, s + 2, …`
give the amplitude `(p / (p + 1)) / p ^ s`, the share of the converting places times `p ^ (-s)`. -/
theorem amplitude_odd (x : ℝ) (hx : 1 < x) (s : ℕ) :
    (x - 1) / x ^ (s + 1) * ∑' i : ℕ, (1 / x ^ 2) ^ i = x / (x + 1) / x ^ s := by
  rw [geometric_sum x hx]
  have h1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : x + 1 ≠ 0 := by linarith
  have h3 : x ≠ 0 := by linarith
  field_simp
  ring

/-- The same for `s` even and positive: the class `j = s - 1` enters with the sum of the roots of unity,
`-1 / p ^ s`, and the classes `j = s + 1, s + 3, …` follow. -/
theorem amplitude_even (x : ℝ) (hx : 1 < x) (s : ℕ) :
    (x - 1) / x ^ (s + 2) * (∑' i : ℕ, (1 / x ^ 2) ^ i) - 1 / x ^ s = -(x / (x + 1) / x ^ s) := by
  rw [geometric_sum x hx]
  have h1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : x + 1 ≠ 0 := by linarith
  have h3 : x ≠ 0 := by linarith
  field_simp
  ring

/-- The share of the converting places: all places less the classes with an odd exponent. -/
theorem share (x : ℝ) (hx : 1 < x) :
    1 - (x - 1) / x ^ 2 * ∑' i : ℕ, (1 / x ^ 2) ^ i = x / (x + 1) := by
  rw [geometric_sum x hx]
  have h1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : x + 1 ≠ 0 := by linarith
  have h3 : x ≠ 0 := by linarith
  field_simp
  ring

/-- The labels of the lattice of steps under the cubic term: doubling, tripling, and the sum of
the rates `w` and `2 w`, from the rate `w0 * 2 ^ a * 3 ^ b`. -/
theorem doubling_label (β w0 : ℝ) (a b : ℕ) :
    β * (2 * (w0 * 2 ^ a * 3 ^ b)) ^ 3 - 2 * (β * (w0 * 2 ^ a * 3 ^ b) ^ 3)
      = 6 * (β * w0 ^ 3) * 8 ^ a * 27 ^ b := by
  have e8 : (8:ℝ) ^ a = (2 ^ a) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e27 : (27:ℝ) ^ b = (3 ^ b) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e8, e27]; ring

theorem tripling_label (β w0 : ℝ) (a b : ℕ) :
    β * (3 * (w0 * 2 ^ a * 3 ^ b)) ^ 3 - 3 * (β * (w0 * 2 ^ a * 3 ^ b) ^ 3)
      = 24 * (β * w0 ^ 3) * 8 ^ a * 27 ^ b := by
  have e8 : (8:ℝ) ^ a = (2 ^ a) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e27 : (27:ℝ) ^ b = (3 ^ b) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e8, e27]; ring

theorem sum_label (β w : ℝ) : β * (3 * w) ^ 3 - β * (2 * w) ^ 3 - β * w ^ 3 = 18 * (β * w ^ 3) := by
  ring

/-- The mismatch from `w` to `6 w` does not depend on the path, for any law of advance `k`. -/
theorem mismatch_path_independent (k : ℝ → ℝ) (w : ℝ) :
    3 * (k (2 * w) - 2 * k w) + (k (6 * w) - 3 * k (2 * w))
      = 2 * (k (3 * w) - 3 * k w) + (k (6 * w) - 2 * k (3 * w)) := by ring

/-- The steps of the two primes are independent: their powers have no common factor,
and a rate reached by doublings is never one reached by triplings. -/
theorem independent (r s : ℕ) : Nat.Coprime (2 ^ r) (3 ^ s) :=
  Nat.Coprime.pow r s (by norm_num)

theorem never_meet (u v : ℕ) (hu : 0 < u) : 2 ^ u ≠ 3 ^ v := by
  intro h
  have h2 : 2 ∣ 3 ^ v := h ▸ dvd_pow_self 2 (by omega)
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
  omega

/-- The strength `1 / (2 ^ r * 3 ^ s)` is the product of the strengths of the two primes. -/
theorem strength_factorizes (r s : ℕ) :
    (1 : ℝ) / (2 ^ r * 3 ^ s : ℕ) = 1 / 2 ^ r * (1 / 3 ^ s) := by
  push_cast; field_simp

end ArithmeticTensor.PrimeScaleDirections
