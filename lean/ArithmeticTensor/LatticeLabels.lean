import Mathlib

/-!
# The structural label on a lattice of two sublattices and on one of three

Carriers at rest, coupled through the softest mode of the structure of the spin kind, with the
odd matching on every link.

* `closed_path_half_turn`, `triangle_not_half_turn`, `square_not_third_turn` — a turn carried by every
  link is consistent round a closed path of `L` links exactly when its `L`-th power is one.
* `no_signs_on_triangle`, `signs_on_square` — two-valued signs with the product `-1` on every link exist
  on a path of four links and not on one of three.
* `soft_mode_three` — the collective number of three sublattices.
* `square_second_even`, `square_second_odd` — on two sublattices the number of carriers enters with its
  parity: the second difference alternates.
* `triangle_second` — on three sublattices, below one third, it does not: no parity term.
* `one_above_two`, `one_above_three` — there all carriers sit on one sublattice with parallel spins.
* `two_of_three_second_even`, `two_of_three_second_odd` — the structure with two equally occupied
  sublattices has a parity term, with a narrower window.
* `one_sublattice_bound` — the largest collective number on three sublattices, in general.
* `above_two_thirds_even`, `above_two_thirds_odd` — with two sublattices full the parity counts again.
* `window_square`, `window_two_of_three`, `no_window_below_third` — the windows for the structural label two.
-/

namespace ArithmeticTensor.LatticeLabels

/-! ### Consistency of a turn carried by the links -/

theorem closed_path_half_turn : (-1 : ℤ) ^ 4 = 1 ∧ (-1 : ℤ) ^ 6 = 1 := by norm_num

theorem triangle_not_half_turn : (-1 : ℤ) ^ 3 ≠ 1 := by norm_num

/-- A third of a turn is consistent round three links, and round four only if it is no turn at all. -/
theorem square_not_third_turn {R : Type*} [CommRing R] {w : R} (h : w ^ 2 + w + 1 = 0)
    (h3 : (3 : R) ≠ 0) : w ^ 3 = 1 ∧ w ^ 4 ≠ 1 := by
  have h1 : w ^ 3 = 1 := by linear_combination (w - 1) * h
  refine ⟨h1, fun h4 => h3 ?_⟩
  have hw : w = 1 := by
    have : w ^ 4 = w := by rw [pow_succ, h1, one_mul]
    rw [this] at h4; exact h4
  rw [hw] at h; linear_combination h

theorem no_signs_on_triangle :
    ¬∃ a b c : ℤ, a * b = -1 ∧ b * c = -1 ∧ a * c = -1 := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have : (a * b * c) ^ 2 = -1 := by
    have : (a * b * c) ^ 2 = (a * b) * (b * c) * (a * c) := by ring
    rw [this, h1, h2, h3]; norm_num
  nlinarith [sq_nonneg (a * b * c)]

theorem signs_on_square : ∃ a b c d : ℤ, a * b = -1 ∧ b * c = -1 ∧ c * d = -1 ∧ d * a = -1 :=
  ⟨1, -1, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### The collective numbers -/

/-- Three sublattices, with the thirds of a turn `1, w, w²`: real part `a - b/2 - c/2`, imaginary part
`(√3/2)(b - c)`. -/
theorem soft_mode_three (a b c : ℝ) :
    (a - b / 2 - c / 2) ^ 2 + 3 / 4 * (b - c) ^ 2
      = 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2) - 1 / 2 * (a + b + c) ^ 2 := by ring

/-- Two sublattices: `N (N + 4) / 4` for even `N = 2k`, less `1/2` for odd `N = 2k + 1`. -/
def sqE (k : ℚ) : ℚ := 2 * k * (2 * k + 4) / 4

def sqO (k : ℚ) : ℚ := (2 * k + 1) * (2 * k + 5) / 4 - 1 / 2

theorem square_second_even (k : ℚ) : sqO k + sqO (k - 1) - 2 * sqE k = -1 / 2 := by
  simp only [sqE, sqO]; ring

theorem square_second_odd (k : ℚ) : sqE (k + 1) + sqE k - 2 * sqO k = 3 / 2 := by
  simp only [sqE, sqO]; ring

/-- One sublattice of three, parallel spins: `N (N + 2) / 4`. -/
def tri (N : ℚ) : ℚ := N * (N + 2) / 4

theorem triangle_second (N : ℚ) : tri (N + 1) + tri (N - 1) - 2 * tri N = 1 / 2 := by
  simp only [tri]; ring

/-- Two sublattices of three, equally occupied, total spin zero: `3 N² / 16 + 3 N / 4`. -/
theorem one_above_two {N : ℚ} (hN : 4 ≤ N) : 3 * N ^ 2 / 16 + 3 * N / 4 ≤ tri N := by
  simp only [tri]; nlinarith

/-- Three sublattices equally occupied, total spin zero: `N² / 8 + 3 N / 4`. -/
theorem one_above_three {N : ℚ} (hN : 2 ≤ N) : N ^ 2 / 8 + 3 * N / 4 ≤ tri N := by
  simp only [tri]; nlinarith

/-- Two of three sublattices: `N = 2m` carriers, `m` on each, total spin zero; `N = 2m + 1`, total spin
one half. -/
def twoE (m : ℚ) : ℚ := 3 * m * (m + 2) / 4

def twoO (m : ℚ) : ℚ := 3 / 4 * (m ^ 2 + 3 * m + 1)

theorem two_of_three_second_even (m : ℚ) : twoO m + twoO (m - 1) - 2 * twoE m = 0 := by
  simp only [twoE, twoO]; ring

theorem two_of_three_second_odd (m : ℚ) : twoE (m + 1) + twoE m - 2 * twoO m = 3 / 4 := by
  simp only [twoE, twoO]; ring

/-! ### The windows for the structural label two

With the energy `-c W + u N² / 2` the second difference of the energy is `u - c ×` (second difference of
`W`). An even number is stable when it is positive, an odd one is not when it is not positive. -/

theorem window_square {c u : ℚ} (hc : 0 < c) :
    (0 < u - c * (-1 / 2) ∧ u - c * (3 / 2) ≤ 0) ↔ (-c / 2 < u ∧ u ≤ 3 * c / 2) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem window_two_of_three {c u : ℚ} (hc : 0 < c) :
    (0 < u - c * 0 ∧ u - c * (3 / 4) ≤ 0) ↔ (0 < u ∧ u ≤ 3 * c / 4) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Below one third the second difference is the same for even and odd numbers: either all numbers are
stable or none; the structural label is not two. -/
theorem no_window_below_third {c u : ℚ} : ¬(0 < u - c * (1 / 2) ∧ u - c * (1 / 2) ≤ 0) := by
  rintro ⟨h1, h2⟩; linarith

/-! ### The largest collective number on three sublattices, in general -/

/-- `x ≥ y, z` are the spins of the three sublattices, `J` the total spin. For a sum above two the collective
number is at most that of one sublattice with all carriers. -/
theorem one_sublattice_bound {x y z J s : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hxy : y ≤ x) (hxz : z ≤ x)
    (hs : x + y + z = s) (h2 : 2 < s) (hJ : 0 ≤ J) (hJ1 : x - y - z ≤ J) :
    3 / 2 * (x ^ 2 + y ^ 2 + z ^ 2 + s) - 1 / 2 * (J * (J + 1)) ≤ s ^ 2 + s := by
  subst hs
  rcases le_total (y + z) x with h | h
  · have h3 : (x - y - z) * (x - y - z + 1) ≤ J * (J + 1) := by nlinarith
    nlinarith [mul_nonneg hy hz, mul_nonneg (add_nonneg hy hz) (by linarith : 0 ≤ x + y + z - 2),
      mul_nonneg (add_nonneg hy hz) (by linarith : 0 ≤ x - (y + z))]
  · nlinarith [mul_nonneg hJ hJ, mul_nonneg hy (sub_nonneg.mpr hxy), mul_nonneg hz (sub_nonneg.mpr hxz),
      mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr h), mul_nonneg hy hz]

/-- Two sublattices full and `n` carriers on the third: `3 n (n + 2) / 8`, less `3 / 8` for odd `n`. -/
def thirdE (k : ℚ) : ℚ := 3 / 8 * (2 * k * (2 * k + 2))

def thirdO (k : ℚ) : ℚ := 3 / 8 * ((2 * k + 1) * (2 * k + 3)) - 3 / 8

theorem above_two_thirds_even (k : ℚ) : thirdO k + thirdO (k - 1) - 2 * thirdE k = 0 := by
  simp only [thirdE, thirdO]; ring

theorem above_two_thirds_odd (k : ℚ) : thirdE (k + 1) + thirdE k - 2 * thirdO k = 3 / 2 := by
  simp only [thirdE, thirdO]; ring

/-- Two sublattices, even numbers: stability in steps of two needs `u > c / 2`. -/
theorem square_steps_of_two (k : ℚ) : sqE (k + 1) + sqE (k - 1) - 2 * sqE k = 2 := by
  simp only [sqE]; ring

end ArithmeticTensor.LatticeLabels
