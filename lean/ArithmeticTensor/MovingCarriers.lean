/-
Copyright (c) 2026 Zhoumin Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Moving carriers with the collective coupling: two sublattices and three

Carriers that move with a step amplitude `t` between neighbouring places and are coupled through the
softest mode of the structure of the spin kind: `H = T - (lam / n) W`, `W = |∑ θ_i S_i|²`, `n`
places.
The algebraic steps used in ATG.09.C06:

* `linearize_square`, `linearize_square_eq`, `linearize_sum` — the square of a collective quantity
  lies
  below every linear form of the auxiliary field, with equality at the field `a / n` (step of
  MC.T1).
* `fluctuation_le` — the fluctuation is bounded by the geometric mean of the response and the
  double-commutator sum (step of MC.T2).
* `rest_collinear`, `rest_spiral` — at rest the auxiliary-field minimum is `-lam ρ²/4` for the
  collinear
  field and `-lam ρ²/8` for the spiral one.
* `levels_in_pairs`, `two_places_even` — two sublattices: if an invertible map commutes with the
  motion
  and reverses the field, the levels of the two spin states coincide.
* `triangle_det`, `triangle_odd_part`, `triangle_no_common_level` — three places: the levels of
  the two
  spin states differ by the cubic term `4 h³`, and no level is common.
* `trace_cube_odd`, `cube_third_turn`, `cube_sum_three`, `cube_sum_two` — the cubic invariant of
  the field:
  it is `∑ cos³ φ_i`, which is `n/4` for thirds of a turn and `0` for half turns.
* `tangent_bound` — two sublattices: the gain of a level `sqrt (e² + x)` is at most `x / (2 e)`
  (no order while `lam X ≤ 1`).
* `low_density_bound`, `low_density_attained`, `low_density_threshold` — three sublattices at low
  density:
  the state with all spins parallel appears exactly when `lam ρ > 16 B / 9`, `B` the distance of the
  levels at the centre and at the corner (`B = 9 t` on the triangular lattice: `lam ρ > 16 t`).
* `pair_filling`, `single_filling` — second differences of the sum of the lowest levels.
* `rest_parity_as_spin`, `pinned_spin_parity` — the parity term at rest is the level `S(S+1)` of a
  rotor with `S = 1/2`; a total spin fixed at zero is on the grid of the admitted spins exactly for
  even numbers.
-/

namespace ArithmeticTensor.MovingCarriers

open Matrix

/-! ### The auxiliary field -/

/-- `-(a²)/n ≤ -2 m a + n m²` for every field `m`. -/
theorem linearize_square (a m n : ℝ) (hn : 0 < n) : -(a ^ 2) / n ≤ -2 * m * a + n * m ^ 2 := by
  rw [div_le_iff₀ hn]
  nlinarith [sq_nonneg (a - n * m)]

theorem linearize_square_eq (a n : ℝ) (hn : 0 < n) :
    -(a ^ 2) / n = -2 * (a / n) * a + n * (a / n) ^ 2 := by
  field_simp; ring

/-- Several components. -/
theorem linearize_sum {ι : Type*} (s : Finset ι) (a m : ι → ℝ) (n : ℝ) (hn : 0 < n) :
    -(∑ i ∈ s, a i ^ 2) / n ≤ ∑ i ∈ s, (-2 * m i * a i + n * m i ^ 2) := by
  have : -(∑ i ∈ s, a i ^ 2) / n = ∑ i ∈ s, -(a i ^ 2) / n := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_div _ _).symm
  rw [this]
  exact Finset.sum_le_sum fun i _ => linearize_square (a i) (m i) n hn

/-- With weights `p k ≥ 0` (squares of matrix elements) and gaps `ω k > 0`: the fluctuation `∑ p`
is at
most the geometric mean of the response `∑ p/ω` and of the double-commutator sum `∑ p ω`. -/
theorem fluctuation_le {ι : Type*} (s : Finset ι) (p ω : ι → ℝ) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hω : ∀ k ∈ s, 0 < ω k) :
    (∑ k ∈ s, p k) ^ 2 ≤ (∑ k ∈ s, p k / ω k) * (∑ k ∈ s, p k * ω k) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => Real.sqrt (p k / ω k))
    (fun k => Real.sqrt (p k * ω k))
  have e1 : ∑ k ∈ s, Real.sqrt (p k / ω k) * Real.sqrt (p k * ω k) = ∑ k ∈ s, p k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Real.sqrt_mul (div_nonneg (hp k hk) (hω k hk).le)]
    have : p k / ω k * (p k * ω k) = p k ^ 2 := by
      have := (hω k hk).ne'
      field_simp
    rw [this, Real.sqrt_sq (hp k hk)]
  have e2 : ∑ k ∈ s, Real.sqrt (p k / ω k) ^ 2 = ∑ k ∈ s, p k / ω k :=
    Finset.sum_congr rfl fun k hk => Real.sq_sqrt (div_nonneg (hp k hk) (hω k hk).le)
  have e3 : ∑ k ∈ s, Real.sqrt (p k * ω k) ^ 2 = ∑ k ∈ s, p k * ω k :=
    Finset.sum_congr rfl fun k hk => Real.sq_sqrt (mul_nonneg (hp k hk) (hω k hk).le)
  rw [e1, e2, e3] at h
  exact h

/-- At rest, collinear field: every carrier gains `D`; the minimum over `D` is `-lam ρ²/4`. -/
theorem rest_collinear (lam ρ D : ℝ) (hl : 0 < lam) :
    -(lam * ρ ^ 2 / 4) ≤ D ^ 2 / lam - ρ * D ∧
      (lam * ρ / 2) ^ 2 / lam - ρ * (lam * ρ / 2) = -(lam * ρ ^ 2 / 4) := by
  refine ⟨?_, by field_simp; ring⟩
  have : D ^ 2 / lam - ρ * D + lam * ρ ^ 2 / 4 = (D - lam * ρ / 2) ^ 2 / lam := by field_simp; ring
  have h2 : 0 ≤ (D - lam * ρ / 2) ^ 2 / lam := div_nonneg (sq_nonneg _) hl.le
  linarith

/-- At rest, spiral field: the minimum is `-lam ρ²/8`, half of the collinear one. -/
theorem rest_spiral (lam ρ D : ℝ) (hl : 0 < lam) :
    -(lam * ρ ^ 2 / 8) ≤ 2 * D ^ 2 / lam - ρ * D ∧
      2 * (lam * ρ / 4) ^ 2 / lam - ρ * (lam * ρ / 4) = -(lam * ρ ^ 2 / 8) := by
  refine ⟨?_, by field_simp; ring⟩
  have : 2 * D ^ 2 / lam - ρ * D + lam * ρ ^ 2 / 8 = 2 * (D - lam * ρ / 4) ^ 2 / lam := by
    field_simp; ring
  have h2 : 0 ≤ 2 * (D - lam * ρ / 4) ^ 2 / lam := div_nonneg (by positivity) hl.le
  linarith

/-! ### The levels of the two spin states -/

/-- Two sublattices. `T` the motion, `V` the field (opposite for the two spin states), `P` an
invertible
map (the exchange of the sublattices) that commutes with `T` and reverses `V`. Then `T + V` and `T
- V`
have the same characteristic determinant: every level occurs for both spin states. -/
theorem levels_in_pairs {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (T V : Matrix m m R) (P : (Matrix m m R)ˣ) (hT : (P : Matrix m m R) * T = T * P)
    (hV : (P : Matrix m m R) * V = -(V * P)) (x : R) :
    det (x • (1 : Matrix m m R) - (T + V)) = det (x • (1 : Matrix m m R) - (T - V)) := by
  have h : (P : Matrix m m R) * (x • (1 : Matrix m m R) - (T + V)) * (↑P⁻¹ : Matrix m m R)
      = x • (1 : Matrix m m R) - (T - V) := by
    have e : (P : Matrix m m R) * (x • (1 : Matrix m m R) - (T + V))
        = (x • (1 : Matrix m m R) - (T - V)) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.sub_mul, hT, hV]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← h, Matrix.det_units_conj]

/-- Two places with the step `s` and the fields `h`, `-h`: the determinant is even in `h`. -/
theorem two_places_even {R : Type*} [CommRing R] (h s x : R) :
    det !![h - x, s; s, -h - x] = det !![-h - x, s; s, h - x] := by
  simp only [det_fin_two_of]; ring

/-- Three places with the step `s` between each two and the fields `2h, -h, -h` (the pattern
`1, -1/2, -1/2` of the thirds of a turn). -/
def triangle {R : Type*} [CommRing R] (h s x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![2 * h - x, s, s; s, -h - x, s; s, s, -h - x]

theorem triangle_det {R : Type*} [CommRing R] (h s x : R) :
    det (triangle h s x) = 2 * h ^ 3 + 3 * h ^ 2 * x - x ^ 3 + 2 * s ^ 3 + 3 * s ^ 2 * x := by
  simp [triangle, Matrix.det_fin_three]; ring

/-- The two spin states differ by the cubic term. -/
theorem triangle_odd_part {R : Type*} [CommRing R] (h s x : R) :
    det (triangle h s x) - det (triangle (-h) s x) = 4 * h ^ 3 := by
  rw [triangle_det, triangle_det]; ring

/-- On three places no level is common to the two spin states, for every nonzero field. -/
theorem triangle_no_common_level (h s x : ℝ) (hh : h ≠ 0) :
    ¬(det (triangle h s x) = 0 ∧ det (triangle (-h) s x) = 0) := by
  rintro ⟨h1, h2⟩
  have h3 := triangle_odd_part h s x
  rw [h1, h2] at h3
  have : h ^ 3 = 0 := by linarith
  exact hh (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- The sum of the cubes of the levels: its part odd in the field. -/
theorem trace_cube_odd {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (T V : Matrix m m R) :
    trace ((T + V) ^ 3) - trace ((T - V) ^ 3) = 6 * trace (T * T * V) + 2 * trace (V ^ 3) := by
  have e : (T + V) ^ 3 - (T - V) ^ 3
      = 2 • (T * T * V) + 2 • (T * V * T) + 2 • (V * T * T) + 2 • V ^ 3 := by noncomm_ring
  have h1 : trace (T * V * T) = trace (T * T * V) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : trace (V * T * T) = trace (T * T * V) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← trace_sub, e]
  simp only [two_nsmul, trace_add, h1, h2]
  ring

/-- A third of a turn: `cos³ φ = (1 + 3 cos φ)/4` when `cos 3φ = 1`. Summed over places whose `cos
φ`
add up to zero this gives a quarter of the number of places. -/
theorem cube_third_turn (φ : ℝ) (h : Real.cos (3 * φ) = 1) :
    Real.cos φ ^ 3 = (1 + 3 * Real.cos φ) / 4 := by
  rw [Real.cos_three_mul] at h; linarith

theorem cube_sum_three : (1 : ℚ) ^ 3 + (-1 / 2) ^ 3 + (-1 / 2) ^ 3 = 3 / 4 := by norm_num

theorem cube_sum_two : (1 : ℚ) ^ 3 + (-1) ^ 3 = 0 := by norm_num

/-! ### Thresholds -/

/-- Two sublattices: a level `-sqrt (e² + x)` (with `x = D²`) gains at most `x / (2 e)`. -/
theorem tangent_bound (e x : ℝ) (he : 0 < e) (hx : 0 ≤ x) :
    Real.sqrt (e ^ 2 + x) ≤ e + x / (2 * e) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have : (e + x / (2 * e)) ^ 2 = e ^ 2 + x + (x / (2 * e)) ^ 2 := by field_simp; ring
  rw [this]; nlinarith [sq_nonneg (x / (2 * e))]

/-- Three sublattices, low density. The lowest level in the field `D` lies below the level without
field by `sqrt ((B/2 - D/4)² + D²/2) - (B/2 - D/4)`; this is at most `9 D² / (16 B)`. -/
theorem low_density_bound (B D : ℝ) (hB : 0 < B) :
    Real.sqrt ((B / 2 - D / 4) ^ 2 + D ^ 2 / 2) - (B / 2 - D / 4) ≤ 9 * D ^ 2 / (16 * B) := by
  have key : (B / 2 - D / 4 + 9 * D ^ 2 / (16 * B)) ^ 2 - ((B / 2 - D / 4) ^ 2 + D ^ 2 / 2)
      = D ^ 2 * (1 / 4 - 9 * D / (16 * B)) ^ 2 := by field_simp; ring
  have pos : 0 ≤ B / 2 - D / 4 + 9 * D ^ 2 / (16 * B) := by
    have : B / 2 - D / 4 + 9 * D ^ 2 / (16 * B)
        = ((3 * D - 2 * B / 3) ^ 2 + 68 * B ^ 2 / 9) / (16 * B) := by
      field_simp; ring
    rw [this]; positivity
  have : Real.sqrt ((B / 2 - D / 4) ^ 2 + D ^ 2 / 2) ≤ B / 2 - D / 4 + 9 * D ^ 2 / (16 * B) := by
    rw [Real.sqrt_le_iff]
    exact ⟨pos, by
      nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (1 / 4 - 9 * D / (16 * B)))]⟩
  linarith

/-- The bound is attained at `D = 4 B / 9`. -/
theorem low_density_attained (B : ℝ) (hB : 0 < B) :
    Real.sqrt ((B / 2 - (4 * B / 9) / 4) ^ 2 + (4 * B / 9) ^ 2 / 2) - (B / 2 - (4 * B / 9) / 4)
      = 9 * (4 * B / 9) ^ 2 / (16 * B) := by
  have : (B / 2 - (4 * B / 9) / 4) ^ 2 + (4 * B / 9) ^ 2 / 2 = (B / 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp; ring

/-- With `g = lam ρ`: the energy for each carrier, `D²/g` minus the lowering of the level, is
nowhere
negative when `g ≤ 16 B / 9`, and negative at `D = 4 B / 9` when `g > 16 B / 9`. -/
theorem low_density_threshold (B g : ℝ) (hB : 0 < B) (hg : 0 < g) :
    (g ≤ 16 * B / 9 → ∀ D : ℝ,
        0 ≤ D ^ 2 / g - (Real.sqrt ((B / 2 - D / 4) ^ 2 + D ^ 2 / 2) - (B / 2 - D / 4))) ∧
      (16 * B / 9 < g →
        (4 * B / 9) ^ 2 / g
          - (Real.sqrt ((B / 2 - (4 * B / 9) / 4) ^ 2 + (4 * B / 9) ^ 2 / 2)
              - (B / 2 - (4 * B / 9) / 4)) < 0) := by
  constructor
  · intro h D
    have h1 := low_density_bound B D hB
    have h2 : 9 * D ^ 2 / (16 * B) ≤ D ^ 2 / g := by
      rw [div_le_div_iff₀ (by positivity) hg]
      nlinarith [sq_nonneg D,
        mul_nonneg (sq_nonneg D) (by linarith : (0 : ℝ) ≤ 16 * B / 9 - g)]
    linarith
  · intro h
    rw [low_density_attained B hB]
    have : (4 * B / 9) ^ 2 / g < 9 * (4 * B / 9) ^ 2 / (16 * B) := by
      rw [div_lt_div_iff₀ hg (by positivity)]
      have hB2 : 0 < (4 * B / 9) ^ 2 := by positivity
      nlinarith
    linarith

/-! ### Filling of the levels and the parity -/

/-- Levels that occur twice: the second difference of the sum of the lowest levels vanishes at odd
numbers and is the distance of two levels at even numbers. `E k` is the sum of the lowest `k`
pairs. -/
theorem pair_filling (E e : ℕ → ℝ) (h : ∀ k, E (k + 1) = E k + 2 * e k) (k : ℕ) :
    (E k + 2 * e k) + E k - 2 * (E k + e k) = 0 ∧
      (E (k + 1) + e (k + 1)) + (E k + e k) - 2 * E (k + 1) = e (k + 1) - e k := by
  constructor
  · ring
  · rw [h k]; ring

/-- Levels that occur once: the second difference is the distance of two levels at every number. -/
theorem single_filling (E e : ℕ → ℝ) (h : ∀ N, E (N + 1) = E N + e N) (N : ℕ) :
    E (N + 2) + E N - 2 * E (N + 1) = e (N + 1) - e N := by
  rw [h (N + 1), h N]; ring

/-- Two sublattices at rest, `W = 2 Sa (Sa+1) + 2 Sb (Sb+1) - S (S+1)`: the odd number `2k+1` (with
`(k+1)/2`, `k/2`, total `1/2`) lies below the mean of its neighbours (spins `k/2`, `k/2`, `0` and
`(k+1)/2`, `(k+1)/2`, `0`) by `S(S+1)` with `S = 1/2`: the first level of a rotor. -/
theorem rest_parity_as_spin (k : ℚ) :
    let W : ℚ → ℚ → ℚ → ℚ := fun a b s => 2 * a * (a + 1) + 2 * b * (b + 1) - s * (s + 1)
    W ((k + 1) / 2) (k / 2) (1 / 2) - (W (k / 2) (k / 2) 0 + W ((k + 1) / 2) ((k + 1) / 2) 0) / 2
      = -((1 / 2 : ℚ) * (1 / 2 + 1)) := by
  intro W; simp only [W]; ring

/-- The admitted total spins of `N` carriers are `N/2 + k`, `k` an integer. The value zero is
admitted exactly for even `N`; the value `N/2` for every `N`. -/
theorem pinned_spin_parity (N : ℤ) : (∃ k : ℤ, (N : ℚ) / 2 + k = 0) ↔ Even N := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have : (N : ℚ) = -k + -k := by linarith
    exact_mod_cast this
  · rintro ⟨r, hr⟩
    refine ⟨-r, ?_⟩
    rw [hr]; push_cast; ring

end ArithmeticTensor.MovingCarriers
