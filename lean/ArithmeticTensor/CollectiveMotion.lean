/-
Copyright (c) 2026 Zhoumin Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Moving carriers with a collective coupling on two and on three sublattices

Statements on carriers in motion (ATG.09.C06), verified here. `g` is the coupling times
the number of places, `n` the density, `λ = g n`, `t` the amplitude of a step.

* `field_form` — the square of a collective quantity as a least value over a field.
* `folded_sum`, `folded_bound` — the three energies of an orbit on the triangular lattice add to zero, and
  each is at most `3 t`.
* `square_threshold` — dilute limit, two sublattices: order exactly above `λ = 8 t`.
* `triangle_threshold`, `triangle_at_threshold`, `triangle_local` — three sublattices: order exactly above
  `16 t`, where the contrast jumps to that of `r = 2`; the state without order loses its local stability only
  at `18 t`: the order begins suddenly.
* `one_against_two` — three fields that add to zero: the cost for a given largest field is least when the
  other two are equal and opposite to its half.
* `midpoint_three` — the energy of the two shifts in an orbit of three.
* `square_excess`, `square_excess_general`, `triangle_squares`, `triangle_excess_nonneg`, `large_pair` — the
  real identities and inequalities used in the comparison of all states at the thresholds; their
  application to spinors, the cases of equality and the jump are by hand in the paper.
* `quartic_form_threshold` — the form of the fourth degree gives another threshold.
* `parity_estimator` — a difference of five neighbours that annihilates cubic polynomials and reads a term
  that is present for odd numbers only.

The statements `folded_sum`, `folded_bound`, `one_against_two`, `midpoint_three` and `parity_estimator` are not
cited by a statement of the paper.
-/

namespace ArithmeticTensor.CollectiveMotion

open Real

/-- `-g z² ≤ h² / (4 g) - h z` for every field `h`, with equality at `h = 2 g z`. -/
theorem field_form {g : ℝ} (hg : 0 < g) (z h : ℝ) :
    -(g * z ^ 2) ≤ h ^ 2 / (4 * g) - h * z ∧ (2 * g * z) ^ 2 / (4 * g) - 2 * g * z * z = -(g * z ^ 2) := by
  constructor
  · have : h ^ 2 / (4 * g) - h * z + g * z ^ 2 = (h - 2 * g * z) ^ 2 / (4 * g) := by field_simp; ring
    have h2 : 0 ≤ (h - 2 * g * z) ^ 2 / (4 * g) := by positivity
    linarith
  · field_simp; ring

theorem cos_thirds (x : ℝ) : cos x + cos (x + 2 * π / 3) + cos (x - 2 * π / 3) = 0 := by
  have h : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
  rw [cos_add, cos_sub, h]; ring

/-- The energy of a step on the triangular lattice for the wave numbers `a`, `b`. -/
noncomputable def ε (t a b : ℝ) : ℝ := -(2 * t) * (cos a + cos b + cos (a - b))

/-- The orbit of the shift `(2π/3, -2π/3)`. -/
theorem folded_sum (t a b : ℝ) :
    ε t a b + ε t (a + 2 * π / 3) (b - 2 * π / 3) + ε t (a - 2 * π / 3) (b + 2 * π / 3) = 0 := by
  have h1 := cos_thirds a
  have h2 := cos_thirds b
  have h3 := cos_thirds (a - b)
  have e1 : cos (a + 2 * π / 3 - (b - 2 * π / 3)) = cos (a - b - 2 * π / 3) := by
    rw [← cos_sub_two_pi]; congr 1; ring
  have e2 : cos (a - 2 * π / 3 - (b + 2 * π / 3)) = cos (a - b + 2 * π / 3) := by
    rw [← cos_add_two_pi]; congr 1; ring
  simp only [ε, e1, e2]
  linear_combination (-(2 * t)) * (h1 + h2 + h3)

theorem folded_bound {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : ε t a b ≤ 3 * t := by
  have h : 0 ≤ (1 + cos a + cos b) ^ 2 + (sin a + sin b) ^ 2 := by positivity
  have h2 : (1 + cos a + cos b) ^ 2 + (sin a + sin b) ^ 2 = 3 + 2 * (cos a + cos b + cos (a - b)) := by
    rw [cos_sub]; nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  simp only [ε]; nlinarith

/-- Two sublattices, dilute limit: `D² / λ - √(16 t² + D²)`. -/
theorem square_threshold {t lam : ℝ} (ht : 0 < t) (hl : 0 < lam) :
    (∀ D : ℝ, -(4 * t) ≤ D ^ 2 / lam - √(16 * t ^ 2 + D ^ 2)) ↔ lam ≤ 8 * t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hp : 0 < lam ^ 2 / 4 - 16 * t ^ 2 := by nlinarith
    have h1 := h (√(lam ^ 2 / 4 - 16 * t ^ 2))
    rw [sq_sqrt hp.le, show 16 * t ^ 2 + (lam ^ 2 / 4 - 16 * t ^ 2) = (lam / 2) ^ 2 by ring,
      sqrt_sq (by positivity)] at h1
    have h2 : (lam ^ 2 / 4 - 16 * t ^ 2) / lam - lam / 2 + 4 * t = -((lam - 8 * t) ^ 2 / (4 * lam)) := by
      field_simp; ring
    have h3 : 0 < (lam - 8 * t) ^ 2 / (4 * lam) := by
      have : lam - 8 * t ≠ 0 := by linarith
      positivity
    linarith
  · intro h D
    have h1 : √(16 * t ^ 2 + D ^ 2) ≤ D ^ 2 / lam + 4 * t := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have h2 : D ^ 2 ≤ 8 * t * (D ^ 2 / lam) := by
        rw [mul_div_assoc', le_div_iff₀ hl]; nlinarith [sq_nonneg D]
      nlinarith [sq_nonneg (D ^ 2 / lam)]
    linarith

/-- Three sublattices, dilute limit: the energy of the amplitudes `(r, 1, 1)`, less that of `r = 1`. -/
noncomputable def gain (t lam r : ℝ) : ℝ :=
  6 * t * (r - 1) ^ 2 / (r ^ 2 + 2) - lam / 4 * ((r ^ 2 - 1) / (r ^ 2 + 2)) ^ 2

theorem gain_eq (t lam r : ℝ) :
    gain t lam r = (r - 1) ^ 2 / (4 * (r ^ 2 + 2) ^ 2) * (24 * t * (r ^ 2 + 2) - lam * (r + 1) ^ 2) := by
  have : r ^ 2 + 2 ≠ 0 := by positivity
  simp only [gain]; field_simp; ring

theorem triangle_threshold {t lam : ℝ} (ht : 0 < t) (hl : 0 ≤ lam) :
    (∀ r : ℝ, 0 ≤ gain t lam r) ↔ lam ≤ 16 * t := by
  constructor
  · intro h
    have h2 := h 2
    rw [gain_eq] at h2
    norm_num at h2
    linarith
  · intro h r
    rw [gain_eq]
    refine mul_nonneg (by positivity) ?_
    have h1 : lam * (r + 1) ^ 2 ≤ 16 * t * (r + 1) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    nlinarith [mul_nonneg ht.le (sq_nonneg (r - 2))]

/-- At the threshold exactly the states `r = 1` and `r = 2` have the least energy. -/
theorem triangle_at_threshold {t : ℝ} (ht : 0 < t) (r : ℝ) : gain t (16 * t) r = 0 ↔ r = 1 ∨ r = 2 := by
  rw [gain_eq]
  have e : 24 * t * (r ^ 2 + 2) - 16 * t * (r + 1) ^ 2 = 8 * t * (r - 2) ^ 2 := by ring
  have hp : (0 : ℝ) < 4 * (r ^ 2 + 2) ^ 2 := by positivity
  rw [e, div_mul_eq_mul_div, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h | h
      · left; have := pow_eq_zero_iff (two_ne_zero) |>.mp h; linarith
      · right
        have h3 : (r - 2) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h (by positivity)
          · exact h
        have := pow_eq_zero_iff (two_ne_zero) |>.mp h3; linarith
    · exact absurd h hp.ne'
  · rintro (rfl | rfl) <;> left <;> ring

/-- Between `16 t` and `18 t` the state without order is still a local minimum. -/
theorem triangle_local {t lam : ℝ} (ht : 0 < t) (h : lam < 18 * t) :
    ∃ δ > 0, ∀ r : ℝ, |r - 1| < δ → 0 ≤ gain t lam r := by
  have hc : ContinuousAt (fun r : ℝ => 24 * t * (r ^ 2 + 2) - lam * (r + 1) ^ 2) 1 := by fun_prop
  have h0 : (0 : ℝ) < 24 * t * ((1 : ℝ) ^ 2 + 2) - lam * (1 + 1) ^ 2 := by nlinarith
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds h0))
  refine ⟨δ, hδ, fun r hr => ?_⟩
  rw [gain_eq]
  exact mul_nonneg (by positivity) (hb (by rwa [Real.dist_eq])).le

/-- Three vectors that add to zero. -/
theorem one_against_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v w : V}
    (h : u + v + w = 0) : ‖u‖ ^ 2 / 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 ∧ (‖u‖ ^ 2 / 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 → v = w) := by
  have hu : u = -(v + w) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h
  have h1 := parallelogram_law_with_norm ℝ v w
  have h2 : ‖u‖ = ‖v + w‖ := by rw [hu, norm_neg]
  constructor
  · rw [h2]; nlinarith [sq_nonneg ‖v - w‖]
  · intro h3
    rw [h2] at h3
    have : ‖v - w‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this))

/-- The two shifts of a carrier with the energy `e₀` in an orbit of three cost together `-3 e₀`. -/
theorem midpoint_three {e₀ e₁ e₂ g V : ℝ} (h : e₀ + e₁ + e₂ = 0) (h0 : e₀ < 0) (hV : V ≠ 0) :
    9 * g ^ 2 / (16 * V ^ 2 * ((e₁ - e₀) + (e₂ - e₀))) = 3 * g ^ 2 / (16 * V ^ 2 * |e₀|) := by
  have e : (e₁ - e₀) + (e₂ - e₀) = 3 * |e₀| := by rw [abs_of_neg h0]; linarith
  have : |e₀| ≠ 0 := by rw [abs_of_neg h0]; linarith
  rw [e]; field_simp; ring

/-- Five neighbours: a cubic polynomial gives zero, and a term `P` for odd numbers only gives `±P`. -/
def five (D : ℤ → ℚ) (N : ℤ) : ℚ := (D (N - 2) - 4 * D (N - 1) + 6 * D N - 4 * D (N + 1) + D (N + 2)) / 8

theorem parity_estimator (a b c d P : ℚ) (N : ℤ) :
    five (fun k => a + b * k + c * k ^ 2 + d * k ^ 3) N = 0 ∧
    five (fun k => if k % 2 = 0 then 0 else P) N = if N % 2 = 0 then -P else P := by
  constructor
  · simp only [five]; push_cast; ring
  · rcases Int.emod_two_eq_zero_or_one N with h | h
    · have h1 : (N - 2) % 2 = 0 := by omega
      have h2 : ¬(N - 1) % 2 = 0 := by omega
      have h3 : ¬(N + 1) % 2 = 0 := by omega
      have h4 : (N + 2) % 2 = 0 := by omega
      simp only [five, h, h1, h2, h3, h4, if_true, if_false]; ring
    · have h0 : ¬N % 2 = 0 := by omega
      have h1 : ¬(N - 2) % 2 = 0 := by omega
      have h2 : (N - 1) % 2 = 0 := by omega
      have h3 : (N + 1) % 2 = 0 := by omega
      have h4 : ¬(N + 2) % 2 = 0 := by omega
      simp only [five, h0, h1, h2, h3, h4, if_true, if_false]; ring

/-! ### The comparison of all states with one spinor on each sublattice -/

/-- Two sublattices at `λ = 8 t`: the excess over the state without order is a square;
`c` is the size of the product of the two spinors. -/
theorem square_excess (t c : ℝ) :
    4 * t * (1 - 2 * c) - 8 * t * (1 / 4 - c ^ 2) = 2 * t * (1 - 2 * c) ^ 2 := by ring

/-- Two sublattices, every coupling up to `8 t`: the lower bound of the excess is not negative. -/
theorem square_excess_general {t lam : ℝ} (ht : 0 < t) (hle : lam ≤ 8 * t) {c : ℝ}
    (h1 : c ≤ 1 / 2) (h0 : 0 ≤ c) : 0 ≤ 4 * t - 8 * t * c - lam * (1 / 4 - c ^ 2) := by
  nlinarith [mul_nonneg ht.le (sq_nonneg (1 - 2 * c)),
    mul_nonneg (sub_nonneg.mpr hle)
      (mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 1 / 2 + c))]

/-- Three sublattices at `λ = 16 t`, all spins along one direction, amplitudes `x, y, z`:
the excess is a sum of squares. -/
theorem triangle_squares (x y z : ℝ) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 6 * (x * y + y * z + z * x) * (x ^ 2 + y ^ 2 + z ^ 2)
        + 12 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)
      = (x - y) ^ 2 * (x + y - 3 * z) ^ 2 + (y - z) ^ 2 * (y + z - 3 * x) ^ 2
        + (z - x) ^ 2 * (z + x - 3 * y) ^ 2 := by
  ring

theorem triangle_excess_nonneg (x y z : ℝ) :
    0 ≤ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 6 * (x * y + y * z + z * x) * (x ^ 2 + y ^ 2 + z ^ 2)
        + 12 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  rw [triangle_squares]; positivity

/-- The case of one pair of large amplitudes: the bound stays positive. -/
theorem large_pair {s : ℝ} (h0 : 3 / 4 ≤ s) (h1 : s ≤ 1) :
    36 * (1 - s) * (s + 3 / 4) < (23 / 16 + 12 * s * (1 - s)) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1), sq_nonneg (s - 3 / 4),
    sq_nonneg (1 - s),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h1),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h0),
    sq_nonneg ((s - 3 / 4) * (1 - s))]

/-- The form of the fourth degree with the coefficients of the exact level gives another threshold:
with `B = 9 t` it is `14.4 t`, not `16 t`. -/
theorem quartic_form_threshold {B lam : ℝ} (hB : 0 < B) (hl : 0 < lam)
    (h : 1 / lam - 1 / (2 * B) = (1 / (4 * B ^ 2)) ^ 2 / (4 * (1 / (8 * B ^ 3)))) :
    lam = 8 * B / 5 := by
  field_simp at h
  nlinarith [h]

end ArithmeticTensor.CollectiveMotion
