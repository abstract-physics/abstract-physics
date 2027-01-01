import Mathlib

/-! Cascades of conversions along the scale (light in materials, SC.T1): for a step with
`b ^ 2 = t * b + 1` the mismatch of an odd power term is an integer times a power of the step. -/

namespace ArithmeticTensor.ScaleStepCascade

/-- The integer of the cascade for the cubic term. -/
theorem cube_integer (b t : ℝ) (h : b ^ 2 = t * b + 1) :
    b ^ 6 - t * b ^ 3 - 1 = (t ^ 3 + 2 * t) * b ^ 3 := by
  linear_combination ((t ^ 2 + 1) ^ 2 + (b + t) * (b ^ 3 + (t ^ 2 + 1) * b - t ^ 3 - 2 * t)) * h

/-- The mismatch of the conversion `w_n + t w_(n+1) -> w_(n+2)` from the cubic term. -/
theorem cubic_mismatch (b t w β : ℝ) (h : b ^ 2 = t * b + 1) (n : ℕ) :
    β * (w * b ^ (n + 2)) ^ 3 - t * (β * (w * b ^ (n + 1)) ^ 3) - β * (w * b ^ n) ^ 3
      = (t ^ 3 + 2 * t) * (β * w ^ 3) * b ^ (3 * n + 3) := by
  have k := cube_integer b t h
  have e : β * (w * b ^ (n + 2)) ^ 3 - t * (β * (w * b ^ (n + 1)) ^ 3) - β * (w * b ^ n) ^ 3
      = β * w ^ 3 * (b ^ n) ^ 3 * (b ^ 6 - t * b ^ 3 - 1) := by ring
  rw [e, k]; ring

/-- The rates are matched at every step. -/
theorem rates_matched (b t w : ℝ) (h : b ^ 2 = t * b + 1) (n : ℕ) :
    w * b ^ n + t * (w * b ^ (n + 1)) = w * b ^ (n + 2) := by
  have : w * b ^ (n + 2) = w * b ^ n * b ^ 2 := by ring
  rw [this, h]; ring

/-- If the labels are closed under the step and contain the constant, every mismatch is a label.
Only closure under the step is used: the step need not carry the labels onto themselves. -/
theorem mismatch_is_label (M : AddSubgroup ℝ) (b w β : ℝ) (t : ℕ) (h : b ^ 2 = t * b + 1)
    (hM : ∀ x ∈ M, b * x ∈ M) (h0 : β * w ^ 3 ∈ M) (n : ℕ) :
    β * (w * b ^ (n + 2)) ^ 3 - t * (β * (w * b ^ (n + 1)) ^ 3) - β * (w * b ^ n) ^ 3 ∈ M := by
  rw [cubic_mismatch b t w β h n]
  have hp : ∀ k : ℕ, b ^ k * (β * w ^ 3) ∈ M := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih => simpa [pow_succ', mul_assoc] using hM _ ih
  have := M.nsmul_mem (hp (3 * n + 3)) (t ^ 3 + 2 * t)
  convert this using 1
  simp only [nsmul_eq_mul]; push_cast; ring

/-- The second size: the conjugate `-1/b` of the step has the equation of the step, and its powers decrease. -/
theorem conjugate_step (b t : ℝ) (hb : b ≠ 0) (h : b ^ 2 = t * b + 1) :
    (-1 / b) ^ 2 = t * (-1 / b) + 1 := by
  field_simp
  linear_combination (-1 : ℝ) * h

theorem conjugate_small (b : ℝ) (hb : 1 < b) (k : ℕ) : |(-1 / b) ^ k| ≤ 1 / b ^ k := by
  have : (0:ℝ) < b := by linarith
  rw [abs_pow, neg_div, abs_neg, abs_of_pos (by positivity), one_div, inv_pow, one_div]

/-- The integers of the cascade for the golden and the silver step. -/
theorem golden_integer (b : ℝ) (h : b ^ 2 = b + 1) : b ^ 6 - b ^ 3 - 1 = 3 * b ^ 3 := by
  have := cube_integer b 1 (by simpa using h); linarith

theorem silver_integer (b : ℝ) (h : b ^ 2 = 2 * b + 1) : b ^ 6 - 2 * b ^ 3 - 1 = 12 * b ^ 3 := by
  have := cube_integer b 2 h; linarith

/-- The fifth power term, golden step: the integer ten. -/
theorem golden_fifth (b : ℝ) (h : b ^ 2 = b + 1) : b ^ 10 - b ^ 5 - 1 = 10 * b ^ 5 := by
  have h5 : b ^ 5 = 5 * b + 3 := by
    linear_combination (b ^ 3 + b ^ 2 + 2 * b + 3) * h
  have : b ^ 10 = (b ^ 5) ^ 2 := by ring
  rw [this, h5]; linear_combination 25 * h

end ArithmeticTensor.ScaleStepCascade
