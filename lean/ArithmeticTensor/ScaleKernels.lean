/-
Copyright (c) 2026 Zhoumin Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Kernels of a closed scale direction and weights of balls

Statements on the relation of the scales (ATG.09.T04), verified here.

* `kernel_deriv2`, `weight_of_mode` — for the kernel `e^{-μ r} / r` the second derivative over `r`, and the
  derivative of this quotient, which gives the weight of the balls; `weight_positive`.
* `double_cover` — the factor of the even kind on the length `2 L` is the sum of the factors of the even and
  of the odd kind on the length `L`.
* `opposite_not_convex` — the kernel at opposite scales is not convex, while every kernel of balls with
  weights that are not negative is.
* `smooth_count_mode` — a smoothed count that solves the equation with the sign of place.
* `two_returns_constant` — a continuous reading of one open scale that returns after the steps `log p` and
  `log q` of two different primes is constant.
-/

namespace ArithmeticTensor.ScaleKernels

open Real

theorem hasDerivAt_mode (μ : ℝ) (r : ℝ) : HasDerivAt (fun r => exp (-(μ * r))) (-μ * exp (-(μ * r))) r := by
  have h : HasDerivAt (fun r => -(μ * r)) (-μ) r := by
    have h1 : HasDerivAt (fun r : ℝ => -μ * r) (-μ * 1) r := (hasDerivAt_id r).const_mul (-μ)
    exact (h1.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by ring)
  exact (h.exp).congr_deriv (by ring)

/-- The first and the second derivative of `e^{-μ r} / r`. -/
theorem kernel_deriv2 {μ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => exp (-(μ * r)) / r) (-exp (-(μ * r)) * (μ / r + 1 / r ^ 2)) r ∧
    HasDerivAt (fun r => -exp (-(μ * r)) * (μ / r + 1 / r ^ 2))
      (r * (exp (-(μ * r)) * (μ ^ 2 / r ^ 2 + 2 * μ / r ^ 3 + 2 / r ^ 4))) r := by
  have h0 := hasDerivAt_mode μ r
  constructor
  · refine (h0.div (hasDerivAt_id r) hr).congr_deriv ?_
    simp only [id]; field_simp; ring
  · have h1 : HasDerivAt (fun r : ℝ => μ / r) (-μ / r ^ 2) r := by
      refine ((hasDerivAt_const r μ).div (hasDerivAt_id r) hr).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun r : ℝ => 1 / r ^ 2) (-2 / r ^ 3) r := by
      refine ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv ?_
      simp; field_simp
    have h3 : HasDerivAt (fun r : ℝ => μ / r + 1 / r ^ 2) (-μ / r ^ 2 + -2 / r ^ 3) r := h1.add h2
    have h4 : HasDerivAt (fun r => -exp (-(μ * r))) (-(-μ * exp (-(μ * r)))) r := h0.neg
    refine (h4.mul h3).congr_deriv ?_
    field_simp; ring

/-- The derivative of (second derivative) / r; the weight of the balls of radius `r / 2` is `-4/π` times it. -/
theorem weight_of_mode {μ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => exp (-(μ * r)) * (μ ^ 2 / r ^ 2 + 2 * μ / r ^ 3 + 2 / r ^ 4))
      (-(exp (-(μ * r)) * ((μ * r) ^ 3 + 4 * (μ * r) ^ 2 + 8 * (μ * r) + 8) / r ^ 5)) r := by
  have h0 := hasDerivAt_mode μ r
  have hp : ∀ (c : ℝ) (n : ℕ), HasDerivAt (fun r : ℝ => c / r ^ (n + 1)) (-(c * (n + 1)) / r ^ (n + 2)) r := by
    intro c n
    refine ((hasDerivAt_const r c).div (hasDerivAt_pow (n + 1) r) (pow_ne_zero _ hr)).congr_deriv ?_
    push_cast; field_simp; ring_nf
  have h3 : HasDerivAt (fun r : ℝ => μ ^ 2 / r ^ 2 + 2 * μ / r ^ 3 + 2 / r ^ 4)
      (-(μ ^ 2 * 2) / r ^ 3 + -(2 * μ * 3) / r ^ 4 + -(2 * 4) / r ^ 5) r := by
    refine (((hp (μ ^ 2) 1).add (hp (2 * μ) 2)).add (hp 2 3)).congr_deriv ?_
    push_cast; ring
  refine (h0.mul h3).congr_deriv ?_
  field_simp; ring

theorem weight_positive {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) :
    0 < exp (-(μ * r)) * ((μ * r) ^ 3 + 4 * (μ * r) ^ 2 + 8 * (μ * r) + 8) / r ^ 5 := by
  have := mul_nonneg hμ hr.le
  positivity

/-- `coth (x / 2) = coth x + 1 / sinh x`: with `x = π r / L` the left side belongs to the length `2 L`. -/
theorem double_cover {x : ℝ} (hx : 0 < x) :
    cosh (x / 2) / sinh (x / 2) = cosh x / sinh x + 1 / sinh x := by
  have h1 : 0 < sinh (x / 2) := sinh_pos_iff.mpr (by positivity)
  have h2 : 0 < cosh (x / 2) := cosh_pos _
  have e1 : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by rw [← sinh_two_mul]; congr 1; ring
  have e2 : cosh x = 2 * cosh (x / 2) ^ 2 - 1 := by
    have h3 : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 := by rw [← cosh_two_mul]; congr 1; ring
    have h4 := cosh_sq (x / 2)
    linarith
  rw [e1, e2]; field_simp; ring

theorem tanh_formula (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  have h : exp (2 * x) = exp x * exp x := by rw [← exp_add]; congr 1; ring
  have h1 := exp_pos x
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, h]
  field_simp; ring

/-- The kernel at opposite scales, `tanh x / x`, fails the inequality of the midpoint. -/
theorem opposite_not_convex :
    (tanh (1 / 10) / (1 / 10) + tanh (7 / 5) / (7 / 5)) / 2 < tanh (3 / 4) / (3 / 4) := by
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have a1 : tanh (1 / 10) ≤ 1 / 10 := by
    have h := add_one_le_exp (-(1 / 5 : ℝ))
    have h2 : exp (2 * (1 / 10 : ℝ)) * exp (-(1 / 5 : ℝ)) = 1 := by rw [← exp_add]; norm_num
    have h3 := exp_pos (2 * (1 / 10 : ℝ))
    have h4 : exp (2 * (1 / 10 : ℝ)) ≤ 11 / 9 := by
      have hb := exp_bound' (x := 1 / 5) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have : (2 : ℝ) * (1 / 10) = 1 / 5 := by norm_num
      rw [this]; refine hb.trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    rw [tanh_formula]
    have h5 : 2 / (11 / 9 + 1) ≤ 2 / (exp (2 * (1 / 10 : ℝ)) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    norm_num at h5 ⊢; linarith
  have a2 : tanh (7 / 5) ≤ 9 / 10 := by
    have h1 : exp (2 * (7 / 5 : ℝ)) ≤ 19 := by
      have h2 : exp (2 * (7 / 5 : ℝ)) ^ 5 = exp 1 ^ 14 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
      have h3 : exp 1 ^ 14 ≤ (19 : ℝ) ^ 5 :=
        (pow_le_pow_left₀ (exp_pos 1).le (e2.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 14).trans
          (by norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (h2 ▸ h3)
    rw [tanh_formula]
    have h5 : 2 / ((19 : ℝ) + 1) ≤ 2 / (exp (2 * (7 / 5 : ℝ)) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    norm_num at h5 ⊢; linarith
  have a3 : 63 / 100 ≤ tanh (3 / 4) := by
    have h1 : (4.45 : ℝ) ≤ exp (2 * (3 / 4 : ℝ)) := by
      have h2 : exp (2 * (3 / 4 : ℝ)) ^ 2 = exp 1 ^ 3 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
      have h3 : (4.45 : ℝ) ^ 2 ≤ exp 1 ^ 3 :=
        (by norm_num : (4.45 : ℝ) ^ 2 ≤ 2.71 ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) ((by norm_num : (2.71 : ℝ) ≤ 2.7182818283).trans e1.le) 3)
      exact le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le (h2 ▸ h3)
    rw [tanh_formula]
    have h5 : 2 / (exp (2 * (3 / 4 : ℝ)) + 1) ≤ 2 / ((4.45 : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at h5 ⊢; linarith
  have b1 : tanh (1 / 10) / (1 / 10) ≤ 1 := by rw [div_le_one (by norm_num)]; exact a1
  have b2 : tanh (7 / 5) / (7 / 5) ≤ 9 / 14 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have b3 : 84 / 100 ≤ tanh (3 / 4) / (3 / 4) := by rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

/-- `u = (1 + k ρ) e^{-k ρ}`: `u'' - (2 / ρ) u' = k² u`, the equation with the sign of place. -/
theorem smooth_count_mode {k ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun ρ => (1 + k * ρ) * exp (-(k * ρ))) (-(k ^ 2 * ρ) * exp (-(k * ρ))) ρ ∧
    HasDerivAt (fun ρ => -(k ^ 2 * ρ) * exp (-(k * ρ))) ((k ^ 3 * ρ - k ^ 2) * exp (-(k * ρ))) ρ ∧
    (k ^ 3 * ρ - k ^ 2) * exp (-(k * ρ)) - 2 / ρ * (-(k ^ 2 * ρ) * exp (-(k * ρ)))
      = k ^ 2 * ((1 + k * ρ) * exp (-(k * ρ))) := by
  have h0 := hasDerivAt_mode k ρ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun ρ : ℝ => 1 + k * ρ) k ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul k).const_add 1
    exact (h1.mul h0).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun ρ : ℝ => -(k ^ 2 * ρ)) (-(k ^ 2)) ρ := by
      have h2 : HasDerivAt (fun ρ : ℝ => -(k ^ 2) * ρ) (-(k ^ 2) * 1) ρ :=
        (hasDerivAt_id ρ).const_mul (-(k ^ 2))
      exact (h2.congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by ring)
    exact (h1.mul h0).congr_deriv (by ring)
  · field_simp; ring

/-- Two steps of the open scale whose ratio is irrational: a continuous reading with both returns is
constant. -/
theorem two_returns_constant {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hb : b ≠ 0) (hab : Irrational (a / b))
    (ha' : ∀ x, f (x + a) = f x) (hb' : ∀ x, f (x + b) = f x) (x y : ℝ) : f x = f y := by
  let P : AddSubgroup ℝ :=
    { carrier := {c | ∀ x, f (x + c) = f x}
      zero_mem' := fun x => by simp
      add_mem' := fun {c d} hc hd x => by rw [← add_assoc, hd, hc]
      neg_mem' := fun {c} hc x => by have := hc (x + -c); simpa using this.symm }
  have hd : Dense (P : Set ℝ) := by
    rcases P.dense_or_isCyclic with h | h
    · exact h
    · exfalso
      obtain ⟨⟨c, hcP⟩, hc⟩ := h.exists_generator
      obtain ⟨m, hm'⟩ := hc ⟨a, ha'⟩
      obtain ⟨n, hn'⟩ := hc ⟨b, hb'⟩
      have hm : m • c = a := congrArg Subtype.val hm'
      have hn : n • c = b := congrArg Subtype.val hn'
      simp only [zsmul_eq_mul] at hm hn
      have hc0 : c ≠ 0 := by rintro rfl; exact hb (by rw [← hn, mul_zero])
      apply hab
      refine ⟨(m : ℚ) / n, ?_⟩
      push_cast
      rw [← hm, ← hn, mul_div_mul_right _ _ hc0]
  have hcl : IsClosed {c | f (x + c) = f x} :=
    isClosed_eq (hf.comp (continuous_const.add continuous_id)) continuous_const
  have : (y - x) ∈ {c | f (x + c) = f x} := by
    have hs : (P : Set ℝ) ⊆ {c | f (x + c) = f x} := fun c hc => hc x
    exact hcl.closure_subset_iff.mpr hs (hd (y - x))
  have h2 : f (x + (y - x)) = f x := this
  rw [← h2]; congr 1; ring

end ArithmeticTensor.ScaleKernels
