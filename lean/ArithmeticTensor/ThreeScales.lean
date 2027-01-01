/-
Copyright (c) 2026 Zhoumin Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Three uses of "the scale": the open scale, the closed scale direction, the radius of a block

Statements used in ATG.09.T04 and the remark after it.

## The radius of a block and the open scale
* `overlap_poly`, `overlap_at_touch`, `overlap_deriv`, `overlap_deriv_at_touch`, `overlap_deriv2` — the common
  volume of two balls (without the factor `π / 12`) and its derivatives in the distance: the three facts
  from which the weight of the balls is recovered from the law of distance.
* `weight_of_inverse_distance` — for the law `1 / r` the recovered weight is `1 / (π ρ ^ 5)`.
* `covariant_weight` — a weight that takes the factor `l ^ (-5)` under every change of scale is a
  multiple of `ρ ^ (-5)`.
* `any_shape_inverse_distance` — for blocks of any shape, moved and scaled, with that weight, the sum is
  `r⁻¹` times a constant.
* `arctan_term_deriv`, `block_force`, `block_force_le`, `block_force_equal_scales` — half-spaces of
  (place, scale) as blocks: the force between carriers at the scales `z₁`, `z₂`.
* `count_mode_deriv`, `count_mode_deriv2`, `count_wave` — the count of a ball satisfies an equation in
  which the radius has the sign opposite to that of place.
* `order_mode_deriv`, `order_mode_deriv2`, `order_mode`, `smallest_scale_flux`, `smallest_scale_response` — an
  order on (place, open scale) with the invariant weight satisfies the same equation with the sign of
  place; with a smallest scale its response is `zm / k ^ 2 + zm ^ 2 / k`.
* `open_scale_total_weight_infinite` — no power of the scale has a finite total weight on the open scale.
* `weighted_response_exact` — on scales with links whose columns add to zero, the response added over
  the scales with the weights of the place links is exactly the label divided by `k ^ 2`.

## The closed scale direction and the open scale
* `step_motion`, `step_fixes_places_iff`, `fibre_motion`, `factor_not_periodic` — a step of the scale is a
  motion only together with a change of place by the factor `exp (-b L)`; a motion that keeps every
  place keeps every scale unless `b = 0`.
* `comoving_form`, `comoving_circle` — in the places `X = x / z` the step keeps the place, and the closed
  direction has the squared length `(1 + |X|²) L²`.
* `character_descends_iff`, `character_odd_iff` — the phases `z ^ (i κ)` that return, or change their sign,
  after the step `L`.

## Primes
* `scale_of_natural`, `prime_steps_independent`, `log_steps_independent` — the open scale of a natural
  number is the sum of its exponents times `log p`; steps of two primes never meet.
* `parity_character`, `steps_mod` — the exponent of a prime modulo `M` is a closed direction of `M` steps.
* `integer_scales_factor` — the sum over the integer scales with the weight `n ^ (-2)` is a product
  over the primes.
-/

namespace ArithmeticTensor.ThreeScales

open Real MeasureTheory Set Finset

/-! ### The radius of a block -/

/-- The common volume of two balls of the radius `ρ` at the distance `r ≤ 2 ρ` is `π / 12` times this. -/
def overlap (ρ r : ℝ) : ℝ := (4 * ρ + r) * (2 * ρ - r) ^ 2

theorem overlap_poly (ρ r : ℝ) : overlap ρ r = 16 * ρ ^ 3 - 12 * ρ ^ 2 * r + r ^ 3 := by
  unfold overlap; ring

theorem overlap_at_touch (r : ℝ) : overlap (r / 2) r = 0 := by unfold overlap; ring

theorem overlap_deriv (ρ r : ℝ) : HasDerivAt (fun r => overlap ρ r) (3 * r ^ 2 - 12 * ρ ^ 2) r := by
  have h : (fun r => overlap ρ r) = fun r => 16 * ρ ^ 3 - 12 * ρ ^ 2 * r + r ^ 3 := by
    funext r; exact overlap_poly ρ r
  rw [h]
  have key : HasDerivAt (fun r : ℝ => 16 * ρ ^ 3 - 12 * ρ ^ 2 * r + r ^ 3)
      (-(12 * ρ ^ 2 * 1) + (3 : ℕ) * r ^ (3 - 1)) r :=
    (((hasDerivAt_id r).const_mul (12 * ρ ^ 2)).const_sub (16 * ρ ^ 3)).add (hasDerivAt_pow 3 r)
  convert key using 1
  norm_num; ring

theorem overlap_deriv_at_touch (r : ℝ) : 3 * r ^ 2 - 12 * (r / 2) ^ 2 = 0 := by ring

theorem overlap_deriv2 (ρ r : ℝ) : HasDerivAt (fun r : ℝ => 3 * r ^ 2 - 12 * ρ ^ 2) (6 * r) r := by
  have key : HasDerivAt (fun r : ℝ => 3 * r ^ 2 - 12 * ρ ^ 2) (3 * ((2 : ℕ) * r ^ (2 - 1))) r :=
    ((hasDerivAt_pow 2 r).const_mul 3).sub_const (12 * ρ ^ 2)
  convert key using 1
  norm_num; ring

/-- With `V'' / r = 2 / r ^ 4` (the law `1 / r`), the weight `-(4 / π) (V'' / r)'` at `r = 2 ρ` is
`1 / (π ρ ^ 5)`. -/
theorem weight_of_inverse_distance {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => 2 / r ^ 4) (-8 / (2 * ρ) ^ 5) (2 * ρ) ∧
      -(4 / π) * (-8 / (2 * ρ) ^ 5) = 1 / (π * ρ ^ 5) := by
  constructor
  · have h0 : (2 * ρ) ^ 4 ≠ 0 := by positivity
    have := ((hasDerivAt_pow 4 (2 * ρ)).inv h0).const_mul 2
    have e : (fun r : ℝ => 2 / r ^ 4) = fun r : ℝ => 2 * (r ^ 4)⁻¹ := by funext r; ring
    rw [e]
    convert this using 1
    field_simp; ring
  · have : π ≠ 0 := pi_ne_zero
    field_simp; ring

theorem covariant_weight {w : ℝ → ℝ} (h : ∀ l ρ : ℝ, 0 < l → 0 < ρ → w (l * ρ) = w ρ / l ^ 5)
    {ρ : ℝ} (hρ : 0 < ρ) : w ρ = w 1 / ρ ^ 5 := by
  simpa using h ρ 1 hρ one_pos

/-- Blocks `x + z K` with the weight `d³x dz / z ^ 5`: `g t` is the common volume of `K` and `K` moved by
`t`, the common volume of the two blocks of the scale `z` is `z ^ 3 g (r / z)`. -/
theorem any_shape_inverse_distance (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z in Ioi (0 : ℝ), (z ^ 5)⁻¹ * (z ^ 3 * g (r / z)) = r⁻¹ * ∫ t in Ioi (0 : ℝ), g t := by
  have h1 := integral_comp_rpow_Ioi (fun y => g (r * y)) (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi g 0 hr
  simp only [mul_zero, smul_eq_mul] at h2
  rw [← h2, ← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz : (0 : ℝ) < z := hz
  have e1 : z ^ (-1 - 1 : ℝ) = (z ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg hz.le, rpow_natCast]
  have e2 : z ^ (-1 : ℝ) = z⁻¹ := by rw [rpow_neg_one]
  simp only [smul_eq_mul, e1, e2, abs_neg, abs_one, one_mul]
  have : (z ^ 5)⁻¹ * (z ^ 3 * g (r / z)) = (z ^ 2)⁻¹ * g (r / z) := by
    field_simp
  rw [this, div_eq_mul_inv]

theorem arctan_term_deriv (A : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => A * arctan (A / r)) (-(A ^ 2 / (r ^ 2 + A ^ 2))) r := by
  have h1 : HasDerivAt (fun r : ℝ => A / r) (-A / r ^ 2) r := by
    have := (hasDerivAt_inv hr.ne').const_mul A
    have e : (fun r : ℝ => A / r) = fun r : ℝ => A * r⁻¹ := by funext r; ring
    rw [e]; convert this using 1; ring
  have := (h1.arctan).const_mul A
  convert this using 1
  have : r ^ 2 + A ^ 2 ≠ 0 := by positivity
  field_simp

/-- Blocks: the half-spaces `|y - x| ^ 2 + z ^ 2 < ρ ^ 2` of (place, scale) with the weight
`d³x dρ / (π ρ ^ 5)`. Two carriers at the scales `z₁`, `z₂` and the distance `r` have the interaction
`(A arctan (A / r) - B arctan (B / r)) / (4 z₁ z₂)`, `A = z₁ + z₂`, `B = z₁ - z₂` (by hand); its rate of
change is minus `r² / ((r² + A²) (r² + B²))`. -/
theorem block_force {z₁ z₂ r : ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂) (hr : 0 < r) :
    HasDerivAt (fun r => ((z₁ + z₂) * arctan ((z₁ + z₂) / r) - (z₁ - z₂) * arctan ((z₁ - z₂) / r))
        / (4 * z₁ * z₂))
      (-(r ^ 2 / ((r ^ 2 + (z₁ + z₂) ^ 2) * (r ^ 2 + (z₁ - z₂) ^ 2)))) r := by
  have := ((arctan_term_deriv (z₁ + z₂) hr).sub (arctan_term_deriv (z₁ - z₂) hr)).div_const
    (4 * z₁ * z₂)
  convert this using 1
  have ha : r ^ 2 + (z₁ + z₂) ^ 2 ≠ 0 := by positivity
  have hb : r ^ 2 + (z₁ - z₂) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem block_force_le {z₁ z₂ r : ℝ} (hr : 0 < r) :
    r ^ 2 / ((r ^ 2 + (z₁ + z₂) ^ 2) * (r ^ 2 + (z₁ - z₂) ^ 2)) ≤ 1 / r ^ 2 := by
  have ha : 0 < r ^ 2 + (z₁ + z₂) ^ 2 := by positivity
  have hb : 0 < r ^ 2 + (z₁ - z₂) ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos ha hb) (by positivity)]
  nlinarith [sq_nonneg (z₁ + z₂), sq_nonneg (z₁ - z₂), sq_nonneg r,
    mul_nonneg (sq_nonneg (z₁ + z₂)) (sq_nonneg (z₁ - z₂)),
    mul_nonneg (sq_nonneg r) (sq_nonneg (z₁ + z₂)), mul_nonneg (sq_nonneg r) (sq_nonneg (z₁ - z₂))]

theorem block_force_equal_scales {z r : ℝ} (hr : 0 < r) :
    r ^ 2 / ((r ^ 2 + (z + z) ^ 2) * (r ^ 2 + (z - z) ^ 2)) = 1 / (r ^ 2 + (2 * z) ^ 2) := by
  have ha : r ^ 2 + (2 * z) ^ 2 ≠ 0 := by positivity
  have hb : r ≠ 0 := hr.ne'
  rw [show z + z = 2 * z by ring, sub_self]
  field_simp
  ring

/-! ### The equation of the count, and of an order on the open scale -/

/-- The count of the balls of the radius `ρ` for a density that varies as a wave of the number `k` is a
multiple of `sin (k ρ) - k ρ cos (k ρ)`. -/
theorem count_mode_deriv (k ρ : ℝ) :
    HasDerivAt (fun ρ => sin (k * ρ) - k * ρ * cos (k * ρ)) (k ^ 2 * ρ * sin (k * ρ)) ρ := by
  have hl : HasDerivAt (fun ρ : ℝ => k * ρ) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have := hl.sin.sub (hl.mul hl.cos)
  convert this using 1
  ring

theorem count_mode_deriv2 (k ρ : ℝ) :
    HasDerivAt (fun ρ => k ^ 2 * ρ * sin (k * ρ))
      (k ^ 2 * sin (k * ρ) + k ^ 3 * ρ * cos (k * ρ)) ρ := by
  have hl : HasDerivAt (fun ρ : ℝ => k * ρ) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have h2 : HasDerivAt (fun ρ : ℝ => k ^ 2 * ρ) (k ^ 2) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (k ^ 2)
  have := h2.mul hl.sin
  convert this using 1
  ring

/-- `N_ρρ - (2 / ρ) N_ρ - ΔN = 0` on a wave of the number `k`, where `ΔN = -k² N`. -/
theorem count_wave (k : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (k ^ 2 * sin (k * ρ) + k ^ 3 * ρ * cos (k * ρ)) - 2 / ρ * (k ^ 2 * ρ * sin (k * ρ))
      - -k ^ 2 * (sin (k * ρ) - k * ρ * cos (k * ρ)) = 0 := by
  field_simp; ring

theorem order_mode_deriv (k z : ℝ) :
    HasDerivAt (fun z => (1 + k * z) * exp (-(k * z))) (-(k ^ 2 * z * exp (-(k * z)))) z := by
  have hl : HasDerivAt (fun z : ℝ => k * z) k z := by
    simpa using (hasDerivAt_id z).const_mul k
  have hn : HasDerivAt (fun z : ℝ => -(k * z)) (-k) z := hl.neg
  have key : HasDerivAt (fun z : ℝ => (1 + k * z) * exp (-(k * z)))
      (k * exp (-(k * z)) + (1 + k * z) * (exp (-(k * z)) * -k)) z := (hl.const_add 1).mul hn.exp
  convert key using 1
  ring

theorem order_mode_deriv2 (k z : ℝ) :
    HasDerivAt (fun z => -(k ^ 2 * z * exp (-(k * z))))
      (-(k ^ 2 * exp (-(k * z))) + k ^ 3 * z * exp (-(k * z))) z := by
  have hl : HasDerivAt (fun z : ℝ => k * z) k z := by
    simpa using (hasDerivAt_id z).const_mul k
  have h2 : HasDerivAt (fun z : ℝ => k ^ 2 * z) (k ^ 2) z := by
    simpa using (hasDerivAt_id z).const_mul (k ^ 2)
  have hn : HasDerivAt (fun z : ℝ => -(k * z)) (-k) z := hl.neg
  have key : HasDerivAt (fun z : ℝ => -(k ^ 2 * z * exp (-(k * z))))
      (-(k ^ 2 * exp (-(k * z)) + k ^ 2 * z * (exp (-(k * z)) * -k))) z := (h2.mul hn.exp).neg
  convert key using 1
  ring

/-- `u_zz - (2 / z) u_z + Δu = 0` on a wave of the number `k`, where `Δu = -k² u`: the equation of an
order with the energy `∫ z⁻² (|∇u|² + u_z²)`, the invariant one of the model. It is the equation of
`count_wave` with the sign of `Δ` reversed. -/
theorem order_mode (k : ℝ) {z : ℝ} (hz : z ≠ 0) :
    (-(k ^ 2 * exp (-(k * z))) + k ^ 3 * z * exp (-(k * z))) - 2 / z * -(k ^ 2 * z * exp (-(k * z)))
      + -k ^ 2 * ((1 + k * z) * exp (-(k * z))) = 0 := by
  field_simp; ring

/-- A unit of flux enters at the smallest scale `zm`: the amplitude is `zm exp (k zm) / k²`. -/
theorem smallest_scale_flux {k zm : ℝ} (hk : k ≠ 0) (hz : zm ≠ 0) :
    -(zm ^ 2)⁻¹ * (zm * exp (k * zm) / k ^ 2 * -(k ^ 2 * zm * exp (-(k * zm)))) = 1 := by
  have hE : exp (k * zm) * exp (-(k * zm)) = 1 := by rw [← exp_add]; simp
  generalize exp (k * zm) = E at hE ⊢
  generalize exp (-(k * zm)) = E' at hE ⊢
  field_simp
  linear_combination hE

theorem smallest_scale_response {k zm : ℝ} (hk : k ≠ 0) :
    zm * exp (k * zm) / k ^ 2 * ((1 + k * zm) * exp (-(k * zm))) = zm / k ^ 2 + zm ^ 2 / k := by
  have hE : exp (k * zm) * exp (-(k * zm)) = 1 := by rw [← exp_add]; simp
  generalize exp (k * zm) = E at hE ⊢
  generalize exp (-(k * zm)) = E' at hE ⊢
  field_simp
  linear_combination zm * (1 + k * zm) * hE

theorem open_scale_total_weight_infinite (a : ℝ) :
    ¬ IntegrableOn (fun z : ℝ => z ^ a) (Ioi (0 : ℝ)) :=
  not_integrableOn_Ioi_rpow a

/-- Scales `i`, place links of the weights `e i`, links between the scales given by a matrix `B` whose
columns add to zero (an order that returns unchanged), a density `w`, the response `x` at the wave number
`k`. The response added over the scales with the weights `e` is exactly `(∑ w) / k²`. -/
theorem weighted_response_exact {M : ℕ} (e w x : Fin M → ℝ) (B : Fin M → Fin M → ℝ)
    (hB : ∀ j, ∑ i, B i j = 0) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ i, k ^ 2 * e i * x i + ∑ j, B i j * x j = w i) :
    ∑ i, e i * x i = (∑ i, w i) / k ^ 2 := by
  have h1 : ∑ i, w i = k ^ 2 * ∑ i, e i * x i + ∑ i, ∑ j, B i j * x j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← h i]; ring
  have h2 : ∑ i, ∑ j, B i j * x j = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul, hB j, zero_mul]
  rw [h1, h2]
  field_simp
  ring

/-! ### The closed scale direction against the open scale -/

/-- The step `s → s + L` with the change of place `x → exp (-b L) x` keeps the form
`exp (2 b s) dx² + ds²`. -/
theorem step_motion (b L s dx : ℝ) :
    exp (2 * b * (s + L)) * (exp (-(b * L)) * dx) ^ 2 = exp (2 * b * s) * dx ^ 2 := by
  have : exp (2 * b * (s + L)) * exp (-(b * L)) ^ 2 = exp (2 * b * s) := by
    rw [sq, ← exp_add, ← exp_add]; congr 1; ring
  linear_combination dx ^ 2 * this

theorem step_fixes_places_iff (b L : ℝ) : (∀ x : ℝ, exp (-(b * L)) * x = x) ↔ b * L = 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [mul_one, exp_eq_one_iff] at h1
    linarith
  · intro h x
    rw [h]; simp

/-- A map `(x, s) → (x, f)` that keeps every place: `p`, `q` are the rates of `f` in `x` and in `s`. If it
keeps the form `exp (2 b s) dx² + ds²` and `b ≠ 0`, it keeps the scale. -/
theorem fibre_motion {b p q f s : ℝ} (hb : b ≠ 0) (hq : q ^ 2 = 1) (hpq : p * q = 0)
    (h : exp (2 * b * f) + p ^ 2 = exp (2 * b * s)) : p = 0 ∧ f = s := by
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq
  have hp : p = 0 := by
    rcases mul_eq_zero.mp hpq with h1 | h1
    · exact h1
    · exact absurd h1 hq0
  refine ⟨hp, ?_⟩
  rw [hp] at h
  have h2 : f = s ∨ b = 0 := by simpa using h
  rcases h2 with h3 | h3
  · exact h3
  · exact absurd h3 hb

theorem factor_not_periodic (a L : ℝ) : (∀ s : ℝ, exp (a * (s + L)) = exp (a * s)) ↔ a * L = 0 := by
  constructor
  · intro h
    have := exp_injective (h 0)
    linarith
  · intro h s
    congr 1; linarith

/-- The form `(dx² + dz²) / z²` in the places `X = x / z` (so `dx = z dX + X dz`), three directions. -/
theorem comoving_form (X₁ X₂ X₃ dX₁ dX₂ dX₃ z dz : ℝ) (hz : z ≠ 0) :
    ((z * dX₁ + X₁ * dz) ^ 2 + (z * dX₂ + X₂ * dz) ^ 2 + (z * dX₃ + X₃ * dz) ^ 2 + dz ^ 2) / z ^ 2 =
      (dX₁ + X₁ * (dz / z)) ^ 2 + (dX₂ + X₂ * (dz / z)) ^ 2 + (dX₃ + X₃ * (dz / z)) ^ 2
        + (dz / z) ^ 2 := by
  field_simp

/-- The same form, `ds = dz / z`: a closed direction of the squared length `(1 + |X|²) ds²`, and the
form of the places `X` that is left. -/
theorem comoving_circle (X₁ X₂ X₃ dX₁ dX₂ dX₃ ds : ℝ) :
    (dX₁ + X₁ * ds) ^ 2 + (dX₂ + X₂ * ds) ^ 2 + (dX₃ + X₃ * ds) ^ 2 + ds ^ 2 =
      (1 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2)
          * (ds + (X₁ * dX₁ + X₂ * dX₂ + X₃ * dX₃) / (1 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2)) ^ 2
        + (dX₁ ^ 2 + dX₂ ^ 2 + dX₃ ^ 2
          - (X₁ * dX₁ + X₂ * dX₂ + X₃ * dX₃) ^ 2 / (1 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2)) := by
  have : 1 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The phase `z ^ (i κ) = exp (i κ s)` returns after the step `L` exactly when `κ L` is a whole number of
full circles. -/
theorem character_descends_iff (κ L : ℝ) :
    Complex.exp (κ * L * Complex.I) = 1 ↔ ∃ n : ℤ, κ * L = 2 * π * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((κ * L : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by rw [hn]
    push_cast at this
    rw [this]; ring

/-- It changes its sign exactly when `κ L` is an odd number of half circles. -/
theorem character_odd_iff (κ L : ℝ) :
    Complex.exp (κ * L * Complex.I) = -1 ↔ ∃ n : ℤ, κ * L = π * (2 * n + 1) := by
  have h : Complex.exp (κ * L * Complex.I) = -1 ↔
      Complex.exp ((κ * L - π : ℝ) * Complex.I) = 1 := by
    have e : ((κ * L - π : ℝ) : ℂ) * Complex.I = κ * L * Complex.I - π * Complex.I := by
      push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]
    constructor
    · intro h1; rw [h1]; norm_num
    · intro h1
      have : Complex.exp (κ * L * Complex.I) / -1 = 1 := h1
      rw [div_eq_iff (by norm_num)] at this
      rw [this]; ring
  rw [h]
  have := character_descends_iff (κ - π / L) L
  by_cases hL : L = 0
  · subst hL
    simp only [mul_zero, zero_sub]
    constructor
    · intro h1
      have h2 : Complex.exp ((-π : ℝ) * Complex.I) = -1 := by
        push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [h2] at h1; norm_num at h1
    · rintro ⟨n, hn⟩
      have h3 : (2 * (n : ℝ) + 1) = 0 := by
        rcases mul_eq_zero.mp hn.symm with h4 | h4
        · exact absurd h4 pi_ne_zero
        · exact h4
      have h5 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h3
      omega
  · have e : (κ - π / L) * L = κ * L - π := by field_simp
    have e' : ((κ - π / L : ℝ) : ℂ) * (L : ℂ) = ((κ * L - π : ℝ) : ℂ) := by
      rw [← e]; push_cast; ring
    rw [e', e] at this
    rw [this]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩

/-! ### Primes -/

theorem scale_of_natural (n : ℕ) :
    Real.log n = n.factorization.sum fun p t => t * Real.log p :=
  Real.log_nat_eq_sum_factorization n

theorem prime_steps_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (h : p ^ a = q ^ b) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    have h1 : p ∣ q ^ b := by rw [← h]; exact dvd_pow_self p ha
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
  refine ⟨ha, ?_⟩
  subst ha
  by_contra hb
  have : 1 < q ^ b := Nat.one_lt_pow hb hq.one_lt
  simp at h
  omega

/-- `a` steps of the length `log p` never equal `b` steps of the length `log q`. -/
theorem log_steps_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (h : (a : ℝ) * Real.log p = b * Real.log q) : a = 0 ∧ b = 0 := by
  apply prime_steps_independent hp hq hpq
  have hp0 : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos a
  have hq0 : (0 : ℝ) < ((q ^ b : ℕ) : ℝ) := by exact_mod_cast pow_pos hq.pos b
  have : Real.log ((p ^ a : ℕ) : ℝ) = Real.log ((q ^ b : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow, Real.log_pow]; exact h
  exact_mod_cast Real.log_injOn_pos hp0 hq0 this

/-- The parity of the exponent of a prime is a sign that multiplies: the odd kind at the prime. -/
theorem parity_character (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (-1 : ℤ) ^ multiplicity p (m * n) = (-1) ^ multiplicity p m * (-1) ^ multiplicity p n := by
  rw [Nat.multiplicity_mul hm hn, pow_add]

/-- The exponent of a prime modulo `M`: a closed direction of `M` steps. -/
theorem steps_mod (p M : ℕ) [Fact p.Prime] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    multiplicity p (m * n) % M = (multiplicity p m % M + multiplicity p n % M) % M := by
  rw [Nat.multiplicity_mul hm hn, Nat.add_mod]

/-- The sum over the integer scales with the weight `n ^ (-2)` is a product of one factor for each
prime. -/
theorem integer_scales_factor :
    ∑' n : ℕ, 1 / (n : ℂ) ^ (2 : ℂ) = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ := by
  rw [riemannZeta_eulerProduct_tprod (by norm_num), zeta_eq_tsum_one_div_nat_cpow (by norm_num)]

end ArithmeticTensor.ThreeScales
