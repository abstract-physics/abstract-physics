import Mathlib

/-!
# Static exterior family

Node of the theory: `SpacetimePhysics.GravitationalPhenomena`.
-/

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section

set_option linter.style.header false

open Matrix

/-- The first profile, `A = 1 − 2m/r`, with its two derivatives. -/
theorem flux_profile_derivatives (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - 2 * m / x) (2 * m / r ^ 2) r ∧
    HasDerivAt (fun x : ℝ => 2 * m / x ^ 2) (-(4 * m) / r ^ 3) r := by
  constructor
  · have h := ((hasDerivAt_id r).inv hr).const_mul (2 * m)
    have h2 := h.const_sub 1
    convert h2 using 1
    · funext x; simp [div_eq_mul_inv]
    · simp; field_simp
  · have h := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * m)
    convert h using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp; ring

/-- The identity for the temporal component of the Ricci array in the family
`A dT² − A⁻¹ dr² − r² dΩ²`: `(A A'/2)' + A A'/r − A'²/2 = A (A''/2 + A'/r)`. -/
theorem ricci_temporal_identity (A A' A'' r : ℝ) :
    (A' * A' + A * A'') / 2 + A * A' / r - A' ^ 2 / 2 = A * (A'' / 2 + A' / r) := by ring

/-- Within the family the flux law is the vanishing of that component: the rate of `r² A'` is
`2 r² (A''/2 + A'/r)`. -/
theorem flux_condition_iff (A' A'' r : ℝ) (hr : r ≠ 0) :
    2 * r * A' + r ^ 2 * A'' = 0 ↔ A'' / 2 + A' / r = 0 := by
  have e : 2 * r * A' + r ^ 2 * A'' = 2 * r ^ 2 * (A'' / 2 + A' / r) := by field_simp; ring
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  · intro h; rw [h, mul_zero]

/-- For the first profile the three components vanish: `A''/2 + A'/r = 0` and `1 − (A r)' = 0`; and the
quadratic invariant is `48 m² / r⁶`. -/
theorem flux_profile_curvature (m r : ℝ) (hr : r ≠ 0) :
    (-(4 * m) / r ^ 3) / 2 + (2 * m / r ^ 2) / r = 0 ∧
    1 - ((2 * m / r ^ 2) * r + (1 - 2 * m / r)) = 0 ∧
    (-(4 * m) / r ^ 3) ^ 2 + 4 * ((2 * m / r ^ 2) / r) ^ 2 + 4 * ((1 - (1 - 2 * m / r)) / r ^ 2) ^ 2
      = 48 * m ^ 2 / r ^ 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- The second profile, `A = e^{−2m/r}` (conservation of the flux of `σ`): its derivative is
`2 m A / r²`, and with `A'' = (4m²/r⁴ − 4m/r³) A` the component `A''/2 + A'/r` is `2 m² A / r⁴`, not
nought for `m ≠ 0`. -/
theorem sigma_flux_profile (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (-(2 * m) / x)) (2 * m / r ^ 2 * Real.exp (-(2 * m) / r)) r ∧
    ((4 * m ^ 2 / r ^ 4 - 4 * m / r ^ 3) * Real.exp (-(2 * m) / r)) / 2
        + (2 * m / r ^ 2 * Real.exp (-(2 * m) / r)) / r
      = 2 * m ^ 2 * Real.exp (-(2 * m) / r) / r ^ 4 := by
  constructor
  · have h := (((hasDerivAt_id r).inv hr).const_mul (-(2 * m))).exp
    convert h using 1
    · funext x; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; field_simp
  · field_simp; ring

/-- The rate of the logarithmic profile `σ = ½ log (1 − 2m/r)`: `σ' = m / (r (r − 2m))`. -/
theorem sigma_rate (m r : ℝ) (hr : r ≠ 0) (h : 0 < 1 - 2 * m / r) :
    HasDerivAt (fun x : ℝ => (1 / 2) * Real.log (1 - 2 * m / x)) (m / (r * (r - 2 * m))) r := by
  have hA := (flux_profile_derivatives m r hr).1
  have h1 := (hA.log h.ne').const_mul (1 / 2 : ℝ)
  convert h1 using 1
  have hr2 : r - 2 * m ≠ 0 := by
    intro h0
    have : 1 - 2 * m / r = 0 := by field_simp; linarith
    exact h.ne' this
  field_simp

/-- The radial signal: `r + 2m log (r − 2m)` has the rate `1 / A = 1 + 2m / (r − 2m)`. -/
theorem radial_signal_primitive (m r : ℝ) (h : 0 < r - 2 * m) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => x + 2 * m * Real.log (x - 2 * m)) (1 / (1 - 2 * m / r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log (x - 2 * m)) (1 / (r - 2 * m)) r := by
    have := ((hasDerivAt_id r).sub_const (2 * m)).log h.ne'
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => x + 2 * m * Real.log (x - 2 * m)) (1 + 2 * m * (1 / (r - 2 * m))) r :=
    (hasDerivAt_id r).add (h1.const_mul (2 * m))
  convert h2 using 1
  have h3 : r - 2 * m ≠ 0 := h.ne'
  field_simp
  ring

/-- The initial acceleration of a body at rest, in units of `c₀²`: `−A A'/2 = −m/r² + 2m²/r³`. -/
theorem rest_acceleration (m r : ℝ) (hr : r ≠ 0) :
    -((1 - 2 * m / r) * (2 * m / r ^ 2)) / 2 = -m / r ^ 2 + 2 * m ^ 2 / r ^ 3 := by
  field_simp; ring

/-- The first correction of a light ray: `δy = m (3 + cos 2φ) / (2b²)` solves
`δy'' + δy = 3m (1 − cos 2φ) / (2b²)`. -/
theorem light_first_correction (m b φ : ℝ) :
    (m * (-(4 * Real.cos (2 * φ))) / (2 * b ^ 2)) + m * (3 + Real.cos (2 * φ)) / (2 * b ^ 2)
      = 3 * m * (1 - Real.cos (2 * φ)) / (2 * b ^ 2) := by ring

/-- The second rate of the logarithmic profile: `σ'' = −2m (r − m) / (r² (r − 2m)²)`. -/
theorem sigma_second_rate (m r : ℝ) (hr : r ≠ 0) (h : r - 2 * m ≠ 0) :
    HasDerivAt (fun x : ℝ => m / (x * (x - 2 * m))) (-(2 * m * (r - m)) / (r ^ 2 * (r - 2 * m) ^ 2)) r := by
  have hden : HasDerivAt (fun x : ℝ => x * (x - 2 * m)) (1 * (r - 2 * m) + r * 1) r :=
    (hasDerivAt_id r).mul ((hasDerivAt_id r).sub_const (2 * m))
  have hne : r * (r - 2 * m) ≠ 0 := mul_ne_zero hr h
  have h1 := (hden.inv hne).const_mul m
  convert h1 using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp
    ring

/-- The second derivative of the second profile: the rate of `2m e^{−2m/x} / x²` is
`(4m²/r⁴ − 4m/r³) e^{−2m/r}`. -/
theorem sigma_flux_profile_second (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 2 * m / x ^ 2 * Real.exp (-(2 * m) / x))
      ((4 * m ^ 2 / r ^ 4 - 4 * m / r ^ 3) * Real.exp (-(2 * m) / r)) r := by
  have h1 := (flux_profile_derivatives m r hr).2
  have h2 := (sigma_flux_profile m r hr).1
  have h := h1.mul h2
  convert h using 1
  field_simp
  ring

/-- The spatial geometry of the static profile as the effective metric of a scale configuration:
for the configuration `s = 2 √(2 m (r - 2 m))` over flat space, with the coefficient of the scale
direction equal to one, the derivative of the configuration is `√(2 m / (r - 2 m))`, and the radial
coefficient `1 + (∂ s)²` of the effective metric is `1 / (1 - 2 m / r)`. -/
theorem scale_configuration_profile (m r : ℝ) (hm : 0 < m) (hr : 2 * m < r) :
    HasDerivAt (fun x : ℝ => 2 * Real.sqrt (2 * m * (x - 2 * m)))
        (Real.sqrt (2 * m / (r - 2 * m))) r ∧
      1 + Real.sqrt (2 * m / (r - 2 * m)) ^ 2 = 1 / (1 - 2 * m / r) := by
  have hd : 0 < r - 2 * m := by linarith
  have hr0 : 0 < r := by linarith
  have hpos : 0 < 2 * m * (r - 2 * m) := by positivity
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => 2 * m * (x - 2 * m)) (2 * m) r := by
      simpa using ((hasDerivAt_id r).sub_const (2 * m)).const_mul (2 * m)
    have h3 := (h1.sqrt hpos.ne').const_mul 2
    convert h3 using 1
    have e1 : Real.sqrt (2 * m * (r - 2 * m)) = Real.sqrt (2 * m) * Real.sqrt (r - 2 * m) :=
      Real.sqrt_mul (by positivity) _
    have e2 : Real.sqrt (2 * m / (r - 2 * m)) = Real.sqrt (2 * m) / Real.sqrt (r - 2 * m) :=
      Real.sqrt_div (by positivity) _
    have s1 : 0 < Real.sqrt (2 * m) := Real.sqrt_pos.mpr (by positivity)
    have s2 : 0 < Real.sqrt (r - 2 * m) := Real.sqrt_pos.mpr hd
    have q1 : Real.sqrt (2 * m) * Real.sqrt (2 * m) = 2 * m := Real.mul_self_sqrt (by positivity)
    rw [e1, e2]
    field_simp
    nlinarith [q1]
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring

/-- The clock of the ambient geometry on the two configurations: with
`N (r, s) = 1 / √(1 + s² / (4 (r - 2 m)²))` the clock rate is one on the configuration `s = 0`, and
on the configuration `s = 2 √(2 m (r - 2 m))` its square is `1 - 2 m / r`, the reciprocal of the
radial coefficient of `scale_configuration_profile`. -/
theorem scale_configuration_clock (m r : ℝ) (hm : 0 < m) (hr : 2 * m < r) :
    1 / Real.sqrt (1 + (0 : ℝ) ^ 2 / (4 * (r - 2 * m) ^ 2)) = 1 ∧
      (1 / Real.sqrt (1 + (2 * Real.sqrt (2 * m * (r - 2 * m))) ^ 2 / (4 * (r - 2 * m) ^ 2))) ^ 2
        = 1 - 2 * m / r ∧
      (1 / Real.sqrt (1 + (2 * Real.sqrt (2 * m * (r - 2 * m))) ^ 2 / (4 * (r - 2 * m) ^ 2))) ^ 2
        * (1 / (1 - 2 * m / r)) = 1 := by
  have hd : 0 < r - 2 * m := by linarith
  have hr0 : 0 < r := by linarith
  have hu : 0 ≤ 2 * m * (r - 2 * m) := by positivity
  have hsq : (2 * Real.sqrt (2 * m * (r - 2 * m))) ^ 2 = 4 * (2 * m * (r - 2 * m)) := by
    rw [mul_pow, Real.sq_sqrt hu]
    norm_num
  have hA : 0 < 1 - 2 * m / r := by
    rw [sub_pos, div_lt_one hr0]
    exact hr
  have key : (1 / Real.sqrt (1 + (2 * Real.sqrt (2 * m * (r - 2 * m))) ^ 2
      / (4 * (r - 2 * m) ^ 2))) ^ 2 = 1 - 2 * m / r := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), hsq]
    field_simp
    ring
  refine ⟨by simp, key, ?_⟩
  rw [key]
  field_simp

/-- The product of the two reciprocal readings of a clock increment and a radial increment is the
local interval. -/
theorem reciprocal_readings_interval (c N q dt dr : ℝ) (hq : 0 ≤ q) :
    (c * N * dt + Real.sqrt q * dr) * (c * N * dt - Real.sqrt q * dr)
      = c ^ 2 * N ^ 2 * dt ^ 2 - q * dr ^ 2 := by
  have h := Real.sq_sqrt hq
  linear_combination (-(dr ^ 2)) * h

/-- The reciprocal scaling of the two readings keeps their product. -/
theorem reciprocal_scaling_invariant (σ U V : ℝ) :
    (Real.exp σ * U) * (Real.exp (-σ) * V) = U * V := by
  rw [Real.exp_neg]
  field_simp

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena
