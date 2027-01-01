import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian

/-!
# The kinematic and the gravitational branch in one spacetime-scale geometry

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.

* `interpolation_weight` — the weight that joins two slices lies between zero and one and takes the
  values zero and one on them.
* `interpolation_positive`, `interpolation_slices` — the convex combination of two positive
  quantities is positive, and on the two slices it is the first and the second.
* `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product` — the reciprocal scaling of the
  sum and the difference of two increments is the hyperbolic transformation of the increments and
  keeps the difference of their squares.
* `hyperbolic_compose`, `hyperbolic_inverse` — the transformations compose by addition of the
  parameter.
* `hyperbolic_generator`, `branch_constants` — the derivatives of the entries at zero; the two
  entries of the generator from the constants of the branch.
* `derived_rate` — the ratio of the increments of a line that is at rest in the first description.
* `phase_factor_derivative` — the derivative of a coefficient multiplied by the phase factor of a
  scale mode on a configuration.
* `rate_uncertainty`, `no_exact_rate` — the bound of the spreads of place and of the rate for a
  rate that is the momentum divided by the inertia; an exact rate is excluded.
* `group_rate_derivative` — the derivative of the group rate of the square-root branch.
* `carried_spread` — a spread is unchanged under an isometric correspondence.
* `static_density`, `static_form_reciprocal` — the determinant of the static form and the product
  of its temporal and radial coefficients.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Real

theorem interpolation_weight (s s₁ s₂ : ℝ) (h : s₁ ≠ s₂) :
    0 < (s - s₁) ^ 2 + (s - s₂) ^ 2 ∧
      0 ≤ (s - s₁) ^ 2 / ((s - s₁) ^ 2 + (s - s₂) ^ 2) ∧
      (s - s₁) ^ 2 / ((s - s₁) ^ 2 + (s - s₂) ^ 2) ≤ 1 ∧
      (s₁ - s₁) ^ 2 / ((s₁ - s₁) ^ 2 + (s₁ - s₂) ^ 2) = 0 ∧
      (s₂ - s₁) ^ 2 / ((s₂ - s₁) ^ 2 + (s₂ - s₂) ^ 2) = 1 := by
  have hpos : 0 < (s - s₁) ^ 2 + (s - s₂) ^ 2 := by
    by_contra hc
    have h1 : (s - s₁) ^ 2 = 0 := by nlinarith [sq_nonneg (s - s₁), sq_nonneg (s - s₂)]
    have h2 : (s - s₂) ^ 2 = 0 := by nlinarith [sq_nonneg (s - s₁), sq_nonneg (s - s₂)]
    have e1 : s = s₁ := by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1]
    have e2 : s = s₂ := by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2]
    exact h (e1.symm.trans e2)
  refine ⟨hpos, by positivity, ?_, by simp, ?_⟩
  · rw [div_le_one hpos]
    nlinarith [sq_nonneg (s - s₂)]
  · have hne : (s₂ - s₁) ^ 2 ≠ 0 := by
      have : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      positivity
    simp [hne]

theorem interpolation_positive (w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - w) * a + w * b := by
  rcases eq_or_lt_of_le hw0 with h | h
  · rw [← h]
    simpa using ha
  · have : 0 ≤ (1 - w) * a := mul_nonneg (by linarith) ha.le
    have : 0 < w * b := mul_pos h hb
    linarith

theorem interpolation_slices (a b : ℝ) :
    (1 - (0 : ℝ)) * a + 0 * b = a ∧ (1 - (1 : ℝ)) * a + 1 * b = b := by
  constructor <;> ring

theorem reciprocal_scaling_hyperbolic (σ y ξ : ℝ) :
    (exp σ * (y + ξ) + exp (-σ) * (y - ξ)) / 2 = cosh σ * y + sinh σ * ξ ∧
      (exp σ * (y + ξ) - exp (-σ) * (y - ξ)) / 2 = sinh σ * y + cosh σ * ξ := by
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

theorem reciprocal_scaling_product (σ y ξ : ℝ) :
    (exp σ * (y + ξ)) * (exp (-σ) * (y - ξ)) = y ^ 2 - ξ ^ 2 := by
  have h : exp σ * exp (-σ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (y + ξ) * (y - ξ) * h

theorem hyperbolic_compose (σ τ y ξ : ℝ) :
    cosh τ * (cosh σ * y + sinh σ * ξ) + sinh τ * (sinh σ * y + cosh σ * ξ)
        = cosh (σ + τ) * y + sinh (σ + τ) * ξ ∧
      sinh τ * (cosh σ * y + sinh σ * ξ) + cosh τ * (sinh σ * y + cosh σ * ξ)
        = sinh (σ + τ) * y + cosh (σ + τ) * ξ := by
  rw [Real.cosh_add, Real.sinh_add]
  constructor <;> ring

theorem hyperbolic_inverse (σ y ξ : ℝ) :
    cosh (-σ) * (cosh σ * y + sinh σ * ξ) + sinh (-σ) * (sinh σ * y + cosh σ * ξ) = y ∧
      sinh (-σ) * (cosh σ * y + sinh σ * ξ) + cosh (-σ) * (sinh σ * y + cosh σ * ξ) = ξ := by
  have h := Real.cosh_sq σ
  rw [Real.cosh_neg, Real.sinh_neg]
  constructor
  · linear_combination y * h
  · linear_combination ξ * h

theorem hyperbolic_generator (l c : ℝ) :
    HasDerivAt (fun a : ℝ => cosh (l * a)) 0 0 ∧
      HasDerivAt (fun a : ℝ => sinh (l * a) / c) (l / c) 0 ∧
      HasDerivAt (fun a : ℝ => c * sinh (l * a)) (l * c) 0 := by
  have hlin : HasDerivAt (fun a : ℝ => l * a) l 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul l
  have hc : HasDerivAt (fun a : ℝ => cosh (l * a)) (sinh (l * 0) * l) 0 :=
    (Real.hasDerivAt_cosh (l * 0)).comp 0 hlin
  have hs : HasDerivAt (fun a : ℝ => sinh (l * a)) (cosh (l * 0) * l) 0 :=
    (Real.hasDerivAt_sinh (l * 0)).comp 0 hlin
  refine ⟨?_, ?_, ?_⟩
  · simpa using hc
  · have := hs.div_const c
    simpa using this
  · have := hs.const_mul c
    simpa [mul_comm] using this

theorem branch_constants (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    sqrt (p * q) / sqrt (q / p) = p ∧ sqrt (p * q) * sqrt (q / p) = q := by
  have sp : 0 < sqrt p := Real.sqrt_pos.mpr hp
  have sq' : 0 < sqrt q := Real.sqrt_pos.mpr hq
  have e1 : sqrt (p * q) = sqrt p * sqrt q := Real.sqrt_mul hp.le q
  have e2 : sqrt (q / p) = sqrt q / sqrt p := Real.sqrt_div hq.le p
  have hpp : sqrt p * sqrt p = p := Real.mul_self_sqrt hp.le
  have hqq : sqrt q * sqrt q = q := Real.mul_self_sqrt hq.le
  rw [e1, e2]
  constructor
  · field_simp
    nlinarith [hpp]
  · field_simp
    nlinarith [hqq]

theorem derived_rate (σ c y : ℝ) (hy : y ≠ 0) (hc : c ≠ 0) :
    (sinh σ * y) / ((cosh σ * y) / c) = c * tanh σ := by
  have hch : cosh σ ≠ 0 := (Real.cosh_pos σ).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The dual of the reciprocal action: with `P_U = (p_Y + p_X) / 2`, `P_V = (p_Y - p_X) / 2` the
pairing with the two readings `U = Y + X`, `V = Y - X` is `p_Y Y + p_X X`; the action
`U' = e^σ U`, `V' = e^{-σ} V` keeps the pairing when `P_U' = e^{-σ} P_U`, `P_V' = e^σ P_V`; and
`4 P_U P_V = p_Y² - p_X²` is kept. -/
theorem dual_reciprocal_form (σ pY pX Y X : ℝ) :
    (pY + pX) / 2 * (Y + X) + (pY - pX) / 2 * (Y - X) = pY * Y + pX * X ∧
      (exp (-σ) * ((pY + pX) / 2)) * (exp σ * (Y + X))
          + (exp σ * ((pY - pX) / 2)) * (exp (-σ) * (Y - X)) = pY * Y + pX * X ∧
      4 * (exp (-σ) * ((pY + pX) / 2)) * (exp σ * ((pY - pX) / 2)) = pY ^ 2 - pX ^ 2 := by
  have h : exp σ * exp (-σ) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination ((pY + pX) / 2 * (Y + X) + (pY - pX) / 2 * (Y - X)) * h
  · linear_combination (pY + pX) * (pY - pX) * h

/-- The reciprocal relation of the static family as a local scale parameter: with
`e^{2σ} = q` the clock factor `e^{-σ}` and the length factor `e^σ` have product one, and their
squares are `1 / q` and `q`. -/
theorem static_reciprocal_parameter (q : ℝ) (hq : 0 < q) :
    exp (-(Real.log q / 2)) * exp (Real.log q / 2) = 1 ∧
      exp (Real.log q / 2) ^ 2 = q ∧ exp (-(Real.log q / 2)) ^ 2 = 1 / q := by
  have h1 : exp (Real.log q / 2) ^ 2 = q := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (Real.log q / 2) = Real.log q := by push_cast; ring
    rw [this, Real.exp_log hq]
  have h0 : exp (-(Real.log q / 2)) * exp (Real.log q / 2) = 1 := by
    rw [← Real.exp_add]; simp
  refine ⟨h0, h1, ?_⟩
  have hpos : 0 < exp (Real.log q / 2) := Real.exp_pos _
  have : exp (-(Real.log q / 2)) = 1 / exp (Real.log q / 2) := by
    rw [Real.exp_neg]; simp
  rw [this, div_pow, one_pow, h1]

/-- The passage from the flat to the static configuration is a reciprocal block on the pair of the
clock reading and the radial length reading: the product of the two is kept, and the difference of
their squares becomes `e^{-2σ} Y² - e^{2σ} X²`. -/
theorem configuration_reciprocal_block (σ Y X : ℝ) :
    (exp (-σ) * Y) * (exp σ * X) = Y * X ∧
      (exp (-σ) * Y) ^ 2 - (exp σ * X) ^ 2 = exp (-(2 * σ)) * Y ^ 2 - exp (2 * σ) * X ^ 2 := by
  have h : exp (-σ) * exp σ = 1 := by rw [← Real.exp_add]; simp
  have e1 : exp (-(2 * σ)) = exp (-σ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have e2 : exp (2 * σ) = exp σ ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine ⟨by linear_combination (Y * X) * h, ?_⟩
  rw [e1, e2]; ring

/-- That block does not keep the difference of the squares: it is not the action on the two
readings, which keeps it (`reciprocal_scaling_product`). -/
theorem configuration_block_changes_interval :
    ∃ σ Y X : ℝ, (exp (-σ) * Y) ^ 2 - (exp σ * X) ^ 2 ≠ Y ^ 2 - X ^ 2 := by
  refine ⟨Real.log 2, 1, 0, ?_⟩
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- A multiplication by a factor of modulus one keeps the modulus: the free evolution of an
amplitude in the spectral variable. -/
theorem spectral_evolution_modulus (t w : ℝ) (z : ℂ) :
    ‖Complex.exp (-(Complex.I * (t * w))) * z‖ = ‖z‖ := by
  have h : -(Complex.I * ((t : ℂ) * (w : ℂ))) = ((-(t * w) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phase_factor_derivative (κ : ℝ) (f φ : ℝ → ℂ) (f' φ' : ℂ) (x : ℝ)
    (hf : HasDerivAt f f' x) (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => Complex.exp (Complex.I * κ * f t) * φ t)
      (Complex.exp (Complex.I * κ * f x) * (φ' + Complex.I * κ * f' * φ x)) x := by
  have h1 : HasDerivAt (fun t => Complex.I * κ * f t) (Complex.I * κ * f') x :=
    hf.const_mul (Complex.I * κ)
  have h2 := (h1.cexp).mul hφ
  convert h2 using 1
  ring

end

section Spreads

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open AbstractPhysics.QuantumPhysics.QuantumMechanics

theorem rate_uncertainty (u w ψ : E) (a m : ℝ) (hm : 0 < m)
    (h : inner ℂ u w - inner ℂ w u = Complex.I * a * (‖ψ‖ ^ 2 : ℝ)) :
    |a| / m * ‖ψ‖ ^ 2 ≤ 2 * (‖u‖ * ‖((1 / m : ℝ) : ℂ) • w‖) := by
  have h0 := vector_uncertainty u w ψ a h
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
  have e : |a| / m * ‖ψ‖ ^ 2 = (|a| * ‖ψ‖ ^ 2) / m := by ring
  have e2 : 2 * (‖u‖ * (1 / m * ‖w‖)) = (2 * (‖u‖ * ‖w‖)) / m := by ring
  rw [e, e2]
  exact div_le_div_of_nonneg_right h0 hm.le

theorem no_exact_rate (u w ψ : E) (a : ℝ) (ha : a ≠ 0) (hψ : ψ ≠ 0)
    (h : inner ℂ u w - inner ℂ w u = Complex.I * a * (‖ψ‖ ^ 2 : ℝ)) : w ≠ 0 := by
  intro hw
  have h0 := vector_uncertainty u w ψ a h
  rw [hw, norm_zero, mul_zero, mul_zero] at h0
  have h1 : 0 < |a| * ‖ψ‖ ^ 2 := by
    have : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    positivity
  linarith

theorem carried_spread (U : E →ₗᵢ[ℂ] F) (x ψ : E) (a : ℂ) :
    ‖U x - a • U ψ‖ = ‖x - a • ψ‖ := by
  rw [← map_smul, ← map_sub, U.norm_map]

end Spreads

section Branch

open Real

theorem group_rate_derivative (c e P : ℝ) (he : 0 < e) :
    HasDerivAt (fun p : ℝ => c ^ 2 * p / sqrt (e ^ 2 + c ^ 2 * p ^ 2))
      (c ^ 2 * e ^ 2 / sqrt (e ^ 2 + c ^ 2 * P ^ 2) ^ 3) P := by
  have hpos : 0 < e ^ 2 + c ^ 2 * P ^ 2 := by positivity
  have hs : 0 < sqrt (e ^ 2 + c ^ 2 * P ^ 2) := Real.sqrt_pos.mpr hpos
  have hin : HasDerivAt (fun p : ℝ => e ^ 2 + c ^ 2 * p ^ 2) (c ^ 2 * (2 * P)) P := by
    have := ((hasDerivAt_pow 2 P).const_mul (c ^ 2)).const_add (e ^ 2)
    simpa using this
  have hsq := hin.sqrt hpos.ne'
  have hnum : HasDerivAt (fun p : ℝ => c ^ 2 * p) (c ^ 2) P := by
    simpa using (hasDerivAt_id P).const_mul (c ^ 2)
  have hdiv := hnum.div hsq hs.ne'
  convert hdiv using 1
  have hE : sqrt (e ^ 2 + c ^ 2 * P ^ 2) ^ 2 = e ^ 2 + c ^ 2 * P ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  nlinarith [hE]

/-- On a bounded set of momenta the derivative of the group rate is bounded below by its value at
the bound. -/
theorem rate_derivative_lower_bound (c e P Pm : ℝ) (he : 0 < e) (h : |P| ≤ Pm) :
    c ^ 2 * e ^ 2 / Real.sqrt (e ^ 2 + c ^ 2 * Pm ^ 2) ^ 3 ≤
      c ^ 2 * e ^ 2 / Real.sqrt (e ^ 2 + c ^ 2 * P ^ 2) ^ 3 := by
  have hP : P ^ 2 ≤ Pm ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
  have h1 : e ^ 2 + c ^ 2 * P ^ 2 ≤ e ^ 2 + c ^ 2 * Pm ^ 2 := by nlinarith [sq_nonneg c]
  have hs : Real.sqrt (e ^ 2 + c ^ 2 * P ^ 2) ≤ Real.sqrt (e ^ 2 + c ^ 2 * Pm ^ 2) :=
    Real.sqrt_le_sqrt h1
  have hpos : 0 < Real.sqrt (e ^ 2 + c ^ 2 * P ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : Real.sqrt (e ^ 2 + c ^ 2 * P ^ 2) ^ 3 ≤ Real.sqrt (e ^ 2 + c ^ 2 * Pm ^ 2) ^ 3 := by
    gcongr
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hpos 3) h3

/-- The commutator of place, `i a d/dP`, with a function of the momentum: on a differentiable
amplitude it is `i a` times the derivative of the function times the amplitude. -/
theorem rate_commutator (a : ℝ) (V φ : ℝ → ℂ) (V' φ' : ℂ) (P : ℝ)
    (hV : HasDerivAt V V' P) (hφ : HasDerivAt φ φ' P) :
    ∃ d : ℂ, HasDerivAt (fun p => V p * φ p) d P ∧
      Complex.I * a * d - V P * (Complex.I * a * φ') = Complex.I * a * V' * φ P := by
  refine ⟨V' * φ P + V P * φ', hV.mul hφ, ?_⟩
  ring

/-- The coefficients of the scalar operator of the static form: the density `c r² sin θ` times the
inverse radial coefficient `A`, divided by the density, is `A`; and the temporal coefficient is the
reciprocal of `c² A`. -/
theorem static_scalar_coefficients (c A r sθ : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) (hs : sθ ≠ 0)
    (hA : A ≠ 0) :
    (1 / (c * r ^ 2 * sθ)) * ((c * r ^ 2 * sθ) * A) = A ∧
      (1 / (c * r ^ 2 * sθ)) * ((c * r ^ 2 * sθ) * (1 / (c ^ 2 * A))) = 1 / (c ^ 2 * A) ∧
      (1 / (c * r ^ 2 * sθ)) * ((c * r ^ 2 * sθ) * (1 / r ^ 2)) = 1 / r ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The radial connection coefficient of the first-order operator on the static form: with
`a = √A`, half of `a' / a` is `A' / (4 A)`. -/
theorem static_connection_coefficient (A A' : ℝ) (hA : 0 < A) :
    (A' / (2 * Real.sqrt A)) / (2 * Real.sqrt A) = A' / (4 * A) := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have h : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  field_simp
  rw [h]
  ring

/-- Integration by parts for a variation that vanishes at the two ends: the step by which the
stationarity of a quadratic response with variable coefficients gives its equation. -/
theorem weighted_parts (a b : ℝ) (F F' v v' : ℝ → ℝ)
    (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hF' : IntervalIntegrable F' MeasureTheory.volume a b)
    (hv' : IntervalIntegrable v' MeasureTheory.volume a b)
    (ha : v a = 0) (hb : v b = 0) :
    ∫ x in a..b, F x * v' x = -∫ x in a..b, F' x * v x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv hF' hv'
  rw [h, ha, hb]
  ring

theorem static_density (c A r sθ : ℝ) (hA : A ≠ 0) :
    (c ^ 2 * A) * (1 / A) * r ^ 2 * (r ^ 2 * sθ ^ 2) = c ^ 2 * r ^ 4 * sθ ^ 2 := by
  field_simp

theorem static_form_reciprocal (c A : ℝ) (hA : A ≠ 0) : (c ^ 2 * A) * (1 / A) = c ^ 2 := by
  field_simp

end Branch

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
