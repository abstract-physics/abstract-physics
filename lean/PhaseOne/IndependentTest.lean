import Mathlib

/-!
# A calibrated rule of superposition compared with the field equation on other sources

Statements of the four papers of phase one:  Several are elementary
identities, named as such.

* `entropy_part_slow_body` — for a slow body with the energy `E₀ N + N c² p² / (2 E₀)` in a canonical state,
  the entropy as a function of the factor `N` is `-(3/2) log N` up to a constant, with derivative
  `-3 / (2 N)`: the rest energy does not enter the entropy.
* `rate_slow_body` — the derivative of the logarithm of the weighted number of states is `-(β E₀) - 3 / (2 N)`.
* `additive_account_agrees_linear` — `map_add` for two summands: if the field is an additive function of the
  source, the sum of two calibrated contributions is the field of the sum.
* `exact_exterior` — outside a round body the gradient `κ / √(r⁴ - κ²)` solves the exact radial equation
  `f' / √(1 + f'²) = κ / r²` of the model of note S15.
* `kernel_shortfall`, `kernel_ratio` — the first-order kernel `K / r²` is smaller than the exact gradient, and
  the square of their ratio is `r⁴ / (r⁴ - K²)`.
* `flux_additive` — an identity of fractions (`ring`).
* `gradient_not_additive`, `ratio_of_gradients`, `agreement_region` — two calibrated exact gradients at one
  place against the exact gradient of the double source.
* `mean_relative_displacement`, `variance_relative_displacement` — algebra of the separation of two probes
  and of its second moment, the moments being given (no expectation is formalized).
-/

namespace PhaseOne

theorem additive_account_agrees_linear {S F : Type*} [AddCommMonoid S] [AddCommMonoid F] (field : S →+ F)
    (s₁ s₂ : S) (c₁ c₂ : F) (h₁ : c₁ = field s₁) (h₂ : c₂ = field s₂) : c₁ + c₂ = field (s₁ + s₂) := by
  rw [h₁, h₂, map_add]

theorem exact_exterior (κ r : ℝ) (h : κ ^ 2 < r ^ 4) :
    (κ / Real.sqrt (r ^ 4 - κ ^ 2)) / Real.sqrt (1 + (κ / Real.sqrt (r ^ 4 - κ ^ 2)) ^ 2) = κ / r ^ 2 := by
  have hd : 0 < r ^ 4 - κ ^ 2 := sub_pos.mpr h
  have hs : 0 < Real.sqrt (r ^ 4 - κ ^ 2) := Real.sqrt_pos.mpr hd
  have hr2 : 0 < r ^ 2 := by
    have : 0 < r ^ 4 := lt_of_le_of_lt (sq_nonneg κ) h
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [h4] at this
    exact lt_of_le_of_ne (sq_nonneg r) (fun e => by rw [← e] at this; simp at this)
  have e1 : 1 + (κ / Real.sqrt (r ^ 4 - κ ^ 2)) ^ 2 = (r ^ 2 / Real.sqrt (r ^ 4 - κ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hd.le]
    field_simp
    ring
  rw [e1, Real.sqrt_sq (div_pos hr2 hs).le]
  field_simp

theorem flux_additive (κ₁ κ₂ r : ℝ) : κ₁ / r ^ 2 + κ₂ / r ^ 2 = (κ₁ + κ₂) / r ^ 2 := by ring

theorem gradient_not_additive (κ r : ℝ) (hκ : 0 < κ) (h : 4 * κ ^ 2 < r ^ 4) :
    κ / Real.sqrt (r ^ 4 - κ ^ 2) + κ / Real.sqrt (r ^ 4 - κ ^ 2)
      < 2 * κ / Real.sqrt (r ^ 4 - (2 * κ) ^ 2) := by
  have hd2 : 0 < r ^ 4 - (2 * κ) ^ 2 := by nlinarith
  have hlt : r ^ 4 - (2 * κ) ^ 2 < r ^ 4 - κ ^ 2 := by nlinarith
  have hs2 : 0 < Real.sqrt (r ^ 4 - (2 * κ) ^ 2) := Real.sqrt_pos.mpr hd2
  have hss : Real.sqrt (r ^ 4 - (2 * κ) ^ 2) < Real.sqrt (r ^ 4 - κ ^ 2) := Real.sqrt_lt_sqrt hd2.le hlt
  have e : κ / Real.sqrt (r ^ 4 - κ ^ 2) + κ / Real.sqrt (r ^ 4 - κ ^ 2) = 2 * κ / Real.sqrt (r ^ 4 - κ ^ 2) := by
    ring
  rw [e]
  exact div_lt_div_of_pos_left (by positivity) hs2 hss

theorem ratio_of_gradients (κ r : ℝ) (hκ : κ ≠ 0) (h : 4 * κ ^ 2 < r ^ 4) :
    ((2 * κ / Real.sqrt (r ^ 4 - (2 * κ) ^ 2)) / (2 * κ / Real.sqrt (r ^ 4 - κ ^ 2))) ^ 2
      = (r ^ 4 - κ ^ 2) / (r ^ 4 - 4 * κ ^ 2) := by
  have hd2 : 0 < r ^ 4 - (2 * κ) ^ 2 := by nlinarith
  have hd1 : 0 < r ^ 4 - κ ^ 2 := by nlinarith [sq_nonneg κ]
  have hs2 : Real.sqrt (r ^ 4 - (2 * κ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd2).ne'
  have hs1 : Real.sqrt (r ^ 4 - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
  have e : (2 * κ / Real.sqrt (r ^ 4 - (2 * κ) ^ 2)) / (2 * κ / Real.sqrt (r ^ 4 - κ ^ 2))
      = Real.sqrt (r ^ 4 - κ ^ 2) / Real.sqrt (r ^ 4 - (2 * κ) ^ 2) := by
    field_simp
  rw [e, div_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le]
  ring_nf

theorem agreement_region (κ r ε : ℝ) (hε : 0 < ε) (h : κ ^ 2 * (4 + 3 / ε) ≤ r ^ 4) (hκ : κ ≠ 0) :
    (r ^ 4 - κ ^ 2) / (r ^ 4 - 4 * κ ^ 2) - 1 ≤ ε := by
  have hk : 0 < κ ^ 2 := by positivity
  have h3 : κ ^ 2 * (3 / ε) ≤ r ^ 4 - 4 * κ ^ 2 := by nlinarith
  have hpos : 0 < r ^ 4 - 4 * κ ^ 2 := lt_of_lt_of_le (by positivity) h3
  have e : (r ^ 4 - κ ^ 2) / (r ^ 4 - 4 * κ ^ 2) - 1 = 3 * κ ^ 2 / (r ^ 4 - 4 * κ ^ 2) := by
    rw [div_sub_one hpos.ne']
    congr 1
    ring
  rw [e, div_le_iff₀ hpos]
  have : κ ^ 2 * (3 / ε) * ε = 3 * κ ^ 2 := by field_simp
  nlinarith

/-- Two probes released at the separation `d` with velocities `v₁`, `v₂` and accelerations `a₁`, `a₂`: the
separation after the time `t`, for every pair of velocities. -/
theorem mean_relative_displacement (d v₁ v₂ a₁ a₂ t : ℝ) :
    (d + v₁ * t + a₁ * t ^ 2 / 2) - (v₂ * t + a₂ * t ^ 2 / 2)
      = (d + (a₁ - a₂) * t ^ 2 / 2) + (v₁ - v₂) * t := by ring

/-- With independent velocities of mean zero and second moment `s` each, the second moment of the
fluctuating part `(v₁ - v₂) t` is `2 s t²` (the cross term has mean zero): the algebra of the moments. -/
theorem variance_relative_displacement (m11 m22 m12 s t : ℝ) (h11 : m11 = s) (h22 : m22 = s) (h12 : m12 = 0) :
    (m11 - 2 * m12 + m22) * t ^ 2 = 2 * s * t ^ 2 := by
  rw [h11, h22, h12]
  ring

theorem kernel_shortfall (K r : ℝ) (hK : 0 < K) (h : K ^ 2 < r ^ 4) :
    K / r ^ 2 < K / Real.sqrt (r ^ 4 - K ^ 2) := by
  have hd : 0 < r ^ 4 - K ^ 2 := sub_pos.mpr h
  have hs : 0 < Real.sqrt (r ^ 4 - K ^ 2) := Real.sqrt_pos.mpr hd
  have hr : Real.sqrt (r ^ 4 - K ^ 2) < r ^ 2 := by
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have hr2 : 0 < r ^ 2 := by
      have : 0 < r ^ 4 := lt_of_le_of_lt (sq_nonneg K) h
      rw [h4] at this
      exact lt_of_le_of_ne (sq_nonneg r) (fun e => by rw [← e] at this; simp at this)
    rw [Real.sqrt_lt' hr2]
    nlinarith [sq_pos_of_pos hK]
  exact div_lt_div_of_pos_left hK hs hr

theorem kernel_ratio (K r : ℝ) (hK : K ≠ 0) (h : K ^ 2 < r ^ 4) :
    ((K / Real.sqrt (r ^ 4 - K ^ 2)) / (K / r ^ 2)) ^ 2 = r ^ 4 / (r ^ 4 - K ^ 2) := by
  have hd : 0 < r ^ 4 - K ^ 2 := sub_pos.mpr h
  have hs : Real.sqrt (r ^ 4 - K ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hr4 : 0 < r ^ 4 := lt_of_le_of_lt (sq_nonneg K) h
  have hr : r ≠ 0 := fun e => by rw [e] at hr4; simp at hr4
  have e : (K / Real.sqrt (r ^ 4 - K ^ 2)) / (K / r ^ 2) = r ^ 2 / Real.sqrt (r ^ 4 - K ^ 2) := by
    field_simp
  rw [e, div_pow, Real.sq_sqrt hd.le]
  ring

/-- The logarithm of the weighted number of states of a slow body, as a function of the factor `N`. -/
theorem rate_slow_body (β E₀ N : ℝ) (hN : 0 < N) :
    HasDerivAt (fun x : ℝ => -(β * E₀ * x) - 3 / 2 * Real.log x) (-(β * E₀) - 3 / (2 * N)) N := by
  have h1 : HasDerivAt (fun x : ℝ => -(β * E₀ * x)) (-(β * E₀)) N := by
    have h0 : HasDerivAt (fun x : ℝ => -(β * E₀) * x) (-(β * E₀) * 1) N := (hasDerivAt_id N).const_mul _
    have e0 : (fun x : ℝ => -(β * E₀ * x)) = fun x : ℝ => -(β * E₀) * x := by funext x; ring
    rw [e0]
    simpa using h0
  have h2 : HasDerivAt (fun x : ℝ => 3 / 2 * Real.log x) (3 / 2 * N⁻¹) N :=
    (Real.hasDerivAt_log hN.ne').const_mul _
  have h := h1.sub h2
  convert h using 1
  field_simp

/-- The entropy (in units of the Boltzmann constant): the logarithm above plus `β` times the mean energy
`E₀ N + 3 / (2 β)`. The rest energy cancels and the derivative is `-3 / (2 N)`. -/
theorem entropy_part_slow_body (β E₀ N : ℝ) (hβ : β ≠ 0) (hN : 0 < N) :
    HasDerivAt (fun x : ℝ => (-(β * E₀ * x) - 3 / 2 * Real.log x) + β * (E₀ * x + 3 / (2 * β)))
      (-(3 / (2 * N))) N := by
  have e : (fun x : ℝ => (-(β * E₀ * x) - 3 / 2 * Real.log x) + β * (E₀ * x + 3 / (2 * β)))
      = fun x : ℝ => 3 / 2 - 3 / 2 * Real.log x := by
    funext x
    field_simp
    ring
  rw [e]
  have h2 : HasDerivAt (fun x : ℝ => 3 / 2 * Real.log x) (3 / 2 * N⁻¹) N :=
    (Real.hasDerivAt_log hN.ne').const_mul _
  have h := (hasDerivAt_const N (3 / 2 : ℝ)).sub h2
  convert h using 1
  field_simp
  ring

end PhaseOne
