import Mathlib
import ArithmeticTensor.ProductRealization
import ArithmeticTensor.Completions
import ArithmeticTensor.Evaluations
import ArithmeticTensor.Cycles
import ArithmeticTensor.Transfer
import ArithmeticTensor.ScaleModel
import ArithmeticTensor.LightMaterialsProblems
import ArithmeticTensor.Coverage
import ArithmeticTensor.CoverageCompletion
import ArithmeticTensor.CoverageRemainder

/-!
# Closing completions of statements of the topical paper on arithmetic tensor geometry

Steps of the paper that the other modules of `ArithmeticTensor` leave to the proofs by hand, by
statement. Where a theorem covers a special case or rests on a reading, its docstring says which.

* ATG.12.T02 — `rank_restriction_le_any_field`: the rank does not increase under restriction, for
  matrices of any shape over any field; `rank_unit_and_zero_any_field`: the rank of the unit and of zero.
* ATG.15.T01 — `entropyBits`, `entropyBits_eq`, `margin_for_D_base_two`: the uniform margin for (D)
  with logarithms to the base two.
* ATG.03.C04 — `rate_of_total_energy`: the rate of the total energy is the sum of the external
  powers.
* ATG.03.C06 (1) — `mulX`, `twoChannelSolution`, `differentiation_ne_multiplication`:
  differentiation and multiplication by `X` agree on the solution and are different maps.
* ATG.04.C02 — `nodal_planes_iff`: the nodal planes are exactly the planes `z = (j - 1/2) π / k`.
* ATG.07.C01 (2) — `MovesAlong`, `rates_are_derivatives_along_motion`: the rates of the six
  coordinates are their derivatives along a motion; `rotation_of_rates_on`: from the rates to the
  rotation on a set of parameters; `time_scale_turn_is_rotation`, `place_scale_turn_is_rotation`,
  `place_turn_is_rotation`: the three fields rotate the three planes;
  `place_turn_motion_exists`, `time_scale_turn_motion_exists`: motions of this kind exist;
  `six_coordinates_fix_point`: the six coordinates fix the point.
* ATG.10.C03 (3) — `conjugatesOfStep`, `window_strength_limits_complex_conjugates`,
  `window_strength_limits_number_field`: the two limits of the strength with real and complex
  conjugates of the step.
* ATG.10.C06 (4) — `IsLabelTwoThree`, `strengthTwoThree`, `isLabelTwoThree_mul`,
  `isLabelTwoThree_zpow`, `rate_determines_steps`, `strength_function_exists`,
  `strength_continuous_at_no_rate`: the strength of a conversion, as a function on the set of the
  rates, is continuous at none of its points.
* ATG.03.C08 — `loss_of_diagonal_tensor`, `loss_of_three_terms`: the formula of the loss of a
  diagonal tensor from the law of block sums.
* ATG.09.T04 — `opposite_law_unit_of_length`: (5) with the unit of length;
  `common_volume_scaling`, `term_of_two_charges_scaling`, `inverse_factor_law`: the factor of the
  measure and of the term in (2); `mode_weights_add`, `mode_weights_summable`: the weights of the
  modes add in (3).
* ATG.01.T04, ATG.16.C01 — `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_pure`,
  `regroupTensor_unique`, `regroupTensor_power`, `regroupTensor_restriction`: the regrouping by
  sites as a linear isomorphism of the tensor spaces.
* ATG.02.X02 (1) — `depthAtZero`, `depthAtZero_X`, `rational_functions_four_structures`: the four
  structures on the rational functions, in the readings stated.
* ATG.10.C04 — `golden_two_lines_infimum`, `silver_two_lines_infimum`: the infimum of the ratio
  of the two sides is one for every value of the norm that occurs.
-/

namespace ArithmeticTensor.CoverageClosing

open Filter Topology

/-! ## ATG.12.T02: the rank under restriction over any field -/

/-- ATG.12.T02, the rank under restriction, over any field: for matrices of any shape over any
field `K`, a restriction `L A R` of a matrix `A`, by a matrix on each side, does not have a larger
rank (the rank of a product is at most that of each factor). -/
theorem rank_restriction_le_any_field {K : Type*} [Field K] {m n m' n' : Type*} [Fintype m]
    [Fintype n] [Fintype m'] [Fintype n'] (L : Matrix m' m K) (A : Matrix m n K)
    (R : Matrix n n' K) : (L * A * R).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-! ## ATG.15.T01: the uniform margin with logarithms to the base two -/

/-- The entropy `h₂` of the three fractions `x`, `y`, `1 - x - y`, with logarithms to the base two
(the unit of ATG.15.T01), and with `0 log 0 = 0`. -/
noncomputable def entropyBits (x y : ℝ) : ℝ :=
  -(x * Real.logb 2 x) - y * Real.logb 2 y - (1 - x - y) * Real.logb 2 (1 - x - y)

/-- ATG.15.T01, the change of unit: the entropy to the base two is the entropy in natural
logarithms divided by `log 2`. -/
theorem entropyBits_eq (x y : ℝ) :
    entropyBits x y
      = (Real.negMulLog x + Real.negMulLog y + Real.negMulLog (1 - x - y)) / Real.log 2 := by
  simp only [entropyBits, Real.negMulLog, Real.logb]
  ring

/-- ATG.15.T01, the uniform margin in the units of the paper: let (D) be
`θ d ≤ α K_L + β K_G + Δ h₂(θ, α, β)`, `θ = 1 - α - β`, with `h₂` to the base two, `K_L, K_G ≥ 0`
and `Δ ≥ 0` (the half-perimeter). If (D) fails strictly at `(α, β)`, `α ≥ 0`, `α + β < 1`, then
there are `ℓ > α`, `u > β` with `ℓ + u < 1` and a margin `ε > 0` such that for all fractions
`0 ≤ p_L ≤ ℓ`, `0 ≤ p_G ≤ u` the inequality, divided by the main fraction `p_Z = 1 - p_L - p_G`,
fails by `ε`: `p_L K_L + p_G K_G + Δ h₂ + p_Z ε ≤ p_Z d`. -/
theorem margin_for_D_base_two {KL KG Δ α β d : ℝ} (hKL : 0 ≤ KL) (hKG : 0 ≤ KG) (hΔ : 0 ≤ Δ)
    (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hfail : α * KL + β * KG + Δ * entropyBits α β < (1 - α - β) * d) :
    ∃ ℓ u ε : ℝ, α < ℓ ∧ β < u ∧ ℓ + u < 1 ∧ 0 < ε ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ ℓ → 0 ≤ y → y ≤ u →
      x * KL + y * KG + Δ * entropyBits x y + (1 - x - y) * ε ≤ (1 - x - y) * d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ Δ / Real.log 2 := div_nonneg hΔ hl2.le
  have e : ∀ x y : ℝ, Δ * entropyBits x y
      = Δ / Real.log 2 * (Real.negMulLog x + Real.negMulLog y + Real.negMulLog (1 - x - y)) := by
    intro x y; rw [entropyBits_eq]; ring
  have hp : 0 < 1 - α - β := by linarith
  obtain ⟨ℓ, u, ε, h1, h2, h3, h4, h5⟩ := CoverageRemainder.margin_for_D (c := Δ / Real.log 2)
    (d := d) hKL hKG hc hα hαβ (by rw [div_lt_iff₀ hp, ← e]; linarith)
  refine ⟨ℓ, u, ε, h1, h2, h3, h4, fun x y hx hxl hy hyu => ?_⟩
  have hp' : 0 < 1 - x - y := by linarith
  have := h5 x y hx hxl hy hyu
  rw [← le_sub_iff_add_le, div_le_iff₀ hp', ← e] at this
  linarith

/-! ## ATG.03.C04: the rate of the total energy -/

/-- ATG.03.C04, the first conclusion: for finitely many stores with directed flows `J i j` and
external powers `P i`, if at the time `t` every store has the rate
`Ė_i = ∑_j (J_ji - J_ij) + P_i`, then the total energy `∑_i E_i` has at `t` the rate `∑_i P_i`. -/
theorem rate_of_total_energy {ι : Type*} [Fintype ι] (E P : ι → ℝ → ℝ) (J : ι → ι → ℝ → ℝ)
    (t : ℝ) (hE : ∀ i, HasDerivAt (E i) (∑ j, (J j i t - J i j t) + P i t) t) :
    HasDerivAt (fun s => ∑ i, E i s) (∑ i, P i t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hE i)
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib, ArithmeticTensor.internal_flows_cancel (fun i j => J i j t), zero_add]

/-! ## ATG.03.C06 (1): differentiation and multiplication are different maps -/

/-- ATG.03.C06: multiplication by `X = -iω σ_x` of a function of the time with values in the plane
of the two channels, `σ_x` exchanging the two components. -/
noncomputable def mulX (ω : ℝ) (φ : ℝ → ℂ × ℂ) : ℝ → ℂ × ℂ :=
  fun t => (-Complex.I * ω * (φ t).2, -Complex.I * ω * (φ t).1)

/-- ATG.03.C06: the solution `ψ(t) = cos(ωt)|10⟩ - i sin(ωt)|01⟩`, by its two components. -/
noncomputable def twoChannelSolution (ω : ℝ) : ℝ → ℂ × ℂ :=
  fun t => ((Real.cos (ω * t) : ℂ), -Complex.I * (Real.sin (ω * t) : ℂ))

/-- ATG.03.C06 (1): for `ω ≠ 0`, differentiation and multiplication by `X = -iω σ_x` agree on the
solution `ψ` (at every time, and as functions of the time), and they are different maps: there is a
differentiable function, the constant vector `|10⟩`, on which they differ. -/
theorem differentiation_ne_multiplication {ω : ℝ} (hω : ω ≠ 0) :
    (∀ t, HasDerivAt (twoChannelSolution ω) (mulX ω (twoChannelSolution ω) t) t) ∧
    (deriv (twoChannelSolution ω) = mulX ω (twoChannelSolution ω)) ∧
    ∃ φ : ℝ → ℂ × ℂ, Differentiable ℝ φ ∧ deriv φ ≠ mulX ω φ := by
  have key : ∀ t, HasDerivAt (twoChannelSolution ω) (mulX ω (twoChannelSolution ω) t) t := by
    intro t
    obtain ⟨hc, hs⟩ := ArithmeticTensor.two_channel_components ω t
    have hc' := hc.ofReal_comp
    have hs' := (hs.ofReal_comp).const_mul (-Complex.I)
    have := hc'.prodMk hs'
    refine this.congr_deriv ?_
    simp only [mulX, twoChannelSolution]
    ext
    · simp only [Complex.ofReal_neg, Complex.ofReal_mul]
      linear_combination (-(ω : ℂ) * (Real.sin (ω * t) : ℂ)) * Complex.I_sq
    · simp only [Complex.ofReal_mul]; ring
  refine ⟨key, funext fun t => (key t).deriv, fun _ => ((1 : ℂ), (0 : ℂ)), differentiable_const _, ?_⟩
  intro h
  have h0 := congrFun h 0
  have := congrArg Prod.snd h0
  simp [mulX, hω] at this

/-! ## ATG.04.C02: there are no other nodal planes -/

/-- ATG.04.C02, the nodal planes: for the standing wave `E = E₀ cos kz cos ωt` of the proof, with
`E₀ ≠ 0` and `k ≠ 0`, the field vanishes on the plane `z` at every time exactly when
`z = (j - 1/2) π / k` for an integer `j`: there are no other nodal planes. -/
theorem nodal_planes_iff {E0 k ω : ℝ} (hE : E0 ≠ 0) (hk : k ≠ 0) (z : ℝ) :
    (∀ t : ℝ, E0 * Real.cos (k * z) * Real.cos (ω * t) = 0)
      ↔ ∃ j : ℤ, z = ((j : ℝ) - 1 / 2) * Real.pi / k := by
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    have hc : Real.cos (k * z) = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hE
      · exact h1
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hc
    refine ⟨n + 1, ?_⟩
    field_simp
    push_cast
    linarith
  · rintro ⟨j, rfl⟩ t
    exact (CoverageRemainder.standing_wave_energies_between_nodal_planes (E0 := E0) (c := 1)
      (k := k) (κ := 1) (ω := ω) (ε := 1) one_ne_zero hk one_ne_zero (by norm_num) 0 0).1 j t

/-! ## ATG.07.C01 (2): the rates are derivatives along a motion, and the rotations -/

section ScaleTurns

open ScaleModel

/-- A motion along a field on a set of parameters: the curve `γ` in the coordinates
`(t, x, y, w, z)` of the scale model has at every parameter `φ` of `s` the field `ξ` at `γ φ` as its
derivative, component by component. -/
def MovesAlong (ξ : P → P) (γ : ℝ → P) (s : Set ℝ) : Prop :=
  ∀ φ ∈ s, HasDerivAt (fun r => (γ r).t) (ξ (γ φ)).t φ ∧ HasDerivAt (fun r => (γ r).x) (ξ (γ φ)).x φ ∧
    HasDerivAt (fun r => (γ r).y) (ξ (γ φ)).y φ ∧ HasDerivAt (fun r => (γ r).w) (ξ (γ φ)).w φ ∧
    HasDerivAt (fun r => (γ r).z) (ξ (γ φ)).z φ

/-- ATG.07.C01 (2), the rates as derivatives: along a motion `γ` of any field `ξ`, at a parameter at
which `z ≠ 0`, the six coordinates `U = uz/z`, `T = t/z`, `X_i = x_i/z`, `V = vz/z` have as their
derivatives the rates `rate` written by the rule of the quotient, with `duz` and `dvz` the rates of
`U z` and `V z` (the rule of the chain). These are the rates that `H_turns`, `K_turns`, `J_turns`
and `U_V_unchanged_under_place_turn` evaluate. -/
theorem rates_are_derivatives_along_motion (ξ : P → P) (γ : ℝ → P) {s : Set ℝ}
    (hγ : MovesAlong ξ γ s) {φ : ℝ} (hφ : φ ∈ s) (hz : (γ φ).z ≠ 0) :
    HasDerivAt (fun r => uz (γ r) / (γ r).z)
      (rate (uz (γ φ)) (duz (γ φ) (ξ (γ φ))) (γ φ).z (ξ (γ φ)).z) φ ∧
    HasDerivAt (fun r => (γ r).t / (γ r).z) (rate (γ φ).t (ξ (γ φ)).t (γ φ).z (ξ (γ φ)).z) φ ∧
    HasDerivAt (fun r => (γ r).x / (γ r).z) (rate (γ φ).x (ξ (γ φ)).x (γ φ).z (ξ (γ φ)).z) φ ∧
    HasDerivAt (fun r => (γ r).y / (γ r).z) (rate (γ φ).y (ξ (γ φ)).y (γ φ).z (ξ (γ φ)).z) φ ∧
    HasDerivAt (fun r => (γ r).w / (γ r).z) (rate (γ φ).w (ξ (γ φ)).w (γ φ).z (ξ (γ φ)).z) φ ∧
    HasDerivAt (fun r => vz (γ r) / (γ r).z)
      (rate (vz (γ φ)) (dvz (γ φ) (ξ (γ φ))) (γ φ).z (ξ (γ φ)).z) φ := by
  obtain ⟨ht, hx, hy, hw, hzd⟩ := hγ φ hφ
  have hu : HasDerivAt (fun r => uz (γ r)) (duz (γ φ) (ξ (γ φ))) φ := by
    have h := ((((((hasDerivAt_const φ (1 : ℝ)).sub (ht.pow 2)).add (hx.pow 2)).add (hy.pow 2)).add
      (hw.pow 2)).add (hzd.pow 2)).div_const 2
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp only [duz]; ring
    · simp only [uz, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  have hv : HasDerivAt (fun r => vz (γ r)) (dvz (γ φ) (ξ (γ φ))) φ := by
    have h := ((((((hasDerivAt_const φ (1 : ℝ)).add (ht.pow 2)).sub (hx.pow 2)).sub (hy.pow 2)).sub
      (hw.pow 2)).sub (hzd.pow 2)).div_const 2
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp only [dvz]; ring
    · simp only [vz, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  exact ⟨hu.div hzd hz, ht.div hzd hz, hx.div hzd hz, hy.div hzd hz, hw.div hzd hz, hv.div hzd hz⟩

/-- ATG.07.C01 (2), from the rates to the rotation on a set of parameters: two functions with the
rates `U̇ = -T`, `Ṫ = U` at every parameter of an open connected set `s` that contains zero are, at
every `φ` of `s`, the rotation by the angle `φ` of their values at zero. With `s` the whole line
this is `rotation_of_rates`. -/
theorem rotation_of_rates_on {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h0 : (0 : ℝ) ∈ s) (U T : ℝ → ℝ) (hU : ∀ φ ∈ s, HasDerivAt U (-T φ) φ)
    (hT : ∀ φ ∈ s, HasDerivAt T (U φ) φ) {φ : ℝ} (hφ : φ ∈ s) :
    U φ = Real.cos φ * U 0 - Real.sin φ * T 0 ∧ T φ = Real.sin φ * U 0 + Real.cos φ * T 0 := by
  have hf : ∀ x ∈ s, HasDerivAt (fun x => Real.cos x * U x + Real.sin x * T x) 0 x := by
    intro x hx
    have h := ((Real.hasDerivAt_cos x).mul (hU x hx)).add ((Real.hasDerivAt_sin x).mul (hT x hx))
    exact h.congr_deriv (by ring)
  have hg : ∀ x ∈ s, HasDerivAt (fun x => -Real.sin x * U x + Real.cos x * T x) 0 x := by
    intro x hx
    have h := (((Real.hasDerivAt_sin x).neg).mul (hU x hx)).add
      ((Real.hasDerivAt_cos x).mul (hT x hx))
    exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hf0 := hs.is_const_of_deriv_eq_zero hs'
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hf x hx).deriv)
    hφ h0
  have hg0 := hs.is_const_of_deriv_eq_zero hs'
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hg x hx).deriv)
    hφ h0
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
    at hf0 hg0
  have hcs := Real.sin_sq_add_cos_sq φ
  constructor
  · rw [← hf0, ← hg0]; linear_combination (-U φ) * hcs
  · rw [← hf0, ← hg0]; linear_combination (-T φ) * hcs

private theorem const_on {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (f : ℝ → ℝ) (hf : ∀ φ ∈ s, HasDerivAt f 0 φ) {φ : ℝ} (hφ : φ ∈ s) : f φ = f 0 :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hf x hx).deriv)
    hφ h0

/-- ATG.07.C01 (2), the field `T_ts`: along a motion of `T_ts` (the field `H`) that stays in the
model (`z ≠ 0`) for the parameters of an open connected set `s` containing zero, the coordinates
`(U, T)` are turned by the angle `φ`, and `X₁, X₂, X₃, V` do not change: the field is the rotation
of the plane `(U, T)` of the quadric. -/
theorem time_scale_turn_is_rotation {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h0 : (0 : ℝ) ∈ s) (γ : ℝ → P) (hγ : MovesAlong H γ s) (hz : ∀ φ ∈ s, (γ φ).z ≠ 0)
    {φ : ℝ} (hφ : φ ∈ s) :
    uz (γ φ) / (γ φ).z
        = Real.cos φ * (uz (γ 0) / (γ 0).z) - Real.sin φ * ((γ 0).t / (γ 0).z) ∧
    (γ φ).t / (γ φ).z
        = Real.sin φ * (uz (γ 0) / (γ 0).z) + Real.cos φ * ((γ 0).t / (γ 0).z) ∧
    (γ φ).x / (γ φ).z = (γ 0).x / (γ 0).z ∧ (γ φ).y / (γ φ).z = (γ 0).y / (γ 0).z ∧
    (γ φ).w / (γ φ).z = (γ 0).w / (γ 0).z ∧ vz (γ φ) / (γ φ).z = vz (γ 0) / (γ 0).z := by
  have hd := fun ψ (hψ : ψ ∈ s) => rates_are_derivatives_along_motion H γ hγ hψ (hz ψ hψ)
  have hr := fun ψ (hψ : ψ ∈ s) => H_turns (γ ψ) (hz ψ hψ)
  have hrot := rotation_of_rates_on hs hs' h0 (fun r => uz (γ r) / (γ r).z)
    (fun r => (γ r).t / (γ r).z)
    (fun ψ hψ => (hd ψ hψ).1.congr_deriv (hr ψ hψ).2.1)
    (fun ψ hψ => (hd ψ hψ).2.1.congr_deriv (hr ψ hψ).1) hφ
  refine ⟨hrot.1, hrot.2, ?_, ?_, ?_, ?_⟩
  · exact const_on hs hs' h0 (fun r => (γ r).x / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.1.congr_deriv (hr ψ hψ).2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => (γ r).y / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.1.congr_deriv (hr ψ hψ).2.2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => (γ r).w / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.2.1.congr_deriv (hr ψ hψ).2.2.2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => vz (γ r) / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.2.2.congr_deriv (hr ψ hψ).2.2.2.2.2) hφ

/-- ATG.07.C01 (2), the field `T_xs`: along a motion of `T_xs` (the field `K`) that stays in the
model for the parameters of an open connected set `s` containing zero, the coordinates `(V, X₁)`
are turned by the angle `φ`, and `T, X₂, X₃, U` do not change: the field is the rotation of the
plane `(X₁, V)` of the quadric. -/
theorem place_scale_turn_is_rotation {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h0 : (0 : ℝ) ∈ s) (γ : ℝ → P) (hγ : MovesAlong K γ s) (hz : ∀ φ ∈ s, (γ φ).z ≠ 0)
    {φ : ℝ} (hφ : φ ∈ s) :
    vz (γ φ) / (γ φ).z
        = Real.cos φ * (vz (γ 0) / (γ 0).z) - Real.sin φ * ((γ 0).x / (γ 0).z) ∧
    (γ φ).x / (γ φ).z
        = Real.sin φ * (vz (γ 0) / (γ 0).z) + Real.cos φ * ((γ 0).x / (γ 0).z) ∧
    (γ φ).t / (γ φ).z = (γ 0).t / (γ 0).z ∧ (γ φ).y / (γ φ).z = (γ 0).y / (γ 0).z ∧
    (γ φ).w / (γ φ).z = (γ 0).w / (γ 0).z ∧ uz (γ φ) / (γ φ).z = uz (γ 0) / (γ 0).z := by
  have hd := fun ψ (hψ : ψ ∈ s) => rates_are_derivatives_along_motion K γ hγ hψ (hz ψ hψ)
  have hr := fun ψ (hψ : ψ ∈ s) => K_turns (γ ψ) (hz ψ hψ)
  have hrot := rotation_of_rates_on hs hs' h0 (fun r => vz (γ r) / (γ r).z)
    (fun r => (γ r).x / (γ r).z)
    (fun ψ hψ => (hd ψ hψ).2.2.2.2.2.congr_deriv (hr ψ hψ).2.1)
    (fun ψ hψ => (hd ψ hψ).2.2.1.congr_deriv (hr ψ hψ).1) hφ
  refine ⟨hrot.1, hrot.2, ?_, ?_, ?_, ?_⟩
  · exact const_on hs hs' h0 (fun r => (γ r).t / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.1.congr_deriv (hr ψ hψ).2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => (γ r).y / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.1.congr_deriv (hr ψ hψ).2.2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => (γ r).w / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.2.1.congr_deriv (hr ψ hψ).2.2.2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => uz (γ r) / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).1.congr_deriv (hr ψ hψ).2.2.2.2.2) hφ

/-- ATG.07.C01 (2), the field `T_x`: along a motion of `T_x` (the field `J`) that stays in the
model for the parameters of an open connected set `s` containing zero, the coordinates `(X₂, X₃)`
are turned by the angle `φ`, and `T, X₁, U, V` do not change: the field is the rotation of the
plane `(X₂, X₃)` of the quadric. -/
theorem place_turn_is_rotation {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h0 : (0 : ℝ) ∈ s) (γ : ℝ → P) (hγ : MovesAlong J γ s) (hz : ∀ φ ∈ s, (γ φ).z ≠ 0)
    {φ : ℝ} (hφ : φ ∈ s) :
    (γ φ).y / (γ φ).z
        = Real.cos φ * ((γ 0).y / (γ 0).z) - Real.sin φ * ((γ 0).w / (γ 0).z) ∧
    (γ φ).w / (γ φ).z
        = Real.sin φ * ((γ 0).y / (γ 0).z) + Real.cos φ * ((γ 0).w / (γ 0).z) ∧
    (γ φ).t / (γ φ).z = (γ 0).t / (γ 0).z ∧ (γ φ).x / (γ φ).z = (γ 0).x / (γ 0).z ∧
    uz (γ φ) / (γ φ).z = uz (γ 0) / (γ 0).z ∧ vz (γ φ) / (γ φ).z = vz (γ 0) / (γ 0).z := by
  have hd := fun ψ (hψ : ψ ∈ s) => rates_are_derivatives_along_motion J γ hγ hψ (hz ψ hψ)
  have hr := fun ψ (hψ : ψ ∈ s) => J_turns (γ ψ) (hz ψ hψ)
  have hr' := fun ψ => CoverageCompletion.U_V_unchanged_under_place_turn (γ ψ)
  have hrot := rotation_of_rates_on hs hs' h0 (fun r => (γ r).y / (γ r).z)
    (fun r => (γ r).w / (γ r).z)
    (fun ψ hψ => (hd ψ hψ).2.2.2.1.congr_deriv (hr ψ hψ).1)
    (fun ψ hψ => (hd ψ hψ).2.2.2.2.1.congr_deriv (hr ψ hψ).2.1) hφ
  refine ⟨hrot.1, hrot.2, ?_, ?_, ?_, ?_⟩
  · exact const_on hs hs' h0 (fun r => (γ r).t / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.1.congr_deriv (hr ψ hψ).2.2.1) hφ
  · exact const_on hs hs' h0 (fun r => (γ r).x / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.1.congr_deriv (hr ψ hψ).2.2.2) hφ
  · exact const_on hs hs' h0 (fun r => uz (γ r) / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).1.congr_deriv (hr' ψ).1) hφ
  · exact const_on hs hs' h0 (fun r => vz (γ r) / (γ r).z)
      (fun ψ hψ => (hd ψ hψ).2.2.2.2.2.congr_deriv (hr' ψ).2) hφ

/-- ATG.07.C01: through every point there is a motion of `T_x` for all parameters, and it keeps
`z`; so the conditions of `place_turn_is_rotation` are met with `s` the whole line at every point
of the model. -/
theorem place_turn_motion_exists (p : P) :
    ∃ γ : ℝ → P, γ 0 = p ∧ MovesAlong J γ Set.univ ∧ ∀ φ, (γ φ).z = p.z := by
  refine ⟨fun φ => ⟨p.t, p.x, Real.cos φ * p.y - Real.sin φ * p.w,
    Real.sin φ * p.y + Real.cos φ * p.w, p.z⟩, by ext <;> simp, fun φ _ => ?_, fun _ => rfl⟩
  refine ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, hasDerivAt_const _ _⟩
  · have h := ((Real.hasDerivAt_cos φ).mul_const p.y).sub ((Real.hasDerivAt_sin φ).mul_const p.w)
    exact h.congr_deriv (by simp only [J]; ring)
  · have h := ((Real.hasDerivAt_sin φ).mul_const p.y).add ((Real.hasDerivAt_cos φ).mul_const p.w)
    exact h.congr_deriv (by simp only [J]; ring)

/-- ATG.07.C01: a motion of `T_ts` through the point `t = 0`, `x = 0`, `z = 1` of the model, for
the parameters between `-π/2` and `π/2`, on which it stays in the model: the conditions of
`time_scale_turn_is_rotation` are met on this interval. -/
theorem time_scale_turn_motion_exists :
    ∃ γ : ℝ → P, γ 0 = ⟨0, 0, 0, 0, 1⟩ ∧
      MovesAlong H γ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (γ φ).z ≠ 0 := by
  refine ⟨fun φ => ⟨Real.tan φ, 0, 0, 0, (Real.cos φ)⁻¹⟩, by ext <;> simp, fun φ hφ => ?_,
    fun φ hφ => inv_ne_zero (Real.cos_pos_of_mem_Ioo hφ).ne'⟩
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Real.hasDerivAt_tan hc).congr_deriv ?_
    simp only [H, Real.tan_eq_sin_div_cos]
    have := Real.sin_sq_add_cos_sq φ
    field_simp
    linarith
  · simpa [H] using hasDerivAt_const φ (0 : ℝ)
  · simpa [H] using hasDerivAt_const φ (0 : ℝ)
  · simpa [H] using hasDerivAt_const φ (0 : ℝ)
  · refine ((Real.hasDerivAt_cos φ).inv hc).congr_deriv ?_
    simp only [H, Real.tan_eq_sin_div_cos]
    field_simp

end ScaleTurns

/-! ## ATG.10.C03 (3): complex conjugates of the step -/

section ComplexConjugates

open MeasureTheory FourierTransform

variable {r s : ℕ}

/-- The conjugates of the label `c₀ y b^{3n}` as a point of the space of the conjugates
`ℝ^r × ℂ^s = ℝ^{r+2s}`: at the `r` real conjugates the real numbers `yᵢ bᵢ^{3n}`, and at the `s`
complex conjugates the real and the imaginary part of the complex numbers `yⱼ bⱼ^{3n}`. -/
noncomputable def conjugatesOfStep (y b : Fin r → ℝ) (yc bc : Fin s → ℂ) (n : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)) :=
  WithLp.toLp 2 (Sum.elim (fun i => y i * b i ^ (3 * n))
    (Sum.elim (fun j => (yc j * bc j ^ (3 * n)).re) (fun j => (yc j * bc j ^ (3 * n)).im)))

/-- ATG.10.C03 (3), with complex conjugates of the step: let the window in the space of the
conjugates `ℝ^r × ℂ^s` be given by an integrable weight `g` with an integral other than zero (a
bounded window that is not negative, of bounded support and of positive measure is of this kind),
and let the strength be the size of the transform of the window at the conjugates of the label
over its measure. For the labels `c₀ y b^{3n}` with the real conjugates `yᵢ bᵢ^{3n}` and the complex
conjugates `yⱼ bⱼ^{3n}`: if all conjugates of the step, real and complex, are smaller than one in
size, the strength tends to one; if one of them is larger than one, at a conjugate at which that
of `y` is not zero, the strength tends to zero. The step need not be a unit. -/
theorem window_strength_limits_complex_conjugates
    (g : EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)) → ℝ) (hg : Integrable g)
    (hg0 : ∫ v, g v ≠ 0) (y b : Fin r → ℝ) (yc bc : Fin s → ℂ) :
    ((∀ i, |b i| < 1) → (∀ j, ‖bc j‖ < 1) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ)) (conjugatesOfStep y b yc bc n)‖ / |∫ v, g v|)
        atTop (𝓝 1)) ∧
    (((∃ i, 1 < |b i| ∧ y i ≠ 0) ∨ (∃ j, 1 < ‖bc j‖ ∧ yc j ≠ 0)) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ)) (conjugatesOfStep y b yc bc n)‖ / |∫ v, g v|)
        atTop (𝓝 0)) := by
  have hgc : Integrable fun v => (g v : ℂ) := hg.ofReal
  have hcont : Continuous (𝓕 (fun v => (g v : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgc
  have h0 : 𝓕 (fun v => (g v : ℂ)) 0 = ((∫ v, g v : ℝ) : ℂ) := by
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    exact integral_ofReal
  have habs : 0 < |∫ v, g v| := abs_pos.mpr hg0
  have hRL : Tendsto (𝓕 (fun v => (g v : ℂ))) (Filter.cocompact _) (𝓝 0) := by
    have := tendsto_integral_exp_inner_smul_cocompact
      (V := EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s))) (fun v => (g v : ℂ))
    refine this.congr fun w => ?_
    rw [Real.fourier_eq]
  have part1 : ∀ z : ℕ → EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)), Tendsto z atTop (𝓝 0) →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 1) := by
    intro z hz
    have h1 := ((hcont.tendsto 0).comp hz).norm.div_const |∫ v, g v|
    rw [h0, Complex.norm_real, Real.norm_eq_abs, div_self habs.ne'] at h1
    exact h1
  have part2 : ∀ z : ℕ → EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)),
      Tendsto (fun n => ‖z n‖) atTop atTop →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 0) := by
    intro z hz
    have hz' : Tendsto z atTop (Filter.cocompact _) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      exact hz
    have h1 := (hRL.comp hz').norm.div_const |∫ v, g v|
    simpa using h1
  refine ⟨fun hb hbc => part1 _ ?_, fun h => part2 _ ?_⟩
  · -- every conjugate tends to zero
    have hc : ∀ j, Tendsto (fun n : ℕ => yc j * bc j ^ (3 * n)) atTop (𝓝 0) := by
      intro j
      have h3 : ‖bc j ^ 3‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hbc j) (by norm_num)
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3).const_mul (yc j)
      simpa [pow_mul] using this
    have hpi : Tendsto (fun n : ℕ => (Sum.elim (fun i => y i * b i ^ (3 * n))
        (Sum.elim (fun j => (yc j * bc j ^ (3 * n)).re) (fun j => (yc j * bc j ^ (3 * n)).im)) :
        Fin r ⊕ (Fin s ⊕ Fin s) → ℝ)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      rintro (i | j | j)
      · have h3 : |b i ^ 3| < 1 := by
          rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (hb i) (by norm_num)
        have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h3).const_mul (y i)
        simpa [pow_mul] using this
      · have := (Complex.continuous_re.tendsto 0).comp (hc j)
        simpa [Function.comp_def] using this
      · have := (Complex.continuous_im.tendsto 0).comp (hc j)
        simpa [Function.comp_def] using this
    have := (PiLp.continuous_toLp 2 (fun _ : Fin r ⊕ (Fin s ⊕ Fin s) => ℝ)).tendsto 0 |>.comp hpi
    simp only [Function.comp_def, WithLp.toLp_zero] at this
    exact this
  · rcases h with ⟨i, hi, hy⟩ | ⟨j, hj, hy⟩
    · have hgrow : Tendsto (fun n : ℕ => |y i| * (|b i| ^ 3) ^ n) atTop atTop := by
        have h3 : 1 < |b i| ^ 3 := one_lt_pow₀ hi (by norm_num)
        exact (tendsto_pow_atTop_atTop_of_one_lt h3).const_mul_atTop (abs_pos.mpr hy)
      refine tendsto_atTop_mono (fun n => ?_) hgrow
      have := PiLp.norm_apply_le (conjugatesOfStep y b yc bc n) (Sum.inl i)
      simpa [conjugatesOfStep, abs_mul, abs_pow, pow_mul] using this
    · have hgrow : Tendsto (fun n : ℕ => ‖yc j‖ * (‖bc j‖ ^ 3) ^ n / 2) atTop atTop := by
        have h3 : 1 < ‖bc j‖ ^ 3 := one_lt_pow₀ hj (by norm_num)
        exact ((tendsto_pow_atTop_atTop_of_one_lt h3).const_mul_atTop
          (norm_pos_iff.mpr hy)).atTop_div_const (by norm_num)
      refine tendsto_atTop_mono (fun n => ?_) hgrow
      have h1 := PiLp.norm_apply_le (conjugatesOfStep y b yc bc n) (Sum.inr (Sum.inl j))
      have h2 := PiLp.norm_apply_le (conjugatesOfStep y b yc bc n) (Sum.inr (Sum.inr j))
      simp only [conjugatesOfStep, Sum.elim_inr, Sum.elim_inl, Real.norm_eq_abs] at h1 h2
      have h3 := Complex.norm_le_abs_re_add_abs_im (yc j * bc j ^ (3 * n))
      rw [norm_mul, norm_pow, pow_mul] at h3
      change _ ≤ ‖conjugatesOfStep y b yc bc n‖ at h1
      change _ ≤ ‖conjugatesOfStep y b yc bc n‖ at h2
      show ‖yc j‖ * (‖bc j‖ ^ 3) ^ n / 2 ≤ ‖conjugatesOfStep y b yc bc n‖
      linarith

/-- ATG.10.C03 (3), for a label and a step in a field: let `y ≠ 0` and the step `b` lie in a field
`K`, with `r` embeddings into the real and `s` into the complex numbers as the conjugates in the
space of the window. The conjugates of the labels `y b^{3n}` are those of `conjugatesOfStep`, and
the conjugates of `y` are not zero: if all conjugates of the step are smaller than one in size, the
strength tends to one; if one is larger than one, it tends to zero. -/
theorem window_strength_limits_number_field {K : Type*} [Field K]
    (ρ : Fin r → K →+* ℝ) (σ : Fin s → K →+* ℂ)
    (g : EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)) → ℝ) (hg : Integrable g)
    (hg0 : ∫ v, g v ≠ 0) (y b : K) (hy : y ≠ 0) :
    ((∀ i, |ρ i b| < 1) → (∀ j, ‖σ j b‖ < 1) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ)) (WithLp.toLp 2
          (Sum.elim (fun i => ρ i (y * b ^ (3 * n)))
            (Sum.elim (fun j => (σ j (y * b ^ (3 * n))).re)
              (fun j => (σ j (y * b ^ (3 * n))).im))))‖ / |∫ v, g v|) atTop (𝓝 1)) ∧
    (((∃ i, 1 < |ρ i b|) ∨ (∃ j, 1 < ‖σ j b‖)) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ)) (WithLp.toLp 2
          (Sum.elim (fun i => ρ i (y * b ^ (3 * n)))
            (Sum.elim (fun j => (σ j (y * b ^ (3 * n))).re)
              (fun j => (σ j (y * b ^ (3 * n))).im))))‖ / |∫ v, g v|) atTop (𝓝 0)) := by
  have e : ∀ n : ℕ, (WithLp.toLp 2
      (Sum.elim (fun i => ρ i (y * b ^ (3 * n)))
        (Sum.elim (fun j => (σ j (y * b ^ (3 * n))).re) (fun j => (σ j (y * b ^ (3 * n))).im))) :
        EuclideanSpace ℝ (Fin r ⊕ (Fin s ⊕ Fin s)))
      = conjugatesOfStep (fun i => ρ i y) (fun i => ρ i b) (fun j => σ j y) (fun j => σ j b) n := by
    intro n
    simp only [conjugatesOfStep, map_mul, map_pow]
  simp only [e]
  have h := window_strength_limits_complex_conjugates g hg hg0 (fun i => ρ i y) (fun i => ρ i b)
    (fun j => σ j y) (fun j => σ j b)
  refine ⟨h.1, fun hb => h.2 ?_⟩
  rcases hb with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, hi, (map_ne_zero (ρ i)).mpr hy⟩
  · exact Or.inr ⟨j, hj, (map_ne_zero (σ j)).mpr hy⟩

end ComplexConjugates

/-! ## ATG.10.C06 (4): the strength is continuous at no rate -/

section LatticeOfSteps

/-- The labels of the order of the primes two and three (ATG.10.C05, ATG.10.C06): the fractions
whose denominator is made of these two primes. -/
def IsLabelTwoThree (q : ℚ) : Prop := ∃ (m : ℤ) (i j : ℕ), q = m / (2 ^ i * 3 ^ j)

/-- The strength of ATG.10.C05 (2) for the order of the primes two and three: zero at a label that
is not a fraction with a denominator made of the two primes, and for such fractions the product of
`1 / max(1, |q|_p)` over the two primes. -/
noncomputable def strengthTwoThree (q : ℚ) : ℚ :=
  open Classical in
  if IsLabelTwoThree q then 1 / (max 1 (padicNorm 2 q) * max 1 (padicNorm 3 q)) else 0

/-- The product of two labels of the order of the primes two and three is a label of it. -/
theorem isLabelTwoThree_mul {q r : ℚ} (hq : IsLabelTwoThree q) (hr : IsLabelTwoThree r) :
    IsLabelTwoThree (q * r) := by
  obtain ⟨m, i, j, rfl⟩ := hq
  obtain ⟨m', i', j', rfl⟩ := hr
  refine ⟨m * m', i + i', j + j', ?_⟩
  push_cast
  rw [pow_add, pow_add]
  field_simp

/-- The factors `8^a 27^b` of the labels along the lattice of steps, with steps of both signs, are
labels of the order of the primes two and three. -/
theorem isLabelTwoThree_zpow (a b : ℤ) : IsLabelTwoThree ((8 : ℚ) ^ a * 27 ^ b) := by
  have h8 : ∀ a : ℤ, IsLabelTwoThree ((8 : ℚ) ^ a) := by
    intro a
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · exact ⟨8 ^ n, 0, 0, by simp⟩
    · refine ⟨1, 3 * n, 0, ?_⟩
      rw [zpow_neg, zpow_natCast, pow_mul]; norm_num
  have h27 : ∀ a : ℤ, IsLabelTwoThree ((27 : ℚ) ^ a) := by
    intro a
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · exact ⟨27 ^ n, 0, 0, by simp⟩
    · refine ⟨1, 0, 3 * n, ?_⟩
      rw [zpow_neg, zpow_natCast, pow_mul]; norm_num
  exact isLabelTwoThree_mul (h8 a) (h27 b)

/-- ATG.10.C06 (4), different numbers of steps give different rates, with steps of both signs:
`2^a 3^b = 2^{a'} 3^{b'}` for integers only when `a = a'` and `b = b'`. -/
theorem rate_determines_steps {a b a' b' : ℤ}
    (h : (2 : ℝ) ^ a * 3 ^ b = 2 ^ a' * 3 ^ b') : a = a' ∧ b = b' := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow] at hlog
  have e : ((a - a' : ℤ) : ℝ) * Real.log 2 = ((b' - b : ℤ) : ℝ) * Real.log 3 := by
    push_cast; linarith
  have hirr := CoverageCompletion.log_ratio_of_primes_irrational Nat.prime_two Nat.prime_three
    (by norm_num)
  by_cases hm : a - a' = 0
  · rw [hm] at e
    have : ((b' - b : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp (by rw [← e]; simp) with h1 | h1
      · exact h1
      · exact absurd h1 hl3.ne'
    have hb : b' - b = 0 := by exact_mod_cast this
    omega
  · exfalso
    apply hirr
    refine ⟨((b' - b : ℤ) : ℚ) / ((a - a' : ℤ) : ℚ), ?_⟩
    have hm' : ((a - a' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hm
    push_cast
    rw [div_eq_div_iff (by exact_mod_cast hm') hl3.ne']
    push_cast at e
    linarith

/-- ATG.10.C06 (4), the strength as a function of the rate: since the rate `w₀ 2^a 3^b` fixes the
numbers of steps, there is a function of the rate whose value at this rate is the strength at the
label `q 8^a 27^b` of the conversion. -/
theorem strength_function_exists (w₀ : ℝ) (hw : 0 < w₀) (q : ℚ) :
    ∃ f : ℝ → ℝ, ∀ a b : ℤ, f (w₀ * 2 ^ a * 3 ^ b) = (strengthTwoThree (q * 8 ^ a * 27 ^ b) : ℝ) := by
  classical
  refine ⟨fun x => if h : ∃ p : ℤ × ℤ, x = w₀ * 2 ^ p.1 * 3 ^ p.2 then
    (strengthTwoThree (q * 8 ^ h.choose.1 * 27 ^ h.choose.2) : ℝ) else 0, fun a b => ?_⟩
  have h : ∃ p : ℤ × ℤ, w₀ * 2 ^ a * 3 ^ b = w₀ * 2 ^ p.1 * 3 ^ p.2 := ⟨(a, b), rfl⟩
  simp only [h, ↓reduceDIte]
  have hc := h.choose_spec
  have := rate_determines_steps (a := a) (b := b) (a' := h.choose.1) (b' := h.choose.2)
    (by
      have h2 : w₀ * ((2 : ℝ) ^ a * 3 ^ b) = w₀ * (2 ^ h.choose.1 * 3 ^ h.choose.2) := by
        linarith
      exact mul_left_cancel₀ hw.ne' h2)
  rw [← this.1, ← this.2]

/-- ATG.10.C06 (4), the discontinuity: let the rates be `w₀ 2^a 3^b`, `w₀ > 0`, with numbers of
steps `a`, `b` of both signs, and let the label of one conversion at the rate `w₀` be `q`, a label
of the order of the primes two and three other than zero, so that its label at the rate
`w₀ 2^a 3^b` is `q 8^a 27^b`. Then every function `f` whose value at each rate is the strength of
the conversion there is, as a function on the set of the rates, continuous at none of its
points. -/
theorem strength_continuous_at_no_rate {w₀ : ℝ} (hw : 0 < w₀) {q : ℚ} (hq : IsLabelTwoThree q)
    (hq0 : q ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ a b : ℤ, f (w₀ * 2 ^ a * 3 ^ b) = (strengthTwoThree (q * 8 ^ a * 27 ^ b) : ℝ))
    (a b : ℤ) :
    ¬ ContinuousWithinAt f (Set.range fun p : ℤ × ℤ => w₀ * (2 : ℝ) ^ p.1 * 3 ^ p.2)
      (w₀ * 2 ^ a * 3 ^ b) := by
  intro hcont
  set q₀ : ℚ := q * 8 ^ a * 27 ^ b with hq₀
  set x₀ : ℝ := w₀ * 2 ^ a * 3 ^ b with hx₀
  have hx₀pos : 0 < x₀ := by positivity
  have hq₀ne : q₀ ≠ 0 := by rw [hq₀]; positivity
  have hq₀lab : IsLabelTwoThree q₀ := by
    rw [hq₀, mul_assoc]; exact isLabelTwoThree_mul hq (isLabelTwoThree_zpow a b)
  have hupper : ∀ r : ℚ, strengthTwoThree r ≤ 1 / max 1 (padicNorm 3 r) := by
    intro r
    unfold strengthTwoThree
    split_ifs
    · apply one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (le_max_left _ _))
      exact le_mul_of_one_le_left (le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _)
    · positivity
  have hF₀ : 0 < strengthTwoThree q₀ := by
    unfold strengthTwoThree
    simp only [hq₀lab, ↓reduceIte]
    have h1 : (0 : ℚ) < max 1 (padicNorm 2 q₀) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : (0 : ℚ) < max 1 (padicNorm 3 q₀) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set F₀ : ℚ := strengthTwoThree q₀ with hF₀def
  have hn3 : 0 < padicNorm 3 q₀ :=
    lt_of_le_of_ne (padicNorm.nonneg q₀) (Ne.symm (padicNorm.ne_zero hq₀ne))
  -- the neighbourhood from continuity
  rw [Metric.continuousWithinAt_iff] at hcont
  have hF₀' : (0 : ℝ) < F₀ := by exact_mod_cast hF₀
  obtain ⟨δ, hδ, hclose⟩ := hcont ((F₀ : ℝ) / 2) (by positivity)
  -- a number of steps along three that makes the strength small
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (F₀ * padicNorm 3 q₀)) (by norm_num : (1 : ℚ) < 27)
  obtain ⟨u, v, hNv, -, hnear, hlab⟩ :=
    CoverageRemainder.rates_close_strengths_not (δ / x₀) (div_pos hδ hx₀pos) (N + 1) (by omega)
  obtain ⟨-, hsmall⟩ := hlab q₀ hq₀ne
  set x₁ : ℝ := w₀ * 2 ^ (a + u) * 3 ^ (b - v) with hx₁
  have hx₁eq : x₁ = x₀ * ((2 : ℝ) ^ u / 3 ^ v) := by
    rw [hx₁, hx₀, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    ring
  have hq₁eq : q * 8 ^ (a + u) * 27 ^ (b - v) = q₀ * 2 ^ (3 * u) / 3 ^ (3 * v) := by
    rw [hq₀, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
      pow_mul, pow_mul]
    norm_num
    ring
  have hmem : x₁ ∈ Set.range fun p : ℤ × ℤ => w₀ * (2 : ℝ) ^ p.1 * 3 ^ p.2 := ⟨(a + u, b - v), rfl⟩
  have hdist : dist x₁ x₀ < δ := by
    rw [Real.dist_eq, hx₁eq, show x₀ * ((2 : ℝ) ^ u / 3 ^ v) - x₀ = x₀ * ((2 : ℝ) ^ u / 3 ^ v - 1) by
      ring, abs_mul, abs_of_pos hx₀pos]
    calc x₀ * |(2 : ℝ) ^ u / 3 ^ v - 1| < x₀ * (δ / x₀) := by gcongr
      _ = δ := by field_simp
  have hgap := hclose hmem hdist
  have hf₁ : f x₁ = (strengthTwoThree (q₀ * 2 ^ (3 * u) / 3 ^ (3 * v)) : ℝ) := by
    rw [hx₁, hf, hq₁eq]
  have hf₀ : f x₀ = (F₀ : ℝ) := by rw [hx₀, hf]
  have hle : strengthTwoThree (q₀ * 2 ^ (3 * u) / 3 ^ (3 * v)) ≤ F₀ / 2 := by
    refine (hupper _).trans (hsmall.trans ?_)
    have h27 : (27 : ℚ) ^ N ≤ 27 ^ v := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 < F₀ * padicNorm 3 q₀ := mul_pos hF₀ hn3
    rw [div_lt_iff₀ hpos] at hN
    rw [div_le_div_iff₀ (mul_pos hn3 (by positivity)) (by norm_num)]
    nlinarith
  have hle' : f x₁ ≤ (F₀ : ℝ) / 2 := by
    rw [hf₁]; exact_mod_cast hle
  rw [Real.dist_eq, hf₀] at hgap
  have := abs_lt.mp hgap
  linarith [this.1]

end LatticeOfSteps

/-! ## ATG.03.C08: the formula of the loss in the example -/

/-- ATG.03.C08, the formula of the loss in the example, from the law of block sums: let the
diagonal tensor `D(c)` be the block sum of `k` terms `cᵢ eᵢ⊗eᵢ⊗eᵢ`, let `H` and `P_λ` follow the
law of block sums of the width `w > 0` (`soft`), let `H` be zero on each term, and let the value
of `P_λ` at the prime `p` on the term with the coefficient `cᵢ` be `-λ v_p(cᵢ) log p` (the loss
`λ v_p(cᵢ) log p` of the scalar, ATG.02.T01). Then `H = w log k` and the loss `H - P_λ` is
`w log (k / ∑ᵢ p^{-λ v_p(cᵢ)/w})`. That the cited functionals have these properties is not part of
the statement. -/
theorem loss_of_diagonal_tensor {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ} (hw : 0 < w)
    (lam : ℝ) {p : ℕ} (hp : 0 < p) (v : ι → ℕ) :
    soft w (fun _ : ι => (0 : ℝ)) - soft w (fun i => -(lam * v i * Real.log p))
      = w * Real.log ((Fintype.card ι : ℝ) / ∑ i, (p : ℝ) ^ (-(lam * v i / w))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hterm : ∀ i, Real.exp (-(lam * v i * Real.log p) / w) = (p : ℝ) ^ (-(lam * v i / w)) := by
    intro i
    rw [Real.rpow_def_of_pos hp']
    congr 1
    field_simp
  have hsum : 0 < ∑ i, (p : ℝ) ^ (-(lam * v i / w)) :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos hp' _) Finset.univ_nonempty
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [soft, zero_div, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hterm]
  rw [Real.log_div hk.ne' hsum.ne']
  ring

/-- ATG.03.C08, the example: for three terms with the exponents `0`, `a`, `b` at the prime two the
formula of `loss_of_diagonal_tensor` is the expression `w log (3 / (1 + 2^{-λa/w} + 2^{-λb/w}))`
of `diagonal_example_small_and_large_scale`. -/
theorem loss_of_three_terms {w : ℝ} (hw : 0 < w) (lam : ℝ) (a b : ℕ) :
    soft w (fun _ : Fin 3 => (0 : ℝ)) - soft w (fun i => -(lam * (![0, a, b] i : ℕ) * Real.log (2 : ℕ)))
      = w * Real.log (3 / (1 + (2 : ℝ) ^ (-(lam * a / w)) + (2 : ℝ) ^ (-(lam * b / w)))) := by
  rw [loss_of_diagonal_tensor hw lam (by norm_num : 0 < 2)]
  simp [Fin.sum_univ_three]

/-! ## ATG.09.T04: the unit of length, the factor of the measure, the sum of the weights -/

section WeightOfBalls

open MeasureTheory Set
open scoped Pointwise

/-- ATG.09.T04 (5), with the unit of length: for `L > 0` the law `tanh(π r / L) / r` for two
carriers at opposite scales of the even kind is, on no interval that contains the distances
`L/(10π)` and `7L/(5π)`, a sum over blocks, with weights that are not negative, of terms convex in
the distance. -/
theorem opposite_law_unit_of_length {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ → ℝ) {L : ℝ} (hL : 0 < L) (s : Set ℝ) (hs : Convex ℝ s)
    (h1 : L / Real.pi * (1 / 10) ∈ s) (h2 : L / Real.pi * (7 / 5) ∈ s)
    (hf : ∀ ρ, ConvexOn ℝ s (f ρ)) (hint : ∀ r ∈ s, Integrable (fun ρ => f ρ r) μ) :
    ¬ ∀ r ∈ s, Real.tanh (Real.pi * r / L) / r = ∫ ρ, f ρ r ∂μ := by
  intro h
  have ha : 0 < L / Real.pi := div_pos hL Real.pi_pos
  set a : ℝ := L / Real.pi with haa
  set g : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id with hg
  have hgx : ∀ x, g x = a * x := fun x => by simp [hg]
  refine CoverageRemainder.opposite_law_no_sum_over_blocks μ (fun ρ x => a * f ρ (a * x))
    (g ⁻¹' s) (hs.linear_preimage g) (by simpa [hgx] using h1) (by simpa [hgx] using h2)
    (fun ρ => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have := ((hf ρ).comp_linearMap g).smul ha.le
    refine this.congr fun x _ => ?_
    simp [hgx]
  · have hx' : a * x ∈ s := by simpa [hgx] using hx
    exact (hint _ hx').const_mul a
  · have hx' : a * x ∈ s := by simpa [hgx] using hx
    rw [integral_const_mul, ← h _ hx']
    have e : Real.pi * (a * x) / L = x := by rw [haa]; field_simp
    rw [e, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']

/-- ATG.09.T04 (2), the factor of the measure in space: when the centres and the radius of two
balls in the space of three dimensions take the factor `ℓ > 0`, their common volume takes the
factor `ℓ³`. -/
theorem common_volume_scaling (x y : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) {l : ℝ} (hl : 0 < l) :
    volume (Metric.ball (l • x) (l * ρ) ∩ Metric.ball (l • y) (l * ρ))
      = ENNReal.ofReal (l ^ 3) * volume (Metric.ball x ρ ∩ Metric.ball y ρ) := by
  have e : ∀ c : EuclideanSpace ℝ (Fin 3), Metric.ball (l • c) (l * ρ) = l • Metric.ball c ρ := by
    intro c
    rw [smul_ball hl.ne', Real.norm_of_nonneg hl.le]
  rw [e, e, ← Set.smul_set_inter₀ hl.ne', Measure.addHaar_smul_of_nonneg _ hl.le]
  simp

/-- ATG.09.T04 (2), the factor of the term: let `V` be the term of two unit charges at the places
`x`, `y` in the space of three dimensions, the common volume of the two balls of the radius `ρ`
integrated with `w(ρ) dρ`. If `w(ℓρ) = ℓ^{-5} w(ρ)` for all `ℓ, ρ > 0`, the term takes the factor
`ℓ^{-1}` when the places take the factor `ℓ`: the measure `d³x dρ` gives `ℓ⁴` and the weight
`ℓ^{-5}`. -/
theorem term_of_two_charges_scaling (w : ℝ → ℝ)
    (hw : ∀ l ρ : ℝ, 0 < l → 0 < ρ → w (l * ρ) = w ρ / l ^ 5)
    (x y : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l) :
    ∫ ρ in Ioi (0 : ℝ), w ρ * (volume (Metric.ball (l • x) ρ ∩ Metric.ball (l • y) ρ)).toReal
      = l⁻¹ * ∫ ρ in Ioi (0 : ℝ), w ρ * (volume (Metric.ball x ρ ∩ Metric.ball y ρ)).toReal := by
  have h := integral_comp_mul_left_Ioi
    (fun ρ => w ρ * (volume (Metric.ball (l • x) ρ ∩ Metric.ball (l • y) ρ)).toReal) 0 hl
  simp only [mul_zero, smul_eq_mul] at h
  have h' : ∫ ρ in Ioi (0 : ℝ), w ρ * (volume (Metric.ball (l • x) ρ ∩ Metric.ball (l • y) ρ)).toReal
      = l * ∫ σ in Ioi (0 : ℝ),
          w (l * σ) * (volume (Metric.ball (l • x) (l * σ) ∩ Metric.ball (l • y) (l * σ))).toReal := by
    rw [h]; field_simp
  rw [h']
  have hc : ∫ σ in Ioi (0 : ℝ),
        w (l * σ) * (volume (Metric.ball (l • x) (l * σ) ∩ Metric.ball (l • y) (l * σ))).toReal
      = ∫ σ in Ioi (0 : ℝ),
        (l ^ 2)⁻¹ * (w σ * (volume (Metric.ball x σ ∩ Metric.ball y σ)).toReal) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hσ' : (0 : ℝ) < σ := hσ
    simp only [hw l σ hl hσ', common_volume_scaling x y σ hl, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hl.le 3)]
    field_simp
  rw [hc, integral_const_mul]
  field_simp

/-- ATG.09.T04 (2): a law of the distance that takes the factor `ℓ^{-1}` when the distance takes
the factor `ℓ` is the inverse distance, `V(r) = V(1)/r`. -/
theorem inverse_factor_law {V : ℝ → ℝ} (h : ∀ l r : ℝ, 0 < l → 0 < r → V (l * r) = V r / l)
    {r : ℝ} (hr : 0 < r) : V r = V 1 / r := by
  simpa using h r 1 hr one_pos

/-- ATG.09.T04 (3), the weights of the modes add: let a law be the sum of countably many laws
`V n` at a given distance, each a sum over balls, `V n = ∫ wt n ρ · g ρ dρ`, with weights `wt n`
that are not negative and the term `g ρ ≥ 0` of the balls of the radius `ρ` at that distance (the
common volume). Then the law is the sum over balls with the weight `∑ₙ wt n ρ`, which is not
negative. That each law `e^{-μ r}/r` is the sum over balls with its weight is a condition here. -/
theorem mode_weights_add {ι : Type*} [Countable ι] (wt : ι → ℝ → ℝ) (g : ℝ → ℝ) (V : ι → ℝ)
    (Vtot : ℝ) (hw : ∀ n ρ, 0 < ρ → 0 ≤ wt n ρ) (hg : ∀ ρ, 0 < ρ → 0 ≤ g ρ)
    (hint : ∀ n, IntegrableOn (fun ρ => wt n ρ * g ρ) (Ioi 0))
    (hV : ∀ n, V n = ∫ ρ in Ioi (0 : ℝ), wt n ρ * g ρ) (hsum : HasSum V Vtot) :
    Vtot = ∫ ρ in Ioi (0 : ℝ), (∑' n, wt n ρ) * g ρ ∧ ∀ ρ, 0 < ρ → 0 ≤ ∑' n, wt n ρ := by
  refine ⟨?_, fun ρ hρ => tsum_nonneg fun n => hw n ρ hρ⟩
  have hnorm : ∀ n, ∫ ρ in Ioi (0 : ℝ), ‖wt n ρ * g ρ‖ = V n := by
    intro n
    rw [hV n]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    exact Real.norm_of_nonneg (mul_nonneg (hw n ρ hρ) (hg ρ hρ))
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n ρ => wt n ρ * g ρ) hint (by simp only [hnorm]; exact hsum.summable)
  simp only [← hV, tsum_mul_right] at h
  exact hsum.unique h

private theorem summable_mode_base {b : ℝ} (hb : 0 < b) :
    Summable fun m : ℕ => Real.exp (-(2 * b * m)) * ((b * m) ^ 3 + 2 * (b * m) ^ 2 + 2 * (b * m) + 1) := by
  have hr : ‖Real.exp (-(2 * b))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(2 * b)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hk := fun k : ℕ => summable_pow_mul_geometric_of_norm_lt_one k hr
  have h := (((hk 3).mul_left (b ^ 3)).add ((hk 2).mul_left (2 * b ^ 2))).add
    (((hk 1).mul_left (2 * b)).add (hk 0))
  refine h.congr fun m => ?_
  have e : Real.exp (-(2 * b * m)) = Real.exp (-(2 * b)) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e]; ring

/-- ATG.09.T04 (3): at every radius `ρ > 0` the weights
`e^{-2μρ}(μ³ρ³ + 2μ²ρ² + 2μρ + 1)/(πρ⁵)` of the modes `μ = 2(n+1)π/L` of the even kind, and of the
modes `μ = (2n+1)π/L` of the odd kind, of a closed scale direction of the length `L > 0` have a
finite sum. -/
theorem mode_weights_summable {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) :
    Summable (fun n : ℕ => Real.exp (-(2 * (2 * (n + 1) * Real.pi / L) * ρ))
      * ((2 * (n + 1) * Real.pi / L) ^ 3 * ρ ^ 3 + 2 * (2 * (n + 1) * Real.pi / L) ^ 2 * ρ ^ 2
          + 2 * (2 * (n + 1) * Real.pi / L) * ρ + 1) / (Real.pi * ρ ^ 5)) ∧
    Summable (fun n : ℕ => Real.exp (-(2 * ((2 * n + 1) * Real.pi / L) * ρ))
      * (((2 * n + 1) * Real.pi / L) ^ 3 * ρ ^ 3 + 2 * ((2 * n + 1) * Real.pi / L) ^ 2 * ρ ^ 2
          + 2 * ((2 * n + 1) * Real.pi / L) * ρ + 1) / (Real.pi * ρ ^ 5)) := by
  have hb : 0 < Real.pi * ρ / L := by positivity
  have hbase := summable_mode_base hb
  constructor
  · have h := (hbase.comp_injective (i := fun n : ℕ => 2 * (n + 1))
      (fun m n h => by simpa using h)).div_const (Real.pi * ρ ^ 5)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    have e1 : 2 * (Real.pi * ρ / L) * (2 * ((n : ℝ) + 1)) = 2 * (2 * (n + 1) * Real.pi / L) * ρ := by
      ring
    have e2 : Real.pi * ρ / L * (2 * ((n : ℝ) + 1)) = 2 * (n + 1) * Real.pi / L * ρ := by ring
    rw [e1, e2]; ring
  · have h := (hbase.comp_injective (i := fun n : ℕ => 2 * n + 1)
      (fun m n h => by simpa using h)).div_const (Real.pi * ρ ^ 5)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    have e1 : 2 * (Real.pi * ρ / L) * (2 * (n : ℝ) + 1) = 2 * ((2 * n + 1) * Real.pi / L) * ρ := by
      ring
    have e2 : Real.pi * ρ / L * (2 * (n : ℝ) + 1) = (2 * n + 1) * Real.pi / L * ρ := by ring
    rw [e1, e2]; ring

end WeightOfBalls

/-! ## ATG.01.T04, ATG.16.C01: the regrouping by sites as a linear isomorphism -/

section RegroupingOfTensorSpaces

open TensorProduct PiTensorProduct Module

variable {σ : Type*} [Fintype σ] {ι κ : σ → Type*} {k : Type*} [CommRing k]
  {V W : σ → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module k (V x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module k (W x)]

/-- ATG.01.T04, the regrouping `ρ_n` as a linear isomorphism of the two tensor spaces,
`(⨂ₓ Vₓ)^{⊗ n} ≅ ⨂ₓ Vₓ^{⊗ n}`, for spaces with a basis at every site: the isomorphism that carries
the product basis of the left side to that of the right side along the bijection `regroup` of the
indices. By `regroupTensor_pure` it exchanges the order "copy first" with the order "site first"
on all pure tensors, and by `regroupTensor_unique` it is the only linear map that does so; so it
does not depend on the bases. -/
noncomputable def regroupTensor (b : ∀ x, Basis (ι x) k (V x)) (n : ℕ) :
    (⨂[k] _ : Fin n, ⨂[k] x, V x) ≃ₗ[k] ⨂[k] x, ⨂[k] _ : Fin n, V x :=
  (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).equiv
    (Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x))) (regroup n)

/-- ATG.01.T04, ATG.16.C01: the coefficients of `ρ_n(t)` in the product basis are those of `t`,
at the regrouped indices; so the regrouping permutes the coefficients. -/
theorem regroupTensor_coefficients (b : ∀ x, Basis (ι x) k (V x)) (n : ℕ)
    (t : ⨂[k] _ : Fin n, ⨂[k] x, V x) (w : ∀ x, Fin n → ι x) :
    (Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x))).repr
        (regroupTensor b n t) w
      = (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).repr t
          ((regroup n).symm w) := by
  have h := Basis.repr_reindex_apply (e := (regroup n).symm)
    (Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x)))
    (regroupTensor b n t) ((regroup n).symm w)
  rw [Equiv.symm_symm, Equiv.apply_symm_apply] at h
  rw [← h]
  have h2 : ((Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x))).reindex
      (regroup n).symm).repr (regroupTensor b n t)
      = (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).repr t := by
    unfold regroupTensor Basis.equiv
    exact LinearEquiv.apply_symm_apply _ _
  rw [h2]

/-- ATG.01.T04: on pure tensors the regrouping exchanges the order "copy first" with the order
"site first": `ρ_n(⊗_c ⊗_x v_{c,x}) = ⊗_x ⊗_c v_{c,x}` for all vectors `v_{c,x}`. -/
theorem regroupTensor_pure (b : ∀ x, Basis (ι x) k (V x)) (n : ℕ) (v : Fin n → ∀ x, V x) :
    regroupTensor b n (⨂ₜ[k] c, ⨂ₜ[k] x, v c x) = ⨂ₜ[k] x, ⨂ₜ[k] c, v c x := by
  refine (Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x))).ext_elem
    fun w => ?_
  rw [regroupTensor_coefficients]
  simp only [Basis.piTensorProduct_repr_tprod_apply]
  rw [Finset.prod_comm]
  rfl

/-- ATG.01.T04: a linear map of the two tensor spaces that exchanges the two orders on all pure
tensors is the regrouping `ρ_n`. -/
theorem regroupTensor_unique (b : ∀ x, Basis (ι x) k (V x)) (n : ℕ)
    (g : (⨂[k] _ : Fin n, ⨂[k] x, V x) →ₗ[k] ⨂[k] x, ⨂[k] _ : Fin n, V x)
    (hg : ∀ v : Fin n → ∀ x, V x, g (⨂ₜ[k] c, ⨂ₜ[k] x, v c x) = ⨂ₜ[k] x, ⨂ₜ[k] c, v c x) :
    g = (regroupTensor b n).toLinearMap := by
  refine (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).ext fun j => ?_
  simp only [Basis.piTensorProduct_apply, LinearEquiv.coe_coe]
  rw [hg, regroupTensor_pure]

/-- ATG.01.T04, ATG.16.C01 (1): `ρ_n(T^{⊗ n})` is the `n`-th power of `T` grouped by site: its
coefficient at the words `w` is the product over the copies of the coefficients of `T`. -/
theorem regroupTensor_power (b : ∀ x, Basis (ι x) k (V x)) (T : ⨂[k] x, V x) (n : ℕ)
    (w : ∀ x, Fin n → ι x) :
    (Basis.piTensorProduct (fun x => Basis.piTensorProduct (fun _ : Fin n => b x))).repr
        (regroupTensor b n (⨂ₜ[k] _ : Fin n, T)) w
      = ∏ c, (Basis.piTensorProduct b).repr T (fun x => w x c) := by
  rw [regroupTensor_coefficients, CoverageRemainder.coefficients_of_tensor_power]
  rfl

/-- ATG.01.T04, restriction commutes with repetition: for local linear maps `f_x` and every `G`
of the `n`-fold tensor space, `ρ_n((⊗_x f_x)^{⊗ n} G) = (⊗_x f_x^{⊗ n}) ρ_n(G)`. -/
theorem regroupTensor_restriction (b : ∀ x, Basis (ι x) k (V x)) (b' : ∀ x, Basis (κ x) k (W x))
    (F : ∀ x, V x →ₗ[k] W x) (n : ℕ) (G : ⨂[k] _ : Fin n, ⨂[k] x, V x) :
    regroupTensor b' n (PiTensorProduct.map (fun _ : Fin n => PiTensorProduct.map F) G)
      = PiTensorProduct.map (fun x => PiTensorProduct.map (fun _ : Fin n => F x))
          (regroupTensor b n G) := by
  have h : (regroupTensor b' n).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ : Fin n => PiTensorProduct.map F)
      = PiTensorProduct.map (fun x => PiTensorProduct.map (fun _ : Fin n => F x)) ∘ₗ
        (regroupTensor b n).toLinearMap := by
    refine (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).ext fun j => ?_
    simp only [Basis.piTensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.map_tprod, regroupTensor_pure]
  exact congrArg (fun f => f G) h

end RegroupingOfTensorSpaces

/-! ## ATG.02.X02 (1): the four structures on the rational functions -/

section RationalFunctions

open IsDedekindDomain HeightOneSpectrum

/-- ATG.02.X02 (1): the depth of a rational function over the rational numbers, its order of
vanishing at `t = 0` (for a function other than zero). -/
noncomputable def depthAtZero (x : RatFunc ℚ) : ℤ :=
  -WithZero.log ((Polynomial.idealX ℚ).valuation (RatFunc ℚ) x)

/-- ATG.02.X02 (1): the variable `t` has the depth one; the depth is not trivial. -/
theorem depthAtZero_X : depthAtZero (RatFunc.X : RatFunc ℚ) = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := by simp
  rw [depthAtZero, h, valuation_of_algebraMap,
    intValuation_singleton _ Polynomial.X_ne_zero (Polynomial.idealX_span ℚ)]
  simp

/-- ATG.02.X02 (1), the four structures on the rational functions `ℚ(t)` with the order of
vanishing at `t = 0` as depth, each in the reading stated here. (a) The shift of chapter 1: on the
sequences in `ℚ(t)` the shift and the left multiplication by any `X` are different maps, and they
agree on a sequence that starts at one exactly for the powers of `X`. (b) Local multiplication: the
depth adds under multiplication, the depth of a sum is at least the smaller depth, and `t` has the
depth one. (c) Weighted aggregation, in the sense of the first sentence of ATG.02.T04: among
finitely many coefficients that are not all zero the least depth is attained, and a scalar `b ≠ 0`
for which every quotient `aⱼ/b` has a depth that is not negative has at most this depth. (d) A
scale action: the loss `λ ·` depth at the scale `λ` adds on products for every `λ`, and it is zero
on every rational integer other than zero. -/
theorem rational_functions_four_structures :
    (∀ X : RatFunc ℚ, (shift : (ℕ → RatFunc ℚ) → ℕ → RatFunc ℚ) ≠ leftMul X ∧
      ∀ G : ℕ → RatFunc ℚ, (G 0 = 1 ∧ shift G = leftMul X G) ↔ G = fun n => X ^ n) ∧
    ((∀ a x : RatFunc ℚ, a ≠ 0 → x ≠ 0 → depthAtZero (a * x) = depthAtZero a + depthAtZero x) ∧
      (∀ x y : RatFunc ℚ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
        min (depthAtZero x) (depthAtZero y) ≤ depthAtZero (x + y)) ∧
      depthAtZero (RatFunc.X : RatFunc ℚ) = 1) ∧
    (∀ (m : ℕ) (a : Fin m → RatFunc ℚ), (∃ i, a i ≠ 0) →
      ∃ i, a i ≠ 0 ∧ (∀ j, a j ≠ 0 → depthAtZero (a i) ≤ depthAtZero (a j)) ∧
        ∀ b : RatFunc ℚ, b ≠ 0 → (∀ j, a j ≠ 0 → 0 ≤ depthAtZero (a j / b)) →
          depthAtZero b ≤ depthAtZero (a i)) ∧
    (∀ (lam : ℝ) (x y : RatFunc ℚ), x ≠ 0 → y ≠ 0 →
      lam * depthAtZero (x * y) = lam * depthAtZero x + lam * depthAtZero y) ∧
    (∀ (lam : ℝ) (n : ℤ), n ≠ 0 → lam * depthAtZero ((n : ℤ) : RatFunc ℚ) = 0) := by
  set v := (Polynomial.idealX ℚ).valuation (RatFunc ℚ) with hv
  have hv0 : ∀ x : RatFunc ℚ, x ≠ 0 → v x ≠ 0 := fun x hx => (Valuation.ne_zero_iff v).mpr hx
  have hmul : ∀ a x : RatFunc ℚ, a ≠ 0 → x ≠ 0 →
      depthAtZero (a * x) = depthAtZero a + depthAtZero x := by
    intro a x ha hx
    simp only [depthAtZero]
    rw [map_mul, WithZero.log_mul (hv0 a ha) (hv0 x hx)]
    ring
  have hle : ∀ x y : RatFunc ℚ, x ≠ 0 → y ≠ 0 → (v x ≤ v y ↔ depthAtZero y ≤ depthAtZero x) := by
    intro x y hx hy
    simp only [depthAtZero, neg_le_neg_iff]
    exact (WithZero.log_le_log (hv0 x hx) (hv0 y hy)).symm
  refine ⟨fun X => ⟨shift_ne_leftMul X, fun G => agreement_iff_powers X G⟩, ⟨hmul, ?_, depthAtZero_X⟩,
    ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have h := Valuation.map_add v x y
    rcases le_max_iff.mp h with h1 | h1
    · exact (min_le_left _ _).trans ((hle _ _ hxy hx).mp h1)
    · exact (min_le_right _ _).trans ((hle _ _ hxy hy).mp h1)
  · intro m a ha
    obtain ⟨i, hi, hmax, -, hleast⟩ := Coverage.least_denominator_size v a ha
    refine ⟨i, hi, fun j hj => (hle _ _ hj hi).mp (hmax j), fun b hb h => ?_⟩
    refine (hle _ _ hi hb).mp (hleast b hb fun j => ?_)
    by_cases hj : a j = 0
    · simp [hj]
    · have h1 := h j hj
      have hne : a j / b ≠ 0 := div_ne_zero hj hb
      have : depthAtZero (1 : RatFunc ℚ) = 0 := by simp [depthAtZero]
      rw [← this] at h1
      exact (hle _ _ hne one_ne_zero).mpr h1 |>.trans (by simp)
  · intro lam x y hx hy
    rw [hmul x y hx hy]; push_cast; ring
  · intro lam n hn
    have := (CoverageRemainder.rational_functions_no_prime_of_positive_depth n hn).1
    simp [depthAtZero, this]

end RationalFunctions

/-! ## ATG.10.C04: the infimum of the ratio -/

section TwoLinesInfimum

private theorem sinc_ne_zero_of_sin_ne_zero {z : ℝ} (h : Real.sin z ≠ 0) : Real.sinc z ≠ 0 := by
  have hz : z ≠ 0 := fun h0 => h (by rw [h0, Real.sin_zero])
  rw [Real.sinc_of_ne_zero hz]
  exact div_ne_zero h hz

private theorem ratio_tendsto {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : Real.sin (c * a) ≠ 0)
    (d : ℕ → ℝ) (hd : Tendsto (fun n => |d n|) atTop atTop)
    (hs : Tendsto (fun n => Real.sin (c * d n)) atTop (𝓝 0)) :
    Tendsto (fun n => (1 / |Real.sinc (c * a)| + 1 / |Real.sinc (c * (a + d n))|) / (c * |d n|))
      atTop (𝓝 (1 / |Real.sin (c * a)|)) ∧
    (∀ᶠ n in atTop, Real.sin (c * (a + d n)) ≠ 0) ∧ (∀ᶠ n in atTop, d n ≠ 0) := by
  have hsa : 0 < |Real.sin (c * a)| := abs_pos.mpr ha
  -- the cosine tends to one in size
  have hcos : Tendsto (fun n => |Real.cos (c * d n)|) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => √(1 - Real.sin (c * d n) ^ 2)) atTop (𝓝 (√(1 - 0 ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp ((hs.pow 2).const_sub 1)
    have e : ∀ n, |Real.cos (c * d n)| = √(1 - Real.sin (c * d n) ^ 2) := by
      intro n
      rw [← Real.sqrt_sq_eq_abs, Real.cos_sq']
    simpa [e] using h1
  -- the sine of the second line tends in size to that of the first
  have hS : Tendsto (fun n => |Real.sin (c * (a + d n))|) atTop (𝓝 |Real.sin (c * a)|) := by
    have hA : Tendsto (fun n => |Real.sin (c * a) * Real.cos (c * d n)|) atTop
        (𝓝 |Real.sin (c * a)|) := by
      have := hcos.const_mul |Real.sin (c * a)|
      simpa [abs_mul] using this
    have hB : Tendsto (fun n => |Real.cos (c * a) * Real.sin (c * d n)|) atTop (𝓝 0) := by
      have := (hs.const_mul (Real.cos (c * a))).abs
      simpa using this
    have hdiff : Tendsto (fun n => |Real.sin (c * (a + d n))|
        - |Real.sin (c * a) * Real.cos (c * d n)|) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hB
      rw [Real.norm_eq_abs]
      have e : Real.sin (c * (a + d n)) - Real.sin (c * a) * Real.cos (c * d n)
          = Real.cos (c * a) * Real.sin (c * d n) := by
        rw [mul_add, Real.sin_add]; ring
      rw [← e]
      exact abs_abs_sub_abs_le _ _
    have := hdiff.add hA
    simpa using this
  have hSne : ∀ᶠ n in atTop, Real.sin (c * (a + d n)) ≠ 0 := by
    have := hS.eventually (lt_mem_nhds hsa)
    filter_upwards [this] with n hn
    exact abs_pos.mp hn
  have hdne : ∀ᶠ n in atTop, d n ≠ 0 := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    exact abs_pos.mp hn
  refine ⟨?_, hSne, hdne⟩
  -- the two parts of the ratio
  have h1 : Tendsto (fun n => 1 / |Real.sinc (c * a)| / (c * |d n|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hd.const_mul_atTop hc)
  have h2 : Tendsto (fun n => |a / d n + 1|) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => a / d n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have : Tendsto (fun n => |a| / |d n|) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
      simpa [Function.comp_def, abs_div] using this
    have := (h0.add_const 1).abs
    simpa using this
  have h3 : Tendsto (fun n => |a / d n + 1| / |Real.sin (c * (a + d n))|) atTop
      (𝓝 (1 / |Real.sin (c * a)|)) := h2.div hS hsa.ne'
  have h4 := h1.add h3
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [hSne, hdne] with n hn hdn
  have hz : c * (a + d n) ≠ 0 := fun h0 => hn (by rw [h0, Real.sin_zero])
  have hdn' : 0 < |d n| := abs_pos.mpr hdn
  have hsn : 0 < |Real.sin (c * (a + d n))| := abs_pos.mpr hn
  rw [Real.sinc_of_ne_zero hz, abs_div, one_div_div, add_div]
  congr 1
  have e : a / d n + 1 = (a + d n) / d n := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hc]
  field_simp

private theorem close_pair {c θ : ℝ} (hc : 0 < c) (hθ : Irrational θ) (d : ℕ → ℝ)
    (hd : Tendsto (fun n => |d n|) atTop atTop)
    (hs : Tendsto (fun n => Real.sin (c * d n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ ν : ℤ) (n : ℕ), d n ≠ 0 ∧ Real.sinc (c * (μ + ν * θ)) ≠ 0 ∧
      Real.sinc (c * (μ + ν * θ + d n)) ≠ 0 ∧
      (1 / |Real.sinc (c * (μ + ν * θ))| + 1 / |Real.sinc (c * (μ + ν * θ + d n))|) / (c * |d n|)
        < 1 + ε := by
  -- a conjugate near the first maximum of the sine
  set t : ℝ := Real.pi / (2 * c) with ht
  have hct : c * t = Real.pi / 2 := by rw [ht]; field_simp
  have hcont : ContinuousAt (fun x : ℝ => |Real.sin (c * x)|) t := by fun_prop
  have hval : (fun x : ℝ => |Real.sin (c * x)|) t = 1 := by simp [hct]
  have hlt : 1 / (1 + ε / 2) < (fun x : ℝ => |Real.sin (c * x)|) t := by
    rw [hval, div_lt_one (by positivity)]; linarith
  have hnb := hcont.eventually (lt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  have hdense : Dense (AddSubgroup.closure {θ, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hθ)
  obtain ⟨x, hx, hxt⟩ := hdense.exists_dist_lt t hδ
  obtain ⟨ν, μ, hμν⟩ := AddSubgroup.mem_closure_pair.mp hx
  have hxe : x = μ + ν * θ := by rw [← hμν]; simp; ring
  have hbig : 1 / (1 + ε / 2) < |Real.sin (c * x)| := hball (by rw [dist_comm]; exact hxt)
  rw [hxe] at hbig
  have hpos : 0 < |Real.sin (c * (μ + ν * θ))| := lt_trans (by positivity) hbig
  have ha : Real.sin (c * (μ + ν * θ)) ≠ 0 := abs_pos.mp hpos
  have hinv : 1 / |Real.sin (c * (μ + ν * θ))| < 1 + ε := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ (by positivity)] at hbig
    nlinarith
  obtain ⟨hlim, hSne, hdne⟩ := ratio_tendsto hc ha d hd hs
  obtain ⟨n, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds hinv)).and (hSne.and hdne)).exists
  exact ⟨μ, ν, n, h3, sinc_ne_zero_of_sin_ne_zero ha, sinc_ne_zero_of_sin_ne_zero h2, h1⟩

private theorem infimum_core {H W α α' : ℝ} (hH : 0 < H) (hW : 0 < W) (hα' : Irrational α')
    (Q : ℤ → ℤ → ℤ) (hQ : ∀ μ ν : ℤ, ((Q μ ν : ℤ) : ℝ) = (μ + ν * α) * (μ + ν * α'))
    (T : ℤ × ℤ → ℤ × ℤ) (u₁ u₂ : ℝ) (hu₁ : |u₁| < 1) (hu₂ : 1 < |u₂|)
    (hT₁ : ∀ p : ℤ × ℤ, (((T p).1 : ℝ) + (T p).2 * α) = u₁ * (p.1 + p.2 * α))
    (hT₂ : ∀ p : ℤ × ℤ, (((T p).1 : ℝ) + (T p).2 * α') = u₂ * (p.1 + p.2 * α'))
    (hTQ : ∀ p : ℤ × ℤ, |Q (T p).1 (T p).2| = |Q p.1 p.2|)
    (K : ℝ) (hK : ∀ μ ν : ℤ, |Real.sin (Real.pi * W * (μ + ν * α') / H)| ≤ K * |μ + ν * α|)
    (N : ℕ) (hN1 : 1 ≤ N) (hN : ∃ μ ν : ℤ, |Q μ ν| = N) :
    IsGLB {R : ℝ | ∃ μ₁ ν₁ μ₂ ν₂ : ℤ, |Q (μ₁ - μ₂) (ν₁ - ν₂)| = N ∧
      Real.sinc (Real.pi * W * (μ₁ + ν₁ * α') / H) ≠ 0 ∧
      Real.sinc (Real.pi * W * (μ₂ + ν₂ * α') / H) ≠ 0 ∧
      R = (1 / |Real.sinc (Real.pi * W * (μ₁ + ν₁ * α') / H)|
            + 1 / |Real.sinc (Real.pi * W * (μ₂ + ν₂ * α') / H)|)
          / (2 * Real.pi ^ 2 * W / H ^ 2
              * (N / (2 * Real.pi * |(μ₁ + ν₁ * α) - (μ₂ + ν₂ * α)| / H)))} 1 := by
  have hpi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  -- the size of the norm as a product of the two sizes
  have hprod : ∀ μ ν : ℤ, |Q μ ν| = N → |(μ : ℝ) + ν * α| * |(μ : ℝ) + ν * α'| = N := by
    intro μ ν h
    rw [← abs_mul, ← hQ]
    have : ((|Q μ ν| : ℤ) : ℝ) = (N : ℝ) := by rw [h]; simp
    rw [← this]; simp
  -- the denominator in terms of the conjugate
  have hden : ∀ r dd : ℝ, |r| * |dd| = N →
      2 * Real.pi ^ 2 * W / H ^ 2 * (N / (2 * Real.pi * |r| / H)) = Real.pi * W / H * |dd| := by
    intro r dd h
    have hr : |r| ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; exact hNpos.ne' h.symm
    rw [← h]
    field_simp
  constructor
  · -- the bound
    rintro R ⟨μ₁, ν₁, μ₂, ν₂, hQN, hF₁, hF₂, rfl⟩
    have hp := hprod (μ₁ - μ₂) (ν₁ - ν₂) hQN
    push_cast at hp
    have hy : ((μ₁ : ℝ) + ν₁ * α) ≠ (μ₂ + ν₂ * α) := by
      intro h
      have : ((μ₁ : ℝ) - μ₂ + (ν₁ - ν₂) * α) = 0 := by linarith
      rw [this, abs_zero, zero_mul] at hp
      exact hNpos.ne' hp.symm
    have hb := (CoverageRemainder.two_lines_bound_with_label_zero hH hW (μ₁ + ν₁ * α)
      (μ₂ + ν₂ * α) (μ₁ + ν₁ * α') (μ₂ + ν₂ * α') hy hF₁ hF₂).1
    have hN' : |((μ₁ : ℝ) + ν₁ * α - (μ₂ + ν₂ * α)) * (μ₁ + ν₁ * α' - (μ₂ + ν₂ * α'))| = N := by
      rw [abs_mul, ← hp]
      congr 2 <;> ring
    rw [hN'] at hb
    have hD : 0 < 2 * Real.pi ^ 2 * W / H ^ 2
        * (N / (2 * Real.pi * |((μ₁ : ℝ) + ν₁ * α) - (μ₂ + ν₂ * α)| / H)) := by
      have : 0 < |((μ₁ : ℝ) + ν₁ * α) - (μ₂ + ν₂ * α)| := abs_pos.mpr (sub_ne_zero.mpr hy)
      positivity
    rw [le_div_iff₀ hD, one_mul]
    exact hb
  · -- pairs with a ratio as close to one as wished
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨μ₀, ν₀, h0⟩ := hN
    set g : ℕ → ℤ × ℤ := fun n => T^[n] (μ₀, ν₀) with hg
    have hgs : ∀ n, g (n + 1) = T (g n) := fun n => by
      simp only [hg, Function.iterate_succ_apply']
    have hr : ∀ n, (((g n).1 : ℝ) + (g n).2 * α) = u₁ ^ n * (μ₀ + ν₀ * α) := by
      intro n
      induction n with
      | zero => simp [hg]
      | succ n ih => rw [hgs, hT₁, ih]; ring
    have hdd : ∀ n, (((g n).1 : ℝ) + (g n).2 * α') = u₂ ^ n * (μ₀ + ν₀ * α') := by
      intro n
      induction n with
      | zero => simp [hg]
      | succ n ih => rw [hgs, hT₂, ih]; ring
    have hgQ : ∀ n, |Q (g n).1 (g n).2| = N := by
      intro n
      induction n with
      | zero => simpa [hg] using h0
      | succ n ih => rw [hgs, hTQ, ih]
    have hp0 := hprod μ₀ ν₀ h0
    have hr0 : (μ₀ : ℝ) + ν₀ * α ≠ 0 := by
      intro h; rw [h, abs_zero, zero_mul] at hp0; exact hNpos.ne' hp0.symm
    have hd0 : (μ₀ : ℝ) + ν₀ * α' ≠ 0 := by
      intro h; rw [h, abs_zero, mul_zero] at hp0; exact hNpos.ne' hp0.symm
    set d : ℕ → ℝ := fun n => ((g n).1 : ℝ) + (g n).2 * α' with hd
    have hc : 0 < Real.pi * W / H := by positivity
    have hdT : Tendsto (fun n => |d n|) atTop atTop := by
      have : Tendsto (fun n : ℕ => |u₂| ^ n * |(μ₀ : ℝ) + ν₀ * α'|) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hu₂).atTop_mul_const (abs_pos.mpr hd0)
      refine this.congr fun n => ?_
      simp only [hd, hdd, abs_mul, abs_pow]
    have hsT : Tendsto (fun n => Real.sin (Real.pi * W / H * d n)) atTop (𝓝 0) := by
      have hz : Tendsto (fun n : ℕ => K * (|u₁| ^ n * |(μ₀ : ℝ) + ν₀ * α|)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hu₁).mul_const
          |(μ₀ : ℝ) + ν₀ * α|).const_mul K
        simpa using this
      refine squeeze_zero_norm (fun n => ?_) hz
      rw [Real.norm_eq_abs]
      have := hK (g n).1 (g n).2
      rw [hr n, abs_mul, abs_pow] at this
      have e : Real.pi * W / H * d n = Real.pi * W * (((g n).1 : ℝ) + (g n).2 * α') / H := by
        simp only [hd]; ring
      rw [e]; exact this
    obtain ⟨μ, ν, n, hdn, hs₂, hs₁, hratio⟩ :=
      close_pair hc hα' d hdT hsT (sub_pos.mpr hlt)
    have hpn := hprod (g n).1 (g n).2 (hgQ n)
    have e₁ : Real.pi * W * (((μ + (g n).1 : ℤ) : ℝ) + ((ν + (g n).2 : ℤ) : ℝ) * α') / H
        = Real.pi * W / H * (μ + ν * α' + d n) := by
      simp only [hd]; push_cast; ring
    have e₂ : Real.pi * W * ((μ : ℝ) + ν * α') / H = Real.pi * W / H * (μ + ν * α') := by ring
    have hmem : (1 / |Real.sinc (Real.pi * W / H * (μ + ν * α' + d n))|
          + 1 / |Real.sinc (Real.pi * W / H * (μ + ν * α'))|) / (Real.pi * W / H * |d n|)
        ∈ {R : ℝ | ∃ μ₁ ν₁ μ₂ ν₂ : ℤ, |Q (μ₁ - μ₂) (ν₁ - ν₂)| = N ∧
          Real.sinc (Real.pi * W * (μ₁ + ν₁ * α') / H) ≠ 0 ∧
          Real.sinc (Real.pi * W * (μ₂ + ν₂ * α') / H) ≠ 0 ∧
          R = (1 / |Real.sinc (Real.pi * W * (μ₁ + ν₁ * α') / H)|
                + 1 / |Real.sinc (Real.pi * W * (μ₂ + ν₂ * α') / H)|)
              / (2 * Real.pi ^ 2 * W / H ^ 2
                  * (N / (2 * Real.pi * |(μ₁ + ν₁ * α) - (μ₂ + ν₂ * α)| / H)))} := by
      refine ⟨μ + (g n).1, ν + (g n).2, μ, ν, ?_, ?_, ?_, ?_⟩
      · rw [add_sub_cancel_left, add_sub_cancel_left]; exact hgQ n
      · rw [e₁]; exact hs₁
      · rw [e₂]; exact hs₂
      · rw [e₁, e₂]
        have e₃ : (((μ + (g n).1 : ℤ) : ℝ) + ((ν + (g n).2 : ℤ) : ℝ) * α) - (μ + ν * α)
            = ((g n).1 : ℝ) + (g n).2 * α := by push_cast; ring
        rw [e₃, hden _ (d n) hpn]
    have hle := hb hmem
    rw [add_comm (1 / |Real.sinc (Real.pi * W / H * (μ + ν * α' + d n))|)] at hle
    linarith

/-- ATG.10.C04, the infimum, golden order: for the labels `y = μ + ντ` with the conjugates
`y' = μ + ντ'`, `τ = (1+√5)/2`, `τ' = (1-√5)/2`, the strengths `F = |sinc(π τ y'/√5)|` and the
distance `δ = 2π|y₁ - y₂|/√5`, let `N ≥ 1` be a value of the size of the norm that occurs. Over all
pairs of lines with strengths other than zero whose difference has the norm of the size `N`, the
ratio of `1/F₁ + 1/F₂` to `(2π²τ/5) N/δ` has the infimum one: the constant cannot be improved. -/
theorem golden_two_lines_infimum (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ∃ μ ν : ℤ, |μ ^ 2 + μ * ν - ν ^ 2| = (N : ℤ)) :
    IsGLB {R : ℝ | ∃ μ₁ ν₁ μ₂ ν₂ : ℤ,
      |(μ₁ - μ₂) ^ 2 + (μ₁ - μ₂) * (ν₁ - ν₂) - (ν₁ - ν₂) ^ 2| = (N : ℤ) ∧
      Real.sinc (Real.pi * ((1 + √5) / 2) * (μ₁ + ν₁ * ((1 - √5) / 2)) / √5) ≠ 0 ∧
      Real.sinc (Real.pi * ((1 + √5) / 2) * (μ₂ + ν₂ * ((1 - √5) / 2)) / √5) ≠ 0 ∧
      R = (1 / |Real.sinc (Real.pi * ((1 + √5) / 2) * (μ₁ + ν₁ * ((1 - √5) / 2)) / √5)|
            + 1 / |Real.sinc (Real.pi * ((1 + √5) / 2) * (μ₂ + ν₂ * ((1 - √5) / 2)) / √5)|)
          / (2 * Real.pi ^ 2 * ((1 + √5) / 2) / 5
              * (N / (2 * Real.pi * |(μ₁ + ν₁ * ((1 + √5) / 2)) - (μ₂ + ν₂ * ((1 + √5) / 2))|
                  / √5)))} 1 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5lt : (√5 : ℝ) < 3 := by nlinarith
  have h5gt : (1 : ℝ) < √5 := by nlinarith
  have hirr5 : Irrational (√5 : ℝ) := by
    have := Nat.prime_five.irrational_sqrt
    simpa using this
  have hirr : Irrational ((1 - √5) / 2 : ℝ) := by
    have := (hirr5.ratCast_sub (q := 1)).div_ratCast (q := 2) (by norm_num)
    simpa using this
  have key := infimum_core (H := √5) (W := (1 + √5) / 2) (α := (1 + √5) / 2)
    (α' := (1 - √5) / 2) h5pos (by positivity) hirr
    (fun μ ν => μ ^ 2 + μ * ν - ν ^ 2)
    (fun μ ν => by push_cast; linear_combination (ν : ℝ) ^ 2 / 4 * h5)
    (fun p => (p.2 - p.1, p.1)) ((√5 - 1) / 2) (-((1 + √5) / 2))
    (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    (fun p => by push_cast; linear_combination (-(p.2 : ℝ) / 4) * h5)
    (fun p => by push_cast; linear_combination (-(p.2 : ℝ) / 4) * h5)
    (fun p => by
      have : (p.2 - p.1) ^ 2 + (p.2 - p.1) * p.1 - p.1 ^ 2 = -(p.1 ^ 2 + p.1 * p.2 - p.2 ^ 2) := by
        ring
      simp only [this, abs_neg])
    (Real.pi * |(1 - √5) / 2| / √5)
    (fun μ ν => by
      have e : Real.pi * ((1 + √5) / 2) * ((μ : ℝ) + ν * ((1 - √5) / 2)) / √5
          = Real.pi * ((1 - √5) / 2) * (μ + ν * ((1 + √5) / 2)) / √5 + μ * Real.pi := by
        field_simp
        ring
      rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h5pos]
      ring)
    N hN1 hN
  simp only [h5] at key
  exact key

/-- ATG.10.C04, the infimum, silver order: for the labels `y = μ + ν√2` with the conjugates
`y' = μ - ν√2`, the strengths `F = |sinc(π √2 y'/(2√2))|`, `(H, W) = (2√2, √2)`, and the distance
`δ = 2π|y₁ - y₂|/(2√2)`, let `N ≥ 1` be a value of the size of the norm that occurs. Over all pairs
of lines with strengths other than zero whose difference has the norm of the size `N`, the ratio
of `1/F₁ + 1/F₂` to `(π²√2/4) N/δ` has the infimum one. -/
theorem silver_two_lines_infimum (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ∃ μ ν : ℤ, |μ ^ 2 - 2 * ν ^ 2| = (N : ℤ)) :
    IsGLB {R : ℝ | ∃ μ₁ ν₁ μ₂ ν₂ : ℤ,
      |(μ₁ - μ₂) ^ 2 - 2 * (ν₁ - ν₂) ^ 2| = (N : ℤ) ∧
      Real.sinc (Real.pi * √2 * (μ₁ + ν₁ * (-√2)) / (2 * √2)) ≠ 0 ∧
      Real.sinc (Real.pi * √2 * (μ₂ + ν₂ * (-√2)) / (2 * √2)) ≠ 0 ∧
      R = (1 / |Real.sinc (Real.pi * √2 * (μ₁ + ν₁ * (-√2)) / (2 * √2))|
            + 1 / |Real.sinc (Real.pi * √2 * (μ₂ + ν₂ * (-√2)) / (2 * √2))|)
          / (Real.pi ^ 2 * √2 / 4
              * (N / (2 * Real.pi * |(μ₁ + ν₁ * √2) - (μ₂ + ν₂ * √2)| / (2 * √2))))} 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2gt : (1 : ℝ) < √2 := by nlinarith
  have h2lt : (√2 : ℝ) < 2 := by nlinarith
  have key := infimum_core (H := 2 * √2) (W := √2) (α := √2) (α' := -√2) (by positivity) h2pos
    irrational_sqrt_two.neg
    (fun μ ν => μ ^ 2 - 2 * ν ^ 2)
    (fun μ ν => by push_cast; linear_combination (ν : ℝ) ^ 2 * h2)
    (fun p => (2 * p.2 - p.1, p.1 - p.2)) (√2 - 1) (-(√2 + 1))
    (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    (fun p => by push_cast; linear_combination (-(p.2 : ℝ)) * h2)
    (fun p => by push_cast; linear_combination (-(p.2 : ℝ)) * h2)
    (fun p => by
      have : (2 * p.2 - p.1) ^ 2 - 2 * (p.1 - p.2) ^ 2 = -(p.1 ^ 2 - 2 * p.2 ^ 2) := by ring
      simp only [this, abs_neg])
    (Real.pi / 2)
    (fun μ ν => by
      have e : Real.pi * √2 * ((μ : ℝ) + ν * (-√2)) / (2 * √2)
          = -(Real.pi / 2 * (μ + ν * √2)) + μ * Real.pi := by
        field_simp
        ring
      rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        Real.sin_neg, abs_neg]
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)])
    N hN1 hN
  have hc : 2 * Real.pi ^ 2 * √2 / (2 * √2) ^ 2 = Real.pi ^ 2 * √2 / 4 := by
    rw [mul_pow, h2]; ring
  simp only [hc] at key
  exact key

end TwoLinesInfimum

/-- ATG.12.T02: over any field the unit, the one-by-one matrix with the entry one, has the rank one, the
identity block of size `r` has the rank `r`, and a zero matrix of any shape has the rank zero. -/
theorem rank_unit_and_zero_any_field (K : Type*) [Field K] :
    (1 : Matrix (Fin 1) (Fin 1) K).rank = 1 ∧ (∀ r : ℕ, (1 : Matrix (Fin r) (Fin r) K).rank = r) ∧
      ∀ m n : ℕ, (0 : Matrix (Fin m) (Fin n) K).rank = 0 :=
  ⟨by simp [Matrix.rank_one], fun r => by simp [Matrix.rank_one], fun _ _ => Matrix.rank_zero⟩

/-- ATG.07.C01: the six coordinates fix the point of the scale model: `U + V = 1/z`, and two points with
`z ≠ 0` whose six coordinates are equal are the same point. -/
theorem six_coordinates_fix_point :
    (∀ p : ScaleModel.P, p.z ≠ 0 → ScaleModel.uz p / p.z + ScaleModel.vz p / p.z = 1 / p.z) ∧
      ∀ p q : ScaleModel.P, p.z ≠ 0 → q.z ≠ 0 →
        ScaleModel.uz p / p.z = ScaleModel.uz q / q.z → ScaleModel.vz p / p.z = ScaleModel.vz q / q.z →
        p.t / p.z = q.t / q.z → p.x / p.z = q.x / q.z → p.y / p.z = q.y / q.z → p.w / p.z = q.w / q.z →
        p = q := by
  have key : ∀ p : ScaleModel.P, p.z ≠ 0 →
      ScaleModel.uz p / p.z + ScaleModel.vz p / p.z = 1 / p.z := by
    intro p _
    rw [← add_div]
    congr 1
    simp only [ScaleModel.uz, ScaleModel.vz]
    ring
  refine ⟨key, fun p q hp hq hu hv ht hx hy hw => ?_⟩
  have hz : p.z = q.z := by
    have h : 1 / p.z = 1 / q.z := by rw [← key p hp, ← key q hq, hu, hv]
    simpa using h
  rw [hz] at ht hx hy hw
  ext
  · exact (div_left_inj₀ hq).1 ht
  · exact (div_left_inj₀ hq).1 hx
  · exact (div_left_inj₀ hq).1 hy
  · exact (div_left_inj₀ hq).1 hw
  · exact hz

end ArithmeticTensor.CoverageClosing
