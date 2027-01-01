import Mathlib
import PhaseOne.CoverageFoundations
import PhaseOne.JointLabels
import PhaseOne.TimeAverage
import AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin
import AbstractPhysics.AbstractStructure.Action.ScaleWeights
import AbstractPhysics.AbstractStructure.Variation.Multipliers

/-!
# Foundations: further formal statements for steps of derivations

Statements of the paper on the foundations, each for one clause of a numbered statement or one
step of its derivation, in the generality of the statement. The declarations are listed by
statement.

* I.01.X02 — `mod6_image_is_instance`: `2` and `3` stay distinct modulo 6.
* I.03.X02 — `waggIn`, `waggIn_rat`, `Bracketing`, `Bracketing.members`, `Bracketing.aggregate`,
  `bracketing_aggregate`, `waggIn_assoc_comm`, `waggIn_not_injective`: every bracketing, over
  every ordered field.
* I.03.P01 — `weighted_mean_mem_convex`, `weighted_mean_split`,
  `mean_commutes_on_convex_set_iff_affine`, `aggregate_map_eq_law_on_set`,
  `mean_descends_on_convex_set_iff_affine`, `mean_descends_on_convex_iff_affine`: a law on a
  convex set of values, in a real vector space and on the line, with an arbitrary map of the
  aggregates.
* I.20.T02 — `composite_reading_stays_zero_iff`: the composite reading along a path.
* I.05.X01 — `zero_pairing_projection_is_everything`, `zero_pairing_projection_larger`.
* I.05.T04 — `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff`.
* I.08.D03 — `radial_rate_derivative_at_rest`, `packet_acceleration_at_rest_radial`.
* I.06.T01 — `two_way_iff_ratio_of_frames`, `evolution_carries_one_constraint_not_other`.
* I.06.T04 — `generator_of_two_way_family_independent_of_start`,
  `generator_of_frames_independent_of_start`, `evolution_first_order_relation`.
* I.07.T01 — `index_fibre_semidirect`, `index_fibre_commute_iff`.
* I.13.T05 — `gibbs_free_energy_at_weights`.
* I.14.T03 — `joint_weights_sum`, `joint_weights_read_polynomials`, `sharp_reading_no_spread`,
  `commutes_with_joint_projection`.
* I.14.X01 — `commute_of_common_eigenvectors_span`, `no_common_eigenvector_of_directions`.
* I.15.X01 — `resolution_aeval`, `spectral_weights_read_functions`: every function of a quantity.
* I.15.T06 — `chsh_state_value_exceeds_two`: the state with the value `14/5`.
* I.21.C01 — `scaleGenerator_eigenvalues`.
* I.09.X02 — `orthant_closed_pointed_not_total`. I.09.X03 — `bivector_operation_exists`.
* I.09.T02 — `shifted_posSemidef_iff_eigenvalues`: the criterion by the least eigenvalue.
* I.09.P01 — `model_eigenvalues_two_complex`, `traceless_selfAdjoint_two_form`,
  `model_domain_three_not_ball`, `model_posSemidef_two_iff`.
* I.11.T03 — `distinct_families_distinct_lifts`.
* I.10.P01 — `scale_measure_invariant_general`: densities and readings without continuity.
* I.12.C02 — `one_parameter_group_eq_exp`, `hyperbolic_group_members`,
  `hyperbolic_members_negative_entries`.
* Chapter 17, the table of branches — `exp_smul_of_sq_eq_zero`, `exp_smul_of_sq_eq_neg_one`,
  `shear_branch_members`, `circular_branch_members`.
* I.12.C03 — `matching_readings_from_map`, `matching_unit_directions`, `matching_from_map_iff`.
* I.16.X02 — `decay_solution_unique`, `decaying_pair_unique`: uniqueness of the solution.
* I.17.C01 — `mixture_four_point_diverges`: every `g θ` that is a multiple of `π`.
* I.17.C02 — `state_reads_functions`, `dephase_statState_commute_with_evolution`,
  `eq_zero_of_expectations_zero`, `scalar_compressions_of_agree`.
* I.19.T02 — `agree_of_net_general`, `agree_of_net_moduli`.
-/

namespace PhaseOne.CoverageFoundationsFurther

open PhaseOne.CoverageFoundations

/-! ## I.01.X02 -/

/-- I.01.X02, the first image is an instance: `2 · 0 = 3 · 0` with `2 ≠ 3` is an instance of the
integers, and its image under reduction modulo 6 is again an instance, because `2` and `3` stay
distinct modulo 6. -/
theorem mod6_image_is_instance :
    ((2 : ℤ) ≠ 3 ∧ (2 : ℤ) * 0 = 3 * 0) ∧
      (((2 : ℤ) : ZMod 6) ≠ ((3 : ℤ) : ZMod 6) ∧
        ((2 : ℤ) : ZMod 6) * ((0 : ℤ) : ZMod 6) = ((3 : ℤ) : ZMod 6) * ((0 : ℤ) : ZMod 6)) := by
  refine ⟨⟨by decide, by decide⟩, ?_, by simp⟩
  have h : ((2 : ℤ) : ZMod 6) = 2 ∧ ((3 : ℤ) : ZMod 6) = 3 := ⟨by norm_num, by norm_num⟩
  rw [h.1, h.2]
  decide

/-! ## I.05.T04 -/

section Residual

open Matrix

/-- I.05.T04, the step from the first variation to the equation: the pairing of every direction
`H` with a vector vanishes exactly when the vector is zero. -/
theorem pairing_with_every_direction_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    (∀ H : Fin n → ℝ, H ⬝ᵥ v = 0) ↔ v = 0 := by
  constructor
  · intro h
    exact dotProduct_self_eq_zero.mp (h v)
  · rintro rfl H
    exact dotProduct_zero H

/-- I.05.T04 as worded: `G` is a stationary point of `½ ‖M G‖²`, that is, the derivative of
`½ ‖M (G + ε H)‖²` at `ε = 0` vanishes for every direction `H`, exactly when `Mᵀ M G = 0`, and
exactly when `M G = 0`. -/
theorem squared_residual_stationary_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (G : Fin n → ℝ) :
    ((∀ H : Fin n → ℝ,
        HasDerivAt (fun ε : ℝ => (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H)))) 0 0)
      ↔ (Mᵀ * M) *ᵥ G = 0) ∧
    ((∀ H : Fin n → ℝ,
        HasDerivAt (fun ε : ℝ => (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H)))) 0 0)
      ↔ M *ᵥ G = 0) := by
  have key : (∀ H : Fin n → ℝ,
        HasDerivAt (fun ε : ℝ => (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H)))) 0 0)
      ↔ (Mᵀ * M) *ᵥ G = 0 := by
    rw [← pairing_with_every_direction_zero_iff]
    refine forall_congr' fun H => ?_
    have h := squared_residual_first_variation M G H
    constructor
    · intro h0
      exact h.unique h0
    · intro h0
      rw [h0] at h
      exact h
  refine ⟨key, key.trans ?_⟩
  exact AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.linear_residual_stationary_iff M G

end Residual

/-! ## I.06.T04 (2) -/

section Generator

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- I.06.T04 (2) as worded, in every normed algebra over the real numbers, which includes the
algebra of the bounded linear maps of a normed space of any dimension: for a two-way composable
family `U b a`, differentiable in `b` with the derivative `D b a`, the member `U a b` is the
inverse of `U b a`, and the generator `X b = (∂_b U b a) (U b a)⁻¹` does not depend on the
start `a`. -/
theorem generator_of_two_way_family_independent_of_start (U D : ℝ → ℝ → 𝔸)
    (hid : ∀ a, U a a = 1) (hcomp : ∀ c b a, U c b * U b a = U c a)
    (hD : ∀ b a, HasDerivAt (fun s => U s a) (D b a) b) (b a a' : ℝ) :
    (U b a * U a b = 1 ∧ U a b * U b a = 1) ∧ D b a * U a b = D b a' * U a' b := by
  refine ⟨⟨by rw [hcomp, hid], by rw [hcomp, hid]⟩, ?_⟩
  have h1 : HasDerivAt (fun s => U s a) (D b a' * U a' a) b := by
    have h := (hD b a').mul_const (U a' a)
    have e : (fun s => U s a' * U a' a) = fun s => U s a := funext fun s => hcomp s a' a
    rwa [e] at h
  have h2 : D b a = D b a' * U a' a := (hD b a).unique h1
  rw [h2, mul_assoc, hcomp]

/-- I.06.T04 (2), the two steps of the proof joined, for a family written by frames: with
`U b a = V b * W a`, `W a` the inverse of `V a`, and `V` differentiable at `b` with the derivative
`V'`, the family is differentiable in `b` with the derivative `V' * W a`, and the generator
`(∂_b U b a) (U b a)⁻¹ = (V' * W a) * (V a * W b)` is `V' * W b` for every start `a`. -/
theorem generator_of_frames_independent_of_start (V W : ℝ → 𝔸) (hWV : ∀ a, W a * V a = 1)
    (hVW : ∀ a, V a * W a = 1) (V' : 𝔸) (b : ℝ) (hV : HasDerivAt V V' b) (a : ℝ) :
    HasDerivAt (fun s => V s * W a) (V' * W a) b ∧
      ((V b * W a) * (V a * W b) = 1 ∧ (V a * W b) * (V b * W a) = 1) ∧
      (V' * W a) * (V a * W b) = V' * W b := by
  refine ⟨hV.mul_const (W a), ⟨?_, ?_⟩, ?_⟩
  · rw [mul_assoc, ← mul_assoc (W a), hWV, one_mul, hVW]
  · rw [mul_assoc, ← mul_assoc (W b), hWV, one_mul, hVW]
  · rw [mul_assoc, ← mul_assoc (W a), hWV, one_mul]

/-- The remark after I.06.T04, the first-order relation: for a two-way composable family,
differentiable in `b`, the evolution `G b = U b a * G₀` satisfies `∂_b G b = X b * G b` with the
generator `X b = (∂_b U b a) (U b a)⁻¹`. -/
theorem evolution_first_order_relation (U D : ℝ → ℝ → 𝔸)
    (hid : ∀ a, U a a = 1) (hcomp : ∀ c b a, U c b * U b a = U c a)
    (hD : ∀ b a, HasDerivAt (fun s => U s a) (D b a) b) (b a : ℝ) (G₀ : 𝔸) :
    HasDerivAt (fun s => U s a * G₀) ((D b a * U a b) * (U b a * G₀)) b := by
  have h := (hD b a).mul_const G₀
  have e : (D b a * U a b) * (U b a * G₀) = D b a * G₀ := by
    rw [mul_assoc, ← mul_assoc (U a b), hcomp, hid, one_mul]
  rwa [e]

end Generator

/-! ## I.12.C02 -/

section OneParameterGroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- I.12.C02, "the group with the generator `B` is that of the exponentials": a one-parameter
group `J` in a complete normed algebra that is differentiable at zero with the derivative `B`
consists of the exponentials of the multiples of `B`. -/
theorem one_parameter_group_eq_exp (J : ℝ → 𝔸) (B : 𝔸) (h0 : J 0 = 1)
    (hadd : ∀ s t, J (s + t) = J s * J t) (hB : HasDerivAt J B 0) (t : ℝ) :
    J t = NormedSpace.exp (t • B) := by
  have hd : ∀ t, HasDerivAt J (B * J t) t := by
    intro t
    have h1 : HasDerivAt (fun s => J (s - t)) B t := by
      apply HasDerivAt.comp_sub_const
      rwa [sub_self]
    have h2 := h1.mul_const (J t)
    have e : (fun s => J (s - t) * J t) = J := by
      funext s
      rw [← hadd, sub_add_cancel]
    rwa [e] at h2
  have hφ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-B)) * J u) 0 u := by
    intro u
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) u).mul (hd u)
    convert h using 1
    rw [mul_assoc, ← mul_add, neg_mul, neg_add_cancel, mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt) (fun u => (hφ u).deriv) t 0
  simp only [zero_smul, NormedSpace.exp_zero, h0, mul_one] at hc
  have hL : ∀ (C : 𝔸) (u : ℝ), NormedSpace.exp (u • (-C)) * NormedSpace.exp (u • C) = 1 := by
    intro C u
    have hψ : ∀ v : ℝ, HasDerivAt
        (fun v : ℝ => NormedSpace.exp (v • (-C)) * NormedSpace.exp (v • C)) 0 v := by
      intro v
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-C) v).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) C v)
      convert h using 1
      rw [mul_assoc, ← mul_add, neg_mul, neg_add_cancel, mul_zero]
    have := is_const_of_deriv_eq_zero (fun v => (hψ v).differentiableAt) (fun v => (hψ v).deriv) u 0
    simpa using this
  have hinv : NormedSpace.exp (t • B) * NormedSpace.exp (t • (-B)) = 1 := by
    have := hL (-B) t
    rwa [neg_neg] at this
  calc J t = NormedSpace.exp (t • B) * (NormedSpace.exp (t • (-B)) * J t) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = NormedSpace.exp (t • B) := by rw [hc, mul_one]

end OneParameterGroup

section HyperbolicBranch

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix

open scoped Matrix.Norms.Operator in
/-- I.12.C02, the members of the hyperbolic branch from the group: for `p, q > 0`, a one-parameter
group of maps that is differentiable at zero, in the parameter `η` that is `λ = √(p q)` times the
parameter in which the generator `B`, with the entries `p`, `q` off the diagonal, is the derivative
at zero, has the members `J(η)` with the constant `c = √(q / p)`. -/
theorem hyperbolic_group_members (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h0 : J 0 = 1) (hadd : ∀ s t, J (s + t) = J s * J t)
    (hB : HasDerivAt J ((1 / Real.sqrt (p * q)) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) 0)
    (η : ℝ) : J η = hyp (Real.sqrt (q / p)) η := by
  rw [one_parameter_group_eq_exp J _ h0 hadd hB η, smul_smul, mul_one_div]
  exact hyperbolic_members_are_exponentials p q hp hq η

open scoped Matrix.Norms.Operator in
/-- I.12.C02, the case `p, q < 0`: with `λ = √(p q)` and `c = √(q / p)`, the exponential of
`(η / λ) B` is the member `J(−η)` of the same family. -/
theorem hyperbolic_members_negative_entries (p q : ℝ) (hp : p < 0) (hq : q < 0) (η : ℝ) :
    NormedSpace.exp ((η / Real.sqrt (p * q)) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = hyp (Real.sqrt (q / p)) (-η) := by
  obtain ⟨h1, h2⟩ := characteristic_constant (-p) (-q) (by linarith) (by linarith)
  rw [neg_mul_neg, neg_div_neg_eq] at h1 h2
  have hpq : 0 < p * q := mul_pos_of_neg_of_neg hp hq
  have hl : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
  have hsq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q := Real.mul_self_sqrt hpq.le
  set l := Real.sqrt (p * q) with hldef
  have hM : ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      * ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, generator_square, smul_smul, smul_smul]
    have : 1 / l * (1 / l) * (p * q) = 1 := by
      rw [← hsq]; field_simp
    rw [this, one_smul]
  have e : (η / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = η • ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [smul_smul]; congr 1; ring
  rw [e]
  refine (exp_smul_of_sq_eq_one _ hM η).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyp]
  · have : l⁻¹ * p = -(1 / Real.sqrt (q / p)) := by rw [← h1]; ring
    rw [this]; ring
  · have : l⁻¹ * q = -Real.sqrt (q / p) := by rw [← h2]; ring
    rw [this]; ring

end HyperbolicBranch

/-! ## I.16.X02: uniqueness -/

/-- A function on the line with `ẏ = −k y` is `y(0) e^{−k t}`. -/
theorem decay_solution_unique (k : ℝ) (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (-k * y t) t) (t : ℝ) :
    y t = y 0 * Real.exp (-(k * t)) := by
  have he : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Real.exp (k * τ)) (k * Real.exp (k * τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => k * τ) k τ := by
      simpa using (hasDerivAt_id τ).const_mul k
    have h2 := h1.exp
    convert h2 using 1
    ring
  have hg : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => y τ * Real.exp (k * τ)) 0 τ := by
    intro τ
    have h := (hy τ).mul (he τ)
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun τ => (hg τ).differentiableAt) (fun τ => (hg τ).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- I.16.X02, uniqueness: every pair of functions on the line with `ẋ = −a x + b s`, `ṡ = −c s`
and the initial values `x₀`, `s₀` is the displayed pair, for `a ≠ c` and for `a = c`. -/
theorem decaying_pair_unique (a b c x₀ s₀ : ℝ) (x s : ℝ → ℝ)
    (hs : ∀ t, HasDerivAt s (-c * s t) t) (hx : ∀ t, HasDerivAt x (-a * x t + b * s t) t)
    (hx0 : x 0 = x₀) (hs0 : s 0 = s₀) (t : ℝ) :
    s t = s₀ * Real.exp (-(c * t)) ∧
    (a ≠ c → x t = x₀ * Real.exp (-(a * t))
        + b * s₀ * (Real.exp (-(c * t)) - Real.exp (-(a * t))) / (a - c)) ∧
    (a = c → x t = x₀ * Real.exp (-(a * t)) + b * s₀ * t * Real.exp (-(a * t))) := by
  have hs' : ∀ τ, s τ = s₀ * Real.exp (-(c * τ)) := by
    intro τ
    rw [← hs0]
    exact decay_solution_unique c s hs τ
  refine ⟨hs' t, fun hac => ?_, fun hac => ?_⟩
  · have hd : ∀ τ, HasDerivAt (fun τ => x τ - (x₀ * Real.exp (-(a * τ))
        + b * s₀ * (Real.exp (-(c * τ)) - Real.exp (-(a * τ))) / (a - c)))
        (-a * (x τ - (x₀ * Real.exp (-(a * τ))
        + b * s₀ * (Real.exp (-(c * τ)) - Real.exp (-(a * τ))) / (a - c)))) τ := by
      intro τ
      have h := (hx τ).sub (decaying_pair_solution a b c x₀ s₀ hac τ).2.1
      convert h using 1
      rw [hs' τ]
      ring
    have h := decay_solution_unique a _ hd t
    simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, mul_one, zero_div, add_zero, hx0,
      zero_mul] at h
    linarith
  · subst hac
    have hd : ∀ τ, HasDerivAt (fun τ => x τ - (x₀ * Real.exp (-(a * τ))
        + b * s₀ * τ * Real.exp (-(a * τ))))
        (-a * (x τ - (x₀ * Real.exp (-(a * τ)) + b * s₀ * τ * Real.exp (-(a * τ))))) τ := by
      intro τ
      have h := (hx τ).sub (decaying_pair_equal_rates a b x₀ s₀ τ).2.1
      convert h using 1
      rw [hs' τ]
      ring
    have h := decay_solution_unique a _ hd t
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, zero_mul, add_zero, hx0, sub_self] at h
    linarith

/-! ## I.03.P01: a law on a convex set of values -/

section ConvexLaw

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]

/-- The weighted mean of a finite family of values of a convex set, with positive weights, lies
in the set. -/
theorem weighted_mean_mem_convex (S : Set E) (hS : Convex ℝ S) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (x : ι → E) (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) (hx : ∀ i ∈ s, x i ∈ S) :
    (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i ∈ S := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  have := hS.sum_mem (t := s) (w := fun i => w i / ∑ j ∈ s, w j) (z := x)
    (fun i hi => div_nonneg (hw i hi).le hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne']) hx
  have e : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) • x i = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rwa [e] at this

/-- The weighted mean of a family with one member more, as a mean of two values: the new member
and the weighted mean of the others. -/
theorem weighted_mean_split {H : Type*} [AddCommGroup H] [Module ℝ H] (a W : ℝ) (ha : 0 < a)
    (hW : 0 < W) (p q : H) :
    (a + W)⁻¹ • (a • p + q) = (a / (a + W)) • p + (1 - a / (a + W)) • (W⁻¹ • q) := by
  have h1 : a + W ≠ 0 := by positivity
  rw [smul_add, smul_smul, smul_smul]
  congr 2
  · rw [div_eq_inv_mul]
  · field_simp
    ring

/-- I.03.P01 for values in a real vector space: a change of values `F` commutes with the weighted
mean for all finite families of values of a convex set `S` and all positive weights exactly when
`F` is affine on `S`, that is, `F (l x + (1 − l) y) = l F x + (1 − l) F y` for `x`, `y` in `S` and
`l` between `0` and `1`. -/
theorem mean_commutes_on_convex_set_iff_affine (S : Set E) (hS : Convex ℝ S) (F : E → G) :
    (∀ (ι : Type) (s : Finset ι) (w : ι → ℝ) (x : ι → E), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        (∀ i ∈ s, x i ∈ S) →
        F ((∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i) = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • F (x i))
      ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
          F (l • x + (1 - l) • y) = l • F x + (1 - l) • F y := by
  constructor
  · intro h x hx y hy l h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp
    rcases h1.eq_or_lt with rfl | h1
    · simp
    have := h Bool Finset.univ (fun b => if b then l else 1 - l) (fun b => if b then x else y)
      Finset.univ_nonempty (fun b _ => by cases b <;> simp <;> linarith)
      (fun b _ => by cases b <;> simpa)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at this
    rw [add_sub_cancel, inv_one, one_smul, one_smul] at this
    exact this
  · intro h ι s w x hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      intro hw hx
      have := (hw a (Finset.mem_singleton_self a)).ne'
      simp [smul_smul, this]
    | cons a s ha hs ih =>
      intro hw hx
      have hws : ∀ i ∈ s, 0 < w i := fun i hi => hw i (Finset.mem_cons.mpr (Or.inr hi))
      have hxs : ∀ i ∈ s, x i ∈ S := fun i hi => hx i (Finset.mem_cons.mpr (Or.inr hi))
      have hwa : 0 < w a := hw a (Finset.mem_cons_self a s)
      have hxa : x a ∈ S := hx a (Finset.mem_cons_self a s)
      have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hws hs
      have hm := weighted_mean_mem_convex S hS s w x hs hws hxs
      have ih' := ih hws hxs
      rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
      set W := ∑ i ∈ s, w i with hWdef
      have hl0 : 0 ≤ w a / (w a + W) := by positivity
      have hl1 : w a / (w a + W) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [weighted_mean_split (w a) W hwa hW, weighted_mean_split (w a) W hwa hW,
        h _ hxa _ hm _ hl0 hl1, ih']

/-- I.03.P01, "a family of equal values shows that the map of the aggregates can only be the
change of values itself", for a law on a set of values: a map `V` of the aggregates that agrees
with the weighted mean of the transformed members for the families of values of `S` agrees with
`F` on `S`. -/
theorem aggregate_map_eq_law_on_set (S : Set E) (F V : E → G)
    (h : ∀ (ι : Type) (s : Finset ι) (w : ι → ℝ) (x : ι → E), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        (∀ i ∈ s, x i ∈ S) →
        V ((∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i) = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • F (x i))
    (c : E) (hc : c ∈ S) : V c = F c := by
  have := h Unit {()} (fun _ => 1) (fun _ => c) ⟨(), Finset.mem_singleton_self _⟩
    (fun _ _ => one_pos) (fun _ _ => hc)
  simpa using this

/-- I.03.P01, "exactly the affine ones descend", for a law on a convex set of values of a real
vector space: a map `V` of the aggregates with which the change of values `F` descends along the
weighted mean, for all finite families of values of `S` and all positive weights, exists exactly
when `F` is affine on `S`. -/
theorem mean_descends_on_convex_set_iff_affine (S : Set E) (hS : Convex ℝ S) (F : E → G) :
    (∃ V : E → G, ∀ (ι : Type) (s : Finset ι) (w : ι → ℝ) (x : ι → E), s.Nonempty →
        (∀ i ∈ s, 0 < w i) → (∀ i ∈ s, x i ∈ S) →
        V ((∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i) = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • F (x i))
      ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
          F (l • x + (1 - l) • y) = l • F x + (1 - l) • F y := by
  rw [← mean_commutes_on_convex_set_iff_affine S hS F]
  constructor
  · rintro ⟨V, hV⟩ ι s w x hs hw hx
    rw [← hV ι s w x hs hw hx]
    exact (aggregate_map_eq_law_on_set S F V hV _
      (weighted_mean_mem_convex S hS s w x hs hw hx)).symm
  · intro h
    exact ⟨F, h⟩

/-- I.03.P01 on a convex set of the line, in the form with the weighted mean written as a
quotient: a map of the aggregates with which `F` descends along the weighted mean, for all finite
families of values of the convex set `S` and all positive weights, exists exactly when `F` is
affine on `S`. -/
theorem mean_descends_on_convex_iff_affine (S : Set ℝ) (hS : Convex ℝ S) (F : ℝ → ℝ) :
    (∃ V : ℝ → ℝ, ∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        (∀ i ∈ s, x i ∈ S) →
        V ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) = (∑ i ∈ s, w i * F (x i)) / ∑ i ∈ s, w i)
      ↔ ∃ α β : ℝ, ∀ x ∈ S, F x = α + β * x := by
  rw [← mean_commutes_on_convex_iff_affine S hS F]
  constructor
  · rintro ⟨V, hV⟩ ι s w x hs hw hx
    rw [← hV ι s w x hs hw hx]
    have hmem : (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i ∈ S := by
      have := weighted_mean_mem_convex S hS s w x hs hw hx
      simpa [div_eq_inv_mul] using this
    have := hV Unit {()} (fun _ => 1) (fun _ => (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i)
      ⟨(), Finset.mem_singleton_self _⟩ (fun _ _ => one_pos) (fun _ _ => hmem)
    simpa using this.symm
  · intro h
    exact ⟨F, h⟩

end ConvexLaw

/-! ## I.03.X02: every bracketing, over an ordered field -/

section Bracketings

variable {K : Type*} [Field K]

/-- The aggregation that carries a weight, `(w₁, x₁) ⊕ (w₂, x₂)`, over a field. -/
def waggIn (p q : K × K) : K × K :=
  (p.1 + q.1, (p.1 * p.2 + q.1 * q.2) / (p.1 + q.1))

/-- Over the rational numbers this is the aggregation `PhaseOne.wagg`. -/
theorem waggIn_rat (p q : ℚ × ℚ) : waggIn p q = PhaseOne.wagg p q := rfl

/-- A bracketing of a finite family of weighted values. -/
inductive Bracketing (K : Type*) where
  | leaf : K × K → Bracketing K
  | node : Bracketing K → Bracketing K → Bracketing K

/-- The members of a bracketing, from left to right. -/
def Bracketing.members : Bracketing K → List (K × K)
  | .leaf p => [p]
  | .node l r => l.members ++ r.members

/-- The aggregate of a bracketing: the aggregation is applied as the brackets say. -/
def Bracketing.aggregate : Bracketing K → K × K
  | .leaf p => p
  | .node l r => waggIn l.aggregate r.aggregate

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- I.03.X02, "it gives the weighted mean of a family in every bracketing", over every ordered
field, in particular over the real numbers: for positive weights the aggregate of every bracketing
is the total weight and the weighted mean of the members. -/
theorem bracketing_aggregate (t : Bracketing K) (h : ∀ p ∈ t.members, 0 < p.1) :
    t.aggregate = ((t.members.map Prod.fst).sum,
      (t.members.map fun p => p.1 * p.2).sum / (t.members.map Prod.fst).sum) ∧
      0 < (t.members.map Prod.fst).sum := by
  induction t with
  | leaf p =>
    have hp : 0 < p.1 := h p (by simp [Bracketing.members])
    simp [Bracketing.members, Bracketing.aggregate, hp, hp.ne']
  | node l r ihl ihr =>
    obtain ⟨hl, hlp⟩ := ihl fun p hp => h p (by simp [Bracketing.members, hp])
    obtain ⟨hr, hrp⟩ := ihr fun p hp => h p (by simp [Bracketing.members, hp])
    simp only [Bracketing.members, Bracketing.aggregate, List.map_append, List.sum_append]
    rw [hl, hr]
    refine ⟨?_, by positivity⟩
    simp only [waggIn]
    congr 1
    rw [mul_div_cancel₀ _ hlp.ne', mul_div_cancel₀ _ hrp.ne']

/-- I.03.X02 over every ordered field: for positive weights the aggregation is associative and
commutative. -/
theorem waggIn_assoc_comm (p q r : K × K) (hp : 0 < p.1) (hq : 0 < q.1) (hr : 0 < r.1) :
    waggIn (waggIn p q) r = waggIn p (waggIn q r) ∧ waggIn p q = waggIn q p := by
  constructor
  · have h1 := (bracketing_aggregate (.node (.node (.leaf p) (.leaf q)) (.leaf r))
      (by simp [Bracketing.members, hp, hq, hr])).1
    have h2 := (bracketing_aggregate (.node (.leaf p) (.node (.leaf q) (.leaf r)))
      (by simp [Bracketing.members, hp, hq, hr])).1
    simp only [Bracketing.aggregate] at h1 h2
    rw [h1, h2]
    simp [Bracketing.members]
  · simp only [waggIn]
    rw [add_comm p.1 q.1, add_comm (p.1 * p.2)]

/-- I.03.X02 over every ordered field: the aggregation is not invertible,
`(1, 0) ⊕ (1, 2) = (2, 1) = (1, 1) ⊕ (1, 1)`. -/
theorem waggIn_not_injective :
    waggIn ((1, 0) : K × K) (1, 2) = (2, 1) ∧ waggIn ((1, 1) : K × K) (1, 1) = (2, 1) ∧
      ((1, 0) : K × K) ≠ (1, 1) := by
  refine ⟨?_, ?_, by simp⟩ <;> simp only [waggIn, Prod.mk.injEq] <;> norm_num

end Bracketings

/-! ## I.10.P01 -/

/-- I.10.P01, the invariance without continuity: for every density and reading, collected in `g`,
and every `h`, the integral against `√h ds` over the image of a measurable set of coordinates
under an injective differentiable change of coordinate `s = φ u`, increasing or decreasing, is the
integral in the coordinate `u`, in which `h` has become `h φ'²`. -/
theorem scale_measure_invariant_general (g h φ φ' : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hφ : ∀ u ∈ s, HasDerivWithinAt φ (φ' u) s u) (hinj : Set.InjOn φ s) :
    ∫ u in s, g (φ u) * Real.sqrt (h (φ u) * φ' u ^ 2) = ∫ t in φ '' s, g t * Real.sqrt (h t) := by
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs hφ hinj]
  congr 1
  funext u
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, smul_eq_mul]
  ring

/-! ## I.20.T02 (1): the composite reading -/

section CompositeReading

variable {Λ E F : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- I.20.T02 (1) for the composite reading, with values in any normed space: let `P` be jointly
differentiable in the parameter of the rule and the argument, and let a path `(l t, Z t)` be
differentiable over an interval `s` of parameters. Then the reading along the path is
differentiable with the rate of I.20.T01, the change of the argument plus the change of the rule,
as its derivative; and the reading stays zero on `s` exactly when it is zero at one parameter of
`s` and that rate vanishes at every parameter of `s`. -/
theorem composite_reading_stays_zero_iff (P : Λ × E → F) (P' : Λ × E → (Λ × E) →L[ℝ] F)
    (hP : ∀ z, HasFDerivAt P (P' z) z) (s : Set ℝ) (hs : Convex ℝ s)
    (hne : (interior s).Nonempty) (l l' : ℝ → Λ) (Z Z' : ℝ → E)
    (hl : ∀ t ∈ s, HasDerivWithinAt l (l' t) s t) (hZ : ∀ t ∈ s, HasDerivWithinAt Z (Z' t) s t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ s) :
    (∀ t ∈ s, HasDerivWithinAt (fun t => P (l t, Z t))
      (P' (l t, Z t) (0, Z' t) + P' (l t, Z t) (l' t, 0)) s t) ∧
    ((∀ t ∈ s, P (l t, Z t) = 0) ↔
      (P (l t₀, Z t₀) = 0 ∧
        ∀ t ∈ s, P' (l t, Z t) (0, Z' t) + P' (l t, Z t) (l' t, 0) = 0)) := by
  have hr : ∀ t ∈ s, HasDerivWithinAt (fun t => P (l t, Z t))
      (P' (l t, Z t) (0, Z' t) + P' (l t, Z t) (l' t, 0)) s t := by
    intro t ht
    have h := (hP (l t, Z t)).comp_hasDerivWithinAt t ((hl t ht).prodMk (hZ t ht))
    have e : P' (l t, Z t) (0, Z' t) + P' (l t, Z t) (l' t, 0) = P' (l t, Z t) (l' t, Z' t) := by
      rw [← map_add]; simp
    rw [e]
    exact h
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hne
  refine ⟨hr, ?_, ?_⟩
  · intro h
    refine ⟨h t₀ ht₀, fun t ht => ?_⟩
    have h0 : HasDerivWithinAt (fun t => P (l t, Z t)) 0 s t :=
      (hasDerivWithinAt_const t s (0 : F)).congr (fun y hy => h y hy) (h t ht)
    exact (hu t ht).eq_deriv _ (hr t ht) h0
  · rintro ⟨h0, hd⟩ t ht
    have hdiff : DifferentiableOn ℝ (fun t => P (l t, Z t)) s :=
      fun y hy => (hr y hy).differentiableWithinAt
    have hb := hs.norm_image_sub_le_of_norm_derivWithin_le (C := 0) hdiff
      (fun y hy => by rw [(hr y hy).derivWithin (hu y hy), hd y hy, norm_zero]) ht₀ ht
    rw [zero_mul, norm_le_zero_iff, h0, sub_zero] at hb
    exact hb

end CompositeReading

/-! ## I.12.C03 -/

section Matching

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix

/-- I.12.C03, the two readings from the map: with `dx = u dt`, the member `J(η)` gives the clock
reading `dt₂ = dt₁ (cosh η + (u / c) sinh η)`, and the pair `(ω, k)`, which transforms by the
transpose of the map, gives the frequency reading `ω₂ = ω₁ cosh η + c k sinh η`. -/
theorem matching_readings_from_map (c η dt u ω k : ℝ) :
    (hyp c η *ᵥ ![dt, u * dt]) 0 = dt * (Real.cosh η + u / c * Real.sinh η) ∧
      ((hyp c η)ᵀ *ᵥ ![ω, k]) 0 = ω * Real.cosh η + c * k * Real.sinh η := by
  constructor
  · simp [hyp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [hyp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- I.12.C03 with unit vectors as the directions of comparison: the relation `ω₁ dt₂ = ω₂ dt₁`
holds for every unit direction exactly when `k = ω₁ u / c²`. -/
theorem matching_unit_directions (η c ω dt : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hdt : dt ≠ 0) :
    (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → ω * (dt * (Real.cosh η + (n ⬝ᵥ u) / c * Real.sinh η))
        = (ω * Real.cosh η + c * (n ⬝ᵥ k) * Real.sinh η) * dt) ↔ k = (ω / c ^ 2) • u := by
  constructor
  · intro h
    have hs : Real.sinh η ≠ 0 := fun h => hη (Real.sinh_eq_zero.mp h)
    funext i
    have hi := h (Pi.single i 1) (by simp)
    simp only [single_dotProduct, one_mul] at hi
    have h1 : dt * Real.sinh η * (ω * u i / c - c * k i) = 0 := by linear_combination hi
    have h2 : ω * u i / c - c * k i = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (mul_ne_zero hdt hs)
      · exact h3
    have h3 : ω * u i = c ^ 2 * k i := by
      field_simp at h2
      linarith
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, h3, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  · intro h n _
    exact (matching_cross_multiplied η c ω dt k u hη hc hdt).mpr h n

/-- I.12.C03 as worded, in the form `ω₁ dt₂ = ω₂ dt₁`: with the two readings taken from the map
`J(η)` along the direction of comparison `n`, the clock reading from the increment
`(dt, (n·u) dt)` and the frequency reading from the pair `(ω, n·k)` by the transpose, the two
ratios agree for every unit direction of comparison exactly when `k = ω u / c²`. -/
theorem matching_from_map_iff (η c ω dt : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hdt : dt ≠ 0) :
    (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 →
        ω * (hyp c η *ᵥ ![dt, (n ⬝ᵥ u) * dt]) 0 = ((hyp c η)ᵀ *ᵥ ![ω, n ⬝ᵥ k]) 0 * dt)
      ↔ k = (ω / c ^ 2) • u := by
  rw [← matching_unit_directions η c ω dt k u hη hc hdt]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  rw [(matching_readings_from_map c η dt (n ⬝ᵥ u) ω (n ⬝ᵥ k)).1,
    (matching_readings_from_map c η dt (n ⬝ᵥ u) ω (n ⬝ᵥ k)).2]

end Matching

/-! ## I.15.X01 -/

section FunctionsOfQuantity

open Matrix

variable {n ι K : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Field K]

/-- A polynomial in a quantity with the resolution `Q = ∑ q i • E i` into mutually orthogonal
projections that add to the identity is `∑ f (q i) • E i`. -/
theorem resolution_aeval (E : ι → Matrix n n K) (q : ι → K)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) (f : Polynomial K) :
    Polynomial.aeval (∑ i, q i • E i) f = ∑ i, f.eval (q i) • E i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, resolution_pow E q hE h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]

/-- I.15.X01, the remark in parentheses, for every function: let `Q = ∑ q i • E i` be resolved
into mutually orthogonal projections that add to the identity. Every function `f` of the values of
`Q` agrees on them with a polynomial `g`; the matrix `g(Q)` is `∑ f (q i) • E i` whatever such
polynomial is taken, so that it is the function `f(Q)` of the quantity; and its expectation in
every `ρ` is given by the weights, `Tr (ρ f(Q)) = ∑ f (q i) Tr (ρ E i)`. -/
theorem spectral_weights_read_functions (E : ι → Matrix n n K) (q : ι → K)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) (f : K → K) :
    (∃ g : Polynomial K, ∀ i, g.eval (q i) = f (q i)) ∧
    ∀ g : Polynomial K, (∀ i, g.eval (q i) = f (q i)) →
      Polynomial.aeval (∑ i, q i • E i) g = ∑ i, f (q i) • E i ∧
      ∀ ρ : Matrix n n K,
        (ρ * Polynomial.aeval (∑ i, q i • E i) g).trace = ∑ i, f (q i) * (ρ * E i).trace := by
  classical
  refine ⟨⟨Lagrange.interpolate (Finset.univ.image q) id f, fun i => ?_⟩, fun g hg => ?_⟩
  · exact Lagrange.eval_interpolate_at_node f (Function.injective_id.injOn)
      (Finset.mem_image_of_mem q (Finset.mem_univ i))
  · have key : Polynomial.aeval (∑ i, q i • E i) g = ∑ i, f (q i) • E i := by
      rw [resolution_aeval E q hE h1]
      exact Finset.sum_congr rfl fun i _ => by rw [hg i]
    refine ⟨key, fun ρ => ?_⟩
    rw [key, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end FunctionsOfQuantity

/-! ## I.17.C01 -/

section Divergence

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory

/-- I.17.C01, "it diverges whenever `g θ` is a multiple of `π`": for the weights `(j + 1)⁻³` on
the occupations `n = m = j`, the series of `D`, with the factor `(j + 1)²` and the phase of
`ε₁ + ε₂ + g (2 j + 1)` in the occupation `(j, j)`, is not summable when `g θ` is an integer
multiple of `π`; this includes `θ = 0`. -/
theorem mixture_four_point_diverges (ε₁ ε₂ g θ : ℝ) (m : ℤ) (h : g * θ = m * Real.pi) :
    ¬ Summable (fun j : ℕ => ((1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) * (((j : ℂ) + 1) * ((j : ℂ) + 1))
      * ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1)))) := by
  have hph : ∀ j : ℕ, ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1))) = ph (θ * (ε₁ + ε₂ + g)) := by
    intro j
    have e : θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1))
        = θ * (ε₁ + ε₂ + g) + 2 * j * (m * Real.pi) := by
      rw [← h]; ring
    rw [e, ph_add]
    have : ph (2 * j * (m * Real.pi)) = 1 := by
      unfold ph
      rw [Complex.exp_eq_one_iff]
      refine ⟨-((j : ℤ) * m), ?_⟩
      push_cast
      ring
    rw [this, mul_one]
  have hc : ph (θ * (ε₁ + ε₂ + g)) ≠ 0 := by unfold ph; exact Complex.exp_ne_zero _
  intro hsum
  have h1 : Summable (fun j : ℕ => ph (θ * (ε₁ + ε₂ + g)) * ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) := by
    convert hsum using 1
    funext j
    rw [hph j, mul_comm]
    congr 1
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast this
    push_cast
    field_simp
  rw [summable_mul_left_iff hc, Complex.summable_ofReal] at h1
  have h3 : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ))) := by
    convert h1 using 1
    funext j
    push_cast
    rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

end Divergence

/-! ## I.08.D03 -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- I.08.D03, "from the dependence on `|k|` only": for a branch that depends on the wave number
through its length only, `ω(k) = f(|k|)`, the rate of place is `f'(|k|) k / |k|`. If `f'(0) = 0`
and `f'` has the derivative `ω''(0)` at zero, then the derivative of the rate of place at rest is
`ω''(0)` times the identity. -/
theorem radial_rate_derivative_at_rest (f' : ℝ → ℝ) (c : ℝ) (h0 : f' 0 = 0)
    (hc : HasDerivAt f' c 0) :
    HasFDerivAt (fun k : E => (f' ‖k‖ * ‖k‖⁻¹) • k) (c • ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hc
  intro ε hε
  have h1 := hc hε
  have hn : Filter.Tendsto (fun k : E => ‖k‖) (nhds 0) (nhds 0) := by
    simpa using (continuous_norm (E := E)).tendsto 0
  filter_upwards [hn.eventually h1] with k hk
  simp only [zero_add, h0, sub_zero, norm_zero, inv_zero, mul_zero, zero_smul, smul_eq_mul,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_norm] at hk ⊢
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hpos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    have e : (f' ‖k‖ * ‖k‖⁻¹) • k - c • k = ((f' ‖k‖ - ‖k‖ * c) * ‖k‖⁻¹) • k := by
      rw [← sub_smul]
      congr 1
      field_simp
    rw [e, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    exact hk

/-- I.08.D03 with the dependence on `|k|` only: a packet at rest on a branch `ω(k) = f(|k|)`,
with `f'(0) = 0` and `f''(0) = ω''(0)`, whose wave number changes at the rate `F / a`, is
accelerated by `ω''(0) F / a`. -/
theorem packet_acceleration_at_rest_radial (f' : ℝ → ℝ) (c : ℝ) (h0 : f' 0 = 0)
    (hc : HasDerivAt f' c 0) (k : ℝ → E) (F : E) (a t : ℝ) (hrest : k t = 0)
    (hk : HasDerivAt k (a⁻¹ • F) t) :
    HasDerivAt (fun s => (f' ‖k s‖ * ‖k s‖⁻¹) • k s) ((c / a) • F) t :=
  packet_acceleration_at_rest (fun k : E => (f' ‖k‖ * ‖k‖⁻¹) • k) c k F a t hrest
    (radial_rate_derivative_at_rest f' c h0 hc) hk

end Radial

/-! ## I.09.P01 -/

section ModelDomain

open Matrix

/-- I.09.P01, the eigenvalues for two components and complex self-adjoint `x`: the matrix with
the rows `(a, b)`, `(b̄, −a)`, `a` real, is self-adjoint and traceless with
`|x|² = Tr x² = 2 (a² + |b|²)`; for `|x|² ≤ 1` and `w = √(1 − |x|²)` the characteristic
determinant of `Q(x) = x + √((1 − |x|²)/2) · 1` is `(λ − (w + |x|)/√2) (λ − (w − |x|)/√2)`. -/
theorem model_eigenvalues_two_complex (a : ℝ) (b : ℂ) (h : 2 * (a ^ 2 + Complex.normSq b) ≤ 1) :
    let x : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; (starRingEnd ℂ) b, -(a : ℂ)]
    let t : ℝ := 2 * (a ^ 2 + Complex.normSq b)
    x.IsHermitian ∧ x.trace = 0 ∧ (x * x).trace = (t : ℂ) ∧
    ∀ l : ℂ, (x + ((Real.sqrt ((1 - t) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
      = (l - (((Real.sqrt (1 - t) + Real.sqrt t) / Real.sqrt 2 : ℝ) : ℂ))
        * (l - (((Real.sqrt (1 - t) - Real.sqrt t) / Real.sqrt 2 : ℝ) : ℂ)) := by
  intro x t
  have hb : b * (starRingEnd ℂ) b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have ht0 : 0 ≤ t := by have := Complex.normSq_nonneg b; positivity
  refine ⟨?_, ?_, ?_, fun l => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.conjTranspose_apply]
  · simp [x, Matrix.trace, Fin.sum_univ_two]
  · simp only [x, t, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    linear_combination 2 * hb
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hc : Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t) / Real.sqrt 2 :=
      Real.sqrt_div (by linarith) 2
    have hN : (Real.sqrt t / Real.sqrt 2) ^ 2 = a ^ 2 + Complex.normSq b := by
      rw [div_pow, Real.sq_sqrt ht0, Real.sq_sqrt (by norm_num)]
      simp only [t]; ring
    have hN' : ((Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (Complex.normSq b : ℂ) := by
      exact_mod_cast hN
    have e1 : (((Real.sqrt (1 - t) + Real.sqrt t) / Real.sqrt 2 : ℝ) : ℂ)
        = ((Real.sqrt (1 - t) / Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1; ring
    have e2 : (((Real.sqrt (1 - t) - Real.sqrt t) / Real.sqrt 2 : ℝ) : ℂ)
        = ((Real.sqrt (1 - t) / Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; ring
    rw [hc, e1, e2]
    simp only [x, Matrix.det_fin_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, mul_zero, add_zero, sub_zero]
    linear_combination hN' - hb

/-- I.09.P01: every traceless self-adjoint complex matrix of size two has the rows `(a, b)`,
`(b̄, −a)` with `a` real. -/
theorem traceless_selfAdjoint_two_form (x : Matrix (Fin 2) (Fin 2) ℂ) (hx : x.IsHermitian)
    (htr : x.trace = 0) :
    x = !![((x 0 0).re : ℂ), x 0 1; (starRingEnd ℂ) (x 0 1), -((x 0 0).re : ℂ)] := by
  have h00 : (starRingEnd ℂ) (x 0 0) = x 0 0 := by
    have := congrFun (congrFun hx 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h10 : (starRingEnd ℂ) (x 0 1) = x 1 0 := by
    have := congrFun (congrFun hx 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  have hre : ((x 0 0).re : ℂ) = x 0 0 := Complex.conj_eq_iff_re.mp h00
  have h11 : x 1 1 = -x 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hre, h10, h11]

/-- I.09.P01, three components: for `x = diag(2, −1, −1)/√10`, traceless with `|x|² = 3/5`, the
added multiple of the identity is `√(2/15)`, which lies between `1/√10` and `2/√10`; `Q(x)` is
positive definite, and `Q(−x)` is not positive semidefinite: the domain is not kept by the change
of `x` into `−x`. -/
theorem model_domain_three_not_ball :
    let d : Fin 3 → ℝ := ![2 / Real.sqrt 10, -(1 / Real.sqrt 10), -(1 / Real.sqrt 10)]
    let x : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    x.trace = 0 ∧ (x * x).trace = 3 / 5 ∧ ((-x) * (-x)).trace = 3 / 5 ∧
      Real.sqrt ((1 - 3 / 5) / (3 : ℕ)) = Real.sqrt (2 / 15) ∧
      (1 / Real.sqrt 10 < Real.sqrt (2 / 15) ∧ Real.sqrt (2 / 15) < 2 / Real.sqrt 10) ∧
      (x + Real.sqrt (2 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef ∧
      ¬ (-x + Real.sqrt (2 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  intro d x
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have h10p : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hc : Real.sqrt (2 / 15) * Real.sqrt (2 / 15) = 2 / 15 := Real.mul_self_sqrt (by norm_num)
  have hcp : 0 < Real.sqrt (2 / 15) := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (1 / Real.sqrt 10) * (1 / Real.sqrt 10) = 1 / 10 := by
    rw [div_mul_div_comm, h10, one_mul]
  have hlo : 1 / Real.sqrt 10 < Real.sqrt (2 / 15) := by
    have : 0 < 1 / Real.sqrt 10 := by positivity
    nlinarith
  have hhi : Real.sqrt (2 / 15) < 2 / Real.sqrt 10 := by
    have : 0 < 1 / Real.sqrt 10 := by positivity
    have e : 2 / Real.sqrt 10 = 2 * (1 / Real.sqrt 10) := by ring
    rw [e]
    nlinarith
  have htr : (x * x).trace = 3 / 5 := by
    simp only [x, d, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
    have e : 2 / Real.sqrt 10 = 2 * (1 / Real.sqrt 10) := by ring
    have e' : (Real.sqrt 10)⁻¹ = 1 / Real.sqrt 10 := by ring
    rw [e, e']
    nlinarith
  refine ⟨?_, htr, by rw [neg_mul_neg]; exact htr, by norm_num, ⟨hlo, hhi⟩, ?_, ?_⟩
  · simp only [x, d, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
    ring
  · have e : x + Real.sqrt (2 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = Matrix.diagonal fun i => d i + Real.sqrt (2 / 15) := by
      simp only [x]
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext i; simp
    rw [e, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · show (0 : ℝ) < 2 / Real.sqrt 10 + Real.sqrt (2 / 15)
      positivity
    · show (0 : ℝ) < -(1 / Real.sqrt 10) + Real.sqrt (2 / 15)
      linarith
    · show (0 : ℝ) < -(1 / Real.sqrt 10) + Real.sqrt (2 / 15)
      linarith
  · intro hps
    have e : -x + Real.sqrt (2 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = Matrix.diagonal fun i => -d i + Real.sqrt (2 / 15) := by
      simp only [x]
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_neg, Matrix.diagonal_add]
      congr 1
      funext i; simp
    rw [e, Matrix.posSemidef_diagonal_iff] at hps
    have : (0 : ℝ) ≤ -(2 / Real.sqrt 10) + Real.sqrt (2 / 15) := hps 0
    linarith

end ModelDomain

/-! ## I.05.X01 -/

/-- I.05.X01, the zero pairing: for the pairing that is identically zero every pair is stationary,
so the projection of the stationary pairs of the multiplier action is the whole space, whatever
the residual `F` and its first variation `D` are. -/
theorem zero_pairing_projection_is_everything {k V V' A X : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [AddCommGroup V'] [Module k V'] [AddCommGroup A] [Module k A] (F : X → V)
    (D : X → A →ₗ[k] V) :
    {x : X | ∃ y : V', (∀ y' : V', (0 : V →ₗ[k] V' →ₗ[k] k) (F x) y' = 0) ∧
      ∀ h : A, (0 : V →ₗ[k] V' →ₗ[k] k) (D x h) y = 0} = Set.univ := by
  ext x
  simp

/-- I.05.X01, the zero pairing: the projection is larger than the solution set as soon as the
residual has a value that is not zero. -/
theorem zero_pairing_projection_larger {k V V' A X : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [AddCommGroup V'] [Module k V'] [AddCommGroup A] [Module k A] (F : X → V)
    (D : X → A →ₗ[k] V) (x₀ : X) (hx₀ : F x₀ ≠ 0) :
    {x : X | F x = 0} ⊂ {x : X | ∃ y : V', (∀ y' : V', (0 : V →ₗ[k] V' →ₗ[k] k) (F x) y' = 0) ∧
      ∀ h : A, (0 : V →ₗ[k] V' →ₗ[k] k) (D x h) y = 0} := by
  rw [zero_pairing_projection_is_everything F D, Set.ssubset_univ_iff]
  intro h
  have : x₀ ∈ {x : X | F x = 0} := by rw [h]; trivial
  exact hx₀ this

/-! ## I.06.T01 (2), (4) -/

/-- I.06.T01 (2), the equivalence assembled: a family `U b a` of maps is a two-way evolution,
`U a a = id` and `U c b ∘ U b a = U c a`, exactly when it has the form `U b a = V b ∘ (V a)⁻¹` for
a family of invertible maps `V a`; and two such families of frames for one evolution differ by one
common factor on the right. -/
theorem two_way_iff_ratio_of_frames {P α : Type*} (U : P → P → α → α) :
    (((∀ a x, U a a x = x) ∧ ∀ a b c x, U c b (U b a x) = U c a x) ↔
      ∃ V : P → Equiv.Perm α, ∀ a b x, U b a x = V b ((V a).symm x)) ∧
    ∀ V W : P → Equiv.Perm α, (∀ a b x, U b a x = V b ((V a).symm x)) →
      (∀ a b x, U b a x = W b ((W a).symm x)) → ∃ c : Equiv.Perm α, ∀ a, V a = W a * c := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases isEmpty_or_nonempty P with hP | ⟨⟨o⟩⟩
    · exact ⟨fun a => (hP.false a).elim, fun a => (hP.false a).elim⟩
    · exact PhaseOne.propagator_is_ratio_of_frames U h1 h2 o
  · rintro ⟨V, hV⟩
    refine ⟨fun a x => ?_, fun a b c x => ?_⟩
    · rw [hV]; simp
    · rw [hV a b, hV b c, hV a c]; simp
  · intro V W hV hW
    rcases isEmpty_or_nonempty P with hP | ⟨⟨o⟩⟩
    · exact ⟨1, fun a => (hP.false a).elim⟩
    · refine ⟨(W o)⁻¹ * V o, fun a => ?_⟩
      ext x
      have := PhaseOne.frames_unique_up_to_right_factor V W o
        (fun a b x => by rw [← hV, ← hW]) a x
      simpa using this

/-- I.06.T01 (4), second sentence: one composable evolution can carry some constraints and not
others. The two-way evolution `U b a (x, y) = (x, y + (b − a))` of the plane carries the
constraint `x = 0` and does not carry the constraint `y = 0`. -/
theorem evolution_carries_one_constraint_not_other :
    let U : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun b a z => (z.1, z.2 + (b - a))
    (∀ a z, U a a z = z) ∧ (∀ a b c z, U c b (U b a z) = U c a z) ∧
      (∀ a b z, z.1 = 0 → (U b a z).1 = 0) ∧ ¬ ∀ a b z, z.2 = 0 → (U b a z).2 = 0 := by
  intro U
  refine ⟨fun a z => by simp [U], fun a b c z => ?_, fun a b z h => h, fun h => ?_⟩
  · simp only [U, Prod.mk.injEq, true_and]; ring
  · have := h 0 1 (0, 0) rfl
    simp [U] at this

/-! ## I.07.T01 (2), (3) -/

/-- I.07.T01 (2), the semidirect law: with a pair acting by `(τ, g) G = g (τ G)`, two pairs
compose as `(τ, g) (τ', g') = (τ τ', g (τ · g'))`, where `(τ · g') x = g' (τ⁻¹ x)`. -/
theorem index_fibre_semidirect {X α : Type*} (τ τ' : Equiv.Perm X) (g g' : X → α → α)
    (G : X → α) :
    PhaseOne.actFibre g (PhaseOne.actIndex τ (PhaseOne.actFibre g' (PhaseOne.actIndex τ' G)))
      = PhaseOne.actFibre (fun x => g x ∘ g' (τ.symm x)) (PhaseOne.actIndex (τ * τ') G) := by
  funext x
  simp [PhaseOne.actFibre, PhaseOne.actIndex, Equiv.Perm.mul_def]

/-- I.07.T01 (3), in both directions: a change of the index `τ` and a change of the values `g`
commute on every family exactly when `g` is constant along the orbits of `τ`. -/
theorem index_fibre_commute_iff {X α : Type*} (τ : Equiv.Perm X) (g : X → α → α) :
    (∀ G : X → α, PhaseOne.actIndex τ (PhaseOne.actFibre g G)
        = PhaseOne.actFibre g (PhaseOne.actIndex τ G)) ↔ ∀ x, g (τ.symm x) = g x := by
  constructor
  · intro h x
    funext v
    have := congrFun (h fun _ => v) x
    simpa [PhaseOne.actFibre, PhaseOne.actIndex] using this
  · exact PhaseOne.index_fibre_commute τ g

/-! ## I.14.T03 -/

section JointWeights

open Matrix

variable {n ι κ R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [CommRing R]

/-- I.14.T03 (1), the weights add to one: the weights `Tr (ρ P i Q j)` of the joint labels add to
the trace of `ρ`, which is one for a state. -/
theorem joint_weights_sum (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (sP : ∑ i, P i = 1)
    (sQ : ∑ j, Q j = 1) (ρ : Matrix n n R) :
    ∑ i, ∑ j, (ρ * (P i * Q j)).trace = ρ.trace := by
  have h := PhaseOne.joint_projection_sum P Q sP sQ
  calc ∑ i, ∑ j, (ρ * (P i * Q j)).trace = (ρ * ∑ i, ∑ j, P i * Q j).trace := by
        simp only [Matrix.mul_sum, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.mul_one]

/-- I.14.T03 (1), a general polynomial: for `A = ∑ a i • P i` and `B = ∑ b j • Q j`, each family
consisting of mutually orthogonal projections that add to the identity, the expectation of the
polynomial `∑ c (k, l) Aᵏ Bˡ` is `∑ i j, p (a i, b j) w i j` with the weights
`w i j = Tr (ρ P i Q j)`. -/
theorem joint_weights_read_polynomials (P : ι → Matrix n n R) (Q : κ → Matrix n n R)
    (a : ι → R) (b : κ → R) (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (sP : ∑ i, P i = 1) (sQ : ∑ j, Q j = 1)
    (ρ : Matrix n n R) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) :
    (ρ * ∑ x ∈ s, c x • ((∑ i, a i • P i) ^ x.1 * (∑ j, b j • Q j) ^ x.2)).trace
      = ∑ i, ∑ j, (∑ x ∈ s, c x * a i ^ x.1 * b j ^ x.2) * (ρ * (P i * Q j)).trace := by
  have hAB : ∀ k l : ℕ, (∑ i, a i • P i) ^ k * (∑ j, b j • Q j) ^ l
      = ∑ i, ∑ j, (a i ^ k * b j ^ l) • (P i * Q j) := by
    intro k l
    rw [resolution_pow P a hP sP, resolution_pow Q b hQ sQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [hAB, Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- I.14.T03 (2), without spread: in a state carried by one joint projection, `P i Q j ρ = ρ` with
`Tr ρ = 1`, the readings of `A` and of `B` have the values `a i`, `b j` and no spread:
`Tr (A² ρ) − (Tr (A ρ))² = 0`, and the same for `B`. -/
theorem sharp_reading_no_spread (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (a : ι → R)
    (b : κ → R) (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i)
    (ρ : Matrix n n R) (i : ι) (j : κ) (hρ : (P i * Q j) * ρ = ρ) (htr : ρ.trace = 1) :
    (((∑ i', a i' • P i') * ρ).trace = a i ∧
      ((∑ i', a i' • P i') * (∑ i', a i' • P i') * ρ).trace
        - (((∑ i', a i' • P i') * ρ).trace) ^ 2 = 0) ∧
    (((∑ j', b j' • Q j') * ρ).trace = b j ∧
      ((∑ j', b j' • Q j') * (∑ j', b j' • Q j') * ρ).trace
        - (((∑ j', b j' • Q j') * ρ).trace) ^ 2 = 0) := by
  have hA : (∑ i', a i' • P i') * ρ = a i • ρ := by
    conv_lhs => rw [← hρ]
    rw [← Matrix.mul_assoc, PhaseOne.joint_projection_reads_first P Q a hP i j, Matrix.smul_mul, hρ]
  have hB : (∑ j', b j' • Q j') * ρ = b j • ρ := by
    conv_lhs => rw [← hρ]
    rw [← Matrix.mul_assoc, PhaseOne.joint_projection_reads_second P Q b hQ hc i j,
      Matrix.smul_mul, hρ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hA, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  · rw [Matrix.mul_assoc, hA, Matrix.mul_smul, hA, smul_smul, Matrix.trace_smul, Matrix.trace_smul,
      htr]
    simp only [smul_eq_mul]; ring
  · rw [hB, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  · rw [Matrix.mul_assoc, hB, Matrix.mul_smul, hB, smul_smul, Matrix.trace_smul, Matrix.trace_smul,
      htr]
    simp only [smul_eq_mul]; ring

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- I.14.T03 (4), the step used there: an operator that commutes with every `P i` and every `Q j`
commutes with every joint projection `P i Q j`. -/
theorem commutes_with_joint_projection (P : ι → Matrix n n R) (Q : κ → Matrix n n R)
    (U : Matrix n n R) (hUP : ∀ i, U * P i = P i * U) (hUQ : ∀ j, U * Q j = Q j * U) (i : ι)
    (j : κ) : U * (P i * Q j) = (P i * Q j) * U := by
  rw [← Matrix.mul_assoc, hUP, Matrix.mul_assoc, hUQ, Matrix.mul_assoc]

end JointWeights

/-! ## I.14.X01 -/

/-- I.14.X01, first clause: if the common eigenvectors of two linear maps span the whole space,
the maps commute. So for maps that do not commute the joint labels do not resolve the whole
space. -/
theorem commute_of_common_eigenvectors_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] V)
    (h : Submodule.span K {v : V | ∃ a b : K, f v = a • v ∧ g v = b • v} = ⊤) :
    f ∘ₗ g = g ∘ₗ f := by
  apply LinearMap.ext_on h
  rintro v ⟨a, b, hf, hg⟩
  simp only [LinearMap.comp_apply, hf, hg, map_smul]
  rw [smul_comm]

section Directions

open Matrix AbstractPhysics.AbstractStructure.Action

/-- I.14.X01, third clause: the two readings of one two-component system along directions `u`,
`v` that are neither parallel nor opposite, `u × v ≠ 0`, have no common eigenvector. -/
theorem no_common_eigenvector_of_directions (u v : Fin 3 → ℝ) (h : u ⨯₃ v ≠ 0)
    (ψ : Fin 2 → ℂ) (a b : ℂ) (hu : dirMatrix u *ᵥ ψ = a • ψ) (hv : dirMatrix v *ᵥ ψ = b • ψ) :
    ψ = 0 := by
  set w := u ⨯₃ v with hw
  have h1 : (dirMatrix u * dirMatrix v - dirMatrix v * dirMatrix u) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hv,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_smul, smul_smul, mul_comm, sub_self]
  rw [dirMatrix_bracket, Matrix.smul_mulVec] at h1
  have h2 : dirMatrix w *ᵥ ψ = 0 := by
    rcases smul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 (by simp)
    · exact h3
  have h3 : (dirMatrix w * dirMatrix w) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  rw [dirMatrix_mul, cross_self] at h3
  have hz : dirMatrix (0 : Fin 3 → ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix]
  rw [hz, smul_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exfalso
    have h5 : w ⬝ᵥ w = 0 := by exact_mod_cast h4
    exact h (dotProduct_self_eq_zero.mp h5)
  · exact h4

end Directions

/-! ## I.19.T02 (3) -/

/-- I.19.T02 (3) as worded: if `O₁` and `O₂ ∘ F` are Lipschitz with the constants `K₁`, `K₂` on a
set `T` containing `D` and the sampled points `D'`, and every point of `D` lies within `δ` of a
sampled point, then agreement to `ε` on the samples gives agreement to `ε + (K₁ + K₂) δ` on
`D`. -/
theorem agree_of_net_general {Z₁ Z₂ M : Type*} [PseudoMetricSpace Z₁] [PseudoMetricSpace M]
    (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂) (K₁ K₂ : NNReal) (T D D' : Set Z₁) (hD : D ⊆ T)
    (hD' : D' ⊆ T) (h₁ : LipschitzOnWith K₁ O₁ T) (h₂ : LipschitzOnWith K₂ (O₂ ∘ F) T) (ε δ : ℝ)
    (hnet : ∀ z ∈ D, ∃ z' ∈ D', dist z z' ≤ δ) (h : PhaseOne.Agree O₁ O₂ F D' ε) :
    PhaseOne.Agree O₁ O₂ F D (ε + (K₁ + K₂) * δ) := by
  intro z hz
  obtain ⟨z', hz', hd⟩ := hnet z hz
  have a1 : dist (O₁ z) (O₁ z') ≤ K₁ * δ :=
    (h₁.dist_le_mul z (hD hz) z' (hD' hz')).trans (mul_le_mul_of_nonneg_left hd K₁.coe_nonneg)
  have a2 : dist (O₂ (F z')) (O₂ (F z)) ≤ K₂ * δ := by
    rw [dist_comm z z'] at hd
    exact (h₂.dist_le_mul z' (hD' hz') z (hD hz)).trans
      (mul_le_mul_of_nonneg_left hd K₂.coe_nonneg)
  calc dist (O₁ z) (O₂ (F z))
      ≤ dist (O₁ z) (O₁ z') + dist (O₁ z') (O₂ (F z')) + dist (O₂ (F z')) (O₂ (F z)) :=
        dist_triangle4 _ _ _ _
    _ ≤ K₁ * δ + ε + K₂ * δ := add_le_add (add_le_add a1 (h z' hz')) a2
    _ = ε + (K₁ + K₂) * δ := by ring

/-- I.19.T02 (3), the version with moduli of continuity: if `O₁` and `O₂ ∘ F` have the
non-decreasing moduli of continuity `ω₁`, `ω₂` on a set `T` containing `D` and the sampled points
`D'`, and every point of `D` lies within `δ` of a sampled point, then agreement to `ε` on the
samples gives agreement to `ε + ω₁ δ + ω₂ δ` on `D`. -/
theorem agree_of_net_moduli {Z₁ Z₂ M : Type*} [PseudoMetricSpace Z₁] [PseudoMetricSpace M]
    (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂) (ω₁ ω₂ : ℝ → ℝ) (hω₁ : Monotone ω₁)
    (hω₂ : Monotone ω₂) (T D D' : Set Z₁) (hD : D ⊆ T) (hD' : D' ⊆ T)
    (h₁ : ∀ z ∈ T, ∀ z' ∈ T, dist (O₁ z) (O₁ z') ≤ ω₁ (dist z z'))
    (h₂ : ∀ z ∈ T, ∀ z' ∈ T, dist (O₂ (F z)) (O₂ (F z')) ≤ ω₂ (dist z z')) (ε δ : ℝ)
    (hnet : ∀ z ∈ D, ∃ z' ∈ D', dist z z' ≤ δ) (h : PhaseOne.Agree O₁ O₂ F D' ε) :
    PhaseOne.Agree O₁ O₂ F D (ε + ω₁ δ + ω₂ δ) := by
  intro z hz
  obtain ⟨z', hz', hd⟩ := hnet z hz
  have a1 : dist (O₁ z) (O₁ z') ≤ ω₁ δ := (h₁ z (hD hz) z' (hD' hz')).trans (hω₁ hd)
  have a2 : dist (O₂ (F z')) (O₂ (F z)) ≤ ω₂ δ := by
    rw [dist_comm z z'] at hd
    exact (h₂ z' (hD' hz') z (hD hz)).trans (hω₂ hd)
  calc dist (O₁ z) (O₂ (F z))
      ≤ dist (O₁ z) (O₁ z') + dist (O₁ z') (O₂ (F z')) + dist (O₂ (F z')) (O₂ (F z)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ω₁ δ + ε + ω₂ δ := add_le_add (add_le_add a1 (h z' hz')) a2
    _ = ε + ω₁ δ + ω₂ δ := by ring

/-! ## I.13.T05 -/

/-- I.13.T05, the value of the free energy at the Gibbs weights: for `T = 1/β` and
`p i = e^{−β E i} / Z` with `Z = ∑ e^{−β E i}`, the free energy `∑ p i E i + T ∑ p i ln p i` is
`−T ln Z`. -/
theorem gibbs_free_energy_at_weights {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β T : ℝ)
    (hT : β * T = 1) :
    let Z := ∑ i, Real.exp (-β * E i)
    let p : ι → ℝ := fun i => Real.exp (-β * E i) / Z
    ∑ i, p i * E i + T * ∑ i, p i * Real.log (p i) = -T * Real.log Z := by
  intro Z p
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog : ∀ i, Real.log (p i) = -β * E i - Real.log Z := by
    intro i
    simp only [p]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hsum : ∑ i, p i = 1 := by
    simp only [p]
    rw [← Finset.sum_div, div_self hZ.ne']
  have e : ∑ i, p i * Real.log (p i) = -β * ∑ i, p i * E i - Real.log Z := by
    calc ∑ i, p i * Real.log (p i) = ∑ i, (-β * (p i * E i) - p i * Real.log Z) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlog i]; ring
      _ = -β * ∑ i, p i * E i - Real.log Z := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  rw [e]
  linear_combination (-(∑ i, p i * E i)) * hT

/-! ## I.11.T03 -/

/-- I.11.T03, the general sentence: for an invertible `S`, families `E₁`, `E₂` whose products
`Eᵀ E` differ at some `σ` give lifts `g = Sᵀ Eᵀ E S` that differ there. -/
theorem distinct_families_distinct_lifts {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : IsUnit S) (E₁ E₂ : ℝ → Matrix n n ℝ) (σ : ℝ)
    (h : (E₁ σ).transpose * E₁ σ ≠ (E₂ σ).transpose * E₂ σ) :
    S.transpose * ((E₁ σ).transpose * E₁ σ) * S ≠ S.transpose * ((E₂ σ).transpose * E₂ σ) * S := by
  intro heq
  have hST : IsUnit S.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hS
  exact h (hST.mul_left_cancel (hS.mul_right_cancel heq))

/-! ## I.21.C01 (2) -/

section Weights

open Matrix AbstractPhysics.AbstractStructure.Action

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- I.21.C01 (2), the eigenvalues of the generator: for complementary projections `P k`, `k` in
the finite set `s` of integers, the eigenvalues of the generator `X = ∑ k P k` are exactly the
integers `k` of `s` with `P k ≠ 0`. -/
theorem scaleGenerator_eigenvalues (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (μ : K) :
    (∃ v : n → K, v ≠ 0 ∧ scaleGenerator s P *ᵥ v = μ • v) ↔
      ∃ k ∈ s, P k ≠ 0 ∧ μ = (k : K) := by
  have hXP : ∀ k ∈ s, scaleGenerator s P * P k = (k : K) • P k := by
    intro k hk
    unfold scaleGenerator
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, hP k hk k hk]; simp
    · intro j hj hjk
      rw [Matrix.smul_mul, hP j hj k hk]; simp [hjk]
    · intro h; exact absurd hk h
  have hPX : ∀ k ∈ s, P k * scaleGenerator s P = (k : K) • P k := by
    intro k hk
    unfold scaleGenerator
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, hP k hk k hk]; simp
    · intro j hj hjk
      rw [Matrix.mul_smul, hP k hk j hj]; simp [Ne.symm hjk]
    · intro h; exact absurd hk h
  constructor
  · rintro ⟨v, hv, hXv⟩
    have hex : ∃ k ∈ s, P k *ᵥ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      calc v = (∑ k ∈ s, P k) *ᵥ v := by rw [h1, Matrix.one_mulVec]
        _ = ∑ k ∈ s, P k *ᵥ v := by rw [Matrix.sum_mulVec]
        _ = 0 := Finset.sum_eq_zero hcon
    obtain ⟨k, hk, hkv⟩ := hex
    refine ⟨k, hk, fun h0 => hkv (by rw [h0, Matrix.zero_mulVec]), ?_⟩
    have e1 : P k *ᵥ (scaleGenerator s P *ᵥ v) = (k : K) • (P k *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hPX k hk, Matrix.smul_mulVec]
    rw [hXv, Matrix.mulVec_smul] at e1
    have e2 : (μ - (k : K)) • (P k *ᵥ v) = 0 := by rw [sub_smul, e1, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hkv
  · rintro ⟨k, hk, hPk, rfl⟩
    have hex : ∃ w : n → K, P k *ᵥ w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hPk
      ext i j
      have := congrFun (hcon (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨w, hw⟩ := hex
    refine ⟨P k *ᵥ w, hw, ?_⟩
    rw [Matrix.mulVec_mulVec, hXP k hk, Matrix.smul_mulVec]

end Weights

/-! ## I.09.X02, I.09.X03 -/

/-- I.09.X02, the orthant: in dimension two or more the set of the vectors with non-negative
components is closed, closed under addition and under multiplication by non-negative numbers, and
pointed, and it is not total: some vector lies neither in it nor in its opposite. -/
theorem orthant_closed_pointed_not_total (d : ℕ) (hd : 2 ≤ d) :
    let C : Set (Fin d → ℝ) := {v | ∀ i, 0 ≤ v i}
    IsClosed C ∧ (∀ v w, v ∈ C → w ∈ C → v + w ∈ C) ∧
      (∀ (c : ℝ) v, 0 ≤ c → v ∈ C → c • v ∈ C) ∧ (∀ v, v ∈ C → -v ∈ C → v = 0) ∧
      ∃ v, v ∉ C ∧ -v ∉ C := by
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : C = ⋂ i, {v : Fin d → ℝ | 0 ≤ v i} := by
      ext v; simp [C]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · intro v w hv hw i
    exact add_nonneg (hv i) (hw i)
  · intro c v hc hv i
    exact mul_nonneg hc (hv i)
  · intro v hv hv'
    funext i
    have h1 := hv i
    have h2 := hv' i
    simp only [Pi.neg_apply] at h2
    simp only [Pi.zero_apply]
    linarith
  · let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨Pi.single i0 1 - Pi.single i1 1, fun h => ?_, fun h => ?_⟩
    · have := h i1
      simp [hne.symm] at this
      linarith
    · have := h i0
      simp [hne] at this
      linarith

/-- I.09.X03, an output that is a bivector: in every dimension at least two the operation
`B(u, v) = u vᵀ − v uᵀ` is bilinear, alternating, not zero, and equivariant under every linear
map `O`, in particular under every rotation: `B(O u, O v) = O B(u, v) Oᵀ`. -/
theorem bivector_operation_exists (d : ℕ) (hd : 2 ≤ d) :
    let B : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
      fun u v => Matrix.vecMulVec u v - Matrix.vecMulVec v u
    (∀ u u' v, B (u + u') v = B u v + B u' v) ∧ (∀ (c : ℝ) u v, B (c • u) v = c • B u v) ∧
      (∀ u v, B u v = -B v u) ∧
      (∀ (O : Matrix (Fin d) (Fin d) ℝ) u v,
        B (O.mulVec u) (O.mulVec v) = O * B u v * O.transpose) ∧
      ∃ u v, B u v ≠ 0 := by
  intro B
  have key : ∀ (O : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ),
      Matrix.vecMulVec (O.mulVec u) (O.mulVec v) = O * Matrix.vecMulVec u v * O.transpose := by
    intro O u v
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u u' v
    ext i j
    simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
    ring
  · intro c u v
    ext i j
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · intro u v
    simp only [B, neg_sub]
  · intro O u v
    simp only [B, key, Matrix.mul_sub, Matrix.sub_mul]
  · let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨Pi.single i0 1, Pi.single i1 1, fun h => ?_⟩
    have := congrFun (congrFun h i0) i1
    simp [B, Matrix.vecMulVec_apply, hne, hne.symm] at this

/-! ## I.09.T02 (2): the criterion of positivity -/

section Criterion

open Matrix

/-- I.09.T02 (2), the criterion of positivity: for a real symmetric `x` and a real number `c`,
the matrix `x + c · 1` is positive semidefinite exactly when every eigenvalue of `x` is at least
`−c`, that is, when the least eigenvalue of `x` is at least `−c`. With
`c = √((1 − Tr x²)/n)` this is the criterion for `Q(x)`. -/
theorem shifted_posSemidef_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (x : Matrix n n ℝ) (hx : x.IsHermitian) (c : ℝ) :
    (x + c • (1 : Matrix n n ℝ)).PosSemidef ↔
      ∀ (μ : ℝ) (v : n → ℝ), v ≠ 0 → x *ᵥ v = μ • v → -c ≤ μ := by
  have hM : (x + c • (1 : Matrix n n ℝ)).IsHermitian := by
    refine hx.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hmul : ∀ v : n → ℝ, (x + c • (1 : Matrix n n ℝ)) *ᵥ v = x *ᵥ v + c • v := by
    intro v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro hps μ v hv hxv
    have h := hps.dotProduct_mulVec_nonneg v
    rw [hmul, hxv, ← add_smul, dotProduct_smul, smul_eq_mul] at h
    have hpos : 0 < star v ⬝ᵥ v := by
      have h0 : star v = v := by funext i; simp
      rw [h0]
      have hne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    nlinarith
  · intro h
    rw [hM.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have hv := hM.mulVec_eigenvectorBasis i
    rw [hmul] at hv
    have hne : (⇑(hM.eigenvectorBasis i) : n → ℝ) ≠ 0 := by
      intro h0
      apply hM.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hxv : x *ᵥ ⇑(hM.eigenvectorBasis i)
        = (hM.eigenvalues i - c) • (⇑(hM.eigenvectorBasis i) : n → ℝ) := by
      rw [sub_smul, ← hv, add_sub_cancel_right]
    have := h _ _ hne hxv
    simp only [Pi.zero_apply]
    linarith

end Criterion

/-! ## I.15.T06: the state with the value 14/5 -/

section Violation

open Matrix Kronecker

/-- I.15.T06, the state with the value `14/5`: on two two-component systems, with `A₁ = σ_z ⊗ 1`,
`A₂ = σ_x ⊗ 1`, `B₁ = 1 ⊗ (4 σ_z + 3 σ_x)/5`, `B₂ = 1 ⊗ (4 σ_z − 3 σ_x)/5`, each element is
symmetric with square one, every `A i` commutes with every `B j`, and in the vector state of
`v = e₀ ⊗ e₀ + e₁ ⊗ e₁`, with the expectation `⟨v, X v⟩ / ⟨v, v⟩`, the element
`C = A₁ (B₁ + B₂) + A₂ (B₁ − B₂)` has the value `14/5`, which is larger than `2`. -/
theorem chsh_state_value_exceeds_two :
    let sz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let sx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let b₁ : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 3 / 5; 3 / 5, -(4 / 5)]
    let b₂ : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, -(3 / 5); -(3 / 5), -(4 / 5)]
    let A₁ := sz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A₂ := sx ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b₁
    let B₂ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b₂
    let v : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0
    (b₁ = (4 / 5 : ℝ) • sz + (3 / 5 : ℝ) • sx ∧ b₂ = (4 / 5 : ℝ) • sz - (3 / 5 : ℝ) • sx) ∧
    (A₁ * A₁ = 1 ∧ A₂ * A₂ = 1 ∧ B₁ * B₁ = 1 ∧ B₂ * B₂ = 1) ∧
    (A₁ᵀ = A₁ ∧ A₂ᵀ = A₂ ∧ B₁ᵀ = B₁ ∧ B₂ᵀ = B₂) ∧
    (A₁ * B₁ = B₁ * A₁ ∧ A₁ * B₂ = B₂ * A₁ ∧ A₂ * B₁ = B₁ * A₂ ∧ A₂ * B₂ = B₂ * A₂) ∧
    (v ⬝ᵥ ((A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) *ᵥ v)) / (v ⬝ᵥ v) = 14 / 5 ∧ (2 : ℝ) < 14 / 5 := by
  intro sz sx b₁ b₂ A₁ A₂ B₁ B₂ v
  have hsz : sz * sz = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sz, Matrix.mul_apply, Fin.sum_univ_two]
  have hsx : sx * sx = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]
  have hb₁ : b₁ * b₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hb₂ : b₂ * b₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hszT : szᵀ = sz := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sz]
  have hsxT : sxᵀ = sx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx]
  have hb₁T : b₁ᵀ = b₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₁]
  have hb₂T : b₂ᵀ = b₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₂]
  have hcomm : ∀ s b : Matrix (Fin 2) (Fin 2) ℝ,
      (s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b)
        = ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b) * (s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s b
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨hcomm _ _, hcomm _ _, hcomm _ _, hcomm _ _⟩,
    ?_, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [b₁, sz, sx]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [b₂, sz, sx]
  · simp only [A₁]; rw [← Matrix.mul_kronecker_mul, hsz, Matrix.one_mul, Matrix.one_kronecker_one]
  · simp only [A₂]; rw [← Matrix.mul_kronecker_mul, hsx, Matrix.one_mul, Matrix.one_kronecker_one]
  · simp only [B₁]; rw [← Matrix.mul_kronecker_mul, hb₁, Matrix.one_mul, Matrix.one_kronecker_one]
  · simp only [B₂]; rw [← Matrix.mul_kronecker_mul, hb₂, Matrix.one_mul, Matrix.one_kronecker_one]
  · simp only [A₁]; rw [← Matrix.kroneckerMap_transpose, hszT, Matrix.transpose_one]
  · simp only [A₂]; rw [← Matrix.kroneckerMap_transpose, hsxT, Matrix.transpose_one]
  · simp only [B₁]; rw [← Matrix.kroneckerMap_transpose, hb₁T, Matrix.transpose_one]
  · simp only [B₂]; rw [← Matrix.kroneckerMap_transpose, hb₂T, Matrix.transpose_one]
  · simp [A₁, A₂, B₁, B₂, v, sz, sx, b₁, b₂, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply]
    norm_num

end Violation

/-! ## Chapter 17: the shear and the circular branch -/

section OneParameterGroupBranches

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential of a multiple of an element whose square is zero. -/
theorem exp_smul_of_sq_eq_zero (N : 𝔸) (hN : N * N = 0) (t : ℝ) :
    NormedSpace.exp (t • N) = 1 + t • N := by
  refine (one_parameter_group_eq_exp (fun t : ℝ => 1 + t • N) N (by simp) ?_ ?_ t).symm
  · intro s t
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hN, smul_zero,
      add_zero, add_smul]
    abel
  · have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add (1 : 𝔸)
    simpa using h

/-- The exponential of a multiple of an element whose square is minus one. -/
theorem exp_smul_of_sq_eq_neg_one (N : 𝔸) (hN : N * N = -1) (t : ℝ) :
    NormedSpace.exp (t • N) = Real.cos t • (1 : 𝔸) + Real.sin t • N := by
  refine (one_parameter_group_eq_exp (fun t : ℝ => Real.cos t • (1 : 𝔸) + Real.sin t • N) N
    (by simp) ?_ ?_ t).symm
  · intro s t
    rw [Real.cos_add, Real.sin_add]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hN, smul_neg]
    module
  · have h := ((Real.hasDerivAt_cos 0).smul_const (1 : 𝔸)).fun_add
      ((Real.hasDerivAt_sin 0).smul_const N)
    simpa using h

end OneParameterGroupBranches

section Branches

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix

open scoped Matrix.Norms.Operator in
/-- Chapter 17, the table of branches, the shear branch `p q = 0`: the members `exp (η B)` of
the group with the generator `B`, with the entries `p`, `q` off the diagonal, are `1 + η B`; their
diagonal entries are `a = 1`. -/
theorem shear_branch_members (p q : ℝ) (h : p * q = 0) (η : ℝ) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = !![1, η * p; η * q, 1] := by
  have hN : (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, p; q, 0] = 0 := by
    rw [generator_square, h, zero_smul]
  refine (exp_smul_of_sq_eq_zero _ hN η).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

open scoped Matrix.Norms.Operator in
/-- Chapter 17, the table of branches, the circular branch `p q < 0`: with `λ = √(−p q)` the
members `exp ((θ / λ) B)` have the diagonal entries `a = cos θ` and the entries `sin θ · p / λ`,
`sin θ · q / λ` off the diagonal; the diagonal entry is not positive for all parameters, being
`−1` at `θ = π`. -/
theorem circular_branch_members (p q : ℝ) (h : p * q < 0) (θ : ℝ) :
    NormedSpace.exp ((θ / Real.sqrt (-(p * q))) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
        = !![Real.cos θ, Real.sin θ * (p / Real.sqrt (-(p * q)));
            Real.sin θ * (q / Real.sqrt (-(p * q))), Real.cos θ] ∧
      (NormedSpace.exp ((Real.pi / Real.sqrt (-(p * q))) •
        (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 = -1 := by
  have hl : 0 < Real.sqrt (-(p * q)) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (-(p * q)) * Real.sqrt (-(p * q)) = -(p * q) :=
    Real.mul_self_sqrt (by linarith)
  set l := Real.sqrt (-(p * q)) with hldef
  have hM : ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      * ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = -1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, generator_square, smul_smul, smul_smul]
    have : 1 / l * (1 / l) * (p * q) = -1 := by
      have : p * q = -(l * l) := by rw [hsq]; ring
      rw [this]; field_simp
    rw [this, neg_one_smul]
  have key : ∀ θ : ℝ, NormedSpace.exp ((θ / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = !![Real.cos θ, Real.sin θ * (p / l); Real.sin θ * (q / l), Real.cos θ] := by
    intro θ
    have e : (θ / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        = θ • ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [smul_smul]; congr 1; ring
    rw [e]
    refine (exp_smul_of_sq_eq_neg_one _ hM θ).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]
  refine ⟨key θ, ?_⟩
  rw [key Real.pi]
  simp

end Branches

/-! ## I.17.C02 -/

section TimeAverage

open Matrix PhaseOne

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

omit [DecidableEq n] [DecidableEq ι] in
/-- I.17.C02 (1), the first equality: for the function `f(H) = ∑ f E • P E` of the label, the
expectation in `ρ` is `∑ f E · w E` with the weights `w E = Tr (ρ P E)`. -/
theorem state_reads_functions {R : Type*} [CommRing R] (P : ι → Matrix n n R)
    (ρ : Matrix n n R) (f : ι → R) :
    (ρ * ∑ j, f j • P j).trace = ∑ i, f i * (ρ * P i).trace := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq ι] in
/-- The remark after I.17.C02: the removal of the phases between sectors and the map to the
uniform state in each sector commute with every evolution `ρ ↦ U ρ U⁻¹` whose `U` commutes with
the projections of the sectors, in particular with the evolution generated by `H`. -/
theorem dephase_statState_commute_with_evolution {K : Type*} [Field K] (P : ι → Matrix n n K)
    (U U' ρ : Matrix n n K) (hU : U * U' = 1) (hU' : U' * U = 1)
    (hc : ∀ i, U * P i = P i * U) :
    dephase P (U * ρ * U') = U * dephase P ρ * U' ∧
      statState P (U * ρ * U') = U * statState P ρ * U' := by
  have hc' : ∀ i, U' * P i = P i * U' := by
    intro i
    calc U' * P i = U' * P i * (U * U') := by rw [hU, Matrix.mul_one]
      _ = U' * (P i * U) * U' := by simp only [Matrix.mul_assoc]
      _ = (U' * U) * P i * U' := by rw [← hc i]; simp only [Matrix.mul_assoc]
      _ = P i * U' := by rw [hU', Matrix.one_mul]
  constructor
  · unfold dephase
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc P i * (U * ρ * U') * P i = (P i * U) * ρ * (U' * P i) := by simp only [Matrix.mul_assoc]
      _ = U * (P i * ρ * P i) * U' := by rw [← hc i, hc' i]; simp only [Matrix.mul_assoc]
  · unfold statState
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (U * ρ * U' * P i).trace = (ρ * P i).trace := by
      calc (U * ρ * U' * P i).trace = (U * (ρ * P i * U')).trace := by
            rw [Matrix.mul_assoc (U * ρ), hc' i]; simp only [Matrix.mul_assoc]
        _ = ((ρ * P i * U') * U).trace := Matrix.trace_mul_comm _ _
        _ = (ρ * P i).trace := by rw [Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, hc i, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- A complex matrix whose expectation vanishes in every state is zero. -/
theorem eq_zero_of_expectations_zero (M : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (ρ * M).trace = 0) : M = 0 := by
  have hq : ∀ v : n → ℂ, star v ⬝ᵥ (M *ᵥ v) = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have htr : ∀ w : n → ℂ, (vecMulVec w (star w) * M).trace = star w ⬝ᵥ (M *ᵥ w) := by
      intro w
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    set r : ℝ := ∑ i, Complex.normSq (v i) with hr
    have hs : v ⬝ᵥ star v = (r : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hr, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.mul_conj (v i)
    have hrpos : 0 < r := by
      have hne : v ⬝ᵥ star v ≠ 0 := fun h0 => hv (dotProduct_self_star_eq_zero.mp h0)
      have hnn : 0 ≤ r := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      rcases hnn.eq_or_lt with h0 | h0
      · exact absurd (by rw [hs, ← h0]; simp) hne
      · exact h0
    have hps : (((r⁻¹ : ℝ) : ℂ) • vecMulVec v (star v)).PosSemidef :=
      (posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hrpos.le))
    have htr1 : (((r⁻¹ : ℝ) : ℂ) • vecMulVec v (star v)).trace = 1 := by
      rw [Matrix.trace_smul, Matrix.trace_vecMulVec, hs, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hrpos.ne', Complex.ofReal_one]
    have h1 := h _ hps htr1
    rw [Matrix.smul_mul, Matrix.trace_smul, htr, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (Complex.ofReal_eq_zero.mp h2) (inv_ne_zero hrpos.ne')
    · exact h2
  have hb : ∀ u w : n → ℂ, star u ⬝ᵥ (M *ᵥ w) = 0 := by
    intro u w
    have h1 := hq (u + w)
    have h2 := hq (u + Complex.I • w)
    simp only [star_add, add_dotProduct, dotProduct_add, Matrix.mulVec_add, hq, star_smul,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul, zero_add, add_zero,
      Complex.star_def, Complex.conj_I] at h1 h2
    have h3 : Complex.I * (star u ⬝ᵥ (M *ᵥ w) - star w ⬝ᵥ (M *ᵥ u)) = 0 := by
      linear_combination h2
    have h4 : star u ⬝ᵥ (M *ᵥ w) - star w ⬝ᵥ (M *ᵥ u) = 0 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 Complex.I_ne_zero
      · exact h5
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h4
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this

/-- I.17.C02 (2), "only if": if the removal of the phases between sectors and the map to the
uniform state in each sector give the same expectation of `A` for every preparation `ρ`, every
state, then every compression `P E A P E` is the multiple `Tr (P E A) / d E` of `P E`. -/
theorem scalar_compressions_of_agree (P : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (dephase P ρ * A).trace = (statState P ρ * A).trace) (i : ι) :
    P i * A * P i = ((P i * A).trace / (P i).trace) • P i := by
  have hPP : ∀ i, P i * P i = P i := fun i => by rw [hP]; simp
  have h1 : ∀ ρ : Matrix n n ℂ, (dephase P ρ * A).trace = (ρ * ∑ k, P k * A * P k).trace := by
    intro ρ
    unfold dephase
    rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_mul_comm (P k * ρ * P k) A, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h2 : ∀ ρ : Matrix n n ℂ, (statState P ρ * A).trace
      = (ρ * ∑ k, ((P k * A).trace / (P k).trace) • P k).trace := by
    intro ρ
    unfold statState
    rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have h3 : (∑ k, P k * A * P k) - ∑ k, ((P k * A).trace / (P k).trace) • P k = 0 := by
    apply eq_zero_of_expectations_zero
    intro ρ hρ htr
    rw [Matrix.mul_sub, Matrix.trace_sub, ← h1, ← h2, h ρ hρ htr, sub_self]
  have h4 := sub_eq_zero.mp h3
  have h5 := congrArg (fun X => P i * X * P i) h4
  simp only [Finset.mul_sum, Finset.sum_mul] at h5
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h5
  · have e : P i * (P i * A * P i) * P i = P i * A * P i := by
      simp only [← Matrix.mul_assoc, hPP]
      rw [Matrix.mul_assoc (P i * A), hPP]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, hPP, hPP] at h5
    exact h5
  · intro k _ hki
    rw [Matrix.mul_smul, hP i k]; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hki
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP i k]; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end TimeAverage

/-! ## I.09.P01: the semidefinite case -/

section SemidefiniteTwo

open Matrix

/-- I.09.P01, the semidefinite case for two components: for the real traceless symmetric `x` with
the entries `a`, `b`, `b`, `−a` and `|x|² = Tr x² ≤ 1`, the matrix
`Q(x) = x + √((1 − |x|²)/2) · 1` is positive semidefinite exactly for `|x|² ≤ 1/2`. -/
theorem model_posSemidef_two_iff (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) ≤ 1) :
    let x : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, -a]
    (x + Real.sqrt ((1 - (x * x).trace) / (2 : ℕ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef
      ↔ (x * x).trace ≤ 1 / 2 := by
  intro x
  have htr : (x * x).trace = 2 * (a ^ 2 + b ^ 2) := by
    simp [x, Matrix.trace, Fin.sum_univ_two]; ring
  have hxx : x * x = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hx : x.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.conjTranspose_apply]
  set c := Real.sqrt ((1 - (x * x).trace) / (2 : ℕ)) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * c = (1 - 2 * (a ^ 2 + b ^ 2)) / 2 := by
    rw [hcdef, Real.mul_self_sqrt (by rw [htr]; push_cast; linarith), htr]
    push_cast; ring
  rw [shifted_posSemidef_iff_eigenvalues x hx c, htr]
  constructor
  · intro hall
    by_cases hm : a ^ 2 + b ^ 2 = 0
    · rw [hm]; norm_num
    have hmpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hm)
    set r := Real.sqrt (a ^ 2 + b ^ 2) with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hmpos
    have hrr : r * r = a ^ 2 + b ^ 2 := Real.mul_self_sqrt hmpos.le
    have hid : x * (x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        = (-r) • (x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [Matrix.mul_sub, hxx, Matrix.mul_smul, Matrix.mul_one, ← hrr, smul_sub, smul_smul]
      rw [neg_smul, neg_mul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hne : x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      have h11 := congrFun (congrFun h0 1) 1
      simp [x] at h00 h11
      linarith
    have hex : ∃ e : Fin 2 → ℝ, (x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      ext i j
      have := congrFun (hcon (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨e, he⟩ := hex
    have hev : x *ᵥ ((x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ e)
        = (-r) • ((x - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ e) := by
      rw [Matrix.mulVec_mulVec, hid, Matrix.smul_mulVec]
    have := hall (-r) _ he hev
    nlinarith
  · intro hle μ v hv hxv
    have h2 : (a ^ 2 + b ^ 2) • v = (μ * μ) • v := by
      calc (a ^ 2 + b ^ 2) • v = (x * x) *ᵥ v := by
            rw [hxx, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (μ * μ) • v := by
            rw [← Matrix.mulVec_mulVec, hxv, Matrix.mulVec_smul, hxv, smul_smul]
    have h3 : a ^ 2 + b ^ 2 = μ * μ := by
      have h4 : (a ^ 2 + b ^ 2 - μ * μ) • v = 0 := by rw [sub_smul, h2, sub_self]
      rcases smul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact absurd h5 hv
    by_contra hlt
    push Not at hlt
    nlinarith

end SemidefiniteTwo

end PhaseOne.CoverageFoundationsFurther
