import Mathlib
import PhaseOne.CoverageClassical
import PhaseOne.CoverageClassicalFurther
import SDGTS.Kinematic.SpectralEntries
import AbstractPhysics.Unification.FurtherStatements.RemainingStatements
import ArithmeticTensor.Coverage
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.StationaryStates

/-!
# Completion of the formal statements of Paper II (classical physics)

Statements with complete proofs for steps of "Abstract Physics II: Classical Physics" that the
earlier modules `PhaseOne.CoverageClassical` and `PhaseOne.CoverageClassicalFurther` left to the
text: the remaining clauses of the kinematic statements, the Legendre correspondence for any
number of degrees of freedom, the first variation and the Euler–Lagrange equation for a general
Lagrangian, the action functional of pairs, the first variation of the functional of chapter 4
for general fields and its change under the freedom of the representation, the bracket of conserved observables of class `C²`, plane waves as fields and in
amplitudes, the orbit equation of the static family, the convergence and the positivity of the
solutions of the rate equation, and the remaining clauses of the thermal statements. The
theorems, by statement:

* II.02.C02: `normal_form_member_is_hyperbolic`,
  `closed_family_with_interval_is_hyperbolic_family`.
* II.02.T05: `common_ratio_two_rest_frequencies`.
* II.02.C03: `matching_condition_ratio_form`.
* II.02.X01: `two_constants_maps_and_composites`.
* II.03.C04: `flux_profile_general_constants`, `ricci_radial_identity`,
  `ricci_angular_identity`.
* II.05.P01: `newtonian_energy_reading`.
* II.05.T04: `canonicalBracket`, `jacobi_algebra`, `pd_canonicalBracket`,
  `conserved_bracket_class_two`, `conserved_product_class_two`.
* II.05.C01: `orbit_equation_from_normalization`, `orbit_equation_at_turning_point`,
  `orbit_equation_linearization`, `advance_first_order`.
* II.04.T01: `legendre_correspondence_several`.
* II.04.T02: `actionOn`, `forceAlong`, `momentumAlong`, `lagrangian_differential_split`,
  `action_first_variation`, `first_variation_by_parts`, `stationary_iff_euler_lagrange`.
* II.04.T03: `newtonian_euler_lagrange_iff`, `newtonian_stationary_iff`.
* II.04.T04: `pairLagrangian`, `pair_action_stationary_iff`.
* II.04.T05: `hamilton_jacobi_chain_rule`, `hamilton_jacobi_function_of_time`.
* II.04.X01: `constraint_from_vanishing_momentum`.
* II.04.X02: `degree_one_momentum`, `degree_one_action_reparametrization`,
  `degree_one_rate_not_fixed`.
* II.06.T03: `lagrangian_change_under_representation`,
  `functional_change_under_representation`, `functional_unchanged_iff_continuity`.
* II.06.T04: `fieldLagrangian`, `pd_continuous`, `pd_eq_zero_of_notMem_tsupport`,
  `IntegralZero`, `IntegralZero.add`, `IntegralZero.sub`, `IntegralZero.const_mul`,
  `IntegralZero.congr`, `integralZero_total_derivative`, `integralZero_curl_pairing`,
  `generatorX_variation`, `fieldCurl_variation`, `fieldCurl_continuous`,
  `field_first_variation`, `continuous_eq_zero_of_integral_mul_eq_zero`,
  `field_stationary_iff`.
* II.06.C01: `stationary_pair_maxwell_form`.
* II.06.C02: `cross_eq_iff_components`, `plane_wave_exists_iff`, `planeWave`, `pd_planeWave`,
  `exists_phase_pi_div_two`, `plane_wave_equations_cases`,
  `plane_wave_equations_iff_amplitudes`.
* II.07.T04: `extended_charge_continuity`, `extended_charges_continuity`.
* II.08.C02: `solutions_converge_to_gibbs`, `hasDerivAt_min_zero_sq`, `weights_stay_nonneg`,
  `weights_positive_after_start`.
* II.08.C03: `two_level_conductance`.
* II.08.C04: `mean_square_place_rate`.
* II.08.C05: `mean_place_rate_summable`.
* II.08.C06: `zero_rate_iff_equilibrium_form`, `zero_rate_iff_stationary`.
* II.09.T03: `gibbs_entropy_parameter_derivative`, `heat_capacity_is_variance`,
  `entropy_temperature_derivative`.
* II.10.C01: `stationary_weights_positive`, `two_reservoirs_stationary_state`,
  `stationary_state_exists`.
* II.10.C02: `contact_of_two_systems`, `equal_parameter_equivalence`.
* II.10.C05: `work_bound_with_quanta`.
* II.10.C06: `entropy_production_nonneg_reservoirs`,
  `entropy_production_nonneg_moving_levels`.
* II.10.X01: `mixture_of_permutations_is_step`, `uniform_step_point_to_equal`,
  `flow_induces_step`.
* II.10.C09: `weight_above_lowest_after_step`, `reservoir_spread_needed`.
* II.10.C10: `gibbsEntropy`, `gibbsEntropy_eq_moment`, `gibbsEntropy_hasDerivAt`,
  `gibbsEntropy_continuous`, `gibbsEntropy_zero`, `gibbsEntropy_strictAntiOn`,
  `gibbsEntropy_in_temperature`, `gibbsEntropy_tendsto_log_multiplicity`,
  `gibbsEntropy_values`, `constant_entropy_change_same_multiplicity`,
  `constant_entropy_change_reaches_limit`, `limit_reached_iff_multiplicity_increases`,
  `unattainability_iff_common_limiting_entropy`.

"Interval" for a process that starts at the time zero means: the weights are continuous for
`t ≥ 0` and satisfy the equation for `t > 0`.
-/

namespace PhaseOne.CoverageClassicalCompletion

open Matrix Filter Topology
open PhaseOne.CoverageClassical
open AbstractPhysics.SpacetimePhysics.Kinematics
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics
open AbstractPhysics.ClassicalPhysics.Thermodynamics
open AbstractPhysics.Unification.FurtherStatements

/-! ## Chapter 1a: kinematics -/

section KinematicsCompletion

/-- II.02.C03, in the form of ratios: for a process with frequency `ω ≠ 0` and increment of time
`dt ≠ 0`, with `dx = u dt`, the ratio of the reading of time to the reading of frequency is the
same, `dt'/ω' = dt/ω`, for every hyperbolic member at which the new frequency `ω'` is not zero,
exactly when `k = ω u / c_*²`. The readings `dt'` and `ω'` are computed from the member and its
transpose. -/
theorem matching_condition_ratio_form (c ω k u dt : ℝ) (hc : c ≠ 0) (hω : ω ≠ 0) (hdt : dt ≠ 0) :
    (∀ ζ : ℝ, ((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0 ≠ 0 →
        ((hyp c ζ *ᵥ ![dt, u * dt]) 0) / (((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0) = dt / ω)
      ↔ k = ω * u / c ^ 2 := by
  have key : ∀ ζ : ℝ, ω * ((hyp c ζ *ᵥ ![dt, u * dt]) 0) - (((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0) * dt
      = dt * Real.sinh ζ * (ω * u / c - c * k) := by
    intro ζ
    simp [hyp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  have hfreq : ∀ ζ : ℝ, ((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0 = Real.cosh ζ * ω + c * Real.sinh ζ * k := by
    intro ζ
    simp [hyp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
    have hsm : Real.sinh (-1) ≠ 0 := by rw [Real.sinh_neg]; exact neg_ne_zero.mpr hs1
    have step : ∀ ζ : ℝ, Real.sinh ζ ≠ 0 → ((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0 ≠ 0 →
        k = ω * u / c ^ 2 := by
      intro ζ hs hne
      have h1 := h ζ hne
      rw [div_eq_div_iff hne hω] at h1
      have h2 := key ζ
      have h3 : dt * Real.sinh ζ * (ω * u / c - c * k) = 0 := by rw [← h2]; linarith
      have h4 : ω * u / c - c * k = 0 := by
        rcases mul_eq_zero.mp h3 with h5 | h5
        · exact absurd h5 (mul_ne_zero hdt hs)
        · exact h5
      field_simp at h4 ⊢
      linarith
    by_cases h1 : ((hyp c 1)ᵀ *ᵥ ![ω, k]) 0 = 0
    · refine step (-1) hsm ?_
      intro h2
      rw [hfreq] at h1 h2
      rw [Real.cosh_neg, Real.sinh_neg] at h2
      have : 2 * (Real.cosh 1 * ω) = 0 := by linarith
      have hcosh := Real.cosh_pos 1
      rcases mul_eq_zero.mp this with h3 | h3
      · norm_num at h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact hcosh.ne' h4
        · exact hω h4
    · exact step 1 hs1 h1
  · intro hk ζ hne
    have h1 := (matching_condition_cross_multiplied c ω k u dt hc hdt).mpr hk ζ
    rw [div_eq_div_iff hne hω]
    linarith

/-- II.02.C02, the members as hyperbolic members: a member in the normal form
`[[a, K c], [c, a]]` with `a² - K c² = 1`, `a > 0` and `K > 0` is the hyperbolic member of exactly
one parameter, for the constant `c_* = 1/√K`. -/
theorem normal_form_member_is_hyperbolic (a c K : ℝ) (ha : 0 < a) (hK : 0 < K)
    (h : a ^ 2 - K * c ^ 2 = 1) :
    ∃! ζ : ℝ, (!![a, K * c; c, a] : Matrix (Fin 2) (Fin 2) ℝ) = hyp (1 / Real.sqrt K) ζ := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hss : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  refine ⟨Real.arsinh (Real.sqrt K * c), ?_, ?_⟩
  · have hcosh : Real.cosh (Real.arsinh (Real.sqrt K * c)) = a := by
      rw [Real.cosh_arsinh]
      have : 1 + (Real.sqrt K * c) ^ 2 = a ^ 2 := by
        have : (Real.sqrt K * c) ^ 2 = K * c ^ 2 := by rw [mul_pow, Real.sq_sqrt hK.le]
        rw [this]; linarith
      rw [this, Real.sqrt_sq ha.le]
    show _ = hyp (1 / Real.sqrt K) (Real.arsinh (Real.sqrt K * c))
    unfold hyp
    rw [Real.sinh_arsinh, hcosh]
    have e1 : Real.sqrt K * c / (1 / Real.sqrt K) = Real.sqrt K * Real.sqrt K * c := by
      field_simp
    rw [hss] at e1
    have e2 : 1 / Real.sqrt K * (Real.sqrt K * c) = c := by field_simp
    rw [e1, e2]
  · intro ζ hζ
    have h10 := congrFun (congrFun hζ 1) 0
    simp [hyp] at h10
    have : Real.sinh ζ = Real.sqrt K * c := by
      rw [h10]; field_simp
    rw [← this, Real.arsinh_sinh]

/-- II.02.C02, the full family: a family of members in the normal form with one constant `K > 0`
and `a > 0`, closed under composition, whose parameters contain an interval about zero, is the
whole family of the hyperbolic members of the constant `c_* = 1/√K`. -/
theorem closed_family_with_interval_is_hyperbolic_family (K : ℝ) (hK : 0 < K)
    (S : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hform : ∀ M ∈ S, ∃ a c : ℝ, 0 < a ∧ a ^ 2 - K * c ^ 2 = 1 ∧ M = !![a, K * c; c, a])
    (hclosed : ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S)
    (ε : ℝ) (hε : 0 < ε) (hint : ∀ ζ ∈ Set.Ioo (-ε) ε, hyp (1 / Real.sqrt K) ζ ∈ S) :
    S = Set.range (hyp (1 / Real.sqrt K)) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hc : (1 / Real.sqrt K) ≠ 0 := (one_div_pos.mpr hs).ne'
  apply Set.Subset.antisymm
  · intro M hM
    obtain ⟨a, c, ha, hrel, rfl⟩ := hform M hM
    obtain ⟨ζ, hζ, -⟩ := normal_form_member_is_hyperbolic a c K ha hK hrel
    exact ⟨ζ, hζ.symm⟩
  · rintro M ⟨ζ, rfl⟩
    have hline := additive_set_with_interval_is_line {η : ℝ | hyp (1 / Real.sqrt K) η ∈ S}
      (fun x hx y hy => by
        show hyp (1 / Real.sqrt K) (x + y) ∈ S
        rw [hyp_add _ _ _ hc]
        exact hclosed _ hx _ hy) ε hε (fun η hη => hint η hη)
    have : ζ ∈ {η : ℝ | hyp (1 / Real.sqrt K) η ∈ S} := by rw [hline]; trivial
    exact this

/-- II.02.T05 (3), for two maps with different rest frequencies: the maps of the pairs
`(ω₁, k₁)` at `ω₀₁` and `(ω₂, k₂)` at `ω₀₂` compose to a map with equal diagonal entries exactly
when `(ω² - ω₀²)/k²` is the same for both. -/
theorem common_ratio_two_rest_frequencies (ω₁ ω₂ ω₀₁ ω₀₂ k₁ k₂ : ℝ) (h01 : ω₀₁ ≠ 0)
    (h02 : ω₀₂ ≠ 0) (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) :
    ((!![ω₂ / ω₀₂, k₂ / ω₀₂; (ω₂ ^ 2 - ω₀₂ ^ 2) / (ω₀₂ * k₂), ω₂ / ω₀₂] :
          Matrix (Fin 2) (Fin 2) ℝ)
        * !![ω₁ / ω₀₁, k₁ / ω₀₁; (ω₁ ^ 2 - ω₀₁ ^ 2) / (ω₀₁ * k₁), ω₁ / ω₀₁]) 0 0
      = ((!![ω₂ / ω₀₂, k₂ / ω₀₂; (ω₂ ^ 2 - ω₀₂ ^ 2) / (ω₀₂ * k₂), ω₂ / ω₀₂] :
          Matrix (Fin 2) (Fin 2) ℝ)
        * !![ω₁ / ω₀₁, k₁ / ω₀₁; (ω₁ ^ 2 - ω₀₁ ^ 2) / (ω₀₁ * k₁), ω₁ / ω₀₁]) 1 1
      ↔ (ω₁ ^ 2 - ω₀₁ ^ 2) / k₁ ^ 2 = (ω₂ ^ 2 - ω₀₂ ^ 2) / k₂ ^ 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- II.02.X01: the two matrices of (a) are the maps of II.02.T05 for `ω₀ = 1` and the pairs
`(5/4, 3/4)`, `(5/4, 3/8)` (the entry `c = (ω² - ω₀²)/(ω₀ k)` is `3/4` and `3/2`). In (b) the
first map acts on `(ω, k_x)` and leaves `k_y` unchanged, the second acts on `(ω, k_y)` and leaves
`k_x` unchanged; each keeps `ω² - k_x² - 4 k_y²` for every `(ω, k_x, k_y)`; and applied to the
process at rest `(1, 0, 0)` the two orders give `(25/16, 3/4, 15/32)` and `(25/16, 15/16, 3/8)`. -/
theorem two_constants_maps_and_composites :
    (((5 : ℚ) / 4) ^ 2 - 1 ^ 2) / (1 * (3 / 4)) = 3 / 4 ∧
    (((5 : ℚ) / 4) ^ 2 - 1 ^ 2) / (1 * (3 / 8)) = 3 / 2 ∧
    (∀ v : Fin 3 → ℚ,
      ((!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 2 = v 2 ∧
      ((!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 1 = v 1 ∧
      ((!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 0 ^ 2
        - ((!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 1 ^ 2
        - 4 * ((!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 2 ^ 2
        = v 0 ^ 2 - v 1 ^ 2 - 4 * v 2 ^ 2 ∧
      ((!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 0 ^ 2
        - ((!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 1 ^ 2
        - 4 * ((!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) 2 ^ 2
        = v 0 ^ 2 - v 1 ^ 2 - 4 * v 2 ^ 2) ∧
    (!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ
        ((!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![1, 0, 0])
      = ![25 / 16, 3 / 4, 15 / 32] ∧
    (!![5 / 4, 3 / 4, 0; 3 / 4, 5 / 4, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ
        ((!![5 / 4, 0, 3 / 2; 0, 1, 0; 3 / 8, 0, 5 / 4] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![1, 0, 0])
      = ![25 / 16, 15 / 16, 3 / 8] := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨by ring, by ring⟩
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end KinematicsCompletion

/-! ## Chapters 2 and 3: mechanics -/

section MechanicsCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- II.05.P01, with the reading of chapter 1b: for `H = N ε` with `N = 1 + Φ/c_*²`, the energy
reading `ε(p) = √(c_*² |p|² + ε₀²)` of the branch, `ε₀ > 0` and `m = ε₀/c_*²`, the energy
differs from `ε₀ + |p|²/(2m) + m Φ` by at most `ε₀ (|1 + φ| u²/8 + |φ| u/2)`, where
`φ = Φ/c_*²` and `u = c_*² |p|²/ε₀²` are the two small quantities (`c2` stands for `c_*²`). -/
theorem newtonian_energy_reading (c2 e0 Φ : ℝ) (p : E) (hc : 0 < c2) (he : 0 < e0) :
    |(1 + Φ / c2) * branchEnergy c2 e0 p - (e0 + ‖p‖ ^ 2 / (2 * (e0 / c2)) + e0 / c2 * Φ)|
      ≤ e0 * (|1 + Φ / c2| * ((c2 * ‖p‖ ^ 2 / e0 ^ 2) ^ 2 / 8)
        + |Φ / c2| * ((c2 * ‖p‖ ^ 2 / e0 ^ 2) / 2)) := by
  have hu : 0 ≤ c2 * ‖p‖ ^ 2 / e0 ^ 2 := by positivity
  have h := newtonian_energy_estimate e0 (Φ / c2) (c2 * ‖p‖ ^ 2 / e0 ^ 2) he.le hu
  have e1 : branchEnergy c2 e0 p = e0 * Real.sqrt (1 + c2 * ‖p‖ ^ 2 / e0 ^ 2) := by
    unfold branchEnergy
    have : c2 * ‖p‖ ^ 2 + e0 ^ 2 = e0 ^ 2 * (1 + c2 * ‖p‖ ^ 2 / e0 ^ 2) := by
      field_simp; ring
    rw [this, Real.sqrt_mul (sq_nonneg e0), Real.sqrt_sq he.le]
  have e2 : e0 + ‖p‖ ^ 2 / (2 * (e0 / c2)) + e0 / c2 * Φ
      = e0 * (1 + c2 * ‖p‖ ^ 2 / e0 ^ 2 / 2 + Φ / c2) := by
    field_simp
  rw [e1, e2]
  exact h

/-- II.04.T03, both directions, with the derivative of `V` as its gradient: for
`L = m |v|²/2 - V(q)` the derivative of `L` in the rate is the momentum `m v`, its gradient in
the position is `-∇V`, and at an instant the Euler–Lagrange equation, that the momentum
`m q̇` has the rate `-∇V(q)`, holds exactly when `m q̈ = -∇V(q)`. -/
theorem newtonian_euler_lagrange_iff [CompleteSpace E] (m : ℝ) (V : E → ℝ) (gV : E → E)
    (hV : ∀ x, HasGradientAt V (gV x) x) (q v : ℝ → E) (a : E) (t : ℝ)
    (hv : HasDerivAt v a t) :
    HasFDerivAt (fun w : E => m / 2 * ‖w‖ ^ 2 - V (q t)) (innerSL ℝ (m • v t)) (v t) ∧
    HasGradientAt (fun x : E => m / 2 * ‖v t‖ ^ 2 - V x) (-gV (q t)) (q t) ∧
    (HasDerivAt (fun s => m • v s) (-gV (q t)) t ↔ m • a = -gV (q t)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (newtonian_lagrangian_derivatives m V _ (q t) (v t) (hV (q t)).hasFDerivAt).1
    convert h using 1
    ext w
    simp
  · have h := ((hV (q t)).hasFDerivAt.const_sub (m / 2 * ‖v t‖ ^ 2))
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    simp
  · constructor
    · intro h
      exact newtonian_equation m v a (gV (q t)) t hv h
    · intro h
      rw [← h]
      exact hv.const_smul m

/-- II.04.X01, the first momentum and the equations: for `L = v₁²/2 - V(q₁, q₂)` the derivative
of `L` in the first rate is `v₁`; and at an instant the two Euler–Lagrange equations, that the
momenta `(q̇₁, 0)` have the rates `(-∂₁V, -∂₂V)`, hold exactly when `q̈₁ = -∂₁V` and `∂₂V = 0`:
the second is a relation among the configurations that contains no rate. -/
theorem constraint_from_vanishing_momentum (V₁ V₂ : ℝ) (v₁ : ℝ → ℝ) (a₁ t c : ℝ)
    (hv : HasDerivAt v₁ a₁ t) :
    HasDerivAt (fun w : ℝ => w ^ 2 / 2 - c) (v₁ t) (v₁ t) ∧
    ((HasDerivAt v₁ (-V₁) t ∧ HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-V₂) t)
      ↔ (a₁ = -V₁ ∧ V₂ = 0)) := by
  constructor
  · have h := ((hasDerivAt_pow 2 (v₁ t)).div_const 2).sub_const c
    convert h using 1
    simp
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hv.unique h1, ?_⟩
      have := (hasDerivAt_const t (0 : ℝ)).unique h2
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [← h1]; exact hv, ?_⟩
      rw [h2, neg_zero]
      exact hasDerivAt_const t (0 : ℝ)

/-- II.04.X02, the momentum is the derivative in the rate: for `L(v) = μ |v|` and `v ≠ 0` the
derivative of `L` at `v` is the functional of the vector `μ v/|v|`. -/
theorem degree_one_momentum (μ : ℝ) (v : E) (hv : v ≠ 0) :
    HasFDerivAt (fun w : E => μ * ‖w‖) (innerSL ℝ ((μ / ‖v‖) • v)) v := by
  have h := ((hasFDerivAt_id v).norm_sq).sqrt (by simpa using hv)
  simp only [id] at h
  have h3 := h.const_mul μ
  have e : (fun w : E => μ * ‖w‖) = fun y => μ * Real.sqrt (‖y‖ ^ 2) := by
    funext w; rw [Real.sqrt_sq (norm_nonneg w)]
  rw [e]
  convert h3 using 1
  ext w
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp [Real.sqrt_sq (norm_nonneg v)]
  field_simp

/-- II.04.X02, the action is invariant under a change of the parameter: for a history `q` with
continuous rate and a change of parameter `τ` with continuous derivative that is not negative on
`[a, b]`, the action `∫ μ |d(q ∘ τ)/ds| ds` over `[a, b]` equals the action `∫ μ |q̇| dt` over
`[τ a, τ b]`. -/
theorem degree_one_action_reparametrization (μ : ℝ) (q q' : ℝ → E) (τ τ' : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : Continuous q')
    (hτ : ∀ s, HasDerivAt τ (τ' s) s) (hτ' : Continuous τ')
    (hpos : ∀ s ∈ Set.Icc a b, 0 ≤ τ' s) :
    ∫ s in a..b, μ * ‖deriv (q ∘ τ) s‖ = ∫ t in τ a..τ b, μ * ‖deriv q t‖ := by
  have hcomp : ∀ s, HasDerivAt (q ∘ τ) (τ' s • q' (τ s)) s := fun s =>
    (hq (τ s)).scomp s (hτ s)
  have h1 : ∀ s ∈ Set.uIcc a b, μ * ‖deriv (q ∘ τ) s‖ = ((fun t => μ * ‖q' t‖) ∘ τ) s * τ' s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    rw [(hcomp s).deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos s hs)]
    simp only [Function.comp]; ring
  rw [intervalIntegral.integral_congr h1]
  have h2 := intervalIntegral.integral_comp_mul_deriv (f := τ) (f' := τ') (a := a) (b := b)
    (g := fun t => μ * ‖q' t‖) (fun s _ => hτ s) hτ'.continuousOn
    (continuous_const.mul hq'.norm)
  rw [h2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [(hq t).deriv]

/-- II.04.X02, the rate along the history is not fixed by the equations: if a history `q` with
rate `q' ≠ 0` satisfies the Euler–Lagrange equation of `L = μ |v|` (its momentum `μ q̇/|q̇|` has
rate zero), then so does the history `q ∘ τ` for every change of parameter with `τ' > 0`. -/
theorem degree_one_rate_not_fixed (μ : ℝ) (q q' : ℝ → E) (τ τ' : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hne : ∀ t, q' t ≠ 0)
    (hEL : ∀ t, HasDerivAt (fun t => (μ / ‖q' t‖) • q' t) 0 t)
    (hτ : ∀ s, HasDerivAt τ (τ' s) s) (hpos : ∀ s, 0 < τ' s) (s : ℝ) :
    HasDerivAt (q ∘ τ) (τ' s • q' (τ s)) s ∧
    HasDerivAt (fun s => (μ / ‖τ' s • q' (τ s)‖) • (τ' s • q' (τ s))) 0 s := by
  refine ⟨(hq (τ s)).scomp s (hτ s), ?_⟩
  have h1 : (fun s => (μ / ‖τ' s • q' (τ s)‖) • (τ' s • q' (τ s)))
      = (fun t => (μ / ‖q' t‖) • q' t) ∘ τ := by
    funext x
    exact degree_one_momentum_direction μ (τ' x) (hpos x) (q' (τ x)) (hne (τ x))
  rw [h1]
  have h2 := (hEL (τ s)).scomp s (hτ s)
  simpa using h2

end MechanicsCompletion

section LegendreSeveral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T01, for any number of degrees of freedom: positions and rates lie in a real normed
space `E` and momenta in its dual. Let `L` be differentiable as a function of the pair
(position, rate) with partial derivatives `Lq`, `Lv`, and let `φ`, differentiable as a function
of the pair (position, momentum), be the inverse of the map `v ↦ Lv(q, v)` at each position.
Then `H(q, p) = p(φ) - L(q, φ)` is differentiable with derivative `-Lq(q, φ)` in the position and
the evaluation at `φ` in the momentum (that is, `∂_p H = φ`, `∂_q H = -L_q`); and at an instant
the pair `p = Lv(q, v)`, `ṗ = Lq(q, v)` holds exactly when `v = ∂_p H` and `ṗ = -∂_q H`. -/
theorem legendre_correspondence_several (L : E × E → ℝ) (Lq Lv : E × E → E →L[ℝ] ℝ)
    (hL : ∀ x, HasFDerivAt L ((Lq x).comp (ContinuousLinearMap.fst ℝ E E)
      + (Lv x).comp (ContinuousLinearMap.snd ℝ E E)) x)
    (φ : E × (E →L[ℝ] ℝ) → E) (φ' : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ) →L[ℝ] E)
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hinv₁ : ∀ q p, Lv (q, φ (q, p)) = p) (hinv₂ : ∀ q v, φ (q, Lv (q, v)) = v)
    (q : E) (p : E →L[ℝ] ℝ) (v : E) (pdot : E →L[ℝ] ℝ) :
    HasFDerivAt (fun x : E × (E →L[ℝ] ℝ) => x.2 (φ x) - L (x.1, φ x))
      ((-Lq (q, φ (q, p))).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
        + (ContinuousLinearMap.apply ℝ ℝ (φ (q, p))).comp
          (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))) (q, p) ∧
    ((p = Lv (q, v) ∧ pdot = Lq (q, v)) ↔ (v = φ (q, p) ∧ pdot = -(-Lq (q, φ (q, p))))) := by
  constructor
  · have h1 : HasFDerivAt (fun x : E × (E →L[ℝ] ℝ) => x.2 (φ x))
        (p.comp (φ' (q, p)) + (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).flip (φ (q, p))) (q, p) :=
      (hasFDerivAt_snd (p := (q, p))).clm_apply (hφ (q, p))
    have h2 : HasFDerivAt (fun x : E × (E →L[ℝ] ℝ) => L (x.1, φ x))
        (((Lq (q, φ (q, p))).comp (ContinuousLinearMap.fst ℝ E E)
          + (Lv (q, φ (q, p))).comp (ContinuousLinearMap.snd ℝ E E)).comp
          ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).prod (φ' (q, p)))) (q, p) :=
      (hL (q, φ (q, p))).comp (q, p) ((hasFDerivAt_fst (p := (q, p))).prodMk (hφ (q, p)))
    have h3 := h1.sub h2
    convert h3 using 1
    refine ContinuousLinearMap.ext fun y => ?_
    simp [hinv₁]
    ring
  · constructor
    · rintro ⟨h1, h2⟩
      have hv : v = φ (q, p) := by rw [h1, hinv₂]
      exact ⟨hv, by rw [h2, hv, neg_neg]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, hinv₁], by rw [h2, h1, neg_neg]⟩

/-- II.04.T05, the chain rule for real functions: if `H(q, p, t)` has the partial derivatives
`H_q`, `H_p` at the point `(q, ∂_q s, t)` and `∂_q s` has the derivative `∂_q² s` in `q`, then
`q ↦ H(q, ∂_q s(q), t)` has the derivative `H_q + H_p ∂_q² s`. -/
theorem hamilton_jacobi_chain_rule (H : ℝ × ℝ × ℝ → ℝ) (Hq Hp Ht : ℝ) (sq : ℝ → ℝ)
    (sqq q t : ℝ)
    (hH : HasFDerivAt H (Hq • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      + Hp • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      + Ht • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (q, sq q, t))
    (hs : HasDerivAt sq sqq q) :
    HasDerivAt (fun x => H (x, sq x, t)) (Hq + Hp * sqq) q := by
  have hg : HasDerivAt (fun x : ℝ => (x, sq x, t)) ((1 : ℝ), sqq, (0 : ℝ)) q :=
    (hasDerivAt_id q).prodMk (hs.prodMk (hasDerivAt_const q t))
  have h := hH.comp_hasDerivAt q hg
  have e : (Hq • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      + Hp • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      + Ht • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((1 : ℝ), sqq, (0 : ℝ)) = Hq + Hp * sqq := by
    simp
  rw [e] at h
  exact h

/-- II.04.T05, the connected domain and the function of time, for any number of degrees of
freedom: let the Hamilton–Jacobi expression `G(q, t) = ∂_t s + H(q, ∂_q s, t)` be differentiable
in `q` with derivative zero on an open connected set `U` of configurations, at every time. Then
on `U` it is a function `c(t)` of the time alone; and for every `C` with `C' = c`, the function
`s - C` has the same derivative in `q` as `s` (the same graph `p = ∂_q s`) and satisfies
`∂_t (s - C) + H(q, ∂_q (s - C), t) = 0` on `U`. -/
theorem hamilton_jacobi_function_of_time (s : E → ℝ → ℝ) (H : E → (E →L[ℝ] ℝ) → ℝ → ℝ)
    (U : Set E) (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hst : ∀ q t, DifferentiableAt ℝ (fun τ => s q τ) t)
    (hG : ∀ t, DifferentiableOn ℝ
      (fun q => deriv (fun τ => s q τ) t + H q (fderiv ℝ (fun x => s x t) q) t) U)
    (hzero : ∀ t, ∀ q ∈ U,
      fderiv ℝ (fun q => deriv (fun τ => s q τ) t + H q (fderiv ℝ (fun x => s x t) q) t) q = 0) :
    ∃ c : ℝ → ℝ,
      (∀ t, ∀ q ∈ U, deriv (fun τ => s q τ) t + H q (fderiv ℝ (fun x => s x t) q) t = c t) ∧
      ∀ C : ℝ → ℝ, (∀ t, HasDerivAt C (c t) t) → ∀ t, ∀ q ∈ U,
        fderiv ℝ (fun x => s x t - C t) q = fderiv ℝ (fun x => s x t) q ∧
        deriv (fun τ => s q τ - C τ) t + H q (fderiv ℝ (fun x => s x t - C t) q) t = 0 := by
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨fun t => deriv (fun τ => s q₀ τ) t + H q₀ (fderiv ℝ (fun x => s x t) q₀) t, ?_, ?_⟩
  · intro t q hq
    exact hU.is_const_of_fderiv_eq_zero hconn (hG t) (fun x hx => hzero t x hx) hq hq₀
  · intro C hC t q hq
    have hgrad : fderiv ℝ (fun x => s x t - C t) q = fderiv ℝ (fun x => s x t) q :=
      fderiv_sub_const (C t)
    refine ⟨hgrad, ?_⟩
    have hconst := hU.is_const_of_fderiv_eq_zero hconn (hG t) (fun x hx => hzero t x hx) hq hq₀
    have ht : deriv (fun τ => s q τ - C τ) t = deriv (fun τ => s q τ) t - (deriv (fun τ => s q₀ τ) t
        + H q₀ (fderiv ℝ (fun x => s x t) q₀) t) := by
      have h := ((hst q t).hasDerivAt.sub (hC t)).deriv
      exact h
    rw [ht, hgrad]
    linarith

end LegendreSeveral

/-! ## II.05.C01 and II.03.C04: the static family and the orbit -/

section StaticFamilyCompletion

/-- II.05.C01, the orbit equation from the normalization of the proper time: let `y(φ)` have the
derivative `y'` and `y'` the derivative `y''` on an open set of angles, and let
`E² - h² y'² = (1 - 2 m y)(1 + h² y²)` hold there, with `h ≠ 0`. Then
`y'' + y = m/h² + 3 m y²` at every angle of the set at which `y' ≠ 0`. -/
theorem orbit_equation_from_normalization (m h E : ℝ) (hh : h ≠ 0) (y y' y'' : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hy : ∀ φ ∈ U, HasDerivAt y (y' φ) φ)
    (hy' : ∀ φ ∈ U, HasDerivAt y' (y'' φ) φ)
    (hnorm : ∀ φ ∈ U, E ^ 2 - h ^ 2 * y' φ ^ 2 = (1 - 2 * m * y φ) * (1 + h ^ 2 * y φ ^ 2))
    (φ : ℝ) (hφ : φ ∈ U) (hne : y' φ ≠ 0) :
    y'' φ + y φ = m / h ^ 2 + 3 * m * y φ ^ 2 := by
  have hl : HasDerivAt (fun x => E ^ 2 - h ^ 2 * y' x ^ 2)
      (-(h ^ 2 * (2 * y' φ ^ 1 * y'' φ))) φ := by
    have h1 := (((hy' φ hφ).pow 2).const_mul (h ^ 2)).const_sub (E ^ 2)
    convert h1 using 1
  have hr : HasDerivAt (fun x => (1 - 2 * m * y x) * (1 + h ^ 2 * y x ^ 2))
      ((-(2 * m * y' φ)) * (1 + h ^ 2 * y φ ^ 2)
        + (1 - 2 * m * y φ) * (h ^ 2 * (2 * y φ ^ 1 * y' φ))) φ := by
    have h1 : HasDerivAt (fun x => 1 - 2 * m * y x) (-(2 * m * y' φ)) φ :=
      ((hy φ hφ).const_mul (2 * m)).const_sub 1
    have h2 : HasDerivAt (fun x => 1 + h ^ 2 * y x ^ 2) (h ^ 2 * (2 * y φ ^ 1 * y' φ)) φ := by
      have := (((hy φ hφ).pow 2).const_mul (h ^ 2)).const_add 1
      convert this using 1
    exact h1.mul h2
  have heq : (fun x => E ^ 2 - h ^ 2 * y' x ^ 2)
      =ᶠ[𝓝 φ] fun x => (1 - 2 * m * y x) * (1 + h ^ 2 * y x ^ 2) := by
    filter_upwards [hU.mem_nhds hφ] with x hx using hnorm x hx
  have hder := (hl.congr_of_eventuallyEq heq.symm).unique hr
  have hmul : y' φ * (h ^ 2 * (y'' φ + y φ) - m - 3 * m * h ^ 2 * y φ ^ 2) = 0 := by
    linear_combination (-1 / 2) * hder
  have h3 : h ^ 2 * (y'' φ + y φ) - m - 3 * m * h ^ 2 * y φ ^ 2 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hne
  field_simp
  linear_combination h3

/-- II.05.C01, the turning points: under the conditions of `orbit_equation_from_normalization`,
at an angle of the set where `y''` is continuous and near which `y'` vanishes at most at that
angle (an isolated turning point), the orbit equation holds as well, by continuity. -/
theorem orbit_equation_at_turning_point (m h E : ℝ) (hh : h ≠ 0) (y y' y'' : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hy : ∀ φ ∈ U, HasDerivAt y (y' φ) φ)
    (hy' : ∀ φ ∈ U, HasDerivAt y' (y'' φ) φ)
    (hnorm : ∀ φ ∈ U, E ^ 2 - h ^ 2 * y' φ ^ 2 = (1 - 2 * m * y φ) * (1 + h ^ 2 * y φ ^ 2))
    (φ : ℝ) (hφ : φ ∈ U) (hcont : ContinuousAt y'' φ)
    (hiso : ∀ᶠ ψ in 𝓝[≠] φ, y' ψ ≠ 0) :
    y'' φ + y φ = m / h ^ 2 + 3 * m * y φ ^ 2 := by
  have hyc : ContinuousAt y φ := (hy φ hφ).continuousAt
  have hF : ContinuousAt (fun ψ => y'' ψ + y ψ - (m / h ^ 2 + 3 * m * y ψ ^ 2)) φ :=
    (hcont.add hyc).sub (continuousAt_const.add (continuousAt_const.mul (hyc.pow 2)))
  have hzero : ∀ᶠ ψ in 𝓝[≠] φ, y'' ψ + y ψ - (m / h ^ 2 + 3 * m * y ψ ^ 2) = 0 := by
    have hUm : ∀ᶠ ψ in 𝓝[≠] φ, ψ ∈ U := (hU.mem_nhds hφ |> fun hm => nhdsWithin_le_nhds hm)
    filter_upwards [hiso, hUm] with ψ hψ hψU
    rw [orbit_equation_from_normalization m h E hh y y' y'' U hU hy hy' hnorm ψ hψU hψ]
    ring
  have ht1 : Tendsto (fun ψ => y'' ψ + y ψ - (m / h ^ 2 + 3 * m * y ψ ^ 2)) (𝓝[≠] φ)
      (𝓝 (y'' φ + y φ - (m / h ^ 2 + 3 * m * y φ ^ 2))) :=
    hF.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ψ => y'' ψ + y ψ - (m / h ^ 2 + 3 * m * y ψ ^ 2)) (𝓝[≠] φ) (𝓝 0) :=
    (tendsto_congr' hzero).mpr tendsto_const_nhds
  have := tendsto_nhds_unique ht1 ht2
  linarith

/-- II.05.C01, the linearization about `y = 1/p`: with `p = h²/m`, so that `m/h² = 1/p`, the
right side of the orbit equation is `F₀ + F₁ y + 3 m (y - 1/p)²` with `F₁ = 6m/p` and
`F₀ = 1/p - 3m/p²`. -/
theorem orbit_equation_linearization (m p y : ℝ) (hp : p ≠ 0) :
    1 / p + 3 * m * y ^ 2
      = (1 / p - 3 * m / p ^ 2) + 6 * m / p * y + 3 * m * (y - 1 / p) ^ 2 := by
  field_simp
  ring

/-- II.05.C01, the advance to first order: the solution of the linearized equation has the
frequency `ω = √(1 - 6m/p)` in the angle (`advance_general_eccentricity` with `F₁ = 6m/p`), so
two successive nearest points are `2π/ω` apart and the advance per revolution is
`2π/√(1 - 6x) - 2π` with `x = m/p`. Its derivative at `x = 0` is `6π`: to first order in `m/p`
the advance is `6π m/p`. -/
theorem advance_first_order :
    HasDerivAt (fun x : ℝ => 2 * Real.pi / Real.sqrt (1 - 6 * x) - 2 * Real.pi) (6 * Real.pi) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 6 * x) (-6) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 6).const_sub 1
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - 6 * x)) (-6 / (2 * Real.sqrt (1 - 6 * 0))) 0 :=
    h1.sqrt (by norm_num)
  have hs : Real.sqrt (1 - 6 * 0) = 1 := by norm_num
  have h3 := ((hasDerivAt_const (0 : ℝ) (2 * Real.pi)).div h2 (by rw [hs]; norm_num)).sub_const
    (2 * Real.pi)
  convert h3 using 1
  rw [hs]
  ring

/-- II.03.C04 (2), every profile `C₀ + C₁/r` satisfies the flux law: its derivatives are
`-C₁/r²` and `2C₁/r³`, so that `A''/2 + A'/r = 0`, the flux `r² A'` is the constant `-C₁`, and
`(A r)' = C₀`. -/
theorem flux_profile_general_constants (C₀ C₁ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => C₀ + C₁ / x) (-C₁ / r ^ 2) r ∧
    HasDerivAt (fun x : ℝ => -C₁ / x ^ 2) (2 * C₁ / r ^ 3) r ∧
    (2 * C₁ / r ^ 3) / 2 + (-C₁ / r ^ 2) / r = 0 ∧
    r ^ 2 * (-C₁ / r ^ 2) = -C₁ ∧
    HasDerivAt (fun x : ℝ => (C₀ + C₁ / x) * x) C₀ r := by
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h1 : HasDerivAt (fun x : ℝ => C₀ + C₁ / x) (-C₁ / r ^ 2) r := by
    have := (hinv.const_mul C₁).const_add C₀
    convert this using 1
    · funext x; rw [div_eq_mul_inv]
    · field_simp
  refine ⟨h1, ?_, by field_simp; ring, by field_simp, ?_⟩
  · have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have := (hasDerivAt_const r (-C₁)).div hp (pow_ne_zero 2 hr)
    convert this using 1
    field_simp
    ring
  · have h2 : HasDerivAt (fun x : ℝ => (C₀ + C₁ / x) * x)
        (-C₁ / r ^ 2 * r + (C₀ + C₁ / r) * 1) r := h1.mul (hasDerivAt_id' r)
    convert h2 using 1
    field_simp
    ring

/-- II.03.C04 (1), an identity of numbers toward `R_rr`: with the coefficients of the
connection of the family, `Γ^T_{Tr} = A'/(2A) = -Γ^r_{rr}` and `Γ^ϑ_{rϑ} = Γ^φ_{rφ} = 1/r`, the
terms of the radial component, `-(A'/(2A))' + 2/r² - A'/(rA) - 2 (A'/(2A))² - 2/r²` with
`(A'/(2A))' = (A'' A - A'²)/(2A²)`, sum to `-(A''/2 + A'/r)/A`. -/
theorem ricci_radial_identity (A A' A'' r : ℝ) (hA : A ≠ 0) (hr : r ≠ 0) :
    -((A'' * A - A' ^ 2) / (2 * A ^ 2)) + 2 / r ^ 2 - A' / (r * A) - 2 * (A' / (2 * A)) ^ 2
        - 2 / r ^ 2
      = -(A'' / 2 + A' / r) / A := by
  field_simp
  ring

/-- II.03.C04 (1), an identity of numbers toward `R_ϑϑ`: with `Γ^r_{ϑϑ} = -r A`,
`Γ^λ_{λϑ} = cot ϑ`, `Γ^λ_{λr} = 2/r` and `Γ^ϑ_{rϑ} = 1/r`, the terms of the angular component,
`-(r A)' + 1/sin²ϑ - 2A + 2A - cot²ϑ` with `(r A)' = A + r A'`, sum to `1 - (r A)'`. -/
theorem ricci_angular_identity (A A' r ϑ : ℝ) (hs : Real.sin ϑ ≠ 0) :
    -(A + r * A') + 1 / Real.sin ϑ ^ 2 - 2 * A + 2 * A - (Real.cos ϑ / Real.sin ϑ) ^ 2
      = 1 - (A + r * A') := by
  have h := Real.sin_sq_add_cos_sq ϑ
  have : 1 / Real.sin ϑ ^ 2 - (Real.cos ϑ / Real.sin ϑ) ^ 2 = 1 := by
    field_simp
    linarith
  linarith

end StaticFamilyCompletion

/-! ## Chapter 4: plane waves of the source-free branch -/

section PlaneWaves

/-- Chapter 4: the components of a cross product equal to a given vector. -/
theorem cross_eq_iff_components (k E B : Fin 3 → ℝ) :
    k ⨯₃ E = B ↔ (k 1 * E 2 - k 2 * E 1 = B 0 ∧ k 2 * E 0 - k 0 * E 2 = B 1
      ∧ k 0 * E 1 - k 1 * E 0 = B 2) := by
  rw [cross_apply]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- II.06.C02, the plane waves, in amplitudes: for `ε_s κ > 0`, a wave vector `k` and a
frequency `ω`, amplitudes `E₀`, `B₀`, not both zero, that satisfy the four source-free equations
of a plane wave, `k·E₀ = 0`, `k·B₀ = 0`, `k × E₀ = ω B₀`, `k × B₀ = -ε_s κ ω E₀`, exist exactly
when `ε_s κ ω² = |k|²`, that is `ω² = c_EM² |k|²`. The case `k = 0 = ω` (a constant field) is
included, and so is the case of a vanishing electric amplitude, which forces `k = 0 = ω`. -/
theorem plane_wave_exists_iff (εκ ω : ℝ) (k : Fin 3 → ℝ) (hεκ : 0 < εκ) :
    (∃ E₀ B₀ : Fin 3 → ℝ, (E₀ ≠ 0 ∨ B₀ ≠ 0) ∧ k ⬝ᵥ E₀ = 0 ∧ k ⬝ᵥ B₀ = 0
        ∧ k ⨯₃ E₀ = ω • B₀ ∧ k ⨯₃ B₀ = -(εκ * ω) • E₀)
      ↔ εκ * ω ^ 2 = k ⬝ᵥ k := by
  have hdot : ∀ u w : Fin 3 → ℝ, u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := fun u w => by
    simp [dotProduct, Fin.sum_univ_three]
  have hne : ∀ u : Fin 3 → ℝ, u ≠ 0 → u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    intro u hu
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hu
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  constructor
  · rintro ⟨E₀, B₀, hnz, h1, h2, h3, h4⟩
    rw [hdot] at h1 h2 ⊢
    rw [cross_eq_iff_components] at h3 h4
    simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
    obtain ⟨c0, c1, c2⟩ := h3
    obtain ⟨d0, d1, d2⟩ := h4
    have hE : ∀ i, (k 0 * k 0 + k 1 * k 1 + k 2 * k 2 - εκ * ω ^ 2) * E₀ i = 0 := by
      intro i
      fin_cases i
      · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2 - εκ * ω ^ 2) * E₀ 0 = 0
        linear_combination (-(k 1)) * c2 + (k 2) * c1 + (-ω) * d0 + (k 0) * h1
      · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2 - εκ * ω ^ 2) * E₀ 1 = 0
        linear_combination (-(k 2)) * c0 + (k 0) * c2 + (-ω) * d1 + (k 1) * h1
      · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2 - εκ * ω ^ 2) * E₀ 2 = 0
        linear_combination (-(k 0)) * c1 + (k 1) * c0 + (-ω) * d2 + (k 2) * h1
    by_cases hE0 : E₀ = 0
    · have hB0 : B₀ ≠ 0 := hnz.resolve_left (fun h => h hE0)
      have e0 : E₀ 0 = 0 := by rw [hE0]; rfl
      have e1 : E₀ 1 = 0 := by rw [hE0]; rfl
      have e2 : E₀ 2 = 0 := by rw [hE0]; rfl
      rw [e1, e2] at c0
      rw [e0, e2] at c1
      rw [e0, e1] at c2
      rw [e0] at d0
      rw [e1] at d1
      rw [e2] at d2
      have hωB : ∀ i, ω * B₀ i = 0 := by
        intro i
        fin_cases i
        · show ω * B₀ 0 = 0
          linarith
        · show ω * B₀ 1 = 0
          linarith
        · show ω * B₀ 2 = 0
          linarith
      have hkB : ∀ i, (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * B₀ i = 0 := by
        intro i
        fin_cases i
        · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * B₀ 0 = 0
          linear_combination (-(k 1)) * d2 + (k 2) * d1 + (k 0) * h2
        · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * B₀ 1 = 0
          linear_combination (-(k 2)) * d0 + (k 0) * d2 + (k 1) * h2
        · show (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * B₀ 2 = 0
          linear_combination (-(k 0)) * d1 + (k 1) * d0 + (k 2) * h2
      obtain ⟨i, hi⟩ : ∃ i, B₀ i ≠ 0 := by
        rcases hne B₀ hB0 with h | h | h
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      have hω : ω = 0 := (mul_eq_zero.mp (hωB i)).resolve_right hi
      have hk : k 0 * k 0 + k 1 * k 1 + k 2 * k 2 = 0 := (mul_eq_zero.mp (hkB i)).resolve_right hi
      rw [hω, hk]; ring
    · obtain ⟨i, hi⟩ : ∃ i, E₀ i ≠ 0 := by
        rcases hne E₀ hE0 with h | h | h
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      have := (mul_eq_zero.mp (hE i)).resolve_right hi
      linarith
  · intro hrel
    rw [hdot] at hrel
    by_cases hk : k = 0
    · have hk0 : k 0 = 0 := by rw [hk]; rfl
      have hk1 : k 1 = 0 := by rw [hk]; rfl
      have hk2 : k 2 = 0 := by rw [hk]; rfl
      rw [hk0, hk1, hk2] at hrel
      have hω : ω = 0 := by
        have : ω ^ 2 = 0 := by
          have h := mul_eq_zero.mp (show εκ * ω ^ 2 = 0 by linarith)
          exact h.resolve_left hεκ.ne'
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      refine ⟨![1, 0, 0], 0, Or.inl ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · rw [hk]; simp
      · simp
      · rw [hk, hω]; simp
      · rw [hk, hω]; simp
    · have hkk : 0 < k 0 * k 0 + k 1 * k 1 + k 2 * k 2 := by
        rcases hne k hk with h | h | h
        · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (k 1), mul_self_nonneg (k 2)]
        · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (k 0), mul_self_nonneg (k 2)]
        · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (k 0), mul_self_nonneg (k 1)]
      have hω : ω ≠ 0 := by
        intro h
        rw [h] at hrel
        linarith
      -- a non-zero amplitude orthogonal to the wave vector
      obtain ⟨E₀, hE0, hperp⟩ : ∃ E₀ : Fin 3 → ℝ, E₀ ≠ 0
          ∧ k 0 * E₀ 0 + k 1 * E₀ 1 + k 2 * E₀ 2 = 0 := by
        by_cases h0 : k 0 = 0
        · by_cases h1 : k 1 = 0
          · refine ⟨![1, 0, 0], ?_, ?_⟩
            · intro h
              have := congrFun h 0
              simp at this
            · simp [h0, h1]
          · refine ⟨![0, k 2, -k 1], ?_, ?_⟩
            · intro h
              have := congrFun h 2
              simp at this
              exact h1 this
            · simp; ring
        · refine ⟨![k 1, -k 0, 0], ?_, ?_⟩
          · intro h
            have := congrFun h 1
            simp at this
            exact h0 this
          · simp; ring
      obtain ⟨c0, c1, c2⟩ := (cross_eq_iff_components k E₀ (k ⨯₃ E₀)).mp rfl
      refine ⟨E₀, ω⁻¹ • (k ⨯₃ E₀), Or.inl hE0, ?_, ?_, ?_, ?_⟩
      · rw [hdot]; exact hperp
      · rw [dotProduct_smul, dot_self_cross, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hω, one_smul]
      · rw [cross_eq_iff_components]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← c0, ← c1, ← c2]
        have aux : ∀ x : ℝ, ω⁻¹ * (-(εκ * ω ^ 2) * x) = -(εκ * ω) * x := fun x => by field_simp
        refine ⟨?_, ?_, ?_⟩
        · rw [← aux]
          linear_combination (ω⁻¹ * k 0) * hperp + (ω⁻¹ * E₀ 0) * hrel
        · rw [← aux]
          linear_combination (ω⁻¹ * k 1) * hperp + (ω⁻¹ * E₀ 1) * hrel
        · rw [← aux]
          linear_combination (ω⁻¹ * k 2) * hperp + (ω⁻¹ * E₀ 2) * hrel

/-- II.06.C02: the plane wave with amplitude `A`, wave vector `k` and frequency `ω`, the field
with components `Aᵢ cos (k·r - ω t)` on time and space. -/
noncomputable def planeWave (A k : Fin 3 → ℝ) (ω : ℝ) : Fin 3 → SpaceTime → ℝ :=
  fun i x => A i * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)

/-- II.06.C02: the partial derivatives of a plane wave. -/
theorem pd_planeWave (A k : Fin 3 → ℝ) (ω : ℝ) (i : Fin 3) (μ : Fin 4) (x : SpaceTime) :
    pd μ (planeWave A k ω i) x
      = -(A i * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0))
        * (k 0 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 1 + k 1 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 2
          + k 2 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 3 - ω * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 0) := by
  have hφ : HasFDerivAt (fun y : SpaceTime => k 0 * y 1 + k 1 * y 2 + k 2 * y 3 - ω * y 0)
      (k 0 • (ContinuousLinearMap.proj 1 : SpaceTime →L[ℝ] ℝ)
        + k 1 • (ContinuousLinearMap.proj 2 : SpaceTime →L[ℝ] ℝ)
        + k 2 • (ContinuousLinearMap.proj 3 : SpaceTime →L[ℝ] ℝ)
        - ω • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ)) x :=
    ((((hasFDerivAt_apply 1 x).const_mul (k 0)).add ((hasFDerivAt_apply 2 x).const_mul (k 1))).add
      ((hasFDerivAt_apply 3 x).const_mul (k 2))).sub ((hasFDerivAt_apply 0 x).const_mul ω)
  have h := (hφ.cos).const_mul (A i)
  have hf : fderiv ℝ (planeWave A k ω i) x = _ := h.fderiv
  simp only [pd, hf]
  simp
  ring

/-- II.06.C02: when the wave vector and the frequency are not both zero there is a point of
time and space at which the phase `k·r - ω t` is `π/2`. -/
theorem exists_phase_pi_div_two (k : Fin 3 → ℝ) (ω : ℝ) (h : ¬(k = 0 ∧ ω = 0)) :
    ∃ x : SpaceTime, k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0 = Real.pi / 2 := by
  by_cases hω : ω = 0
  · by_cases h0 : k 0 = 0
    · by_cases h1 : k 1 = 0
      · have h2 : k 2 ≠ 0 := by
          intro h2
          apply h
          refine ⟨?_, hω⟩
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        refine ⟨![0, 0, 0, Real.pi / 2 / k 2], ?_⟩
        simp
        field_simp
      · refine ⟨![0, 0, Real.pi / 2 / k 1, 0], ?_⟩
        simp
        field_simp
    · refine ⟨![0, Real.pi / 2 / k 0, 0, 0], ?_⟩
      simp
      field_simp
  · refine ⟨![-(Real.pi / 2 / ω), 0, 0, 0], ?_⟩
    simp
    field_simp

/-- II.06.C02, plane waves as fields, with the case of a constant field set apart: the four
source-free equations hold for the plane waves `E₀ cos (k·r - ω t)`, `B₀ cos (k·r - ω t)` exactly
when `k = 0 = ω` or the amplitudes satisfy the four amplitude equations. -/
theorem plane_wave_equations_cases (εκ ω : ℝ) (k E₀ B₀ : Fin 3 → ℝ) :
    ((∀ x, fieldDiv (planeWave E₀ k ω) x = 0) ∧ (∀ x, fieldDiv (planeWave B₀ k ω) x = 0) ∧
      (∀ i x, fieldCurl (planeWave E₀ k ω) i x = -dTime (planeWave B₀ k ω i) x) ∧
      (∀ i x, fieldCurl (planeWave B₀ k ω) i x = εκ * dTime (planeWave E₀ k ω i) x))
      ↔ ((k = 0 ∧ ω = 0) ∨ (k ⬝ᵥ E₀ = 0 ∧ k ⬝ᵥ B₀ = 0 ∧ k ⨯₃ E₀ = ω • B₀
        ∧ k ⨯₃ B₀ = -(εκ * ω) • E₀)) := by
  have hdot : ∀ u w : Fin 3 → ℝ, u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := fun u w => by
    simp [dotProduct, Fin.sum_univ_three]
  have hT : ∀ (A : Fin 3 → ℝ) (i : Fin 3) (x : SpaceTime), dTime (planeWave A k ω i) x
      = A i * ω * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
    intro A i x
    simp only [dTime, pd_planeWave]
    simp
    ring
  have hS : ∀ (A : Fin 3 → ℝ) (i j : Fin 3) (x : SpaceTime), dSpace j (planeWave A k ω i) x
      = -(A i * k j * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A i j x
    simp only [dSpace, pd_planeWave]
    fin_cases j <;> simp <;> ring
  have hdiv : ∀ (A : Fin 3 → ℝ) (x : SpaceTime), fieldDiv (planeWave A k ω) x
      = -((k 0 * A 0 + k 1 * A 1 + k 2 * A 2)
        * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A x
    rw [fieldDiv_def]; simp only [hS]; ring
  have hcurl0 : ∀ (A : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (planeWave A k ω) 0 x
      = -((k 1 * A 2 - k 2 * A 1) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A x
    rw [fieldCurl_zero]; simp only [hS]; ring
  have hcurl1 : ∀ (A : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (planeWave A k ω) 1 x
      = -((k 2 * A 0 - k 0 * A 2) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A x
    rw [fieldCurl_one]; simp only [hS]; ring
  have hcurl2 : ∀ (A : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (planeWave A k ω) 2 x
      = -((k 0 * A 1 - k 1 * A 0) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A x
    rw [fieldCurl_two]; simp only [hS]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hz : k = 0 ∧ ω = 0
    · exact Or.inl hz
    · right
      obtain ⟨x, hx0⟩ := exists_phase_pi_div_two k ω hz
      have hx : Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) = 1 := by
        rw [hx0]; exact Real.sin_pi_div_two
      have a1 := h1 x
      have a2 := h2 x
      have b0 := h3 0 x
      have b1 := h3 1 x
      have b2 := h3 2 x
      have c0 := h4 0 x
      have c1 := h4 1 x
      have c2 := h4 2 x
      rw [hdiv, hx] at a1 a2
      rw [hcurl0, hT, hx] at b0 c0
      rw [hcurl1, hT, hx] at b1 c1
      rw [hcurl2, hT, hx] at b2 c2
      rw [hdot, hdot, cross_eq_iff_components, cross_eq_iff_components]
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨by linarith, by linarith, ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩
  · intro h
    have hall : (k 0 * E₀ 0 + k 1 * E₀ 1 + k 2 * E₀ 2 = 0)
        ∧ (k 0 * B₀ 0 + k 1 * B₀ 1 + k 2 * B₀ 2 = 0)
        ∧ (k 1 * E₀ 2 - k 2 * E₀ 1 = ω * B₀ 0 ∧ k 2 * E₀ 0 - k 0 * E₀ 2 = ω * B₀ 1
          ∧ k 0 * E₀ 1 - k 1 * E₀ 0 = ω * B₀ 2)
        ∧ (k 1 * B₀ 2 - k 2 * B₀ 1 = -(εκ * ω) * E₀ 0 ∧ k 2 * B₀ 0 - k 0 * B₀ 2 = -(εκ * ω) * E₀ 1
          ∧ k 0 * B₀ 1 - k 1 * B₀ 0 = -(εκ * ω) * E₀ 2) := by
      rcases h with ⟨hk, hω⟩ | ⟨h1, h2, h3, h4⟩
      · have hk0 : k 0 = 0 := by rw [hk]; rfl
        have hk1 : k 1 = 0 := by rw [hk]; rfl
        have hk2 : k 2 = 0 := by rw [hk]; rfl
        rw [hk0, hk1, hk2, hω]
        simp
      · rw [hdot] at h1 h2
        rw [cross_eq_iff_components] at h3 h4
        simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
        exact ⟨h1, h2, h3, h4⟩
    obtain ⟨a1, a2, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩⟩ := hall
    refine ⟨fun x => ?_, fun x => ?_, fun i x => ?_, fun i x => ?_⟩
    · rw [hdiv, a1]; ring
    · rw [hdiv, a2]; ring
    · fin_cases i
      · show fieldCurl (planeWave E₀ k ω) 0 x = -dTime (planeWave B₀ k ω 0) x
        rw [hcurl0, hT, b0]; ring
      · show fieldCurl (planeWave E₀ k ω) 1 x = -dTime (planeWave B₀ k ω 1) x
        rw [hcurl1, hT, b1]; ring
      · show fieldCurl (planeWave E₀ k ω) 2 x = -dTime (planeWave B₀ k ω 2) x
        rw [hcurl2, hT, b2]; ring
    · fin_cases i
      · show fieldCurl (planeWave B₀ k ω) 0 x = εκ * dTime (planeWave E₀ k ω 0) x
        rw [hcurl0, hT, c0]; ring
      · show fieldCurl (planeWave B₀ k ω) 1 x = εκ * dTime (planeWave E₀ k ω 1) x
        rw [hcurl1, hT, c1]; ring
      · show fieldCurl (planeWave B₀ k ω) 2 x = εκ * dTime (planeWave E₀ k ω 2) x
        rw [hcurl2, hT, c2]; ring

/-- II.06.C02, plane waves as fields: for the plane waves `E = E₀ cos (k·r - ω t)` and
`B = B₀ cos (k·r - ω t)` on time and space, the four source-free equations `∇·E = 0`, `∇·B = 0`,
`∇×E = -∂ₜB`, `∇×B = ε_s κ ∂ₜE` hold at every point exactly when the amplitudes satisfy
`k·E₀ = 0`, `k·B₀ = 0`, `k × E₀ = ω B₀`, `k × B₀ = -ε_s κ ω E₀`. In particular the amplitudes of
a plane wave satisfy `k·E₀ = 0` and `ω B₀ = k × E₀`; with `plane_wave_exists_iff`, a plane wave
with amplitudes not both zero exists exactly when `ε_s κ ω² = |k|²`. -/
theorem plane_wave_equations_iff_amplitudes (εκ ω : ℝ) (k E₀ B₀ : Fin 3 → ℝ) :
    ((∀ x, fieldDiv (planeWave E₀ k ω) x = 0) ∧ (∀ x, fieldDiv (planeWave B₀ k ω) x = 0) ∧
      (∀ i x, fieldCurl (planeWave E₀ k ω) i x = -dTime (planeWave B₀ k ω i) x) ∧
      (∀ i x, fieldCurl (planeWave B₀ k ω) i x = εκ * dTime (planeWave E₀ k ω i) x))
      ↔ (k ⬝ᵥ E₀ = 0 ∧ k ⬝ᵥ B₀ = 0 ∧ k ⨯₃ E₀ = ω • B₀ ∧ k ⨯₃ B₀ = -(εκ * ω) • E₀) := by
  rw [plane_wave_equations_cases]
  constructor
  · rintro (⟨hk, hω⟩ | h)
    · rw [hk, hω]
      simp
    · exact h
  · intro h
    exact Or.inr h

end PlaneWaves

/-! ## II.06.T04 and II.06.C01: the first variation of the functional for general fields -/

section FieldVariation

open MeasureTheory

/-- II.06.T04, premise E1: the integrand of the functional `S_EM` for a generator `a` and a
scalar `ψ` on time and space, with constants `ρ_s`, `H`, `γ` and source functions `ρ`, `C`, `M`:
`ρ_s |X|²/2 - H |Y|²/2 + γ (-ρ ψ + C·a + M·Y)`, with `X = ∂ₜa + ∇ψ` and `Y = ∇×a`. -/
noncomputable def fieldLagrangian (ρs H γ : ℝ) (ρ : SpaceTime → ℝ) (C M : Fin 3 → SpaceTime → ℝ)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ) : SpaceTime → ℝ := fun x =>
  ρs / 2 * (generatorX a ψ 0 x ^ 2 + generatorX a ψ 1 x ^ 2 + generatorX a ψ 2 x ^ 2)
    - H / 2 * (fieldCurl a 0 x ^ 2 + fieldCurl a 1 x ^ 2 + fieldCurl a 2 x ^ 2)
    + γ * (-(ρ x * ψ x) + (C 0 x * a 0 x + C 1 x * a 1 x + C 2 x * a 2 x)
      + (M 0 x * fieldCurl a 0 x + M 1 x * fieldCurl a 1 x + M 2 x * fieldCurl a 2 x))

/-- II.06.T04: a partial derivative of a function of class `C¹` is continuous. -/
theorem pd_continuous (μ : Fin 4) {f : SpaceTime → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (pd μ f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- II.06.T04: a partial derivative vanishes outside the closed support of the function. -/
theorem pd_eq_zero_of_notMem_tsupport (μ : Fin 4) (g : SpaceTime → ℝ) (x : SpaceTime)
    (hx : x ∉ tsupport g) : pd μ g x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)

/-- II.06.T04: the property of a function on time and space of being integrable with integral
zero (the terms discarded after integration by parts have it). -/
def IntegralZero (f : SpaceTime → ℝ) : Prop := Integrable f ∧ ∫ x, f x = 0

/-- II.06.T04: a sum of two functions with integral zero has integral zero. -/
theorem IntegralZero.add {f g : SpaceTime → ℝ} (hf : IntegralZero f) (hg : IntegralZero g) :
    IntegralZero (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

/-- II.06.T04: a difference of two functions with integral zero has integral zero. -/
theorem IntegralZero.sub {f g : SpaceTime → ℝ} (hf : IntegralZero f) (hg : IntegralZero g) :
    IntegralZero (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

/-- II.06.T04: a constant multiple of a function with integral zero has integral zero. -/
theorem IntegralZero.const_mul {f : SpaceTime → ℝ} (hf : IntegralZero f) (c : ℝ) :
    IntegralZero (fun x => c * f x) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2, mul_zero]⟩

/-- II.06.T04: a function equal at every point to one with integral zero has integral zero. -/
theorem IntegralZero.congr {f g : SpaceTime → ℝ} (hf : IntegralZero f) (h : ∀ x, f x = g x) :
    IntegralZero g := by
  have : f = g := funext h
  rw [← this]; exact hf

/-- II.06.T04, integration by parts in one direction: for `f` of class `C¹` and `g` of class
`C¹` with compact support, the total derivative `f ∂_μ g + ∂_μ f g` is integrable over time and
space with integral zero. -/
theorem integralZero_total_derivative (f g : SpaceTime → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (μ : Fin 4) :
    IntegralZero (fun x => f x * pd μ g x + pd μ f x * g x) := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hpg : HasCompactSupport (pd μ g) := hgs.fderiv_apply (𝕜 := ℝ) (Pi.single μ 1)
  have h1 : Integrable (fun x => pd μ f x * g x) :=
    ((pd_continuous μ hf).mul hgc).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := pd μ f) hgs)
  have h2 : Integrable (fun x => f x * pd μ g x) :=
    (hfc.mul (pd_continuous μ hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := f) hpg)
  have h3 : Integrable (fun x => f x * g x) :=
    (hfc.mul hgc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f := f) hgs)
  have ibp : ∫ x, f x * pd μ g x = -∫ x, pd μ f x * g x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
      (v := Pi.single μ (1 : ℝ)) h1 h2 h3
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  refine ⟨h2.add h1, ?_⟩
  rw [integral_add h2 h1, ibp]
  ring

/-- II.06.T04, the identity `u·(∇×w) = w·(∇×u) - ∇·(u×w)` integrated: for a field `Z` of class
`C¹` and a field `W` of class `C¹` with compact support, `Z·(∇×W) - (∇×Z)·W` is integrable with
integral zero. -/
theorem integralZero_curl_pairing (Z W : Fin 3 → SpaceTime → ℝ) (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hW : ∀ i, ContDiff ℝ 1 (W i)) (hWs : ∀ i, HasCompactSupport (W i)) :
    IntegralZero (fun x => (Z 0 x * fieldCurl W 0 x + Z 1 x * fieldCurl W 1 x
        + Z 2 x * fieldCurl W 2 x)
      - (fieldCurl Z 0 x * W 0 x + fieldCurl Z 1 x * W 1 x + fieldCurl Z 2 x * W 2 x)) := by
  have d := fun (i j : Fin 3) (μ : Fin 3) =>
    integralZero_total_derivative (Z i) (W j) (hZ i) (hW j) (hWs j) μ.succ
  have key := (((d 0 2 1).sub (d 0 1 2)).add ((d 1 0 2).sub (d 1 2 0))).add
    ((d 2 1 0).sub (d 2 0 1))
  refine key.congr fun x => ?_
  simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, dSpace]
  ring

/-- II.06.T04: `X` of the varied pair is `X + ε δX`. -/
theorem generatorX_variation (a δa : Fin 3 → SpaceTime → ℝ) (ψ δψ : SpaceTime → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (hδa : ∀ i, Differentiable ℝ (δa i))
    (hψ : Differentiable ℝ ψ) (hδψ : Differentiable ℝ δψ) (ε : ℝ) (i : Fin 3) (x : SpaceTime) :
    generatorX (fun j y => a j y + ε * δa j y) (fun y => ψ y + ε * δψ y) i x
      = generatorX a ψ i x + ε * generatorX δa δψ i x := by
  simp only [generatorX_def, dTime, dSpace]
  rw [pd_add _ (ha i) ((hδa i).const_mul ε), pd_add _ hψ (hδψ.const_mul ε),
    pd_const_mul _ ε (hδa i), pd_const_mul _ ε hδψ]
  ring

/-- II.06.T04: `Y` of the varied generator is `Y + ε δY`. -/
theorem fieldCurl_variation (a δa : Fin 3 → SpaceTime → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (hδa : ∀ i, Differentiable ℝ (δa i)) (ε : ℝ)
    (i : Fin 3) (x : SpaceTime) :
    fieldCurl (fun j y => a j y + ε * δa j y) i x = fieldCurl a i x + ε * fieldCurl δa i x := by
  have h : ∀ (j : Fin 3) (μ : Fin 4), pd μ (fun y => a j y + ε * δa j y) x
      = pd μ (a j) x + ε * pd μ (δa j) x := by
    intro j μ
    rw [pd_add _ (ha j) ((hδa j).const_mul ε), pd_const_mul _ ε (hδa j)]
  fin_cases i
  · show fieldCurl _ 0 x = fieldCurl a 0 x + ε * fieldCurl δa 0 x
    simp only [fieldCurl_zero, dSpace, h]; ring
  · show fieldCurl _ 1 x = fieldCurl a 1 x + ε * fieldCurl δa 1 x
    simp only [fieldCurl_one, dSpace, h]; ring
  · show fieldCurl _ 2 x = fieldCurl a 2 x + ε * fieldCurl δa 2 x
    simp only [fieldCurl_two, dSpace, h]; ring

/-- II.06.T04: the curl of a field of class `C¹` is continuous. -/
theorem fieldCurl_continuous (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 1 (v i))
    (i : Fin 3) : Continuous (fieldCurl v i) := by
  fin_cases i
  · exact (pd_continuous _ (hv 2)).sub (pd_continuous _ (hv 1))
  · exact (pd_continuous _ (hv 0)).sub (pd_continuous _ (hv 2))
  · exact (pd_continuous _ (hv 1)).sub (pd_continuous _ (hv 0))

/-- II.06.T04, the first variation for general fields: for `a`, `ψ` of class `C²`, continuous
`ρ` and `C`, `M` of class `C¹`, and variations `δa`, `δψ` of class `C²` with compact support (so
that all boundary terms vanish), the difference of the functional between the varied pair and
the pair is differentiable in `ε` at zero, with derivative
`δS_EM = ∫ ([-ρ_s ∇·X - γ ρ] δψ + [-ρ_s ∂ₜX - H ∇×Y + γ (C + ∇×M)]·δa) dV dt`. -/
theorem field_first_variation (ρs H γ : ℝ) (ρ : SpaceTime → ℝ) (C M a : Fin 3 → SpaceTime → ℝ)
    (ψ : SpaceTime → ℝ) (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (hρ : Continuous ρ) (hC : ∀ i, Continuous (C i)) (hM : ∀ i, ContDiff ℝ 1 (M i))
    (δa : Fin 3 → SpaceTime → ℝ) (δψ : SpaceTime → ℝ) (hδa : ∀ i, ContDiff ℝ 2 (δa i))
    (hδas : ∀ i, HasCompactSupport (δa i)) (hδψ : ContDiff ℝ 2 δψ)
    (hδψs : HasCompactSupport δψ) :
    HasDerivAt (fun ε : ℝ => ∫ x,
        (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + ε * δa j y) (fun y => ψ y + ε * δψ y) x
          - fieldLagrangian ρs H γ ρ C M a ψ x))
      (∫ x, ((-ρs * fieldDiv (generatorX a ψ) x - γ * ρ x) * δψ x
        + ((-ρs * dTime (generatorX a ψ 0) x - H * fieldCurl (fieldCurl a) 0 x
              + γ * (C 0 x + fieldCurl M 0 x)) * δa 0 x
          + (-ρs * dTime (generatorX a ψ 1) x - H * fieldCurl (fieldCurl a) 1 x
              + γ * (C 1 x + fieldCurl M 1 x)) * δa 1 x
          + (-ρs * dTime (generatorX a ψ 2) x - H * fieldCurl (fieldCurl a) 2 x
              + γ * (C 2 x + fieldCurl M 2 x)) * δa 2 x))) 0 := by
  have had : ∀ i, Differentiable ℝ (a i) := fun i => (ha i).differentiable (by norm_num)
  have hδad : ∀ i, Differentiable ℝ (δa i) := fun i => (hδa i).differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hδψd : Differentiable ℝ δψ := hδψ.differentiable (by norm_num)
  have hX1 : ∀ i, ContDiff ℝ 1 (generatorX a ψ i) := generatorX_contDiff_one a ψ ha hψ
  have hY1 : ∀ i, ContDiff ℝ 1 (fieldCurl a i) := fieldCurl_contDiff_one a ha
  have hδX1 : ∀ i, ContDiff ℝ 1 (generatorX δa δψ i) := generatorX_contDiff_one δa δψ hδa hδψ
  have hδY1 : ∀ i, ContDiff ℝ 1 (fieldCurl δa i) := fieldCurl_contDiff_one δa hδa
  have hδa1 : ∀ i, ContDiff ℝ 1 (δa i) := fun i => (hδa i).of_le (by norm_num)
  have hδψ1 : ContDiff ℝ 1 δψ := hδψ.of_le (by norm_num)
  -- a compact set outside which the variations vanish
  set K : Set SpaceTime := tsupport δψ ∪ (tsupport (δa 0) ∪ (tsupport (δa 1) ∪ tsupport (δa 2)))
    with hK
  have hKc : IsCompact K := hδψs.union ((hδas 0).union ((hδas 1).union (hδas 2)))
  have hout : ∀ x, x ∉ K → x ∉ tsupport δψ ∧ ∀ i, x ∉ tsupport (δa i) := by
    intro x hx
    simp only [hK, Set.mem_union, not_or] at hx
    refine ⟨hx.1, fun i => ?_⟩
    fin_cases i
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
  have hzψ : ∀ x, x ∉ K → δψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (hout x hx).1
  have hza : ∀ x, x ∉ K → ∀ i, δa i x = 0 := fun x hx i =>
    image_eq_zero_of_notMem_tsupport ((hout x hx).2 i)
  have hzX : ∀ x, x ∉ K → ∀ i, generatorX δa δψ i x = 0 := by
    intro x hx i
    simp only [generatorX_def, dTime, dSpace]
    rw [pd_eq_zero_of_notMem_tsupport _ _ _ ((hout x hx).2 i),
      pd_eq_zero_of_notMem_tsupport _ _ _ (hout x hx).1, add_zero]
  have hzY : ∀ x, x ∉ K → ∀ i, fieldCurl δa i x = 0 := by
    intro x hx i
    have hp : ∀ (j : Fin 3) (μ : Fin 4), pd μ (δa j) x = 0 := fun j μ =>
      pd_eq_zero_of_notMem_tsupport _ _ _ ((hout x hx).2 j)
    fin_cases i
    · show fieldCurl δa 0 x = 0
      simp only [fieldCurl_zero, dSpace, hp, sub_zero]
    · show fieldCurl δa 1 x = 0
      simp only [fieldCurl_one, dSpace, hp, sub_zero]
    · show fieldCurl δa 2 x = 0
      simp only [fieldCurl_two, dSpace, hp, sub_zero]
  have hint : ∀ f : SpaceTime → ℝ, Continuous f → (∀ x, x ∉ K → f x = 0) → Integrable f :=
    fun f hf hz => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hz)
  obtain ⟨T, hT⟩ : ∃ T : SpaceTime → ℝ, T = (fun x => (-ρs * fieldDiv (generatorX a ψ) x - γ * ρ x) * δψ x
        + ((-ρs * dTime (generatorX a ψ 0) x - H * fieldCurl (fieldCurl a) 0 x
              + γ * (C 0 x + fieldCurl M 0 x)) * δa 0 x
          + (-ρs * dTime (generatorX a ψ 1) x - H * fieldCurl (fieldCurl a) 1 x
              + γ * (C 1 x + fieldCurl M 1 x)) * δa 1 x
          + (-ρs * dTime (generatorX a ψ 2) x - H * fieldCurl (fieldCurl a) 2 x
              + γ * (C 2 x + fieldCurl M 2 x)) * δa 2 x)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : SpaceTime → ℝ, D = (fun x =>
      ρs * ((generatorX a ψ 0 x * pd 0 (δa 0) x + pd 0 (generatorX a ψ 0) x * δa 0 x)
          + (generatorX a ψ 1 x * pd 0 (δa 1) x + pd 0 (generatorX a ψ 1) x * δa 1 x)
          + (generatorX a ψ 2 x * pd 0 (δa 2) x + pd 0 (generatorX a ψ 2) x * δa 2 x))
      + ρs * ((generatorX a ψ 0 x * pd (Fin.succ 0) δψ x
              + pd (Fin.succ 0) (generatorX a ψ 0) x * δψ x)
          + (generatorX a ψ 1 x * pd (Fin.succ 1) δψ x
              + pd (Fin.succ 1) (generatorX a ψ 1) x * δψ x)
          + (generatorX a ψ 2 x * pd (Fin.succ 2) δψ x
              + pd (Fin.succ 2) (generatorX a ψ 2) x * δψ x))
      + (-H) * ((fieldCurl a 0 x * fieldCurl δa 0 x + fieldCurl a 1 x * fieldCurl δa 1 x
            + fieldCurl a 2 x * fieldCurl δa 2 x)
          - (fieldCurl (fieldCurl a) 0 x * δa 0 x + fieldCurl (fieldCurl a) 1 x * δa 1 x
            + fieldCurl (fieldCurl a) 2 x * δa 2 x))
      + γ * ((M 0 x * fieldCurl δa 0 x + M 1 x * fieldCurl δa 1 x + M 2 x * fieldCurl δa 2 x)
          - (fieldCurl M 0 x * δa 0 x + fieldCurl M 1 x * δa 1 x + fieldCurl M 2 x * δa 2 x))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : SpaceTime → ℝ, Q = (fun x => ρs / 2 * (generatorX δa δψ 0 x ^ 2 + generatorX δa δψ 1 x ^ 2
      + generatorX δa δψ 2 x ^ 2)
      - H / 2 * (fieldCurl δa 0 x ^ 2 + fieldCurl δa 1 x ^ 2 + fieldCurl δa 2 x ^ 2)) := ⟨_, rfl⟩
  -- the quadratic part
  have hm : Integrable Q := by
    rw [hQ]
    refine hint _ ?_ ?_
    · have c0 := (hδX1 0).continuous
      have c1 := (hδX1 1).continuous
      have c2 := (hδX1 2).continuous
      have e0 := (hδY1 0).continuous
      have e1 := (hδY1 1).continuous
      have e2 := (hδY1 2).continuous
      fun_prop
    · intro x hx
      simp only [hzX x hx, hzY x hx]
      ring
  -- the terms discarded after integration by parts
  have hdisc : IntegralZero D := by
    rw [hD]
    have t := fun i : Fin 3 =>
      integralZero_total_derivative (generatorX a ψ i) (δa i) (hX1 i) (hδa1 i) (hδas i) 0
    have g := fun i : Fin 3 =>
      integralZero_total_derivative (generatorX a ψ i) δψ (hX1 i) hδψ1 hδψs i.succ
    have cY := integralZero_curl_pairing (fieldCurl a) δa hY1 hδa1 hδas
    have cM := integralZero_curl_pairing M δa hM hδa1 hδas
    exact (((((t 0).add (t 1)).add (t 2)).const_mul ρs).add
      ((((g 0).add (g 1)).add (g 2)).const_mul ρs)).add (cY.const_mul (-H)) |>.add
      (cM.const_mul γ)
  -- the first variation as an integrable function
  have htarget : Integrable T := by
    rw [hT]
    refine hint _ ?_ ?_
    · have d0 : Continuous (fieldDiv (generatorX a ψ)) := by
        rw [fieldDiv_def]
        exact ((pd_continuous _ (hX1 0)).add (pd_continuous _ (hX1 1))).add
          (pd_continuous _ (hX1 2))
      have t0 : Continuous (dTime (generatorX a ψ 0)) := pd_continuous _ (hX1 0)
      have t1 : Continuous (dTime (generatorX a ψ 1)) := pd_continuous _ (hX1 1)
      have t2 : Continuous (dTime (generatorX a ψ 2)) := pd_continuous _ (hX1 2)
      have y0 := fieldCurl_continuous (fieldCurl a) hY1 0
      have y1 := fieldCurl_continuous (fieldCurl a) hY1 1
      have y2 := fieldCurl_continuous (fieldCurl a) hY1 2
      have m0 := fieldCurl_continuous M hM 0
      have m1 := fieldCurl_continuous M hM 1
      have m2 := fieldCurl_continuous M hM 2
      have c0 := hC 0
      have c1 := hC 1
      have c2 := hC 2
      have a0 := (hδa1 0).continuous
      have a1 := (hδa1 1).continuous
      have a2 := (hδa1 2).continuous
      have p0 := hδψ1.continuous
      fun_prop
    · intro x hx
      simp only [hzψ x hx, hza x hx]
      ring
  -- the expansion of the difference in `ε`
  have hexp : ∀ ε : ℝ, ∀ x,
      fieldLagrangian ρs H γ ρ C M (fun j y => a j y + ε * δa j y) (fun y => ψ y + ε * δψ y) x
        - fieldLagrangian ρs H γ ρ C M a ψ x
      = ε * (T x + D x) + ε ^ 2 * Q x := by
    intro ε x
    rw [hT, hD, hQ]
    unfold fieldLagrangian
    simp only [generatorX_variation a δa ψ δψ had hδad hψd hδψd, fieldCurl_variation a δa had hδad]
    have e0 : generatorX δa δψ 0 x = pd 0 (δa 0) x + pd (Fin.succ 0) δψ x := rfl
    have e1 : generatorX δa δψ 1 x = pd 0 (δa 1) x + pd (Fin.succ 1) δψ x := rfl
    have e2 : generatorX δa δψ 2 x = pd 0 (δa 2) x + pd (Fin.succ 2) δψ x := rfl
    have ed : fieldDiv (generatorX a ψ) x = pd (Fin.succ 0) (generatorX a ψ 0) x
        + pd (Fin.succ 1) (generatorX a ψ 1) x + pd (Fin.succ 2) (generatorX a ψ 2) x := rfl
    have et : ∀ i, dTime (generatorX a ψ i) x = pd 0 (generatorX a ψ i) x := fun i => rfl
    rw [e0, e1, e2, ed, et 0, et 1, et 2]
    ring
  have hfun : (fun ε : ℝ => ∫ x,
        (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + ε * δa j y) (fun y => ψ y + ε * δψ y) x
          - fieldLagrangian ρs H γ ρ C M a ψ x))
      = fun ε => ε * (∫ x, T x) + ε ^ 2 * ∫ x, Q x := by
    funext ε
    simp only [hexp ε]
    have hTD : Integrable (fun x => T x + D x) := htarget.add hdisc.1
    have h1 : Integrable (fun x => ε * (T x + D x)) := hTD.const_mul ε
    have h2 : Integrable (fun x => ε ^ 2 * Q x) := hm.const_mul (ε ^ 2)
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_add htarget hdisc.1, hdisc.2, add_zero]
  have hfinal : HasDerivAt (fun ε : ℝ => ε * (∫ x, T x) + ε ^ 2 * ∫ x, Q x) (∫ x, T x) 0 := by
    have ha : HasDerivAt (fun ε : ℝ => ε * (∫ x, T x)) (∫ x, T x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∫ x, T x)
    have hb : HasDerivAt (fun ε : ℝ => ε ^ 2 * ∫ x, Q x) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, Q x)
    have hab := ha.add hb
    simp only [add_zero] at hab
    exact hab
  rw [hfun]
  subst hT
  exact hfinal

end FieldVariation

section FieldStationarity

open MeasureTheory
open scoped ContDiff

/-- II.06.T04, the converse step (the argument of II.04.T02 on time and space): a continuous
function whose integral against every smooth function with compact support vanishes is zero. -/
theorem continuous_eq_zero_of_integral_mul_eq_zero (G : SpaceTime → ℝ) (hG : Continuous G)
    (h : ∀ g : SpaceTime → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, G x * g x = 0)
    (x : SpaceTime) : G x = 0 := by
  have hae : ∀ᵐ y ∂(volume : Measure SpaceTime), G y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable (fun g hg hgs => by
      rw [← h g hg hgs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [smul_eq_mul]; ring)
  have heq : G = fun _ => (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq (volume : Measure SpaceTime) hG continuous_const).mp hae
  rw [heq]

/-- II.06.T04, stationarity for general fields: for `a`, `ψ` of class `C²`, continuous `ρ` and
`C`, and `M` of class `C¹`, the first variation `δS_EM` vanishes for all variations `δa`, `δψ`
of class `C²` with compact support exactly when the two sourced equations hold at every point,
`-ρ_s ∇·X = γ ρ` and `ρ_s ∂ₜX + H ∇×Y = γ (C + ∇×M)`. With `maxwell_form` this gives the four
equations of II.06.C01 for a stationary pair. -/
theorem field_stationary_iff (ρs H γ : ℝ) (ρ : SpaceTime → ℝ) (C M a : Fin 3 → SpaceTime → ℝ)
    (ψ : SpaceTime → ℝ) (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (hρ : Continuous ρ) (hC : ∀ i, Continuous (C i)) (hM : ∀ i, ContDiff ℝ 1 (M i)) :
    (∀ (δa : Fin 3 → SpaceTime → ℝ) (δψ : SpaceTime → ℝ), (∀ i, ContDiff ℝ 2 (δa i)) →
        (∀ i, HasCompactSupport (δa i)) → ContDiff ℝ 2 δψ → HasCompactSupport δψ →
        HasDerivAt (fun ε : ℝ => ∫ x,
          (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + ε * δa j y)
              (fun y => ψ y + ε * δψ y) x
            - fieldLagrangian ρs H γ ρ C M a ψ x)) 0 0)
      ↔ ((∀ x, -ρs * fieldDiv (generatorX a ψ) x = γ * ρ x) ∧
        ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x
          = γ * (C i x + fieldCurl M i x)) := by
  have hX1 : ∀ i, ContDiff ℝ 1 (generatorX a ψ i) := generatorX_contDiff_one a ψ ha hψ
  have hY1 : ∀ i, ContDiff ℝ 1 (fieldCurl a i) := fieldCurl_contDiff_one a ha
  have hG0 : Continuous (fun x => -ρs * fieldDiv (generatorX a ψ) x - γ * ρ x) := by
    have d0 : Continuous (fieldDiv (generatorX a ψ)) := by
      rw [fieldDiv_def]
      exact ((pd_continuous _ (hX1 0)).add (pd_continuous _ (hX1 1))).add
        (pd_continuous _ (hX1 2))
    fun_prop
  have hGi : ∀ i, Continuous (fun x => -ρs * dTime (generatorX a ψ i) x
      - H * fieldCurl (fieldCurl a) i x + γ * (C i x + fieldCurl M i x)) := by
    intro i
    have t0 : Continuous (dTime (generatorX a ψ i)) := pd_continuous _ (hX1 i)
    have y0 := fieldCurl_continuous (fieldCurl a) hY1 i
    have m0 := fieldCurl_continuous M hM i
    have c0 := hC i
    fun_prop
  constructor
  · intro hstat
    have hzero0 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x - γ * ρ x = 0 := by
      refine continuous_eq_zero_of_integral_mul_eq_zero _ hG0 ?_
      intro g hg hgs
      have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hg 2
      have h1 := field_first_variation ρs H γ ρ C M a ψ ha hψ hρ hC hM (fun _ _ => 0) g
        (fun _ => contDiff_const) (fun _ => HasCompactSupport.zero) hg2 hgs
      have h2 := hstat (fun _ _ => 0) g (fun _ => contDiff_const)
        (fun _ => HasCompactSupport.zero) hg2 hgs
      have h3 := h1.unique h2
      simp only [mul_zero, add_zero] at h3
      exact h3
    have hzeroi : ∀ i x, -ρs * dTime (generatorX a ψ i) x
        - H * fieldCurl (fieldCurl a) i x + γ * (C i x + fieldCurl M i x) = 0 := by
      intro i
      refine continuous_eq_zero_of_integral_mul_eq_zero _ (hGi i) ?_
      intro g hg hgs
      have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hg 2
      have hc2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun y => (if j = i then (1 : ℝ) else 0) * g y) :=
        fun j => contDiff_const.mul hg2
      have hcs : ∀ j : Fin 3, HasCompactSupport (fun y => (if j = i then (1 : ℝ) else 0) * g y) :=
        fun j => HasCompactSupport.mul_left (f := fun _ => (if j = i then (1 : ℝ) else 0)) hgs
      have h1 := field_first_variation ρs H γ ρ C M a ψ ha hψ hρ hC hM
        (fun j y => (if j = i then (1 : ℝ) else 0) * g y) (fun _ => 0) hc2 hcs contDiff_const
        HasCompactSupport.zero
      have h2 := hstat (fun j y => (if j = i then (1 : ℝ) else 0) * g y) (fun _ => 0) hc2 hcs
        contDiff_const HasCompactSupport.zero
      have h3 := h1.unique h2
      rw [← h3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      fin_cases i <;> simp
    refine ⟨fun x => by linarith [hzero0 x], fun i x => by linarith [hzeroi i x]⟩
  · rintro ⟨h1, h2⟩ δa δψ hδa hδas hδψ hδψs
    have h := field_first_variation ρs H γ ρ C M a ψ ha hψ hρ hC hM δa δψ hδa hδas hδψ hδψs
    have e0 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x - γ * ρ x = 0 := fun x => by
      linarith [h1 x]
    have ei : ∀ i x, -ρs * dTime (generatorX a ψ i) x - H * fieldCurl (fieldCurl a) i x
        + γ * (C i x + fieldCurl M i x) = 0 := fun i x => by linarith [h2 i x]
    simp only [e0, ei, zero_mul, add_zero, integral_zero] at h
    exact h

/-- II.06.C01, as worded, for general fields: a stationary pair `(a, ψ)` of class `C²` (the
first variation of the functional vanishes for all variations of class `C²` with compact
support), with constants `ρ_s`, `H`, `γ` that are not zero, satisfies the four equations in the
Maxwell form, with `ε_s = ρ_s/γ²`, `κ = γ²/H` and `J_eff = C + ∇×M`. -/
theorem stationary_pair_maxwell_form (ρs H γ : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0) (hγ : γ ≠ 0)
    (ρ : SpaceTime → ℝ) (C M a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (hρ : Continuous ρ) (hC : ∀ i, Continuous (C i)) (hM : ∀ i, ContDiff ℝ 1 (M i))
    (hstat : ∀ (δa : Fin 3 → SpaceTime → ℝ) (δψ : SpaceTime → ℝ), (∀ i, ContDiff ℝ 2 (δa i)) →
        (∀ i, HasCompactSupport (δa i)) → ContDiff ℝ 2 δψ → HasCompactSupport δψ →
        HasDerivAt (fun ε : ℝ => ∫ x,
          (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + ε * δa j y)
              (fun y => ψ y + ε * δψ y) x
            - fieldLagrangian ρs H γ ρ C M a ψ x)) 0 0) :
    (∀ x, fieldDiv (electricField γ a ψ) x = ρ x / (ρs / γ ^ 2)) ∧
    (∀ x, fieldDiv (magneticField γ a) x = 0) ∧
    (∀ i x, fieldCurl (electricField γ a ψ) i x = -dTime (magneticField γ a i) x) ∧
    (∀ i x, fieldCurl (magneticField γ a) i x
      = γ ^ 2 / H * (C i x + fieldCurl M i x)
        + ρs / γ ^ 2 * (γ ^ 2 / H) * dTime (electricField γ a ψ i) x) := by
  obtain ⟨h1, h2⟩ := (field_stationary_iff ρs H γ ρ C M a ψ ha hψ hρ hC hM).mp hstat
  exact maxwell_form ρs H γ hρs hH hγ a ψ ha hψ ρ (fun i x => C i x + fieldCurl M i x) h1 h2

end FieldStationarity

/-! ## II.06.T03: the change of the functional under the freedom of the representation -/

section RepresentationChange

open MeasureTheory
open scoped ContDiff

/-- II.06.T03, the change of the integrand: under `a → a + ∇χ`, `ψ → ψ - ∂ₜχ` with `χ` of
class `C²`, the integrand of the functional changes by `γ (ρ ∂ₜχ + C·∇χ)`. -/
theorem lagrangian_change_under_representation (ρs H γ : ℝ) (ρ : SpaceTime → ℝ)
    (C M a : Fin 3 → SpaceTime → ℝ) (ψ χ : SpaceTime → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (hψ : Differentiable ℝ ψ) (hχ : ContDiff ℝ 2 χ) (x : SpaceTime) :
    fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y) (fun y => ψ y - dTime χ y) x
        - fieldLagrangian ρs H γ ρ C M a ψ x
      = γ * (ρ x * dTime χ x
        + (C 0 x * dSpace 0 χ x + C 1 x * dSpace 1 χ x + C 2 x * dSpace 2 χ x)) := by
  have hX := fun i => (representation_freedom a ψ χ ha hψ hχ i x).1
  have hY := fun i => (representation_freedom a ψ χ ha hψ hχ i x).2
  unfold fieldLagrangian
  rw [hX 0, hX 1, hX 2, hY 0, hY 1, hY 2]
  ring

/-- II.06.T03, the change of the functional: for `ρ` and `C` of class `C¹` and `χ` of class
`C²` with compact support, the functional changes by
`γ ∫ (ρ ∂ₜχ + C·∇χ) = -γ ∫ χ (∂ₜρ + ∇·C)`; the boundary terms vanish. -/
theorem functional_change_under_representation (ρs H γ : ℝ) (ρ : SpaceTime → ℝ)
    (C M a : Fin 3 → SpaceTime → ℝ) (ψ χ : SpaceTime → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (hψ : Differentiable ℝ ψ) (hρ : ContDiff ℝ 1 ρ) (hC : ∀ i, ContDiff ℝ 1 (C i))
    (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ) :
    ∫ x, (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
          (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x)
      = -γ * ∫ x, χ x * (dTime ρ x + fieldDiv C x) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have t := integralZero_total_derivative ρ χ hρ hχ1 hχs 0
  have s := fun i : Fin 3 => integralZero_total_derivative (C i) χ (hC i) hχ1 hχs i.succ
  have hz := ((t.add (s 0)).add (s 1)).add (s 2)
  have hcont : Continuous (fun x => χ x * (dTime ρ x + fieldDiv C x)) := by
    have c1 : Continuous (dTime ρ) := pd_continuous _ hρ
    have c2 : Continuous (fieldDiv C) := by
      rw [fieldDiv_def]
      exact ((pd_continuous _ (hC 0)).add (pd_continuous _ (hC 1))).add (pd_continuous _ (hC 2))
    exact hχ1.continuous.mul (c1.add c2)
  have hint : Integrable (fun x => χ x * (dTime ρ x + fieldDiv C x)) :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := fun x => dTime ρ x + fieldDiv C x) hχs)
  have hpoint : ∀ x, fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
        (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x
      = -γ * (χ x * (dTime ρ x + fieldDiv C x))
        + γ * (ρ x * pd 0 χ x + pd 0 ρ x * χ x
          + (C 0 x * pd (Fin.succ 0) χ x + pd (Fin.succ 0) (C 0) x * χ x)
          + (C 1 x * pd (Fin.succ 1) χ x + pd (Fin.succ 1) (C 1) x * χ x)
          + (C 2 x * pd (Fin.succ 2) χ x + pd (Fin.succ 2) (C 2) x * χ x)) := by
    intro x
    rw [lagrangian_change_under_representation ρs H γ ρ C M a ψ χ ha hψ hχ x]
    have ed : fieldDiv C x = pd (Fin.succ 0) (C 0) x + pd (Fin.succ 1) (C 1) x
        + pd (Fin.succ 2) (C 2) x := rfl
    have et : dTime ρ x = pd 0 ρ x := rfl
    have e0 : dTime χ x = pd 0 χ x := rfl
    have es : ∀ i : Fin 3, dSpace i χ x = pd i.succ χ x := fun i => rfl
    rw [ed, et, e0, es 0, es 1, es 2]
    ring
  simp only [hpoint]
  have hzc := hz.const_mul γ
  rw [integral_add (hint.const_mul (-γ)) hzc.1, hzc.2, add_zero, integral_const_mul]

/-- II.06.T03, the functional is unchanged exactly under continuity: for `γ ≠ 0` and `ρ`, `C`
of class `C¹`, the functional is unchanged by the replacement `a → a + ∇χ`, `ψ → ψ - ∂ₜχ` for
every `χ` of class `C²` with compact support exactly when the source data obey
`∂ₜρ + ∇·C = 0`. -/
theorem functional_unchanged_iff_continuity (ρs H γ : ℝ) (hγ : γ ≠ 0) (ρ : SpaceTime → ℝ)
    (C M a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (hψ : Differentiable ℝ ψ) (hρ : ContDiff ℝ 1 ρ) (hC : ∀ i, ContDiff ℝ 1 (C i)) :
    (∀ χ : SpaceTime → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
        ∫ x, (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
          (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x) = 0)
      ↔ ∀ x, dTime ρ x + fieldDiv C x = 0 := by
  have hG : Continuous (fun x => dTime ρ x + fieldDiv C x) := by
    have c1 : Continuous (dTime ρ) := pd_continuous _ hρ
    have c2 : Continuous (fieldDiv C) := by
      rw [fieldDiv_def]
      exact ((pd_continuous _ (hC 0)).add (pd_continuous _ (hC 1))).add (pd_continuous _ (hC 2))
    exact c1.add c2
  constructor
  · intro h
    refine continuous_eq_zero_of_integral_mul_eq_zero _ hG ?_
    intro g hg hgs
    have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hg 2
    have h1 := h g hg2 hgs
    rw [functional_change_under_representation ρs H γ ρ C M a ψ g ha hψ hρ hC hg2 hgs] at h1
    have h2 : ∫ x, g x * (dTime ρ x + fieldDiv C x) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hγ)
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  · intro h χ hχ hχs
    rw [functional_change_under_representation ρs H γ ρ C M a ψ χ ha hψ hρ hC hχ hχs]
    simp only [h, mul_zero, integral_zero]

end RepresentationChange

/-! ## Chapter 6: classical statistical mechanics -/

section StatisticsCompletion

open Finset

/-- II.08.C02 (3), the convergence for any finite number of levels: let the rates be positive
and in detailed balance at `β`, and let the weights be continuous for `t ≥ 0`, satisfy the rate
equation `ṗᵢ = ∑ⱼ (W_ij p_j - W_ji p_i)` for `t > 0`, and have sum one at the start. Then every
weight converges to the Gibbs weight `e^{-β Eᵢ}/Z` as the time grows without bound. (The proof
uses the quadratic functional `∑ᵢ (pᵢ - πᵢ)²/πᵢ`, which decays at least as `e^{-2κt}` with `κ`
the least of the numbers `W_ij π_j`; no sign of the weights is assumed.) -/
theorem solutions_converge_to_gibbs {ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → ι → ℝ)
    (E : ι → ℝ) (β : ℝ) (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i))
    (p : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (p i) (Set.Ici 0))
    (hp : ∀ i t, 0 < t → HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t)
    (hsum : ∑ i, p i 0 = 1) (i : ι) :
    Tendsto (p i) atTop (𝓝 (Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j))) := by
  classical
  set Z : ℝ := ∑ j, Real.exp (-β * E j) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  set π : ι → ℝ := fun j => Real.exp (-β * E j) / Z with hπdef
  have hπ : ∀ j, 0 < π j := fun j => div_pos (Real.exp_pos _) hZ
  have hπsum : ∑ j, π j = 1 := by
    simp only [hπdef]; rw [← Finset.sum_div, div_self hZ.ne']
  set K : ι → ι → ℝ := fun a b => W a b * π b with hKdef
  have hKsym : ∀ a b, K a b = K b a := by
    intro a b
    simp only [hKdef, hπdef]
    rw [← mul_div_assoc, ← mul_div_assoc, hdb a b]
  have hKpos : ∀ ab : ι × ι, 0 < K ab.1 ab.2 := fun ab => mul_pos (hW _ _) (hπ _)
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_lower_bound (fun ab : ι × ι => K ab.1 ab.2) hKpos
  -- the ratios to the Gibbs weights
  set x : ι → ℝ → ℝ := fun j t => p j t / π j with hxdef
  have hpx : ∀ j t, p j t = π j * x j t := fun j t => by
    simp only [hxdef]; field_simp [(hπ j).ne']
  have hrate : ∀ j t, ∑ l, (W j l * p l t - W l j * p j t) = ∑ l, K j l * (x l t - x j t) := by
    intro j t
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : W l j * π j = K j l := by rw [hKsym j l]
    rw [hpx l t, hpx j t]
    have : W l j * (π j * x j t) = K j l * x j t := by rw [← h1]; ring
    rw [this]; simp only [hKdef]; ring
  -- the sum of the weights is constant
  have htot : ∀ t, 0 ≤ t → ∑ j, p j t = 1 := by
    have hcont : ContinuousOn (fun t => ∑ j, p j t) (Set.Ici 0) :=
      continuousOn_finsetSum _ fun j _ => hc j
    have hder : ∀ t, 0 < t → HasDerivAt (fun t => ∑ j, p j t) 0 t := by
      intro t ht
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hp j t ht
      have e : ∑ j, ∑ l, (W j l * p l t - W l j * p j t) = 0 := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]; exact sub_self _
      rw [e] at h; exact h
    have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
    have hdiff : DifferentiableOn ℝ (fun t => ∑ j, p j t) (interior (Set.Ici (0 : ℝ))) := by
      rw [hint]; intro t ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun t => ∑ j, p j t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht => by
        rw [hint] at ht; rw [(hder t ht).deriv]
    have hanti : AntitoneOn (fun t => ∑ j, p j t) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun t ht => by
        rw [hint] at ht; rw [(hder t ht).deriv]
    intro t ht
    have h1 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h2 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only at h1 h2
    linarith
  -- the quadratic functional
  set V : ℝ → ℝ := fun t => ∑ j, π j * (x j t - 1) ^ 2 with hVdef
  have hxc : ∀ j, ContinuousOn (x j) (Set.Ici 0) := fun j => (hc j).div_const _
  have hVc : ContinuousOn V (Set.Ici 0) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (((hxc j).sub continuousOn_const).pow 2)
  have hxd : ∀ j t, 0 < t → HasDerivAt (x j) ((∑ l, K j l * (x l t - x j t)) / π j) t := by
    intro j t ht
    have := (hp j t ht).div_const (π j)
    rw [hrate j t] at this
    exact this
  have hVd : ∀ t, 0 < t → HasDerivAt V (-∑ a, ∑ b, K a b * (x a t - x b t) ^ 2) t := by
    intro t ht
    have h1 : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun s => π j * (x j s - 1) ^ 2)
        (2 * ((x j t - 1) * ∑ l, K j l * (x l t - x j t))) t := by
      intro j _
      have h := (((hxd j t ht).sub_const 1).pow 2).const_mul (π j)
      convert h using 1
      have := (hπ j).ne'
      field_simp
      ring
    have h2 := HasDerivAt.fun_sum h1
    convert h2 using 1
    have hd := dirichlet K hKsym (fun j => x j t)
    have hzero : ∑ j, ∑ l, K j l * (x l t - x j t) = 0 := by
      have e1 : ∑ j, ∑ l, K j l * (x l t - x j t)
          = ∑ j, ∑ l, K j l * x l t - ∑ j, ∑ l, K j l * x j t := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have e2 : ∑ j, ∑ l, K j l * x l t = ∑ j, ∑ l, K j l * x j t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hKsym l j]
      rw [e1, e2, sub_self]
    have e3 : ∑ j, 2 * ((x j t - 1) * ∑ l, K j l * (x l t - x j t))
        = 2 * (∑ j, x j t * ∑ l, K j l * (x l t - x j t))
          - 2 * ∑ j, ∑ l, K j l * (x l t - x j t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3, hd, hzero]; ring
  -- the lower bound of the Dirichlet form
  have hbound : ∀ t, 0 ≤ t → 2 * κ * V t ≤ ∑ a, ∑ b, K a b * (x a t - x b t) ^ 2 := by
    intro t ht
    have hm : ∑ j, π j * x j t = 1 := by
      rw [← htot t ht]; exact Finset.sum_congr rfl fun j _ => (hpx j t).symm
    have hV : V t = ∑ j, π j * x j t ^ 2 - 1 := by
      have : ∀ j, π j * (x j t - 1) ^ 2 = π j * x j t ^ 2 - 2 * (π j * x j t) + π j := fun j => by
        ring
      simp only [hVdef]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hπsum]; ring
    have hdouble : ∑ a, ∑ b, π a * π b * (x a t - x b t) ^ 2 = 2 * V t := by
      have e : ∀ a b, π a * π b * (x a t - x b t) ^ 2
          = π a * x a t ^ 2 * π b - 2 * (π a * x a t) * (π b * x b t) + π a * (π b * x b t ^ 2) :=
        fun a b => by ring
      simp_rw [e]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hm, hπsum]
      rw [hV]; ring
    have hπle : ∀ j, π j ≤ 1 := by
      intro j
      rw [← hπsum]
      exact Finset.single_le_sum (fun l _ => (hπ l).le) (Finset.mem_univ j)
    calc 2 * κ * V t = κ * ∑ a, ∑ b, π a * π b * (x a t - x b t) ^ 2 := by rw [hdouble]; ring
      _ = ∑ a, ∑ b, κ * (π a * π b) * (x a t - x b t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a, ∑ b, K a b * (x a t - x b t) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : π a * π b ≤ 1 := by
          have := mul_le_mul (hπle a) (hπle b) (hπ b).le zero_le_one
          simpa using this
        calc κ * (π a * π b) ≤ κ * 1 := mul_le_mul_of_nonneg_left h1 hκ.le
          _ = κ := mul_one κ
          _ ≤ K a b := hκle (a, b)
  -- decay of the functional
  have hdecay : ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-(2 * κ * t)) := by
    have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
    have hF : ∀ t, 0 < t → HasDerivAt (fun s => V s * Real.exp (2 * κ * s))
        ((-∑ a, ∑ b, K a b * (x a t - x b t) ^ 2) * Real.exp (2 * κ * t)
          + V t * (Real.exp (2 * κ * t) * (2 * κ))) t := by
      intro t ht
      have he : HasDerivAt (fun s => Real.exp (2 * κ * s)) (Real.exp (2 * κ * t) * (2 * κ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * κ)).exp
      exact (hVd t ht).mul he
    have hcontF : ContinuousOn (fun s => V s * Real.exp (2 * κ * s)) (Set.Ici 0) :=
      hVc.mul (Continuous.continuousOn (by fun_prop))
    have hanti : AntitoneOn (fun s => V s * Real.exp (2 * κ * s)) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcontF ?_ ?_
      · rw [hint]; intro t ht
        exact (hF t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [hint] at ht
        rw [(hF t ht).deriv]
        have b := hbound t (le_of_lt ht)
        have pe := Real.exp_pos (2 * κ * t)
        nlinarith
    intro t ht
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    have pe := Real.exp_pos (2 * κ * t)
    have e : Real.exp (-(2 * κ * t)) = (Real.exp (2 * κ * t))⁻¹ := Real.exp_neg _
    rw [e, ← div_eq_mul_inv, le_div_iff₀ pe]; exact h
  -- each weight is close to its Gibbs weight
  have hV0 : 0 ≤ V 0 := Finset.sum_nonneg fun j _ => mul_nonneg (hπ j).le (sq_nonneg _)
  have hclose : ∀ t, 0 ≤ t → |p i t - π i| ≤ Real.sqrt (V 0) * Real.exp (-(κ * t)) := by
    intro t ht
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    have h1 : (p i t - π i) ^ 2 ≤ π i * (x i t - 1) ^ 2 := by
      rw [hpx i t]
      have : (π i * x i t - π i) ^ 2 = π i * (π i * (x i t - 1) ^ 2) := by ring
      rw [this]
      have hle : π i ≤ 1 := by
        rw [← hπsum]
        exact Finset.single_le_sum (fun l _ => (hπ l).le) (Finset.mem_univ i)
      have hnn : 0 ≤ π i * (x i t - 1) ^ 2 := mul_nonneg (hπ i).le (sq_nonneg _)
      nlinarith
    have h2 : π i * (x i t - 1) ^ 2 ≤ V t :=
      Finset.single_le_sum (f := fun j => π j * (x j t - 1) ^ 2)
        (fun j _ => mul_nonneg (hπ j).le (sq_nonneg _)) (Finset.mem_univ i)
    have h3 : (Real.sqrt (V 0) * Real.exp (-(κ * t))) ^ 2 = V 0 * Real.exp (-(2 * κ * t)) := by
      rw [mul_pow, Real.sq_sqrt hV0, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [h3]
    exact h1.trans (h2.trans (hdecay t ht))
  have hlim : Tendsto (fun t : ℝ => Real.sqrt (V 0) * Real.exp (-(κ * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => κ * t) atTop atTop := tendsto_id.const_mul_atTop hκ
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul (Real.sqrt (V 0))
  have hsq : Tendsto (fun t => p i t - π i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact hclose t ht
  have hfin := hsq.add_const (π i)
  simp only [sub_add_cancel, zero_add] at hfin
  exact hfin

/-- II.08.C03, the conductance: with the downward rates `b₁`, `b₂` fixed and the upward rates
`a_r = b_r e^{-Δ/T_r}`, the heat current `Q̇₁` of the two-level contact, as a function of the
temperature `T₁` of the first reservoir, has at `T₁ = T₂ = T` the derivative
`G = Δ² b₁ b₂ β² e^{-βΔ} / (a₁ + a₂ + b₁ + b₂)` with `β = 1/T`, and `G > 0`. -/
theorem two_level_conductance (Δ b₁ b₂ T : ℝ) (hΔ : 0 < Δ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hT : 0 < T) :
    HasDerivAt (fun T₁ : ℝ => Δ * b₁ * b₂ * (Real.exp (-(1 / T₁ * Δ)) - Real.exp (-(1 / T * Δ)))
        / (b₁ * Real.exp (-(1 / T₁ * Δ)) + b₂ * Real.exp (-(1 / T * Δ)) + b₁ + b₂))
      (Δ ^ 2 * b₁ * b₂ * (1 / T) ^ 2 * Real.exp (-(1 / T * Δ))
        / (b₁ * Real.exp (-(1 / T * Δ)) + b₂ * Real.exp (-(1 / T * Δ)) + b₁ + b₂)) T ∧
    0 < Δ ^ 2 * b₁ * b₂ * (1 / T) ^ 2 * Real.exp (-(1 / T * Δ))
        / (b₁ * Real.exp (-(1 / T * Δ)) + b₂ * Real.exp (-(1 / T * Δ)) + b₁ + b₂) := by
  have hTne : T ≠ 0 := hT.ne'
  have hden : 0 < b₁ * Real.exp (-(1 / T * Δ)) + b₂ * Real.exp (-(1 / T * Δ)) + b₁ + b₂ := by
    have := Real.exp_pos (-(1 / T * Δ))
    positivity
  refine ⟨?_, by have := Real.exp_pos (-(1 / T * Δ)); positivity⟩
  have hinv : HasDerivAt (fun T₁ : ℝ => -(1 / T₁ * Δ)) (Δ / T ^ 2) T := by
    have h := ((hasDerivAt_inv hTne).mul_const Δ).neg
    convert h using 1
    · funext y; simp [one_div]
    · field_simp
  have hexp : HasDerivAt (fun T₁ : ℝ => Real.exp (-(1 / T₁ * Δ)))
      (Real.exp (-(1 / T * Δ)) * (Δ / T ^ 2)) T := hinv.exp
  have hnum : HasDerivAt
      (fun T₁ : ℝ => Δ * b₁ * b₂ * (Real.exp (-(1 / T₁ * Δ)) - Real.exp (-(1 / T * Δ))))
      (Δ * b₁ * b₂ * (Real.exp (-(1 / T * Δ)) * (Δ / T ^ 2))) T :=
    (hexp.sub_const _).const_mul _
  have hdenD : HasDerivAt
      (fun T₁ : ℝ => b₁ * Real.exp (-(1 / T₁ * Δ)) + b₂ * Real.exp (-(1 / T * Δ)) + b₁ + b₂)
      (b₁ * (Real.exp (-(1 / T * Δ)) * (Δ / T ^ 2))) T :=
    (((hexp.const_mul b₁).add_const _).add_const _).add_const _
  have h := hnum.div hdenD hden.ne'
  convert h using 1
  field_simp
  ring

/-- II.08.C06 (3), the occupations of zero rate: let `φ j`, for `j` in a finite set, be
functions of the label that are conserved in every collision that occurs, and suppose that every
function conserved in every collision is a linear combination of them. Then for positive
occupations the rate `∑ₐ ln fₐ Cₐ[f]` of `∑ f ln f` is zero exactly when
`fₐ = exp (∑ⱼ cⱼ φⱼ(a))` for some coefficients. -/
theorem zero_rate_iff_equilibrium_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c)
    (hw : ∀ a b c d, 0 ≤ w a b c d) (hf : ∀ a, 0 < f a) (φ : κ → ι → ℝ)
    (hφ : ∀ j a b c d, w a b c d ≠ 0 → φ j a + φ j b = φ j c + φ j d)
    (honly : ∀ ψ : ι → ℝ, (∀ a b c d, w a b c d ≠ 0 → ψ a + ψ b = ψ c + ψ d) →
      ∃ c : κ → ℝ, ∀ a, ψ a = ∑ j, c j * φ j a) :
    ∑ a, Real.log (f a) * collisionTerm w f a = 0
      ↔ ∃ c : κ → ℝ, ∀ a, f a = Real.exp (∑ j, c j * φ j a) := by
  constructor
  · intro h0
    have hinv : ∀ a b c d, w a b c d ≠ 0 →
        Real.log (f a) + Real.log (f b) = Real.log (f c) + Real.log (f d) := by
      intro a b c d hne
      have hpos : 0 < w a b c d := lt_of_le_of_ne (hw a b c d) (Ne.symm hne)
      have := h_equality w f hs1 hs2 hw hf h0 a b c d hpos
      rw [← Real.log_mul (hf a).ne' (hf b).ne', ← Real.log_mul (hf c).ne' (hf d).ne', this]
    obtain ⟨c, hc⟩ := honly (fun a => Real.log (f a)) hinv
    exact ⟨c, fun a => by rw [← hc a, Real.exp_log (hf a)]⟩
  · rintro ⟨c, hc⟩
    refine collision_keeps w f (fun a => Real.log (f a)) hs1 hs2 ?_
    intro a b c' d hne
    simp only [hc, Real.log_exp]
    have : ∀ j, c j * φ j a + c j * φ j b = c j * φ j c' + c j * φ j d := fun j => by
      rw [← mul_add, ← mul_add, hφ j a b c' d hne]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => this j

/-- II.08.C06 (3), the last clause: for strictly positive occupations the rate of `∑ f ln f`
is zero exactly when the occupation is stationary, `Cₐ[f] = 0` for every label. -/
theorem zero_rate_iff_stationary {ι : Type*} [Fintype ι]
    (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c)
    (hw : ∀ a b c d, 0 ≤ w a b c d) (hf : ∀ a, 0 < f a) :
    ∑ a, Real.log (f a) * collisionTerm w f a = 0 ↔ ∀ a, collisionTerm w f a = 0 := by
  constructor
  · intro h0 a
    refine stationary_of_products_equal w f (fun a b c d hne => ?_) a
    exact h_equality w f hs1 hs2 hw hf h0 a b c d (lt_of_le_of_ne (hw a b c d) (Ne.symm hne))
  · intro h
    exact Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]

end StatisticsCompletion

/-! ## II.08.C04, II.08.C05 and II.10.X01: readings in the models -/

section ModelReadings

open MeasureTheory

/-- II.08.C05, the rate of the mean place in the model: carriers hop on the sites `j s` of a
line, to the right at the rate `k_r` and to the left at the rate `k_l`, so that the weights of
the sites change at the rates `k_r p_{j-1} + k_l p_{j+1} - (k_r + k_l) p_j`. For weights with
sum one and a mean place (the weights need not have finite support), the mean place
`∑ j s p_j` of a carrier changes at the rate `s (k_r - k_l)`. -/
theorem mean_place_rate_summable (kr kl s : ℝ) (p : ℤ → ℝ) (hp : Summable p)
    (hjp : Summable fun j : ℤ => (j : ℝ) * p j) (hsum : ∑' j, p j = 1) :
    ∑' j : ℤ, s * (j : ℝ) * (kr * p (j - 1) + kl * p (j + 1) - (kr + kl) * p j)
      = s * (kr - kl) := by
  set m : ℝ := ∑' j : ℤ, (j : ℝ) * p j with hm
  have h0 : HasSum (fun j : ℤ => (j : ℝ) * p j) m := hjp.hasSum
  have h1 : HasSum p 1 := by rw [← hsum]; exact hp.hasSum
  have hplus : HasSum (fun j : ℤ => (j : ℝ) * p (j - 1)) (m + 1) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) + 1) * p i) (m + 1) := by
      have := h0.add h1
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.subRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.subRight]
  have hminus : HasSum (fun j : ℤ => (j : ℝ) * p (j + 1)) (m - 1) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) - 1) * p i) (m - 1) := by
      have := h0.sub h1
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.addRight]
  have hall := ((hplus.mul_left (s * kr)).add (hminus.mul_left (s * kl))).sub
    (h0.mul_left (s * (kr + kl)))
  have hfun : (fun j : ℤ => s * (j : ℝ) * (kr * p (j - 1) + kl * p (j + 1) - (kr + kl) * p j))
      = fun j : ℤ => s * kr * ((j : ℝ) * p (j - 1)) + s * kl * ((j : ℝ) * p (j + 1))
        - s * (kr + kl) * ((j : ℝ) * p j) := by
    funext j; ring
  rw [hfun, hall.tsum_eq]
  ring

/-- II.08.C04 (3), the spreading along one direction: for one carrier that hops on the sites
`j s` of a line at the rate `k` in each direction, without reservoirs, the weights change at the
rates `k p_{j-1} + k p_{j+1} - 2 k p_j`; for weights with sum one and finite first and second
moments, the mean square place `∑ (j s)² p_j` changes at the rate `2 k s² = 2 D`. (In three
dimensions the three directions add to `6 D`.) -/
theorem mean_square_place_rate (k s : ℝ) (p : ℤ → ℝ) (hp : Summable p)
    (hjp : Summable fun j : ℤ => (j : ℝ) * p j)
    (hjjp : Summable fun j : ℤ => (j : ℝ) ^ 2 * p j) (hsum : ∑' j, p j = 1) :
    ∑' j : ℤ, (s * (j : ℝ)) ^ 2 * (k * p (j - 1) + k * p (j + 1) - 2 * k * p j)
      = 2 * k * s ^ 2 := by
  set m₁ : ℝ := ∑' j : ℤ, (j : ℝ) * p j with hm₁
  set m₂ : ℝ := ∑' j : ℤ, (j : ℝ) ^ 2 * p j with hm₂
  have h0 : HasSum (fun j : ℤ => (j : ℝ) * p j) m₁ := hjp.hasSum
  have h2 : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * p j) m₂ := hjjp.hasSum
  have h1 : HasSum p 1 := by rw [← hsum]; exact hp.hasSum
  have hplus : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * p (j - 1)) (m₂ + 2 * m₁ + 1) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) + 1) ^ 2 * p i) (m₂ + 2 * m₁ + 1) := by
      have := (h2.add (h0.mul_left 2)).add h1
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.subRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.subRight]
  have hminus : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * p (j + 1)) (m₂ - 2 * m₁ + 1) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) - 1) ^ 2 * p i) (m₂ - 2 * m₁ + 1) := by
      have := (h2.sub (h0.mul_left 2)).add h1
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.addRight]
  have hall := ((hplus.mul_left (s ^ 2 * k)).add (hminus.mul_left (s ^ 2 * k))).sub
    (h2.mul_left (s ^ 2 * (2 * k)))
  have hfun : (fun j : ℤ => (s * (j : ℝ)) ^ 2 * (k * p (j - 1) + k * p (j + 1) - 2 * k * p j))
      = fun j : ℤ => s ^ 2 * k * ((j : ℝ) ^ 2 * p (j - 1)) + s ^ 2 * k * ((j : ℝ) ^ 2 * p (j + 1))
        - s ^ 2 * (2 * k) * ((j : ℝ) ^ 2 * p j) := by
    funext j; ring
  rw [hfun, hall.tsum_eq]
  ring

/-- II.10.X01, a flow induces a step on cells of equal volume: let `φ` be a measurable
bijection of the space of states that keeps the measure `μ`, and let finitely many measurable
cells, pairwise disjoint, cover the space and have one finite positive volume `v`. With the
density uniform inside each cell before the step, the fraction of the cell `j` that is carried
into the cell `i` is `A i j = μ (C j ∩ φ⁻¹ C i) / v`; these numbers are not negative and have all
row sums and all column sums one, so they are a step in the sense of P1. -/
theorem flow_induces_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}
    [Fintype ι] (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C)) (hcover : ⋃ i, C i = Set.univ)
    (v : ENNReal) (hv0 : v ≠ 0) (hvtop : v ≠ ⊤) (hvol : ∀ i, μ (C i) = v)
    (φ : Ω ≃ᵐ Ω) (hφ : MeasurePreserving φ μ μ) :
    (∀ i j, 0 ≤ (μ (C j ∩ φ ⁻¹' C i)).toReal / v.toReal) ∧
    (∀ i, ∑ j, (μ (C j ∩ φ ⁻¹' C i)).toReal / v.toReal = 1) ∧
    (∀ j, ∑ i, (μ (C j ∩ φ ⁻¹' C i)).toReal / v.toReal = 1) := by
  have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
  have hfin : ∀ i j, μ (C j ∩ φ ⁻¹' C i) ≠ ⊤ := fun i j =>
    ne_top_of_le_ne_top (by rw [hvol j]; exact hvtop) (measure_mono Set.inter_subset_left)
  have hpre : ∀ i, MeasurableSet (φ ⁻¹' C i) := fun i => φ.measurable (hC i)
  refine ⟨fun i j => div_nonneg ENNReal.toReal_nonneg hvpos.le, fun i => ?_, fun j => ?_⟩
  · -- the cells cover the preimage of the cell `i`
    have hsum : ∑ j, μ (C j ∩ φ ⁻¹' C i) = v := by
      rw [← measure_biUnion_finset (μ := μ)
        (fun a _ b _ hab => (hdisj hab).mono Set.inter_subset_left Set.inter_subset_left)
        (fun j _ => (hC j).inter (hpre i))]
      simp only [Finset.mem_univ, Set.iUnion_true]
      rw [← Set.iUnion_inter, hcover, Set.univ_inter,
        hφ.measure_preimage (hC i).nullMeasurableSet, hvol i]
    rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun j _ => hfin i j), hsum, div_self hvpos.ne']
  · -- the preimages of the cells cover the cell `j`
    have hsum : ∑ i, μ (C j ∩ φ ⁻¹' C i) = v := by
      rw [← measure_biUnion_finset (μ := μ)
        (fun a _ b _ hab =>
          ((hdisj hab).preimage φ).mono Set.inter_subset_right Set.inter_subset_right)
        (fun i _ => (hC j).inter (hpre i))]
      simp only [Finset.mem_univ, Set.iUnion_true]
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, hcover, Set.preimage_univ, Set.inter_univ,
        hvol j]
    rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun i _ => hfin i j), hsum, div_self hvpos.ne']

end ModelReadings

/-! ## Chapter 7a and II.10.C10: the entropy of the Gibbs weights as a function of the
parameter -/

section EntropyResponse

open Finset

variable {ι : Type*}

/-- II.09.T03, `∂S/∂β = -β Var(E)`, for finitely many levels: the entropy `-∑ pᵢ ln pᵢ` of the
Gibbs weights, as a function of the parameter, has the derivative `-β Var(E)`, with the variance
`M₂/Z - (M₁/Z)²` of the energy in the Gibbs weights. -/
theorem gibbs_entropy_parameter_derivative (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (β : ℝ) :
    HasDerivAt
      (fun b => ∑ i ∈ s, Real.negMulLog (Real.exp (-b * E i) / levelMoment s E 0 b))
      (-(β * (levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2))) β := by
  have heq : (fun b => ∑ i ∈ s, Real.negMulLog (Real.exp (-b * E i) / levelMoment s E 0 b))
      = fun b => b * (levelMoment s E 1 b / levelMoment s E 0 b)
        + Real.log (levelMoment s E 0 b) := by
    funext b
    have h := gibbs_entropy_eq s hs E b
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog]; ring
  rw [heq]
  obtain ⟨-, hL, hU, -, -⟩ := finite_levels_assembled s hs E β
  have h : HasDerivAt (fun b => b * (levelMoment s E 1 b / levelMoment s E 0 b)
        + Real.log (levelMoment s E 0 b))
      (1 * (levelMoment s E 1 β / levelMoment s E 0 β)
        + β * (-(levelMoment s E 2 β / levelMoment s E 0 β
          - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2))
        + -(levelMoment s E 1 β / levelMoment s E 0 β)) β :=
    ((hasDerivAt_id' β).mul hU).add hL
  convert h using 1
  ring

/-- II.09.T03, the heat capacity is a variance: for finitely many levels and `T ≠ 0` the mean
energy `U` of the Gibbs weights at `β = 1/T`, as a function of the temperature, has the
derivative `Var(E)/T²`, which is not negative. -/
theorem heat_capacity_is_variance (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (T : ℝ)
    (hT : T ≠ 0) :
    HasDerivAt (fun τ : ℝ => levelMoment s E 1 (1 / τ) / levelMoment s E 0 (1 / τ))
      ((levelMoment s E 2 (1 / T) / levelMoment s E 0 (1 / T)
        - (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T)) ^ 2) / T ^ 2) T ∧
    0 ≤ (levelMoment s E 2 (1 / T) / levelMoment s E 0 (1 / T)
        - (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T)) ^ 2) / T ^ 2 := by
  obtain ⟨-, -, hU, -, hnn⟩ := finite_levels_assembled s hs E (1 / T)
  refine ⟨?_, div_nonneg hnn (sq_nonneg T)⟩
  have h := temperature_derivative
    (fun b => levelMoment s E 1 b / levelMoment s E 0 b) _ T hT hU
  convert h using 1
  field_simp

/-- II.09.T03, `T ∂S/∂T = ∂U/∂T`: for finitely many levels and `T ≠ 0` the entropy of the Gibbs
weights at `β = 1/T`, as a function of the temperature, has the derivative `Var(E)/T³`; so `T`
times it is the derivative `Var(E)/T²` of the mean energy (`heat_capacity_is_variance`). -/
theorem entropy_temperature_derivative (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (T : ℝ)
    (hT : T ≠ 0) :
    HasDerivAt
      (fun τ : ℝ => ∑ i ∈ s, Real.negMulLog (Real.exp (-(1 / τ) * E i) / levelMoment s E 0 (1 / τ)))
      ((levelMoment s E 2 (1 / T) / levelMoment s E 0 (1 / T)
        - (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T)) ^ 2) / T ^ 3) T ∧
    T * ((levelMoment s E 2 (1 / T) / levelMoment s E 0 (1 / T)
        - (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T)) ^ 2) / T ^ 3)
      = (levelMoment s E 2 (1 / T) / levelMoment s E 0 (1 / T)
        - (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T)) ^ 2) / T ^ 2 := by
  refine ⟨?_, by field_simp⟩
  have h := temperature_derivative
    (fun b => ∑ i ∈ s, Real.negMulLog (Real.exp (-b * E i) / levelMoment s E 0 b)) _ T hT
    (gibbs_entropy_parameter_derivative s hs E (1 / T))
  convert h using 1
  field_simp

end EntropyResponse

section LimitingEntropy

open Finset

variable {ι : Type*} [Fintype ι]

/-- II.10.C10: the entropy of the Gibbs weights of the levels `E` at the parameter `β`. -/
noncomputable def gibbsEntropy (E : ι → ℝ) (β : ℝ) : ℝ :=
  shannon fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

/-- II.10.C10: the entropy of the Gibbs weights written with the moment of order nought. -/
theorem gibbsEntropy_eq_moment (E : ι → ℝ) :
    gibbsEntropy E = fun β => ∑ i ∈ (Finset.univ : Finset ι),
      Real.negMulLog (Real.exp (-β * E i) / levelMoment Finset.univ E 0 β) := by
  funext β
  simp [gibbsEntropy, shannon, levelMoment]

/-- II.10.C10, the derivative of the entropy in the parameter: `-β Var(E)`. -/
theorem gibbsEntropy_hasDerivAt [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (gibbsEntropy E)
      (-(β * (levelMoment Finset.univ E 2 β / levelMoment Finset.univ E 0 β
        - (levelMoment Finset.univ E 1 β / levelMoment Finset.univ E 0 β) ^ 2))) β := by
  rw [gibbsEntropy_eq_moment]
  exact gibbs_entropy_parameter_derivative Finset.univ Finset.univ_nonempty E β

/-- II.10.C10, the continuity of the entropy of the Gibbs weights in the parameter. -/
theorem gibbsEntropy_continuous [Nonempty ι] (E : ι → ℝ) : Continuous (gibbsEntropy E) :=
  continuous_iff_continuousAt.mpr fun β => (gibbsEntropy_hasDerivAt E β).continuousAt

/-- II.10.C10: at the parameter zero (the limit of large temperature) the Gibbs weights are
equal and their entropy is `ln n`, with `n` the number of levels. -/
theorem gibbsEntropy_zero [Nonempty ι] (E : ι → ℝ) :
    gibbsEntropy E 0 = Real.log (Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [gibbsEntropy, shannon, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Real.negMulLog, one_div, Real.log_inv]
  field_simp

/-- II.10.C10, monotonicity: when the levels are not all equal the entropy of the Gibbs weights
decreases strictly as the parameter `β ≥ 0` grows, that is, it increases strictly with the
temperature. -/
theorem gibbsEntropy_strictAntiOn [Nonempty ι] (E : ι → ℝ) (hE : ∃ i j, E i ≠ E j) :
    StrictAntiOn (gibbsEntropy E) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (gibbsEntropy_continuous E).continuousOn ?_
  intro β hβ
  rw [interior_Ici] at hβ
  rw [(gibbsEntropy_hasDerivAt E β).deriv]
  obtain ⟨i, j, hij⟩ := hE
  have hv := variance_pos Finset.univ E β ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
  have : 0 < β * (levelMoment Finset.univ E 2 β / levelMoment Finset.univ E 0 β
        - (levelMoment Finset.univ E 1 β / levelMoment Finset.univ E 0 β) ^ 2) :=
    mul_pos hβ hv
  linarith

/-- II.10.C10, in the temperature: for levels not all equal the entropy of the Gibbs weights at
`β = 1/T` is continuous and strictly increasing in `T > 0`, and tends to `ln n` as the temperature
grows without bound. -/
theorem gibbsEntropy_in_temperature [Nonempty ι] (E : ι → ℝ) (hE : ∃ i j, E i ≠ E j) :
    ContinuousOn (fun T : ℝ => gibbsEntropy E (1 / T)) (Set.Ioi 0) ∧
    StrictMonoOn (fun T : ℝ => gibbsEntropy E (1 / T)) (Set.Ioi 0) ∧
    Tendsto (fun T : ℝ => gibbsEntropy E (1 / T)) atTop (𝓝 (Real.log (Fintype.card ι))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (gibbsEntropy_continuous E).comp_continuousOn ?_
    exact continuousOn_const.div continuousOn_id fun T hT => (Set.mem_Ioi.mp hT).ne'
  · intro T₁ h₁ T₂ h₂ h12
    have h₁' : (0 : ℝ) < T₁ := h₁
    have h₂' : (0 : ℝ) < T₂ := h₂
    refine gibbsEntropy_strictAntiOn E hE (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) ?_
    exact one_div_lt_one_div_of_lt h₁' h12
  · rw [← gibbsEntropy_zero E]
    have h0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
    exact ((gibbsEntropy_continuous E).tendsto 0).comp h0

/-- II.10.C10, the limit at zero temperature, in the notation of this section: the entropy of
the Gibbs weights tends to `ln g`, with `g` the multiplicity of the lowest level `E₀`. -/
theorem gibbsEntropy_tendsto_log_multiplicity [DecidableEq ι] (E : ι → ℝ) (E₀ : ℝ)
    (hmin : ∀ i, E₀ ≤ E i) (h0 : ∃ i, E i = E₀) :
    Tendsto (gibbsEntropy E) atTop
      (𝓝 (Real.log ((Finset.univ.filter fun i => E i = E₀).card : ℝ))) := by
  rw [gibbsEntropy_eq_moment]
  obtain ⟨i, hi⟩ := h0
  have h := gibbs_entropy_tendsto_log_multiplicity Finset.univ E E₀ (fun i _ => hmin i)
    ⟨i, Finset.mem_univ i, hi⟩
  convert h using 4

/-- II.10.C10, the values of the entropy at positive temperatures: for levels not all equal,
with lowest level `E₀` of multiplicity `g`, a number `y` is the entropy of the Gibbs weights at
some parameter `β > 0` exactly when `ln g < y < ln n`; and then at exactly one. -/
theorem gibbsEntropy_values [Nonempty ι] [DecidableEq ι] (E : ι → ℝ) (E₀ : ℝ)
    (hmin : ∀ i, E₀ ≤ E i) (h0 : ∃ i, E i = E₀) (hex : ∃ i, E₀ < E i) (y : ℝ) :
    ((∃ β : ℝ, 0 < β ∧ gibbsEntropy E β = y)
      ↔ Real.log ((Finset.univ.filter fun i => E i = E₀).card : ℝ) < y
        ∧ y < Real.log (Fintype.card ι)) ∧
    ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → gibbsEntropy E β₁ = y → gibbsEntropy E β₂ = y → β₁ = β₂ := by
  have hE : ∃ i j, E i ≠ E j := by
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := hex
    exact ⟨i, j, by rw [hi]; exact hj.ne⟩
  have hanti := gibbsEntropy_strictAntiOn E hE
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨?_, ?_⟩
    · exact gibbs_entropy_gt_log_ground E β E₀ hβ.le hmin h0 hex
    · rw [← gibbsEntropy_zero E]
      exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hβ.le) hβ
  · rintro ⟨hlow, hhigh⟩
    have hlim := gibbsEntropy_tendsto_log_multiplicity E E₀ hmin h0
    have hev : ∀ᶠ β in atTop, gibbsEntropy E β < y := hlim.eventually (gt_mem_nhds hlow)
    obtain ⟨B, hB, hBpos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    have hivt := intermediate_value_Icc' hBpos.le
      ((gibbsEntropy_continuous E).continuousOn (s := Set.Icc 0 B))
    have hy : y ∈ Set.Icc (gibbsEntropy E B) (gibbsEntropy E 0) := by
      rw [gibbsEntropy_zero E]
      exact ⟨hB.le, hhigh.le⟩
    obtain ⟨β, hβmem, hβ⟩ := hivt hy
    refine ⟨β, lt_of_le_of_ne hβmem.1 ?_, hβ⟩
    intro h
    rw [← h, gibbsEntropy_zero E] at hβ
    exact hhigh.ne' hβ
  · intro β₁ β₂ h₁ h₂ e₁ e₂
    exact hanti.injOn (Set.mem_Ici.mpr h₁.le) (Set.mem_Ici.mpr h₂.le) (e₁.trans e₂.symm)

/-- II.10.C10, equal multiplicities: for two sets of `n` levels, neither with all levels equal,
whose lowest levels have the same multiplicity, a change at constant entropy from the first at a
positive temperature ends in the second at a positive temperature, and at exactly one. -/
theorem constant_entropy_change_same_multiplicity [Nonempty ι] [DecidableEq ι]
    (E₁ E₂ : ι → ℝ) (m₁ m₂ : ℝ) (hmin₁ : ∀ i, m₁ ≤ E₁ i) (h0₁ : ∃ i, E₁ i = m₁)
    (hex₁ : ∃ i, m₁ < E₁ i) (hmin₂ : ∀ i, m₂ ≤ E₂ i) (h0₂ : ∃ i, E₂ i = m₂)
    (hex₂ : ∃ i, m₂ < E₂ i)
    (hg : (Finset.univ.filter fun i => E₁ i = m₁).card
      = (Finset.univ.filter fun i => E₂ i = m₂).card)
    (β : ℝ) (hβ : 0 < β) :
    ∃! β' : ℝ, 0 < β' ∧ gibbsEntropy E₂ β' = gibbsEntropy E₁ β := by
  have h1 := (gibbsEntropy_values E₁ m₁ hmin₁ h0₁ hex₁ (gibbsEntropy E₁ β)).1.mp ⟨β, hβ, rfl⟩
  have h2 := gibbsEntropy_values E₂ m₂ hmin₂ h0₂ hex₂ (gibbsEntropy E₁ β)
  rw [hg] at h1
  obtain ⟨β', hβ', he⟩ := h2.1.mpr h1
  exact ⟨β', ⟨hβ', he⟩, fun b hb => h2.2 b β' hb.1 hβ' hb.2 he⟩

/-- II.10.C10, a larger multiplicity at the end: if the lowest level of the second set has a
larger multiplicity `g₂ > g₁`, there is exactly one positive starting temperature of the first
from which the change at constant entropy has the entropy `ln g₂`; from it the end state is the
limit in which the temperature of the second tends to zero: the entropy of the second is above
`ln g₂` at every parameter and tends to it. -/
theorem constant_entropy_change_reaches_limit [Nonempty ι] [DecidableEq ι]
    (E₁ E₂ : ι → ℝ) (m₁ m₂ : ℝ) (hmin₁ : ∀ i, m₁ ≤ E₁ i) (h0₁ : ∃ i, E₁ i = m₁)
    (hex₁ : ∃ i, m₁ < E₁ i) (hmin₂ : ∀ i, m₂ ≤ E₂ i) (h0₂ : ∃ i, E₂ i = m₂)
    (hex₂ : ∃ i, m₂ < E₂ i)
    (hg : (Finset.univ.filter fun i => E₁ i = m₁).card
      < (Finset.univ.filter fun i => E₂ i = m₂).card) :
    (∃! β : ℝ, 0 < β ∧ gibbsEntropy E₁ β
        = Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ)) ∧
    (∀ β' : ℝ, 0 ≤ β' →
      Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ) < gibbsEntropy E₂ β') ∧
    Tendsto (gibbsEntropy E₂) atTop
      (𝓝 (Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ))) := by
  have hg1pos : 0 < (Finset.univ.filter fun i => E₁ i = m₁).card := by
    obtain ⟨i, hi⟩ := h0₁
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hg2lt : (Finset.univ.filter fun i => E₂ i = m₂).card < Fintype.card ι := by
    obtain ⟨j, hj⟩ := hex₂
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, Finset.mem_univ j, hj.ne'⟩)
  have hlow : Real.log ((Finset.univ.filter fun i => E₁ i = m₁).card : ℝ)
      < Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hg1pos) (by exact_mod_cast hg)
  have hhigh : Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ)
      < Real.log (Fintype.card ι) :=
    Real.log_lt_log (by exact_mod_cast hg1pos.trans hg) (by exact_mod_cast hg2lt)
  have h1 := gibbsEntropy_values E₁ m₁ hmin₁ h0₁ hex₁
    (Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ))
  obtain ⟨β, hβ, he⟩ := h1.1.mpr ⟨hlow, hhigh⟩
  exact ⟨⟨β, ⟨hβ, he⟩, fun b hb => h1.2 b β hb.1 hβ hb.2 he⟩,
    fun β' hβ' => gibbs_entropy_gt_log_ground E₂ β' m₂ hβ' hmin₂ h0₂ hex₂,
    gibbsEntropy_tendsto_log_multiplicity E₂ m₂ hmin₂ h0₂⟩

/-- II.10.C10, between two given members: the limiting entropy `ln g₂` of the second set is the
entropy of the first at some positive temperature exactly when the multiplicity increases,
`g₁ < g₂`. So the limit is reached from no positive starting temperature exactly when the
multiplicity does not increase. -/
theorem limit_reached_iff_multiplicity_increases [Nonempty ι] [DecidableEq ι]
    (E₁ E₂ : ι → ℝ) (m₁ m₂ : ℝ) (hmin₁ : ∀ i, m₁ ≤ E₁ i) (h0₁ : ∃ i, E₁ i = m₁)
    (hex₁ : ∃ i, m₁ < E₁ i) (h0₂ : ∃ i, E₂ i = m₂) (hex₂ : ∃ i, m₂ < E₂ i) :
    (∃ β : ℝ, 0 < β ∧ gibbsEntropy E₁ β
        = Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ))
      ↔ (Finset.univ.filter fun i => E₁ i = m₁).card
        < (Finset.univ.filter fun i => E₂ i = m₂).card := by
  have hg1pos : 0 < (Finset.univ.filter fun i => E₁ i = m₁).card := by
    obtain ⟨i, hi⟩ := h0₁
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hg2pos : 0 < (Finset.univ.filter fun i => E₂ i = m₂).card := by
    obtain ⟨i, hi⟩ := h0₂
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hg2lt : (Finset.univ.filter fun i => E₂ i = m₂).card < Fintype.card ι := by
    obtain ⟨j, hj⟩ := hex₂
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, Finset.mem_univ j, hj.ne'⟩)
  have h1 := gibbsEntropy_values E₁ m₁ hmin₁ h0₁ hex₁
    (Real.log ((Finset.univ.filter fun i => E₂ i = m₂).card : ℝ))
  rw [h1.1]
  constructor
  · rintro ⟨hlow, -⟩
    have := (Real.log_lt_log_iff (by exact_mod_cast hg1pos) (by exact_mod_cast hg2pos)).mp hlow
    exact_mod_cast this
  · intro hg
    exact ⟨Real.log_lt_log (by exact_mod_cast hg1pos) (by exact_mod_cast hg),
      Real.log_lt_log (by exact_mod_cast hg2pos) (by exact_mod_cast hg2lt)⟩

/-- II.10.C10, the equivalence: for a family of sets of `n` levels, none with all levels equal,
with changes at constant entropy admitted between any two members in either direction: no member
at a positive temperature has the limiting entropy of another member (the limit of zero
temperature is reached by no such change) exactly when the limiting entropy `ln g` is the same
for all members. -/
theorem unattainability_iff_common_limiting_entropy [Nonempty ι] [DecidableEq ι] {κ : Type*}
    (E : κ → ι → ℝ) (m : κ → ℝ) (hmin : ∀ a i, m a ≤ E a i) (h0 : ∀ a, ∃ i, E a i = m a)
    (hex : ∀ a, ∃ i, m a < E a i) :
    (∀ a b : κ, ¬ ∃ β : ℝ, 0 < β ∧ gibbsEntropy (E a) β
        = Real.log ((Finset.univ.filter fun i => E b i = m b).card : ℝ))
      ↔ ∀ a b : κ, Real.log ((Finset.univ.filter fun i => E a i = m a).card : ℝ)
        = Real.log ((Finset.univ.filter fun i => E b i = m b).card : ℝ) := by
  have hpos : ∀ a, 0 < (Finset.univ.filter fun i => E a i = m a).card := by
    intro a
    obtain ⟨i, hi⟩ := h0 a
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hiff : ∀ a b, (∃ β : ℝ, 0 < β ∧ gibbsEntropy (E a) β
        = Real.log ((Finset.univ.filter fun i => E b i = m b).card : ℝ))
      ↔ (Finset.univ.filter fun i => E a i = m a).card
        < (Finset.univ.filter fun i => E b i = m b).card := fun a b =>
    limit_reached_iff_multiplicity_increases (E a) (E b) (m a) (m b) (hmin a) (h0 a) (hex a)
      (h0 b) (hex b)
  constructor
  · intro h a b
    have h1 : ¬ (Finset.univ.filter fun i => E a i = m a).card
        < (Finset.univ.filter fun i => E b i = m b).card := fun hlt => h a b ((hiff a b).mpr hlt)
    have h2 : ¬ (Finset.univ.filter fun i => E b i = m b).card
        < (Finset.univ.filter fun i => E a i = m a).card := fun hlt => h b a ((hiff b a).mpr hlt)
    have : (Finset.univ.filter fun i => E a i = m a).card
        = (Finset.univ.filter fun i => E b i = m b).card := by omega
    rw [this]
  · intro h a b hreach
    have hlt := (hiff a b).mp hreach
    have hlog := h a b
    have := Real.log_lt_log (by exact_mod_cast hpos a)
      (show ((Finset.univ.filter fun i => E a i = m a).card : ℝ)
        < ((Finset.univ.filter fun i => E b i = m b).card : ℝ) by exact_mod_cast hlt)
    linarith

end LimitingEntropy

/-! ## Chapter 7b: the laws of thermodynamics as statements about processes -/

section ProcessesCompletion

open Finset

/-- II.10.C01, the weights of a stationary state: with positive rates, weights that are not
negative, sum to one and are stationary under the summed rates of the two reservoirs are all
positive. -/
theorem stationary_weights_positive {ι : Type*} [Fintype ι] (W₁ W₂ : ι → ι → ℝ) (p : ι → ℝ)
    (h₁ : ∀ i j, 0 < W₁ i j) (h₂ : ∀ i j, 0 < W₂ i j) (hp0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hst : ∀ i, flow W₁ p i + flow W₂ p i = 0) : ∀ i, 0 < p i := by
  intro i
  rcases (hp0 i).lt_or_eq with h | h
  · exact h
  · exfalso
    have hi := hst i
    unfold flow at hi
    rw [← Finset.sum_add_distrib] at hi
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ (W₁ i j * p j - W₁ j i * p i) + (W₂ i j * p j - W₂ j i * p i) := by
      intro j _
      rw [← h]
      have := mul_nonneg (h₁ i j).le (hp0 j)
      have := mul_nonneg (h₂ i j).le (hp0 j)
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hi
    have hzero : ∀ j, p j = 0 := by
      intro j
      have hj := hall j (Finset.mem_univ j)
      rw [← h] at hj
      have h1 := mul_nonneg (h₁ i j).le (hp0 j)
      have h2 := mul_nonneg (h₂ i j).le (hp0 j)
      have : W₁ i j * p j = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (h₁ i j).ne'
    rw [Finset.sum_eq_zero fun j _ => hzero j] at hsum
    exact zero_ne_one hsum

/-- II.10.C01, as worded: a system with levels not all equal, in contact with two reservoirs
whose positive rates are in detailed balance at `β₁` and `β₂`, has in every stationary state
(weights that are not negative and sum to one) `Q̇₁ + Q̇₂ = 0`, `(β₂ - β₁) Q̇₁ ≥ 0`, and
`Q̇₁ = 0` exactly when `β₁ = β₂`. -/
theorem two_reservoirs_stationary_state {ι : Type*} [Fintype ι] (W₁ W₂ : ι → ι → ℝ)
    (E p : ι → ℝ) (β₁ β₂ : ℝ) (h₁ : ∀ i j, 0 < W₁ i j) (h₂ : ∀ i j, 0 < W₂ i j)
    (d₁ : ∀ i j, Real.log (W₁ i j) - Real.log (W₁ j i) = β₁ * (E j - E i))
    (d₂ : ∀ i j, Real.log (W₂ i j) - Real.log (W₂ j i) = β₂ * (E j - E i))
    (hE : ∃ i j, E i ≠ E j) (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hst : ∀ i, flow W₁ p i + flow W₂ p i = 0) :
    heat W₁ E p + heat W₂ E p = 0 ∧ 0 ≤ (β₂ - β₁) * heat W₁ E p ∧
      (heat W₁ E p = 0 ↔ β₁ = β₂) := by
  have hp := stationary_weights_positive W₁ W₂ p h₁ h₂ hp0 hsum hst
  exact ⟨(stationary_total W₁ W₂ E p β₁ β₂ hst).1,
    stationary_heat_direction W₁ W₂ E p β₁ β₂ h₁ h₂ hp d₁ d₂ hst,
    stationary_no_heat_iff W₁ W₂ E p β₁ β₂ h₁ h₂ hp d₁ d₂ hst hE⟩

/-- II.10.C01, the existence of a stationary state: for rates that are all positive on finitely
many levels there are weights, not negative and with sum one, that are stationary. (Applied to the
sum of the rates of the two reservoirs it gives the stationary state of the statement.) -/
theorem stationary_state_exists {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 < W i j) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ i, flow W p i = 0 := by
  classical
  set L : Matrix ι ι ℝ := Matrix.of fun i j => W i j - if i = j then ∑ k, W k i else 0 with hL
  have hLv : ∀ v : ι → ℝ, ∀ i, (L *ᵥ v) i = flow W v i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, hL, Matrix.of_apply, flow]
    have : ∀ j, (W i j - if i = j then ∑ k, W k i else 0) * v j
        = W i j * v j - if i = j then (∑ k, W k i) * v i else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_mul]
    simp only [Finset.mem_univ, ite_true]
  have hcol : (1 : ι → ℝ) ᵥ* L = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, hL, Matrix.of_apply, Pi.one_apply, one_mul, Pi.zero_apply]
    rw [Finset.sum_sub_distrib]
    have : ∑ i, (if i = j then ∑ k, W k i else 0) = ∑ k, W k j := by
      rw [Finset.sum_ite_eq' Finset.univ j fun i => ∑ k, W k i]
      simp
    rw [this, sub_self]
  have hdet : L.det = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.mp ⟨1, one_ne_zero, hcol⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hflow : ∀ i, flow W v i = 0 := fun i => by rw [← hLv, hv]; rfl
  -- the absolute values are again stationary
  have hbal : ∀ i, (∑ j, W j i) * v i = ∑ j, W i j * v j := by
    intro i
    have := hflow i
    unfold flow at this
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    linarith
  have hle : ∀ i, (∑ j, W j i) * |v i| ≤ ∑ j, W i j * |v j| := by
    intro i
    have hpos : 0 ≤ ∑ j, W j i := Finset.sum_nonneg fun j _ => (hW j i).le
    calc (∑ j, W j i) * |v i| = |(∑ j, W j i) * v i| := by rw [abs_mul, abs_of_nonneg hpos]
      _ = |∑ j, W i j * v j| := by rw [hbal i]
      _ ≤ ∑ j, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, W i j * |v j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_pos (hW i j)]
  have htot : ∑ i, (∑ j, W i j * |v j| - (∑ j, W j i) * |v i|) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have : ∀ j, ∑ i, W i j * |v j| = (∑ i, W i j) * |v j| := fun j => by rw [Finset.sum_mul]
    simp_rw [this]
    exact sub_self _
  have heq : ∀ i, ∑ j, W i j * |v j| - (∑ j, W j i) * |v i| = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)).mp htot i
      (Finset.mem_univ i)
  have hSpos : 0 < ∑ i, |v i| := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon
      exact hv0 (funext fun i => by
        by_contra hi
        exact hcon ⟨i, hi⟩)
    exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨i₀, Finset.mem_univ _, abs_pos.mpr hi₀⟩
  refine ⟨fun i => |v i| / ∑ k, |v k|, fun i => div_nonneg (abs_nonneg _) hSpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hSpos.ne']
  · intro i
    unfold flow
    have : ∀ j, W i j * (|v j| / ∑ k, |v k|) - W j i * (|v i| / ∑ k, |v k|)
        = (W i j * |v j| - W j i * |v i|) / ∑ k, |v k| := fun j => by ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, heq i, zero_div]

/-- II.10.C02 (3): equality of the parameter is an equivalence relation on any collection of
systems, so the rule of contact "the product of Gibbs weights is unchanged" is transitive. -/
theorem equal_parameter_equivalence {S : Type*} (β : S → ℝ) :
    Equivalence fun a b : S => β a = β b :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- II.10.C02 (2), contact of two finite systems without a reservoir: let the step `T` on the
pairs of levels be symmetric, with entries not negative and row sums one, and zero unless the sum
of the two energies is the same. For the product `w` of Gibbs weights at `β_A`, `β_B`:
if `β_A = β_B` the product is unchanged; the change of the mean energy of `A` is not negative for
`β_A ≥ β_B` and not positive for `β_A ≤ β_B`; and if the step moves energy at all (some non-zero
entry joins levels of `A` of different energy), the product is unchanged exactly when
`β_A = β_B`, and otherwise the mean energy of the colder system (the larger `β`) increases. -/
theorem contact_of_two_systems {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty α] [Nonempty ι]
    (T : α × ι → α × ι → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (hrow : ∀ x, ∑ y, T x y = 1) (EA : α → ℝ) (EB : ι → ℝ)
    (hcons : ∀ x y, T x y ≠ 0 → EA x.1 + EB x.2 = EA y.1 + EB y.2) (βA βB : ℝ)
    (w : α × ι → ℝ)
    (hw : ∀ y, w y = Real.exp (-βA * EA y.1) / (∑ i, Real.exp (-βA * EA i))
      * (Real.exp (-βB * EB y.2) / ∑ r, Real.exp (-βB * EB r))) :
    (βA = βB → ∀ x, ∑ y, T x y * w y = w x) ∧
    (βB ≤ βA → 0 ≤ ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1) ∧
    (βA ≤ βB → ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 ≤ 0) ∧
    ((∃ x y, T x y ≠ 0 ∧ EA x.1 ≠ EA y.1) →
      ((∀ x, ∑ y, T x y * w y = w x) ↔ βA = βB) ∧
      (βB < βA → 0 < ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1) ∧
      (βA < βB → ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 < 0)) := by
  have hZA : 0 < ∑ i, Real.exp (-βA * EA i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hZB : 0 < ∑ r, Real.exp (-βB * EB r) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hwpos : ∀ y, 0 < w y := fun y => by
    rw [hw]; exact mul_pos (div_pos (Real.exp_pos _) hZA) (div_pos (Real.exp_pos _) hZB)
  -- on the support of the step the ratio of the weights
  have hratio : ∀ x y, T x y ≠ 0 → w y = w x * Real.exp ((βA - βB) * (EA x.1 - EA y.1)) := by
    intro x y hxy
    have hc := hcons x y hxy
    rw [hw x, hw y]
    have e : Real.exp (-βA * EA y.1) * Real.exp (-βB * EB y.2)
        = Real.exp (-βA * EA x.1) * Real.exp (-βB * EB x.2)
          * Real.exp ((βA - βB) * (EA x.1 - EA y.1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have : EB y.2 = EA x.1 + EB x.2 - EA y.1 := by linarith
      rw [this]; ring
    have hA := hZA.ne'
    have hB := hZB.ne'
    field_simp
    simpa only [neg_mul] using e
  have hcol : ∀ y, ∑ x, T x y = 1 := fun y => by
    rw [← hrow y]; exact Finset.sum_congr rfl fun x _ => hsym x y
  -- the change of the mean energy of `A`, in the symmetric form
  have hΔ : ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1
      = 1 / 2 * ∑ x, ∑ y, T x y * ((w y - w x) * (EA x.1 - EA y.1)) := by
    have h1 : ∑ y, w y * EA y.1 = ∑ x, ∑ y, T x y * w y * EA y.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hcol, one_mul]
    have h2 : ∑ x, (∑ y, T x y * w y) * EA x.1 = ∑ x, ∑ y, T x y * w y * EA x.1 :=
      Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
    have h3 : ∑ x, ∑ y, T x y * w x * (EA x.1 - EA y.1)
        = -∑ x, ∑ y, T x y * w y * (EA x.1 - EA y.1) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsym x y]; ring
    have h4 : ∑ x, ∑ y, T x y * ((w y - w x) * (EA x.1 - EA y.1))
        = ∑ x, ∑ y, T x y * w y * (EA x.1 - EA y.1)
          - ∑ x, ∑ y, T x y * w x * (EA x.1 - EA y.1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h5 : ∑ x, ∑ y, T x y * w y * (EA x.1 - EA y.1)
        = ∑ x, ∑ y, T x y * w y * EA x.1 - ∑ x, ∑ y, T x y * w y * EA y.1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h4, h3, h1, h2, h5]; ring
  -- the sign of each term
  have hsign : ∀ c d : ℝ, 0 ≤ c → 0 ≤ (Real.exp (c * d) - 1) * d := by
    intro c d hc
    rcases le_total 0 d with hd | hd
    · have : 1 ≤ Real.exp (c * d) := Real.one_le_exp (mul_nonneg hc hd)
      exact mul_nonneg (by linarith) hd
    · have : Real.exp (c * d) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc hd)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hd
  have hsignpos : ∀ c d : ℝ, 0 < c → d ≠ 0 → 0 < (Real.exp (c * d) - 1) * d := by
    intro c d hc hd
    rcases lt_or_gt_of_ne hd with hd | hd
    · have : Real.exp (c * d) < 1 := by
        simpa using Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg hc hd)
      exact mul_pos_of_neg_of_neg (by linarith) hd
    · have : 1 < Real.exp (c * d) := by
        simpa using Real.exp_lt_exp.mpr (mul_pos hc hd)
      exact mul_pos (by linarith) hd
  have hterm : ∀ x y, T x y * ((w y - w x) * (EA x.1 - EA y.1))
      = T x y * w x * ((Real.exp ((βA - βB) * (EA x.1 - EA y.1)) - 1) * (EA x.1 - EA y.1)) := by
    intro x y
    by_cases hxy : T x y = 0
    · rw [hxy]; ring
    · rw [hratio x y hxy]; ring
  have hnonneg : βB ≤ βA →
      0 ≤ ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 := by
    intro hβ
    rw [hΔ]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    rw [hterm]
    exact mul_nonneg (mul_nonneg (hT x y) (hwpos x).le) (hsign _ _ (by linarith))
  have hnonpos : βA ≤ βB →
      ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 ≤ 0 := by
    intro hβ
    rw [hΔ]
    have : ∑ x, ∑ y, T x y * ((w y - w x) * (EA x.1 - EA y.1)) ≤ 0 := by
      refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
      rw [hterm]
      have e : (Real.exp ((βA - βB) * (EA x.1 - EA y.1)) - 1) * (EA x.1 - EA y.1)
          = -((Real.exp ((βB - βA) * (EA y.1 - EA x.1)) - 1) * (EA y.1 - EA x.1)) := by
        have : (βA - βB) * (EA x.1 - EA y.1) = (βB - βA) * (EA y.1 - EA x.1) := by ring
        rw [this]; ring
      rw [e]
      have := mul_nonneg (mul_nonneg (hT x y) (hwpos x).le)
        (hsign (βB - βA) (EA y.1 - EA x.1) (by linarith))
      linarith
    linarith
  have hpos : (∃ x y, T x y ≠ 0 ∧ EA x.1 ≠ EA y.1) → βB < βA →
      0 < ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 := by
    rintro ⟨x₀, y₀, hxy, hE⟩ hβ
    rw [hΔ]
    refine mul_pos (by norm_num) ?_
    have hnn : ∀ x y, 0 ≤ T x y * ((w y - w x) * (EA x.1 - EA y.1)) := by
      intro x y
      rw [hterm]
      exact mul_nonneg (mul_nonneg (hT x y) (hwpos x).le) (hsign _ _ (by linarith))
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      ⟨x₀, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun y _ => hnn x₀ y) ⟨y₀, Finset.mem_univ _, ?_⟩
    rw [hterm]
    exact mul_pos (mul_pos (lt_of_le_of_ne (hT x₀ y₀) (Ne.symm hxy)) (hwpos x₀))
      (hsignpos _ _ (by linarith) (sub_ne_zero.mpr hE))
  have hneg : (∃ x y, T x y ≠ 0 ∧ EA x.1 ≠ EA y.1) → βA < βB →
      ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 < 0 := by
    rintro ⟨x₀, y₀, hxy, hE⟩ hβ
    rw [hΔ]
    have hnn : ∀ x y, 0 ≤ -(T x y * ((w y - w x) * (EA x.1 - EA y.1))) := by
      intro x y
      rw [hterm]
      have e : (Real.exp ((βA - βB) * (EA x.1 - EA y.1)) - 1) * (EA x.1 - EA y.1)
          = -((Real.exp ((βB - βA) * (EA y.1 - EA x.1)) - 1) * (EA y.1 - EA x.1)) := by
        have : (βA - βB) * (EA x.1 - EA y.1) = (βB - βA) * (EA y.1 - EA x.1) := by ring
        rw [this]; ring
      rw [e]
      have := mul_nonneg (mul_nonneg (hT x y) (hwpos x).le)
        (hsign (βB - βA) (EA y.1 - EA x.1) (by linarith))
      linarith
    have : 0 < ∑ x, ∑ y, -(T x y * ((w y - w x) * (EA x.1 - EA y.1))) := by
      refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
        ⟨x₀, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun y _ => hnn x₀ y) ⟨y₀, Finset.mem_univ _, ?_⟩
      rw [hterm]
      have e : (Real.exp ((βA - βB) * (EA x₀.1 - EA y₀.1)) - 1) * (EA x₀.1 - EA y₀.1)
          = -((Real.exp ((βB - βA) * (EA y₀.1 - EA x₀.1)) - 1) * (EA y₀.1 - EA x₀.1)) := by
        have : (βA - βB) * (EA x₀.1 - EA y₀.1) = (βB - βA) * (EA y₀.1 - EA x₀.1) := by ring
        rw [this]; ring
      rw [e]
      have := mul_pos (mul_pos (lt_of_le_of_ne (hT x₀ y₀) (Ne.symm hxy)) (hwpos x₀))
        (hsignpos (βB - βA) (EA y₀.1 - EA x₀.1) (by linarith) (sub_ne_zero.mpr (Ne.symm hE)))
      linarith
    simp only [Finset.sum_neg_distrib] at this
    linarith
  have hequal : βA = βB → ∀ x, ∑ y, T x y * w y = w x := by
    intro hβ x
    have : ∀ y, T x y * w y = T x y * w x := by
      intro y
      by_cases hxy : T x y = 0
      · rw [hxy]; ring
      · rw [hratio x y hxy, hβ, sub_self, zero_mul, Real.exp_zero, mul_one]
    simp_rw [this]
    rw [← Finset.sum_mul, hrow, one_mul]
  refine ⟨hequal, hnonneg, hnonpos, fun hmove => ⟨⟨fun hun => ?_, hequal⟩, hpos hmove, hneg hmove⟩⟩
  have hzero : ∑ x, (∑ y, T x y * w y) * EA x.1 - ∑ y, w y * EA y.1 = 0 := by
    simp_rw [hun]; exact sub_self _
  rcases lt_trichotomy βA βB with h | h | h
  · have := hneg hmove h; linarith
  · exact h
  · have := hpos hmove h; linarith

/-- II.10.C05, with exchange of quanta: the states of the reservoir carry an energy `ε` and a
number `n` of quanta, with weights `e^{-β(ε - μ n)}` normalized; the states of the system carry a
number `nS`; the joint step has entries not negative, row and column sums one, and conserves the
total number. With `Q` the energy the reservoir gives up and `ΔN_S` the change of the mean number
of the system, `β (Q - μ ΔN_S) ≤ ΔS_S`, and for `β > 0` and any change `ΔU` of the energy of the
system the work `W = ΔU - Q` satisfies `W ≥ ΔU - T ΔS_S - μ ΔN_S`. -/
theorem work_bound_with_quanta {α ι : Type*} [Fintype α] [Fintype ι]
    (A : α × ι → α × ι → ℝ) (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y = 1)
    (hcol : ∀ y, ∑ x, A x y = 1) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (r ε n : ι → ℝ) (nS : α → ℝ) (β μ lnZ : ℝ) (hr : ∀ j, 0 < r j)
    (hG : ∀ j, Real.log (r j) = -β * (ε j - μ * n j) - lnZ) (hr1 : ∑ j, r j = 1)
    (hnum : ∀ x y, A x y ≠ 0 → nS x.1 + n x.2 = nS y.1 + n y.2)
    (P' : α → ι → ℝ) (hP' : ∀ i j, P' i j = ∑ y : α × ι, A (i, j) y * (p y.1 * r y.2)) :
    β * (((∑ j, r j * ε j) - ∑ j, (∑ i, P' i j) * ε j)
        - μ * ((∑ i, (∑ j, P' i j) * nS i) - ∑ i, p i * nS i))
      ≤ shannon (fun i => ∑ j, P' i j) - shannon p ∧
    ∀ ΔU : ℝ, 0 < β →
      ΔU - 1 / β * (shannon (fun i => ∑ j, P' i j) - shannon p)
          - μ * ((∑ i, (∑ j, P' i j) * nS i) - ∑ i, p i * nS i)
        ≤ ΔU - ((∑ j, r j * ε j) - ∑ j, (∑ i, P' i j) * ε j) := by
  have h := (joint_step_entropy_heat_of_matrix A hA hrow hcol p hp hp1 r (fun j => ε j - μ * n j)
    β lnZ hr hG hr1 P' hP').1
  -- the total number is conserved
  have hN : ∑ i, ∑ j, P' i j * (nS i + n j) = ∑ i, ∑ j, p i * r j * (nS i + n j) := by
    have e1 : ∑ i, ∑ j, P' i j * (nS i + n j)
        = ∑ x : α × ι, ∑ y : α × ι, A x y * (p y.1 * r y.2) * (nS x.1 + n x.2) := by
      rw [← Finset.sum_product' (f := fun i j => P' i j * (nS i + n j))]
      simp only [Finset.univ_product_univ]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hP', Finset.sum_mul]
    have e2 : ∑ i, ∑ j, p i * r j * (nS i + n j)
        = ∑ y : α × ι, p y.1 * r y.2 * (nS y.1 + n y.2) := by
      rw [← Finset.sum_product' (f := fun i j => p i * r j * (nS i + n j))]
      simp only [Finset.univ_product_univ]
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∀ x, A x y * (p y.1 * r y.2) * (nS x.1 + n x.2)
        = A x y * (p y.1 * r y.2 * (nS y.1 + n y.2)) := by
      intro x
      by_cases hxy : A x y = 0
      · rw [hxy]; ring
      · rw [hnum x y hxy]; ring
    simp_rw [this]
    rw [← Finset.sum_mul, hcol, one_mul]
  have hsplitP : ∑ i, ∑ j, P' i j * (nS i + n j)
      = ∑ i, (∑ j, P' i j) * nS i + ∑ j, (∑ i, P' i j) * n j := by
    have : ∑ j, (∑ i, P' i j) * n j = ∑ i, ∑ j, P' i j * n j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsplitp : ∑ i, ∑ j, p i * r j * (nS i + n j) = ∑ i, p i * nS i + ∑ j, r j * n j := by
    have e1 : ∀ i, ∑ j, p i * r j * (nS i + n j) = p i * nS i + p i * ∑ j, r j * n j := by
      intro i
      have : ∀ j, p i * r j * (nS i + n j) = p i * nS i * r j + p i * (r j * n j) := fun j => by
        ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr1, mul_one, ← Finset.mul_sum]
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
  have hΔN : (∑ i, (∑ j, P' i j) * nS i) - ∑ i, p i * nS i
      = (∑ j, r j * n j) - ∑ j, (∑ i, P' i j) * n j := by
    rw [hsplitP, hsplitp] at hN
    linarith
  have hexp : β * ((∑ j, r j * (ε j - μ * n j)) - ∑ j, (∑ i, P' i j) * (ε j - μ * n j))
      = β * (((∑ j, r j * ε j) - ∑ j, (∑ i, P' i j) * ε j)
        - μ * ((∑ i, (∑ j, P' i j) * nS i) - ∑ i, p i * nS i)) := by
    rw [hΔN]
    have a1 : ∑ j, r j * (ε j - μ * n j) = ∑ j, r j * ε j - μ * ∑ j, r j * n j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ j, (∑ i, P' i j) * (ε j - μ * n j)
        = ∑ j, (∑ i, P' i j) * ε j - μ * ∑ j, (∑ i, P' i j) * n j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [a1, a2]; ring
  rw [hexp] at h
  refine ⟨h, fun ΔU hβ => ?_⟩
  set Q := (∑ j, r j * ε j) - ∑ j, (∑ i, P' i j) * ε j
  set ΔN := (∑ i, (∑ j, P' i j) * nS i) - ∑ i, p i * nS i
  set ΔS := shannon (fun i => ∑ j, P' i j) - shannon p
  have : Q - μ * ΔN ≤ 1 / β * ΔS := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]; linarith
  linarith

/-- II.10.C06, any finite number of reservoirs: with positive rates `W r` in detailed balance
at `β r` for each reservoir `r`, and positive weights on finitely many levels, the rate of the
entropy `Ṡ = -∑ᵢ ṗᵢ ln pᵢ`, with `ṗᵢ` the sum of the flows of all reservoirs, and the heat
currents `Q̇ r` satisfy `Ṡ - ∑ r, β r Q̇ r ≥ 0`. -/
theorem entropy_production_nonneg_reservoirs {ι R : Type*} [Fintype ι] [Fintype R]
    (W : R → ι → ι → ℝ) (E p : ι → ℝ) (β : R → ℝ) (hW : ∀ r i j, 0 < W r i j)
    (hp : ∀ i, 0 < p i)
    (hdb : ∀ r i j, Real.log (W r i j) - Real.log (W r j i) = β r * (E j - E i)) :
    0 ≤ -∑ i, (∑ r, flow (W r) p i) * Real.log (p i) - ∑ r, β r * heat (W r) E p := by
  have h : ∀ r, 0 ≤ ∑ i, ∑ j, (W r i j * p j - W r j i * p i) * (-Real.log (p i) - β r * E i) :=
    fun r => entropy_production_nonneg (W r) E p (β r) (hW r) hp (hdb r)
  have e : ∀ r, ∑ i, ∑ j, (W r i j * p j - W r j i * p i) * (-Real.log (p i) - β r * E i)
      = -∑ i, flow (W r) p i * Real.log (p i) - β r * heat (W r) E p := by
    intro r
    unfold heat flow
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]; ring
  have hsum : -∑ i, (∑ r, flow (W r) p i) * Real.log (p i) - ∑ r, β r * heat (W r) E p
      = ∑ r, (-∑ i, flow (W r) p i * Real.log (p i) - β r * heat (W r) E p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 2
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  rw [hsum]
  exact Finset.sum_nonneg fun r _ => by rw [← e r]; exact h r

/-- II.10.C06, the remark on levels that move in time: let the weights `p i` be positive and
change at the rate given by the flows of the reservoirs, whose positive rates are, at each moment
`t`, in detailed balance at the levels `E t` of that moment. Then the entropy has the rate
`Ṡ = -∑ᵢ ṗᵢ ln pᵢ` at `t`, and `Ṡ - ∑ r, β r Q̇ r ≥ 0` with the heat currents taken at the levels
of the moment. -/
theorem entropy_production_nonneg_moving_levels {ι R : Type*} [Fintype ι] [Fintype R]
    (W : ℝ → R → ι → ι → ℝ) (E : ℝ → ι → ℝ) (p : ι → ℝ → ℝ) (β : R → ℝ) (t : ℝ)
    (hW : ∀ r i j, 0 < W t r i j) (hp : ∀ i, 0 < p i t)
    (hdb : ∀ r i j, Real.log (W t r i j) - Real.log (W t r j i) = β r * (E t j - E t i))
    (hrate : ∀ i, HasDerivAt (p i) (∑ r, flow (W t r) (fun k => p k t) i) t) :
    HasDerivAt (fun s => -∑ i, p i s * Real.log (p i s))
        (-∑ i, (∑ r, flow (W t r) (fun k => p k t) i) * Real.log (p i t)) t ∧
    0 ≤ -∑ i, (∑ r, flow (W t r) (fun k => p k t) i) * Real.log (p i t)
        - ∑ r, β r * heat (W t r) (E t) (fun k => p k t) := by
  refine ⟨entropy_rate p _ t hp hrate ?_,
    entropy_production_nonneg_reservoirs (W t) (E t) (fun k => p k t) β hW hp hdb⟩
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  show ∑ i, ∑ j, (W t r i j * p j t - W t r j i * p i t) = 0
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

/-- II.10.X01, a mixture of permutations is a step: for weights `lam k ≥ 0` with sum one and
permutations `σ k` of the cells, the kernel `A i j = ∑ k, lam k [σ k j = i]` has entries not
negative and all row sums and column sums one; it carries weights `p` to the mixture
`∑ k, lam k (p ∘ (σ k)⁻¹)`, and it does not lower the entropy. -/
theorem mixture_of_permutations_is_step {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (lam : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1) (σ : κ → Equiv.Perm α) :
    (∀ i j, 0 ≤ ∑ k, if σ k j = i then lam k else 0) ∧
    (∀ i, ∑ j, ∑ k, (if σ k j = i then lam k else 0) = 1) ∧
    (∀ j, ∑ i, ∑ k, (if σ k j = i then lam k else 0) = 1) ∧
    (∀ p : α → ℝ, ∀ i, ∑ j, (∑ k, if σ k j = i then lam k else 0) * p j
        = ∑ k, lam k * p ((σ k).symm i)) ∧
    ∀ p : α → ℝ, (∀ j, 0 ≤ p j) →
      shannon p ≤ shannon fun i => ∑ j, (∑ k, if σ k j = i then lam k else 0) * p j := by
  have h0 : ∀ i j, 0 ≤ ∑ k, if σ k j = i then lam k else 0 := fun i j =>
    Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hlam k]
  have hrow : ∀ i, ∑ j, ∑ k, (if σ k j = i then lam k else 0) = 1 := by
    intro i
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ j, (if σ k j = i then lam k else 0) = if j = (σ k).symm i then lam k else 0 := by
      intro j
      have : σ k j = i ↔ j = (σ k).symm i := by
        constructor
        · intro h; rw [← h]; simp
        · intro h; rw [h]; simp
      simp [this]
    simp_rw [this]
    simp
  have hcol : ∀ j, ∑ i, ∑ k, (if σ k j = i then lam k else 0) = 1 := by
    intro j
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  refine ⟨h0, hrow, hcol, ?_, fun p hp => doubly_stochastic_entropy _ p h0 hrow hcol hp⟩
  intro p i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ j, (if σ k j = i then lam k else 0) * p j
      = if j = (σ k).symm i then lam k * p ((σ k).symm i) else 0 := by
    intro j
    have hiff : σ k j = i ↔ j = (σ k).symm i := by
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    by_cases hj : j = (σ k).symm i
    · subst hj
      simp
    · have h1 : ¬ σ k j = i := fun h => hj (hiff.mp h)
      simp only [h1, hj, ite_false, zero_mul]
  simp_rw [this]
  simp

/-- II.10.X01, the instance of increase: the kernel with all entries `1/n` on `n` cells is a
step (entries not negative, row and column sums one), and it carries the weight concentrated on
one cell, of entropy zero, to equal weights, of entropy `ln n`. -/
theorem uniform_step_point_to_equal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (a : α) :
    (∀ _i _j : α, 0 ≤ (1 : ℝ) / Fintype.card α) ∧
    (∀ _i : α, ∑ _j : α, (1 : ℝ) / Fintype.card α = 1) ∧
    (∀ _j : α, ∑ _i : α, (1 : ℝ) / Fintype.card α = 1) ∧
    (fun _ : α => ∑ j, (1 : ℝ) / Fintype.card α * (Pi.single a (1 : ℝ) : α → ℝ) j)
      = (fun _ => (1 : ℝ) / Fintype.card α) ∧
    shannon (Pi.single a (1 : ℝ) : α → ℝ) = 0 ∧
    shannon (fun _ : α => (1 : ℝ) / Fintype.card α) = Real.log (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs : ∑ _j : α, (1 : ℝ) / Fintype.card α = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  refine ⟨fun _ _ => by positivity, fun _ => hs, fun _ => hs, ?_, ?_, ?_⟩
  · funext i
    simp [Pi.single_apply]
  · unfold shannon
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  · unfold shannon
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
    field_simp

/-- II.10.C09, the two bounds composed: for a joint step (entries not negative, row sums one)
of a system with weights at least `pmin ≥ 0` and a reservoir in Gibbs weights at `β ≥ 0` whose
levels lie between `Emin` and `Emax`, the weight after the step on any set `B` of levels of the
system (the levels above the lowest) is at least the number of these levels times
`pmin e^{-β (Emax - Emin)}`. -/
theorem weight_above_lowest_after_step {σ ρ : Type*} [Fintype σ] [Fintype ρ] [Nonempty ρ]
    (A : σ × ρ → σ × ρ → ℝ) (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y = 1)
    (p : σ → ℝ) (pmin : ℝ) (hpmin : 0 ≤ pmin) (hp : ∀ s, pmin ≤ p s)
    (ER : ρ → ℝ) (β Emax Emin : ℝ) (hβ : 0 ≤ β) (hmax : ∀ r, ER r ≤ Emax)
    (hmin : ∀ r, Emin ≤ ER r) (B : Finset σ) :
    (B.card : ℝ) * (pmin * Real.exp (-β * (Emax - Emin)))
      ≤ ∑ s ∈ B, ∑ r : ρ, ∑ y : σ × ρ,
          A (s, r) y * (p y.1 * (Real.exp (-β * ER y.2) / ∑ r', Real.exp (-β * ER r'))) := by
  have hZ : 0 < ∑ r', Real.exp (-β * ER r') :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hjoint : ∀ y : σ × ρ, pmin * (Real.exp (-β * Emax) / ∑ r', Real.exp (-β * ER r'))
      ≤ p y.1 * (Real.exp (-β * ER y.2) / ∑ r', Real.exp (-β * ER r')) := by
    intro y
    refine mul_le_mul (hp y.1) ?_ (div_nonneg (Real.exp_pos _).le hZ.le) (hpmin.trans (hp y.1))
    apply div_le_div_of_nonneg_right _ hZ.le
    exact Real.exp_le_exp.mpr (by nlinarith [hmax y.2])
  have h1 := upper_levels_keep_weight A
    (fun y => p y.1 * (Real.exp (-β * ER y.2) / ∑ r', Real.exp (-β * ER r')))
    (pmin * (Real.exp (-β * Emax) / ∑ r', Real.exp (-β * ER r'))) hA hrow hjoint B
  have h2 := reservoir_spread_bound ER β Emax Emin pmin hβ hpmin hmax hmin
  calc (B.card : ℝ) * (pmin * Real.exp (-β * (Emax - Emin)))
      ≤ (B.card : ℝ) * (pmin * (Real.exp (-β * Emax) / ∑ r, Real.exp (-β * ER r))
          * Fintype.card ρ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = pmin * (Real.exp (-β * Emax) / ∑ r', Real.exp (-β * ER r'))
          * (B.card * Fintype.card ρ) := by ring
    _ ≤ _ := h1

/-- II.10.C09, the spread that is needed: under the conditions of
`weight_above_lowest_after_step`, with `β > 0`, least weight `pmin > 0`, a number `n_up > 0` of
upper levels: if the weight on the upper levels after the step is below `ε` (which is then
positive), then the spread `Emax - Emin` of the levels of the reservoir exceeds
`T ln(1/ε) - T ln(1/(n_up pmin))`, with `T = 1/β`. -/
theorem reservoir_spread_needed {σ ρ : Type*} [Fintype σ] [Fintype ρ] [Nonempty ρ]
    (A : σ × ρ → σ × ρ → ℝ) (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y = 1)
    (p : σ → ℝ) (pmin : ℝ) (hpmin : 0 < pmin) (hp : ∀ s, pmin ≤ p s)
    (ER : ρ → ℝ) (β Emax Emin : ℝ) (hβ : 0 < β) (hmax : ∀ r, ER r ≤ Emax)
    (hmin : ∀ r, Emin ≤ ER r) (B : Finset σ) (hB : 0 < B.card) (ε : ℝ)
    (hlt : ∑ s ∈ B, ∑ r : ρ, ∑ y : σ × ρ,
        A (s, r) y * (p y.1 * (Real.exp (-β * ER y.2) / ∑ r', Real.exp (-β * ER r'))) < ε) :
    1 / β * Real.log (1 / ε) - 1 / β * Real.log (1 / ((B.card : ℝ) * pmin)) < Emax - Emin := by
  have h := weight_above_lowest_after_step A hA hrow p pmin hpmin.le hp ER β Emax Emin hβ.le hmax
    hmin B
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hlt2 : (B.card : ℝ) * pmin * Real.exp (-β * (Emax - Emin)) < ε := by
    calc (B.card : ℝ) * pmin * Real.exp (-β * (Emax - Emin))
        = (B.card : ℝ) * (pmin * Real.exp (-β * (Emax - Emin))) := by ring
      _ < ε := lt_of_le_of_lt h hlt
  have hlog := Real.log_lt_log (mul_pos (mul_pos hBpos hpmin) (Real.exp_pos _)) hlt2
  rw [Real.log_mul (mul_pos hBpos hpmin).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [one_div ε, Real.log_inv, one_div ((B.card : ℝ) * pmin), Real.log_inv]
  have hβne := hβ.ne'
  have : 1 / β * -Real.log ε - 1 / β * -Real.log ((B.card : ℝ) * pmin)
      = (Real.log ((B.card : ℝ) * pmin) - Real.log ε) / β := by
    field_simp; ring
  rw [this, div_lt_iff₀ hβ]
  linarith

end ProcessesCompletion

/-! ## II.05.T04 (2): observables and Hamiltonian of class `C²` -/

section BracketClassTwo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- II.05.T04: the bracket `{F, G} = ∑ᵢ (∂F/∂qᵢ ∂G/∂pᵢ - ∂F/∂pᵢ ∂G/∂qᵢ)` of two functions on
the space of states of `n` degrees of freedom; the coordinates `Sum.inl i` are the positions and
`Sum.inr i` the momenta. -/
noncomputable def canonicalBracket (F G : (n ⊕ n → ℝ) → ℝ) : (n ⊕ n → ℝ) → ℝ :=
  fun x => ∑ i, (pd (Sum.inl i) F x * pd (Sum.inr i) G x - pd (Sum.inr i) F x * pd (Sum.inl i) G x)

omit [DecidableEq n] in
/-- II.05.T04 (2), the algebra of the second derivatives: arrays of first and second
derivatives of three functions at a point, the second derivatives symmetric; if the derivatives
of `{F, H}` and of `{G, H}` vanish, then so does `{{F, G}, H}`. -/
theorem jacobi_algebra (Fq Fp Gq Gp Hq Hp : n → ℝ)
    (Fqq Fqp Fpq Fpp Gqq Gqp Gpq Gpp Hqq Hqp Hpq Hpp : n → n → ℝ)
    (sFqq : ∀ i j, Fqq i j = Fqq j i) (sFpp : ∀ i j, Fpp i j = Fpp j i)
    (sFpq : ∀ i j, Fpq i j = Fqp j i)
    (sGqq : ∀ i j, Gqq i j = Gqq j i) (sGpp : ∀ i j, Gpp i j = Gpp j i)
    (sGpq : ∀ i j, Gpq i j = Gqp j i)
    (sHqq : ∀ i j, Hqq i j = Hqq j i) (sHpp : ∀ i j, Hpp i j = Hpp j i)
    (sHpq : ∀ i j, Hpq i j = Hqp j i)
    (Bq : ∀ i, ∑ j, (Fqq i j * Hp j + Fq j * Hqp i j - (Fqp i j * Hq j + Fp j * Hqq i j)) = 0)
    (Bp : ∀ i, ∑ j, (Fpq i j * Hp j + Fq j * Hpp i j - (Fpp i j * Hq j + Fp j * Hpq i j)) = 0)
    (Aq : ∀ i, ∑ j, (Gqq i j * Hp j + Gq j * Hqp i j - (Gqp i j * Hq j + Gp j * Hqq i j)) = 0)
    (Ap : ∀ i, ∑ j, (Gpq i j * Hp j + Gq j * Hpp i j - (Gpp i j * Hq j + Gp j * Hpq i j)) = 0) :
    ∑ j, ((∑ i, (Fqq j i * Gp i + Fq i * Gqp j i - (Fqp j i * Gq i + Fp i * Gqq j i))) * Hp j
      - (∑ i, (Fpq j i * Gp i + Fq i * Gpp j i - (Fpp j i * Gq i + Fp i * Gpq j i))) * Hq j)
      = 0 := by
  -- symmetric arrays written as sums of an array and its transpose
  have sym : ∀ K : n → n → ℝ, (∀ i j, K i j = K j i) →
      ∃ K' : n → n → ℝ, ∀ i j, K i j = K' i j + K' j i := fun K hK =>
    ⟨fun i j => K i j / 2, fun i j => by have := hK i j; linarith⟩
  obtain ⟨Fqq', hFqq⟩ := sym Fqq sFqq
  obtain ⟨Fpp', hFpp⟩ := sym Fpp sFpp
  obtain ⟨Gqq', hGqq⟩ := sym Gqq sGqq
  obtain ⟨Gpp', hGpp⟩ := sym Gpp sGpp
  obtain ⟨Hqq', hHqq⟩ := sym Hqq sHqq
  obtain ⟨Hpp', hHpp⟩ := sym Hpp sHpp
  set T : n → n → ℝ := fun i j =>
    ((Fqq j i * Gp i + Fq i * Gqp j i - (Fqp j i * Gq i + Fp i * Gqq j i)) * Hp j
      - (Fpq j i * Gp i + Fq i * Gpp j i - (Fpp j i * Gq i + Fp i * Gpq j i)) * Hq j)
    + (-(Gp i * (Fqq i j * Hp j + Fq j * Hqp i j - (Fqp i j * Hq j + Fp j * Hqq i j)))
      + Gq i * (Fpq i j * Hp j + Fq j * Hpp i j - (Fpp i j * Hq j + Fp j * Hpq i j))
      - Fq i * (Gpq i j * Hp j + Gq j * Hpp i j - (Gpp i j * Hq j + Gp j * Hpq i j))
      + Fp i * (Gqq i j * Hp j + Gq j * Hqp i j - (Gqp i j * Hq j + Gp j * Hqq i j))) with hT
  have key : ∀ i j, T i j + T j i = 0 := by
    intro i j
    simp only [hT, sFpq, sGpq, sHpq, hFqq, hFpp, hGqq, hGpp, hHqq, hHpp]
    ring
  have hsum0 : ∑ i, ∑ j, T i j = 0 := by
    have h1 : ∑ i, ∑ j, T i j = ∑ i, ∑ j, T j i := Finset.sum_comm
    have h2 : ∑ i, ∑ j, T i j + ∑ i, ∑ j, T j i = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => key i j
    linarith
  have hsplit : ∑ i, ∑ j, T i j
      = ∑ j, ((∑ i, (Fqq j i * Gp i + Fq i * Gqp j i - (Fqp j i * Gq i + Fp i * Gqq j i))) * Hp j
        - (∑ i, (Fpq j i * Gp i + Fq i * Gpp j i - (Fpp j i * Gq i + Fp i * Gpq j i))) * Hq j)
        := by
    have hrest : ∀ i, ∑ j,
        (-(Gp i * (Fqq i j * Hp j + Fq j * Hqp i j - (Fqp i j * Hq j + Fp j * Hqq i j)))
        + Gq i * (Fpq i j * Hp j + Fq j * Hpp i j - (Fpp i j * Hq j + Fp j * Hpq i j))
        - Fq i * (Gpq i j * Hp j + Gq j * Hpp i j - (Gpp i j * Hq j + Gp j * Hpq i j))
        + Fp i * (Gqq i j * Hp j + Gq j * Hqp i j - (Gqp i j * Hq j + Gp j * Hqq i j))) = 0 := by
      intro i
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Bq i, Bp i, Ap i, Aq i]
      ring
    have h1 : ∑ i, ∑ j, T i j = ∑ i, ∑ j,
        ((Fqq j i * Gp i + Fq i * Gqp j i - (Fqp j i * Gq i + Fp i * Gqq j i)) * Hp j
        - (Fpq j i * Gp i + Fq i * Gpp j i - (Fpp j i * Gq i + Fp i * Gpq j i)) * Hq j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hT]
      rw [Finset.sum_add_distrib, hrest i, add_zero]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [← hsplit]
  exact hsum0

/-- II.05.T04 (2): a partial derivative of the bracket of two functions of class `C²`. -/
theorem pd_canonicalBracket (μ : n ⊕ n) (F G : (n ⊕ n → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (x : n ⊕ n → ℝ) :
    pd μ (canonicalBracket F G) x
      = ∑ i, (pd μ (pd (Sum.inl i) F) x * pd (Sum.inr i) G x
          + pd (Sum.inl i) F x * pd μ (pd (Sum.inr i) G) x
          - (pd μ (pd (Sum.inr i) F) x * pd (Sum.inl i) G x
            + pd (Sum.inr i) F x * pd μ (pd (Sum.inl i) G) x)) := by
  have hd : ∀ (ν : n ⊕ n) (K : (n ⊕ n → ℝ) → ℝ), ContDiff ℝ 2 K →
      HasFDerivAt (pd ν K) (fderiv ℝ (pd ν K) x) x := fun ν K hK =>
    (pd_differentiable ν hK x).hasFDerivAt
  have h : HasFDerivAt (fun y => ∑ i, (pd (Sum.inl i) F y * pd (Sum.inr i) G y
        - pd (Sum.inr i) F y * pd (Sum.inl i) G y))
      (∑ i, ((pd (Sum.inl i) F x • fderiv ℝ (pd (Sum.inr i) G) x
          + pd (Sum.inr i) G x • fderiv ℝ (pd (Sum.inl i) F) x)
        - (pd (Sum.inr i) F x • fderiv ℝ (pd (Sum.inl i) G) x
          + pd (Sum.inl i) G x • fderiv ℝ (pd (Sum.inr i) F) x))) x :=
    HasFDerivAt.fun_sum fun i _ =>
      ((hd (Sum.inl i) F hF).mul (hd (Sum.inr i) G hG)).sub
        ((hd (Sum.inr i) F hF).mul (hd (Sum.inl i) G hG))
  have e : pd μ (canonicalBracket F G) x
      = fderiv ℝ (fun y => ∑ i, (pd (Sum.inl i) F y * pd (Sum.inr i) G y
        - pd (Sum.inr i) F y * pd (Sum.inl i) G y)) x (Pi.single μ 1) := rfl
  rw [e, h.fderiv]
  simp only [sum_apply, sub_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pd]
  ring

/-- II.05.T04 (2), the bracket, for observables and `H` of class `C²` and `n` degrees of
freedom: if `{F, H} = 0` and `{G, H} = 0` everywhere, then the bracket `{F, G}`, which is of
class `C¹`, satisfies `{{F, G}, H} = 0` everywhere; by statement 1 it is conserved. -/
theorem conserved_bracket_class_two (F G H : (n ⊕ n → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H) (h1 : ∀ x, canonicalBracket F H x = 0)
    (h2 : ∀ x, canonicalBracket G H x = 0) (x : n ⊕ n → ℝ) :
    canonicalBracket (canonicalBracket F G) H x = 0 := by
  have hz : ∀ (K : (n ⊕ n → ℝ) → ℝ), (∀ y, canonicalBracket K H y = 0) → ∀ μ,
      pd μ (canonicalBracket K H) x = 0 := by
    intro K hK μ
    have : canonicalBracket K H = fun _ => (0 : ℝ) := funext hK
    rw [this, pd_const]
  have sym : ∀ (K : (n ⊕ n → ℝ) → ℝ), ContDiff ℝ 2 K → ∀ μ ν : n ⊕ n,
      pd μ (pd ν K) x = pd ν (pd μ K) x := fun K hK μ ν => congrFun (pd_comm μ ν hK) x
  have hgoal : canonicalBracket (canonicalBracket F G) H x
      = ∑ j, (pd (Sum.inl j) (canonicalBracket F G) x * pd (Sum.inr j) H x
        - pd (Sum.inr j) (canonicalBracket F G) x * pd (Sum.inl j) H x) := rfl
  rw [hgoal]
  simp only [pd_canonicalBracket _ F G hF hG]
  exact jacobi_algebra
    (fun i => pd (Sum.inl i) F x) (fun i => pd (Sum.inr i) F x)
    (fun i => pd (Sum.inl i) G x) (fun i => pd (Sum.inr i) G x)
    (fun i => pd (Sum.inl i) H x) (fun i => pd (Sum.inr i) H x)
    (fun i j => pd (Sum.inl i) (pd (Sum.inl j) F) x) (fun i j => pd (Sum.inl i) (pd (Sum.inr j) F) x)
    (fun i j => pd (Sum.inr i) (pd (Sum.inl j) F) x) (fun i j => pd (Sum.inr i) (pd (Sum.inr j) F) x)
    (fun i j => pd (Sum.inl i) (pd (Sum.inl j) G) x) (fun i j => pd (Sum.inl i) (pd (Sum.inr j) G) x)
    (fun i j => pd (Sum.inr i) (pd (Sum.inl j) G) x) (fun i j => pd (Sum.inr i) (pd (Sum.inr j) G) x)
    (fun i j => pd (Sum.inl i) (pd (Sum.inl j) H) x) (fun i j => pd (Sum.inl i) (pd (Sum.inr j) H) x)
    (fun i j => pd (Sum.inr i) (pd (Sum.inl j) H) x) (fun i j => pd (Sum.inr i) (pd (Sum.inr j) H) x)
    (fun i j => sym F hF _ _) (fun i j => sym F hF _ _) (fun i j => sym F hF _ _)
    (fun i j => sym G hG _ _) (fun i j => sym G hG _ _) (fun i j => sym G hG _ _)
    (fun i j => sym H hH _ _) (fun i j => sym H hH _ _) (fun i j => sym H hH _ _)
    (fun i => by
      have := hz F h1 (Sum.inl i)
      rw [pd_canonicalBracket _ F H hF hH] at this
      exact this)
    (fun i => by
      have := hz F h1 (Sum.inr i)
      rw [pd_canonicalBracket _ F H hF hH] at this
      exact this)
    (fun i => by
      have := hz G h2 (Sum.inl i)
      rw [pd_canonicalBracket _ G H hG hH] at this
      exact this)
    (fun i => by
      have := hz G h2 (Sum.inr i)
      rw [pd_canonicalBracket _ G H hG hH] at this
      exact this)

/-- II.05.T04 (2), the product, for differentiable observables (in particular of class `C²`)
and `n` degrees of freedom: `{F G, H} = F {G, H} + G {F, H}`, so the product of two observables
with `{F, H} = 0` and `{G, H} = 0` satisfies `{F G, H} = 0`. -/
theorem conserved_product_class_two (F G H : (n ⊕ n → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (x : n ⊕ n → ℝ) :
    canonicalBracket (fun y => F y * G y) H x
        = F x * canonicalBracket G H x + G x * canonicalBracket F H x ∧
    (canonicalBracket F H x = 0 → canonicalBracket G H x = 0 →
      canonicalBracket (fun y => F y * G y) H x = 0) := by
  have e : canonicalBracket (fun y => F y * G y) H x
      = F x * canonicalBracket G H x + G x * canonicalBracket F H x := by
    simp only [canonicalBracket, pd_mul _ hF hG]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨e, fun h1 h2 => ?_⟩
  rw [e, h1, h2]; ring

end BracketClassTwo

/-! ## II.08.C02: the weights of a solution of the rate equation are positive -/

section RateEquationPositivity

open Finset

/-- II.08.C02, an auxiliary derivative: the square of the negative part, `(min y 0)²`, is
differentiable with derivative `2 min y 0`. -/
theorem hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    rw [min_eq_left hx.le]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · subst hx
    rw [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h1 : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    have h2 : |min h 0| ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [abs_nonneg h]
  · have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    rw [min_eq_right hx.le, mul_zero]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [min_eq_right (le_of_lt hy)]; norm_num

/-- II.08.C02, the weights stay not negative: for rates that are not negative, weights that are
continuous for `t ≥ 0`, satisfy the rate equation for `t > 0` and are not negative at the start
are not negative at every later time. -/
theorem weights_stay_nonneg {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (p : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (p i) (Set.Ici 0))
    (hp : ∀ i t, 0 < t → HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t)
    (h0 : ∀ i, 0 ≤ p i 0) (i : ι) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ p i t := by
  set N : ℝ → ℝ := fun s => ∑ j, (min (p j s) 0) ^ 2 with hN
  set w : ℝ := ∑ a, ∑ b, W a b with hw
  have hwle : ∀ a b, W a b ≤ w := by
    intro a b
    have h1 : W a b ≤ ∑ b', W a b' :=
      Finset.single_le_sum (fun b' _ => hW a b') (Finset.mem_univ b)
    have h2 : ∑ b', W a b' ≤ w :=
      Finset.single_le_sum (f := fun a' => ∑ b', W a' b')
        (fun a' _ => Finset.sum_nonneg fun b' _ => hW a' b') (Finset.mem_univ a)
    exact h1.trans h2
  set C : ℝ := 2 * (Fintype.card ι : ℝ) * w with hC
  have hNd : ∀ s, 0 < s → HasDerivAt N
      (∑ j, 2 * min (p j s) 0 * ∑ l, (W j l * p l s - W l j * p j s)) s := by
    intro s hs
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_min_zero_sq (p j s)).comp s (hp j s hs)
  have hbound : ∀ s, (∑ j, 2 * min (p j s) 0 * ∑ l, (W j l * p l s - W l j * p j s)) ≤ C * N s := by
    intro s
    have hterm : ∀ j l, 2 * min (p j s) 0 * (W j l * p l s - W l j * p j s)
        ≤ w * ((min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2) := by
      intro j l
      have hmj : min (p j s) 0 ≤ 0 := min_le_right _ _
      have hml : min (p l s) 0 ≤ p l s := min_le_left _ _
      have hsq : min (p j s) 0 * p j s = (min (p j s) 0) ^ 2 := by
        rcases le_total (p j s) 0 with h | h
        · rw [min_eq_left h]; ring
        · rw [min_eq_right h]; ring
      have h1 : min (p j s) 0 * p l s ≤ min (p j s) 0 * min (p l s) 0 :=
        mul_le_mul_of_nonpos_left hml hmj
      have h2 : 2 * (min (p j s) 0 * min (p l s) 0)
          ≤ (min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2 := by
        nlinarith [sq_nonneg (min (p j s) 0 - min (p l s) 0)]
      have h3 : 0 ≤ (min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2 := by positivity
      have h4 : 0 ≤ W l j * (min (p j s) 0) ^ 2 := mul_nonneg (hW l j) (sq_nonneg _)
      calc 2 * min (p j s) 0 * (W j l * p l s - W l j * p j s)
          = 2 * W j l * (min (p j s) 0 * p l s) - 2 * (W l j * (min (p j s) 0 * p j s)) := by ring
        _ ≤ 2 * W j l * (min (p j s) 0 * min (p l s) 0) - 2 * (W l j * (min (p j s) 0) ^ 2) := by
          rw [hsq]
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hW j l))
          linarith
        _ ≤ W j l * ((min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2) := by
          have := mul_le_mul_of_nonneg_left h2 (hW j l)
          linarith
        _ ≤ w * ((min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2) :=
          mul_le_mul_of_nonneg_right (hwle j l) h3
    calc (∑ j, 2 * min (p j s) 0 * ∑ l, (W j l * p l s - W l j * p j s))
        = ∑ j, ∑ l, 2 * min (p j s) 0 * (W j l * p l s - W l j * p j s) :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j, ∑ l, w * ((min (p j s) 0) ^ 2 + (min (p l s) 0) ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hterm j l
      _ = C * N s := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum, hN, hC]
          ring
  have hNc : ContinuousOn N (Set.Ici 0) :=
    continuousOn_finsetSum _ fun j _ =>
      (((continuous_id.min continuous_const).pow 2 : Continuous fun y : ℝ => (min y 0) ^ 2)).comp_continuousOn
        (hc j)
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hF : ∀ s, 0 < s → HasDerivAt (fun s => N s * Real.exp (-(C * s)))
      ((∑ j, 2 * min (p j s) 0 * ∑ l, (W j l * p l s - W l j * p j s)) * Real.exp (-(C * s))
        + N s * (Real.exp (-(C * s)) * -C)) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (-(C * s))) (Real.exp (-(C * s)) * -C) s := by
      have := (((hasDerivAt_id s).const_mul C).neg).exp
      simpa using this
    exact (hNd s hs).mul he
  have hanti : AntitoneOn (fun s => N s * Real.exp (-(C * s))) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hNc.mul (Continuous.continuousOn (by fun_prop))) ?_ ?_
    · rw [hint]; intro s hs
      exact (hF s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [hint] at hs
      rw [(hF s hs).deriv]
      have b := hbound s
      have pe := Real.exp_pos (-(C * s))
      nlinarith
  have hN0 : N 0 = 0 := by
    simp only [hN]
    exact Finset.sum_eq_zero fun j _ => by rw [min_eq_right (h0 j)]; norm_num
  have hNt : N t ≤ 0 := by
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hN0, zero_mul] at h
    have pe := Real.exp_pos (-(C * t))
    by_contra hcon
    push Not at hcon
    have := mul_pos hcon pe
    linarith
  have hNnn : ∀ j, 0 ≤ (min (p j t) 0) ^ 2 := fun j => sq_nonneg _
  have hzero : (min (p i t) 0) ^ 2 = 0 := by
    have h1 : (min (p i t) 0) ^ 2 ≤ N t :=
      Finset.single_le_sum (f := fun j => (min (p j t) 0) ^ 2) (fun j _ => hNnn j)
        (Finset.mem_univ i)
    linarith [hNnn i]
  have hmin : min (p i t) 0 = 0 := by
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hzero
  by_contra hcon
  push Not at hcon
  rw [min_eq_left hcon.le] at hmin
  linarith

/-- II.08.C02 (2), the weights are positive after the start: for rates that are all positive,
weights that are continuous for `t ≥ 0`, satisfy the rate equation for `t > 0`, and at the start
are not negative with sum one, satisfy `pᵢ(t) ≥ pᵢ(0) e^{-λᵢ t}` for `t ≥ 0`, with `λᵢ` the total
rate out of the level `i`, and `pᵢ(t) > 0` for every `t > 0`, also for a weight that is zero at
the start. -/
theorem weights_positive_after_start {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    (hW : ∀ i j, 0 < W i j) (p : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (p i) (Set.Ici 0))
    (hp : ∀ i t, 0 < t → HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t)
    (h0 : ∀ i, 0 ≤ p i 0) (hsum : ∑ i, p i 0 = 1) :
    (∀ i t, 0 ≤ t → p i 0 * Real.exp (-((∑ j, W j i) * t)) ≤ p i t) ∧
    ∀ i t, 0 < t → 0 < p i t := by
  have hnn : ∀ i t, 0 ≤ t → 0 ≤ p i t :=
    weights_stay_nonneg W (fun i j => (hW i j).le) p hc hp h0
  have hsplit : ∀ i t, ∑ j, (W i j * p j t - W j i * p i t)
      = ∑ j, W i j * p j t - (∑ j, W j i) * p i t := by
    intro i t
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have hlow : ∀ i t, 0 ≤ t → p i 0 * Real.exp (-((∑ j, W j i) * t)) ≤ p i t := by
    intro i t ht
    refine positivity_kept' (p i) (fun t => ∑ j, (W i j * p j t - W j i * p i t)) (∑ j, W j i)
      (hc i) (fun s hs => hp i s hs) (fun s hs => ?_) t ht
    rw [hsplit]
    have : 0 ≤ ∑ j, W i j * p j s :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hW i j).le (hnn j s hs.le)
    linarith
  refine ⟨hlow, ?_⟩
  intro i t ht
  -- a level that carries weight at the start
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, p i 0 = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (h0 i)
    rw [this] at hsum
    exact zero_ne_one hsum
  have hjpos : ∀ s, 0 ≤ s → 0 < p j s := fun s hs =>
    lt_of_lt_of_le (mul_pos hj (Real.exp_pos _)) (hlow j s hs)
  set lam : ℝ := ∑ l, W l i with hlam
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hg : ∀ s, 0 < s → HasDerivAt (fun s => p i s * Real.exp (lam * s))
      ((∑ l, (W i l * p l s - W l i * p i s)) * Real.exp (lam * s)
        + p i s * (Real.exp (lam * s) * lam)) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    exact (hp i s hs).mul he
  have hmono : StrictMonoOn (fun s => p i s * Real.exp (lam * s)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((hc i).mul (Continuous.continuousOn (by fun_prop))) ?_
    intro s hs
    rw [hint] at hs
    have hs' : (0 : ℝ) < s := hs
    rw [(hg s hs').deriv, hsplit]
    have pe := Real.exp_pos (lam * s)
    have h1 : W i j * p j s ≤ ∑ l, W i l * p l s :=
      Finset.single_le_sum (f := fun l => W i l * p l s)
        (fun l _ => mul_nonneg (hW i l).le (hnn l s hs'.le)) (Finset.mem_univ j)
    have h2 : 0 < W i j * p j s := mul_pos (hW i j) (hjpos s hs'.le)
    have h3 : (∑ l, W i l * p l s - lam * p i s) * Real.exp (lam * s)
        + p i s * (Real.exp (lam * s) * lam) = (∑ l, W i l * p l s) * Real.exp (lam * s) := by
      ring
    rw [h3]
    exact mul_pos (lt_of_lt_of_le h2 h1) pe
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have pe := Real.exp_pos (lam * t)
  have : 0 < p i t * Real.exp (lam * t) := lt_of_le_of_lt (h0 i) h
  exact (pos_iff_pos_of_mul_pos this).mpr pe

end RateEquationPositivity

/-! ## II.04.T02: the first variation and the Euler–Lagrange equation for a general `L` -/

section EulerLagrange

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T02, premise L1: the action `S[q] = ∫ L(q, q̇, t) dt` over `[t₀, t₁]`, for positions
and rates in a real normed space. -/
noncomputable def actionOn (L : E × E × ℝ → ℝ) (t₀ t₁ : ℝ) (q : ℝ → E) : ℝ :=
  ∫ t in t₀..t₁, L (q t, deriv q t, t)

/-- II.04.T02: the derivative `L_q` of `L` in the position, along a history. -/
noncomputable def forceAlong (L : E × E × ℝ → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (q t, deriv q t, t)).comp (ContinuousLinearMap.inl ℝ E (E × ℝ))

/-- II.04.T02: the derivative `L_v` of `L` in the rate (the momentum), along a history. -/
noncomputable def momentumAlong (L : E × E × ℝ → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (q t, deriv q t, t)).comp
    ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp (ContinuousLinearMap.inl ℝ E ℝ))

/-- II.04.T02: the differential of `L` on a variation is `L_q η + L_v η̇`. -/
theorem lagrangian_differential_split (L : E × E × ℝ → ℝ) (q : ℝ → E) (t : ℝ) (a b : E) :
    fderiv ℝ L (q t, deriv q t, t) (a, b, 0) = forceAlong L q t a + momentumAlong L q t b := by
  simp only [forceAlong, momentumAlong, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

/-- II.04.T02, differentiation under the integral: for `L` of class `C¹` and a history and a
variation of class `C¹`, the action along `q + ε η` is differentiable in `ε` at zero, with
derivative `dS_q[η] = ∫ (L_q η + L_v η̇) dt`. -/
theorem action_first_variation (L : E × E × ℝ → ℝ) (hL : ContDiff ℝ 1 L) (q η : ℝ → E)
    (hq : ContDiff ℝ 1 q) (hη : ContDiff ℝ 1 η) (t₀ t₁ : ℝ) :
    HasDerivAt (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t))
      (∫ t in t₀..t₁, fderiv ℝ L (q t, deriv q t, t) (η t, deriv η t, 0)) 0 := by
  have hqc : Continuous q := hq.continuous
  have hηc : Continuous η := hη.continuous
  have hq' : Continuous (deriv q) := hq.continuous_deriv le_rfl
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hqd : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hηd : Differentiable ℝ η := hη.differentiable one_ne_zero
  have hLc : Continuous L := hL.continuous
  have hdL : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hLd : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hfun : (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t))
      = fun ε => ∫ t in t₀..t₁, L (q t + ε • η t, deriv q t + ε • deriv η t, t) := by
    funext ε
    unfold actionOn
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : deriv (fun s => q s + ε • η s) t = deriv q t + ε • deriv η t :=
      ((hqd t).hasDerivAt.add ((hηd t).hasDerivAt.const_smul ε)).deriv
    simp only [this]
  rw [hfun]
  have hγ : Continuous (fun z : ℝ × ℝ =>
      (q z.2 + z.1 • η z.2, deriv q z.2 + z.1 • deriv η z.2, z.2)) := by fun_prop
  have hF'cont : Continuous (fun z : ℝ × ℝ =>
      fderiv ℝ L (q z.2 + z.1 • η z.2, deriv q z.2 + z.1 • deriv η z.2, z.2)
        (η z.2, deriv η z.2, (0 : ℝ))) :=
    (hdL.comp hγ).clm_apply (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := t₀) (b := t₁))).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc t₀ t₁) hF'cont.continuousOn
  have hFc : ∀ ε : ℝ, Continuous
      (fun t => L (q t + ε • η t, deriv q t + ε • deriv η t, t)) := fun ε => by fun_prop
  have hF'c : ∀ ε : ℝ, Continuous (fun t => fderiv ℝ L (q t + ε • η t,
      deriv q t + ε • deriv η t, t) (η t, deriv η t, (0 : ℝ))) := fun ε =>
    (hdL.comp (by fun_prop)).clm_apply (by fun_prop)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ε t => L (q t + ε • η t, deriv q t + ε • deriv η t, t))
    (F' := fun ε t => fderiv ℝ L (q t + ε • η t, deriv q t + ε • deriv η t, t)
      (η t, deriv η t, (0 : ℝ)))
    (x₀ := (0 : ℝ)) (a := t₀) (b := t₁) (bound := fun _ => M) (s := Set.Icc (-1 : ℝ) 1)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun ε => (hFc ε).aestronglyMeasurable)
    ((hFc 0).intervalIntegrable _ _)
    (hF'c 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε =>
      hM (ε, t) ⟨hε, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ε _ => by
      have hg : HasDerivAt (fun x : ℝ => (q t + x • η t, deriv q t + x • deriv η t, t))
          (η t, deriv η t, (0 : ℝ)) ε := by
        have h1 : HasDerivAt (fun x : ℝ => q t + x • η t) (η t) ε := by
          simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (q t)
        have h2 : HasDerivAt (fun x : ℝ => deriv q t + x • deriv η t) (deriv η t) ε := by
          simpa using ((hasDerivAt_id ε).smul_const (deriv η t)).const_add (deriv q t)
        exact h1.prodMk (h2.prodMk (hasDerivAt_const ε t))
      exact (hLd _).hasFDerivAt.comp_hasDerivAt ε hg)
  have h2 := key.2
  simp only [zero_smul, add_zero] at h2
  exact h2

/-- II.04.T02, the formula with the boundary term: for `L` and the history of class `C²` and a
variation of class `C¹`,
`∫ (L_q η + L_v η̇) dt = ∫ (L_q - d/dt L_v) η dt + [L_v η]` between `t₀` and `t₁`. -/
theorem first_variation_by_parts (L : E × E × ℝ → ℝ) (hL : ContDiff ℝ 2 L) (q η : ℝ → E)
    (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 1 η) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, fderiv ℝ L (q t, deriv q t, t) (η t, deriv η t, 0)
      = (∫ t in t₀..t₁, (forceAlong L q t - deriv (momentumAlong L q) t) (η t))
        + (momentumAlong L q t₁ (η t₁) - momentumAlong L q t₀ (η t₀)) := by
  have hq1 : ContDiff ℝ 1 (deriv q) := ContDiff.deriv' (n := 1) hq
  have hγ : ContDiff ℝ 1 (fun t : ℝ => (q t, deriv q t, t)) :=
    (hq.of_le (by norm_num)).prodMk (hq1.prodMk contDiff_id)
  have hdL : ContDiff ℝ 1 (fderiv ℝ L) := hL.fderiv_right (m := 1) (by norm_num)
  have hP : ContDiff ℝ 1 (momentumAlong L q) := (hdL.comp hγ).clm_comp contDiff_const
  have hQ : ContDiff ℝ 1 (forceAlong L q) := (hdL.comp hγ).clm_comp contDiff_const
  have hP' : Continuous (deriv (momentumAlong L q)) := hP.continuous_deriv le_rfl
  have hηc : Continuous η := hη.continuous
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hder : ∀ t, HasDerivAt (fun s => momentumAlong L q s (η s))
      (deriv (momentumAlong L q) t (η t) + momentumAlong L q t (deriv η t)) t := fun t =>
    ((hP.differentiable one_ne_zero t).hasDerivAt).clm_apply
      ((hη.differentiable one_ne_zero t).hasDerivAt)
  have hc1 : Continuous (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) (η t)) :=
    (hQ.continuous.sub hP').clm_apply hηc
  have hc2 : Continuous (fun t => deriv (momentumAlong L q) t (η t)
      + momentumAlong L q t (deriv η t)) :=
    (hP'.clm_apply hηc).add (hP.continuous.clm_apply hη')
  have hftc : ∫ t in t₀..t₁, (deriv (momentumAlong L q) t (η t)
      + momentumAlong L q t (deriv η t))
      = momentumAlong L q t₁ (η t₁) - momentumAlong L q t₀ (η t₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc2.intervalIntegrable _ _)
  rw [← hftc, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [lagrangian_differential_split, sub_apply]
  ring

/-- II.04.T02, stationarity: for `L` of class `C²` and a history of class `C²` on `[t₀, t₁]`,
`t₀ < t₁`, the first variation `dS_q[η]` vanishes for every variation `η` of class `C²` with
`η(t₀) = η(t₁) = 0` exactly when the Euler–Lagrange equation `d/dt L_v = L_q` holds on
`[t₀, t₁]`. -/
theorem stationary_iff_euler_lagrange (L : E × E × ℝ → ℝ) (hL : ContDiff ℝ 2 L) (q : ℝ → E)
    (hq : ContDiff ℝ 2 q) (t₀ t₁ : ℝ) (h01 : t₀ < t₁) :
    (∀ η : ℝ → E, ContDiff ℝ 2 η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁, deriv (momentumAlong L q) t = forceAlong L q t := by
  have hq1 : ContDiff ℝ 1 (deriv q) := ContDiff.deriv' (n := 1) hq
  have hγ : ContDiff ℝ 1 (fun t : ℝ => (q t, deriv q t, t)) :=
    (hq.of_le (by norm_num)).prodMk (hq1.prodMk contDiff_id)
  have hdL : ContDiff ℝ 1 (fderiv ℝ L) := hL.fderiv_right (m := 1) (by norm_num)
  have hP : ContDiff ℝ 1 (momentumAlong L q) := (hdL.comp hγ).clm_comp contDiff_const
  have hQ : ContDiff ℝ 1 (forceAlong L q) := (hdL.comp hγ).clm_comp contDiff_const
  have hP' : Continuous (deriv (momentumAlong L q)) := hP.continuous_deriv le_rfl
  have hvar : ∀ η : ℝ → E, ContDiff ℝ 2 η → η t₀ = 0 → η t₁ = 0 →
      HasDerivAt (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t))
        (∫ t in t₀..t₁, (forceAlong L q t - deriv (momentumAlong L q) t) (η t)) 0 := by
    intro η hη h0 h1
    have h := action_first_variation L (hL.of_le (by norm_num)) q η (hq.of_le (by norm_num))
      (hη.of_le (by norm_num)) t₀ t₁
    rw [first_variation_by_parts L hL q η hq (hη.of_le (by norm_num)) t₀ t₁, h0, h1] at h
    simpa using h
  constructor
  · intro hstat t ht
    -- each component of the bracket vanishes on the interval
    have hcomp : ∀ e : E, Set.EqOn
        (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) e) (fun _ => (0 : ℝ))
        (Set.Icc t₀ t₁) := by
      intro e
      have hfc : Continuous (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) e) :=
        (hQ.continuous.sub hP').clm_apply continuous_const
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo t₀ t₁ →
          (forceAlong L q x - deriv (momentumAlong L q) x) e = 0 := by
        refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hfc.locallyIntegrable.locallyIntegrableOn _) ?_
        intro g hg _ hsupp
        have hg0 : ∀ x, x ∉ Set.Ioo t₀ t₁ → g x = 0 := fun x hx =>
          image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
        have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hg 2
        have hη : ContDiff ℝ 2 (fun t => g t • e) := hg2.smul contDiff_const
        have h0 : (fun t => g t • e) t₀ = 0 := by
          simp [hg0 t₀ (fun h => lt_irrefl _ h.1)]
        have h1 : (fun t => g t • e) t₁ = 0 := by
          simp [hg0 t₁ (fun h => lt_irrefl _ h.2)]
        have hzero := (hvar _ hη h0 h1).unique (hstat _ hη h0 h1)
        have hint : ∫ x, g x • (forceAlong L q x - deriv (momentumAlong L q) x) e
            = ∫ x in t₀..t₁, (forceAlong L q x - deriv (momentumAlong L q) x) (g x • e) := by
          rw [intervalIntegral.integral_of_le h01.le,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc t₀ t₁)
              (fun x hx => by
                rw [hg0 x (fun h => hx ⟨h.1, h.2.le⟩), zero_smul])]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
          simp only [map_smul, smul_eq_mul]
        rw [hint]
        exact hzero
      have hIoo : Set.EqOn (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) e)
          (fun _ => (0 : ℝ)) (Set.Ioo t₀ t₁) := by
        refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hfc.continuousOn continuousOn_const ?_
        · exact (ae_restrict_iff' measurableSet_Ioo).mpr hae
        · rw [isOpen_Ioo.interior_eq]; exact subset_closure
      have hcl := hIoo.closure hfc continuous_const
      rwa [closure_Ioo h01.ne] at hcl
    refine ContinuousLinearMap.ext fun e => ?_
    have := hcomp e ht
    simp only [sub_apply] at this
    linarith
  · intro hEL η hη h0 h1
    have h := hvar η hη h0 h1
    have hz : ∫ t in t₀..t₁, (forceAlong L q t - deriv (momentumAlong L q) t) (η t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le h01.le] at ht
        simp only [hEL t ht, sub_self, zero_apply]
    rw [hz] at h
    exact h

end EulerLagrange

/-! ## II.04.T03: the Lagrangian of chapter 2 inserted in II.04.T02 -/

section NewtonianStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.04.T03, the insertion in II.04.T02, for `V` of class `C²`: for
`L = m |v|²/2 - V(q)` and a history of class `C²` on `[t₀, t₁]`, `t₀ < t₁`, the momentum along
the history is `m q̇`, and the action is stationary under the variations of class `C²` that
vanish at the two ends exactly when `m q̈ = -∇V(q)` on `[t₀, t₁]`, written
`m ⟨q̈, e⟩ = -dV(q)[e]` for every vector `e`. -/
theorem newtonian_stationary_iff (m : ℝ) (V : E → ℝ) (hV : ContDiff ℝ 2 V) (q : ℝ → E)
    (hq : ContDiff ℝ 2 q) (t₀ t₁ : ℝ) (h01 : t₀ < t₁) :
    (∀ t, momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q t
        = m • innerSL ℝ (deriv q t)) ∧
    ((∀ η : ℝ → E, ContDiff ℝ 2 η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => actionOn (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1)
          t₀ t₁ (fun t => q t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁, ∀ e : E,
        m * inner ℝ (deriv (deriv q) t) e = -fderiv ℝ V (q t) e) := by
  have hLc : ContDiff ℝ 2 (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) := by
    have h1 : ContDiff ℝ 2 (fun z : E × E × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ 2 (fun z : E × E × ℝ => z.1) := contDiff_fst
    exact (contDiff_const.mul (h1.norm_sq ℝ)).sub (hV.comp h2)
  have hfd : ∀ z : E × E × ℝ, HasFDerivAt (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1)
      ((m / 2) • ((2 : ℕ) • (innerSL ℝ z.2.1).comp
          ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))))
        - (fderiv ℝ V z.1).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))) z := by
    intro z
    have h1 : HasFDerivAt (fun z : E × E × ℝ => z.2.1)
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))) z :=
      (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp z hasFDerivAt_snd
    have h2 : HasFDerivAt (fun z : E × E × ℝ => V z.1)
        ((fderiv ℝ V z.1).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))) z :=
      ((hV.differentiable (by norm_num)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    exact ((h1.norm_sq).const_mul (m / 2)).sub h2
  have hmom : ∀ t, momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q t
      = m • innerSL ℝ (deriv q t) := by
    intro t
    unfold momentumAlong
    rw [(hfd _).fderiv]
    refine ContinuousLinearMap.ext fun e => ?_
    simp
    ring
  have hforce : ∀ t, forceAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q t
      = -fderiv ℝ V (q t) := by
    intro t
    unfold forceAlong
    rw [(hfd _).fderiv]
    refine ContinuousLinearMap.ext fun e => ?_
    simp
  have hq2 : Differentiable ℝ (deriv q) := hq.differentiable_deriv_two
  have hmomd : ∀ t, deriv (momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q) t
      = m • innerSL ℝ (deriv (deriv q) t) := by
    intro t
    have hfun : momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q
        = fun t => m • innerSL ℝ (deriv q t) := funext hmom
    rw [hfun]
    have h1 : HasDerivAt (fun t => innerSL ℝ (deriv q t)) (innerSL ℝ (deriv (deriv q) t)) t :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hq2 t).hasDerivAt
    exact (h1.const_smul m).deriv
  refine ⟨hmom, ?_⟩
  rw [stationary_iff_euler_lagrange _ hLc q hq t₀ t₁ h01]
  constructor
  · intro h t ht e
    have := congrArg (fun f : E →L[ℝ] ℝ => f e) (h t ht)
    simp only [hmomd, hforce] at this
    simpa using this
  · intro h t ht
    rw [hmomd, hforce]
    refine ContinuousLinearMap.ext fun e => ?_
    simpa using h t ht e

end NewtonianStationarity

/-! ## II.04.T04: the action functional of pairs -/

section PairAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T04: the integrand `p q̇ - H(q, p, t)` of the action functional of pairs, as a
Lagrangian on the pairs `(q, p)` of a position and a momentum (a functional on rates); its
argument is `((q, p), (q̇, ṗ), t)`. -/
noncomputable def pairLagrangian (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) :
    (E × (E →L[ℝ] ℝ)) × (E × (E →L[ℝ] ℝ)) × ℝ → ℝ :=
  fun w => w.1.2 w.2.1.1 - H (w.1.1, w.1.2, w.2.2)

/-- II.04.T04, stationarity of the action functional of pairs: for `H` of class `C²` and a
pair history `z = (q, p)` of class `C²` on `[t₀, t₁]`, `t₀ < t₁`, the first variation of
`∫ (p q̇ - H) dt` vanishes for all variations `(δq, δp)` of class `C²` with `δq = 0` at the two
end points (`δp` free) exactly when the canonical equations hold on `[t₀, t₁]`:
`q̇ = ∂_p H` (tested on every functional `π`: `π(q̇) = dH(0, π, 0)`) and `ṗ = -∂_q H`. -/
theorem pair_action_stationary_iff (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    (z : ℝ → E × (E →L[ℝ] ℝ)) (hz : ContDiff ℝ 2 z) (t₀ t₁ : ℝ) (h01 : t₀ < t₁) :
    (∀ η : ℝ → E × (E →L[ℝ] ℝ), ContDiff ℝ 2 η → (η t₀).1 = 0 → (η t₁).1 = 0 →
        HasDerivAt (fun ε : ℝ => actionOn (pairLagrangian H) t₀ t₁ (fun t => z t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁,
        (∀ π : E →L[ℝ] ℝ, π (deriv z t).1 = fderiv ℝ H ((z t).1, (z t).2, t) (0, π, 0)) ∧
        (∀ e : E, (deriv z t).2 e = -fderiv ℝ H ((z t).1, (z t).2, t) (e, 0, 0)) := by
  -- the three linear maps of which the Lagrangian is composed
  set c : (E × (E →L[ℝ] ℝ)) × (E × (E →L[ℝ] ℝ)) × ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.fst ℝ _ _) with hc
  set u : (E × (E →L[ℝ] ℝ)) × (E × (E →L[ℝ] ℝ)) × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp
      ((ContinuousLinearMap.fst ℝ (E × (E →L[ℝ] ℝ)) ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    with hu
  set g : (E × (E →L[ℝ] ℝ)) × (E × (E →L[ℝ] ℝ)) × ℝ →L[ℝ] E × (E →L[ℝ] ℝ) × ℝ :=
    ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ (E × (E →L[ℝ] ℝ)) ℝ).comp (ContinuousLinearMap.snd ℝ _ _)))
    with hg
  have hLeq : pairLagrangian H = fun w => (c w) (u w) - H (g w) := rfl
  have hL : ContDiff ℝ 2 (pairLagrangian H) := by
    rw [hLeq]
    exact (c.contDiff.clm_apply u.contDiff).sub (hH.comp g.contDiff)
  have hfd : ∀ w, HasFDerivAt (pairLagrangian H)
      ((c w).comp u + c.flip (u w) - (fderiv ℝ H (g w)).comp g) w := by
    intro w
    rw [hLeq]
    exact (c.hasFDerivAt.clm_apply u.hasFDerivAt).sub
      (((hH.differentiable (by norm_num)) (g w)).hasFDerivAt.comp w g.hasFDerivAt)
  have hmom : ∀ t, momentumAlong (pairLagrangian H) z t
      = (z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := by
    intro t
    unfold momentumAlong
    rw [(hfd _).fderiv]
    refine ContinuousLinearMap.ext fun η => ?_
    simp [hc, hu, hg]
    have h00 : ((0 : E), ((0 : E →L[ℝ] ℝ), (0 : ℝ))) = 0 := rfl
    rw [h00, map_zero]
  have hforce : ∀ t (η : E × (E →L[ℝ] ℝ)), forceAlong (pairLagrangian H) z t η
      = η.2 (deriv z t).1 - fderiv ℝ H ((z t).1, (z t).2, t) (η.1, η.2, 0) := by
    intro t η
    unfold forceAlong
    rw [(hfd _).fderiv]
    simp [hc, hu, hg]
  have hzd : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hmomd : ∀ t, deriv (momentumAlong (pairLagrangian H) z) t
      = (deriv z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := by
    intro t
    have hfun : momentumAlong (pairLagrangian H) z
        = fun t => (z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := funext hmom
    rw [hfun]
    have h1 : HasDerivAt (fun t => (z t).2) (deriv z t).2 t := (hzd t).hasDerivAt.snd
    have h2 := h1.clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)))
    rw [h2.deriv]
    simp
  -- the Euler–Lagrange equation of the pairs is the pair of canonical equations
  have hEL : ∀ t, deriv (momentumAlong (pairLagrangian H) z) t = forceAlong (pairLagrangian H) z t
      ↔ ((∀ π : E →L[ℝ] ℝ, π (deriv z t).1 = fderiv ℝ H ((z t).1, (z t).2, t) (0, π, 0)) ∧
        (∀ e : E, (deriv z t).2 e = -fderiv ℝ H ((z t).1, (z t).2, t) (e, 0, 0))) := by
    intro t
    constructor
    · intro h
      have hη : ∀ η : E × (E →L[ℝ] ℝ), (deriv z t).2 η.1
          = η.2 (deriv z t).1 - fderiv ℝ H ((z t).1, (z t).2, t) (η.1, η.2, 0) := by
        intro η
        have := congrArg (fun f : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ => f η) h
        simp only [hmomd, hforce] at this
        simpa using this
      refine ⟨fun π => ?_, fun e => ?_⟩
      · have := hη (0, π)
        simp only [map_zero] at this
        linarith
      · have := hη (e, 0)
        simpa using this
    · rintro ⟨h1, h2⟩
      refine ContinuousLinearMap.ext fun η => ?_
      rw [hmomd, hforce]
      have hsplit : fderiv ℝ H ((z t).1, (z t).2, t) (η.1, η.2, 0)
          = fderiv ℝ H ((z t).1, (z t).2, t) (η.1, 0, 0)
            + fderiv ℝ H ((z t).1, (z t).2, t) (0, η.2, 0) := by
        rw [← map_add]
        simp
      rw [hsplit, ← h1 η.2]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
      rw [h2 η.1]
      ring
  constructor
  · intro hstat t ht
    refine (hEL t).mp ?_
    refine (stationary_iff_euler_lagrange (pairLagrangian H) hL z hz t₀ t₁ h01).mp ?_ t ht
    intro η hη h0 h1
    exact hstat η hη (by rw [h0]; rfl) (by rw [h1]; rfl)
  · intro hcan η hη h0 h1
    have h := action_first_variation (pairLagrangian H) (hL.of_le (by norm_num)) z η
      (hz.of_le (by norm_num)) (hη.of_le (by norm_num)) t₀ t₁
    rw [first_variation_by_parts (pairLagrangian H) hL z η hz (hη.of_le (by norm_num)) t₀ t₁] at h
    have hz0 : ∫ t in t₀..t₁, (forceAlong (pairLagrangian H) z t
        - deriv (momentumAlong (pairLagrangian H) z) t) (η t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le h01.le] at ht
        simp only [(hEL t).mpr (hcan t ht), sub_self, zero_apply]
    have hb1 : momentumAlong (pairLagrangian H) z t₁ (η t₁) = 0 := by
      rw [hmom]; simp [h1]
    have hb0 : momentumAlong (pairLagrangian H) z t₀ (η t₀) = 0 := by
      rw [hmom]; simp [h0]
    rw [hz0, hb1, hb0] at h
    simpa using h

end PairAction

/-! ## II.07.T04 (1): the source data of charges of a fixed extended shape -/

section ExtendedCharges

/-- II.07.T04 (1), one charge of a fixed extended shape: for a differentiable profile `w`, a
place `r(t)` with rate `v(t)` that is itself differentiable, the density `w(x - r(t))` and the
current `v(t) w(x - r(t))` on time and space are differentiable and satisfy
`∂ₜ w(x - r) + ∇·(v w(x - r)) = 0` at every point. -/
theorem extended_charge_continuity (w : (Fin 3 → ℝ) → ℝ) (hw : Differentiable ℝ w)
    (r v : ℝ → Fin 3 → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun y : SpaceTime => w fun i => y i.succ - r (y 0) i) ∧
    (∀ i, Differentiable ℝ
      (fun y : SpaceTime => v (y 0) i * w fun j => y j.succ - r (y 0) j)) ∧
    ∀ x : SpaceTime, dTime (fun y : SpaceTime => w fun i => y i.succ - r (y 0) i) x
      + fieldDiv (fun i (y : SpaceTime) => v (y 0) i * w fun j => y j.succ - r (y 0) j) x = 0 := by
  -- the derivative of the argument of the profile
  have hg : ∀ x : SpaceTime, HasFDerivAt (fun y : SpaceTime => fun i : Fin 3 => y i.succ - r (y 0) i)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj i.succ : SpaceTime →L[ℝ] ℝ)
          - v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ)) x := by
    intro x
    rw [hasFDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun t => r t i) (v (x 0) i) (x 0) := hasDerivAt_pi.mp (hr (x 0)) i
    have h2 : HasFDerivAt (fun y : SpaceTime => r (y 0) i)
        (v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ)) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t => r t i) (f := fun y : SpaceTime => y 0) x h1
        (hasFDerivAt_apply 0 x)
    exact (hasFDerivAt_apply i.succ x).sub h2
  have hW : ∀ x : SpaceTime, HasFDerivAt (fun y : SpaceTime => w fun i => y i.succ - r (y 0) i)
      ((fderiv ℝ w (fun i => x i.succ - r (x 0) i)).comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          (ContinuousLinearMap.proj i.succ : SpaceTime →L[ℝ] ℝ)
            - v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ))) x := fun x =>
    (hw _).hasFDerivAt.comp x (hg x)
  have hvi : ∀ (i : Fin 3) (x : SpaceTime), HasFDerivAt (fun y : SpaceTime => v (y 0) i)
      (deriv v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ)) x := by
    intro i x
    have h1 : HasDerivAt (fun t => v t i) (deriv v (x 0) i) (x 0) :=
      hasDerivAt_pi.mp (hv (x 0)).hasDerivAt i
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t => v t i) (f := fun y : SpaceTime => y 0) x h1
      (hasFDerivAt_apply 0 x)
  have hCi : ∀ (i : Fin 3) (x : SpaceTime),
      HasFDerivAt (fun y : SpaceTime => v (y 0) i * w fun j => y j.succ - r (y 0) j)
        (v (x 0) i • (fderiv ℝ w (fun i => x i.succ - r (x 0) i)).comp
            (ContinuousLinearMap.pi fun i : Fin 3 =>
              (ContinuousLinearMap.proj i.succ : SpaceTime →L[ℝ] ℝ)
                - v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ))
          + (w fun j => x j.succ - r (x 0) j)
            • (deriv v (x 0) i • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ))) x :=
    fun i x => (hvi i x).mul (hW x)
  refine ⟨fun x => (hW x).differentiableAt, fun i x => (hCi i x).differentiableAt, fun x => ?_⟩
  have e0 : dTime (fun y : SpaceTime => w fun i => y i.succ - r (y 0) i) x
      = -(fderiv ℝ w (fun i => x i.succ - r (x 0) i) (v (x 0))) := by
    show fderiv ℝ (fun y : SpaceTime => w fun i => y i.succ - r (y 0) i) x (Pi.single 0 1) = _
    rw [(hW x).fderiv, ContinuousLinearMap.comp_apply, ← map_neg]
    congr 1
    funext i
    simp
  have es : ∀ i : Fin 3, dSpace i (fun y : SpaceTime => v (y 0) i * w fun j => y j.succ - r (y 0) j) x
      = v (x 0) i * fderiv ℝ w (fun i => x i.succ - r (x 0) i) (Pi.single i 1) := by
    intro i
    show fderiv ℝ (fun y : SpaceTime => v (y 0) i * w fun j => y j.succ - r (y 0) j) x
      (Pi.single i.succ 1) = _
    rw [(hCi i x).fderiv]
    have h1 : (ContinuousLinearMap.pi fun k : Fin 3 =>
          (ContinuousLinearMap.proj k.succ : SpaceTime →L[ℝ] ℝ)
            - v (x 0) k • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ))
        (Pi.single i.succ (1 : ℝ)) = Pi.single i (1 : ℝ) := by
      funext k
      simp [Pi.single_apply, Fin.succ_ne_zero, eq_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, h1, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    simp [Fin.succ_ne_zero]
  have hsum : fderiv ℝ w (fun i => x i.succ - r (x 0) i) (v (x 0))
      = v (x 0) 0 * fderiv ℝ w (fun i => x i.succ - r (x 0) i) (Pi.single 0 1)
        + v (x 0) 1 * fderiv ℝ w (fun i => x i.succ - r (x 0) i) (Pi.single 1 1)
        + v (x 0) 2 * fderiv ℝ w (fun i => x i.succ - r (x 0) i) (Pi.single 2 1) := by
    have hdec : v (x 0) = v (x 0) 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)
        + v (x 0) 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)
        + v (x 0) 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hdec]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [fieldDiv_def]
  simp only [e0, es, hsum]
  ring

/-- II.07.T04 (1), the source data satisfy continuity identically: for finitely many charges
`q a` of fixed extended shapes `w a` (differentiable profiles) at the places `r a (t)` with
differentiable rates `v a (t)`, the source data `ρ = ∑ₐ qₐ wₐ(x - rₐ)` and
`C = ∑ₐ qₐ vₐ wₐ(x - rₐ)` satisfy `∂ₜρ + ∇·C = 0` at every point of time and space. -/
theorem extended_charges_continuity {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (w : ι → (Fin 3 → ℝ) → ℝ) (hw : ∀ a, Differentiable ℝ (w a))
    (r v : ι → ℝ → Fin 3 → ℝ) (hr : ∀ a t, HasDerivAt (r a) (v a t) t)
    (hv : ∀ a, Differentiable ℝ (v a)) (x : SpaceTime) :
    dTime (fun y : SpaceTime => ∑ a, q a * w a fun i => y i.succ - r a (y 0) i) x
      + fieldDiv (fun i (y : SpaceTime) =>
          ∑ a, q a * (v a (y 0) i * w a fun j => y j.succ - r a (y 0) j)) x = 0 := by
  have h := fun a => extended_charge_continuity (w a) (hw a) (r a) (v a) (hr a) (hv a)
  have hpd : ∀ (μ : Fin 4) (f : ι → SpaceTime → ℝ), (∀ a, Differentiable ℝ (f a)) →
      pd μ (fun y => ∑ a, q a * f a y) x = ∑ a, q a * pd μ (f a) x := by
    intro μ f hf
    have hs : HasFDerivAt (fun y => ∑ a, q a * f a y) (∑ a, q a • fderiv ℝ (f a) x) x :=
      HasFDerivAt.fun_sum fun a _ => ((hf a x).hasFDerivAt.const_mul (q a))
    show fderiv ℝ (fun y => ∑ a, q a * f a y) x (Pi.single μ 1) = _
    rw [hs.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl
  rw [fieldDiv_def]
  simp only [dTime, dSpace]
  rw [hpd 0 _ (fun a => (h a).1), hpd _ _ (fun a => (h a).2.1 0), hpd _ _ (fun a => (h a).2.1 1),
    hpd _ _ (fun a => (h a).2.1 2), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha := (h a).2.2 x
  rw [fieldDiv_def] at ha
  simp only [dTime, dSpace] at ha
  rw [← mul_add, ← mul_add, ← mul_add]
  rw [ha, mul_zero]

end ExtendedCharges

end PhaseOne.CoverageClassicalCompletion
