import Mathlib
import AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.FocusingAndFieldEquation
import AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix
import AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators
import AbstractPhysics.Unification.FurtherStatements.ElementaryStatements
import AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics
import AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses
import AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings
import AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature
import AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy
import AbstractPhysics.AbstractStructure.Statistics.LevelMoments

/-!
# Steps of the derivations of Paper II (classical physics) with real derivatives and limits

Statements with complete proofs for steps of "Abstract Physics II: Classical Physics" that the
paper carries out by hand: derivatives along a motion, fields of class `C²` on time and space,
limits, uniqueness of solutions, several degrees of freedom. The theorems, by statement:

* II.02.T01: `group_law_generator_odd`.
* II.02.T02: `exp_generator_hyperbolic`, `exp_generator_shear_lower`,
  `exp_generator_shear_upper`, `exp_generator_circular`, `exp_generator_hyperbolic_neg`,
  `exp_generator_circular_neg`, `shear_members_invariants`, `circular_member_invariant`,
  `hyp_member_coefficients`, `hyperbolic_coefficients_tend_to_shear`,
  `circular_coefficients_tend_to_shear`.
* II.02.C01: `generated_group_unique`, `exp_generator_hyperbolic`.
* II.02.C02: `member_normal_form_relation`, `additive_set_with_interval_is_line`.
* II.02.T05: `reciprocity_excludes_negative_determinant`, `first_row_from_phase`.
* II.02.C03: `matching_condition_cross_multiplied`.
* II.02.C04: `composite_two_directions_keeps_relation`, `exp_boost_first_axis`,
  `exp_boost_second_axis`, `members_two_axes_do_not_commute`,
  `generated_members_do_not_commute`.
* II.03.T01, the corollary on the null source law: `null_source_law_iff`,
  `null_source_law_iff_field`, `null_source_law_iff_trace_free`,
  `null_source_law_iff_congruent`.
* II.03.X01: `euclidean_form_conclusion_fails`.
* II.03.T02: `free_fall_energy_constant`, `free_fall_acceleration`,
  `free_fall_motion_term_bound`, `free_fall_acceleration_at_rest_limit`,
  `free_fall_universal_motion`, `free_fall_first_integral`.
* II.03.T03: `first_order_clock_rate_gradient`, `first_order_acceleration_remainder`.
* II.03.C01, the remark on the constant: `null_source_factor`,
  `cosmological_constant_from_trace`.
* II.03.C04: `flux_law_general_solution`, `flux_profile_normalized`.
* II.05.T01: `canonical_iff_newton`, `kinetic_energy_gradient`, `rate_along_solution`,
  `canonical_equations_pairs`.
* II.05.T02: `work_energy_integral`.
* II.05.T03: `newtonian_energy_constant`, `conservative_work`, `energy_conserved_pairs`.
* II.05.T04: `conserved_iff_bracket_zero`, `translation_invariant_forces_sum_zero`,
  `total_momentum_rate`.
* II.05.T05: `hamiltonian_flow_divergence_free`, `hamiltonian_divergence_free_pairs`.
* II.05.X01: `damped_total_energy_rate`, `damped_work_closed_history`.
* II.05.T06: `frame_metric_rate`, `lengths_kept_iff_skew`, `frame_second_rate`,
  `skew_symmetric_split`, `turning_square_on_perpendicular`.
* II.05.T07: `rigid_body_constants`.
* II.04.T03: `kinetic_lagrangian_gradient`.
* II.04.T05: `hamilton_jacobi_iff_pairs`.
* II.06.T02: `magnetic_divergence_zero`, `faraday_identity`.
* II.06.T03: `representation_freedom`.
* II.06.C01: `maxwell_form`.
* II.06.T01: `continuity_of_sources`.
* II.06.C02: `wave_equations_generator`, `wave_equations_fields`.
* II.06.T05: `sourced_wave_equations`.
* II.06.T06: `energy_balance_fields`, `energyDensity_nonneg`.
* II.07.T01: `rate_along_history`, `force_law_along_history`.
* II.07.T02: `charged_particle_kinetic_rate`.
* II.07.T03: `momentum_balance_fields`.
* II.07.P01: `flux_le_speed_mul_energy`.
* II.08.C01: `gibbs_maximizer_unique_with_zeros`, `exists_beta_of_mean_energy`,
  `existsUnique_beta_of_mean_energy`.
* II.08.C02: `gibbs_weights_stationary`, `entropy_production_displayed_form`,
  `two_level_solution_unique`, `relative_entropy_rate`.
* II.08.C03: `two_level_heat_currents_opposite`.
* II.08.C04: `linear_profile_stationary`.
* II.08.C06: `h_functional_rate`.
* II.09.T02: `gibbs_entropy_eq`, `free_energy_temperature_derivative`.
* II.09.T03: `temperature_derivative`.
* II.10.C03: `joint_mean_energy_split`.
* II.10.T03: `excited_weight_le`, `gibbs_entropy_tendsto_log_multiplicity`.
* II.10.C08: `system_weights_stay_positive`.
* II.11.P01: `electromagnetic_constant_not_fixed`.

The remaining declarations are the definitions of the fields on time and space and the lemmas
used in the proofs.
-/

namespace PhaseOne.CoverageClassical

open Matrix Filter Topology


section NullSourceLawPiece

open Matrix Filter Topology
open AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section NullSourceLaw

variable {m : ℕ}

/-- II.03.T01, corollary on the null source law: the Minkowski form is its own inverse. Used for
the traces. -/
theorem minkowski_mul_self (m : ℕ) : minkowski m * minkowski m = 1 := by
  unfold minkowski
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h]

/-- II.03.T01, corollary on the null source law: the trace of the square of the Minkowski form is
the dimension `m + 1`. -/
theorem trace_minkowski_sq (m : ℕ) : trace (minkowski m * minkowski m) = (m : ℝ) + 1 := by
  rw [minkowski_mul_self, trace_one]; simp

/-- II.03.T01, corollary (what the null source law contains), at a point and in an orthonormal
frame: for symmetric `R` and `T`, `R(k,k) = κ T(k,k)` on every null `k` exactly when `R - κ T` is
a multiple of the Minkowski form. Both directions. -/
theorem null_source_law_iff (R T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hR : ∀ a b, R a b = R b a) (hT : ∀ a b, T a b = T b a) (κ : ℝ) :
    (∀ k : Fin (m + 1) → ℝ, k ⬝ᵥ minkowski m *ᵥ k = 0 → k ⬝ᵥ R *ᵥ k = κ * (k ⬝ᵥ T *ᵥ k)) ↔
      ∃ f : ℝ, R - κ • T = f • minkowski m := by
  constructor
  · intro h
    refine ⟨-(R - κ • T) 0 0, null_cone _ (fun a b => ?_) ?_⟩
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hR a b, hT a b]
    · intro k hk
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, h k hk, smul_eq_mul, sub_self]
  · rintro ⟨f, hf⟩ k hk
    have h0 : k ⬝ᵥ (R - κ • T) *ᵥ k = 0 := by
      rw [hf, smul_mulVec, dotProduct_smul, hk, smul_zero]
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    linarith

/-- II.03.T01, corollary (what the null source law contains), at every point of a set of points:
the null source law holds at each point exactly when `Ric - κ T = f g` for a function `f`, in an
orthonormal frame at each point. -/
theorem null_source_law_iff_field {X : Type*} (R T : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hR : ∀ x a b, R x a b = R x b a) (hT : ∀ x a b, T x a b = T x b a) (κ : ℝ) :
    (∀ x, ∀ k : Fin (m + 1) → ℝ, k ⬝ᵥ minkowski m *ᵥ k = 0 →
        k ⬝ᵥ R x *ᵥ k = κ * (k ⬝ᵥ T x *ᵥ k)) ↔
      ∃ f : X → ℝ, ∀ x, R x - κ • T x = f x • minkowski m := by
  constructor
  · intro h
    choose f hf using fun x => (null_source_law_iff (R x) (T x) (hR x) (hT x) κ).mp (h x)
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩ x
    exact (null_source_law_iff (R x) (T x) (hR x) (hT x) κ).mpr ⟨f x, hf x⟩

/-- II.03.C01, remark on the constant: the trace of `R - κ T = f η` in dimension `n = m + 1`
gives `f = (Scal - κ tr T) / n`, the traces being taken with the Minkowski form. -/
theorem null_source_factor (R T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κ f : ℝ)
    (h : R - κ • T = f • minkowski m) :
    f = (trace (minkowski m * R) - κ * trace (minkowski m * T)) / ((m : ℝ) + 1) := by
  have h1 : trace (minkowski m * (R - κ • T)) = f * ((m : ℝ) + 1) := by
    rw [h, mul_smul_comm, trace_smul, trace_minkowski_sq, smul_eq_mul]
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul] at h1
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

/-- II.03.T01, corollary, the equivalent form: `R - κ T` is a multiple of the form exactly when
the trace-free parts agree, `R - (Scal / n) η = κ (T - (tr T / n) η)`. -/
theorem null_source_law_iff_trace_free (R T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κ : ℝ) :
    (∃ f : ℝ, R - κ • T = f • minkowski m) ↔
      R - (trace (minkowski m * R) / ((m : ℝ) + 1)) • minkowski m
        = κ • (T - (trace (minkowski m * T) / ((m : ℝ) + 1)) • minkowski m) := by
  constructor
  · rintro ⟨f, hf⟩
    have hf' := null_source_factor R T κ f hf
    have hR : R = κ • T + f • minkowski m := by rw [← hf]; abel
    rw [smul_sub, smul_smul, sub_eq_iff_eq_add]
    conv_lhs => rw [hR]
    rw [hf']
    have : (trace (minkowski m * R) / ((m : ℝ) + 1))
        = κ * (trace (minkowski m * T) / ((m : ℝ) + 1))
          + (trace (minkowski m * R) - κ * trace (minkowski m * T)) / ((m : ℝ) + 1) := by ring
    rw [this, add_smul]; abel
  · intro h
    refine ⟨(trace (minkowski m * R) - κ * trace (minkowski m * T)) / ((m : ℝ) + 1), ?_⟩
    rw [smul_sub, smul_smul, sub_eq_iff_eq_add] at h
    rw [sub_eq_iff_eq_add]
    conv_lhs => rw [h]
    rw [sub_div, sub_smul, mul_div_assoc]; abel

/-- II.03.C01, remark on the constant: with `R - κ T = f η` and `2 f - Scal = -2 Λ`, `Λ = ((n -
2) Scal + 2 κ tr T) / (2 n)` in dimension `n = m + 1`. -/
theorem cosmological_constant_from_trace (R T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κ f Λ : ℝ)
    (h : R - κ • T = f • minkowski m)
    (hΛ : 2 * f - trace (minkowski m * R) = -2 * Λ) :
    Λ = (((m : ℝ) + 1 - 2) * trace (minkowski m * R) + 2 * κ * trace (minkowski m * T))
          / (2 * ((m : ℝ) + 1)) := by
  have hf := null_source_factor R T κ f h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hf] at hΛ
  field_simp at hΛ ⊢
  linarith

/-- II.03.T01, corollary: the quadratic form of `Qᵀ S Q` on `k` is that of `S` on `Q k`. Used to
pass from an orthonormal frame to a general frame. -/
theorem quadratic_congr {n : Type*} [Fintype n] (Q S : Matrix n n ℝ) (k : n → ℝ) :
    k ⬝ᵥ (Qᵀ * S * Q) *ᵥ k = (Q *ᵥ k) ⬝ᵥ S *ᵥ (Q *ᵥ k) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- II.03.T01, corollary: a congruence `Qᵀ S Q` of a symmetric matrix is symmetric. -/
theorem congruence_symmetric {n : Type*} [Fintype n] (Q S : Matrix n n ℝ)
    (hS : ∀ a b, S a b = S b a) (a b : n) : (Qᵀ * S * Q) a b = (Qᵀ * S * Q) b a := by
  have hs : (Qᵀ * S * Q)ᵀ = Qᵀ * S * Q := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    congr 2; ext i j; exact hS j i
  have h := congrFun (congrFun hs b) a
  rwa [Matrix.transpose_apply] at h

/-- II.03.T01, corollary (what the null source law contains), for a metric `g = Pᵀ η P` with `P`
invertible, that is, for every form with an orthonormal frame of signature `(1, m)`: the null
source law for `g` holds exactly when `R - κ T = f g`. -/
theorem null_source_law_iff_congruent (g R T P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hP : IsUnit P.det) (hg : g = Pᵀ * minkowski m * P)
    (hR : ∀ a b, R a b = R b a) (hT : ∀ a b, T a b = T b a) (κ : ℝ) :
    (∀ k : Fin (m + 1) → ℝ, k ⬝ᵥ g *ᵥ k = 0 → k ⬝ᵥ R *ᵥ k = κ * (k ⬝ᵥ T *ᵥ k)) ↔
      ∃ f : ℝ, R - κ • T = f • g := by
  have hPQ : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have hQP : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hPQt : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hQPt : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, hQP, transpose_one]
  have hη : P⁻¹ᵀ * g * P⁻¹ = minkowski m := by
    rw [hg]
    calc P⁻¹ᵀ * (Pᵀ * minkowski m * P) * P⁻¹
        = (P⁻¹ᵀ * Pᵀ) * minkowski m * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = minkowski m := by rw [hPQt, hPQ, Matrix.one_mul, Matrix.mul_one]
  have key := null_source_law_iff (P⁻¹ᵀ * R * P⁻¹) (P⁻¹ᵀ * T * P⁻¹)
    (congruence_symmetric P⁻¹ R hR) (congruence_symmetric P⁻¹ T hT) κ
  have hback : ∀ k : Fin (m + 1) → ℝ, P⁻¹ *ᵥ (P *ᵥ k) = k := fun k => by
    rw [mulVec_mulVec, hQP, one_mulVec]
  constructor
  · intro h
    have h' : ∀ k : Fin (m + 1) → ℝ, k ⬝ᵥ minkowski m *ᵥ k = 0 →
        k ⬝ᵥ (P⁻¹ᵀ * R * P⁻¹) *ᵥ k = κ * (k ⬝ᵥ (P⁻¹ᵀ * T * P⁻¹) *ᵥ k) := by
      intro k hk
      rw [quadratic_congr, quadratic_congr]
      apply h
      rw [← quadratic_congr, hη]; exact hk
    obtain ⟨f, hf⟩ := key.mp h'
    refine ⟨f, ?_⟩
    have : Pᵀ * (P⁻¹ᵀ * R * P⁻¹ - κ • (P⁻¹ᵀ * T * P⁻¹)) * P = Pᵀ * (f • minkowski m) * P := by
      rw [hf]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at this
    have e : ∀ S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Pᵀ * (P⁻¹ᵀ * S * P⁻¹) * P = S := by
      intro S
      calc Pᵀ * (P⁻¹ᵀ * S * P⁻¹) * P = (Pᵀ * P⁻¹ᵀ) * S * (P⁻¹ * P) := by
            simp only [Matrix.mul_assoc]
        _ = S := by rw [hQPt, hQP, Matrix.one_mul, Matrix.mul_one]
    rw [e, e, Matrix.mul_smul, Matrix.smul_mul, ← hg] at this
    exact this
  · rintro ⟨f, hf⟩ k hk
    have h0 : k ⬝ᵥ (R - κ • T) *ᵥ k = 0 := by
      rw [hf, smul_mulVec, dotProduct_smul, hk, smul_zero]
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    linarith

/-- II.03.X01, the failure of the conclusion: for the Euclidean form on the plane every matrix
satisfies the hypothesis of the null-cone lemma, and there is a symmetric matrix that is not a
multiple of the form. -/
theorem euclidean_form_conclusion_fails :
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ k : Fin 2 → ℝ,
        k ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ k = 0 → k ⬝ᵥ S *ᵥ k = 0) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, S a b = S b a) ∧
        ¬ ∃ c : ℝ, S = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro S k hk
    rw [one_mulVec] at hk
    have hk0 : k = 0 := dotProduct_self_eq_zero.mp hk
    rw [hk0]; simp
  · refine ⟨!![1, 0; 0, 0], ?_, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp
    · rintro ⟨c, hc⟩
      have h00 := congrFun (congrFun hc 0) 0
      have h11 := congrFun (congrFun hc 1) 1
      simp at h00 h11
      rw [← h00] at h11
      exact one_ne_zero h11.symm

end NullSourceLaw

end NullSourceLawPiece

section StaticAndThermalPiece

open Matrix Filter Topology
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section StaticFamily

/-- II.03.C04 (2): on `r > 0` the solutions of `A''/2 + A'/r = 0` are `C₀ + C₁ / r`, and then `(A
r)' = C₀`, so that `R_ϑϑ = 1 - C₀`. -/
theorem flux_law_general_solution (A A' A'' : ℝ → ℝ)
    (hA : ∀ r, 0 < r → HasDerivAt A (A' r) r) (hA' : ∀ r, 0 < r → HasDerivAt A' (A'' r) r)
    (hflux : ∀ r, 0 < r → A'' r / 2 + A' r / r = 0) :
    ∃ C₀ C₁ : ℝ, ∀ r, 0 < r → A r = C₀ + C₁ / r ∧ HasDerivAt (fun x => A x * x) C₀ r := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hconn : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
  have h1mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  -- r² A' is constant
  have hg : ∀ r, 0 < r → HasDerivAt (fun x => x ^ 2 * A' x) 0 r := by
    intro r hr
    have h := (hasDerivAt_pow 2 r).mul (hA' r hr)
    have hr0 : r ≠ 0 := hr.ne'
    have hval : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * A' r + r ^ 2 * A'' r = 0 := by
      have e : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * A' r + r ^ 2 * A'' r
          = 2 * r ^ 2 * (A'' r / 2 + A' r / r) := by
        norm_num
        field_simp
        ring
      rw [e, hflux r hr, mul_zero]
    rw [hval] at h
    exact h
  have hK : ∀ r, 0 < r → r ^ 2 * A' r = A' 1 := by
    intro r hr
    have := hopen.is_const_of_deriv_eq_zero hconn
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg x hx).deriv) (Set.mem_Ioi.mpr hr) h1mem
    simpa using this
  -- A + K / r is constant
  have hh : ∀ r, 0 < r → HasDerivAt (fun x => A x + A' 1 / x) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have h2 : HasDerivAt (fun x : ℝ => A' 1 / x) (-(A' 1) / r ^ 2) r := by
      have h := ((hasDerivAt_id r).inv hr0).const_mul (A' 1)
      convert h using 1
      · funext x; simp [div_eq_mul_inv]
      · simp only [id]; ring
    have h := (hA r hr).add h2
    convert h using 1
    have := hK r hr
    field_simp
    linarith
  have hC : ∀ r, 0 < r → A r + A' 1 / r = A 1 + A' 1 := by
    intro r hr
    have := hopen.is_const_of_deriv_eq_zero hconn
      (fun x hx => (hh x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hh x hx).deriv) (Set.mem_Ioi.mpr hr) h1mem
    simpa using this
  refine ⟨A 1 + A' 1, -(A' 1), fun r hr => ⟨?_, ?_⟩⟩
  · have := hC r hr
    rw [neg_div]; linarith
  · have h := (hA r hr).mul (hasDerivAt_id' r)
    convert h using 1
    have h1 := hC r hr
    have h2 := hK r hr
    have hr0 : r ≠ 0 := hr.ne'
    have e : A' r * r = A' 1 / r := by field_simp; linarith
    rw [e]; linarith

/-- II.03.C04 (3): the normalization `A → 1` at infinity fixes `C₀ = 1`. -/
theorem flux_profile_normalized (C₀ C₁ : ℝ)
    (h : Tendsto (fun r : ℝ => C₀ + C₁ / r) atTop (𝓝 1)) : C₀ = 1 := by
  have h0 : Tendsto (fun r : ℝ => C₀ + C₁ / r) atTop (𝓝 (C₀ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h0
  exact tendsto_nhds_unique h0 h

end StaticFamily

section Thermal

variable {ι : Type*}

/-- II.09.T03: `∂_T = -β² ∂_β` at `β = 1 / T`. -/
theorem temperature_derivative (g : ℝ → ℝ) (g' T : ℝ) (hT : T ≠ 0)
    (hg : HasDerivAt g g' (1 / T)) :
    HasDerivAt (fun τ : ℝ => g (1 / τ)) (-(1 / T) ^ 2 * g') T := by
  have h1 : HasDerivAt (fun τ : ℝ => 1 / τ) (-(1 / T) ^ 2) T := by
    have h := (hasDerivAt_id T).inv hT
    convert h using 1
    · funext x; simp
    · simp; field_simp
  have h := hg.comp T h1
  convert h using 1
  · funext τ; simp [Function.comp]
  · ring

/-- II.09.T02, the identification of the entropy with the sum: for the Gibbs weights `-Σ p ln p =
β U + ln Z`. -/
theorem gibbs_entropy_eq (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (β : ℝ) :
    -∑ i ∈ s, (Real.exp (-β * E i) / levelMoment s E 0 β)
        * Real.log (Real.exp (-β * E i) / levelMoment s E 0 β)
      = β * (levelMoment s E 1 β / levelMoment s E 0 β) + Real.log (levelMoment s E 0 β) := by
  have hZ : 0 < levelMoment s E 0 β := (finite_levels_assembled s hs E β).1
  have h1 : ∀ i ∈ s, (Real.exp (-β * E i) / levelMoment s E 0 β)
      * Real.log (Real.exp (-β * E i) / levelMoment s E 0 β)
      = -β * (E i ^ 1 * Real.exp (-β * E i)) / levelMoment s E 0 β
        - Real.log (levelMoment s E 0 β) * (E i ^ 0 * Real.exp (-β * E i)) / levelMoment s E 0 β := by
    intro i _
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have e1 : ∑ i ∈ s, E i ^ 1 * Real.exp (-β * E i) = levelMoment s E 1 β := rfl
  have e0 : ∑ i ∈ s, E i ^ 0 * Real.exp (-β * E i) = levelMoment s E 0 β := rfl
  rw [e1, e0]
  field_simp
  ring

/-- II.09.T02, the differential of the free energy in the temperature: for `F = -T ln Z(1/T)`,
`∂F/∂T = -(β U + ln Z) = -S`. -/
theorem free_energy_temperature_derivative (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (T : ℝ)
    (hT : T ≠ 0) :
    HasDerivAt (fun τ : ℝ => -τ * Real.log (levelMoment s E 0 (1 / τ)))
      (-((1 / T) * (levelMoment s E 1 (1 / T) / levelMoment s E 0 (1 / T))
        + Real.log (levelMoment s E 0 (1 / T)))) T := by
  have hl := (finite_levels_assembled s hs E (1 / T)).2.1
  have h1 := temperature_derivative (fun b => Real.log (levelMoment s E 0 b)) _ T hT hl
  have h := ((hasDerivAt_id' T).neg).mul h1
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

end Thermal

section Contact

/-- II.08.C03: in the stationary state of the two-level contact `Q̇₁ = -Q̇₂`. -/
theorem two_level_heat_currents_opposite (Δ b₁ b₂ β₁ β₂ : ℝ) (hΔ : 0 < Δ) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    let a₁ := b₁ * Real.exp (-(β₁ * Δ))
    let a₂ := b₂ * Real.exp (-(β₂ * Δ))
    let p₁ := (a₁ + a₂) / (a₁ + a₂ + b₁ + b₂)
    Δ * (a₁ * (1 - p₁) - b₁ * p₁) = -(Δ * (a₂ * (1 - p₁) - b₂ * p₁)) := by
  intro a₁ a₂ p₁
  have h := (two_level_contact Δ b₁ b₂ β₁ β₂ hΔ hb₁ hb₂).1
  simp only [a₁, a₂, p₁]
  linear_combination Δ * h

end Contact

end StaticAndThermalPiece

section FreeFallPiece

open Filter Topology

section FreeFall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.03.T02, premise G1: the energy reading `ε(p) = √(c2 |p|² + ε₀²)` of the branch, for a
momentum in a real inner product space of any dimension. -/
noncomputable def branchEnergy (c2 e0 : ℝ) (p : E) : ℝ := Real.sqrt (c2 * ‖p‖ ^ 2 + e0 ^ 2)

omit [InnerProductSpace ℝ E] in
/-- II.03.T02: on the smooth branch `ε² = c2 |p|² + ε₀²`. -/
theorem branchEnergy_sq (c2 e0 : ℝ) (p : E) (hpos : 0 < c2 * ‖p‖ ^ 2 + e0 ^ 2) :
    branchEnergy c2 e0 p ^ 2 = c2 * ‖p‖ ^ 2 + e0 ^ 2 := Real.sq_sqrt hpos.le

omit [InnerProductSpace ℝ E] in
/-- II.03.T02: on the smooth branch `ε > 0`. -/
theorem branchEnergy_pos (c2 e0 : ℝ) (p : E) (hpos : 0 < c2 * ‖p‖ ^ 2 + e0 ^ 2) :
    0 < branchEnergy c2 e0 p := Real.sqrt_pos.mpr hpos

/-- II.03.T02, the differentiation along the motion: the rate of `ε(p(t))` is `c2 p · ṗ / ε`. -/
theorem branchEnergy_rate (c2 e0 : ℝ) (p : ℝ → E) (p' : E) (t : ℝ)
    (hp : HasDerivAt p p' t) (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2) :
    HasDerivAt (fun s => branchEnergy c2 e0 (p s))
      (c2 * inner ℝ (p t) p' / branchEnergy c2 e0 (p t)) t := by
  have h1 := ((hp.norm_sq).const_mul c2).add_const (e0 ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have e : c2 * inner ℝ (p t) p' / branchEnergy c2 e0 (p t)
      = c2 * (2 * inner ℝ (p t) p') / (2 * Real.sqrt (c2 * ‖p t‖ ^ 2 + e0 ^ 2)) := by
    unfold branchEnergy
    field_simp
  rw [e]
  exact h2

variable [CompleteSpace E]

/-- II.03.T02, the differentiation along the motion: the rate of the clock rate `N(x(t))` is `∇N
· ẋ`. -/
theorem clock_rate_along_motion (N : E → ℝ) (g : E) (x : ℝ → E) (v : E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => N (x s)) (inner ℝ g v) t := by
  have h := hN.hasFDerivAt.comp_hasDerivAt t hx
  rw [InnerProductSpace.toDual_apply_apply] at h
  exact h

/-- II.03.T02 (1), in any number of dimensions: along a solution of the canonical equations `ẋ =
N c2 p / ε`, `ṗ = -ε ∇N`, with `N` independent of time, the rate of the energy `N ε` is zero. The
rates are derivatives along the motion, not substituted by hand. -/
theorem free_fall_energy_constant (N : E → ℝ) (g : E) (c2 e0 : ℝ) (x p : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t))
    (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2)
    (hx : HasDerivAt x ((N (x t) * c2 / branchEnergy c2 e0 (p t)) • p t) t)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t) :
    HasDerivAt (fun s => N (x s) * branchEnergy c2 e0 (p s)) 0 t := by
  have he := branchEnergy_pos c2 e0 (p t) hpos
  have h := (clock_rate_along_motion N g x _ t hN hx).mul (branchEnergy_rate c2 e0 p _ t hp hpos)
  convert h using 1
  simp only [inner_smul_right, inner_neg_right]
  rw [real_inner_comm g (p t)]
  field_simp
  ring

/-- II.03.T02 (3), in any number of dimensions: along a solution of the canonical equations the
rate of place `v = ẋ` has the derivative `-c2 N ∇N + 2 v (v · ∇N) / N`. The differentiation along
the motion is part of the statement. -/
theorem free_fall_acceleration (N : E → ℝ) (g : E) (c2 e0 : ℝ) (x p : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hN0 : N (x t) ≠ 0)
    (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2)
    (hx : ∀ s, HasDerivAt x ((N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t) :
    HasDerivAt (deriv x)
      (-((c2 * N (x t)) • g) + (2 * inner ℝ (deriv x t) g / N (x t)) • deriv x t) t := by
  have he := branchEnergy_pos c2 e0 (p t) hpos
  have hv : deriv x = fun s => (N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s :=
    funext fun s => (hx s).deriv
  have hNx := clock_rate_along_motion N g x _ t hN (hx t)
  have hε := branchEnergy_rate c2 e0 p _ t hp hpos
  have hφ := ((hNx.mul_const c2).div hε he.ne')
  have h := hφ.smul hp
  rw [hv]
  convert h using 1
  simp only [inner_smul_right, inner_smul_left, inner_neg_right, smul_neg, smul_smul,
    RCLike.conj_to_real, Pi.div_apply]
  rw [real_inner_comm g (p t)]
  set e := branchEnergy c2 e0 (p t)
  set S := inner ℝ g (p t)
  set n := N (x t)
  have h1 : n * c2 / e * e = c2 * n := by field_simp
  have h2 : 2 * (n * c2 / e * S) / n * (n * c2 / e)
      = (n * c2 / e * S * c2 * e - n * c2 * (c2 * -(e * S) / e)) / e ^ 2 := by
    field_simp; ring
  rw [h1, h2, add_comm]

omit [CompleteSpace E] in
/-- II.03.T02 (2), the bound: the last term of the acceleration is at most `2 |v|² |∇N| / N` in
size. -/
theorem free_fall_motion_term_bound (v g : E) (n : ℝ) (hn : 0 < n) :
    ‖(2 * inner ℝ v g / n) • v‖ ≤ 2 * ‖v‖ ^ 2 * ‖g‖ / n := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := abs_real_inner_le_norm v g
  have hv := norm_nonneg v
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
  nlinarith [mul_le_mul_of_nonneg_right h hv]

omit [CompleteSpace E] in
/-- II.03.T02 (2), the limit: as the rate of place tends to zero the acceleration of statement
(3) tends to `-c2 N ∇N`. -/
theorem free_fall_acceleration_at_rest_limit (g : E) (c2 n : ℝ) (hn : 0 < n) :
    Tendsto (fun v : E => -((c2 * n) • g) + (2 * inner ℝ v g / n) • v) (𝓝 0)
      (𝓝 (-((c2 * n) • g))) := by
  have h0 : Tendsto (fun v : E => (2 * inner ℝ v g / n) • v) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun v : E => 2 * ‖v‖ ^ 2 * ‖g‖ / n) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun v : E => 2 * ‖v‖ ^ 2 * ‖g‖ / n) := by fun_prop
      simpa using this.tendsto 0
    exact squeeze_zero (fun v => norm_nonneg _) (fun v => free_fall_motion_term_bound v g n hn) hb
  simpa using tendsto_const_nhds.add h0

/-- II.03.T02 (4), universality: two bodies with different rest readings that obey the canonical
equations and have, at one time, the same place and the same rate of place, have the same
acceleration at that time. -/
theorem free_fall_universal_motion (N : E → ℝ) (g : E) (c2 e0 e0' : ℝ) (x p x' p' : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hN0 : N (x t) ≠ 0)
    (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2) (hpos' : 0 < c2 * ‖p' t‖ ^ 2 + e0' ^ 2)
    (hx : ∀ s, HasDerivAt x ((N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t)
    (hx' : ∀ s, HasDerivAt x' ((N (x' s) * c2 / branchEnergy c2 e0' (p' s)) • p' s) s)
    (hp' : HasDerivAt p' (-(branchEnergy c2 e0' (p' t) • g)) t)
    (hplace : x' t = x t) (hrate : deriv x' t = deriv x t) :
    deriv (deriv x') t = deriv (deriv x) t := by
  have h1 := free_fall_acceleration N g c2 e0 x p t hN hN0 hpos hx hp
  have h2 := free_fall_acceleration N g c2 e0' x' p' t (hplace ▸ hN) (hplace ▸ hN0) hpos' hx' hp'
  rw [h1.deriv, h2.deriv, hplace, hrate]

omit [CompleteSpace E] in
/-- II.03.T02, the first integral, in any number of dimensions: with `E = N ε` and `v = N c2 p /
ε`, `(1 - |v|² / (c2 N²)) / N² = ε₀² / E²`. -/
theorem free_fall_first_integral (c2 e0 n : ℝ) (p : E) (hc : c2 ≠ 0) (hn : n ≠ 0)
    (hpos : 0 < c2 * ‖p‖ ^ 2 + e0 ^ 2) :
    (1 - ‖(n * c2 / branchEnergy c2 e0 p) • p‖ ^ 2 / (c2 * n ^ 2)) / n ^ 2
      = e0 ^ 2 / (n * branchEnergy c2 e0 p) ^ 2 := by
  have he := branchEnergy_pos c2 e0 p hpos
  have hsq := branchEnergy_sq c2 e0 p hpos
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set e := branchEnergy c2 e0 p
  have : e0 ^ 2 = e ^ 2 - c2 * ‖p‖ ^ 2 := by rw [hsq]; ring
  rw [this]
  field_simp

/-- II.03.T03, the derivative of `N`: for `N = 1 + Φ / c2` the gradient of `N` is `∇Φ / c2`. -/
theorem first_order_clock_rate_gradient (Φ : E → ℝ) (dΦ : E) (c2 : ℝ) (x : E)
    (hΦ : HasGradientAt Φ dΦ x) :
    HasGradientAt (fun y => 1 + Φ y / c2) ((1 / c2) • dΦ) x := by
  have h := (hΦ.hasFDerivAt.const_mul (1 / c2)).const_add 1
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext y; ring
  · simp

omit [CompleteSpace E] in
/-- II.03.T03, the truncation to first order: for the potential `s Φ` the acceleration at rest is
`-s ∇Φ` minus the term `(s² Φ / c2) ∇Φ`, which is of second order in the amplitude `s`. -/
theorem first_order_acceleration_remainder (dΦ : E) (c2 φ s : ℝ) (hc : c2 ≠ 0) :
    -((c2 * (1 + s * φ / c2)) • ((1 / c2) • (s • dΦ))) = -(s • dΦ) - (s ^ 2 * φ / c2) • dΦ := by
  rw [smul_smul, smul_smul, ← neg_smul, ← neg_smul, ← sub_smul]
  congr 1
  field_simp
  ring

end FreeFall

end FreeFallPiece

section GeneratorPiece

open Matrix Filter Topology
open AbstractPhysics.SpacetimePhysics.Kinematics

section Kinematics

local notation "Rfl" => AbstractPhysics.SpacetimePhysics.Kinematics.refl

/-- II.02.T01, the step from the group law: if `R J(η) R = J(-η)` for all `η` and `J` has the
derivative `B` at `η = 0` (entry by entry), then `R B R = -B`. -/
theorem group_law_generator_odd (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0)
    (hR : ∀ η, Rfl * J η * Rfl = J (-η)) :
    Rfl * B * Rfl = -B := by
  have key : ∀ i j, (Rfl * B * Rfl) i j = -B i j := by
    intro i j
    have h1 : HasDerivAt (fun η => J (-η) i j) (-B i j) 0 := by
      have h0 : HasDerivAt (fun η => J η i j) (B i j) (-(0 : ℝ)) := by simpa using hJ i j
      have h := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using h
    have hform : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        Rfl * M * Rfl = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
      intro M
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [AbstractPhysics.SpacetimePhysics.Kinematics.refl, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    have h2 : HasDerivAt (fun η => (Rfl * J η * Rfl) i j) ((Rfl * B * Rfl) i j) 0 := by
      simp only [hform]
      fin_cases i <;> fin_cases j
      · simpa using hJ 0 0
      · have h := (hJ 0 1).const_mul (-1 : ℝ)
        simpa using h
      · have h := (hJ 1 0).const_mul (-1 : ℝ)
        simpa using h
      · simpa using hJ 1 1
    have h3 : (fun η => (Rfl * J η * Rfl) i j) = fun η => J (-η) i j := by
      funext η; rw [hR]
    rw [h3] at h2
    exact h2.unique h1
  ext i j
  rw [key i j]; rfl

end Kinematics

section Generated

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- II.02.C01, uniqueness of the linear equation: the entries of `exp (-x B)` have the derivative
`-(B exp (-x B))`. -/
theorem exp_entry_hasDerivAt (B : Matrix n n ℝ) (η : ℝ) (i j : n) :
    HasDerivAt (fun x : ℝ => NormedSpace.exp ((-x) • B) i j)
      (-(B * NormedSpace.exp ((-η) • B)) i j) η := by
  have h1 := hasDerivAt_exp_smul_const' B (-η)
  have h2 := h1.scomp η (hasDerivAt_neg η)
  let L : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have h3 := L.hasFDerivAt.comp_hasDerivAt η h2
  have h4 : HasDerivAt (fun x : ℝ => NormedSpace.exp ((-x) • B) i j)
      (L ((-1 : ℝ) • (B * NormedSpace.exp ((-η) • B)))) η := h3
  convert h4 using 1
  simp [L]

/-- II.02.C01, that the generated family is the one of the table (uniqueness of the linear
equation), for square matrices of any size: a family with `F' = F B` entry by entry and `F(0) = 1`
is `F(η) = exp (η B)`. -/
theorem generated_group_unique (B : Matrix n n ℝ) (F : ℝ → Matrix n n ℝ)
    (hF : ∀ η i j, HasDerivAt (fun x => F x i j) ((F η * B) i j) η) (h0 : F 0 = 1) (η : ℝ) :
    F η = NormedSpace.exp (η • B) := by
  have hG : ∀ i j x, HasDerivAt (fun y => (F y * NormedSpace.exp ((-y) • B)) i j) 0 x := by
    intro i j x
    have h : HasDerivAt (fun y => ∑ k, F y i k * NormedSpace.exp ((-y) • B) k j)
        (∑ k, ((F x * B) i k * NormedSpace.exp ((-x) • B) k j
          + F x i k * (-(B * NormedSpace.exp ((-x) • B)) k j))) x :=
      HasDerivAt.fun_sum fun k _ => (hF x i k).mul (exp_entry_hasDerivAt B x k j)
    have e : (∑ k, ((F x * B) i k * NormedSpace.exp ((-x) • B) k j
          + F x i k * (-(B * NormedSpace.exp ((-x) • B)) k j))) = 0 := by
      rw [Finset.sum_add_distrib]
      simp only [mul_neg, Finset.sum_neg_distrib]
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_assoc]
      ring
    rw [e] at h
    exact h
  have hconst : ∀ i j, (F η * NormedSpace.exp ((-η) • B)) i j = (1 : Matrix n n ℝ) i j := by
    intro i j
    have hd : Differentiable ℝ (fun y => (F y * NormedSpace.exp ((-y) • B)) i j) :=
      fun x => (hG i j x).differentiableAt
    have := is_const_of_deriv_eq_zero hd (fun x => (hG i j x).deriv) η 0
    rw [this, h0]; simp
  have hprod : F η * NormedSpace.exp ((-η) • B) = 1 := by ext i j; exact hconst i j
  have hinv : NormedSpace.exp ((-η) • B) * NormedSpace.exp (η • B) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl B).smul_left _ |>.smul_right _)]
    simp
  calc F η = F η * (NormedSpace.exp ((-η) • B) * NormedSpace.exp (η • B)) := by
        rw [hinv, Matrix.mul_one]
    _ = NormedSpace.exp (η • B) := by rw [← Matrix.mul_assoc, hprod, Matrix.one_mul]

/-- II.02.T02, the table of members, and II.02.C01: for `p, q > 0` the exponential of `η B`, `B
= (0, p; q, 0)`, is the hyperbolic member with `c_* = √(q/p)` and `ζ = √(pq) η`. -/
theorem exp_generator_hyperbolic (p q η : ℝ) (hp : 0 < p) (hq : 0 < q) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = hyp (Real.sqrt (q / p)) (Real.sqrt (p * q) * η) := by
  symm
  have hc : Real.sqrt (q / p) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hq hp)).ne'
  have hl : Real.sqrt (p * q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  obtain ⟨e1, e2⟩ := characteristic_constant p q hp hq
  have hB : (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = Real.sqrt (p * q) • !![0, 1 / Real.sqrt (q / p); Real.sqrt (q / p), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · rw [← one_div, ← e1]; field_simp
    · rw [← e2]; field_simp
  refine generated_group_unique _ (fun η => hyp (Real.sqrt (q / p)) (Real.sqrt (p * q) * η)) ?_
    (by simp [hyp_zero]) η
  intro η i j
  have h := hyp_deriv (Real.sqrt (q / p)) (Real.sqrt (p * q) * η) hc i j
  have h2 := h.comp η ((hasDerivAt_id η).const_mul (Real.sqrt (p * q)))
  have e : (hyp (Real.sqrt (q / p)) (Real.sqrt (p * q) * η) * !![0, p; q, 0]) i j
      = (hyp (Real.sqrt (q / p)) (Real.sqrt (p * q) * η)
          * !![0, 1 / Real.sqrt (q / p); Real.sqrt (q / p), 0]) i j * (Real.sqrt (p * q) * 1) := by
    rw [hB, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact h2

/-- II.02.T02, the table of members, `pq = 0` with `p = 0`: the exponential of `η (0, 0; q, 0)`
is the shear `(1, 0; qη, 1)`. -/
theorem exp_generator_shear_lower (q η : ℝ) :
    NormedSpace.exp (η • (!![0, 0; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = !![1, 0; q * η, 1] := by
  symm
  refine generated_group_unique _ (fun η => !![1, 0; q * η, 1]) ?_ ?_ η
  · intro η i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa using (hasDerivAt_id η).const_mul q
    · exact hasDerivAt_const _ _
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- II.02.T02, the table of members, `pq = 0` with `q = 0`: the exponential of `η (0, p; 0, 0)`
is the shear `(1, pη; 0, 1)`. -/
theorem exp_generator_shear_upper (p η : ℝ) :
    NormedSpace.exp (η • (!![0, p; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = !![1, p * η; 0, 1] := by
  symm
  refine generated_group_unique _ (fun η => !![1, p * η; 0, 1]) ?_ ?_ η
  · intro η i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hasDerivAt_const _ _
    · simpa using (hasDerivAt_id η).const_mul p
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- II.02.T02, the table of members, `q > 0 > p`: the exponential of `η B` is the circular member
with `c_* = √(-q/p)` and `θ = √(-pq) η`. -/
theorem exp_generator_circular (p q η : ℝ) (hp : p < 0) (hq : 0 < q) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = !![Real.cos (Real.sqrt (-(p * q)) * η),
            -Real.sin (Real.sqrt (-(p * q)) * η) / Real.sqrt (-q / p);
          Real.sqrt (-q / p) * Real.sin (Real.sqrt (-(p * q)) * η),
            Real.cos (Real.sqrt (-(p * q)) * η)] := by
  symm
  have hc2 : 0 < -q / p := by
    rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg hq hp)
  have hm2 : 0 < -(p * q) := neg_pos.mpr (mul_neg_of_neg_of_pos hp hq)
  set c := Real.sqrt (-q / p) with hcdef
  set μ := Real.sqrt (-(p * q)) with hμdef
  have hc : 0 < c := Real.sqrt_pos.mpr hc2
  have hμ : 0 < μ := Real.sqrt_pos.mpr hm2
  have hcs : c ^ 2 = -q / p := Real.sq_sqrt hc2.le
  have hμs : μ ^ 2 = -(p * q) := Real.sq_sqrt hm2.le
  have hp0 : p ≠ 0 := hp.ne
  have h1 : c * μ = q := by
    have h : (c * μ) ^ 2 = q ^ 2 := by rw [mul_pow, hcs, hμs]; field_simp
    exact (sq_eq_sq₀ (mul_pos hc hμ).le hq.le).mp h
  have h2 : μ = -(p * c) := by
    have h : μ ^ 2 = (-(p * c)) ^ 2 := by rw [hμs, neg_sq, mul_pow, hcs]; field_simp
    have hpos : 0 ≤ -(p * c) := (neg_pos.mpr (mul_neg_of_neg_of_pos hp hc)).le
    exact (sq_eq_sq₀ hμ.le hpos).mp h
  have hsin : ∀ η : ℝ, HasDerivAt (fun x : ℝ => Real.sin (μ * x)) (Real.cos (μ * η) * μ) η := by
    intro η
    have h := ((hasDerivAt_id η).const_mul μ).sin
    simpa using h
  have hcos : ∀ η : ℝ, HasDerivAt (fun x : ℝ => Real.cos (μ * x)) (-Real.sin (μ * η) * μ) η := by
    intro η
    have h := ((hasDerivAt_id η).const_mul μ).cos
    simpa using h
  refine generated_group_unique _ (fun η => !![Real.cos (μ * η), -Real.sin (μ * η) / c;
      c * Real.sin (μ * η), Real.cos (μ * η)]) ?_ ?_ η
  · intro η i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert hcos η using 1
      rw [← h1]; field_simp
    · convert ((hsin η).neg.div_const c) using 1
      rw [h2]; field_simp
    · convert (hsin η).const_mul c using 1
      rw [← h1]; ring
    · convert hcos η using 1
      rw [h2]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- II.02.T02, the cases of other signs: for `p, q < 0` the member is the hyperbolic member of
`-ζ`. -/
theorem exp_generator_hyperbolic_neg (p q η : ℝ) (hp : p < 0) (hq : q < 0) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = hyp (Real.sqrt (q / p)) (-(Real.sqrt (p * q) * η)) := by
  have h := exp_generator_hyperbolic (-p) (-q) (-η) (neg_pos.mpr hp) (neg_pos.mpr hq)
  have e : (-η) • (!![0, -p; -q, 0] : Matrix (Fin 2) (Fin 2) ℝ) = η • !![0, p; q, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e, neg_div_neg_eq, neg_mul_neg, mul_neg] at h
  exact h

/-- II.02.T02, the cases of other signs: for `p > 0 > q` the member is the circular member of
`-θ`, with `c_* = √(-q/p)`. -/
theorem exp_generator_circular_neg (p q η : ℝ) (hp : 0 < p) (hq : q < 0) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = !![Real.cos (-(Real.sqrt (-(p * q)) * η)),
            -Real.sin (-(Real.sqrt (-(p * q)) * η)) / Real.sqrt (-q / p);
          Real.sqrt (-q / p) * Real.sin (-(Real.sqrt (-(p * q)) * η)),
            Real.cos (-(Real.sqrt (-(p * q)) * η))] := by
  have h := exp_generator_circular (-p) (-q) (-η) (neg_neg_of_pos hp) (neg_pos.mpr hq)
  have e : (-η) • (!![0, -p; -q, 0] : Matrix (Fin 2) (Fin 2) ℝ) = η • !![0, p; q, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have e2 : -(-q) / -p = -q / p := by rw [neg_neg, div_neg, neg_div]
  rw [e, neg_mul_neg, mul_neg, e2] at h
  exact h

/-- II.02.T02, the column of what is kept: the shear with `p = 0` keeps `dt`, the shear with `q =
0` keeps `dx`. -/
theorem shear_members_invariants (p q η dt dx : ℝ) :
    ((!![1, 0; q * η, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![dt, dx]) 0 = dt ∧
      ((!![1, p * η; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![dt, dx]) 1 = dx := by
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- II.02.T02, the column of what is kept: the circular member keeps `c_*² dt² + dx²`. -/
theorem circular_member_invariant (c θ dt dx : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (((!![Real.cos θ, -Real.sin θ / c; c * Real.sin θ, Real.cos θ] :
          Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![dt, dx]) 0) ^ 2
      + (((!![Real.cos θ, -Real.sin θ / c; c * Real.sin θ, Real.cos θ] :
          Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![dt, dx]) 1) ^ 2
      = c ^ 2 * dt ^ 2 + dx ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination (c ^ 2 * dt ^ 2 + dx ^ 2) * h

end Generated

end GeneratorPiece

section KinematicsPiece

open Matrix Filter Topology
open AbstractPhysics.SpacetimePhysics.Kinematics

section KinematicsAlgebra

/-- II.02.C02 (3): a member with determinant one, equal diagonal entries and `b = K c` has `a² -
K c² = 1`. -/
theorem member_normal_form_relation (a b c d K : ℝ)
    (hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (hd : d = a) (hb : b = K * c) :
    a ^ 2 - K * c ^ 2 = 1 := by
  rw [Matrix.det_fin_two_of] at hdet
  rw [← hdet, hd, hb]; ring

/-- II.02.C02, the full family from an interval of parameters: a set of real numbers closed under
addition that contains an interval about zero is the whole line. -/
theorem additive_set_with_interval_is_line (S : Set ℝ) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (ε : ℝ) (hε : 0 < ε) (hint : Set.Ioo (-ε) ε ⊆ S) : S = Set.univ := by
  have hmul : ∀ y ∈ S, ∀ k : ℕ, ((k : ℝ) + 1) * y ∈ S := by
    intro y hy k
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have := hadd _ ih y hy
      have e : ((k : ℝ) + 1) * y + y = (((k + 1 : ℕ) : ℝ) + 1) * y := by push_cast; ring
      rwa [e] at this
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (|x| / ε)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt : |x / ((k : ℝ) + 1)| < ε := by
    rw [abs_div, abs_of_pos hk1, div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  have hmem : x / ((k : ℝ) + 1) ∈ S := hint (abs_lt.mp hlt)
  have := hmul _ hmem k
  rwa [mul_div_cancel₀ _ hk1.ne'] at this

/-- II.02.T05, the exclusion of determinant `-1`: under reciprocity `(R J R) J = 1`, determinant
`-1` forces `b = 0`. -/
theorem reciprocity_excludes_negative_determinant (a b c d : ℝ)
    (hrec : (!![a, -b; -c, d] : Matrix (Fin 2) (Fin 2) ℝ) * !![a, b; c, d] = 1)
    (hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = -1) : b = 0 := by
  rw [Matrix.det_fin_two_of] at hdet
  have h00 := congrFun (congrFun hrec 0) 0
  have h01 := congrFun (congrFun hrec 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  by_contra hb
  have had : a = d := by
    have : b * (a - d) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hb
    · linarith
  subst had
  linarith

/-- II.02.T05, the first row from the phase: if `ω dt - k dx = ω₀ dt₀` for all increments, with
determinant one and equal diagonal entries, then the first row of the map is `(ω, k) / ω₀`. -/
theorem first_row_from_phase (a b c d ω k ω₀ : ℝ) (h0 : ω₀ ≠ 0)
    (hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (hd : d = a)
    (hphase : ∀ dt₀ dx₀ : ℝ,
      ω * (a * dt₀ + b * dx₀) - k * (c * dt₀ + d * dx₀) = ω₀ * dt₀) :
    a = ω / ω₀ ∧ b = k / ω₀ := by
  rw [Matrix.det_fin_two_of] at hdet
  have h1 := hphase 1 0
  have h2 := hphase 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  subst hd
  have hb : b * ω₀ = k := by
    have : b * ω₀ = b * (ω * d - k * c) := by rw [h1]
    have e : b * (ω * d - k * c) = d * (ω * b - k * d) + k * (d * d - b * c) := by ring
    rw [this, e, h2, hdet]; ring
  have ha : d * ω₀ = ω := by
    have : d * ω₀ = d * (ω * d - k * c) := by rw [h1]
    have e : d * (ω * d - k * c) = ω * (d * d - b * c) + c * (ω * b - k * d) := by ring
    rw [this, e, h2, hdet]; ring
  exact ⟨by field_simp; linarith, by field_simp; linarith⟩

/-- II.02.C03, in the cross-multiplied form, which includes the case `ω = 0`: for `dt ≠ 0` and
`dx = u dt`, `ω dt' = ω' dt` for every hyperbolic member exactly when `k = ω u / c_*²`. The two
readings `dt'` and `ω'` are computed from the member and its transpose. -/
theorem matching_condition_cross_multiplied (c ω k u dt : ℝ) (hc : c ≠ 0) (hdt : dt ≠ 0) :
    (∀ ζ : ℝ, ω * ((hyp c ζ *ᵥ ![dt, u * dt]) 0) = (((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0) * dt)
      ↔ k = ω * u / c ^ 2 := by
  have key : ∀ ζ : ℝ, ω * ((hyp c ζ *ᵥ ![dt, u * dt]) 0) - (((hyp c ζ)ᵀ *ᵥ ![ω, k]) 0) * dt
      = dt * Real.sinh ζ * (ω * u / c - c * k) := by
    intro ζ
    simp [hyp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  constructor
  · intro h
    have h1 := key 1
    rw [h 1, sub_self] at h1
    have hs : Real.sinh 1 ≠ 0 := by
      have := Real.sinh_pos_iff.mpr (zero_lt_one)
      exact this.ne'
    have : ω * u / c - c * k = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 (mul_ne_zero hdt hs)
      · exact h2
    field_simp at this ⊢
    linarith
  · intro hk ζ
    have h1 := key ζ
    have : ω * u / c - c * k = 0 := by rw [hk]; field_simp; ring
    rw [this, mul_zero] at h1
    linarith

/-- II.02.C04, the composite: a member along the first direction followed by a member along the
second, each the identity on the transverse components and with one constant `c` for both,
preserves `ω² - c² |k|²`. -/
theorem composite_two_directions_keeps_relation (c a₁ b₁ a₂ b₂ ω k₁ k₂ k₃ : ℝ)
    (h₁ : a₁ ^ 2 - b₁ * (c ^ 2 * b₁) = 1) (h₂ : a₂ ^ 2 - b₂ * (c ^ 2 * b₂) = 1) :
    (a₂ * (a₁ * ω + c ^ 2 * b₁ * k₁) + c ^ 2 * b₂ * k₂) ^ 2
        - c ^ 2 * ((a₁ * k₁ + b₁ * ω) ^ 2 + (a₂ * k₂ + b₂ * (a₁ * ω + c ^ 2 * b₁ * k₁)) ^ 2
            + k₃ ^ 2)
      = ω ^ 2 - c ^ 2 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) := by
  linear_combination
    (ω ^ 2 - c ^ 2 * k₁ ^ 2) * h₁
      + ((a₁ * ω + c ^ 2 * b₁ * k₁) ^ 2 - c ^ 2 * k₂ ^ 2) * h₂

end KinematicsAlgebra

section Members4

/-- II.02.C04: the member with parameter `ζ` along the first direction, with unit constant,
extended by the identity on the transverse components. -/
noncomputable def memberFirstAxis (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh ζ, Real.sinh ζ, 0, 0; Real.sinh ζ, Real.cosh ζ, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- II.02.C04: the member with parameter `ζ` along the second direction, with unit constant,
extended by the identity on the transverse components. -/
noncomputable def memberSecondAxis (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh ζ, 0, Real.sinh ζ, 0; 0, 1, 0, 0; Real.sinh ζ, 0, Real.cosh ζ, 0; 0, 0, 0, 1]

/-- II.02.C04, the non-commutation of the members: two members along different axes with non-zero
parameters do not commute. -/
theorem members_two_axes_do_not_commute (ζ₁ ζ₂ : ℝ) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) :
    memberFirstAxis ζ₁ * memberSecondAxis ζ₂ ≠ memberSecondAxis ζ₂ * memberFirstAxis ζ₁ := by
  intro h
  have h12 := congrFun (congrFun h 1) 2
  simp [memberFirstAxis, memberSecondAxis, Matrix.mul_apply, Fin.sum_univ_four] at h12
  rcases h12 with h | h
  · exact h₁ h
  · exact h₂ h

end Members4

section GeneratedMembers

/-- II.02.C04: the member along the first direction is the exponential of `ζ B₁`, with `B₁` the
generator `boostGen 0`. -/
theorem exp_boost_first_axis (ζ : ℝ) :
    NormedSpace.exp (ζ • (boostGen 0).map (Int.cast : ℤ → ℝ)) = memberFirstAxis ζ := by
  symm
  refine generated_group_unique _ memberFirstAxis ?_ ?_ ζ
  · intro η i j
    fin_cases i <;> fin_cases j <;>
      simp [memberFirstAxis, boostGen, Matrix.mul_apply] <;>
      first
        | exact Real.hasDerivAt_cosh η
        | exact Real.hasDerivAt_sinh η
        | exact hasDerivAt_const _ _
  · ext i j; fin_cases i <;> fin_cases j <;> simp [memberFirstAxis]

/-- II.02.C04: the member along the second direction is the exponential of `ζ B₂`, with `B₂` the
generator `boostGen 1`. -/
theorem exp_boost_second_axis (ζ : ℝ) :
    NormedSpace.exp (ζ • (boostGen 1).map (Int.cast : ℤ → ℝ)) = memberSecondAxis ζ := by
  symm
  refine generated_group_unique _ memberSecondAxis ?_ ?_ ζ
  · intro η i j
    fin_cases i <;> fin_cases j <;>
      simp [memberSecondAxis, boostGen, Matrix.mul_apply] <;>
      first
        | exact Real.hasDerivAt_cosh η
        | exact Real.hasDerivAt_sinh η
        | exact hasDerivAt_const _ _
  · ext i j; fin_cases i <;> fin_cases j <;> simp [memberSecondAxis]

/-- II.02.C04, the non-commutation of the members: `exp (ζ₁ B₁)` and `exp (ζ₂ B₂)` do not commute
for non-zero parameters. -/
theorem generated_members_do_not_commute (ζ₁ ζ₂ : ℝ) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) :
    NormedSpace.exp (ζ₁ • (boostGen 0).map (Int.cast : ℤ → ℝ))
        * NormedSpace.exp (ζ₂ • (boostGen 1).map (Int.cast : ℤ → ℝ))
      ≠ NormedSpace.exp (ζ₂ • (boostGen 1).map (Int.cast : ℤ → ℝ))
        * NormedSpace.exp (ζ₁ • (boostGen 0).map (Int.cast : ℤ → ℝ)) := by
  rw [exp_boost_first_axis, exp_boost_second_axis]
  exact members_two_axes_do_not_commute ζ₁ ζ₂ h₁ h₂

end GeneratedMembers


end KinematicsPiece

section ShearLimitPiece

open Matrix Filter Topology
open AbstractPhysics.SpacetimePhysics.Kinematics

section ShearLimit

/-- II.02.T02: the hyperbolic member is `C(η) I + S(η) B` with `C = cosh λη` and `S = sinh (λη) /
λ`, `λ = √(pq)`. -/
theorem hyp_member_coefficients (p q η : ℝ) (hp : 0 < p) (hq : 0 < q) :
    hyp (Real.sqrt (q / p)) (Real.sqrt (p * q) * η)
      = Real.cosh (Real.sqrt (p * q) * η) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        + (Real.sinh (Real.sqrt (p * q) * η) / Real.sqrt (p * q)) • !![0, p; q, 0] := by
  have hl : Real.sqrt (p * q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  have hc : Real.sqrt (q / p) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hq hp)).ne'
  obtain ⟨e1, e2⟩ := characteristic_constant p q hp hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyp]
  · rw [div_mul_eq_mul_div, mul_div_assoc, e1]; ring
  · rw [div_mul_eq_mul_div, mul_div_assoc, e2]; ring

/-- II.02.T02, the limit `pq → 0`: `sinh x ≤ x cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
        (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y := fun y =>
      ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    have : 0 ≤ y * Real.sinh y := mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
    linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- II.02.T02, the limit `pq → 0`: `|sinh x - x| ≤ |x| (cosh x - 1)`. -/
theorem abs_sinh_sub_self_le (x : ℝ) : |Real.sinh x - x| ≤ |x| * (Real.cosh x - 1) := by
  rcases le_total 0 x with hx | hx
  · have h1 := sinh_le_mul_cosh x hx
    have h2 : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    linarith
  · have hx' : 0 ≤ -x := by linarith
    have h1 := sinh_le_mul_cosh (-x) hx'
    have h2 : -x ≤ Real.sinh (-x) := Real.self_le_sinh_iff.mpr hx'
    rw [Real.sinh_neg, Real.cosh_neg] at h1
    rw [Real.sinh_neg] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
    linarith

/-- II.02.T02, the limit `pq → 0`: a continuous function that vanishes at zero is below a given
positive bound near zero. -/
theorem small_parameter_of_continuous (g : ℝ → ℝ) (hg : Continuous g) (h0 : g 0 = 0) (ε : ℝ)
    (hε : 0 < ε) : ∃ δ > 0, ∀ d : ℝ, |d| < δ → g d < ε := by
  have h := (hg.tendsto 0)
  rw [h0, Metric.tendsto_nhds_nhds] at h
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun d hdlt => ?_⟩
  have := hd (x := d) (by simpa [Real.dist_eq] using hdlt)
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

/-- II.02.T02, the limit `pq → 0` from the hyperbolic side: `cosh λη → 1` and `sinh (λη) / λ → η`
as `λ → 0`, uniformly for `|η| ≤ M`. -/
theorem hyperbolic_coefficients_tend_to_shear (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ lam : ℝ, lam ≠ 0 → |lam| < δ → ∀ η : ℝ, |η| ≤ M →
      |Real.cosh (lam * η) - 1| < ε ∧ |Real.sinh (lam * η) / lam - η| < ε := by
  obtain ⟨δ, hδ, hd⟩ := small_parameter_of_continuous
    (fun d => (M + 1) * (Real.exp ((d * M) ^ 2 / 2) - 1)) (by fun_prop) (by simp) ε hε
  refine ⟨δ, hδ, fun lam hlam hlt η hη => ?_⟩
  have hb := hd |lam| (by rwa [abs_abs])
  have hx : (lam * η) ^ 2 ≤ (|lam| * M) ^ 2 := by
    rw [← sq_abs (lam * η), abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hη (abs_nonneg _)) 2
  have hc1 : 1 ≤ Real.cosh (lam * η) := Real.one_le_cosh _
  have hc2 : Real.cosh (lam * η) ≤ Real.exp ((|lam| * M) ^ 2 / 2) :=
    (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by linarith))
  set w := Real.exp ((|lam| * M) ^ 2 / 2) - 1 with hw
  have hw0 : 0 ≤ w := by linarith
  have hcw : Real.cosh (lam * η) - 1 ≤ w := by linarith
  constructor
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have hs := abs_sinh_sub_self_le (lam * η)
    have e : Real.sinh (lam * η) / lam - η = (Real.sinh (lam * η) - lam * η) / lam := by
      field_simp
    rw [e, abs_div]
    have hl : 0 < |lam| := abs_pos.mpr hlam
    rw [div_lt_iff₀ hl]
    rw [abs_mul] at hs
    have h1 : |lam| * |η| * (Real.cosh (lam * η) - 1) ≤ |lam| * (M * w) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hl.le
      exact mul_le_mul hη hcw (by linarith) hM
    have h2 : M * w < ε := by nlinarith
    nlinarith

/-- II.02.T02, the limit `pq → 0` from the circular side: `cos λη → 1` and `sin (λη) / λ → η` as
`λ → 0`, uniformly for `|η| ≤ M`. -/
theorem circular_coefficients_tend_to_shear (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ lam : ℝ, lam ≠ 0 → |lam| < δ → ∀ η : ℝ, |η| ≤ M →
      |Real.cos (lam * η) - 1| < ε ∧ |Real.sin (lam * η) / lam - η| < ε := by
  obtain ⟨δ₀, hδ₀, hd⟩ := small_parameter_of_continuous
    (fun d => (M + 1) * ((d * M) ^ 2 / 2)) (by fun_prop) (by simp) ε hε
  refine ⟨min δ₀ (1 / (M + 1)), lt_min hδ₀ (by positivity), fun lam hlam hlt η hη => ?_⟩
  have hb := hd |lam| (by rw [abs_abs]; exact hlt.trans_le (min_le_left _ _))
  have hl : 0 < |lam| := abs_pos.mpr hlam
  have hlam1 : |lam| * (M + 1) < 1 := by
    have := hlt.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hxabs : |lam * η| ≤ |lam| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hη (abs_nonneg _)
  have hx1 : |lam * η| ≤ 1 := by nlinarith
  have hx : (lam * η) ^ 2 ≤ (|lam| * M) ^ 2 := by
    rw [← sq_abs (lam * η)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxabs 2
  set w := (|lam| * M) ^ 2 / 2 with hw
  have hw0 : 0 ≤ w := by positivity
  constructor
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := lam * η)
    have h2 := Real.cos_le_one (lam * η)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · -- |sin x - x| ≤ |x| * (x^2 / 2) for |x| ≤ 1
    have hsin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Real.sin x - x| ≤ x * (x ^ 2 / 2) := by
      intro x hx0 hx1
      rcases hx0.eq_or_lt with h | h
      · rw [← h]; simp
      · have h1 := Real.sin_lt h
        have h2 := Real.sin_gt_sub_cube h
        rw [abs_of_nonpos (by linarith)]
        nlinarith [pow_pos h 3]
    have hs : |Real.sin (lam * η) - lam * η| ≤ |lam * η| * ((lam * η) ^ 2 / 2) := by
      rcases le_total 0 (lam * η) with h | h
      · have := hsin (lam * η) h (by rwa [abs_of_nonneg h] at hx1)
        rwa [abs_of_nonneg h]
      · have := hsin (-(lam * η)) (by linarith) (by rwa [abs_of_nonpos h] at hx1)
        rw [Real.sin_neg, ← abs_neg] at this
        have e : -(-Real.sin (lam * η) - -(lam * η)) = Real.sin (lam * η) - lam * η := by ring
        rw [e, neg_sq] at this
        rwa [abs_of_nonpos h]
    have e : Real.sin (lam * η) / lam - η = (Real.sin (lam * η) - lam * η) / lam := by
      field_simp
    rw [e, abs_div, div_lt_iff₀ hl]
    rw [abs_mul] at hs
    have h1 : |lam| * |η| * ((lam * η) ^ 2 / 2) ≤ |lam| * (M * w) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hl.le
      exact mul_le_mul hη (by linarith) (by positivity) hM
    have h2 : M * w < ε := by nlinarith
    nlinarith

end ShearLimit

end ShearLimitPiece

section FieldsPiece

open Matrix Filter Topology

section Partial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivative of a function of finitely many real variables in the variable `μ`. Used
for the statements on fields of class `C²` (chapter 4, II.07.T01, II.07.T03, II.05.T05). -/
noncomputable def pd (μ : ι) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (Pi.single μ 1)

/-- Chapter 4, fields of class `C²`: the partial derivative of a sum of differentiable functions.
-/
theorem pd_add (μ : ι) {f g : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd μ (fun x => f x + g x) = fun x => pd μ f x + pd μ g x := by
  funext x; simp only [pd]; rw [fderiv_fun_add (hf x) (hg x)]; rfl

/-- Chapter 4, fields of class `C²`: the partial derivative of a difference of differentiable
functions. -/
theorem pd_sub (μ : ι) {f g : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd μ (fun x => f x - g x) = fun x => pd μ f x - pd μ g x := by
  funext x; simp only [pd]; rw [fderiv_fun_sub (hf x) (hg x)]; rfl

/-- Chapter 4, fields of class `C²`: the partial derivative of a constant multiple. -/
theorem pd_const_mul (μ : ι) (c : ℝ) {f : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) :
    pd μ (fun x => c * f x) = fun x => c * pd μ f x := by
  funext x; simp only [pd]; rw [fderiv_const_mul (hf x)]; rfl

/-- Chapter 4, fields of class `C²`: the partial derivative of the negative. -/
theorem pd_neg (μ : ι) (f : (ι → ℝ) → ℝ) :
    pd μ (fun x => -f x) = fun x => -pd μ f x := by
  funext x; simp only [pd]; rw [fderiv_fun_neg]; rfl

/-- II.06.T06 and II.07.T03, the product rule for a partial derivative. -/
theorem pd_mul (μ : ι) {f g : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd μ (fun x => f x * g x) = fun x => pd μ f x * g x + f x * pd μ g x := by
  funext x; simp only [pd]; rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

omit [Fintype ι] in
/-- Chapter 4: the partial derivative of a constant is zero. -/
theorem pd_const (μ : ι) (c : ℝ) : pd μ (fun _ : ι → ℝ => c) = fun _ => 0 := by
  funext x; simp [pd]

/-- Chapter 4: a partial derivative of a function of class `C²` is of class `C¹`. -/
theorem pd_contDiff_one (μ : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (pd μ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Chapter 4: a partial derivative of a function of class `C³` is of class `C²`. -/
theorem pd_contDiff_two (μ : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (pd μ f) :=
  (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

/-- Chapter 4: a partial derivative of a function of class `C²` is differentiable. -/
theorem pd_differentiable (μ : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (pd μ f) :=
  (pd_contDiff_one μ hf).differentiable (by norm_num)

/-- II.06.T02, II.06.T01, II.05.T05: for a function of class `C²` the partial derivatives commute
(symmetry of the second derivative). -/
theorem pd_comm (μ ν : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    pd μ (pd ν f) = pd ν (pd μ f) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have key : ∀ a b : ι, pd a (pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

end Partial

section Fields

/-- Chapter 4: the points of time and space, with the index `0` for the time and `1, 2, 3` for the
place. -/
abbrev SpaceTime : Type := Fin 4 → ℝ

/-- Chapter 4: the derivative in time of a function on time and space. -/
noncomputable abbrev dTime (f : SpaceTime → ℝ) : SpaceTime → ℝ := pd (0 : Fin 4) f

/-- Chapter 4: the derivative in the `i`-th direction of space. -/
noncomputable abbrev dSpace (i : Fin 3) (f : SpaceTime → ℝ) : SpaceTime → ℝ := pd i.succ f

/-- Chapter 4: the gradient of a function on time and space. -/
noncomputable def fieldGrad (f : SpaceTime → ℝ) : Fin 3 → SpaceTime → ℝ := fun i => dSpace i f

/-- Chapter 4: the divergence of a field of three components. -/
noncomputable def fieldDiv (v : Fin 3 → SpaceTime → ℝ) : SpaceTime → ℝ :=
  fun x => dSpace 0 (v 0) x + dSpace 1 (v 1) x + dSpace 2 (v 2) x

/-- Chapter 4: the curl of a field of three components. -/
noncomputable def fieldCurl (v : Fin 3 → SpaceTime → ℝ) : Fin 3 → SpaceTime → ℝ :=
  ![fun x => dSpace 1 (v 2) x - dSpace 2 (v 1) x,
    fun x => dSpace 2 (v 0) x - dSpace 0 (v 2) x,
    fun x => dSpace 0 (v 1) x - dSpace 1 (v 0) x]

/-- II.06.C02: the Laplacian of a function on time and space. -/
noncomputable def fieldLaplacian (f : SpaceTime → ℝ) : SpaceTime → ℝ :=
  fun x => dSpace 0 (dSpace 0 f) x + dSpace 1 (dSpace 1 f) x + dSpace 2 (dSpace 2 f) x

/-- Chapter 4, dictionary E2: `X = ∂ₜ a + ∇ψ`, for a generator `a` and a scalar `ψ` that are
functions on time and space. -/
noncomputable def generatorX (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ) (i : Fin 3) :
    SpaceTime → ℝ := fun x => dTime (a i) x + dSpace i ψ x

/-- Chapter 4, dictionary E2: `E = -γ X`. -/
noncomputable def electricField (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (i : Fin 3) : SpaceTime → ℝ := fun x => -γ * generatorX a ψ i x

/-- Chapter 4, dictionary E2: `B = γ ∇ × a`. -/
noncomputable def magneticField (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ) (i : Fin 3) :
    SpaceTime → ℝ := fun x => γ * fieldCurl a i x

/-- Chapter 4: the component of `X` as a function. -/
theorem generatorX_def (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ) (i : Fin 3) :
    generatorX a ψ i = fun x => dTime (a i) x + dSpace i ψ x := rfl
/-- Chapter 4: the component of `E` as a function. -/
theorem electricField_def (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ) (i : Fin 3) :
    electricField γ a ψ i = fun x => -γ * generatorX a ψ i x := rfl
/-- Chapter 4: the component of `B` as a function. -/
theorem magneticField_def (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ) (i : Fin 3) :
    magneticField γ a i = fun x => γ * fieldCurl a i x := rfl

/-- Chapter 4: the divergence as a function. -/
theorem fieldDiv_def (v : Fin 3 → SpaceTime → ℝ) :
    fieldDiv v = fun x => dSpace 0 (v 0) x + dSpace 1 (v 1) x + dSpace 2 (v 2) x := rfl
/-- II.06.C02: the Laplacian as a function. -/
theorem fieldLaplacian_def (f : SpaceTime → ℝ) :
    fieldLaplacian f
      = fun x => dSpace 0 (dSpace 0 f) x + dSpace 1 (dSpace 1 f) x + dSpace 2 (dSpace 2 f) x :=
  rfl

/-- Chapter 4: the first component of the curl. -/
theorem fieldCurl_zero (v : Fin 3 → SpaceTime → ℝ) :
    fieldCurl v 0 = fun x => dSpace 1 (v 2) x - dSpace 2 (v 1) x := rfl
/-- Chapter 4: the second component of the curl. -/
theorem fieldCurl_one (v : Fin 3 → SpaceTime → ℝ) :
    fieldCurl v 1 = fun x => dSpace 2 (v 0) x - dSpace 0 (v 2) x := rfl
/-- Chapter 4: the third component of the curl. -/
theorem fieldCurl_two (v : Fin 3 → SpaceTime → ℝ) :
    fieldCurl v 2 = fun x => dSpace 0 (v 1) x - dSpace 1 (v 0) x := rfl

/-- Chapter 4: the side conditions of differentiability of the fields. -/
local macro "field_side" : tactic =>
  `(tactic| (intros; apply_rules [Differentiable.fun_add, Differentiable.fun_sub,
      Differentiable.fun_neg, Differentiable.const_mul, Differentiable.mul, pd_differentiable, pd_contDiff_one,
      pd_contDiff_two, ContDiff.add, ContDiff.sub, ContDiff.neg, ContDiff.mul, contDiff_const]))

/-- Chapter 4: carries the partial derivatives through sums, differences and constant factors. -/
local macro "field_linear" : tactic =>
  `(tactic| simp (disch := field_side) only [pd_add, pd_sub, pd_const_mul, pd_neg])

/-- Chapter 4: the curl of a field of class `C²` is of class `C¹`. -/
theorem fieldCurl_contDiff_one (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 2 (v i))
    (i : Fin 3) : ContDiff ℝ 1 (fieldCurl v i) := by
  fin_cases i
  · exact (pd_contDiff_one _ (hv 2)).sub (pd_contDiff_one _ (hv 1))
  · exact (pd_contDiff_one _ (hv 0)).sub (pd_contDiff_one _ (hv 2))
  · exact (pd_contDiff_one _ (hv 1)).sub (pd_contDiff_one _ (hv 0))

/-- Chapter 4: the curl of a field of class `C³` is of class `C²`. -/
theorem fieldCurl_contDiff_two (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 3 (v i))
    (i : Fin 3) : ContDiff ℝ 2 (fieldCurl v i) := by
  fin_cases i
  · exact (pd_contDiff_two _ (hv 2)).sub (pd_contDiff_two _ (hv 1))
  · exact (pd_contDiff_two _ (hv 0)).sub (pd_contDiff_two _ (hv 2))
  · exact (pd_contDiff_two _ (hv 1)).sub (pd_contDiff_two _ (hv 0))

/-- Chapter 4: `X` is of class `C¹` for `a`, `ψ` of class `C²`. -/
theorem generatorX_contDiff_one (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) :
    ContDiff ℝ 1 (generatorX a ψ i) :=
  (pd_contDiff_one _ (ha i)).add (pd_contDiff_one _ hψ)

/-- Chapter 4: `X` is of class `C²` for `a`, `ψ` of class `C³`. -/
theorem generatorX_contDiff_two (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 3 (a i)) (hψ : ContDiff ℝ 3 ψ) (i : Fin 3) :
    ContDiff ℝ 2 (generatorX a ψ i) :=
  (pd_contDiff_two _ (ha i)).add (pd_contDiff_two _ hψ)

/-- II.06.T02 and II.06.T01, for fields of class `C²`: the divergence of a curl vanishes. -/
theorem fieldDiv_fieldCurl (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 2 (v i))
    (x : SpaceTime) : fieldDiv (fieldCurl v) x = 0 := by
  simp only [fieldDiv, fieldCurl_zero, fieldCurl_one, fieldCurl_two, dSpace]
  field_linear
  rw [pd_comm (Fin.succ 1) (Fin.succ 0) (hv 2), pd_comm (Fin.succ 2) (Fin.succ 0) (hv 1),
    pd_comm (Fin.succ 2) (Fin.succ 1) (hv 0)]
  ring

/-- II.06.T02, for functions of class `C²`: the curl of a gradient vanishes. -/
theorem fieldCurl_fieldGrad (f : SpaceTime → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin 3)
    (x : SpaceTime) : fieldCurl (fieldGrad f) i x = 0 := by
  fin_cases i
  · show pd (Fin.succ 1) (pd (Fin.succ 2) f) x - pd (Fin.succ 2) (pd (Fin.succ 1) f) x = 0
    rw [pd_comm (Fin.succ 2) (Fin.succ 1) hf]; ring
  · show pd (Fin.succ 2) (pd (Fin.succ 0) f) x - pd (Fin.succ 0) (pd (Fin.succ 2) f) x = 0
    rw [pd_comm (Fin.succ 2) (Fin.succ 0) hf]; ring
  · show pd (Fin.succ 0) (pd (Fin.succ 1) f) x - pd (Fin.succ 1) (pd (Fin.succ 0) f) x = 0
    rw [pd_comm (Fin.succ 1) (Fin.succ 0) hf]; ring

/-- II.06.T02, for a generator of class `C²` and with no equation assumed: `∇ · B = 0`. -/
theorem magnetic_divergence_zero (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (x : SpaceTime) : fieldDiv (magneticField γ a) x = 0 := by
  have h := fieldDiv_fieldCurl a ha x
  have hc := fun i => (fieldCurl_contDiff_one a ha i).differentiable (by norm_num)
  simp only [fieldDiv, magneticField_def, dSpace] at h ⊢
  rw [pd_const_mul _ _ (hc 0), pd_const_mul _ _ (hc 1), pd_const_mul _ _ (hc 2)]
  linear_combination γ * h

/-- II.06.T02, for `a` and `ψ` of class `C²` and with no equation assumed: `∇ × E = -∂ₜ B`. -/
theorem faraday_identity (γ : ℝ) (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) (x : SpaceTime) :
    fieldCurl (electricField γ a ψ) i x = -dTime (magneticField γ a i) x := by
  fin_cases i <;>
    simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, electricField_def,
      magneticField_def, generatorX_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dSpace, dTime] <;>
    field_linear
  · rw [pd_comm (Fin.succ 1) 0 (ha 2), pd_comm (Fin.succ 2) 0 (ha 1),
      pd_comm (Fin.succ 2) (Fin.succ 1) hψ]
    ring
  · rw [pd_comm (Fin.succ 2) 0 (ha 0), pd_comm (Fin.succ 0) 0 (ha 2),
      pd_comm (Fin.succ 2) (Fin.succ 0) hψ]
    ring
  · rw [pd_comm (Fin.succ 0) 0 (ha 1), pd_comm (Fin.succ 1) 0 (ha 0),
      pd_comm (Fin.succ 1) (Fin.succ 0) hψ]
    ring

/-- II.06.T06, II.07.T03: carries the partial derivatives through sums, constant factors and
products. -/
local macro "field_product" : tactic =>
  `(tactic| simp (disch := field_side) only [pd_add, pd_sub, pd_const_mul, pd_neg, pd_mul])

/-- Chapter 4: fields with equal components have equal curls. -/
theorem fieldCurl_congr (u w : Fin 3 → SpaceTime → ℝ) (h : ∀ j, u j = w j) :
    fieldCurl u = fieldCurl w := by
  have : u = w := funext h
  rw [this]

/-- Chapter 4: the curl of a constant multiple of a differentiable field. -/
theorem fieldCurl_const_mul (c : ℝ) (v : Fin 3 → SpaceTime → ℝ)
    (hv : ∀ i, Differentiable ℝ (v i)) (i : Fin 3) (x : SpaceTime) :
    fieldCurl (fun j y => c * v j y) i x = c * fieldCurl v i x := by
  fin_cases i <;>
    simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, dSpace] <;>
    field_linear <;> ring

/-- II.06.T03, first part, for fields that are functions on time and space: the replacement `a → a
+ ∇χ`, `ψ → ψ - ∂ₜχ` with `χ` of class `C²` leaves `X` and `Y = ∇ × a` unchanged. The statement on
the change of the functional is not covered. -/
theorem representation_freedom (a : Fin 3 → SpaceTime → ℝ) (ψ χ : SpaceTime → ℝ)
    (ha : ∀ i, Differentiable ℝ (a i)) (hψ : Differentiable ℝ ψ) (hχ : ContDiff ℝ 2 χ)
    (i : Fin 3) (x : SpaceTime) :
    generatorX (fun j y => a j y + dSpace j χ y) (fun y => ψ y - dTime χ y) i x
        = generatorX a ψ i x ∧
      fieldCurl (fun j y => a j y + dSpace j χ y) i x = fieldCurl a i x := by
  constructor
  · simp only [generatorX_def, dSpace, dTime]
    field_linear
    rw [pd_comm (Fin.succ i) 0 hχ]
    ring
  · fin_cases i <;>
      simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, dSpace] <;>
      field_linear
    · rw [pd_comm (Fin.succ 2) (Fin.succ 1) hχ]; ring
    · rw [pd_comm (Fin.succ 2) (Fin.succ 0) hχ]; ring
    · rw [pd_comm (Fin.succ 1) (Fin.succ 0) hχ]; ring

/-- II.06.C01, for `a` and `ψ` of class `C²`: the two sourced equations of II.06.T04 give, with
the dictionary, the four equations in the Maxwell form, with `ε_s = ρ_s / γ²` and `κ = γ² / H`. -/
theorem maxwell_form (ρs H γ : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0) (hγ : γ ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (ρ : SpaceTime → ℝ) (J : Fin 3 → SpaceTime → ℝ)
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = γ * ρ x)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x
      = γ * J i x) :
    (∀ x, fieldDiv (electricField γ a ψ) x = ρ x / (ρs / γ ^ 2)) ∧
    (∀ x, fieldDiv (magneticField γ a) x = 0) ∧
    (∀ i x, fieldCurl (electricField γ a ψ) i x = -dTime (magneticField γ a i) x) ∧
    (∀ i x, fieldCurl (magneticField γ a) i x
      = γ ^ 2 / H * J i x + ρs / γ ^ 2 * (γ ^ 2 / H) * dTime (electricField γ a ψ i) x) := by
  have hX := fun i => (generatorX_contDiff_one a ψ ha hψ i).differentiable (by norm_num)
  have hY := fun i => (fieldCurl_contDiff_one a ha i).differentiable (by norm_num)
  refine ⟨fun x => ?_, magnetic_divergence_zero γ a ha, faraday_identity γ a ψ ha hψ,
    fun i x => ?_⟩
  · have h := h1 x
    simp only [fieldDiv_def, electricField_def, dSpace] at h ⊢
    rw [pd_const_mul _ _ (hX 0), pd_const_mul _ _ (hX 1), pd_const_mul _ _ (hX 2)]
    have hρx : ρ x = -ρs * (pd (Fin.succ 0) (generatorX a ψ 0) x
        + pd (Fin.succ 1) (generatorX a ψ 1) x + pd (Fin.succ 2) (generatorX a ψ 2) x) / γ := by
      field_simp; linarith
    rw [hρx]
    field_simp
    ring
  · have h := h2 i x
    have e1 : fieldCurl (magneticField γ a) i x = γ * fieldCurl (fieldCurl a) i x :=
      fieldCurl_const_mul γ (fieldCurl a) hY i x
    have e2 : dTime (electricField γ a ψ i) x = -γ * dTime (generatorX a ψ i) x := by
      simp only [electricField_def, dTime]
      rw [pd_const_mul _ _ (hX i)]
    have hcc : fieldCurl (fieldCurl a) i x
        = (γ * J i x - ρs * dTime (generatorX a ψ i) x) / H := by
      field_simp; linarith
    rw [e1, e2, hcc]
    field_simp
    ring

/-- II.06.T01, for fields in three dimensions, `a` and `ψ` of class `C³` (so that `X` is of class
`C²`) and `M` of class `C²`: the two sourced equations with `J_eff = C + ∇ × M` give `∂ₜρ + ∇ · C
= 0`. -/
theorem continuity_of_sources (ρs H γ : ℝ) (hγ : γ ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 3 (a i)) (hψ : ContDiff ℝ 3 ψ)
    (ρ : SpaceTime → ℝ) (C M : Fin 3 → SpaceTime → ℝ) (hM : ∀ i, ContDiff ℝ 2 (M i))
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = γ * ρ x)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x
      = γ * (C i x + fieldCurl M i x)) (x : SpaceTime) :
    dTime ρ x + fieldDiv C x = 0 := by
  have hX := generatorX_contDiff_two a ψ ha hψ
  have hY := fieldCurl_contDiff_two a ha
  have hYY := fun i => (fieldCurl_contDiff_one (fieldCurl a) hY i).differentiable (by norm_num)
  have hMM := fun i => (fieldCurl_contDiff_one M hM i).differentiable (by norm_num)
  have hρ : ρ = fun y => (-ρs / γ) * fieldDiv (generatorX a ψ) y := by
    funext y; have := h1 y; field_simp; linarith
  have hC : ∀ i, C i = fun y => (ρs / γ) * dTime (generatorX a ψ i) y
      + (H / γ) * fieldCurl (fieldCurl a) i y - fieldCurl M i y := by
    intro i; funext y; have := h2 i y; field_simp; linarith
  have d1 := fieldDiv_fieldCurl (fieldCurl a) hY x
  have d2 := fieldDiv_fieldCurl M hM x
  rw [hρ]
  simp only [fieldDiv_def, hC, dSpace, dTime] at d1 d2 ⊢
  field_linear
  rw [pd_comm (Fin.succ 0) 0 (hX 0), pd_comm (Fin.succ 1) 0 (hX 1),
    pd_comm (Fin.succ 2) 0 (hX 2)]
  linear_combination (H / γ) * d1 - d2

/-- II.06.C02 and II.06.T05: for a field of class `C²`, `∇ × (∇ × v) = ∇(∇ · v) - ∇² v`. -/
theorem fieldCurl_fieldCurl (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 2 (v i))
    (i : Fin 3) (x : SpaceTime) :
    fieldCurl (fieldCurl v) i x = dSpace i (fieldDiv v) x - fieldLaplacian (v i) x := by
  fin_cases i <;>
    simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, fieldDiv_def, fieldLaplacian_def,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dSpace] <;>
    field_linear
  · rw [pd_comm (Fin.succ 1) (Fin.succ 0) (hv 1), pd_comm (Fin.succ 2) (Fin.succ 0) (hv 2)]
    ring
  · rw [pd_comm (Fin.succ 1) (Fin.succ 0) (hv 0), pd_comm (Fin.succ 2) (Fin.succ 1) (hv 2)]
    ring
  · rw [pd_comm (Fin.succ 2) (Fin.succ 0) (hv 0), pd_comm (Fin.succ 2) (Fin.succ 1) (hv 1)]
    ring

/-- II.06.C02: for a field of class `C²` the curl commutes with the derivative in time. -/
theorem fieldCurl_dTime (v : Fin 3 → SpaceTime → ℝ) (hv : ∀ i, ContDiff ℝ 2 (v i))
    (i : Fin 3) (x : SpaceTime) :
    fieldCurl (fun j => dTime (v j)) i x = dTime (fieldCurl v i) x := by
  fin_cases i <;>
    simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, dSpace, dTime] <;>
    field_linear
  · rw [pd_comm (Fin.succ 1) 0 (hv 2), pd_comm (Fin.succ 2) 0 (hv 1)]
  · rw [pd_comm (Fin.succ 2) 0 (hv 0), pd_comm (Fin.succ 0) 0 (hv 2)]
  · rw [pd_comm (Fin.succ 0) 0 (hv 1), pd_comm (Fin.succ 1) 0 (hv 0)]

/-- II.06.C02: `∇ × X = ∂ₜ (∇ × a)` for `a` and `ψ` of class `C²`. -/
theorem fieldCurl_generatorX (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) (x : SpaceTime) :
    fieldCurl (generatorX a ψ) i x = dTime (fieldCurl a i) x := by
  fin_cases i <;>
    simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, generatorX_def, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, dSpace, dTime] <;>
    field_linear
  · rw [pd_comm (Fin.succ 1) 0 (ha 2), pd_comm (Fin.succ 2) 0 (ha 1),
      pd_comm (Fin.succ 2) (Fin.succ 1) hψ]
    ring
  · rw [pd_comm (Fin.succ 2) 0 (ha 0), pd_comm (Fin.succ 0) 0 (ha 2),
      pd_comm (Fin.succ 2) (Fin.succ 0) hψ]
    ring
  · rw [pd_comm (Fin.succ 0) 0 (ha 1), pd_comm (Fin.succ 1) 0 (ha 0),
      pd_comm (Fin.succ 1) (Fin.succ 0) hψ]
    ring

/-- II.06.C02, the wave equations, for `a` and `ψ` of class `C³` and no sources: `∇² X - (ρ_s / H)
∂ₜ² X = 0` and `∇² Y - (ρ_s / H) ∂ₜ² Y = 0`. -/
theorem wave_equations_generator (ρs H : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 3 (a i)) (hψ : ContDiff ℝ 3 ψ)
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = 0)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x = 0)
    (i : Fin 3) (x : SpaceTime) :
    fieldLaplacian (generatorX a ψ i) x - ρs / H * dTime (dTime (generatorX a ψ i)) x = 0 ∧
      fieldLaplacian (fieldCurl a i) x - ρs / H * dTime (dTime (fieldCurl a i)) x = 0 := by
  have ha2 : ∀ i, ContDiff ℝ 2 (a i) := fun i => (ha i).of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hX := generatorX_contDiff_two a ψ ha hψ
  have hY := fieldCurl_contDiff_two a ha
  have hdivX : fieldDiv (generatorX a ψ) = fun _ => 0 := by
    funext y
    have := h1 y
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (neg_eq_zero.mp h) hρs
    · exact h
  have hdivY : fieldDiv (fieldCurl a) = fun _ => 0 := by
    funext y; exact fieldDiv_fieldCurl a ha2 y
  have hcurlY : ∀ j, fieldCurl (fieldCurl a) j = fun y => (-ρs / H) * dTime (generatorX a ψ j) y := by
    intro j; funext y; have := h2 j y; field_simp; linarith
  have hcurlX : ∀ j, fieldCurl (generatorX a ψ) j = dTime (fieldCurl a j) := by
    intro j; funext y; exact fieldCurl_generatorX a ψ ha2 hψ2 j y
  constructor
  · have e1 := fieldCurl_fieldCurl (generatorX a ψ) hX i x
    rw [hdivX] at e1
    have e2 : fieldCurl (fieldCurl (generatorX a ψ)) i x
        = dTime (fieldCurl (fieldCurl a) i) x := by
      rw [fieldCurl_congr _ _ hcurlX]
      exact fieldCurl_dTime (fieldCurl a) hY i x
    rw [hcurlY i] at e2
    have e3 : dTime (fun y => (-ρs / H) * dTime (generatorX a ψ i) y) x
        = (-ρs / H) * dTime (dTime (generatorX a ψ i)) x := by
      simp only [dTime]
      rw [pd_const_mul _ _ (pd_differentiable _ (hX i))]
    have e4 : dSpace i (fun _ : SpaceTime => (0 : ℝ)) x = 0 := by
      simp only [dSpace]; rw [pd_const]
    rw [e2, e3, e4] at e1
    linear_combination e1
  · have e1 := fieldCurl_fieldCurl (fieldCurl a) hY i x
    rw [hdivY] at e1
    have hXd : ∀ j, Differentiable ℝ (dTime (generatorX a ψ j)) :=
      fun j => pd_differentiable _ (hX j)
    have e2 : fieldCurl (fieldCurl (fieldCurl a)) i x
        = (-ρs / H) * fieldCurl (fun j => dTime (generatorX a ψ j)) i x := by
      rw [fieldCurl_congr _ _ hcurlY]
      exact fieldCurl_const_mul _ _ hXd i x
    have e3 : fieldCurl (fun j => dTime (generatorX a ψ j)) i x
        = dTime (dTime (fieldCurl a i)) x := by
      rw [fieldCurl_dTime (generatorX a ψ) hX i x, hcurlX i]
    have e4 : dSpace i (fun _ : SpaceTime => (0 : ℝ)) x = 0 := by
      simp only [dSpace]; rw [pd_const]
    rw [e2, e3, e4] at e1
    linear_combination e1

/-- II.06.C02, the wave equations for fields that are functions on time and space (`a`, `ψ` of
class `C³`, so that `E` and `B` are of class `C²`), with no sources: `∇² E - ε_s κ ∂ₜ² E = 0` and
`∇² B - ε_s κ ∂ₜ² B = 0`. The statement on plane waves is not covered here. -/
theorem wave_equations_fields (ρs H γ : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0) (hγ : γ ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 3 (a i)) (hψ : ContDiff ℝ 3 ψ)
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = 0)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x = 0)
    (i : Fin 3) (x : SpaceTime) :
    fieldLaplacian (electricField γ a ψ i) x
        - ρs / γ ^ 2 * (γ ^ 2 / H) * dTime (dTime (electricField γ a ψ i)) x = 0 ∧
      fieldLaplacian (magneticField γ a i) x
        - ρs / γ ^ 2 * (γ ^ 2 / H) * dTime (dTime (magneticField γ a i)) x = 0 := by
  have hX := generatorX_contDiff_two a ψ ha hψ
  have hY := fieldCurl_contDiff_two a ha
  obtain ⟨w1, w2⟩ := wave_equations_generator ρs H hρs hH a ψ ha hψ h1 h2 i x
  have hXd : ∀ j, Differentiable ℝ (generatorX a ψ j) :=
    fun j => (hX j).differentiable (by norm_num)
  have hYd : ∀ j, Differentiable ℝ (fieldCurl a j) :=
    fun j => (hY j).differentiable (by norm_num)
  have hc : ρs / γ ^ 2 * (γ ^ 2 / H) = ρs / H := by field_simp
  rw [hc]
  constructor
  · simp only [fieldLaplacian_def, electricField_def, dSpace, dTime] at w1 ⊢
    field_linear
    linear_combination -γ * w1
  · simp only [fieldLaplacian_def, magneticField_def, dSpace, dTime] at w2 ⊢
    field_linear
    linear_combination γ * w2

/-- II.06.T05, for `a` and `ψ` of class `C²`, with the insertion of the two sourced equations:
under `ρ_s ∂ₜψ + H ∇ · a = 0`, `ρ_s ∂ₜ² a - H ∇² a = γ J_eff` and `(ρ_s / H) ∂ₜ² ψ - ∇² ψ = γ ρ /
ρ_s`. That the condition can be attained is not covered. -/
theorem sourced_wave_equations (ρs H γ : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (ρ : SpaceTime → ℝ) (J : Fin 3 → SpaceTime → ℝ)
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = γ * ρ x)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x
      = γ * J i x)
    (hcond : ∀ x, ρs * dTime ψ x + H * fieldDiv a x = 0) :
    (∀ i x, ρs * dTime (dTime (a i)) x - H * fieldLaplacian (a i) x = γ * J i x) ∧
      (∀ x, ρs / H * dTime (dTime ψ) x - fieldLaplacian ψ x = γ * ρ x / ρs) := by
  have hdiva : fieldDiv a = fun y => (-ρs / H) * dTime ψ y := by
    funext y; have := hcond y; field_simp; linarith
  constructor
  · intro i x
    have e1 := fieldCurl_fieldCurl a ha i x
    rw [hdiva] at e1
    have e2 : dSpace i (fun y => (-ρs / H) * dTime ψ y) x
        = (-ρs / H) * dTime (dSpace i ψ) x := by
      simp only [dSpace, dTime]
      rw [pd_const_mul _ _ (pd_differentiable _ hψ), pd_comm (Fin.succ i) 0 hψ]
    have e3 : dTime (generatorX a ψ i) x = dTime (dTime (a i)) x + dTime (dSpace i ψ) x := by
      simp only [generatorX_def, dSpace, dTime]
      field_linear
    have h := h2 i x
    rw [e1, e2, e3] at h
    rw [← h]
    field_simp
    ring
  · intro x
    have h := h1 x
    have hd := congrFun hdiva x
    have e : dTime (fieldDiv a) x = (-ρs / H) * dTime (dTime ψ) x := by
      rw [hdiva]
      simp only [dTime]
      rw [pd_const_mul _ _ (pd_differentiable _ hψ)]
    have e' : fieldDiv (generatorX a ψ) x = dTime (fieldDiv a) x + fieldLaplacian ψ x := by
      simp only [fieldDiv_def, fieldLaplacian_def, generatorX_def, dSpace, dTime]
      field_linear
      rw [pd_comm (Fin.succ 0) 0 (ha 0), pd_comm (Fin.succ 1) 0 (ha 1),
        pd_comm (Fin.succ 2) 0 (ha 2)]
      ring
    rw [e', e] at h
    field_simp
    field_simp at h
    linarith

/-- II.06.T06, II.07.T03: the cross product of two fields, by components. -/
noncomputable def fieldCross (u v : Fin 3 → SpaceTime → ℝ) : Fin 3 → SpaceTime → ℝ :=
  ![fun x => u 1 x * v 2 x - u 2 x * v 1 x,
    fun x => u 2 x * v 0 x - u 0 x * v 2 x,
    fun x => u 0 x * v 1 x - u 1 x * v 0 x]

/-- II.06.T06: the first component of the cross product of two fields. -/
theorem fieldCross_zero (u v : Fin 3 → SpaceTime → ℝ) :
    fieldCross u v 0 = fun x => u 1 x * v 2 x - u 2 x * v 1 x := rfl
/-- II.06.T06: the second component of the cross product of two fields. -/
theorem fieldCross_one (u v : Fin 3 → SpaceTime → ℝ) :
    fieldCross u v 1 = fun x => u 2 x * v 0 x - u 0 x * v 2 x := rfl
/-- II.06.T06: the third component of the cross product of two fields. -/
theorem fieldCross_two (u v : Fin 3 → SpaceTime → ℝ) :
    fieldCross u v 2 = fun x => u 0 x * v 1 x - u 1 x * v 0 x := rfl

/-- II.06.T06: the cross product of two fields is, at each point, the cross product of their
values. -/
theorem fieldCross_apply (u v : Fin 3 → SpaceTime → ℝ) (i : Fin 3) (x : SpaceTime) :
    fieldCross u v i x = ((fun j => u j x) ⨯₃ (fun j => v j x)) i := by
  fin_cases i <;> simp [fieldCross, cross_apply]

/-- II.06.T06: the energy density `u = (ε_s / 2) |E|² + |B|² / (2κ)`. -/
noncomputable def energyDensity (ε κ : ℝ) (E B : Fin 3 → SpaceTime → ℝ) : SpaceTime → ℝ :=
  fun x => ε / 2 * (E 0 x * E 0 x + E 1 x * E 1 x + E 2 x * E 2 x)
    + κ⁻¹ / 2 * (B 0 x * B 0 x + B 1 x * B 1 x + B 2 x * B 2 x)

/-- II.06.T06: the energy density as a function. -/
theorem energyDensity_def (ε κ : ℝ) (E B : Fin 3 → SpaceTime → ℝ) :
    energyDensity ε κ E B = fun x => ε / 2 * (E 0 x * E 0 x + E 1 x * E 1 x + E 2 x * E 2 x)
      + κ⁻¹ / 2 * (B 0 x * B 0 x + B 1 x * B 1 x + B 2 x * B 2 x) := rfl

/-- II.06.T06: `u ≥ 0` for non-negative coefficients. -/
theorem energyDensity_nonneg (ε κ : ℝ) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (E B : Fin 3 → SpaceTime → ℝ)
    (x : SpaceTime) : 0 ≤ energyDensity ε κ E B x := by
  have hk : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ
  simp only [energyDensity_def]
  have h1 : 0 ≤ E 0 x * E 0 x + E 1 x * E 1 x + E 2 x * E 2 x := by
    nlinarith [mul_self_nonneg (E 0 x), mul_self_nonneg (E 1 x), mul_self_nonneg (E 2 x)]
  have h2 : 0 ≤ B 0 x * B 0 x + B 1 x * B 1 x + B 2 x * B 2 x := by
    nlinarith [mul_self_nonneg (B 0 x), mul_self_nonneg (B 1 x), mul_self_nonneg (B 2 x)]
  have := mul_nonneg (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2)) h1
  have := mul_nonneg (div_nonneg hk (by norm_num : (0:ℝ) ≤ 2)) h2
  linarith

/-- II.06.T06, with the product rule, for differentiable fields that satisfy the third and the
fourth equation of II.06.C01: `∂ₜu + ∇ · P = -E · J_eff` with `P = E × B / κ`. The integrated form
is not covered. -/
theorem energy_balance_fields (ε κ : ℝ) (hκ : κ ≠ 0) (E B J : Fin 3 → SpaceTime → ℝ)
    (hE : ∀ i, Differentiable ℝ (E i)) (hB : ∀ i, Differentiable ℝ (B i))
    (h3 : ∀ i x, fieldCurl E i x = -dTime (B i) x)
    (h4 : ∀ i x, fieldCurl B i x = κ * J i x + ε * κ * dTime (E i) x) (x : SpaceTime) :
    dTime (energyDensity ε κ E B) x + fieldDiv (fun i y => κ⁻¹ * fieldCross E B i y) x
      = -(E 0 x * J 0 x + E 1 x * J 1 x + E 2 x * J 2 x) := by
  have a0 := h3 0 x
  have a1 := h3 1 x
  have a2 := h3 2 x
  have b : ∀ i, κ⁻¹ * fieldCurl B i x = J i x + ε * dTime (E i) x := by
    intro i; rw [h4 i x]; field_simp
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, dSpace, dTime] at a0 a1 a2 b0 b1 b2
  simp only [energyDensity_def, fieldDiv_def, fieldCross_zero, fieldCross_one, fieldCross_two,
    dSpace, dTime]
  field_product
  linear_combination (κ⁻¹ * B 0 x) * a0 + (κ⁻¹ * B 1 x) * a1 + (κ⁻¹ * B 2 x) * a2
    - E 0 x * b0 - E 1 x * b1 - E 2 x * b2

/-- II.07.P01 and section 3 of chapter 4, the bound used for uniqueness: `|E × B| / κ ≤ c (ε_s
|E|² / 2 + |B|² / (2κ))` for `ε_s κ c² = 1`. The uniqueness argument itself is not covered. -/
theorem flux_le_speed_mul_energy (ε κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c) (h : ε * κ * c ^ 2 = 1)
    (E B : Fin 3 → ℝ) :
    Real.sqrt ((E ⨯₃ B) ⬝ᵥ (E ⨯₃ B)) / κ
      ≤ c * (ε / 2 * (E ⬝ᵥ E) + (B ⬝ᵥ B) / (2 * κ)) := by
  have hEE : 0 ≤ E ⬝ᵥ E := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hBB : 0 ≤ B ⬝ᵥ B := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hcross : (E ⨯₃ B) ⬝ᵥ (E ⨯₃ B) ≤ (E ⬝ᵥ E) * (B ⬝ᵥ B) := by
    rw [cross_dot_cross, dotProduct_comm B E]
    nlinarith [mul_self_nonneg (E ⬝ᵥ B)]
  set e := Real.sqrt (E ⬝ᵥ E) with he
  set b := Real.sqrt (B ⬝ᵥ B) with hb
  have he2 : e ^ 2 = E ⬝ᵥ E := Real.sq_sqrt hEE
  have hb2 : b ^ 2 = B ⬝ᵥ B := Real.sq_sqrt hBB
  have h1 : Real.sqrt ((E ⨯₃ B) ⬝ᵥ (E ⨯₃ B)) ≤ e * b := by
    rw [he, hb, ← Real.sqrt_mul hEE]
    exact Real.sqrt_le_sqrt hcross
  have hε : ε = 1 / (κ * c ^ 2) := by field_simp; linarith
  rw [← he2, ← hb2, hε, div_le_iff₀ hκ]
  have h2 : e * b ≤ c * (1 / (κ * c ^ 2) / 2 * e ^ 2 + b ^ 2 / (2 * κ)) * κ := by
    have e3 : c * (1 / (κ * c ^ 2) / 2 * e ^ 2 + b ^ 2 / (2 * κ)) * κ - e * b
        = (e - c * b) ^ 2 / (2 * c) := by
      field_simp; ring
    have : 0 ≤ (e - c * b) ^ 2 / (2 * c) := by positivity
    linarith
  linarith

/-- II.07.T03: the stress `T_ij = ε_s E_i E_j + B_i B_j / κ - δ_ij u`. -/
noncomputable def fieldStress (ε κ : ℝ) (E B : Fin 3 → SpaceTime → ℝ) (i j : Fin 3) :
    SpaceTime → ℝ :=
  fun x => ε * (E i x * E j x) + κ⁻¹ * (B i x * B j x)
    - (if i = j then (1 : ℝ) else 0) * energyDensity ε κ E B x

/-- II.07.T03: the stress as a function. -/
theorem fieldStress_def (ε κ : ℝ) (E B : Fin 3 → SpaceTime → ℝ) (i j : Fin 3) :
    fieldStress ε κ E B i j = fun x => ε * (E i x * E j x) + κ⁻¹ * (B i x * B j x)
      - (if i = j then (1 : ℝ) else 0) * energyDensity ε κ E B x := rfl

set_option maxHeartbeats 1600000 in
/-- II.07.T03, the composition with the equations and the product rules, for differentiable fields
that satisfy the four equations of II.06.C01 with `M = 0`: `∂ₜ g_i - ∂_j T_ij = -(ρ E + C × B)_i`
with `g = ε_s E × B`. -/
theorem momentum_balance_fields (ε κ : ℝ) (hκ : κ ≠ 0) (E B C : Fin 3 → SpaceTime → ℝ)
    (ρ : SpaceTime → ℝ)
    (hE : ∀ i, Differentiable ℝ (E i)) (hB : ∀ i, Differentiable ℝ (B i))
    (h1 : ∀ x, ε * fieldDiv E x = ρ x) (h2 : ∀ x, fieldDiv B x = 0)
    (h3 : ∀ i x, fieldCurl E i x = -dTime (B i) x)
    (h4 : ∀ i x, fieldCurl B i x = κ * C i x + ε * κ * dTime (E i) x)
    (i : Fin 3) (x : SpaceTime) :
    dTime (fun y => ε * fieldCross E B i y) x
        - (dSpace 0 (fieldStress ε κ E B i 0) x + dSpace 1 (fieldStress ε κ E B i 1) x
          + dSpace 2 (fieldStress ε κ E B i 2) x)
      = -(ρ x * E i x + fieldCross C B i x) := by
  have a0 := h3 0 x
  have a1 := h3 1 x
  have a2 := h3 2 x
  have b : ∀ i, κ⁻¹ * fieldCurl B i x = C i x + ε * dTime (E i) x := by
    intro i; rw [h4 i x]; field_simp
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have m1 := h1 x
  have m2 := h2 x
  simp only [fieldCurl_zero, fieldCurl_one, fieldCurl_two, fieldDiv_def, dSpace, dTime]
    at a0 a1 a2 b0 b1 b2 m1 m2
  fin_cases i <;>
    simp only [fieldStress_def, energyDensity_def, fieldCross_zero, fieldCross_one,
      fieldCross_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dSpace, dTime] <;>
    field_product <;>
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, Fin.reduceEq, ↓reduceIte, one_mul,
      zero_mul, sub_zero]
  · linear_combination (-(κ⁻¹ * B 0 x)) * m2 - E 0 x * m1 - B 2 x * b1 + B 1 x * b2
      + ε * E 1 x * a2 - ε * E 2 x * a1
  · linear_combination (-(κ⁻¹ * B 1 x)) * m2 - E 1 x * m1 - B 0 x * b2 + B 2 x * b0
      + ε * E 2 x * a0 - ε * E 0 x * a2
  · linear_combination (-(κ⁻¹ * B 2 x)) * m2 - E 2 x * m1 - B 1 x * b0 + B 0 x * b1
      + ε * E 0 x * a1 - ε * E 1 x * a0

end Fields

section Histories

/-- II.07.T01: the point of time and space reached by a history at the time `s`. -/
def historyPoint (r : ℝ → Fin 3 → ℝ) (s : ℝ) : SpaceTime := Fin.cons s (r s)

/-- II.07.T01: a linear function on time and space is the sum of its values on the four
directions. -/
theorem linear_apply_eq_sum (L : SpaceTime →L[ℝ] ℝ) (w : SpaceTime) :
    L w = ∑ μ, w μ * L (Pi.single μ 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have : (Pi.single μ (w μ) : SpaceTime) = w μ • Pi.single μ (1 : ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]

/-- II.07.T01, the differentiation along the history: the rate of `f(r(t), t)` is `∂ₜf + ṙ_j ∂_j
f`. -/
theorem rate_along_history (f : SpaceTime → ℝ) (r : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (historyPoint r t)) (hr : HasDerivAt r v t) :
    HasDerivAt (fun s => f (historyPoint r s))
      (dTime f (historyPoint r t) + ∑ j, v j * dSpace j f (historyPoint r t)) t := by
  have hc : HasDerivAt (historyPoint r) (Fin.cons 1 v : SpaceTime) t := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hasDerivAt_id t
    · exact hasDerivAt_pi.mp hr j
  have h := hf.hasFDerivAt.comp_hasDerivAt t hc
  have e : fderiv ℝ f (historyPoint r t) (Fin.cons 1 v : SpaceTime)
      = dTime f (historyPoint r t) + ∑ j, v j * dSpace j f (historyPoint r t) := by
    rw [linear_apply_eq_sum, Fin.sum_univ_succ]
    simp [pd]
  rw [e] at h
  exact h

/-- II.07.T01: for the coupling `L_int = q (A_s · ṙ - Φ)` the rate of `∂L_int/∂ṙ_i = q A_{s,i}`
along the history is `q (∂ₜA_{s,i} + ṙ_j ∂_j A_{s,i})`, and `∂L_int/∂r_i` minus this rate is `q (E
+ ṙ × B)_i` with `E = -∇Φ - ∂ₜA_s`, `B = ∇ × A_s`. -/
theorem force_law_along_history (q : ℝ) (A : Fin 3 → SpaceTime → ℝ) (Φ : SpaceTime → ℝ)
    (r : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (hA : ∀ i, DifferentiableAt ℝ (A i) (historyPoint r t)) (hr : HasDerivAt r v t)
    (i : Fin 3) :
    HasDerivAt (fun s => q * A i (historyPoint r s))
        (q * (dTime (A i) (historyPoint r t) + ∑ j, v j * dSpace j (A i) (historyPoint r t))) t ∧
      q * (∑ j, v j * dSpace i (A j) (historyPoint r t) - dSpace i Φ (historyPoint r t))
          - q * (dTime (A i) (historyPoint r t) + ∑ j, v j * dSpace j (A i) (historyPoint r t))
        = q * ((-dSpace i Φ (historyPoint r t) - dTime (A i) (historyPoint r t))
            + (v ⨯₃ fun k => fieldCurl A k (historyPoint r t)) i) := by
  refine ⟨(rate_along_history (A i) r v t (hA i) hr).const_mul q, ?_⟩
  fin_cases i <;>
    simp [cross_apply, fieldCurl_zero, fieldCurl_one, fieldCurl_two, Fin.sum_univ_three] <;>
    ring

end Histories

section PhaseSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- II.05.T05, for `n` degrees of freedom and `H` of class `C²` on the space of states: the vector
field `(∂_p H, -∂_q H)` has divergence zero. -/
theorem hamiltonian_flow_divergence_free (H : (n ⊕ n → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (x : n ⊕ n → ℝ) :
    ∑ i, (pd (Sum.inl i) (pd (Sum.inr i) H) x
      + pd (Sum.inr i) (fun y => -pd (Sum.inl i) H y) x) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pd_neg, pd_comm (Sum.inl i) (Sum.inr i) hH]
  ring

end PhaseSpace

end FieldsPiece

section MechanicsPiece

open Matrix Filter Topology
open AbstractPhysics.Unification.FurtherStatements

section Mechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.05.T01, in any number of dimensions and for a general force field `G = ∇V`: a pair of
histories satisfies `q̇ = p / m`, `ṗ = -∇V(q)` exactly when `p = m q̇` and `m q̈ = -∇V(q)`. -/
theorem canonical_iff_newton (m : ℝ) (hm : m ≠ 0) (G : E → E) (q p : ℝ → E) :
    (∀ t, HasDerivAt q ((1 / m) • p t) t ∧ HasDerivAt p (-(G (q t))) t) ↔
      (∀ t, DifferentiableAt ℝ q t) ∧ (∀ t, p t = m • deriv q t) ∧
        ∀ t, HasDerivAt (fun s => m • deriv q s) (-(G (q t))) t := by
  constructor
  · intro h
    have hd : ∀ t, deriv q t = (1 / m) • p t := fun t => (h t).1.deriv
    have hp : ∀ t, p t = m • deriv q t := fun t => by
      rw [hd, smul_smul, mul_one_div_cancel hm, one_smul]
    refine ⟨fun t => (h t).1.differentiableAt, hp, fun t => ?_⟩
    have e : (fun s => m • deriv q s) = p := funext fun s => (hp s).symm
    rw [e]; exact (h t).2
  · rintro ⟨hd, hp, hN⟩ t
    have e : p = fun s => m • deriv q s := funext hp
    refine ⟨?_, by rw [e]; exact hN t⟩
    have h := (hd t).hasDerivAt
    rw [hp t, smul_smul, one_div_mul_cancel hm, one_smul]; exact h

/-- II.05.T01: the derivative of `|p|² / 2m` in `p` is `p / m`. -/
theorem kinetic_energy_gradient [CompleteSpace E] (m : ℝ) (p : E) :
    HasGradientAt (fun p : E => ‖p‖ ^ 2 / (2 * m)) ((1 / m) • p) p := by
  have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul (1 / (2 * m))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext x; ring
  · ext y
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul]
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
      simp

/-- II.05.T01, the chain rule along a solution, for `n` degrees of freedom: for `f(q, p, t)` with
partial gradients `f_q`, `f_p` and derivative `f_t` in time, along `q̇ = ∂_p H`, `ṗ = -∂_q H` the
rate of `f` is `∂ₜf + {f, H}`, the bracket being `f_q · H_p - f_p · H_q`. -/
theorem rate_along_solution (f : E × E × ℝ → ℝ) (fq fp : E) (ft : ℝ) (q p : ℝ → E)
    (Hq Hp : E) (t : ℝ)
    (hf : HasFDerivAt f ((innerSL ℝ fq).coprod ((innerSL ℝ fp).coprod
      (ft • ContinuousLinearMap.id ℝ ℝ))) (q t, p t, t))
    (hq : HasDerivAt q Hp t) (hp : HasDerivAt p (-Hq) t) :
    HasDerivAt (fun s => f (q s, p s, s)) (ft + (inner ℝ fq Hp - inner ℝ fp Hq)) t := by
  have hc : HasDerivAt (fun s => (q s, p s, s)) (Hp, -Hq, (1 : ℝ)) t :=
    hq.prodMk (hp.prodMk (hasDerivAt_id t))
  have h := hf.comp_hasDerivAt t hc
  have e : ft + (inner ℝ fq Hp - inner ℝ fp Hq)
      = ((innerSL ℝ fq).coprod ((innerSL ℝ fp).coprod (ft • ContinuousLinearMap.id ℝ ℝ)))
          (Hp, -Hq, (1 : ℝ)) := by
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_neg_right, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    ring
  rw [e]
  exact h

/-- II.05.T04 (1), for `n` degrees of freedom: when a solution passes through every point, an
observable `F(q, p)` is constant along every solution exactly when `{F, H} = 0` everywhere. -/
theorem conserved_iff_bracket_zero (F : E × E → ℝ) (Fq Fp Hq Hp : E × E → E)
    (hF : ∀ z, HasFDerivAt F ((innerSL ℝ (Fq z)).coprod (innerSL ℝ (Fp z))) z)
    (hsol : ∀ z : E × E, ∃ q p : ℝ → E, (q 0, p 0) = z ∧
      ∀ t, HasDerivAt q (Hp (q t, p t)) t ∧ HasDerivAt p (-(Hq (q t, p t))) t) :
    (∀ q p : ℝ → E,
        (∀ t, HasDerivAt q (Hp (q t, p t)) t ∧ HasDerivAt p (-(Hq (q t, p t))) t) →
        ∀ t s, F (q t, p t) = F (q s, p s)) ↔
      ∀ z, inner ℝ (Fq z) (Hp z) - inner ℝ (Fp z) (Hq z) = 0 := by
  have rate : ∀ q p : ℝ → E,
      (∀ t, HasDerivAt q (Hp (q t, p t)) t ∧ HasDerivAt p (-(Hq (q t, p t))) t) →
      ∀ t, HasDerivAt (fun s => F (q s, p s))
        (inner ℝ (Fq (q t, p t)) (Hp (q t, p t)) - inner ℝ (Fp (q t, p t)) (Hq (q t, p t))) t := by
    intro q p h t
    have hc : HasDerivAt (fun s => (q s, p s)) (Hp (q t, p t), -(Hq (q t, p t))) t :=
      (h t).1.prodMk (h t).2
    have h1 := (hF (q t, p t)).comp_hasDerivAt t hc
    have e : inner ℝ (Fq (q t, p t)) (Hp (q t, p t)) - inner ℝ (Fp (q t, p t)) (Hq (q t, p t))
        = ((innerSL ℝ (Fq (q t, p t))).coprod (innerSL ℝ (Fp (q t, p t))))
            (Hp (q t, p t), -(Hq (q t, p t))) := by
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_neg_right]
      ring
    rw [e]
    exact h1
  constructor
  · intro hconst z
    obtain ⟨q, p, h0, hs⟩ := hsol z
    have h1 := rate q p hs 0
    have h2 : HasDerivAt (fun s => F (q s, p s)) 0 0 := by
      have : (fun s => F (q s, p s)) = fun _ => F (q 0, p 0) := funext fun s => hconst q p hs s 0
      rw [this]; exact hasDerivAt_const _ _
    rw [h0] at h1
    exact h1.unique h2
  · intro hz q p hs t s
    have hd : ∀ u, HasDerivAt (fun s => F (q s, p s)) 0 u := fun u => by
      have := rate q p hs u
      rwa [hz] at this
    exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s

/-- II.05.T02, the integral form: for a continuous acceleration the work `∫ (m a) · v dt` is the
change of the kinetic energy. -/
theorem work_energy_integral (m : ℝ) (v a : ℝ → E) (t₀ t₁ : ℝ)
    (hv : ∀ t, HasDerivAt v (a t) t) (ha : Continuous a) :
    ∫ t in t₀..t₁, inner ℝ (m • a t) (v t) = m / 2 * ‖v t₁‖ ^ 2 - m / 2 * ‖v t₀‖ ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => kinetic_energy_rate m v (a t) t (hv t)) ?_
  exact ((ha.const_smul m).inner hvc).intervalIntegrable _ _

variable [CompleteSpace E]

/-- II.05.T03, the Newtonian form: along a solution of `m q̈ = -∇V(q)` the rate of `T + V` is zero
and `T + V` is constant. -/
theorem newtonian_energy_constant (m : ℝ) (V : E → ℝ) (gV : E → E) (q v a : ℝ → E)
    (hV : ∀ x, HasGradientAt V (gV x) x)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hN : ∀ t, m • a t = -(gV (q t))) :
    (∀ t, HasDerivAt (fun s => m / 2 * ‖v s‖ ^ 2 + V (q s)) 0 t) ∧
      ∀ t s, m / 2 * ‖v t‖ ^ 2 + V (q t) = m / 2 * ‖v s‖ ^ 2 + V (q s) := by
  have hd : ∀ t, HasDerivAt (fun s => m / 2 * ‖v s‖ ^ 2 + V (q s)) 0 t := by
    intro t
    have h1 := kinetic_energy_rate m v (a t) t (hv t)
    have h2 : HasDerivAt (fun s => V (q s)) (inner ℝ (gV (q t)) (v t)) t := by
      have h := (hV (q t)).hasFDerivAt.comp_hasDerivAt t (hq t)
      rw [InnerProductSpace.toDual_apply_apply] at h
      exact h
    have h := h1.add h2
    convert h using 1
    rw [hN t, inner_neg_left]; ring
  exact ⟨hd, fun t s =>
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s⟩

/-- II.05.T03, the work is independent of the history: for a force `-∇V` the work along a history
from `q(t₀)` to `q(t₁)` is `V(q(t₀)) - V(q(t₁))`. -/
theorem conservative_work (V : E → ℝ) (gV : E → E) (q v : ℝ → E) (t₀ t₁ : ℝ)
    (hV : ∀ x, HasGradientAt V (gV x) x) (hgV : Continuous gV)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : Continuous v) :
    ∫ t in t₀..t₁, inner ℝ (-(gV (q t))) (v t) = V (q t₀) - V (q t₁) := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have h2 : ∀ t, HasDerivAt (fun s => -V (q s)) (inner ℝ (-(gV (q t))) (v t)) t := by
    intro t
    have h := (hV (q t)).hasFDerivAt.comp_hasDerivAt t (hq t)
    rw [InnerProductSpace.toDual_apply_apply] at h
    have h' := h.neg
    rw [← inner_neg_left] at h'
    exact h'
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
    ((((hgV.comp hqc).neg).inner hv).intervalIntegrable t₀ t₁)
  rw [this]; ring

/-- II.05.X01, the rate of `T + V`: for `m q̈ = -∇V(q) - γ q̇` it is `-γ |q̇|²`. -/
theorem damped_total_energy_rate (m γ : ℝ) (V : E → ℝ) (gV : E → E) (q v : ℝ → E) (a : E)
    (t : ℝ) (hV : HasGradientAt V (gV (q t)) (q t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hN : m • a = -(gV (q t)) - γ • v t) :
    HasDerivAt (fun s => m / 2 * ‖v s‖ ^ 2 + V (q s)) (-(γ * ‖v t‖ ^ 2)) t := by
  have h1 := damped_energy_rate m γ v a (-(gV (q t))) t hv hN
  have h2 : HasDerivAt (fun s => V (q s)) (inner ℝ (gV (q t)) (v t)) t := by
    have h := hV.hasFDerivAt.comp_hasDerivAt t hq
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have h := h1.add h2
  convert h using 1
  rw [inner_neg_left]; ring

/-- II.05.X01, the work along a closed history: for the force `-∇V - γ q̇` with `γ > 0`, the work
along a closed history whose rate is not zero throughout is negative, hence not zero. -/
theorem damped_work_closed_history (γ : ℝ) (hγ : 0 < γ) (V : E → ℝ) (gV : E → E)
    (q v : ℝ → E) (t₀ t₁ : ℝ) (h01 : t₀ < t₁)
    (hV : ∀ x, HasGradientAt V (gV x) x) (hgV : Continuous gV)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : Continuous v)
    (hclosed : q t₀ = q t₁) (hmove : ∃ s ∈ Set.Icc t₀ t₁, v s ≠ 0) :
    ∫ t in t₀..t₁, inner ℝ (-(gV (q t)) - γ • v t) (v t) < 0 := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have hi1 : IntervalIntegrable (fun t => inner ℝ (-(gV (q t))) (v t)) MeasureTheory.volume t₀ t₁ :=
    (((hgV.comp hqc).neg).inner hv).intervalIntegrable _ _
  have hc2 : Continuous fun t => γ * ‖v t‖ ^ 2 := by fun_prop
  have hi2 : IntervalIntegrable (fun t => γ * ‖v t‖ ^ 2) MeasureTheory.volume t₀ t₁ :=
    hc2.intervalIntegrable _ _
  have e : (fun t => inner ℝ (-(gV (q t)) - γ • v t) (v t))
      = fun t => inner ℝ (-(gV (q t))) (v t) - γ * ‖v t‖ ^ 2 := by
    funext t
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  rw [e, intervalIntegral.integral_sub hi1 hi2,
    conservative_work V gV q v t₀ t₁ hV hgV hq hv, hclosed, sub_self, zero_sub, neg_lt_zero]
  obtain ⟨s, hs, hvs⟩ := hmove
  refine intervalIntegral.integral_pos h01 hc2.continuousOn (fun x _ => by positivity)
    ⟨s, hs, by have := norm_pos_iff.mpr hvs; positivity⟩

omit [CompleteSpace E] in
/-- II.05.T04 (3), the derivative of the invariance: if `V` is unchanged by a common translation
of all places, the forces `-∇_a V` sum to zero. -/
theorem translation_invariant_forces_sum_zero {ι : Type*} [Fintype ι]
    (V : (ι → E) → ℝ) (V' : (ι → E) →L[ℝ] ℝ) (x : ι → E) (F : ι → E)
    (hV : HasFDerivAt V V' x) (hinv : ∀ (c : E) (y : ι → E), V (fun a => y a + c) = V y)
    (hF : ∀ w : ι → E, V' w = -∑ a, inner ℝ (F a) (w a)) :
    ∑ a, F a = 0 := by
  have key : ∀ c : E, V' (fun _ => c) = 0 := by
    intro c
    have hline : HasDerivAt (fun s : ℝ => (fun a => x a + s • c : ι → E)) (fun _ => c) 0 := by
      rw [hasDerivAt_pi]
      intro a
      have := ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (x a)
      simpa using this
    have hx0 : (fun a => x a + (0 : ℝ) • c) = x := by funext a; simp
    have hV' : HasFDerivAt V V' (fun a => x a + (0 : ℝ) • c) := by rw [hx0]; exact hV
    have h1 := hV'.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun s : ℝ => V (fun a => x a + s • c)) 0 0 := by
      have : (fun s : ℝ => V (fun a => x a + s • c)) = fun _ => V x :=
        funext fun s => hinv (s • c) x
      rw [this]; exact hasDerivAt_const _ _
    exact h1.unique h2
  have h := key (∑ a, F a)
  rw [hF, neg_eq_zero, ← sum_inner, inner_self_eq_zero] at h
  exact h

omit [CompleteSpace E] in
/-- II.05.T04 (3): for a potential unchanged by common translations, with an external force added
on each body, the rate of the total momentum is the sum of the external forces; it is zero without
them. -/
theorem total_momentum_rate {ι : Type*} [Fintype ι]
    (V : (ι → E) → ℝ) (V' : (ι → E) →L[ℝ] ℝ) (x : ι → E) (F Fext : ι → E)
    (p : ι → ℝ → E) (t : ℝ)
    (hV : HasFDerivAt V V' x) (hinv : ∀ (c : E) (y : ι → E), V (fun a => y a + c) = V y)
    (hF : ∀ w : ι → E, V' w = -∑ a, inner ℝ (F a) (w a))
    (hp : ∀ a, HasDerivAt (p a) (F a + Fext a) t) :
    HasDerivAt (fun s => ∑ a, p a s) (∑ a, Fext a) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hp a
  rw [Finset.sum_add_distrib, translation_invariant_forces_sum_zero V V' x F hV hinv hF,
    zero_add] at h
  exact h

end Mechanics

section LagrangianGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- II.04.T03: the derivative of `m |v|² / 2` in the rate `v` is `m v`, in any number of
dimensions. -/
theorem kinetic_lagrangian_gradient (m : ℝ) (v : E) :
    HasGradientAt (fun v : E => m / 2 * ‖v‖ ^ 2) (m • v) v := by
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (m / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext y
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end LagrangianGradient


end MechanicsPiece

section RatesPiece

open Matrix Filter Topology

section VectorRates

/-- II.05.T07 and II.07.T02, the differentiation in time: the rate of a dot product of two vector
functions. -/
theorem hasDerivAt_dotProduct {n : Type*} [Fintype n] (u w : ℝ → n → ℝ) (u' w' : n → ℝ) (t : ℝ)
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => u s ⬝ᵥ w s) (u' ⬝ᵥ w t + u t ⬝ᵥ w') t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ((hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hw i))
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact h

/-- II.05.T07, the differentiation in time: the rate of `I ω` for a constant matrix `I`. -/
theorem hasDerivAt_mulVec {n : Type*} [Fintype n] (I : Matrix n n ℝ) (u : ℝ → n → ℝ)
    (u' : n → ℝ) (t : ℝ) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => I *ᵥ u s) (I *ᵥ u') t := by
  rw [hasDerivAt_pi]
  intro i
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ => ((hasDerivAt_pi.mp hu j).const_mul (I i j))
  simp only [Matrix.mulVec, dotProduct]
  exact h

/-- II.05.T07, with the differentiation in time: along a solution of `L̇ = L × ω`, `L = I ω`, with
`I` constant and symmetric, the rates of `|L|²` and of `ω · I ω` are zero. -/
theorem rigid_body_constants (I : Matrix (Fin 3) (Fin 3) ℝ) (hI : Iᵀ = I)
    (ω : ℝ → Fin 3 → ℝ) (ω' : Fin 3 → ℝ) (t : ℝ) (hω : HasDerivAt ω ω' t)
    (heq : I *ᵥ ω' = (I *ᵥ ω t) ⨯₃ ω t) :
    HasDerivAt (fun s => (I *ᵥ ω s) ⬝ᵥ (I *ᵥ ω s)) 0 t ∧
      HasDerivAt (fun s => ω s ⬝ᵥ (I *ᵥ ω s)) 0 t := by
  have hL := hasDerivAt_mulVec I ω ω' t hω
  constructor
  · have h := hasDerivAt_dotProduct _ _ _ _ t hL hL
    convert h using 1
    rw [heq, dotProduct_comm, dot_self_cross]; ring
  · have h := hasDerivAt_dotProduct _ _ _ _ t hω hL
    convert h using 1
    rw [AbstractPhysics.ClassicalPhysics.Mechanics.rigid_body_energy_rate I hI, heq,
      dot_cross_self]
    ring

/-- II.07.T02, the insertion of the force: for `m r̈ = q (E + ṙ × B)` the rate of `m |ṙ|² / 2` is
`q E · ṙ`. -/
theorem charged_particle_kinetic_rate (m q : ℝ) (v : ℝ → Fin 3 → ℝ) (a E B : Fin 3 → ℝ) (t : ℝ)
    (hv : HasDerivAt v a t) (hF : m • a = q • (E + v t ⨯₃ B)) :
    HasDerivAt (fun s => m / 2 * (v s ⬝ᵥ v s)) (q * (v t ⬝ᵥ E)) t := by
  have h := (hasDerivAt_dotProduct _ _ _ _ t hv hv).const_mul (m / 2)
  convert h using 1
  rw [← AbstractPhysics.ClassicalPhysics.Electromagnetism.lorentz_power q (v t) E B, ← hF,
    dotProduct_smul, dotProduct_comm a (v t), smul_eq_mul]
  ring

end VectorRates

section Frames

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- II.05.T06: the rate of a product of two matrix functions, entry by entry. -/
theorem hasDerivAt_matrix_mul (A B : ℝ → Matrix n n ℝ) (A' B' : Matrix n n ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t) (i j : n) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((hA i k).mul (hB k j))
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

omit [DecidableEq n] in
/-- II.05.T06, the rate of `FᵀF`: for `Ḟ = X F`, `d/dt (FᵀF) = Fᵀ (Xᵀ + X) F`. -/
theorem frame_metric_rate (F : ℝ → Matrix n n ℝ) (X : Matrix n n ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) ((X * F t) i j) t) (i j : n) :
    HasDerivAt (fun s => ((F s)ᵀ * F s) i j) (((F t)ᵀ * (Xᵀ + X) * F t) i j) t := by
  have hFt : ∀ i j, HasDerivAt (fun s => (F s)ᵀ i j) ((X * F t)ᵀ i j) t := fun i j => hF j i
  have h := hasDerivAt_matrix_mul (fun s => (F s)ᵀ) F _ _ t hFt hF i j
  convert h using 2
  rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

/-- II.05.T06, lengths are kept exactly when `X` is skew: for an invertible frame, `Fᵀ (Xᵀ + X) F
= 0` exactly when `Xᵀ = -X`. -/
theorem lengths_kept_iff_skew (F X : Matrix n n ℝ) (hF : IsUnit F.det) :
    Fᵀ * (Xᵀ + X) * F = 0 ↔ Xᵀ = -X := by
  constructor
  · intro h
    have hFt : IsUnit Fᵀ.det := by rwa [det_transpose]
    have h1 : F⁻¹ᵀ * (Fᵀ * (Xᵀ + X) * F) * F⁻¹ = 0 := by rw [h]; simp
    have h2 : F⁻¹ᵀ * (Fᵀ * (Xᵀ + X) * F) * F⁻¹ = Xᵀ + X := by
      calc F⁻¹ᵀ * (Fᵀ * (Xᵀ + X) * F) * F⁻¹
          = (F⁻¹ᵀ * Fᵀ) * (Xᵀ + X) * (F * F⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Xᵀ + X := by
          rw [← transpose_mul, mul_nonsing_inv F hF, transpose_one, Matrix.one_mul,
            Matrix.mul_one]
    rw [h2] at h1
    exact eq_neg_of_add_eq_zero_left h1
  · intro h
    rw [h]; simp

omit [DecidableEq n] in
/-- II.05.T06, the second rate: for `Ḟ = W F`, `F̈ = (Ẇ + W²) F`. -/
theorem frame_second_rate (F W : ℝ → Matrix n n ℝ) (W' : Matrix n n ℝ) (t : ℝ)
    (hF : ∀ s i j, HasDerivAt (fun u => F u i j) ((W s * F s) i j) s)
    (hW : ∀ i j, HasDerivAt (fun u => W u i j) (W' i j) t) (i j : n) :
    HasDerivAt (fun s => deriv (fun u => F u i j) s) (((W' + W t * W t) * F t) i j) t := by
  have e : (fun s => deriv (fun u => F u i j) s) = fun s => (W s * F s) i j :=
    funext fun s => (hF s i j).deriv
  rw [e]
  have h := hasDerivAt_matrix_mul W F _ _ t hW (hF t) i j
  convert h using 2
  rw [Matrix.add_mul, Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- II.05.T06, the split: every square matrix is in exactly one way the sum of a skew and a
symmetric matrix. -/
theorem skew_symmetric_split (X : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (X - Xᵀ))ᵀ = -((1 / 2 : ℝ) • (X - Xᵀ)) ∧
      ((1 / 2 : ℝ) • (X + Xᵀ))ᵀ = (1 / 2 : ℝ) • (X + Xᵀ) ∧
      X = (1 / 2 : ℝ) • (X - Xᵀ) + (1 / 2 : ℝ) • (X + Xᵀ) ∧
      ∀ A S : Matrix n n ℝ, Aᵀ = -A → Sᵀ = S → X = A + S →
        A = (1 / 2 : ℝ) • (X - Xᵀ) ∧ S = (1 / 2 : ℝ) • (X + Xᵀ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
      smul_eq_mul]; ring
  · intro A S hA hS hX
    have hXt : Xᵀ = -A + S := by rw [hX, transpose_add, hA, hS]
    constructor
    · rw [hXt, hX]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    · rw [hXt, hX]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring

/-- II.05.T06, the double eigenvalue: for `W v = ω × v`, `W² v = -|ω|² v` on the vectors
perpendicular to `ω`. -/
theorem turning_square_on_perpendicular (ω v : Fin 3 → ℝ) (h : ω ⬝ᵥ v = 0) :
    ω ⨯₃ (ω ⨯₃ v) = (-(ω ⬝ᵥ ω)) • v := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination ω 0 * h
  · linear_combination ω 1 * h
  · linear_combination ω 2 * h

end Frames

section CanonicalPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]

/-- II.05.T01, for `n` pairs of canonical coordinates: `D_H q_j = ∂_{p_j} H` and `D_H p_j =
-∂_{q_j} H`, with the bracket summed over the pairs. -/
theorem canonical_equations_pairs (Dq Dp : ι → A →+ A) (q p : ι → A) (H : A)
    (hqq : ∀ i j, Dq i (q j) = if i = j then 1 else 0) (hpq : ∀ i j, Dp i (q j) = 0)
    (hqp : ∀ i j, Dq i (p j) = 0) (hpp : ∀ i j, Dp i (p j) = if i = j then 1 else 0) (j : ι) :
    ∑ i, (Dq i (q j) * Dp i H - Dp i (q j) * Dq i H) = Dp j H ∧
      ∑ i, (Dq i (p j) * Dp i H - Dp i (p j) * Dq i H) = -Dq j H := by
  constructor
  · simp [hqq, hpq]
  · simp [hqp, hpp]

omit [DecidableEq ι] in
/-- II.05.T03, for `n` pairs of canonical coordinates: `D_H H = 0`. -/
theorem energy_conserved_pairs (Dq Dp : ι → A →+ A) (H : A) :
    ∑ i, (Dq i H * Dp i H - Dp i H * Dq i H) = 0 :=
  Finset.sum_eq_zero fun i _ => by ring

omit [DecidableEq ι] in
/-- II.05.T05, for `n` pairs of commuting derivations: the divergence of `(∂_p H, -∂_q H)` is
zero. -/
theorem hamiltonian_divergence_free_pairs (Dq Dp : ι → A →+ A)
    (hc : ∀ i a, Dp i (Dq i a) = Dq i (Dp i a)) (H : A) :
    ∑ i, (Dq i (Dp i H) + Dp i (-Dq i H)) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [map_neg, hc]; ring

omit [DecidableEq ι] in
/-- II.04.T05, for several degrees of freedom, with the chain rule as a hypothesis: the `j`-th
component of the gradient of `∂ₜs + H` vanishes exactly when `p_j = ∂_j s` is carried by the flow.
-/
theorem hamilton_jacobi_iff_pairs (Dt : A →+ A) (Dx : ι → A →+ A)
    (hc : ∀ i a, Dx i (Dt a) = Dt (Dx i a)) (s Hs : A) (Hq Hp : ι → A) (j : ι)
    (hchain : Dx j Hs = Hq j + ∑ i, Hp i * Dx j (Dx i s)) :
    Dx j (Dt s + Hs) = 0 ↔ -Hq j = Dt (Dx j s) + ∑ i, Dx j (Dx i s) * Hp i := by
  have e : ∑ i, Hp i * Dx j (Dx i s) = ∑ i, Dx j (Dx i s) * Hp i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [map_add, hc, hchain, e]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

end CanonicalPairs

end RatesPiece

section StatisticsPiece

open Matrix Filter Topology
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics
open AbstractPhysics.ClassicalPhysics.Thermodynamics

section Statistics

/-- II.08.C02 (3), uniqueness for two levels: every solution of `ṗ = a (1 - p) - b p` is `π + (p₀
- π) e^{-(a+b)t}` with `π = a / (a + b)`. -/
theorem two_level_solution_unique (a b : ℝ) (hab : a + b ≠ 0) (p : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (a * (1 - p t) - b * p t) t) (t : ℝ) :
    p t = a / (a + b) + (p 0 - a / (a + b)) * Real.exp (-((a + b) * t)) := by
  have hg : ∀ s, HasDerivAt (fun u => (p u - a / (a + b)) * Real.exp ((a + b) * u)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => Real.exp ((a + b) * u)) (Real.exp ((a + b) * s) * (a + b)) s := by
      have h := ((hasDerivAt_id s).const_mul (a + b)).exp
      simpa using h
    have h := ((hp s).sub_const (a / (a + b))).mul h1
    convert h using 1
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hc
  have he : Real.exp ((a + b) * t) * Real.exp (-((a + b) * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have : p t - a / (a + b) = (p 0 - a / (a + b)) * Real.exp (-((a + b) * t)) := by
    rw [← hc, mul_assoc, he, mul_one]
  linarith

/-- II.08.C02 (1): under detailed balance at `β` the Gibbs weights are stationary; each bracket
vanishes. -/
theorem gibbs_weights_stationary {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E : ι → ℝ) (β Z : ℝ)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) (i : ι) :
    ∑ j, (W i j * (Real.exp (-β * E j) / Z) - W j i * (Real.exp (-β * E i) / Z)) = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rw [← mul_div_assoc, ← mul_div_assoc, hdb i j, sub_self]

/-- II.08.C02 (2), the displayed form of the sum: under detailed balance `Ṡ - β Q̇` is `½ Σ (W_ij
p_j - W_ji p_i) ln (W_ij p_j / (W_ji p_i))`. -/
theorem entropy_production_displayed_form {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E p : ι → ℝ)
    (β : ℝ) (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) :
    ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i)
      = (1 / 2) * ∑ i, ∑ j, (W i j * p j - W j i * p i)
          * Real.log (W i j * p j / (W j i * p i)) := by
  rw [antisymmetric_sum_half (fun i j => W i j * p j - W j i * p i) (fun i j => by ring)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (mul_pos (hW i j) (hp j)).ne' (mul_pos (hW j i) (hp i)).ne',
    Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne']
  have := hdb i j
  congr 1
  linarith

/-- II.08.C02, the remark on the relative entropy, and chapter 7b, the identity for the entropy of
a finite reservoir: for weights with rates `d_i` of sum zero and `π` the Gibbs weights at `β`, the
rate of `Σ p_i ln (p_i / π_i)` is `-(Ṡ - β Σ d_i E_i)`, with `Ṡ = -Σ d_i ln p_i`. -/
theorem relative_entropy_rate {ι : Type*} [Fintype ι] (p : ι → ℝ → ℝ) (d E : ι → ℝ)
    (β lnZ : ℝ) (pi : ι → ℝ) (hpi : ∀ i, 0 < pi i)
    (hG : ∀ i, Real.log (pi i) = -β * E i - lnZ) (t : ℝ) (hp : ∀ i, 0 < p i t)
    (hd : ∀ i, HasDerivAt (p i) (d i) t) (h0 : ∑ i, d i = 0) :
    HasDerivAt (fun s => ∑ i, p i s * Real.log (p i s / pi i))
      (-((-∑ i, d i * Real.log (p i t)) - β * ∑ i, d i * E i)) t := by
  have h : ∀ i, HasDerivAt (fun s => p i s * Real.log (p i s / pi i))
      (d i * Real.log (p i t) + d i + d i * (β * E i + lnZ)) t := by
    intro i
    have h1 : HasDerivAt (fun s => p i s / pi i) (d i / pi i) t := (hd i).div_const _
    have h2 := (hd i).mul (h1.log (div_pos (hp i) (hpi i)).ne')
    convert h2 using 1
    rw [Real.log_div (hp i).ne' (hpi i).ne', hG i]
    have := (hp i).ne'
    have := (hpi i).ne'
    field_simp
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i
  convert hs using 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0]
  have e : ∑ i, d i * (β * E i + lnZ) = β * ∑ i, d i * E i + lnZ * ∑ i, d i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h0]; ring

/-- II.08.C06: the rate of `Σ f ln f` is `Σ C ln f`, when the rates `C` have sum zero. -/
theorem h_functional_rate {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (C : ι → ℝ) (t : ℝ)
    (hf : ∀ a, 0 < f a t) (hd : ∀ a, HasDerivAt (f a) (C a) t) (h0 : ∑ a, C a = 0) :
    HasDerivAt (fun s => ∑ a, f a s * Real.log (f a s)) (∑ a, C a * Real.log (f a t)) t := by
  have h := (entropy_rate f C t hf hd h0).neg
  have e : (-fun s => -∑ i, f i s * Real.log (f i s))
      = fun s => ∑ a, f a s * Real.log (f a s) := by funext s; simp
  rw [e, neg_neg] at h
  exact h

/-- II.08.C01 and II.08.X01, uniqueness of the maximizer among weights that may vanish:
non-negative weights with the mean of the Gibbs weights and the same entropy are the Gibbs
weights. -/
theorem gibbs_maximizer_unique_with_zeros {ι : Type*} [Fintype ι] (p q E : ι → ℝ) (β lnZ : ℝ)
    (hp : ∀ i, 0 < p i) (hG : ∀ i, Real.log (p i) = -β * E i - lnZ) (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hE : ∑ i, q i * E i = ∑ i, p i * E i)
    (hS : shannon q = shannon p) : q = p := by
  have hterm : ∀ i, 0 ≤ -Real.negMulLog (q i) - q i * Real.log (p i) - q i + p i := by
    intro i
    rcases (hq i).eq_or_lt with h | h
    · rw [← h]; simp [(hp i).le]
    · have hl := Real.log_le_sub_one_of_pos (div_pos (hp i) h)
      rw [Real.log_div (hp i).ne' h.ne'] at hl
      have : q i * (Real.log (p i) - Real.log (q i)) ≤ q i * (p i / q i - 1) :=
        mul_le_mul_of_nonneg_left hl h.le
      have e : q i * (p i / q i - 1) = p i - q i := by field_simp
      rw [Real.negMulLog]; nlinarith
  have hcross : ∀ w : ι → ℝ, ∑ i, w i * Real.log (p i) = -β * (∑ i, w i * E i) - lnZ * ∑ i, w i := by
    intro w
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hG]; ring
  have hSp : shannon p = -∑ i, p i * Real.log (p i) := by
    simp only [shannon, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  have hsum : ∑ i, (-Real.negMulLog (q i) - q i * Real.log (p i) - q i + p i) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, hcross q, hq1, hp1]
    have : ∑ i, Real.negMulLog (q i) = shannon q := rfl
    rw [this, hS, hSp, hcross p, hp1, hE]; ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hsum
  funext i
  have hi := hzero i (Finset.mem_univ i)
  rcases (hq i).eq_or_lt with h | h
  · rw [← h] at hi; simp at hi; exact absurd hi (hp i).ne'
  · by_contra hne
    have hx : p i / q i ≠ 1 := fun h1 => hne (by field_simp at h1; linarith)
    have hl := Real.log_lt_sub_one_of_pos (div_pos (hp i) h) hx
    rw [Real.log_div (hp i).ne' h.ne'] at hl
    have : q i * (Real.log (p i) - Real.log (q i)) < q i * (p i / q i - 1) :=
      mul_lt_mul_of_pos_left hl h
    have e : q i * (p i / q i - 1) = p i - q i := by field_simp
    rw [Real.negMulLog] at hi; nlinarith

end Statistics

section MeanEnergy

variable {ι : Type*}

/-- II.08.C01, the existence of `β`: for `β > 0` the mean energy of the Gibbs weights is at most
any level plus `n / β`, with `n` the number of levels. -/
theorem mean_energy_le_level_add (s : Finset ι) (E : ι → ℝ) (i : ι) (hi : i ∈ s) (β : ℝ)
    (hβ : 0 < β) :
    levelMoment s E 1 β / levelMoment s E 0 β ≤ E i + (s.card : ℝ) / β := by
  have hZ : 0 < levelMoment s E 0 β := (finite_levels_assembled s ⟨i, hi⟩ E β).1
  have hZge : Real.exp (-β * E i) ≤ levelMoment s E 0 β := by
    unfold levelMoment
    have := Finset.single_le_sum (f := fun j => E j ^ 0 * Real.exp (-β * E j))
      (fun j _ => by positivity) hi
    simpa using this
  have hterm : ∀ j ∈ s, (E j - E i) * Real.exp (-β * E j) ≤ Real.exp (-β * E i) / β := by
    intro j _
    have e : Real.exp (-β * E j) = Real.exp (-β * E i) * Real.exp (-(β * (E j - E i))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, le_div_iff₀ hβ]
    have h1 : β * (E j - E i) * Real.exp (-(β * (E j - E i))) ≤ 1 := by
      have h2 := Real.add_one_le_exp (β * (E j - E i))
      have h3 : 0 < Real.exp (β * (E j - E i)) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one h3]
      linarith
    have h4 : 0 < Real.exp (-β * E i) := Real.exp_pos _
    nlinarith
  have hsum : levelMoment s E 1 β - E i * levelMoment s E 0 β
      ≤ (s.card : ℝ) * (Real.exp (-β * E i) / β) := by
    have : levelMoment s E 1 β - E i * levelMoment s E 0 β
        = ∑ j ∈ s, (E j - E i) * Real.exp (-β * E j) := by
      unfold levelMoment
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [div_le_iff₀ hZ]
  have h5 : (s.card : ℝ) * (Real.exp (-β * E i) / β) ≤ (s.card : ℝ) / β * levelMoment s E 0 β := by
    have hc : (0 : ℝ) ≤ (s.card : ℝ) / β := by positivity
    have := mul_le_mul_of_nonneg_left hZge hc
    calc (s.card : ℝ) * (Real.exp (-β * E i) / β) = (s.card : ℝ) / β * Real.exp (-β * E i) := by ring
      _ ≤ _ := this
  linarith

/-- II.08.C01, the existence of `β`: the moments for the levels `-E` at `-β` are those for `E` at
`β`, with the sign of the first changed. -/
theorem levelMoment_neg (s : Finset ι) (E : ι → ℝ) (β : ℝ) :
    levelMoment s (fun i => -E i) 1 (-β) = -levelMoment s E 1 β ∧
      levelMoment s (fun i => -E i) 0 (-β) = levelMoment s E 0 β := by
  unfold levelMoment
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show -(-β) * -E i = -β * E i by ring]; ring
  · exact Finset.sum_congr rfl fun i _ => by
      rw [show -(-β) * -E i = -β * E i by ring]; ring

/-- II.08.C01, the existence of `β`: for every `U` strictly between the least and the greatest
level there is a `β` at which the mean energy of the Gibbs weights is `U`. -/
theorem exists_beta_of_mean_energy (s : Finset ι) (E : ι → ℝ) (U : ℝ)
    (hlow : ∃ i ∈ s, E i < U) (hhigh : ∃ j ∈ s, U < E j) :
    ∃ β : ℝ, levelMoment s E 1 β / levelMoment s E 0 β = U := by
  obtain ⟨i, hi, hiU⟩ := hlow
  obtain ⟨j, hj, hjU⟩ := hhigh
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  -- a parameter at which the mean is below U
  set β₁ := (s.card : ℝ) / (U - E i) + 1 with hβ₁
  have hβ₁pos : 0 < β₁ := by have := div_pos hcard (sub_pos.mpr hiU); linarith
  have h1 : levelMoment s E 1 β₁ / levelMoment s E 0 β₁ < U := by
    have h := mean_energy_le_level_add s E i hi β₁ hβ₁pos
    have : (s.card : ℝ) / β₁ < U - E i := by
      rw [div_lt_iff₀ hβ₁pos, hβ₁]
      have hd : 0 < U - E i := sub_pos.mpr hiU
      have : (U - E i) * ((s.card : ℝ) / (U - E i) + 1) = s.card + (U - E i) := by field_simp
      linarith
    linarith
  -- a parameter at which the mean is above U
  set β₂ := (s.card : ℝ) / (E j - U) + 1 with hβ₂
  have hβ₂pos : 0 < β₂ := by have := div_pos hcard (sub_pos.mpr hjU); linarith
  have h2 : U < levelMoment s E 1 (-β₂) / levelMoment s E 0 (-β₂) := by
    have h := mean_energy_le_level_add s (fun i => -E i) j hj β₂ hβ₂pos
    obtain ⟨e1, e0⟩ := levelMoment_neg s E (-β₂)
    rw [neg_neg] at e1 e0
    rw [e1, e0, neg_div] at h
    have : (s.card : ℝ) / β₂ < E j - U := by
      rw [div_lt_iff₀ hβ₂pos, hβ₂]
      have hd : 0 < E j - U := sub_pos.mpr hjU
      have : (E j - U) * ((s.card : ℝ) / (E j - U) + 1) = s.card + (E j - U) := by field_simp
      linarith
    linarith
  have hcont : Continuous fun b => levelMoment s E 1 b / levelMoment s E 0 b :=
    continuous_iff_continuousAt.mpr fun b =>
      (finite_levels_assembled s ⟨i, hi⟩ E b).2.2.1.continuousAt
  have hmem : U ∈ Set.uIcc (levelMoment s E 1 β₁ / levelMoment s E 0 β₁)
      (levelMoment s E 1 (-β₂) / levelMoment s E 0 (-β₂)) :=
    Set.mem_uIcc_of_le h1.le h2.le
  obtain ⟨β, -, hβ⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  exact ⟨β, hβ⟩

/-- II.08.C01, last statement: for every `U` strictly between the least and the greatest level
there is exactly one `β` with mean energy `U`. -/
theorem existsUnique_beta_of_mean_energy (s : Finset ι) (E : ι → ℝ) (U : ℝ)
    (hlow : ∃ i ∈ s, E i < U) (hhigh : ∃ j ∈ s, U < E j) :
    ∃! β : ℝ, levelMoment s E 1 β / levelMoment s E 0 β = U := by
  obtain ⟨β, hβ⟩ := exists_beta_of_mean_energy s E U hlow hhigh
  obtain ⟨i, hi, hiU⟩ := hlow
  obtain ⟨j, hj, hjU⟩ := hhigh
  refine ⟨β, hβ, fun β' hβ' => ?_⟩
  exact beta_of_mean_energy s E ⟨i, hi, j, hj, by linarith⟩ β' β (hβ'.trans hβ.symm)

end MeanEnergy

end StatisticsPiece

section LowTemperaturePiece

open Matrix Filter Topology
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics
open AbstractPhysics.ClassicalPhysics.Thermodynamics

section LowTemperature

variable {ι : Type*}

/-- II.10.T03, the bound: the Gibbs weight of a level is at most `e^{-β (E_i - E₀)}` for any
level `E₀` of the set. -/
theorem excited_weight_le (s : Finset ι) (E : ι → ℝ) (i₀ : ι) (h₀ : i₀ ∈ s) (i : ι) (β : ℝ) :
    Real.exp (-β * E i) / levelMoment s E 0 β ≤ Real.exp (-(β * (E i - E i₀))) := by
  have hZ : 0 < levelMoment s E 0 β := (finite_levels_assembled s ⟨i₀, h₀⟩ E β).1
  have hZge : Real.exp (-β * E i₀) ≤ levelMoment s E 0 β := by
    unfold levelMoment
    have := Finset.single_le_sum (f := fun j => E j ^ 0 * Real.exp (-β * E j))
      (fun j _ => by positivity) h₀
    simpa using this
  rw [div_le_iff₀ hZ]
  have e : Real.exp (-β * E i) = Real.exp (-(β * (E i - E i₀))) * Real.exp (-β * E i₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hZge (Real.exp_pos _).le

/-- II.10.T03, the limit of the entropy: as `β → ∞` the entropy of the Gibbs weights tends to `ln
g₀`, with `g₀` the multiplicity of the lowest level. -/
theorem gibbs_entropy_tendsto_log_multiplicity (s : Finset ι) (E : ι → ℝ) (E₀ : ℝ)
    (hmin : ∀ i ∈ s, E₀ ≤ E i) (hg : ∃ i ∈ s, E i = E₀) :
    Tendsto (fun β : ℝ => ∑ i ∈ s, Real.negMulLog (Real.exp (-β * E i) / levelMoment s E 0 β))
      atTop (𝓝 (Real.log ((s.filter fun i => E i = E₀).card : ℝ))) := by
  classical
  set g : ℝ := ((s.filter fun i => E i = E₀).card : ℝ) with hgdef
  have hgpos : 0 < g := by
    obtain ⟨i, hi, hiE⟩ := hg
    have : 0 < (s.filter fun i => E i = E₀).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hiE⟩⟩
    rw [hgdef]
    exact_mod_cast this
  -- each reduced weight tends to one on the lowest level and to zero above it
  have hw : ∀ i ∈ s, Tendsto (fun β : ℝ => Real.exp (-(β * (E i - E₀)))) atTop
      (𝓝 (if E i = E₀ then 1 else 0)) := by
    intro i hi
    by_cases h : E i = E₀
    · simp [h]
    · simp only [h, ite_false]
      exact excited_weight_vanishes (E i - E₀)
        (sub_pos.mpr (lt_of_le_of_ne (hmin i hi) (Ne.symm h)))
  have hZ : Tendsto (fun β : ℝ => ∑ i ∈ s, Real.exp (-(β * (E i - E₀)))) atTop (𝓝 g) := by
    have h := tendsto_finsetSum s hw
    have e : ∑ i ∈ s, (if E i = E₀ then (1 : ℝ) else 0) = g := by
      rw [hgdef, Finset.sum_boole]
    rwa [e] at h
  have hratio : ∀ β : ℝ, ∀ i, Real.exp (-β * E i) / levelMoment s E 0 β
      = Real.exp (-(β * (E i - E₀))) / ∑ j ∈ s, Real.exp (-(β * (E j - E₀))) := by
    intro β i
    have e : ∀ j, Real.exp (-(β * (E j - E₀))) = Real.exp (-β * E j) * Real.exp (β * E₀) := by
      intro j; rw [← Real.exp_add]; congr 1; ring
    have hZ' : levelMoment s E 0 β = ∑ j ∈ s, Real.exp (-β * E j) := by
      unfold levelMoment; simp
    simp only [e]
    rw [← Finset.sum_mul, hZ', mul_div_mul_right _ _ (Real.exp_pos _).ne']
  have hterm : ∀ i ∈ s, Tendsto
      (fun β : ℝ => Real.negMulLog (Real.exp (-β * E i) / levelMoment s E 0 β)) atTop
      (𝓝 (Real.negMulLog ((if E i = E₀ then 1 else 0) / g))) := by
    intro i hi
    have h := (hw i hi).div hZ hgpos.ne'
    have h2 := (Real.continuous_negMulLog.tendsto _).comp h
    refine h2.congr fun β => ?_
    simp only [Function.comp, Pi.div_apply]
    rw [hratio β i]
  have hsum := tendsto_finsetSum s hterm
  have e : ∑ i ∈ s, Real.negMulLog ((if E i = E₀ then 1 else 0) / g) = Real.log g := by
    have e1 : ∀ i ∈ s, Real.negMulLog ((if E i = E₀ then (1 : ℝ) else 0) / g)
        = if E i = E₀ then Real.negMulLog (1 / g) else 0 := by
      intro i _; split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hgdef,
      Real.negMulLog, one_div, Real.log_inv]
    field_simp
  rwa [e] at hsum

end LowTemperature

section Steps

/-- II.10.C08: finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_lower_bound {α : Type*} [Finite α] (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ m : ℝ, 0 < m ∧ ∀ a, m ≤ f a := by
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨1, one_pos, fun a => (h.false a).elim⟩
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_min f
    exact ⟨f a₀, hf a₀, ha₀⟩

/-- II.10.C08, the sequence of steps with fresh reservoirs, for reservoirs with one set of
levels: if the weights of the system are positive at the start and before each step the reservoir
has positive weights and is uncorrelated with the system, the weights of the system are positive
after every step; no level is emptied. -/
theorem system_weights_stay_positive {σ ρ : Type*} [Fintype σ] [Fintype ρ] [Nonempty ρ]
    (A : ℕ → σ × ρ → σ × ρ → ℝ) (r : ℕ → ρ → ℝ) (p : ℕ → σ → ℝ)
    (hA : ∀ k i j, 0 ≤ A k i j) (hrow : ∀ k i, ∑ j, A k i j = 1)
    (hr : ∀ k x, 0 < r k x) (h0 : ∀ s, 0 < p 0 s)
    (hstep : ∀ k s, p (k + 1) s = ∑ x : ρ, ∑ j : σ × ρ, A k (s, x) j * (p k j.1 * r k j.2)) :
    ∀ k s, 0 < p k s := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro s
    obtain ⟨m, hm, hmle⟩ := exists_pos_lower_bound
      (fun j : σ × ρ => p k j.1 * r k j.2) (fun j => mul_pos (ih j.1) (hr k j.2))
    have h := lowest_level_not_reached (A k) (fun j => p k j.1 * r k j.2) m hm (hA k) (hrow k)
      hmle {s} (Finset.singleton_nonempty s)
    rw [Finset.sum_singleton] at h
    rw [hstep]
    exact h

/-- II.10.C03, linearity: the mean of the total energy on the joint levels is the sum of the
means of the two energies on the two marginal weights. -/
theorem joint_mean_energy_split {σ ρ : Type*} [Fintype σ] [Fintype ρ] (w : σ × ρ → ℝ)
    (E : σ → ℝ) (ε : ρ → ℝ) :
    ∑ j : σ × ρ, w j * (E j.1 + ε j.2)
      = ∑ s, (∑ x, w (s, x)) * E s + ∑ x, (∑ s, w (s, x)) * ε x := by
  rw [Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

/-- II.08.C04: the profile of first degree between `n_L` and `n_R` is stationary, and the current
through every link is `k (n_L - n_R) / (N + 1)`. -/
theorem linear_profile_stationary (k nL nR : ℝ) (N : ℕ) (j : ℝ) :
    let n : ℝ → ℝ := fun x => nL + (nR - nL) * x / ((N : ℝ) + 1)
    n 0 = nL ∧ n ((N : ℝ) + 1) = nR ∧ n (j + 1) - 2 * n j + n (j - 1) = 0 ∧
      k * (n j - n (j + 1)) = k * (nL - nR) / ((N : ℝ) + 1) := by
  intro n
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨by simp [n], ?_, ?_, ?_⟩ <;> simp only [n] <;> field_simp <;> ring

/-- II.11.P01: the ratio `H / ρ_s` of two free positive constants can equal the square of a given
constant and can differ from it; the equality of the two characteristic constants does not follow.
-/
theorem electromagnetic_constant_not_fixed (cs : ℝ) (hcs : 0 < cs) :
    (∃ ρ H : ℝ, 0 < ρ ∧ 0 < H ∧ H / ρ = cs ^ 2) ∧ (∃ ρ H : ℝ, 0 < ρ ∧ 0 < H ∧ H / ρ ≠ cs ^ 2) := by
  refine ⟨⟨1, cs ^ 2, one_pos, by positivity, by simp⟩,
    ⟨1, 2 * cs ^ 2, one_pos, by positivity, ?_⟩⟩
  have : 0 < cs ^ 2 := by positivity
  simp only [div_one]
  linarith

end Steps

end LowTemperaturePiece

end PhaseOne.CoverageClassical
