import Mathlib
import PhaseOne.CoverageFoundations
import PhaseOne.CoverageFoundationsFurther
import PhaseOne.CoverageQuantum
import PhaseOne.CoverageClassical
import PhaseOne.CoverageCorrespondencesFurther
import PhaseOne.JointLabels
import PhaseOne.TimeAverage
import AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin
import AbstractPhysics.AbstractStructure.Action.ScaleWeights
import AbstractPhysics.AbstractStructure.Variation.Multipliers
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel
import PhaseOne.CoverageQuantumFurther
import PhaseOne.CoverageClassicalFurther
import PhaseOne.CoverageCorrespondences
import PhaseOne.IntegralDomains
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse
import AbstractPhysics.AbstractStructure.Representation.Realization
import AbstractPhysics.Unification.FurtherStatements.RemainingStatements
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems
import AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations
import AbstractPhysics.AbstractStructure.Variation.Periods
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses
import AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria

/-!
# Foundations: formal statements completing the steps of derivations

Statements of the paper on the foundations, each for one clause of a numbered statement or one
step of its proof that the earlier modules of the package left to a written proof. The docstring
of each theorem names the statement and the clause.

## Theorems by statement

* I.01.T02 (4), (5), partial actions — `partial_equivOn_excludes`, `partial_equivOn_mono`,
  `partial_classSetoid_mono`.
* I.04.T06 — `radial_integral_is_action`, `action_unique_up_to_constant`.
* I.04.X02 — `angle_is_action_on_cut_plane`, `angle_jumps_by_period_across_cut`.
* I.05.T06 (1) — `response_linear_in_history`.
* I.05.T07 — `force_primitive_periodic_iff`, `local_action_jump_round_loop`,
  `single_valued_action_zero_period`.
* I.05.X04 — `winding_classes_and_constants`.
* I.08.C01 (1) — `sqrt_branch_rate_norm_lt`. I.08.X02 — `quadratic_branch_rest_energy_levels`.
* I.06.T04 (2) and the remark after it — `generator_on_vectors_independent_of_start`,
  `evolution_first_order_relation_on_vectors`.
* I.07.T01 — `actIndexOn`, `actFibreOn`, `conjFibreOn`, `index_fibre_exchange_types`,
  `index_fibre_semidirect_types`, `index_fibre_commute_iff_types`.
* I.13.T04 (1), (4) — `normalized_weight_state_iff`, `continuous_weight_integrable_on_closed_box`.
* I.13.P01 — `boltzmann_multiplier_level_set_null`, `boltzmann_multiplier_no_eigenfunction`.
* I.13.T05 — `mean_energy_strictly_between`, `mean_energy_tendsto_least`,
  `mean_energy_tendsto_greatest`.
* I.13.C01 — `master_equation_weights_positive`, `isolated_level_further_equality`.
* I.14.X02 — `min_zero_infinite_multiplicity`.
* I.14.X03 — `spin_product_is_exchange`, `exchange_commutes_with_quadInv`,
  `exchange_separates_copies`.
* I.14.T05 — `eigenvectorClosure`, `energy_type_criteria`, `zero_energy_pure_point`,
  `no_eigenvector_continuous_type`, `scalar_scale_action_commutes`.
* I.15.T02 — `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq`.
* I.15.T06 — `chsh_separate_values`, `chsh_bound_fails_without_selfadjointness`.
* I.21.X01 — `eventually_zero_strings_match_finite_checks`.
* I.21.T02 — `prefix_action_relative_rank`, `prependSymbol`, `prefix_action_on_reading`,
  `partial_reading_eq_relative_rank`, `partial_readings_tendsto`.
* I.21.T03 — `IsBoundaryPair`, `reading_eq_iff_equal_or_boundary`,
  `reading_surjective_on_unit_interval`, `boundarySetoid`,
  `reading_on_quotient_bijective_isometry`.
* I.21.C01 (2) — `scaleGenerator_is_formal_derivative`.
* I.21.C02 — `positive_rational_scales_dense`, `sample_restriction_intertwines_dilation`.
* I.09.X01 — `solution_projector_second_form`. I.09.X03 — `equivariant_under_reflections_is_zero`.
* I.09.T02, complex vectors — `complex_aggregate_posSemidef`,
  `complex_aggregate_posDef_iff_columns_span`, `complex_aggregate_factor_exists`,
  `trace_sq_of_isHermitian`, `model_form_complex`, `model_readings_inverted_complex`,
  `scale_acts_alone_complex`, `shifted_posSemidef_iff_eigenvalues_general`.
* I.09.P01 — `shifted_posDef_iff_eigenvalues_general`, `model_domain_two_matrix`,
  `model_domain_three_not_any_ball`.
* I.09.P02 — `history_half_line`, `dirMatrix_selfAdjoint_traceless`,
  `traceless_selfAdjoint_is_direction`, `directions_dimension_three`,
  `directions_inner_product`, `bracket_operation_on_directions`,
  `bracket_operation_equivariant`, `cross_product_meets_hypothesis_X`,
  `direction_matrices_irreducible`, `block_central_direction`, `block_reading_recovered`.
* I.11.T03 — `lift_recovers_metric_any_root`.
* I.10.T02 — `trace_sq_traceless_plus_central`, `displacement_components`.
* I.10.X01 — `average_of_slices_is_slice`.
* I.10.P01 — `sqrt_scale_coefficient`, `scale_average_invariant_value`.
* I.12.C03 — `matching_ratio_form`, `matching_ratios_from_map_iff`.
* I.12.C04 — `contraction_of_scalar_times_metric`.
* I.16.X02 — `decaying_pair_difference`, `decaying_pair_difference_equal_rates`.
* I.17.C01 — `mixture_two_point_second_summable`, `mixture_four_point_partial_sums_diverge`.
* I.17.C02 — `time_average_tendsto_dephase`.
-/

namespace PhaseOne.CoverageFoundationsCompletion

/-! ## I.10.P01: the coefficient of the example -/

section ScaleCoefficient

open AbstractPhysics.Unification.FurtherStatements

/-- **I.10.P01**, the coefficient of the example: for `h = (1 + s)²` the factor `√h` of the measure
is `1 + s` at every `s ≥ 0`, in particular on `[0, 1]`. -/
theorem sqrt_scale_coefficient (s : ℝ) (hs : 0 ≤ s) : Real.sqrt ((1 + s) ^ 2) = 1 + s :=
  Real.sqrt_sq (by linarith)

/-- **I.10.P01**, the invariant average of the example with the measure written as in the
statement: for `h = (1 + s)²`, `ρ = 1` and the reading `s` on `[0, 1]`, the average against
`√h ds` is `5/9`. -/
theorem scale_average_invariant_value :
    (∫ s in (0 : ℝ)..1, s * Real.sqrt ((1 + s) ^ 2)) / (∫ s in (0 : ℝ)..1, Real.sqrt ((1 + s) ^ 2))
      = 5 / 9 := by
  have h1 : (∫ s in (0 : ℝ)..1, s * Real.sqrt ((1 + s) ^ 2)) = ∫ s in (0 : ℝ)..1, s * (1 + s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [sqrt_scale_coefficient s hs.1]
  have h2 : (∫ s in (0 : ℝ)..1, Real.sqrt ((1 + s) ^ 2)) = ∫ s in (0 : ℝ)..1, (1 + s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [sqrt_scale_coefficient s hs.1]
  rw [h1, h2]
  exact scale_average_numbers.1

end ScaleCoefficient

/-! ## I.12.C03: the two ratios -/

section MatchingRatios

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix PhaseOne.CoverageFoundationsFurther

/-- **I.12.C03**, the passage between the two forms: for readings `dt₁` and `ω₁` that are not zero,
the ratio of the clock readings equals the ratio of the frequency readings exactly when
`ω₁ dt₂ = ω₂ dt₁`. -/
theorem matching_ratio_form (dt₁ dt₂ ω₁ ω₂ : ℝ) (hdt : dt₁ ≠ 0) (hω : ω₁ ≠ 0) :
    dt₂ / dt₁ = ω₂ / ω₁ ↔ ω₁ * dt₂ = ω₂ * dt₁ := by
  rw [div_eq_div_iff hdt hω]
  constructor <;> intro h <;> linarith

/-- **I.12.C03** as worded, for readings in the denominators that are not zero: with `dt₂` and `ω₂`
taken from the map `J(η)` and its transpose, the ratio `dt₂/dt₁` equals the ratio `ω₂/ω₁` for every
unit vector as direction of comparison exactly when `k = ω u / c²`. Here `η ≠ 0`. -/
theorem matching_ratios_from_map_iff (η c ω dt : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hdt : dt ≠ 0) (hω : ω ≠ 0) :
    (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 →
        (hyp c η *ᵥ ![dt, (n ⬝ᵥ u) * dt]) 0 / dt = ((hyp c η)ᵀ *ᵥ ![ω, n ⬝ᵥ k]) 0 / ω)
      ↔ k = (ω / c ^ 2) • u := by
  rw [← matching_from_map_iff η c ω dt k u hη hc hdt]
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  exact matching_ratio_form _ _ _ _ hdt hω

end MatchingRatios

/-! ## I.16.X02: the displayed difference -/

section DecayDifference

open PhaseOne.CoverageFoundationsFurther

/-- **I.16.X02**, the displayed difference for `a ≠ c`: two solutions of `ẋ = −a x + b s`,
`ṡ = −c s` with the same initial `x` and the initial scales `s₁`, `s₂` have
`x₁(t) − x₂(t) = b (s₁ − s₂) (e^{−ct} − e^{−at}) / (a − c)` at every time. -/
theorem decaying_pair_difference (a b c x₀ s₁ s₂ : ℝ) (hac : a ≠ c) (x₁ σ₁ x₂ σ₂ : ℝ → ℝ)
    (hσ₁ : ∀ t, HasDerivAt σ₁ (-c * σ₁ t) t) (hx₁ : ∀ t, HasDerivAt x₁ (-a * x₁ t + b * σ₁ t) t)
    (hσ₂ : ∀ t, HasDerivAt σ₂ (-c * σ₂ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (-a * x₂ t + b * σ₂ t) t)
    (h₁ : x₁ 0 = x₀) (h₂ : x₂ 0 = x₀) (k₁ : σ₁ 0 = s₁) (k₂ : σ₂ 0 = s₂) (t : ℝ) :
    x₁ t - x₂ t
      = b * (s₁ - s₂) * ((Real.exp (-(c * t)) - Real.exp (-(a * t))) / (a - c)) := by
  have e₁ := (decaying_pair_unique a b c x₀ s₁ x₁ σ₁ hσ₁ hx₁ h₁ k₁ t).2.1 hac
  have e₂ := (decaying_pair_unique a b c x₀ s₂ x₂ σ₂ hσ₂ hx₂ h₂ k₂ t).2.1 hac
  rw [e₁, e₂]
  ring

/-- **I.16.X02**, the displayed difference for `a = c`: the same two solutions have
`x₁(t) − x₂(t) = b (s₁ − s₂) t e^{−at}`. -/
theorem decaying_pair_difference_equal_rates (a b x₀ s₁ s₂ : ℝ) (x₁ σ₁ x₂ σ₂ : ℝ → ℝ)
    (hσ₁ : ∀ t, HasDerivAt σ₁ (-a * σ₁ t) t) (hx₁ : ∀ t, HasDerivAt x₁ (-a * x₁ t + b * σ₁ t) t)
    (hσ₂ : ∀ t, HasDerivAt σ₂ (-a * σ₂ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (-a * x₂ t + b * σ₂ t) t)
    (h₁ : x₁ 0 = x₀) (h₂ : x₂ 0 = x₀) (k₁ : σ₁ 0 = s₁) (k₂ : σ₂ 0 = s₂) (t : ℝ) :
    x₁ t - x₂ t = b * (s₁ - s₂) * t * Real.exp (-(a * t)) := by
  have e₁ := (decaying_pair_unique a b a x₀ s₁ x₁ σ₁ hσ₁ hx₁ h₁ k₁ t).2.2 rfl
  have e₂ := (decaying_pair_unique a b a x₀ s₂ x₂ σ₂ hσ₂ hx₂ h₂ k₂ t).2.2 rfl
  rw [e₁, e₂]
  ring

end DecayDifference

/-! ## I.11.T03: the recovery for any root -/

section LiftAnyRoot

open Matrix

/-- **I.11.T03**, the recovery in the general construction, for any root: if `SᵀS = g_*` with
`g_* = q₀ − h₀ p pᵀ`, and `E(0) = 1`, then at `s = f` the metric `Sᵀ E(s−f)ᵀ E(s−f) S` together
with the term `h₀ p pᵀ` of the pullback is `q₀`, and the clock rate `e^{a(s−f)} N₀` is `N₀`. The
matrix `S` need not be symmetric (nor invertible for this clause). -/
theorem lift_recovers_metric_any_root {n : Type*} [Fintype n] [DecidableEq n]
    (q0 S : Matrix n n ℝ) (p : n → ℝ) (h0 N0 a f : ℝ)
    (hS : Sᵀ * S = q0 - h0 • vecMulVec p p) (E : ℝ → Matrix n n ℝ) (hE : E 0 = 1) :
    Sᵀ * (E (f - f))ᵀ * E (f - f) * S + h0 • vecMulVec p p = q0
      ∧ Real.exp (a * (f - f)) * N0 = N0 := by
  constructor
  · rw [sub_self, hE, transpose_one, Matrix.mul_one, Matrix.mul_one, hS]
    abel
  · simp

end LiftAnyRoot

/-! ## I.08.C01 and I.08.X02 -/

section Branches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **I.08.C01 (1)**, the bound for the size: in the square-root branch the rate of place
`c² k / ω` has size strictly below `c`, at every wave vector, in any dimension. -/
theorem sqrt_branch_rate_norm_lt (c Ω : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) (k : E) :
    ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ < c := by
  have hpos : 0 < c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2 := by positivity
  have hs : 0 < Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ ^ 2 < c ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hpos.le, div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [sq_nonneg (c * ‖k‖), mul_pos (pow_pos hc 2) (pow_pos hΩ 2)]
  exact lt_of_pow_lt_pow_left₀ 2 hc.le hsq

omit [NormedSpace ℝ E] in
/-- **I.08.X02**, the rest energies: in the branch `a ω = b |k|² + V` the energy `a ω` at rest is
`V`; so two species with one `a`, one `b`, one reference `C` and different levels have different
rest energies `C + V`, while the inertia `a / (2b/a) = a²/(2b)` does not contain the level. -/
theorem quadratic_branch_rest_energy_levels (a b C V₁ V₂ : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * ((b * ‖(0 : E)‖ ^ 2 + V₁) / a) = V₁ ∧ a * ((b * ‖(0 : E)‖ ^ 2 + V₂) / a) = V₂
      ∧ (V₁ ≠ V₂ → C + a * ((b * ‖(0 : E)‖ ^ 2 + V₁) / a) ≠ C + a * ((b * ‖(0 : E)‖ ^ 2 + V₂) / a))
      ∧ a / (2 * b / a) = a ^ 2 / (2 * b) := by
  have e : ∀ V : ℝ, a * ((b * ‖(0 : E)‖ ^ 2 + V) / a) = V := by
    intro V; rw [norm_zero]; field_simp; ring
  refine ⟨e V₁, e V₂, fun h => ?_, by field_simp⟩
  rw [e V₁, e V₂]
  intro h'; exact h (by linarith)

end Branches

/-! ## I.09.X01: the projector -/

section Projector

open Matrix

/-- **I.09.X01**, the projector: for every `m` the matrix `P = diag(1, …, 1, 0)` of size `m + 1` is
the projector on the solution space of `A G = B G` for `A = I`, `B = diag(1, …, 1, 2)`: it is
symmetric, its values are solutions, it fixes every solution; and it satisfies the second principle with
`𝓛 = I`, `𝓡 = −I`, `K = 0`, that is, `P + (−1)(P·P) = 0`. -/
theorem solution_projector_second_form (m : ℕ) :
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.diagonal (fun i => if i = Fin.last m then 0 else 1)
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.diagonal (fun i => if i = Fin.last m then 2 else 1)
    Pᵀ = P ∧ (∀ v, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (P *ᵥ v) = B *ᵥ (P *ᵥ v))
      ∧ (∀ v, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v = B *ᵥ v → P *ᵥ v = v)
      ∧ (1 : ℝ) • P + (-1 : ℝ) • (P * P) = 0 := by
  intro P B
  refine ⟨Matrix.diagonal_transpose _, fun v => ?_, fun v hv => ?_, ?_⟩
  · ext i
    by_cases hi : i = Fin.last m <;> simp [P, B, Matrix.mulVec_diagonal, hi]
  · have h0 : v (Fin.last m) = 0 := by
      have := congrFun hv (Fin.last m)
      simp only [Matrix.one_mulVec, B, Matrix.mulVec_diagonal, ite_true] at this
      linarith
    ext i
    by_cases hi : i = Fin.last m
    · simp [P, Matrix.mulVec_diagonal, hi, h0]
    · simp [P, Matrix.mulVec_diagonal, hi]
  · simp only [P, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last m <;> simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]

end Projector

/-! ## I.09.X03: reflections admitted -/

section Reflections

open Matrix

/-- **I.09.X03**, the second sentence: if reflections are admitted, so that a bilinear operation on
the directions with output again a direction is equivariant under every orthogonal matrix, the
operation vanishes, in every dimension. Only the equivariance under `−1` is used. -/
theorem equivariant_under_reflections_is_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (n → ℝ))
    (h : ∀ O ∈ Matrix.orthogonalGroup n ℝ, ∀ u v, B (O *ᵥ u) (O *ᵥ v) = O *ᵥ B u v) : B = 0 := by
  apply AbstractPhysics.Unification.FurtherStatements.odd_bilinear_is_zero
  intro x y
  have hO : (-1 : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  have := h (-1) hO x y
  simpa [Matrix.neg_mulVec] using this

end Reflections

/-! ## I.15.T06: the separate values, and the bound without self-adjointness -/

section Chsh

open Matrix Kronecker

/-- **I.15.T06**, the separate values: in the state of the vector `e₀⊗e₀ + e₁⊗e₁` (normalized by
its square) with `A₁ = σ_z`, `A₂ = σ_x` on the first system and `B₁,₂ = (4σ_z ± 3σ_x)/5` on the
second, `φ(A₁B₁) = φ(A₁B₂) = 4/5`, `φ(A₂B₁) = 3/5` and `φ(A₂B₂) = −3/5`. -/
theorem chsh_separate_values :
    let sz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let sx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let b₁ : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 3 / 5; 3 / 5, -(4 / 5)]
    let b₂ : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, -(3 / 5); -(3 / 5), -(4 / 5)]
    let A₁ := sz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A₂ := sx ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b₁
    let B₂ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b₂
    let v : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0
    (v ⬝ᵥ ((A₁ * B₁) *ᵥ v)) / (v ⬝ᵥ v) = 4 / 5 ∧ (v ⬝ᵥ ((A₁ * B₂) *ᵥ v)) / (v ⬝ᵥ v) = 4 / 5 ∧
    (v ⬝ᵥ ((A₂ * B₁) *ᵥ v)) / (v ⬝ᵥ v) = 3 / 5 ∧ (v ⬝ᵥ ((A₂ * B₂) *ᵥ v)) / (v ⬝ᵥ v) = -(3 / 5) := by
  intro sz sx b₁ b₂ A₁ A₂ B₁ B₂ v
  have hvv : v ⬝ᵥ v = 2 := by
    simp [v, dotProduct, Fintype.sum_prod_type]
  have key : ∀ (a b : Matrix (Fin 2) (Fin 2) ℝ),
      v ⬝ᵥ ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ b) *ᵥ v)
        = a 0 0 * b 0 0 + a 0 1 * b 0 1 + a 1 0 * b 1 0 + a 1 1 * b 1 1 := by
    intro a b
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    simp [v, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key, hvv] <;> simp [sz, sx, b₁, b₂]

/-- **I.15.T06**, the parenthesis "without self-adjointness the bound fails": the elements
`A₁ = A₂ = [[1, 4], [0, −1]]` and `B₁ = B₂ = 1` of the complex matrices of size two have squares
one, commute with one another, and the `Aᵢ` are not self-adjoint; in the state of the vector
`(1, 1)` (normalized by its square) `C = A₁(B₁ + B₂) + A₂(B₁ − B₂)` has the value `4`, which
exceeds `2√2`, and also the bound `2` of the commuting case. -/
theorem chsh_bound_fails_without_selfadjointness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 4; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let v : Fin 2 → ℂ := ![1, 1]
    A * A = 1 ∧ B * B = 1 ∧ A * B = B * A ∧ Aᴴ ≠ A ∧
      (star v ⬝ᵥ ((A * (B + B) + A * (B - B)) *ᵥ v)) / (star v ⬝ᵥ v) = 4 ∧
      2 * Real.sqrt 2 < 4 := by
  intro A B v
  refine ⟨?_, by simp [B], by simp [B], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [A, Matrix.conjTranspose_apply] at this
  · simp [A, B, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply]
    norm_num
  · have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

end Chsh

/-! ## I.13.T05: the range and the limits of the mean energy -/

section MeanEnergy

open AbstractPhysics.AbstractStructure.Statistics Filter Topology

variable {ι : Type*}

/-- The mean energy less a number `m` is the weighted mean of the differences. -/
private theorem mean_sub (s : Finset ι) (E : ι → ℝ) (m β : ℝ) (hZ : 0 < levelMoment s E 0 β) :
    levelMoment s E 1 β / levelMoment s E 0 β - m
      = (∑ i ∈ s, (E i - m) * Real.exp (-β * E i)) / levelMoment s E 0 β := by
  rw [eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  simp only [levelMoment, pow_one, pow_zero, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **I.13.T05**, the range of the mean: when the levels are not all equal, the mean energy of the
Gibbs weights lies strictly between the least and the greatest level, for every `β`. -/
theorem mean_energy_strictly_between (s : Finset ι) (E : ι → ℝ) (i₀ i₁ : ι) (h₀ : i₀ ∈ s)
    (h₁ : i₁ ∈ s) (hmin : ∀ j ∈ s, E i₀ ≤ E j) (hmax : ∀ j ∈ s, E j ≤ E i₁) (hne : E i₀ < E i₁)
    (β : ℝ) :
    E i₀ < levelMoment s E 1 β / levelMoment s E 0 β
      ∧ levelMoment s E 1 β / levelMoment s E 0 β < E i₁ := by
  have hZ : 0 < levelMoment s E 0 β := by
    simp only [levelMoment, pow_zero, one_mul]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, h₀⟩
  constructor
  · rw [← sub_pos, mean_sub s E (E i₀) β hZ]
    apply div_pos _ hZ
    apply Finset.sum_pos' (fun i hi => mul_nonneg (sub_nonneg.mpr (hmin i hi)) (Real.exp_pos _).le)
    exact ⟨i₁, h₁, mul_pos (sub_pos.mpr hne) (Real.exp_pos _)⟩
  · rw [← sub_neg, mean_sub s E (E i₁) β hZ]
    apply div_neg_of_neg_of_pos _ hZ
    have : 0 < ∑ i ∈ s, (E i₁ - E i) * Real.exp (-β * E i) := by
      apply Finset.sum_pos'
        (fun i hi => mul_nonneg (sub_nonneg.mpr (hmax i hi)) (Real.exp_pos _).le)
      exact ⟨i₀, h₀, mul_pos (sub_pos.mpr hne) (Real.exp_pos _)⟩
    have e : ∑ i ∈ s, (E i - E i₁) * Real.exp (-β * E i)
        = -∑ i ∈ s, (E i₁ - E i) * Real.exp (-β * E i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; linarith

/-- **I.13.T05**, the limit at `β → +∞`: the mean energy of the Gibbs weights tends to the least
level. -/
theorem mean_energy_tendsto_least (s : Finset ι) (E : ι → ℝ) (i₀ : ι) (h₀ : i₀ ∈ s)
    (hmin : ∀ j ∈ s, E i₀ ≤ E j) :
    Tendsto (fun β => levelMoment s E 1 β / levelMoment s E 0 β) atTop (𝓝 (E i₀)) := by
  have hZ : ∀ β, 0 < levelMoment s E 0 β := by
    intro β
    simp only [levelMoment, pow_zero, one_mul]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, h₀⟩
  -- the upper bound: the sum of `d e^{-β d}` over the differences `d`
  have hterm : ∀ i ∈ s, Tendsto (fun β : ℝ => (E i - E i₀) * Real.exp (-β * (E i - E i₀))) atTop
      (𝓝 0) := by
    intro i hi
    rcases (sub_nonneg.mpr (hmin i hi)).eq_or_lt with h | h
    · rw [← h]; simp
    · have : Tendsto (fun β : ℝ => Real.exp (-β * (E i - E i₀))) atTop (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        have : (fun β : ℝ => -β * (E i - E i₀)) = fun β => -(β * (E i - E i₀)) := by
          funext β; ring
        rw [this]
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h)
      simpa using this.const_mul (E i - E i₀)
  have hsum : Tendsto (fun β : ℝ => ∑ i ∈ s, (E i - E i₀) * Real.exp (-β * (E i - E i₀))) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum s hterm
  have hbound : ∀ β : ℝ, levelMoment s E 1 β / levelMoment s E 0 β - E i₀
      ≤ ∑ i ∈ s, (E i - E i₀) * Real.exp (-β * (E i - E i₀)) := by
    intro β
    rw [mean_sub s E (E i₀) β (hZ β), div_le_iff₀ (hZ β)]
    have hnn : 0 ≤ ∑ i ∈ s, (E i - E i₀) * Real.exp (-β * (E i - E i₀)) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hmin i hi)) (Real.exp_pos _).le
    have hge : Real.exp (-β * E i₀) ≤ levelMoment s E 0 β := by
      simp only [levelMoment, pow_zero, one_mul]
      exact Finset.single_le_sum (f := fun i => Real.exp (-β * E i))
        (fun i _ => (Real.exp_pos _).le) h₀
    calc ∑ i ∈ s, (E i - E i₀) * Real.exp (-β * E i)
        = (∑ i ∈ s, (E i - E i₀) * Real.exp (-β * (E i - E i₀))) * Real.exp (-β * E i₀) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (∑ i ∈ s, (E i - E i₀) * Real.exp (-β * (E i - E i₀))) * levelMoment s E 0 β :=
          mul_le_mul_of_nonneg_left hge hnn
  have hlow : ∀ β : ℝ, 0 ≤ levelMoment s E 1 β / levelMoment s E 0 β - E i₀ := by
    intro β
    rw [mean_sub s E (E i₀) β (hZ β)]
    exact div_nonneg (Finset.sum_nonneg fun i hi =>
      mul_nonneg (sub_nonneg.mpr (hmin i hi)) (Real.exp_pos _).le) (hZ β).le
  have h0 : Tendsto (fun β => levelMoment s E 1 β / levelMoment s E 0 β - E i₀) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hlow hbound
  simpa using h0.add_const (E i₀)

/-- **I.13.T05**, the limit at `β → −∞`: the mean energy of the Gibbs weights tends to the greatest
level. -/
theorem mean_energy_tendsto_greatest (s : Finset ι) (E : ι → ℝ) (i₁ : ι) (h₁ : i₁ ∈ s)
    (hmax : ∀ j ∈ s, E j ≤ E i₁) :
    Tendsto (fun β => levelMoment s E 1 β / levelMoment s E 0 β) atBot (𝓝 (E i₁)) := by
  have h := mean_energy_tendsto_least s (fun i => -E i) i₁ h₁
    (fun j hj => neg_le_neg (hmax j hj))
  have h' := (h.comp tendsto_neg_atBot_atTop).neg
  simp only [neg_neg] at h'
  refine h'.congr fun β => ?_
  simp only [Function.comp, levelMoment, pow_one, pow_zero, one_mul]
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring_nf
  · exact Finset.sum_congr rfl fun i _ => by ring_nf

end MeanEnergy

/-! ## I.21.C01: the generator as a formal derivative -/

section FormalDerivative

open Matrix AbstractPhysics.AbstractStructure.Action Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

omit [Fintype n] [DecidableEq n] in
/-- **I.21.C01 (2)**, the generator as the formal derivative `r dF/dr` at `r = 1`, over any field:
for a shift `N` that makes every exponent `k + N` a natural number, the entry `(a, b)` of
`r^N F(r)` is the value of the polynomial `p = ∑ (P_k)_{ab} X^{k+N}` at every `r ≠ 0`; and the formal
derivative of `r^{-N} p` at `1`, which is `p'(1) − N p(1)` by the rule for a product, is the
entry of the generator `∑ k P_k`. No hypothesis on the coefficients is used. -/
theorem scaleGenerator_is_formal_derivative (s : Finset ℤ) (P : ℤ → Matrix n n K) (N : ℕ)
    (hN : ∀ k ∈ s, 0 ≤ k + N) (a b : n) :
    let p : K[X] := ∑ k ∈ s, C (P k a b) * X ^ (k + N).toNat
    (∀ r : K, r ≠ 0 → p.eval r = r ^ N * scaleFamily s P r a b)
      ∧ (derivative p).eval 1 - (N : K) * p.eval 1 = scaleGenerator s P a b := by
  intro p
  constructor
  · intro r hr
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, scaleFamily,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : (r ^ (k + N).toNat : K) = r ^ N * r ^ k := by
      rw [← zpow_natCast r (k + N).toNat, Int.toNat_of_nonneg (hN k hk), zpow_add₀ hr,
        zpow_natCast]
      ring
    rw [e]; ring
  · simp only [p, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
      scaleGenerator, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : (((k + N).toNat : ℕ) : K) = (k : K) + (N : K) := by
      have : (((k + N).toNat : ℤ) : K) = ((k + N : ℤ) : K) := by
        rw [Int.toNat_of_nonneg (hN k hk)]
      push_cast at this
      exact_mod_cast this
    rw [e]; ring

end FormalDerivative

/-! ## I.21.T02, I.21.T03, I.21.X01: the binary model -/

section BinaryModel

open AbstractPhysics.AbstractStructure.DiscreteAndContinuous
open AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading
open Filter Topology

/-- **I.21.T02 (1)**, the action on relative ranks: prepending a symbol `i` to a word takes its
relative rank `R = rank / 2^length` to `(i + R)/2`. -/
theorem prefix_action_relative_rank (i : Bool) (w : List Bool) :
    (rank (i :: w) : ℝ) / 2 ^ (i :: w).length
      = ((i.toNat : ℝ) + (rank w : ℝ) / 2 ^ w.length) / 2 := by
  rw [prefix_action_intertwines, List.length_cons]
  push_cast
  field_simp
  ring

/-- The record with the symbol `i` put in front of the record `ω`. -/
def prependSymbol (i : Bool) (ω : ℕ → Bool) : ℕ → Bool
  | 0 => i
  | j + 1 => ω j

/-- **I.21.T02 (1)**, the action on the readings of infinite records: prepending a symbol `i`
acts on the reading as `R ↦ (i + R)/2`. -/
theorem prefix_action_on_reading (i : Bool) (ω : ℕ → Bool) :
    R (prependSymbol i ω) = ((i.toNat : ℝ) + R ω) / 2 := by
  rw [reading_split (prependSymbol i ω) 1]
  have h1 : r (prependSymbol i ω) 1 = (i.toNat : ℝ) / 2 := by
    cases i <;> simp [r, term, prependSymbol]
  have h2 : ∀ j, term (prependSymbol i ω) (j + 1) = term ω j / 2 := by
    intro j
    cases h : ω j
    · simp [term, prependSymbol, h]
    · simp [term, prependSymbol, h, pow_succ]; ring
  simp_rw [h1, h2]
  rw [tsum_div_const]
  unfold R
  ring

/-- **I.21.T02**, the link between words and records: the reading `r_n` of the first `n` symbols
of a record is the relative rank of the word of these symbols. -/
theorem partial_reading_eq_relative_rank (ω : ℕ → Bool) (n : ℕ) :
    r ω n = (rank (List.ofFn fun j : Fin n => ω j) : ℝ) / 2 ^ n := by
  induction n with
  | zero => simp [r, rank]
  | succ n ih =>
    have e : (List.ofFn fun j : Fin (n + 1) => ω j)
        = (List.ofFn fun j : Fin n => ω j) ++ [ω n] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
    rw [e, rank_recursion]
    have hr : r ω (n + 1) = r ω n + term ω n := by
      unfold r; rw [Finset.sum_range_succ]
    rw [hr, ih]
    push_cast
    unfold term
    cases ω n <;> simp <;> field_simp <;> ring

/-- **I.21.T02 (2)**, the statement of the limit: the relative ranks `r_n` of an infinite record
form a Cauchy sequence, and their limit is the reading `R = ∑ b_j 2^{-j}`. -/
theorem partial_readings_tendsto (ω : ℕ → Bool) :
    Tendsto (r ω) atTop (𝓝 (R ω)) ∧ CauchySeq (r ω) := by
  have h : Tendsto (r ω) atTop (𝓝 (R ω)) := (summable_term ω).hasSum.tendsto_sum_nat
  exact ⟨h, h.cauchySeq⟩

/-- A boundary pair: the records `w 0 1 1 1 …` and `w 1 0 0 0 …`, in this order. -/
def IsBoundaryPair (ω η : ℕ → Bool) : Prop :=
  ∃ k, (∀ j < k, ω j = η j) ∧ ω k = false ∧ η k = true ∧ (∀ j, k + 1 ≤ j → ω j = true) ∧
    ∀ j, k + 1 ≤ j → η j = false

/-- If two records with one reading first differ at the position `k`, with the symbols `0` and
`1` there, they form a boundary pair. -/
private theorem boundary_of_first_difference (ω η : ℕ → Bool) (k : ℕ) (hw : ∀ j < k, ω j = η j)
    (h0 : ω k = false) (h1 : η k = true) (hR : R ω = R η) : IsBoundaryPair ω η := by
  have hr : r ω k = r η k := by
    unfold r; apply Finset.sum_congr rfl
    intro j hj; unfold term; rw [hw j (Finset.mem_range.mp hj)]
  have hrω : r ω (k + 1) = r ω k := by
    unfold r; rw [Finset.sum_range_succ]; simp [term, h0]
  have hrη : r η (k + 1) = r η k + (1 / 2 : ℝ) ^ (k + 1) := by
    unfold r; rw [Finset.sum_range_succ]; simp [term, h1]
  have sω := reading_split ω (k + 1)
  have sη := reading_split η (k + 1)
  have bω := (reading_bound ω (k + 1)).2
  have hsη : Summable (fun j => term η (j + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr (summable_term η)
  have hsω : Summable (fun j => term ω (j + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr (summable_term ω)
  have nη : 0 ≤ ∑' j, term η (j + (k + 1)) := tsum_nonneg fun j => term_nonneg η _
  have eη : ∑' j, term η (j + (k + 1)) = 0 := by linarith
  have eω : ∑' j, term ω (j + (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by linarith
  refine ⟨k, hw, h0, h1, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + (k + 1) := ⟨j - (k + 1), by omega⟩
    have hgeo : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + (k + 1) + 1)) := by
      have := (summable_nat_add_iff (k + 1)).mpr summable_geom
      simpa using this
    have hsum : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + (k + 1) + 1) - term ω (j + (k + 1))) 0 := by
      have := hgeo.hasSum.sub hsω.hasSum
      rwa [tail_geom (k + 1), eω, sub_self] at this
    have hz := (hasSum_zero_iff_of_nonneg (fun j => sub_nonneg.mpr (term_le ω _))).mp hsum
    have hi := congrFun hz i
    simp only [Pi.zero_apply, term] at hi
    by_contra hne
    rw [Bool.not_eq_true] at hne
    rw [hne] at hi
    simp at hi
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + (k + 1) := ⟨j - (k + 1), by omega⟩
    have hz := (hasSum_zero_iff_of_nonneg (fun j => term_nonneg η (j + (k + 1)))).mp
      (eη ▸ hsη.hasSum)
    have hi := congrFun hz i
    simp only [Pi.zero_apply, term] at hi
    by_contra hne
    rw [Bool.not_eq_false] at hne
    rw [hne] at hi
    simp at hi

/-- **I.21.T03**, the first sentence: the distance `|R(ω) − R(η)|` is zero exactly when the
records are equal or form a boundary pair `(w0111…, w1000…)`, in one order or the other. -/
theorem reading_eq_iff_equal_or_boundary (ω η : ℕ → Bool) :
    |R ω - R η| = 0 ↔ ω = η ∨ IsBoundaryPair ω η ∨ IsBoundaryPair η ω := by
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro hR
    by_cases he : ω = η
    · exact Or.inl he
    · right
      have hex : ∃ j, ω j ≠ η j := by
        by_contra h; exact he (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
      classical
      have hk := Nat.find_spec hex
      have hlt : ∀ j < Nat.find hex, ω j = η j := fun j hj => by
        by_contra hne; exact Nat.find_min hex hj hne
      cases hω : ω (Nat.find hex) with
      | false =>
        left
        refine boundary_of_first_difference ω η _ hlt hω ?_ hR
        cases hη : η (Nat.find hex) with
        | false => exact absurd (hω.trans hη.symm) hk
        | true => rfl
      | true =>
        right
        refine boundary_of_first_difference η ω _ (fun j hj => (hlt j hj).symm) ?_ hω hR.symm
        cases hη : η (Nat.find hex) with
        | false => rfl
        | true => exact absurd (hω.trans hη.symm) hk
  · rintro (rfl | ⟨k, hw, h0, h1, hω, hη⟩ | ⟨k, hw, h0, h1, hη, hω⟩)
    · rfl
    · exact boundary_pair_same_reading ω η k hw h0 h1 hω hη
    · exact (boundary_pair_same_reading η ω k hw h0 h1 hη hω).symm

/-- **I.21.T03**, surjectivity: every number of the unit interval is the reading of a record (it
has a binary expansion). -/
theorem reading_surjective_on_unit_interval (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ ω : ℕ → Bool, R ω = x := by
  classical
  -- the remainders of the greedy expansion
  let rem : ℕ → ℝ := fun n =>
    Nat.rec (motive := fun _ => ℝ) x (fun n ρ => if (1 / 2 : ℝ) ^ (n + 1) ≤ ρ then ρ - (1 / 2 : ℝ) ^ (n + 1) else ρ) n
  let ω : ℕ → Bool := fun n => decide ((1 / 2 : ℝ) ^ (n + 1) ≤ rem n)
  have hstep : ∀ n, rem (n + 1)
      = if (1 / 2 : ℝ) ^ (n + 1) ≤ rem n then rem n - (1 / 2 : ℝ) ^ (n + 1) else rem n :=
    fun n => rfl
  have hinv : ∀ n, 0 ≤ rem n ∧ rem n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa [rem] using h1⟩
    | succ n ih =>
      rw [hstep]
      have hp : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      split_ifs with hc
      · exact ⟨by linarith, by linarith [ih.2]⟩
      · exact ⟨ih.1, (not_le.mp hc).le⟩
  have hsum : ∀ n, x = r ω n + rem n := by
    intro n
    induction n with
    | zero => simp [r, rem]
    | succ n ih =>
      have hr : r ω (n + 1) = r ω n + term ω n := by
        unfold r; rw [Finset.sum_range_succ]
      rw [hr, hstep]
      by_cases hc : (1 / 2 : ℝ) ^ (n + 1) ≤ rem n
      · have hω : ω n = true := decide_eq_true hc
        have : term ω n = (1 / 2 : ℝ) ^ (n + 1) := by unfold term; rw [hω]; simp
        simp only [hc, ↓reduceIte, this]; linarith
      · have hω : ω n = false := decide_eq_false hc
        have : term ω n = 0 := by unfold term; rw [hω]; simp
        simp only [hc, ↓reduceIte, this]; linarith
  refine ⟨ω, ?_⟩
  have hrem : Tendsto rem atTop (𝓝 0) :=
    squeeze_zero (fun n => (hinv n).1) (fun n => (hinv n).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hr : Tendsto (r ω) atTop (𝓝 (x - 0)) := by
    have : r ω = fun n => x - rem n := by funext n; linarith [hsum n]
    rw [this]
    exact tendsto_const_nhds.sub hrem
  rw [sub_zero] at hr
  exact tendsto_nhds_unique (partial_readings_tendsto ω).1 hr

/-- The relation of I.21.T03 on the records: equal, or a boundary pair in one order or the other.
It is an equivalence relation because it is the relation of having one reading. -/
def boundarySetoid : Setoid (ℕ → Bool) where
  r ω η := ω = η ∨ IsBoundaryPair ω η ∨ IsBoundaryPair η ω
  iseqv := by
    have key : ∀ ω η : ℕ → Bool,
        (ω = η ∨ IsBoundaryPair ω η ∨ IsBoundaryPair η ω) ↔ R ω = R η := by
      intro ω η
      rw [← reading_eq_iff_equal_or_boundary, abs_eq_zero, sub_eq_zero]
    exact ⟨fun ω => Or.inl rfl, fun {ω η} h => (key η ω).mpr ((key ω η).mp h).symm,
      fun {ω η ζ} h h' => (key ω ζ).mpr (((key ω η).mp h).trans ((key η ζ).mp h'))⟩

/-- **I.21.T03**, the second sentence: on the quotient of the records by the relation "equal or a
boundary pair" the reading is well defined, one to one, onto the unit interval, and it keeps the
distance `d_*(ω, η) = |R(ω) − R(η)|`. -/
theorem reading_on_quotient_bijective_isometry :
    ∃ f : Quotient boundarySetoid → ℝ, (∀ ω, f (Quotient.mk boundarySetoid ω) = R ω) ∧
      Function.Injective f ∧ Set.range f = Set.Icc (0 : ℝ) 1 ∧
      ∀ ω η, dist (f (Quotient.mk boundarySetoid ω)) (f (Quotient.mk boundarySetoid η))
        = |R ω - R η| := by
  have key : ∀ ω η : ℕ → Bool, boundarySetoid.r ω η ↔ R ω = R η := by
    intro ω η
    show (ω = η ∨ IsBoundaryPair ω η ∨ IsBoundaryPair η ω) ↔ R ω = R η
    rw [← reading_eq_iff_equal_or_boundary, abs_eq_zero, sub_eq_zero]
  refine ⟨Quotient.lift R fun ω η h => (key ω η).mp h, fun ω => rfl, ?_, ?_, fun ω η => ?_⟩
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro h
    exact Quotient.sound ((key _ _).mpr h)
  · ext x
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Quotient.inductionOn
      exact ⟨(reading_mem _).1, (reading_mem _).2⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨ω, hω⟩ := reading_surjective_on_unit_interval x h0 h1
      exact ⟨Quotient.mk boundarySetoid ω, hω⟩
  · exact Real.dist_eq _ _

/-- **I.21.X01**, the strings: for every record and every finite list of positions there is a
record that is eventually zero and agrees with it at these positions, so the two sets of records
give the same records for every finite list of tests; yet the sets differ, the record of all ones
being not eventually zero; and the set of the records that are eventually zero is dense in the
space of all records (finite checks match closures, not images). -/
theorem eventually_zero_strings_match_finite_checks :
    (∀ (ω : ℕ → Bool) (F : Finset ℕ), ∃ η : ℕ → Bool,
        (∃ N, ∀ j, N ≤ j → η j = false) ∧ ∀ j ∈ F, η j = ω j) ∧
      (¬ ∃ N, ∀ j, N ≤ j → (fun _ : ℕ => true) j = false) ∧
      Dense {η : ℕ → Bool | ∃ N, ∀ j, N ≤ j → η j = false} := by
  have first : ∀ (ω : ℕ → Bool) (F : Finset ℕ), ∃ η : ℕ → Bool,
      (∃ N, ∀ j, N ≤ j → η j = false) ∧ ∀ j ∈ F, η j = ω j := by
    intro ω F
    refine ⟨fun j => if j ∈ F then ω j else false, ⟨F.sup id + 1, fun j hj => ?_⟩, fun j hj => ?_⟩
    · have : j ∉ F := fun hF => by
        have : j ≤ F.sup id := Finset.le_sup (f := id) hF
        omega
      simp [this]
    · simp [hj]
  refine ⟨first, ?_, ?_⟩
  · rintro ⟨N, hN⟩
    exact Bool.noConfusion (hN N le_rfl)
  · rw [dense_iff_inter_open]
    rintro U hU ⟨ω, hω⟩
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU ω hω
    obtain ⟨η, hη, hag⟩ := first ω I
    refine ⟨η, hsub ?_, hη⟩
    intro j hj
    rw [hag j hj]
    exact (hu j hj).2

end BinaryModel

/-! ## I.01.T02: parts 4 and 5 for partial actions -/

section PartialActions

open AbstractPhysics.AbstractStructure.Action

variable {S M N : Type*}

/-- **I.01.T02 (4)** for a partial action: if `A` and `B` are equivalent on `K`, then on every
object of `K` both outcomes are defined and every map `o` of the outcomes takes the same value on
them. -/
theorem partial_equivOn_excludes {N' : Type*} (α : Action S M N) (K : Set M) (A B : S)
    (h : α.EquivOn A B K) (o : N → N') (G : M) (hG : G ∈ K) :
    (α.c A G).Dom ∧ (α.c B G).Dom ∧ (α.c A G).map o = (α.c B G).map o := by
  obtain ⟨n, hA, hB⟩ := h.2 G hG
  rw [Part.eq_some_iff.2 hA, Part.eq_some_iff.2 hB]
  exact ⟨trivial, trivial, rfl⟩

/-- **I.01.T02 (5)** for a partial action: if `K ⊆ K'`, equivalence on `K'` implies equivalence
on `K`, and an action defined on every object of `K'` is defined on every object of `K`. -/
theorem partial_equivOn_mono (α : Action S M N) {K K' : Set M} (hK : K ⊆ K') (A B : S) :
    (α.EquivOn A B K' → α.EquivOn A B K) ∧ (A ∈ α.definedOn K' → A ∈ α.definedOn K) :=
  ⟨fun h => ⟨h.1, fun G hG => h.2 G (hK hG)⟩, fun h G hG => h G (hK hG)⟩

/-- **I.01.T02 (5)** for a partial action, on the classes: for actions defined on the larger class
`K'`, the same class on `K'` implies the same class on `K`. -/
theorem partial_classSetoid_mono (α : Action S M N) {K K' : Set M} (hK : K ⊆ K')
    (A B : α.definedOn K') (h : (α.classSetoid K').r A B) :
    (α.classSetoid K).r ⟨A.1, fun G hG => A.2 G (hK hG)⟩ ⟨B.1, fun G hG => B.2 G (hK hG)⟩ :=
  fun G hG => h G (hK hG)

end PartialActions

/-! ## I.05.T06 (1): the response is linear in the history -/

section ResponseLinear

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **I.05.T06 (1)**, the first clause: the response `α_c(v)` is linear in the history `c` (over
the real numbers, the response being real): `α_{a u + b w}(v) = a α_u(v) + b α_w(v)` for histories
of class `C¹` with compact support. -/
theorem response_linear_in_history (ħ : ℝ) (T : V →L[ℂ] V) {u w v : ℝ → V} (hu : Hist u)
    (hw : Hist w) (hv : Hist v) (a b : ℝ) :
    α ħ T (fun s => (a : ℂ) • u s + (b : ℂ) • w s) v = a * α ħ T u v + b * α ħ T w v := by
  have hF : ∀ t, F ħ T (fun s => (a : ℂ) • u s + (b : ℂ) • w s) t
      = (a : ℂ) • F ħ T u t + (b : ℂ) • F ħ T w t := by
    intro t
    have h1 := (hu.sm.differentiable (by norm_num) t).hasDerivAt
    have h2 := (hw.sm.differentiable (by norm_num) t).hasDerivAt
    have hd := ((h1.const_smul (a : ℂ)).add (h2.const_smul (b : ℂ))).deriv
    have e : (fun s => (a : ℂ) • u s + (b : ℂ) • w s) = (a : ℂ) • u + (b : ℂ) • w := rfl
    unfold F
    rw [e, hd]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add, smul_sub]
    rw [smul_comm (a : ℂ) (Complex.I * ħ), smul_comm (b : ℂ) (Complex.I * ħ)]
    abel
  have iu : Integrable fun t => inner ℂ (v t) (F ħ T u t) :=
    intg hv.sm.continuous hv.cs (contF ħ T hu.sm)
  have iw : Integrable fun t => inner ℂ (v t) (F ħ T w t) :=
    intg hv.sm.continuous hv.cs (contF ħ T hw.sm)
  have e : (fun t => inner ℂ (v t) (F ħ T (fun s => (a : ℂ) • u s + (b : ℂ) • w s) t))
      = fun t => (a : ℂ) * inner ℂ (v t) (F ħ T u t) + (b : ℂ) * inner ℂ (v t) (F ħ T w t) := by
    funext t
    rw [hF t, inner_add_right, inner_smul_right, inner_smul_right]
  unfold α
  rw [e, integral_add (iu.const_mul _) (iw.const_mul _), integral_const_mul, integral_const_mul]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  ring

end ResponseLinear

/-! ## I.06.T04 (2): families differentiable on each vector -/

section StrongGenerator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **I.06.T04 (2)** for a family that is differentiable only on each vector: let `U b a` be a
two-way composable family of linear maps of a normed space, defined on the whole space and not
assumed bounded, such that `b ↦ U b a x` is differentiable for every vector `x`, with derivative
`D b a x`. Then `U a b` inverts `U b a`, and the generator `X_b v = (∂_b U_{b,a})(U_{b,a}⁻¹ v)` is
the same for every start `a`, on every vector `v`. -/
theorem generator_on_vectors_independent_of_start (U : ℝ → ℝ → E →ₗ[ℝ] E) (D : ℝ → ℝ → E → E)
    (hid : ∀ a, U a a = LinearMap.id) (hcomp : ∀ c b a, (U c b).comp (U b a) = U c a)
    (hD : ∀ b a x, HasDerivAt (fun s => U s a x) (D b a x) b) (b a a' : ℝ) (v : E) :
    ((U b a).comp (U a b) = LinearMap.id ∧ (U a b).comp (U b a) = LinearMap.id) ∧
      D b a (U a b v) = D b a' (U a' b v) := by
  refine ⟨⟨by rw [hcomp, hid], by rw [hcomp, hid]⟩, ?_⟩
  have h1 := hD b a (U a b v)
  have h2 := hD b a' (U a' b v)
  have e : (fun s => U s a (U a b v)) = fun s => U s a' (U a' b v) := by
    funext s
    have e1 : U s a (U a b v) = U s b v := by rw [← LinearMap.comp_apply, hcomp]
    have e2 : U s a' (U a' b v) = U s b v := by rw [← LinearMap.comp_apply, hcomp]
    rw [e1, e2]
  rw [e] at h1
  exact h1.unique h2

/-- **Remark after I.06.T04**, the first-order relation on vectors: for such a family the evolved
object `G_b = U b a G₀` satisfies `∂_b G_b = X_b G_b`, with `X_b v = (∂_b U_{b,a})(U_{b,a}⁻¹ v)`. -/
theorem evolution_first_order_relation_on_vectors (U : ℝ → ℝ → E →ₗ[ℝ] E) (D : ℝ → ℝ → E → E)
    (hid : ∀ a, U a a = LinearMap.id) (hcomp : ∀ c b a, (U c b).comp (U b a) = U c a)
    (hD : ∀ b a x, HasDerivAt (fun s => U s a x) (D b a x) b) (b a : ℝ) (G₀ : E) :
    HasDerivAt (fun s => U s a G₀) (D b a (U a b (U b a G₀))) b := by
  have e : U a b (U b a G₀) = G₀ := by
    rw [← LinearMap.comp_apply, hcomp, hid]; rfl
  rw [e]
  exact hD b a G₀

end StrongGenerator

/-! ## I.07.T01: types of values that differ from one orbit to another -/

section IndexFibreTypes

variable {X O : Type*} (o : X → O) (V : O → Type*)

/-- The action of a change of index `τ` on a family whose type of values at `x` is `V (o x)`, where
`o` is unchanged by `τ`: `(τ G)_x = G_{τ⁻¹ x}`, carried to the type at `x`. -/
def actIndexOn (τ : Equiv.Perm X) (hτ : ∀ x, o (τ.symm x) = o x) (G : ∀ x, V (o x)) :
    ∀ x, V (o x) := fun x => hτ x ▸ G (τ.symm x)

/-- The action of a transformation of the values, one map for each index. -/
def actFibreOn (g : ∀ x, V (o x) → V (o x)) (G : ∀ x, V (o x)) : ∀ x, V (o x) :=
  fun x => g x (G x)

/-- The transformation `τ · g`, with `(τ · g)_x = g_{τ⁻¹ x}` carried to the type at `x`. -/
def conjFibreOn (τ : Equiv.Perm X) (hτ : ∀ x, o (τ.symm x) = o x)
    (g : ∀ x, V (o x) → V (o x)) : ∀ x, V (o x) → V (o x) :=
  fun x v => hτ x ▸ g (τ.symm x) ((hτ x).symm ▸ v)

/-- Carrying a value along one equality and back along another is carrying it along the
composite. -/
private theorem transport_symm_transport {V : O → Type*} {a b c : O} (h : c = b) (h' : a = b)
    (h'' : a = c) (v : V a) : (h.symm ▸ (h' ▸ v : V b) : V c) = (h'' ▸ v : V c) := by
  subst h; subst h''; rfl

/-- Carrying a value back along an equality and then along it gives the value. -/
private theorem transport_transport_symm {V : O → Type*} {a b : O} (h : a = b) (v : V b) :
    (h ▸ (h.symm ▸ v : V a) : V b) = v := by
  subst h; rfl

/-- **I.07.T01 (1)** for types of values that are the same along each orbit of `τ` and may differ
from one orbit to another: `τ (g G) = (τ · g)(τ G)`. -/
theorem index_fibre_exchange_types (τ : Equiv.Perm X) (hτ : ∀ x, o (τ.symm x) = o x)
    (g : ∀ x, V (o x) → V (o x)) (G : ∀ x, V (o x)) :
    actIndexOn o V τ hτ (actFibreOn o V g G)
      = actFibreOn o V (conjFibreOn o V τ hτ g) (actIndexOn o V τ hτ G) := by
  funext x
  simp only [actIndexOn, actFibreOn, conjFibreOn]
  rw [transport_symm_transport (V := V) (hτ x) (hτ x) rfl]

/-- **I.07.T01 (2)** for such types: pairs compose as `(τ, g)(τ', g') = (τ τ', g (τ · g'))`. -/
theorem index_fibre_semidirect_types (τ τ' : Equiv.Perm X) (hτ : ∀ x, o (τ.symm x) = o x)
    (hτ' : ∀ x, o (τ'.symm x) = o x) (g g' : ∀ x, V (o x) → V (o x)) (G : ∀ x, V (o x)) :
    actFibreOn o V g (actIndexOn o V τ hτ (actFibreOn o V g' (actIndexOn o V τ' hτ' G)))
      = actFibreOn o V (fun x => g x ∘ conjFibreOn o V τ hτ g' x)
          (actIndexOn o V (τ * τ') (fun x => (hτ' (τ.symm x)).trans (hτ x)) G) := by
  funext x
  simp only [actIndexOn, actFibreOn, conjFibreOn, Function.comp]
  congr 3
  exact (transport_symm_transport (V := V) (hτ x)
    ((hτ' (τ.symm x)).trans (hτ x)) (hτ' (τ.symm x)) (G (τ'.symm (τ.symm x)))).symm

/-- **I.07.T01 (3)** for such types: when every coordinate takes at least one value, `τ` and `g`
commute on every family exactly when `g` is constant along the orbits of `τ`, that is,
`τ · g = g`. -/
theorem index_fibre_commute_iff_types (τ : Equiv.Perm X) (hτ : ∀ x, o (τ.symm x) = o x)
    (hne : ∀ x, Nonempty (V (o x))) (g : ∀ x, V (o x) → V (o x)) :
    (∀ G : ∀ x, V (o x), actIndexOn o V τ hτ (actFibreOn o V g G)
        = actFibreOn o V g (actIndexOn o V τ hτ G)) ↔ conjFibreOn o V τ hτ g = g := by
  constructor
  · intro h
    funext x v
    classical
    let G₀ : ∀ y, V (o y) := fun y => Classical.choice (hne y)
    let G : ∀ y, V (o y) := Function.update G₀ (τ.symm x) ((hτ x).symm ▸ v)
    have hG : G (τ.symm x) = ((hτ x).symm ▸ v) := Function.update_self _ _ _
    have := congrFun (h G) x
    simp only [actIndexOn, actFibreOn] at this
    rw [hG, transport_transport_symm] at this
    exact this
  · intro h G
    rw [index_fibre_exchange_types, h]

end IndexFibreTypes

/-! ## I.13.T04 (1): both directions -/

section NormalizedWeight

open MeasureTheory

/-- **I.13.T04 (1)**, both directions: for a non-negative weight `w`, the normalized weight `w/Z`
with `Z = ∫ w` has integral one exactly when `w` is integrable with `Z > 0`. (The integral of a
function that is not integrable is zero by convention, and so is a quotient by zero; the statement
says that no such convention produces a state.) -/
theorem normalized_weight_state_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∫ x, w x / ∫ y, w y ∂μ ∂μ = 1) ↔ Integrable w μ ∧ 0 < ∫ x, w x ∂μ := by
  constructor
  · intro h
    have hZ : ∫ x, w x ∂μ ≠ 0 := by
      intro h0
      simp [h0] at h
    have hint : Integrable w μ := by
      by_contra hn
      exact hZ (integral_undef hn)
    exact ⟨hint, lt_of_le_of_ne (integral_nonneg hw) (Ne.symm hZ)⟩
  · rintro ⟨_, hZ⟩
    exact PhaseOne.normalized_weight_integral w hZ.ne'

end NormalizedWeight

/-! ## I.13.P01: the multiplication operator of the free particle -/

section FreeParticle

open MeasureTheory PhaseOne.CoverageQuantumFurther AbstractPhysics.Unification.FurtherStatements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **I.13.P01**, the passage to the exponential: for `β ≠ 0`, `κ ≠ 0`, `s > 0` the level sets of
`k ↦ e^{−β(ε + κ|k|^{2s})}` are null. -/
theorem boltzmann_multiplier_level_set_null (μ : Measure E) [μ.IsAddHaarMeasure] (β ε κ s : ℝ)
    (hβ : β ≠ 0) (hκ : κ ≠ 0) (hs : 0 < s) (t : ℝ) :
    μ {k : E | Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) = t} = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · have : {k : E | Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) = t} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [Real.exp_pos (-β * (ε + κ * ‖k‖ ^ (2 * s)))]
    rw [this]; exact measure_empty
  · have : {k : E | Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) = t}
        ⊆ {k : E | ε + κ * ‖k‖ ^ (2 * s) = -Real.log t / β} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have := congrArg Real.log hk
      rw [Real.log_exp] at this
      field_simp
      linarith
    exact measure_mono_null this (dispersion_level_set_null μ ε κ s hκ hs _)

/-- **I.13.P01**, the operator `e^{−β h₀}` in the frequency variables has no eigenvalue: a function
`f` with `e^{−β(ε + κ|k|^{2s})} f(k) = c f(k)` almost everywhere vanishes almost everywhere. -/
theorem boltzmann_multiplier_no_eigenfunction (μ : Measure E) [μ.IsAddHaarMeasure] (β ε κ s : ℝ)
    (hβ : β ≠ 0) (hκ : κ ≠ 0) (hs : 0 < s) (f : E → ℂ) (c : ℂ)
    (h : ∀ᵐ k ∂μ, (Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) : ℂ) * f k = c * f k) :
    ∀ᵐ k ∂μ, f k = 0 :=
  multiplication_no_eigenfunction_of_null_levels μ
    (fun k => Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s)))) f c
    (boltzmann_multiplier_level_set_null μ β ε κ s hβ hκ hs) h

end FreeParticle

/-! ## I.09.T02 for complex vectors -/

section ComplexAggregate

open Matrix Module
open scoped ComplexOrder MatrixOrder

variable {n m : ℕ}

/-- **I.09.T02 (1)** for complex vectors, the first clause: for local vectors forming the columns
of a complex matrix `V`, the aggregate `R = V Vᴴ` is positive semidefinite. -/
theorem complex_aggregate_posSemidef (V : Matrix (Fin n) (Fin m) ℂ) : (V * Vᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose V

/-- **I.09.T02 (1)** for complex vectors, the second clause: the aggregate `V Vᴴ` is positive
definite exactly when the columns of `V` span. -/
theorem complex_aggregate_posDef_iff_columns_span (V : Matrix (Fin n) (Fin m) ℂ) :
    (V * Vᴴ).PosDef ↔ Submodule.span ℂ (Set.range V.col) = ⊤ := by
  rw [(Matrix.posSemidef_self_mul_conjTranspose V).posDef_iff_mulVec_injective]
  have hk : LinearMap.ker (V * Vᴴ).mulVecLin = LinearMap.ker Vᴴ.mulVecLin := by
    have := Matrix.ker_mulVecLin_conjTranspose_mul_self Vᴴ
    rwa [conjTranspose_conjTranspose] at this
  have hinj : Function.Injective (V * Vᴴ).mulVec ↔ LinearMap.ker Vᴴ.mulVecLin = ⊥ := by
    rw [← hk, LinearMap.ker_eq_bot]; rfl
  rw [hinj, ← Matrix.range_mulVecLin]
  have hrank : finrank ℂ (LinearMap.range Vᴴ.mulVecLin)
      = finrank ℂ (LinearMap.range V.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_conjTranspose]
  have hrn := LinearMap.finrank_range_add_finrank_ker Vᴴ.mulVecLin
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrank, ← hrn, h, finrank_bot, add_zero]
  · intro h
    rw [h, finrank_top] at hrank
    rw [← Submodule.finrank_eq_zero]
    omega

/-- **I.09.T02 (1)** for complex vectors, the converse: every positive semidefinite complex matrix
is such an aggregate, `R = V Vᴴ`. -/
theorem complex_aggregate_factor_exists (R : Matrix (Fin n) (Fin n) ℂ) (h : R.PosSemidef) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, R = V * Vᴴ := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ R := Matrix.nonneg_iff_posSemidef.mpr h
  refine ⟨CFC.sqrt R, ?_⟩
  have hs : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg R).isSelfAdjoint
  rw [hs]
  exact (CFC.sqrt_mul_sqrt_self R h0).symm

/-- For a self-adjoint complex matrix the trace of the square is the sum of the squared moduli of
the entries, a real number. -/
theorem trace_sq_of_isHermitian {ι : Type*} [Fintype ι] (x : Matrix ι ι ℂ) (hx : x.IsHermitian) :
    (x * x).trace = ((∑ i, ∑ j, ‖x i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hx.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **I.09.T02 (2)** for complex matrices, the form `Q(x)`: for a self-adjoint traceless complex
`x` of size `n ≥ 1` with `Tr x² ≤ 1`, the matrix `Q(x) = x + √((1 − Tr x²)/n) · 1` is
self-adjoint, has `Tr Q² = 1`, and its traceless part is `x`. -/
theorem model_form_complex (hn : 0 < n) (x : Matrix (Fin n) (Fin n) ℂ) (hx : x.IsHermitian)
    (htr : x.trace = 0) (h1 : (x * x).trace.re ≤ 1) :
    let c := Real.sqrt ((1 - (x * x).trace.re) / n)
    let Q := x + (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    Q.IsHermitian ∧ (Q * Q).trace = 1 ∧ Q - (Q.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) = x := by
  intro c Q
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * c = (1 - (x * x).trace.re) / n :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (by positivity))
  have hreal : (x * x).trace = (((x * x).trace.re : ℝ) : ℂ) := by
    rw [trace_sq_of_isHermitian x hx, Complex.ofReal_re]
  have hQ : Q.IsHermitian := by
    refine hx.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hQtr : Q.trace = (n : ℂ) * (c : ℂ) := by
    simp only [Q, Matrix.trace_add, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, zero_add]
    ring
  refine ⟨hQ, ?_, ?_⟩
  · have e : Q * Q = x * x + ((2 * c : ℝ) : ℂ) • x + ((c * c : ℝ) : ℂ) • 1 := by
      simp only [Q, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      rw [two_mul, add_smul]
      abel
    rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
      Matrix.trace_one, Fintype.card_fin, hreal, hcc]
    simp only [smul_eq_mul, mul_zero, add_zero]
    push_cast
    field_simp
    ring
  · rw [hQtr, mul_div_cancel_left₀ _ hnC]
    simp [Q]

/-- **I.09.T02 (2)** for complex matrices, the inversion of the readings: for a positive
semidefinite complex `R ≠ 0` of size `n ≥ 1`, with `r = √(Tr R²)`, `Q = R/r`, `x` the traceless
part of `Q` and `s = ln(r/r⋆)`: `r > 0`, `x` is self-adjoint and traceless with `Tr x² ≤ 1`, the
central part of `Q` is the non-negative root `√((1 − Tr x²)/n)`, and
`R = r⋆ eˢ (x + √((1 − Tr x²)/n) · 1)`. -/
theorem model_readings_inverted_complex (hn : 0 < n) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosSemidef) (hR0 : R ≠ 0) (rstar : ℝ) (hrs : 0 < rstar) :
    let r := Real.sqrt ((R * R).trace.re)
    let Q := ((1 / r : ℝ) : ℂ) • R
    let x := Q - (Q.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)
    let s := Real.log (r / rstar)
    0 < r ∧ x.IsHermitian ∧ x.trace = 0 ∧ (x * x).trace.re ≤ 1 ∧
      Q.trace / n = ((Real.sqrt ((1 - (x * x).trace.re) / n) : ℝ) : ℂ) ∧
      R = ((rstar * Real.exp s : ℝ) : ℂ)
        • (x + ((Real.sqrt ((1 - (x * x).trace.re) / n) : ℝ) : ℂ) • 1) := by
  intro r Q x s
  have hrdef : r = Real.sqrt ((R * R).trace.re) := rfl
  have hQdef : Q = ((1 / r : ℝ) : ℂ) • R := rfl
  have hxdef : x = Q - (Q.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl
  have hsdef : s = Real.log (r / rstar) := rfl
  clear_value x s Q r
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htr := trace_sq_of_isHermitian R hR.isHermitian
  have hpos : 0 < (R * R).trace.re := by
    rw [htr, Complex.ofReal_re]
    obtain ⟨i, j, hij⟩ : ∃ i j, R i j ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hR0 (by ext i j; exact hcon i j)
    have h1 : 0 < ∑ j', ‖R i j'‖ ^ 2 :=
      Finset.sum_pos' (fun j' _ => sq_nonneg _)
        ⟨j, Finset.mem_univ j, by positivity⟩
    exact Finset.sum_pos' (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, h1⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.mpr hpos
  have hrr : r * r = (R * R).trace.re := by rw [hrdef]; exact Real.mul_self_sqrt hpos.le
  have hRR : (R * R).trace = ((r * r : ℝ) : ℂ) := by
    rw [hrr, htr, Complex.ofReal_re]
  have hQQ : (Q * Q).trace = 1 := by
    rw [hQdef]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hRR]
    push_cast
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  -- the trace of `R` is a non-negative real number
  have hRtr := Complex.nonneg_iff.mp hR.trace_nonneg
  have hRtrC : R.trace = ((R.trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hRtr.2.symm
  set c := R.trace.re / (r * n) with hc
  have hc0 : 0 ≤ c := div_nonneg hRtr.1 (by positivity)
  have hQc : Q.trace = (n : ℂ) * (c : ℂ) := by
    rw [hQdef, Matrix.trace_smul, smul_eq_mul, hRtrC, hc]
    push_cast
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have hQn : Q.trace / n = (c : ℂ) := by rw [hQc, mul_div_cancel_left₀ _ hnC]
  have hQh : Q.IsHermitian := by
    rw [hQdef, Matrix.IsHermitian, Matrix.conjTranspose_smul, hR.isHermitian.eq]
    simp
  have hxh : x.IsHermitian := by
    rw [hxdef, hQn]
    refine hQh.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hxtr : x.trace = 0 := by
    rw [hxdef, hQn, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, hQc]
    ring
  have hxx : (x * x).trace = ((1 - n * c ^ 2 : ℝ) : ℂ) := by
    have e : x * x = Q * Q - ((2 * c : ℝ) : ℂ) • Q + ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hxdef, hQn]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      rw [two_mul, add_smul, sq]
      abel
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hQQ,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hQc]
    push_cast
    ring
  have hxxre : (x * x).trace.re = 1 - n * c ^ 2 := by rw [hxx, Complex.ofReal_re]
  have hroot : c = Real.sqrt ((1 - (x * x).trace.re) / n) := by
    rw [hxxre]
    have : (1 - (1 - (n : ℝ) * c ^ 2)) / n = c ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_sq hc0]
  refine ⟨hr, hxh, hxtr, ?_, ?_, ?_⟩
  · rw [hxxre]
    nlinarith [sq_nonneg c, (by positivity : (0 : ℝ) < n)]
  · rw [hQn, hroot]
  · rw [← hroot]
    have hs : rstar * Real.exp s = r := by
      rw [hsdef, Real.exp_log (div_pos hr hrs)]
      field_simp
    rw [hs, hxdef, hQn, sub_add_cancel, hQdef, smul_smul]
    have : (r : ℂ) * ((1 / r : ℝ) : ℂ) = 1 := by
      push_cast
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp
    rw [this, one_smul]

/-- **I.09.T02 (3)** for complex vectors, the scale acts alone: multiplying every local vector by
`e^{u/2}` multiplies the aggregate `V Vᴴ` by `eᵘ`, multiplies `r = √(Tr R²)` by `eᵘ`, leaves
`Q = R/r` unchanged and, for `R ≠ 0`, adds `u` to `s = ln(r/r⋆)`. -/
theorem scale_acts_alone_complex (V : Matrix (Fin n) (Fin m) ℂ) (u rstar : ℝ) (hrs : 0 < rstar)
    (hr : 0 < ((V * Vᴴ) * (V * Vᴴ)).trace.re) :
    let R := V * Vᴴ
    let R' := ((Real.exp (u / 2) : ℝ) : ℂ) • V * (((Real.exp (u / 2) : ℝ) : ℂ) • V)ᴴ
    let r := Real.sqrt ((R * R).trace.re)
    let r' := Real.sqrt ((R' * R').trace.re)
    R' = ((Real.exp u : ℝ) : ℂ) • R ∧ r' = Real.exp u * r ∧
      ((1 / r' : ℝ) : ℂ) • R' = ((1 / r : ℝ) : ℂ) • R ∧
      Real.log (r' / rstar) = Real.log (r / rstar) + u := by
  intro R R' r r'
  have he : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hR' : R' = ((Real.exp u : ℝ) : ℂ) • R := by
    simp only [R', R, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, he]
  have hrpos : 0 < r := Real.sqrt_pos.mpr hr
  have hr' : r' = Real.exp u * r := by
    simp only [r', r]
    rw [hR']
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos u).le]
  refine ⟨hR', hr', ?_, ?_⟩
  · rw [hr', hR', smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have := (Real.exp_pos u).ne'
    field_simp
  · rw [hr', mul_div_assoc, Real.log_mul (Real.exp_pos u).ne' (div_pos hrpos hrs).ne',
      Real.log_exp]
    ring

end ComplexAggregate

/-! ## I.09.T02 (2) and I.09.P01: criteria of positivity by the eigenvalues -/

section ShiftCriteria

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The product of a vector with its conjugate is the sum of the squared moduli of its
components. -/
private theorem star_dotProduct_self_eq_sum_sq (v : ι → 𝕜) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

omit [DecidableEq ι] in
/-- A non-zero vector has a positive sum of squared moduli. -/
private theorem sum_norm_sq_pos {v : ι → 𝕜} (hv : v ≠ 0) : 0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

omit [Fintype ι] in
/-- A self-adjoint matrix plus a real multiple of the identity is self-adjoint. -/
private theorem shift_isHermitian (x : Matrix ι ι 𝕜) (hx : x.IsHermitian) (c : ℝ) :
    (x + (c : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian := by
  refine hx.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- The quadratic form of `x + c · 1` on an eigenvector of `x` with the value `μ`. -/
private theorem shift_form (x : Matrix ι ι 𝕜) (c μ : ℝ) (v : ι → 𝕜)
    (hxv : x *ᵥ v = (μ : 𝕜) • v) :
    star v ⬝ᵥ ((x + (c : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ v)
      = (((μ + c) * ∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hxv, ← add_smul,
    dotProduct_smul, star_dotProduct_self_eq_sum_sq, smul_eq_mul]
  push_cast
  ring

/-- **I.09.T02 (2)**, the criterion of positivity, for real symmetric and for complex self-adjoint
`x` alike: the matrix `x + c · 1` is positive semidefinite exactly when every eigenvalue of `x` is
at least `−c`. With `c = √((1 − Tr x²)/n)` this is the criterion for `Q(x)`. -/
theorem shifted_posSemidef_iff_eigenvalues_general (x : Matrix ι ι 𝕜) (hx : x.IsHermitian)
    (c : ℝ) :
    (x + (c : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef ↔
      ∀ (μ : ℝ) (v : ι → 𝕜), v ≠ 0 → x *ᵥ v = (μ : 𝕜) • v → -c ≤ μ := by
  have hM := shift_isHermitian x hx c
  constructor
  · intro hps μ v hv hxv
    have h := hps.dotProduct_mulVec_nonneg v
    rw [shift_form x c μ v hxv] at h
    have h' : 0 ≤ (μ + c) * ∑ i, ‖v i‖ ^ 2 := by exact_mod_cast h
    have hpos := sum_norm_sq_pos hv
    nlinarith
  · intro h
    rw [hM.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have hv := hM.mulVec_eigenvectorBasis i
    have hne : (⇑(hM.eigenvectorBasis i) : ι → 𝕜) ≠ 0 := by
      intro h0
      apply hM.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hxv : x *ᵥ ⇑(hM.eigenvectorBasis i)
        = ((hM.eigenvalues i - c : ℝ) : 𝕜) • (⇑(hM.eigenvectorBasis i) : ι → 𝕜) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
      push_cast
      rw [sub_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) (hM.eigenvalues i), ← hv,
        add_sub_cancel_right]
    have := h _ _ hne hxv
    simp only [Pi.zero_apply]
    linarith

/-- **I.09.P01**, the criterion for positive definiteness: for a self-adjoint `x`, real or
complex, the matrix `x + c · 1` is positive definite exactly when every eigenvalue of `x` is
greater than `−c`. -/
theorem shifted_posDef_iff_eigenvalues_general (x : Matrix ι ι 𝕜) (hx : x.IsHermitian) (c : ℝ) :
    (x + (c : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef ↔
      ∀ (μ : ℝ) (v : ι → 𝕜), v ≠ 0 → x *ᵥ v = (μ : 𝕜) • v → -c < μ := by
  have hM := shift_isHermitian x hx c
  constructor
  · intro hpd μ v hv hxv
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    rw [shift_form x c μ v hxv] at h
    have h' : 0 < (μ + c) * ∑ i, ‖v i‖ ^ 2 := by exact_mod_cast h
    have hpos := sum_norm_sq_pos hv
    nlinarith
  · intro h
    rw [hM.posDef_iff_eigenvalues_pos]
    intro i
    have hv := hM.mulVec_eigenvectorBasis i
    have hne : (⇑(hM.eigenvectorBasis i) : ι → 𝕜) ≠ 0 := by
      intro h0
      apply hM.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hxv : x *ᵥ ⇑(hM.eigenvectorBasis i)
        = ((hM.eigenvalues i - c : ℝ) : 𝕜) • (⇑(hM.eigenvectorBasis i) : ι → 𝕜) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
      push_cast
      rw [sub_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) (hM.eigenvalues i), ← hv,
        add_sub_cancel_right]
    have := h _ _ hne hxv
    linarith

end ShiftCriteria

/-! ## I.09.P01: the domain of the inverse -/

section DomainTwo

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **I.09.P01**, two components, as statements on the matrix `Q(x)`, for real symmetric and for
complex self-adjoint `x` alike: let `x` be the traceless self-adjoint matrix with the entries `a`,
`b`, `b̄`, `−a` (every such matrix has this form), `t = Tr x² = 2(a² + |b|²) ≤ 1`, and
`Q(x) = x + √((1 − t)/2) · 1`. Then `Q(x)` is positive definite exactly for `t < 1/2`, positive
semidefinite exactly for `t ≤ 1/2`, and on the boundary `t = 1/2` it is a rank-one aggregate: the
aggregate `w wᴴ` of one non-zero local vector `w`. -/
theorem model_domain_two_matrix (a : ℝ) (b : 𝕜) (h : 2 * (a ^ 2 + ‖b‖ ^ 2) ≤ 1) :
    let x : Matrix (Fin 2) (Fin 2) 𝕜 := !![(a : 𝕜), b; (starRingEnd 𝕜) b, -(a : 𝕜)]
    let t : ℝ := 2 * (a ^ 2 + ‖b‖ ^ 2)
    let Q := x + ((Real.sqrt ((1 - t) / 2) : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    x.IsHermitian ∧ x.trace = 0 ∧ (x * x).trace = (t : 𝕜) ∧
      (Q.PosDef ↔ t < 1 / 2) ∧ (Q.PosSemidef ↔ t ≤ 1 / 2) ∧
      (t = 1 / 2 → ∃ w : Fin 2 → 𝕜, w ≠ 0 ∧ Q = Matrix.vecMulVec w (star w)) := by
  intro x t Q
  have hbb : b * (starRingEnd 𝕜) b = ((‖b‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.mul_conj]; push_cast; rfl
  have hbb' : (starRingEnd 𝕜) b * b = ((‖b‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.conj_mul]; push_cast; rfl
  have hxx : x * x = ((a ^ 2 + ‖b‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, Matrix.mul_apply, Fin.sum_univ_two, hbb, hbb'] <;> ring
  have hx : x.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.conjTranspose_apply]
  have htr : x.trace = 0 := by simp [x, Matrix.trace, Fin.sum_univ_two]
  have htt : (x * x).trace = (t : 𝕜) := by
    rw [hxx, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul, t]
    push_cast
    ring
  set m : ℝ := a ^ 2 + ‖b‖ ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have htm : t = 2 * m := rfl
  set c := Real.sqrt ((1 - t) / 2) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * c = (1 - 2 * m) / 2 := by
    rw [hcdef, Real.mul_self_sqrt (by rw [htm]; linarith), htm]
  -- every eigenvalue of `x` has square `m`
  have heig : ∀ (μ : ℝ) (v : Fin 2 → 𝕜), v ≠ 0 → x *ᵥ v = (μ : 𝕜) • v → m = μ * μ := by
    intro μ v hv hxv
    have h2 : ((m : ℝ) : 𝕜) • v = ((μ * μ : ℝ) : 𝕜) • v := by
      calc ((m : ℝ) : 𝕜) • v = (x * x) *ᵥ v := by
            rw [hxx, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = ((μ * μ : ℝ) : 𝕜) • v := by
            rw [← Matrix.mulVec_mulVec, hxv, Matrix.mulVec_smul, hxv, smul_smul]
            push_cast; rfl
    have h4 : (((m - μ * μ : ℝ)) : 𝕜) • v = 0 := by
      push_cast
      push_cast at h2
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h4 with h5 | h5
    · have : m - μ * μ = 0 := by exact_mod_cast h5
      linarith
    · exact absurd h5 hv
  -- for `m > 0` the value `−√m` is an eigenvalue
  have hlow : 0 < m → ∃ v : Fin 2 → 𝕜, v ≠ 0 ∧ x *ᵥ v = ((-Real.sqrt m : ℝ) : 𝕜) • v := by
    intro hmpos
    set r := Real.sqrt m with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hmpos
    have hrr : r * r = m := Real.mul_self_sqrt hmpos.le
    have hid : x * (x - (r : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))
        = ((-r : ℝ) : 𝕜) • (x - (r : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
      rw [Matrix.mul_sub, hxx, Matrix.mul_smul, Matrix.mul_one, ← hrr, smul_sub, smul_smul]
      push_cast
      rw [neg_smul, neg_mul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hne : x - (r : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      have h11 := congrFun (congrFun h0 1) 1
      simp only [x, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        at h00 h11
      have e0 : ((a - r : ℝ) : 𝕜) = 0 := by push_cast; exact h00
      have e1 : ((-a - r : ℝ) : 𝕜) = 0 := by push_cast; exact h11
      have e0' : a - r = 0 := by exact_mod_cast e0
      have e1' : -a - r = 0 := by exact_mod_cast e1
      linarith
    have hex : ∃ e : Fin 2 → 𝕜, (x - (r : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) *ᵥ e ≠ 0 := by
      by_contra hcon
      apply hne
      ext i j
      have := congrFun (not_not.mp (not_exists.mp hcon (Pi.single j 1))) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨e, he⟩ := hex
    exact ⟨_, he, by rw [Matrix.mulVec_mulVec, hid, Matrix.smul_mulVec]⟩
  have hsq : ∀ μ : ℝ, m = μ * μ → -Real.sqrt m ≤ μ := by
    intro μ hμ
    have : Real.sqrt m = |μ| := by rw [hμ]; exact Real.sqrt_mul_self_eq_abs μ
    rw [this]; exact neg_abs_le μ
  have hroot : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0
  refine ⟨hx, htr, htt, ?_, ?_, ?_⟩
  · rw [shifted_posDef_iff_eigenvalues_general x hx c, htm]
    constructor
    · intro hall
      rcases hm0.eq_or_lt with h0 | hmpos
      · rw [← h0]; norm_num
      · obtain ⟨v, hv, hxv⟩ := hlow hmpos
        have := hall _ v hv hxv
        nlinarith [Real.sqrt_nonneg m]
    · intro hlt μ v hv hxv
      have h1 := hsq μ (heig μ v hv hxv)
      have : Real.sqrt m < c := by
        by_contra hcon
        nlinarith [Real.sqrt_nonneg m, not_lt.mp hcon]
      linarith
  · rw [shifted_posSemidef_iff_eigenvalues_general x hx c, htm]
    constructor
    · intro hall
      rcases hm0.eq_or_lt with h0 | hmpos
      · rw [← h0]; norm_num
      · obtain ⟨v, hv, hxv⟩ := hlow hmpos
        have := hall _ v hv hxv
        nlinarith [Real.sqrt_nonneg m]
    · intro hle μ v hv hxv
      have h1 := hsq μ (heig μ v hv hxv)
      have : Real.sqrt m ≤ c := by
        by_contra hcon
        nlinarith [Real.sqrt_nonneg m, not_le.mp hcon]
      linarith
  · intro ht
    have hm4 : m = 1 / 4 := by rw [htm] at ht; linarith
    have hc2 : c = 1 / 2 := by
      have : c * c = 1 / 4 := by rw [hcc, hm4]; norm_num
      nlinarith
    have hQ : Q = !![((a + 1 / 2 : ℝ) : 𝕜), b; (starRingEnd 𝕜) b, ((1 / 2 - a : ℝ) : 𝕜)] := by
      have hQc : Q = x + ((c : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := rfl
      rw [hQc, hc2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [x]
      ring
    have hb2 : ‖b‖ ^ 2 = (a + 1 / 2) * (1 / 2 - a) := by rw [hm] at hm4; nlinarith
    rcases (le_or_gt (a + 1 / 2) 0) with hp | hp
    · -- then `a = −1/2` and `b = 0`
      have hnn : 0 ≤ ‖b‖ ^ 2 := by positivity
      have ha : a = -(1 / 2) := by nlinarith
      have hb : b = 0 := by
        have : ‖b‖ ^ 2 = 0 := by rw [hb2, ha]; norm_num
        simpa using this
      refine ⟨![0, 1], ?_, ?_⟩
      · intro h0; simpa using congrFun h0 1
      · rw [hQ, ha, hb]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
        push_cast; ring
    · set p := Real.sqrt (a + 1 / 2) with hpdef
      have hppos : 0 < p := Real.sqrt_pos.mpr hp
      have hpp : p * p = a + 1 / 2 := Real.mul_self_sqrt hp.le
      have hpK : (p : 𝕜) ≠ 0 := by exact_mod_cast hppos.ne'
      refine ⟨![(p : 𝕜), (starRingEnd 𝕜) b / (p : 𝕜)], ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
        exact hpK this
      · rw [hQ]
        have hq : ((1 / 2 - a : ℝ) : 𝕜) = (starRingEnd 𝕜) b / (p : 𝕜) * (b / (p : 𝕜)) := by
          have : (1 / 2 - a : ℝ) = ‖b‖ ^ 2 / (p * p) := by
            rw [hb2, hpp]; exact (mul_div_cancel_left₀ _ hp.ne').symm
          rw [this, div_mul_div_comm, hbb']
          push_cast; rfl
        have hp0 : ((a + 1 / 2 : ℝ) : 𝕜) = (p : 𝕜) * (p : 𝕜) := by
          rw [← hpp]; push_cast; rfl
        ext i j
        fin_cases i <;> fin_cases j
        · simp [Matrix.vecMulVec_apply]; rw [← hp0]; push_cast; ring
        · simp [Matrix.vecMulVec_apply]; field_simp
        · simp [Matrix.vecMulVec_apply]; field_simp
        · simp [Matrix.vecMulVec_apply]; rw [← hq]; push_cast; ring

end DomainTwo

section DomainThree

open Matrix

/-- The facts used on a diagonal matrix `diag(u, v, w)` with `u + v + w = 0` and
`u² + v² + w² = 3/5`. -/
private theorem diagonal_three_facts (c : Matrix (Fin 3) (Fin 3) ℝ) (u v w : ℝ)
    (h0 : u + v + w = 0) (h2 : u ^ 2 + v ^ 2 + w ^ 2 = 3 / 5) :
    (Matrix.diagonal ![u, v, w]).IsSymm ∧ (Matrix.diagonal ![u, v, w]).trace = 0 ∧
      (Matrix.diagonal ![u, v, w] * Matrix.diagonal ![u, v, w]).trace ≤ 1 ∧
      ((Matrix.diagonal ![u, v, w]
          + Real.sqrt ((1 - (Matrix.diagonal ![u, v, w] * Matrix.diagonal ![u, v, w]).trace)
            / (3 : ℕ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef
        ↔ 0 ≤ u + Real.sqrt (2 / 15) ∧ 0 ≤ v + Real.sqrt (2 / 15) ∧ 0 ≤ w + Real.sqrt (2 / 15)) ∧
      ((Matrix.diagonal ![u, v, w] - c)ᵀ * (Matrix.diagonal ![u, v, w] - c)).trace
        = 3 / 5 - 2 * (c 0 0 * u + c 1 1 * v + c 2 2 * w) + (cᵀ * c).trace := by
  have htr2 : (Matrix.diagonal ![u, v, w] * Matrix.diagonal ![u, v, w]).trace = 3 / 5 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
    rw [← h2]; ring
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    simpa using h0
  · rw [htr2]; norm_num
  · rw [htr2]
    have e : ((1 : ℝ) - 3 / 5) / (3 : ℕ) = 2 / 15 := by norm_num
    rw [e]
    have e2 : Matrix.diagonal ![u, v, w] + Real.sqrt (2 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = Matrix.diagonal fun i => ![u, v, w] i + Real.sqrt (2 / 15) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [e2, Matrix.posSemidef_diagonal_iff]
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · rintro ⟨a, b, d⟩ i
      fin_cases i
      · simpa using a
      · simpa using b
      · simpa using d
  · have e : ∀ i j, (Matrix.diagonal ![u, v, w] - c) i j
        = (if i = j then ![u, v, w] i else 0) - c i j := by
      intro i j; rw [Matrix.sub_apply, Matrix.diagonal_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, e,
      Fin.sum_univ_three]
    simp
    nlinarith

/-- **I.09.P01**, three components, the exclusion of every ball: there are no centre `c` (any real
matrix) and radius such that, among the real traceless symmetric `x` of size three with
`Tr x² ≤ 1`, the matrix `Q(x) = x + √((1 − Tr x²)/3) · 1` is positive semidefinite exactly on the
closed ball `Tr((x − c)ᵀ(x − c)) ≤ ρ`; nor exactly on the open ball. The proof uses the six
matrices `±diag(2, −1, −1)/√10` and those with the entries permuted. -/
theorem model_domain_three_not_any_ball (c : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    (¬ ∀ x : Matrix (Fin 3) (Fin 3) ℝ, x.IsSymm → x.trace = 0 → (x * x).trace ≤ 1 →
        ((x + Real.sqrt ((1 - (x * x).trace) / (3 : ℕ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef
          ↔ ((x - c)ᵀ * (x - c)).trace ≤ ρ)) ∧
    (¬ ∀ x : Matrix (Fin 3) (Fin 3) ℝ, x.IsSymm → x.trace = 0 → (x * x).trace ≤ 1 →
        ((x + Real.sqrt ((1 - (x * x).trace) / (3 : ℕ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef
          ↔ ((x - c)ᵀ * (x - c)).trace < ρ)) := by
  set s : ℝ := 1 / Real.sqrt 10 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hss : s * s = 1 / 10 := by
    rw [hs, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hq1 : s < Real.sqrt (2 / 15) := by
    rw [Real.lt_sqrt hs0.le]; nlinarith
  have hq2 : Real.sqrt (2 / 15) < 2 * s := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have k₁ := diagonal_three_facts c (2 * s) (-s) (-s) (by ring) (by nlinarith)
  have k₂ := diagonal_three_facts c (-s) (2 * s) (-s) (by ring) (by nlinarith)
  have k₃ := diagonal_three_facts c (-s) (-s) (2 * s) (by ring) (by nlinarith)
  have l₁ := diagonal_three_facts c (-(2 * s)) s s (by ring) (by nlinarith)
  have l₂ := diagonal_three_facts c s (-(2 * s)) s (by ring) (by nlinarith)
  have l₃ := diagonal_three_facts c s s (-(2 * s)) (by ring) (by nlinarith)
  have in₁ := k₁.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have in₂ := k₂.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have in₃ := k₃.2.2.2.1.mpr ⟨by linarith, by linarith, by linarith⟩
  have out₁ : ¬ _ := fun h => by have := (l₁.2.2.2.1.mp h).1; linarith
  have out₂ : ¬ _ := fun h => by have := (l₂.2.2.2.1.mp h).2.1; linarith
  have out₃ : ¬ _ := fun h => by have := (l₃.2.2.2.1.mp h).2.2; linarith
  constructor
  · intro h
    have a₁ := (h _ k₁.1 k₁.2.1 k₁.2.2.1).mp in₁
    have a₂ := (h _ k₂.1 k₂.2.1 k₂.2.2.1).mp in₂
    have a₃ := (h _ k₃.1 k₃.2.1 k₃.2.2.1).mp in₃
    have b₁ := fun hb => out₁ ((h _ l₁.1 l₁.2.1 l₁.2.2.1).mpr hb)
    have b₂ := fun hb => out₂ ((h _ l₂.1 l₂.2.1 l₂.2.2.1).mpr hb)
    have b₃ := fun hb => out₃ ((h _ l₃.1 l₃.2.1 l₃.2.2.1).mpr hb)
    rw [k₁.2.2.2.2] at a₁
    rw [k₂.2.2.2.2] at a₂
    rw [k₃.2.2.2.2] at a₃
    rw [l₁.2.2.2.2] at b₁
    have b₁ := not_le.mp b₁
    rw [l₂.2.2.2.2] at b₂
    have b₂ := not_le.mp b₂
    rw [l₃.2.2.2.2] at b₃
    have b₃ := not_le.mp b₃
    linarith
  · intro h
    have a₁ := (h _ k₁.1 k₁.2.1 k₁.2.2.1).mp in₁
    have a₂ := (h _ k₂.1 k₂.2.1 k₂.2.2.1).mp in₂
    have a₃ := (h _ k₃.1 k₃.2.1 k₃.2.2.1).mp in₃
    have b₁ := fun hb => out₁ ((h _ l₁.1 l₁.2.1 l₁.2.2.1).mpr hb)
    have b₂ := fun hb => out₂ ((h _ l₂.1 l₂.2.1 l₂.2.2.1).mpr hb)
    have b₃ := fun hb => out₃ ((h _ l₃.1 l₃.2.1 l₃.2.2.1).mpr hb)
    rw [k₁.2.2.2.2] at a₁
    rw [k₂.2.2.2.2] at a₂
    rw [k₃.2.2.2.2] at a₃
    rw [l₁.2.2.2.2] at b₁
    have b₁ := not_lt.mp b₁
    rw [l₂.2.2.2.2] at b₂
    have b₂ := not_lt.mp b₂
    rw [l₃.2.2.2.2] at b₃
    have b₃ := not_lt.mp b₃
    linarith

end DomainThree

/-! ## I.09.P02: one system that meets the three hypotheses -/

section OneSystem

open Matrix Module AbstractPhysics.AbstractStructure.Action
open AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
open PhaseOne.CoverageFoundationsFurther
open scoped ComplexOrder

/-- **I.09.P02 (1)**, the history: in the reading space `ℝ` the forward increments `[0, ∞)` form a
closed, pointed and total set, and the dimension of the space is one. -/
theorem history_half_line :
    IsClosed (Set.Ici (0 : ℝ)) ∧ (∀ v : ℝ, v ∈ Set.Ici (0 : ℝ) → -v ∈ Set.Ici (0 : ℝ) → v = 0) ∧
      (∀ v : ℝ, v ∈ Set.Ici (0 : ℝ) ∨ -v ∈ Set.Ici (0 : ℝ)) ∧ Module.finrank ℝ ℝ = 1 := by
  refine ⟨isClosed_Ici, fun v h1 h2 => ?_, fun v => ?_, Module.finrank_self ℝ⟩
  · simp only [Set.mem_Ici] at h1 h2; linarith
  · simp only [Set.mem_Ici]
    rcases le_total 0 v with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The matrix of a direction is self-adjoint and traceless. -/
theorem dirMatrix_selfAdjoint_traceless (u : Fin 3 → ℝ) :
    (dirMatrix u).IsHermitian ∧ (dirMatrix u).trace = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dirMatrix, Matrix.conjTranspose_apply]
    ring
  · simp [dirMatrix, Matrix.trace, Fin.sum_univ_two]

/-- **I.09.P02 (2)**, the space of directions: every traceless self-adjoint complex matrix of size
two is `∑ xᵢ σᵢ` for exactly one real `x`. -/
theorem traceless_selfAdjoint_is_direction (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian)
    (htr : X.trace = 0) : ∃! u : Fin 3 → ℝ, X = dirMatrix u := by
  have form := traceless_selfAdjoint_two_form X hX htr
  have e00 : X 0 0 = ((X 0 0).re : ℂ) := by
    have := congrFun (congrFun form 0) 0
    simpa using this
  have e10 : X 1 0 = (starRingEnd ℂ) (X 0 1) := by
    have := congrFun (congrFun form 1) 0
    simpa using this
  have e11 : X 1 1 = -((X 0 0).re : ℂ) := by
    have := congrFun (congrFun form 1) 1
    simpa using this
  have hre : (X 1 0).re = (X 0 1).re := by rw [e10]; simp
  have him : (X 1 0).im = -(X 0 1).im := by rw [e10]; simp
  have him00 : (X 0 0).im = 0 := by
    have := congrArg Complex.im e00
    simpa using this
  have hmain : X = dirMatrix ![(X 1 0).re, (X 1 0).im, (X 0 0).re] := by
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [dirMatrix, him00]
    · apply Complex.ext <;> simp [dirMatrix, hre, him]
    · apply Complex.ext <;> simp [dirMatrix]
    · apply Complex.ext <;> simp [dirMatrix, e11]
  exact ⟨_, hmain, fun v hv => dirMatrix_injective (hv.symm.trans hmain)⟩

/-- **I.09.P02 (2)**, the dimension: the traceless self-adjoint complex matrices of size two form
a real space of dimension three. -/
theorem directions_dimension_three :
    ∃ W : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X, X ∈ W ↔ X.IsHermitian ∧ X.trace = 0) ∧ Module.finrank ℝ W = 3 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := dirMatrix
      map_add' := fun u v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix] <;> ring
      map_smul' := fun r u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix] <;> ring }
  refine ⟨LinearMap.range L, fun X => ?_, ?_⟩
  · constructor
    · rintro ⟨u, rfl⟩
      exact dirMatrix_selfAdjoint_traceless u
    · rintro ⟨hX, htr⟩
      obtain ⟨u, hu, _⟩ := traceless_selfAdjoint_is_direction X hX htr
      exact ⟨u, hu.symm⟩
  · have hinj : Function.Injective L := dirMatrix_injective
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- **I.09.P02 (2)**, the inner product: `½ Tr(XY)` is the inner product of the coordinates. -/
theorem directions_inner_product (u v : Fin 3 → ℝ) :
    (1 / 2 : ℂ) * (dirMatrix u * dirMatrix v).trace = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  rw [dirMatrix_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    (dirMatrix_selfAdjoint_traceless _).2, Matrix.trace_one]
  simp
  ring

/-- **I.09.P02 (2)**, the operation `B(X, Y) = [X, Y]/2i`: on the matrices of two directions it is
the matrix of their cross product, so it takes values in the same space and is the cross product in
coordinates; it is additive and homogeneous over the real numbers in each argument, alternating,
and not zero. -/
theorem bracket_operation_on_directions :
    let B : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun X Y => (1 / (2 * Complex.I)) • (X * Y - Y * X)
    (∀ u v : Fin 3 → ℝ, B (dirMatrix u) (dirMatrix v) = dirMatrix (u ⨯₃ v)) ∧
      (∀ X X' Y, B (X + X') Y = B X Y + B X' Y) ∧ (∀ X Y Y', B X (Y + Y') = B X Y + B X Y') ∧
      (∀ (r : ℝ) X Y, B ((r : ℂ) • X) Y = (r : ℂ) • B X Y) ∧
      (∀ (r : ℝ) X Y, B X ((r : ℂ) • Y) = (r : ℂ) • B X Y) ∧ (∀ X, B X X = 0) ∧
      B (dirMatrix ![1, 0, 0]) (dirMatrix ![0, 1, 0]) = dirMatrix ![0, 0, 1] ∧
      dirMatrix ![0, 0, 1] ≠ 0 := by
  intro B
  have hB : ∀ u v : Fin 3 → ℝ, B (dirMatrix u) (dirMatrix v) = dirMatrix (u ⨯₃ v) := by
    intro u v
    simp only [B]
    rw [dirMatrix_bracket, smul_smul]
    have : (1 / (2 * Complex.I)) * (2 * Complex.I) = 1 := by
      field_simp
    rw [this, one_smul]
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y; simp only [B]; rw [← smul_add]; congr 1; noncomm_ring
  · intro X Y Y'; simp only [B]; rw [← smul_add]; congr 1; noncomm_ring
  · intro r X Y
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    rw [smul_comm]
  · intro r X Y
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    rw [smul_comm]
  · intro X; simp [B]
  · rw [hB]
    congr 1
    ext i; fin_cases i <;> simp [cross_apply]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [dirMatrix] at this

/-- **I.09.P02 (2)**, the equivariance: for every unitary `U`, conjugation by `U` keeps the space
of the traceless self-adjoint matrices, and `B(U X Uᴴ, U Y Uᴴ) = U B(X, Y) Uᴴ` for all matrices
`X`, `Y`. (No condition on the determinant is needed for this.) -/
theorem bracket_operation_equivariant (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X.IsHermitian → X.trace = 0 → (U * X * Uᴴ).IsHermitian ∧ (U * X * Uᴴ).trace = 0) ∧
      (1 / (2 * Complex.I)) • ((U * X * Uᴴ) * (U * Y * Uᴴ) - (U * Y * Uᴴ) * (U * X * Uᴴ))
        = U * ((1 / (2 * Complex.I)) • (X * Y - Y * X)) * Uᴴ := by
  constructor
  · intro hX htr
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, htr]
  · have e : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
      intro A B
      calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (A * B) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- **I.09.P02 (2)**, the hypothesis of Theorem X in coordinates: the cross product on `ℝ³` is
alternating, not zero, and equivariant under every rotation. -/
theorem cross_product_meets_hypothesis_X :
    (∀ u : Fin 3 → ℝ, crossProduct u u = 0) ∧
      (crossProduct : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0 ∧
      ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
        ∀ u v, crossProduct (R *ᵥ u) (R *ᵥ v) = R *ᵥ crossProduct u v := by
  refine ⟨cross_self, ?_, fun R hR hdet u v => cross_equivariant R hR hdet u v⟩
  intro h
  have := congrFun (congrArg (fun B => B ![1, 0, 0] ![0, 1, 0]) h) 2
  simp [cross_apply] at this

/-- **I.09.P02 (3)**, one block: the three matrices `σᵢ` have no common invariant subspace other
than zero and the whole space. -/
theorem direction_matrices_irreducible (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ i : Fin 3, ∀ w ∈ W, dirMatrix (Pi.single i 1) *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
  have hlt : Module.finrank ℂ W < Module.finrank ℂ (Fin 2 → ℂ) :=
    Submodule.finrank_lt htop
  rw [Module.finrank_fin_fun] at hlt
  have hle : Module.finrank ℂ W ≤ 1 := by omega
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.mp hle
  obtain ⟨cw, hcw⟩ := hv₀ ⟨w, hwW⟩
  have hcw' : cw • (v₀ : Fin 2 → ℂ) = w := congrArg Subtype.val hcw
  have hcw0 : cw ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hcw'; exact hw0 hcw'.symm
  have heig : ∀ i : Fin 3, ∃ a : ℂ, dirMatrix (Pi.single i 1) *ᵥ w = a • w := by
    intro i
    obtain ⟨c, hc⟩ := hv₀ ⟨_, hW i w hwW⟩
    have hc' : c • (v₀ : Fin 2 → ℂ) = dirMatrix (Pi.single i 1) *ᵥ w := congrArg Subtype.val hc
    refine ⟨c / cw, ?_⟩
    rw [← hc', ← hcw', smul_smul, div_mul_cancel₀ _ hcw0]
  obtain ⟨a, ha⟩ := heig 0
  obtain ⟨b, hb⟩ := heig 2
  have hcross : (Pi.single (0 : Fin 3) (1 : ℝ)) ⨯₃ (Pi.single (2 : Fin 3) (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [cross_apply] at this
  exact hw0 (no_common_eigenvector_of_directions _ _ hcross w a b ha hb)

/-- **I.09.P02 (3)**, the conclusion of Theorem S for the block: a self-adjoint matrix that
commutes with the three matrices `σᵢ` is a real multiple of the identity. -/
theorem block_central_direction (Z : Matrix (Fin 2) (Fin 2) ℂ) (hZ : Zᴴ = Z)
    (hcomm : ∀ i : Fin 3, dirMatrix (Pi.single i 1) * Z = Z * dirMatrix (Pi.single i 1)) :
    ∃ c : ℝ, Z = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine theorem_S_irreducible (by norm_num)
    (Set.range fun i : Fin 3 => dirMatrix (Pi.single i 1)) (fun W hW => ?_) Z hZ ?_
  · exact direction_matrices_irreducible W fun i w hw => hW _ ⟨i, rfl⟩ w hw
  · rintro A ⟨i, rfl⟩
    exact hcomm i

/-- **I.09.P02 (4)**, the readings: a positive semidefinite form `Q` of the block with
`Tr Q² = 1` has a traceless self-adjoint part `x` with `Tr x² ≤ 1`, and it is recovered from `x`
by the inverse reading of I.09.T02: `Q = x + √((1 − Tr x²)/2) · 1`. -/
theorem block_reading_recovered (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.PosSemidef)
    (h1 : (Q * Q).trace = 1) :
    let x := Q - (Q.trace / (2 : ℕ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    x.IsHermitian ∧ x.trace = 0 ∧ (x * x).trace.re ≤ 1 ∧
      Q = x + ((Real.sqrt ((1 - (x * x).trace.re) / (2 : ℕ)) : ℝ) : ℂ) • 1 := by
  intro x
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have key := model_readings_inverted_complex (n := 2) (by norm_num) Q hQ hQ0 1 one_pos
  have hr : Real.sqrt ((Q * Q).trace.re) = 1 := by rw [h1]; simp
  simp only [hr, div_one, Complex.ofReal_one, one_smul, Real.log_one, Real.exp_zero, mul_one]
    at key
  exact ⟨key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.2⟩

end OneSystem

/-! ## I.17.C02: the average over time -/

section TimeAverageLimit

open Matrix Filter Topology PhaseOne AbstractPhysics.AbstractStructure.Statistics

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

omit [DecidableEq n] in
/-- **I.17.C02**, that the average over time is `∑ P_E ρ P_E`: for the evolution in its spectral
form, `U(t) = ∑ e^{−iEt} P_E` with distinct real values `E`, every entry of the mean over `[0, T]` of
the evolved matrix `U(t) ρ U(t)ᴴ = (∑ e^{−iEt} P_E) ρ (∑ e^{iEt} P_E)` tends, as `T → ∞`, to the
entry of `∑ P_E ρ P_E`. No property of the `P_E` is used. -/
theorem time_average_tendsto_dephase (P : ι → Matrix n n ℂ) (E : ι → ℝ)
    (hE : Function.Injective E) (ρ : Matrix n n ℂ) (a b : n) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        ((∑ i, Complex.exp (-(Complex.I * E i * t)) • P i) * ρ
          * (∑ j, Complex.exp (Complex.I * E j * t) • P j)) a b)
      atTop (𝓝 (dephase P ρ a b)) := by
  have h1 : ∀ t : ℝ, ((∑ i, Complex.exp (-(Complex.I * E i * t)) • P i) * ρ
        * (∑ j, Complex.exp (Complex.I * E j * t) • P j)) a b
      = ∑ x : ι × ι, Complex.exp (Complex.I * ((E x.2 - E x.1 : ℝ) : ℂ) * t)
          * (P x.1 * ρ * P x.2) a b := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 : ∀ T : ℝ, (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        ((∑ i, Complex.exp (-(Complex.I * E i * t)) • P i) * ρ
          * (∑ j, Complex.exp (Complex.I * E j * t) • P j)) a b
      = ∑ x : ι × ι, timeMean (E x.2 - E x.1) T * (P x.1 * ρ * P x.2) a b := by
    intro T
    simp_rw [h1]
    have hint : ∀ x ∈ (Finset.univ : Finset (ι × ι)), IntervalIntegrable
        (fun t : ℝ => Complex.exp (Complex.I * ((E x.2 - E x.1 : ℝ) : ℂ) * t)
          * (P x.1 * ρ * P x.2) a b) MeasureTheory.volume 0 T := fun x _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const, timeMean]
    ring
  simp_rw [h2]
  have hd : dephase P ρ a b
      = ∑ x : ι × ι, (if x.1 = x.2 then (1 : ℂ) else 0) * (P x.1 * ρ * P x.2) a b := by
    rw [Fintype.sum_prod_type]
    simp [dephase, Matrix.sum_apply]
  rw [hd]
  refine tendsto_finsetSum _ fun x _ => ?_
  refine Tendsto.mul_const _ ?_
  by_cases hij : x.1 = x.2
  · simp only [hij, ↓reduceIte, sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with T hT
    exact (timeMean_zero T hT).symm
  · simp only [hij, ↓reduceIte]
    exact tendsto_timeMean _ (sub_ne_zero.mpr fun h => hij (hE h).symm)

end TimeAverageLimit

/-! ## I.17.C01: the second mode, and the partial sums -/

section MixtureSeries

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory Filter Topology

/-- **I.17.C01**, the summability of the series of `C₂` in a diagonal mixture: when the mean
occupation of the second mode is finite, `∑ p_{nm} (m + 1) < ∞`, the series with the terms
`p_{nm} (m + 1)` times a phase is summable. -/
theorem mixture_two_point_second_summable (p : ℕ × ℕ → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : Summable fun x : ℕ × ℕ => p x * (x.2 + 1)) (θ : ℕ × ℕ → ℝ) :
    Summable fun x : ℕ × ℕ => (p x : ℂ) * ((x.2 : ℂ) + 1) * Complex.exp (θ x * Complex.I) := by
  refine Summable.of_norm ?_
  convert h using 2 with x
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hp x)]
  congr 1
  have : ((x.2 : ℂ) + 1) = ((x.2 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]; push_cast; ring

/-- **I.17.C01**, the divergence of the partial sums: for the weights `(j + 1)⁻³` on the
occupations `n = m = j`, when `g θ` is an integer multiple of `π` (with `θ = 0` or not) the terms
of the series of `D` are the terms `1/(j + 1)` of the harmonic series times one common phase, and
the partial sums of the series have no limit. -/
theorem mixture_four_point_partial_sums_diverge (ε₁ ε₂ g θ : ℝ) (m : ℤ)
    (h : g * θ = m * Real.pi) :
    (∀ j : ℕ, ((1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) * (((j : ℂ) + 1) * ((j : ℂ) + 1))
        * ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1)))
      = ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * ph (θ * (ε₁ + ε₂ + g))) ∧
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
        ((1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) * (((j : ℂ) + 1) * ((j : ℂ) + 1))
          * ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1)))) atTop (𝓝 L) := by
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
  have hterm : ∀ j : ℕ, ((1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) * (((j : ℂ) + 1) * ((j : ℂ) + 1))
        * ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1)))
      = ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * ph (θ * (ε₁ + ε₂ + g)) := by
    intro j
    rw [hph j]
    congr 1
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast this
    push_cast
    field_simp
  refine ⟨hterm, ?_⟩
  rintro ⟨L, hL⟩
  set c := ph (θ * (ε₁ + ε₂ + g)) with hc
  have hc0 : c ≠ 0 := by rw [hc]; unfold ph; exact Complex.exp_ne_zero _
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N,
        ((1 / ((j : ℝ) + 1) ^ 3 : ℝ) : ℂ) * (((j : ℂ) + 1) * ((j : ℂ) + 1))
          * ph (θ * (ε₁ + ε₂ + g * ((j : ℝ) + (j : ℝ) + 1)))
      = ((∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * c := by
    intro N
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul]
    push_cast
    rfl
  simp_rw [hsum] at hL
  have hL' : Tendsto (fun N : ℕ => ((∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝 (L * c⁻¹)) := by
    have := hL.mul_const c⁻¹
    refine this.congr fun N => ?_
    rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  have hre : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) atTop
      (𝓝 (L * c⁻¹).re) := by
    have := (Complex.continuous_re.tendsto _).comp hL'
    exact this.congr fun N => Complex.ofReal_re _
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop _ hre

end MixtureSeries

/-! ## I.04.T06: the radial integral on a star-shaped region -/

section RadialIntegral

open Set Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **I.04.T06**, the general statement: let `α` be a differentiable closed form (its derivative
is symmetric) on an open region `U` that is star-shaped about `c₀ ∈ U`, on any real normed space.
Then the radial integral `S[c] = ∫₀¹ α_{c₀ + τ(c − c₀)}(c − c₀) dτ` is an action for it:
`dS = α` at every point of `U`. Differentiability of `α` on `U` is assumed, which class `C¹`
implies; continuity of the derivative is not needed. -/
theorem radial_integral_is_action (U : Set E) (hU : IsOpen U) (c₀ : E) (hc₀ : c₀ ∈ U)
    (hstar : StarConvex ℝ c₀ U) (α : E → E →L[ℝ] ℝ) (hα : DifferentiableOn ℝ α U)
    (hclosed : ∀ x ∈ U, ∀ u v, fderiv ℝ α x u v = fderiv ℝ α x v u) (c : E) (hc : c ∈ U) :
    HasFDerivAt (fun x : E => ∫ τ in (0 : ℝ)..1, α (c₀ + τ • (x - c₀)) (x - c₀)) (α c) c := by
  -- a neighbourhood of the segment from `c₀` to `c` inside `U`
  have hK : IsCompact (segment ℝ c₀ c) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU (hstar.segment_subset hc)
  -- the convex set spanned by `c₀` and a ball about `c`
  set s : Set E := convexHull ℝ (insert c₀ (ball c δ)) with hs
  have hsconv : Convex ℝ s := convex_convexHull ℝ _
  have hc₀s : c₀ ∈ s := subset_convexHull ℝ _ (mem_insert _ _)
  have hballs : ball c δ ⊆ s := fun x hx => subset_convexHull ℝ _ (mem_insert_of_mem _ hx)
  have hcs : c ∈ s := hballs (mem_ball_self hδ)
  have hsnhds : s ∈ nhds c := Filter.mem_of_superset (ball_mem_nhds c hδ) hballs
  have hsU : s ⊆ U := by
    intro y hy
    rw [hs, convexHull_insert ⟨c, mem_ball_self hδ⟩, (convex_ball c δ).convexHull_eq,
      mem_convexJoin] at hy
    obtain ⟨a, ha, x, hx, hyx⟩ := hy
    rw [mem_singleton_iff] at ha
    subst ha
    rw [segment_eq_image'] at hyx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hyx
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨a + t • (c - a), ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · have e : a + t • (x - a) - (a + t • (c - a)) = t • (x - c) := by
        rw [smul_sub, smul_sub, smul_sub]; abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht0]
      have hxc : ‖x - c‖ < δ := by rwa [mem_ball, dist_eq_norm] at hx
      calc t * ‖x - c‖ ≤ 1 * ‖x - c‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ < δ := by rwa [one_mul]
  have hω : ∀ x ∈ s, HasFDerivWithinAt α (fderiv ℝ α x) s x := fun x hx =>
    ((hα x (hsU hx)).differentiableAt (hU.mem_nhds (hsU hx))).hasFDerivAt.hasFDerivWithinAt
  have key := (hsconv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (𝕜 := ℝ) (ω := α) (dω := fun x => fderiv ℝ α x) hω
    (fun a ha x _ y _ => hclosed a (hsU ha) x y) hc₀s hcs).hasFDerivAt hsnhds
  have e : (fun x : E => ∫ τ in (0 : ℝ)..1, α (c₀ + τ • (x - c₀)) (x - c₀))
      = fun x : E => ∫ᶜ y in Path.segment c₀ x, α y := by
    funext x
    rw [curveIntegral_segment]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [AffineMap.lineMap_apply_module']
    rw [add_comm]
  rw [e]
  exact key

/-- **I.04.T06**, uniqueness up to a constant: two functions with differential `α` at every point
of an open region that is star-shaped about one of its points differ there by a constant. -/
theorem action_unique_up_to_constant (U : Set E) (hU : IsOpen U) (c₀ : E) (hc₀ : c₀ ∈ U)
    (hstar : StarConvex ℝ c₀ U) (α : E → E →L[ℝ] ℝ) (S S' : E → ℝ)
    (hS : ∀ c ∈ U, HasFDerivAt S (α c) c) (hS' : ∀ c ∈ U, HasFDerivAt S' (α c) c) :
    ∃ a : ℝ, ∀ c ∈ U, S c = S' c + a := by
  have hpre : IsPreconnected U := (hstar.isPathConnected hc₀).isConnected.isPreconnected
  obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq (𝕜 := ℝ) hpre
    (fun c hc => (hS c hc).differentiableAt.differentiableWithinAt)
    (fun c hc => (hS' c hc).differentiableAt.differentiableWithinAt)
    (fun c hc => by rw [(hS c hc).fderiv, (hS' c hc).fderiv])
  exact ⟨a, fun c hc => ha hc⟩

end RadialIntegral

/-! ## I.04.X02: the angle on the cut plane -/

section CutPlane

open Complex Filter Topology

/-- **I.04.X02**, the last sentence: on the plane cut along the half-line of the non-positive `x`
the angle is an action for the form `(−y dx + x dy)/(x² + y²)`: at every point with `x > 0` or
`y ≠ 0` its differential is that form. -/
theorem angle_is_action_on_cut_plane (p : ℝ × ℝ) (hp : 0 < p.1 ∨ p.2 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ => Complex.arg ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      ((-p.2 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (p.1 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    + (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I)
  have hL : ∀ q : ℝ × ℝ, L q = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
    intro q; simp [L]
  set z : ℂ := L p with hz
  have hre : z.re = p.1 := by rw [hz, hL]; simp
  have him : z.im = p.2 := by rw [hz, hL]; simp
  have hslit : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, hre, him]; exact hp
  have h1 : HasFDerivAt (Complex.log ∘ ⇑L) ((z⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp L) p :=
    (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp p L.hasFDerivAt
  have h2 := Complex.imCLM.hasFDerivAt.comp p h1
  have e : (fun q : ℝ × ℝ => Complex.arg ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      = (⇑Complex.imCLM) ∘ (Complex.log ∘ ⇑L) := by
    funext q; simp [Complex.log_im, hL]
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hns : Complex.normSq z = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.normSq_apply, hre, him]; ring
  simp [hL, Complex.inv_re, Complex.inv_im, hre, him, hns]
  ring

/-- **I.04.X02**, the jump across the cut: at a point of the cut, `x < 0` and `y = 0`, the angle
tends to `π` from the side `y ≥ 0` and to `−π` from the side `y < 0`; the difference is the
period `2π`. -/
theorem angle_jumps_by_period_across_cut (z : ℂ) (hre : z.re < 0) (him : z.im = 0) :
    Tendsto Complex.arg (𝓝[{w : ℂ | 0 ≤ w.im}] z) (𝓝 Real.pi) ∧
      Tendsto Complex.arg (𝓝[{w : ℂ | w.im < 0}] z) (𝓝 (-Real.pi)) ∧
      Real.pi - (-Real.pi) = 2 * Real.pi :=
  ⟨Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him,
    Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him, by ring⟩

end CutPlane

/-! ## I.15.T02: the sums as norms in the product state -/

section ProductState

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The mean of a product of two functions of two coordinates under product weights: for weights
`q` on `ι`, the sum over all configurations `x : Fin N → ι` of `∏ q(x_j) · f(x_k) · g(x_l)`
is the product over the coordinates `j` of the one-coordinate sums. -/
private theorem product_weights_two_coordinates (N : ℕ) (q f g : ι → ℝ) (k l : Fin N) :
    ∑ x : Fin N → ι, (∏ j, q (x j)) * (f (x k) * g (x l))
      = ∏ j : Fin N, ∑ i, q i * ((if j = k then f i else 1) * (if j = l then g i else 1)) := by
  rw [Finset.prod_univ_sum, ← Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k,
    Finset.prod_ite_eq' Finset.univ l]
  simp

/-- **I.15.T02**, the identification with norms in the product state: let `ψ` be a normalized
vector with components `ψ i` in an orthonormal basis in which the projection `P` of the outcome
is diagonal, `P` being the projection on the basis vectors with labels in `A` (every projection
has this form in a suitable orthonormal basis), and `p = ‖Pψ‖² = ∑_{i ∈ A} |ψ i|²`. The product
state of `N` copies has the components `Ψ(x) = ∏ ψ(x_k)`, and the mean `F_N` of the `N`
projections multiplies the component at `x` by the frequency of the labels in `A` among the
`x_k`. Then `‖(F_N − p) Ψ‖² = p(1 − p)/N`. -/
theorem frequency_operator_norm_sq (N : ℕ) (hN : 0 < N) (ψ : ι → ℂ) (A : Finset ι)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    let p : ℝ := ∑ i ∈ A, ‖ψ i‖ ^ 2
    let Ψ : (Fin N → ι) → ℂ := fun x => ∏ k, ψ (x k)
    let freq : (Fin N → ι) → ℝ := fun x => (∑ k : Fin N, if x k ∈ A then (1 : ℝ) else 0) / N
    ∑ x : Fin N → ι, ‖((freq x - p : ℝ) : ℂ) * Ψ x‖ ^ 2 = p * (1 - p) / N := by
  intro p Ψ freq
  set q : ι → ℝ := fun i => ‖ψ i‖ ^ 2 with hq
  set c : ι → ℝ := fun i => (if i ∈ A then (1 : ℝ) else 0) - p with hc
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : ∑ i, q i * (if i ∈ A then (1 : ℝ) else 0) = p := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hc1 : ∑ i, q i * c i = 0 := by
    simp only [hc, mul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_mul, hψ, one_mul, sub_self]
  have hc2 : ∑ i, q i * (c i * c i) = p * (1 - p) := by
    have e : ∀ i, q i * (c i * c i)
        = (1 - 2 * p) * (q i * (if i ∈ A then (1 : ℝ) else 0)) + p ^ 2 * q i := by
      intro i
      simp only [hc]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hψ]
    ring
  -- the term at `x` is `(∑ c(x_k))² ∏ q(x_j) / N²`
  have hterm : ∀ x : Fin N → ι, ‖((freq x - p : ℝ) : ℂ) * Ψ x‖ ^ 2
      = (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ l : Fin N, (∏ j, q (x j)) * (c (x k) * c (x l)) := by
    intro x
    have h1 : ‖Ψ x‖ ^ 2 = ∏ j, q (x j) := by
      simp only [Ψ, norm_prod, Finset.prod_pow, hq]
    have h2 : freq x - p = (1 / (N : ℝ)) * ∑ k : Fin N, c (x k) := by
      simp only [freq, hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [norm_mul, mul_pow, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, h2, mul_pow,
      sq (∑ k : Fin N, c (x k)), Finset.sum_mul_sum]
    have h3 : ∑ k : Fin N, ∑ l : Fin N, (∏ j, q (x j)) * (c (x k) * c (x l))
        = (∏ j, q (x j)) * ∑ k : Fin N, ∑ l : Fin N, c (x k) * c (x l) := by
      simp only [Finset.mul_sum]
    rw [h3]
    ring
  simp_rw [hterm]
  have hpull := (Finset.mul_sum (Finset.univ : Finset (Fin N → ι))
    (fun x => ∑ k : Fin N, ∑ l : Fin N, (∏ j, q (x j)) * (c (x k) * c (x l)))
    (1 / (N : ℝ) ^ 2)).symm
  beta_reduce at hpull
  rw [hpull, Finset.sum_comm]
  have hkl : ∀ k l : Fin N, ∑ x : Fin N → ι, (∏ j, q (x j)) * (c (x k) * c (x l))
      = if k = l then p * (1 - p) else 0 := by
    intro k l
    rw [product_weights_two_coordinates]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have : ∀ j : Fin N, ∑ i, q i * ((if j = k then c i else 1) * (if j = k then c i else 1))
          = if j = k then p * (1 - p) else 1 := by
        intro j
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte, hc2]
        · simp only [hj, ↓reduceIte, mul_one]
          exact hψ
      simp only [this, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hkl, ↓reduceIte]
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      have hlk : ¬ k = l := hkl
      simp only [↓reduceIte, hlk, mul_one, hc1]
  have hsum : ∑ k : Fin N, ∑ x : Fin N → ι, ∑ l : Fin N, (∏ j, q (x j)) * (c (x k) * c (x l))
      = N * (p * (1 - p)) := by
    have : ∀ k : Fin N, ∑ x : Fin N → ι, ∑ l : Fin N, (∏ j, q (x j)) * (c (x k) * c (x l))
        = p * (1 - p) := by
      intro k
      rw [Finset.sum_comm]
      simp only [hkl, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- **I.15.T02**, the second statement as a statement on the product state: the squared norm of
the part of `ψ^{⊗N}` in which the frequency of the outcome differs from `p` by more than `δ > 0`
is at most `p(1 − p)/(N δ²)`. -/
theorem wrong_frequency_part_norm_sq (N : ℕ) (hN : 0 < N) (ψ : ι → ℂ) (A : Finset ι)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (δ : ℝ) (hδ : 0 < δ) :
    let p : ℝ := ∑ i ∈ A, ‖ψ i‖ ^ 2
    let Ψ : (Fin N → ι) → ℂ := fun x => ∏ k, ψ (x k)
    let freq : (Fin N → ι) → ℝ := fun x => (∑ k : Fin N, if x k ∈ A then (1 : ℝ) else 0) / N
    ∑ x ∈ Finset.univ.filter (fun x : Fin N → ι => δ < |freq x - p|), ‖Ψ x‖ ^ 2
      ≤ p * (1 - p) / (N * δ ^ 2) := by
  intro p Ψ freq
  have key := frequency_operator_norm_sq N hN ψ A hψ
  simp only at key
  have hle : ∑ x ∈ Finset.univ.filter (fun x : Fin N → ι => δ < |freq x - p|), ‖Ψ x‖ ^ 2
      ≤ ∑ x : Fin N → ι, (1 / δ ^ 2) * ‖((freq x - p : ℝ) : ℂ) * Ψ x‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : 0 ≤ (1 / δ ^ 2) * ‖((freq x - p : ℝ) : ℂ) * Ψ x‖ ^ 2 := by positivity
    split_ifs with h
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have h2 : δ ^ 2 ≤ |freq x - p| ^ 2 := pow_le_pow_left₀ hδ.le h.le 2
      have h3 : 0 ≤ ‖Ψ x‖ ^ 2 := by positivity
      rw [one_div, ← mul_assoc]
      have : 1 ≤ (δ ^ 2)⁻¹ * |freq x - p| ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      nlinarith
    · exact hnn
  calc _ ≤ ∑ x : Fin N → ι, (1 / δ ^ 2) * ‖((freq x - p : ℝ) : ℂ) * Ψ x‖ ^ 2 := hle
    _ = p * (1 - p) / (N * δ ^ 2) := by
      rw [← Finset.mul_sum, key]
      field_simp
      rfl

end ProductState

/-! ## I.10.T02: the components of the displacement -/

section Displacement

open Matrix

/-- **I.10.T02**, the orthogonal splitting used for the squared length: for a traceless matrix `a`
of size `n ≥ 1` and a number `b`, `Tr((a + (b/√n) · 1)²) = Tr(a²) + b²`. So the squared length
`Tr(dR²)` of a displacement of `R = ρ (x + (w/√n) · 1)` is the squared length of the traceless
part plus the square of the central component. -/
theorem trace_sq_traceless_plus_central {n : ℕ} (hn : 0 < n) (a : Matrix (Fin n) (Fin n) ℝ)
    (ha : a.trace = 0) (b : ℝ) :
    ((a + (b / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ))
        * (a + (b / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ))).trace
      = (a * a).trace + b ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  have e : (a + (b / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ))
        * (a + (b / Real.sqrt n) • (1 : Matrix (Fin n) (Fin n) ℝ))
      = a * a + (2 * (b / Real.sqrt n)) • a
        + ((b / Real.sqrt n) * (b / Real.sqrt n)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    rw [two_mul, add_smul]
    abel
  rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ha,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, mul_zero, add_zero]
  rw [div_mul_div_comm, hs, div_mul_cancel₀ _ hn'.ne']
  ring

/-- **I.10.T02**, that the displacement of the state has the components used in the identity:
along a history `τ ↦ (x(τ), ρ(τ))` with `|x|² < 1` and `w = √(1 − |x|²)`, the traceless part
`ρ x` of the state moves by `ρ dx + dρ x` and its central component `ρ w` by
`dρ w − ρ (x · dx)/w`; and if `ρ` is a function `P(t, x)` of the time and the place, then
`dρ = ρ_t dt + ∇ρ · dx` along the history, with `ρ_t` and `∇ρ ·` the partial differentials of
`P`. -/
theorem displacement_components {m : ℕ} (t : ℝ → ℝ) (x : ℝ → Fin m → ℝ) (t' : ℝ)
    (x' : Fin m → ℝ) (P : ℝ × (Fin m → ℝ) → ℝ) (P' : ℝ × (Fin m → ℝ) →L[ℝ] ℝ) (τ : ℝ)
    (ht : HasDerivAt t t' τ) (hx : HasDerivAt x x' τ) (hP : HasFDerivAt P P' (t τ, x τ))
    (h1 : x τ ⬝ᵥ x τ < 1) :
    let ρ : ℝ → ℝ := fun σ => P (t σ, x σ)
    let dρ : ℝ := P' (1, 0) * t' + P' (0, x')
    let w : ℝ := Real.sqrt (1 - x τ ⬝ᵥ x τ)
    HasDerivAt ρ dρ τ ∧ HasDerivAt (fun σ => ρ σ • x σ) (ρ τ • x' + dρ • x τ) τ ∧
      HasDerivAt (fun σ => ρ σ * Real.sqrt (1 - x σ ⬝ᵥ x σ)) (dρ * w - ρ τ * (x τ ⬝ᵥ x') / w) τ := by
  intro ρ dρ w
  have hρ : HasDerivAt ρ dρ τ := by
    have hpair : HasDerivAt (fun σ => (t σ, x σ)) (t', x') τ := ht.prodMk hx
    have hcomp := hP.comp_hasDerivAt τ hpair
    have e : P' (t', x') = dρ := by
      have : (t', x') = t' • ((1 : ℝ), (0 : Fin m → ℝ)) + ((0 : ℝ), x') := by
        ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    rw [e] at hcomp
    exact hcomp
  have hdot : HasDerivAt (fun σ => x σ ⬝ᵥ x σ) (2 * (x τ ⬝ᵥ x')) τ := by
    have hi : ∀ i, HasDerivAt (fun σ => x σ i * x σ i) (x' i * x τ i + x τ i * x' i) τ :=
      fun i => ((hasDerivAt_pi.mp hx) i).mul ((hasDerivAt_pi.mp hx) i)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
    simp only [dotProduct]
    convert hsum using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 < 1 - x τ ⬝ᵥ x τ := by linarith
  have hw : 0 < w := Real.sqrt_pos.mpr hpos
  have hsqrt : HasDerivAt (fun σ => Real.sqrt (1 - x σ ⬝ᵥ x σ)) (-(x τ ⬝ᵥ x') / w) τ := by
    have h := (hdot.const_sub 1).sqrt hpos.ne'
    convert h using 1
    simp only [w]
    field_simp
  refine ⟨hρ, ?_, ?_⟩
  · have := hρ.smul hx
    convert this using 1
  · have := hρ.mul hsqrt
    convert this using 1
    ring

end Displacement

/-! ## I.10.X01: the average over scales as a slice -/

section AverageSlice

/-- **I.10.X01**, the identification of the average with a slice: for weights `μᵢ ≥ 0` with total
one and scales `sᵢ`, the average `∑ μᵢ e^{2sᵢ} g₀` of the metrics `e^{2s} g₀` of the slices is the
metric `e^{2s̄} g₀` of the slice with `e^{2s̄} = ∑ μᵢ e^{2sᵢ}`, that is,
`s̄ = ½ ln ∑ μᵢ e^{2sᵢ}`. -/
theorem average_of_slices_is_slice {ι G : Type*} [Fintype ι] [AddCommGroup G] [Module ℝ G]
    (μ s : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (g₀ : G) :
    let sbar : ℝ := (1 / 2) * Real.log (∑ i, μ i * Real.exp (2 * s i))
    Real.exp (2 * sbar) = ∑ i, μ i * Real.exp (2 * s i) ∧
      ∑ i, μ i • (Real.exp (2 * s i) • g₀) = Real.exp (2 * sbar) • g₀ := by
  intro sbar
  have hpos : 0 < ∑ i, μ i * Real.exp (2 * s i) := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < μ i := by
      by_contra hcon
      have : ∀ i, μ i = 0 := fun i =>
        le_antisymm (not_lt.mp fun h => hcon ⟨i, h⟩) (hμ i)
      simp [this] at h1
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hμ j) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩
  have he : Real.exp (2 * sbar) = ∑ i, μ i * Real.exp (2 * s i) := by
    simp only [sbar]
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, Real.exp_log hpos]
  refine ⟨he, ?_⟩
  rw [he, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]

end AverageSlice

/-! ## I.13.C01: an isolated level -/

section IsolatedLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **I.13.C01**, "with rates that leave a level isolated there are further points of equality":
let the rates satisfy detailed balance relative to the Gibbs weights and leave the level `k`
isolated (no jump into it or out of it). Then at the weights that are `c e^{−βEᵢ}` on the other
levels and any value `a` on `k`, every bracket `W_{ij} p_j − W_{ji} p_i` vanishes, so the sum
`Ṡ − βQ̇` is zero; and when `a ≠ c e^{−βE_k}` and there is another level, these weights are not
proportional to the Gibbs weights. -/
theorem isolated_level_further_equality (W : ι → ι → ℝ) (E : ι → ℝ) (β c a : ℝ) (k i₀ : ι)
    (hdb : ∀ i j, W i j * Real.exp (-(β * E j)) = W j i * Real.exp (-(β * E i)))
    (hiso : ∀ j, W k j = 0 ∧ W j k = 0) (hi₀ : i₀ ≠ k)
    (hne : a ≠ c * Real.exp (-(β * E k))) :
    let p : ι → ℝ := fun i => if i = k then a else c * Real.exp (-(β * E i))
    (∀ i j, W i j * p j - W j i * p i = 0) ∧
      ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0 ∧
      ¬ ∃ c' : ℝ, ∀ i, p i = c' * Real.exp (-(β * E i)) := by
  intro p
  have hbr : ∀ i j, W i j * p j - W j i * p i = 0 := by
    intro i j
    by_cases hi : i = k
    · subst hi
      rw [(hiso j).1, (hiso j).2]; ring
    · by_cases hj : j = k
      · subst hj
        rw [(hiso i).1, (hiso i).2]; ring
      · simp only [p, hi, hj, ↓reduceIte]
        have := hdb i j
        linear_combination c * this
  refine ⟨hbr, ?_, ?_⟩
  · simp only [hbr, zero_mul, Finset.sum_const_zero]
  · rintro ⟨c', hc'⟩
    have h1 := hc' i₀
    have h2 := hc' k
    simp only [p, hi₀, ↓reduceIte] at h1 h2
    have hcc : c = c' := by
      have hpos := Real.exp_pos (-(β * E i₀))
      exact mul_right_cancel₀ hpos.ne' h1
    exact hne (by rw [h2, hcc])

end IsolatedLevel

/-! ## I.21.C02: sample scales -/

section SampleScales

/-- **I.21.C02**, a dense set of sample scales: the positive rational scales are dense in the
positive scales, and multiplication by a positive rational number keeps the set. -/
theorem positive_rational_scales_dense :
    Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | 0 < x ∧ ∃ q : ℚ, (q : ℝ) = x} ∧
      ∀ c : ℚ, 0 < c → ∀ x ∈ {x : ℝ | 0 < x ∧ ∃ q : ℚ, (q : ℝ) = x},
        (c : ℝ) * x ∈ {x : ℝ | 0 < x ∧ ∃ q : ℚ, (q : ℝ) = x} := by
  constructor
  · intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    have hopen : IsOpen (o ∩ Set.Ioi (0 : ℝ)) := ho.inter isOpen_Ioi
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨x, hxo, hx⟩
    exact ⟨(q : ℝ), hq.1, hq.2, q, rfl⟩
  · rintro c hc x ⟨hx, q, rfl⟩
    refine ⟨mul_pos (by exact_mod_cast hc) hx, c * q, by push_cast; ring⟩

/-- **I.21.C02**, the restriction to the sample scales intertwines the dilations that keep the
set of sample scales: for a dilation `c` with `c S ⊆ S`, the restriction to `S` of the dilated
response `λ ↦ F(c λ)` is the restriction of `F` composed with the dilation of `S`. -/
theorem sample_restriction_intertwines_dilation {E : Type*} (F : ℝ → E) (S : Set ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, c * x ∈ S) :
    S.domRestrict (fun l => F (c * l)) = S.domRestrict F ∘ fun x : S => ⟨c * x.1, hc x.1 x.2⟩ :=
  rfl

end SampleScales

/-! ## I.12.C04: the contraction with the metric -/

section MetricContraction

open Matrix

/-- **I.12.C04**, the step `∇ᵃ(h g_{ab}) = ∇_b h`, from the product rule and `∇g = 0`, as algebra
at one point: if the components `T_{cab}` of `∇_c(h g_{ab})` are given by the product rule,
`T_{cab} = (∇_c h) g_{ab} + h ∇_c g_{ab}`, and `∇_c g_{ab} = 0`, then the contraction with the
inverse metric is `∑_{c,a} g^{ca} T_{cab} = ∇_b h`. That the covariant derivative obeys the
product rule and annihilates the metric is not part of this statement. -/
theorem contraction_of_scalar_times_metric {n : Type*} [Fintype n] [DecidableEq n]
    (g ginv : Matrix n n ℝ) (hinv : ginv * g = 1) (h : ℝ) (dh : n → ℝ)
    (Dg : n → Matrix n n ℝ) (hDg : ∀ c, Dg c = 0) (T : n → Matrix n n ℝ)
    (hT : ∀ c a b, T c a b = dh c * g a b + h * Dg c a b) (b : n) :
    ∑ c, ∑ a, ginv c a * T c a b = dh b := by
  have e : ∀ c, ∑ a, ginv c a * T c a b = dh c * (ginv * g) c b := by
    intro c
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hT, hDg]
    simp
    ring
  simp only [e, hinv, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end MetricContraction

/-! ## I.14.X02: the multiplicity of the value zero -/

section Multiplicity

/-- **I.14.X02**, the infinite multiplicity of the value zero of the multiplication by
`min(x, 0)`: the indicator functions of the intervals `(k, k + 1]`, `k = 0, 1, 2, …`, are
eigenfunctions for the value zero, each is square-integrable and not zero, and they are linearly
independent. -/
theorem min_zero_infinite_multiplicity :
    (∀ (k : ℕ) (x : ℝ), ((min x 0 : ℝ) : ℂ)
        * (Set.indicator (Set.Ioc (k : ℝ) (k + 1)) (fun _ => (1 : ℂ)) x) = 0) ∧
      (∀ k : ℕ, MeasureTheory.MemLp
        (Set.indicator (Set.Ioc (k : ℝ) (k + 1)) (fun _ : ℝ => (1 : ℂ))) 2 MeasureTheory.volume) ∧
      LinearIndependent ℂ
        (fun k : ℕ => Set.indicator (Set.Ioc (k : ℝ) (k + 1)) (fun _ : ℝ => (1 : ℂ))) := by
  refine ⟨fun k x => ?_, fun k => ?_, ?_⟩
  · by_cases hx : x ∈ Set.Ioc (k : ℝ) (k + 1)
    · have h0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg k) hx.1
      rw [min_eq_right h0.le]; simp
    · rw [Set.indicator_of_notMem hx]; simp
  · exact MeasureTheory.memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
      (Or.inr (by simp [Real.volume_Ioc]))
  · rw [linearIndependent_iff']
    intro s c hc k hk
    have := congrFun hc ((k : ℝ) + 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Finset.sum_eq_single k] at this
    · have hmem : ((k : ℝ) + 1) ∈ Set.Ioc (k : ℝ) (k + 1) := ⟨by linarith, le_rfl⟩
      rw [Set.indicator_of_mem hmem, mul_one] at this
      exact this
    · intro j _ hjk
      have hnot : ((k : ℝ) + 1) ∉ Set.Ioc (j : ℝ) (j + 1) := by
        rintro ⟨h1, h2⟩
        have h1' : j < k + 1 := by exact_mod_cast h1
        have h2' : k + 1 ≤ j + 1 := by exact_mod_cast h2
        omega
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hk'; exact absurd hk hk'

end Multiplicity

/-! ## I.13.T04 (4): a closed bounded box -/

section Box

open MeasureTheory

/-- **I.13.T04 (4)**, the second clause in any dimension: on a closed bounded box of `ℝᵈ` every
continuous weight is integrable for Lebesgue measure. -/
theorem continuous_weight_integrable_on_closed_box {d : ℕ} (a b : Fin d → ℝ)
    (w : (Fin d → ℝ) → ℝ) (hw : ContinuousOn w (Set.Icc a b)) :
    IntegrableOn w (Set.Icc a b) volume :=
  hw.integrableOn_compact isCompact_Icc

end Box

/-! ## I.05.X04: the classes of histories on a circle -/

section WindingClasses

/-- **I.05.X04**, the classes by the winding number and the one constant for each class: write a
history on the circle with ends `a` and `b` through a lift `q : ℝ → ℝ` with `q 0 = a` and
`q 1 = b + 2π w`, `w` an integer, the winding number. Then the winding number of a lift is
determined (two integers `w`, `w'` for one lift are equal); each class is convex, hence
contractible on itself along straight lines; a variation `v` that vanishes at both ends keeps the
class; and therefore, for any function `φ` of the integer `w` and any functional `S`, the
functional that is `S + φ(w)` on the class `w` changes under such a variation exactly as `S`
does. -/
theorem winding_classes_and_constants (a b : ℝ) :
    (∀ (q : ℝ → ℝ) (w w' : ℤ), q 1 = b + 2 * Real.pi * w → q 1 = b + 2 * Real.pi * w' → w = w') ∧
      (∀ (w : ℤ) (q₀ q₁ : ℝ → ℝ) (s : ℝ),
        q₀ 0 = a → q₀ 1 = b + 2 * Real.pi * w → q₁ 0 = a → q₁ 1 = b + 2 * Real.pi * w →
          ((1 - s) • q₀ + s • q₁) 0 = a ∧ ((1 - s) • q₀ + s • q₁) 1 = b + 2 * Real.pi * w) ∧
      (∀ (w : ℤ) (q v : ℝ → ℝ) (ε : ℝ), q 0 = a → q 1 = b + 2 * Real.pi * w → v 0 = 0 → v 1 = 0 →
          (q + ε • v) 0 = a ∧ (q + ε • v) 1 = b + 2 * Real.pi * w) ∧
      (∀ (S : (ℝ → ℝ) → ℝ) (φ : ℤ → ℝ) (w : ℤ) (q v : ℝ → ℝ) (ε : ℝ),
          (S (q + ε • v) + φ w) - (S q + φ w) = S (q + ε • v) - S q) := by
  refine ⟨fun q w w' h h' => ?_, fun w q₀ q₁ s h0 h1 h0' h1' => ?_,
    fun w q v ε h0 h1 hv0 hv1 => ?_, fun S φ w q v ε => by ring⟩
  · have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : (2 * Real.pi) * (w : ℝ) = (2 * Real.pi) * (w' : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpi this
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h0', h1']
    constructor <;> ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, hv0, hv1]
    constructor <;> ring

end WindingClasses

/-! ## I.05.T07: the primitive of the force and the single-valued action -/

section CircleAction

open Real MeasureTheory AbstractPhysics.AbstractStructure.Variation

/-- **I.05.T07**, the primitive of the force: for a continuous force `f` of period `2π` the
primitive `F(x) = ∫₀ˣ f` satisfies `F(x + 2π) − F(x) = ∮ f`, so it has the period `2π` exactly
when `∮ f = 0`. -/
theorem force_primitive_periodic_iff (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) :
    (∀ x : ℝ, (∫ u in (0 : ℝ)..(x + 2 * π), f u) - (∫ u in (0 : ℝ)..x, f u)
        = ∫ u in (0 : ℝ)..2 * π, f u) ∧
      (Function.Periodic (fun x : ℝ => ∫ u in (0 : ℝ)..x, f u) (2 * π)
        ↔ ∫ u in (0 : ℝ)..2 * π, f u = 0) := by
  have key : ∀ x : ℝ, (∫ u in (0 : ℝ)..(x + 2 * π), f u) - (∫ u in (0 : ℝ)..x, f u)
      = ∫ u in (0 : ℝ)..2 * π, f u := by
    intro x
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    simpa using hper.intervalIntegral_add_eq x 0
  refine ⟨key, ?_, ?_⟩
  · intro h
    have := key 0
    have h0 := h 0
    simp only [zero_add, intervalIntegral.integral_same] at this h0
    rw [← this, h0]; ring
  · intro h x
    have := key x
    rw [h] at this
    show (∫ u in (0 : ℝ)..(x + 2 * π), f u) = ∫ u in (0 : ℝ)..x, f u
    linarith

/-- **I.05.T07**, the jump of the local action: with `F(x) = ∫₀ˣ f` and the local action
`S[q] = ∫₀ᵀ (F(q) + ½ m q̇²) dt`, shifting a history once around the circle changes the action by
`T ∮ f`. -/
theorem local_action_jump_round_loop (f q q' : ℝ → ℝ) (m T : ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) (hq : Continuous q) (hq' : Continuous q') :
    (∫ t in (0 : ℝ)..T, ((∫ u in (0 : ℝ)..(q t + 2 * π), f u) + m / 2 * q' t ^ 2))
        - (∫ t in (0 : ℝ)..T, ((∫ u in (0 : ℝ)..q t, f u) + m / 2 * q' t ^ 2))
      = T * ∫ u in (0 : ℝ)..2 * π, f u := by
  have hF : Continuous fun x : ℝ => ∫ u in (0 : ℝ)..x, f u :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have h1 : Continuous fun t : ℝ => (∫ u in (0 : ℝ)..(q t + 2 * π), f u) + m / 2 * q' t ^ 2 :=
    (hF.comp (hq.add continuous_const)).add (by fun_prop)
  have h2 : Continuous fun t : ℝ => (∫ u in (0 : ℝ)..q t, f u) + m / 2 * q' t ^ 2 :=
    (hF.comp hq).add (by fun_prop)
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  have e : ∀ t : ℝ, ((∫ u in (0 : ℝ)..(q t + 2 * π), f u) + m / 2 * q' t ^ 2)
      - ((∫ u in (0 : ℝ)..q t, f u) + m / 2 * q' t ^ 2) = ∫ u in (0 : ℝ)..2 * π, f u := by
    intro t
    have := (force_primitive_periodic_iff f hf hper).1 (q t)
    linarith
  simp_rw [e]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- **I.05.T07**, the converse: if a functional `S` of the histories is single-valued on the
circle, `S[q + 2π] = S[q]`, and has the response as its differential along the loop of histories
`q + s`, that is, `d/ds S[q + s] = α_{q+s}(1) = ∫₀ᵀ (f(q + s) − m q̈) dt`, then `∮ f = 0`. Here
`T > 0`, the history is closed, and `p` is its rate, with derivative `p' = q̈`. -/
theorem single_valued_action_zero_period (f q p p' : ℝ → ℝ) (m T : ℝ) (hT : 0 < T)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π)) (hq : Continuous q)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hclosed : p T = p 0)
    (S : (ℝ → ℝ) → ℝ)
    (hS : ∀ s : ℝ, HasDerivAt (fun σ : ℝ => S fun t => q t + σ)
      (∫ t in (0 : ℝ)..T, (f (q t + s) - m * p' t) * 1) s)
    (hsv : S (fun t => q t + 2 * π) = S fun t => q t + 0) :
    ∫ x in (0 : ℝ)..2 * π, f x = 0 := by
  have hcont : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..T, (f (q t + s) - m * p' t) * 1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => (f (q t + s) - m * p' t) * 1) (by fun_prop) 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun s _ => hS s) (hcont.intervalIntegrable _ _)
  rw [response_period_of_force f q p p' m T hf hper hq hp hp' hclosed, hsv, sub_self] at hftc
  rcases mul_eq_zero.mp hftc with h | h
  · exact absurd h hT.ne'
  · exact h

end CircleAction

/-! ## I.13.C01: the weights are positive after the start -/

section PositiveWeights

open AbstractPhysics.ClassicalPhysics.StatisticalMechanics

variable {ι : Type*} [Fintype ι]

/-- **I.13.C01**, "with all rates positive the weights are positive for `t > 0`": let `p` solve
`ṗᵢ = ∑ⱼ (W_{ij} pⱼ − W_{ji} pᵢ)` for `t ≥ 0` with all rates positive, and let its values be
weights, that is, non-negative with total one at every time `t ≥ 0`. Then every weight is
strictly positive at every time `t > 0`. (That the equation keeps non-negativity and the total is
not part of this statement.) -/
theorem master_equation_weights_positive (W : ι → ι → ℝ) (hW : ∀ i j, 0 < W i j) (p : ι → ℝ → ℝ)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t)
    (hnn : ∀ i t, 0 ≤ t → 0 ≤ p i t) (hsum : ∀ t, 0 ≤ t → ∑ i, p i t = 1)
    (i : ι) (t₁ : ℝ) (ht₁ : 0 < t₁) : 0 < p i t₁ := by
  by_contra hcon
  have hz : p i t₁ = 0 := le_antisymm (not_lt.mp hcon) (hnn i t₁ ht₁.le)
  -- the weight vanishes at every earlier time
  have hzero : ∀ t₀, 0 ≤ t₀ → t₀ ≤ t₁ → p i t₀ = 0 := by
    intro t₀ h0 h1
    have hf : ∀ s, 0 ≤ s → HasDerivAt (fun s => p i (t₀ + s))
        (∑ j, (W i j * p j (t₀ + s) - W j i * p i (t₀ + s))) s := fun s hs =>
      (hd i (t₀ + s) (by linarith)).comp_const_add t₀ s
    have hb : ∀ s, 0 ≤ s → -((∑ j, W j i) * p i (t₀ + s))
        ≤ ∑ j, (W i j * p j (t₀ + s) - W j i * p i (t₀ + s)) := by
      intro s hs
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have : 0 ≤ ∑ j, W i j * p j (t₀ + s) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hW i j).le (hnn j _ (by linarith))
      linarith
    have key := positivity_kept_forward (fun s => p i (t₀ + s)) _ (∑ j, W j i) hf hb (t₁ - t₀)
      (by linarith)
    simp only [add_zero, add_sub_cancel, hz] at key
    have hle : p i t₀ ≤ 0 := by
      by_contra hpos
      have := mul_pos (not_le.mp hpos) (Real.exp_pos (-((∑ j, W j i) * (t₁ - t₀))))
      linarith
    exact le_antisymm hle (hnn i t₀ h0)
  -- at an interior time the derivative of the weight is zero
  set t₀ := t₁ / 2 with ht₀
  have h0 : 0 < t₀ := by positivity
  have h1 : t₀ < t₁ := by rw [ht₀]; linarith
  have hev : p i =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact hzero s hs.1.le hs.2.le
  have hD := (hd i t₀ h0.le).unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero t₀ h0.le h1.le, mul_zero, sub_zero] at hD
  have hall : ∀ j, p j t₀ = 0 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hW i j).le (hnn j t₀ h0.le)).mp hD j (Finset.mem_univ j)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hW i j).ne'
    · exact h
  have := hsum t₀ h0.le
  simp [hall] at this

end PositiveWeights

/-! ## I.14.T05: the closed span of the eigenvectors -/

section EigenvectorClosure

open AbstractPhysics.AbstractStructure.QuantumTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The subspace `K` of I.14.T05: the closed span of the eigenvectors of an operator `T` with
domain `D` (the domain may be the whole space or a proper subspace). -/
def eigenvectorClosure (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ψ : E | ∃ (h : ψ ∈ D) (c : ℂ), T ⟨ψ, h⟩ = c • ψ}).topologicalClosure

/-- The closed span of the eigenvectors has an orthogonal projection, the space being complete. -/
instance eigenvectorClosure_hasOrthogonalProjection (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) :
    (eigenvectorClosure D T).HasOrthogonalProjection := by
  have : CompleteSpace (eigenvectorClosure D T) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- **I.14.T05**, the three criteria for an operator, with `K` the closed span of its
eigenvectors and `P_K` the projection on it: every vector has all its weight on levels exactly
when the orthogonal complement of `K` is zero (pure point type); every vector has weight zero
exactly when `K` is zero (continuous type); and both `K` and its complement are not zero exactly
when some unit vector has a weight strictly between zero and one (mixed type). -/
theorem energy_type_criteria (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) :
    ((∀ ψ : E, ‖(eigenvectorClosure D T).starProjection ψ‖ = ‖ψ‖)
        ↔ (eigenvectorClosure D T)ᗮ = ⊥) ∧
      ((∀ ψ : E, (eigenvectorClosure D T).starProjection ψ = 0) ↔ eigenvectorClosure D T = ⊥) ∧
      ((eigenvectorClosure D T ≠ ⊥ ∧ (eigenvectorClosure D T)ᗮ ≠ ⊥) ↔
        ∃ ψ : E, ‖ψ‖ = 1 ∧ 0 < ‖(eigenvectorClosure D T).starProjection ψ‖ ^ 2 ∧
          ‖(eigenvectorClosure D T).starProjection ψ‖ ^ 2 < 1) :=
  ⟨all_weight_iff _, no_weight_iff _, mixed_iff_partial_weight _⟩

omit [CompleteSpace E] in
/-- **I.14.T05**, the last statement, the pure point type: for the zero operator `K` is the whole
space, and its orthogonal complement is zero. -/
theorem zero_energy_pure_point :
    eigenvectorClosure (⊤ : Submodule ℂ E) (0 : (⊤ : Submodule ℂ E) →ₗ[ℂ] E) = ⊤ ∧
      (eigenvectorClosure (⊤ : Submodule ℂ E) (0 : (⊤ : Submodule ℂ E) →ₗ[ℂ] E))ᗮ = ⊥ := by
  have h : eigenvectorClosure (⊤ : Submodule ℂ E) (0 : (⊤ : Submodule ℂ E) →ₗ[ℂ] E) = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨Submodule.mem_top, 0, by simp⟩
  exact ⟨h, by rw [h, Submodule.top_orthogonal_eq_bot]⟩

omit [CompleteSpace E] in
/-- **I.14.T05**, the last statement, the continuous type: an operator without eigenvectors has
`K = 0`. With I.14.T04 this is the case of the multiplication by `x`. -/
theorem no_eigenvector_continuous_type (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (h : ∀ (ψ : E) (hψ : ψ ∈ D) (c : ℂ), T ⟨ψ, hψ⟩ = c • ψ → ψ = 0) :
    eigenvectorClosure D T = ⊥ := by
  have hset : {ψ : E | ∃ (h : ψ ∈ D) (c : ℂ), T ⟨ψ, h⟩ = c • ψ} ⊆ {0} := by
    rintro ψ ⟨hψ, c, hc⟩
    exact h ψ hψ c hc
  have hspan : Submodule.span ℂ {ψ : E | ∃ (h : ψ ∈ D) (c : ℂ), T ⟨ψ, h⟩ = c • ψ} = ⊥ := by
    rw [eq_bot_iff]
    exact (Submodule.span_mono hset).trans (by simp)
  unfold eigenvectorClosure
  rw [hspan]
  exact (isClosed_singleton (x := (0 : E))).submodule_topologicalClosure_eq

omit [CompleteSpace E] in
/-- **I.14.T05**, the scale action that is a multiple of the identity commutes with every
operator: `T (r ψ) = r T ψ` on the domain. -/
theorem scalar_scale_action_commutes (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) (r : ℂ) (ψ : D) :
    T (r • ψ) = r • T ψ := map_smul T r ψ

end EigenvectorClosure

/-! ## I.14.X03: the invariant and the exchange -/

section ExchangeInvariant

open Matrix Kronecker AbstractPhysics.AbstractStructure.Action
open AbstractPhysics.Unification.FurtherStatements

/-- **I.14.X03**, the step `sᵢ · sⱼ = ½ P_{ij} − ¼` of the proof: for two two-component systems,
with `s = σ/2`, the sum over the three directions of the products of the components is half the
exchange of the two systems less a quarter. -/
theorem spin_product_is_exchange :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • dirMatrix (Pi.single a 1)) ⊗ₖ ((1 / 2 : ℂ) • dirMatrix (Pi.single a 1))
      = (1 / 2 : ℂ) • (Matrix.of fun p q : Fin 2 × Fin 2 =>
            if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)
        - (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_three, dirMatrix, Matrix.kroneckerMap_apply, Pi.single_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **I.14.X03**, an exchange commutes with the invariant: the exchange of the first two systems
commutes with the quadratic invariant on the functions of three two-valued labels. -/
theorem exchange_commutes_with_quadInv (f : (Fin 3 → Fin 2) → ℂ) (x : Fin 3 → Fin 2) :
    quadInv (fun y => f (y ∘ Equiv.swap 0 1)) x = quadInv f (x ∘ Equiv.swap 0 1) := by
  have e1 : ∀ y : Fin 3 → Fin 2, (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = y := by
    intro y; funext i; fin_cases i <;> simp [Function.comp]
  have e2 : ∀ y : Fin 3 → Fin 2,
      (y ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 1 = (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2 := by
    intro y; funext i; fin_cases i <;> rfl
  have e3 : ∀ y : Fin 3 → Fin 2,
      (y ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1 = (y ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 := by
    intro y; funext i; fin_cases i <;> rfl
  simp only [quadInv, e1, e2, e3]
  ring

/-- **I.14.X03**, a further operator separates the two copies: in the block on which the three
exchanges sum to zero, where the quadratic invariant has the one value `¾`, the exchange of the
first two systems has both the value `1` and the value `−1`: there are non-zero functions `f₊`,
`f₋` in the block with `f₊ ∘ (01) = f₊` and `f₋ ∘ (01) = −f₋`. -/
theorem exchange_separates_copies :
    ∃ fp fm : (Fin 3 → Fin 2) → ℂ, fp ≠ 0 ∧ fm ≠ 0 ∧
      (∀ x, fp (x ∘ Equiv.swap 0 1) + fp (x ∘ Equiv.swap 0 2) + fp (x ∘ Equiv.swap 1 2) = 0) ∧
      (∀ x, fm (x ∘ Equiv.swap 0 1) + fm (x ∘ Equiv.swap 0 2) + fm (x ∘ Equiv.swap 1 2) = 0) ∧
      (∀ x, fp (x ∘ Equiv.swap 0 1) = fp x) ∧ (∀ x, fm (x ∘ Equiv.swap 0 1) = -fm x) ∧
      (∀ x, quadInv fp x = (3 / 4 : ℂ) * fp x) ∧ (∀ x, quadInv fm x = (3 / 4 : ℂ) * fm x) := by
  -- the indicator of the configuration with one label `1`, at the place `k`
  let fp : (Fin 3 → Fin 2) → ℂ := fun x =>
    (if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0) + (if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 then 1 else 0)
      - 2 * (if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 then 1 else 0)
  let fm : (Fin 3 → Fin 2) → ℂ := fun x =>
    (if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0) - (if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 then 1 else 0)
  have s010 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have s011 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have s012 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have s020 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have s021 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have s022 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have s120 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s121 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s122 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hp : ∀ x, fp (x ∘ Equiv.swap 0 1) + fp (x ∘ Equiv.swap 0 2) + fp (x ∘ Equiv.swap 1 2) = 0 := by
    intro x
    simp only [fp, Function.comp, s010, s011, s012, s020, s021, s022, s120, s121, s122]
    generalize x 0 = a
    generalize x 1 = b
    generalize x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> norm_num
  have hm : ∀ x, fm (x ∘ Equiv.swap 0 1) + fm (x ∘ Equiv.swap 0 2) + fm (x ∘ Equiv.swap 1 2) = 0 := by
    intro x
    simp only [fm, Function.comp, s010, s011, s012, s020, s021, s022, s120, s121, s122]
    generalize x 0 = a
    generalize x 1 = b
    generalize x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  refine ⟨fp, fm, ?_, ?_, hp, hm, ?_, ?_, fun x => quadInv_mixed fp hp x,
    fun x => quadInv_mixed fm hm x⟩
  · intro h
    have := congrFun h ![1, 0, 0]
    simp [fp] at this
  · intro h
    have := congrFun h ![1, 0, 0]
    simp [fm] at this
  · intro x
    simp only [fp, Function.comp, s010, s011, s012]
    generalize x 0 = a
    generalize x 1 = b
    generalize x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  · intro x
    simp only [fm, Function.comp, s010, s011, s012]
    generalize x 0 = a
    generalize x 1 = b
    generalize x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

end ExchangeInvariant

end PhaseOne.CoverageFoundationsCompletion
