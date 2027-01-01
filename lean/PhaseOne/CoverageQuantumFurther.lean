import Mathlib
import PhaseOne.CoverageQuantum
import AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria
import AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.KmsRelation
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.InteractingPartition
import AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry
import AbstractPhysics.Unification.FurtherStatements.RemainingStatements
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults

/-!
# Further steps of the derivations of Paper III (quantum physics)

Formal statements, with proofs, of further steps in the derivations of the paper on quantum
physics. Each declaration names in its docstring the statement of the paper and the step that
it covers. The declarations, by statement:

Chapter 1 (abstract quantum structures and numbers)
* III.01.T02: `complementary_projection_idempotent`, `eigenvector_iff_in_range`,
  `joint_eigenspace_is_range` (the eigenspace as the range of `PᵢQⱼ`);
  `operator_commutes_with_joint_projection`; `joint_polynomial`, `joint_polynomial_expectation`
  (a general polynomial).
* III.01.X01: `commute_of_spanning_common_eigenvectors`, `joint_labels_do_not_resolve`.
* III.01.T03: `place_weight_whole_line`; remark: `no_eigenfunction_of_null_level`,
  `multiplication_eigenvalue_iff`.
* III.01.T04: `weighted_levels_countable`.
* III.01.C01, remark: `bounded_cost_window_general`.
* III.01.C02: `hasDerivAt_tanh_real`, `tanh_sq_eq`, `factor_product_first`,
  `factor_product_second`, `tanh_second_core_form`, `factor_kernel`, `sech_in_kernel`,
  `partner_kernel_trivial`.

Chapter 2 (quantum mechanics)
* III.02.C01: `wave_variations_determine_equation`.
* III.02.T02: `free_energy_momentum_general`, `free_mode_solves_iff`.
* III.02.T03: `wave_superposition_functions`.
* III.02.C02 (and III.07.C03): `form_norms_comparable`, `new_form_space_complete`,
  `ham_of_sum_nonneg`.
* III.02.T06: `matrix_states_separate`, `constant_mean_iff_commute_states`,
  `mean_rate_derivative`, `conserved_iff_commute_matrices`,
  `conserved_iff_commute_of_separating`.
* III.02.T08: `madelung_identity_on_region`, `madelung_statistical_functions`.
* III.02.T09: `density_score_identity`.
* III.02.T11: `group_rate_strictMono`.

Chapter 3 (measurement)
* III.03.T04: `return_amplitude_double_integral`, `time_average_kernel`,
  `time_average_return_probability`, `return_probability_average_limit`,
  `diagonal_mass_zero_iff`.
* III.03.T05: `conjugation_phase_independent`, `projector_distance_phase_independent`.
* III.03.C01, remark: `sum_single_mul_mul_single`, `constant_update_is_operation`,
  `constant_update_properties`, `constant_update_differs`.

Chapter 4 (composite systems and entanglement)
* III.04.T05: `mean_of_selfadjoint_real`, `state_mean_selfadjoint_real`,
  `norm_le_one_of_sq_one`, `commutator_norm_le_two`, `chsh_square_norm_le`,
  `chsh_square_le_eight`; remark: `product_state_mean`, `unit_observable_mean`,
  `product_state_chsh`, `separable_state_chsh`.
* III.04.T06, remark: `reduced_dynamics_kraus`.
* III.04.T07: `compression_commutes_bounded`, `compression_evolution_of_commute`,
  `compression_second_order_of_evolutions`, `compression_differs_at_some_time`.
* III.04.C01: `invariant_commutes_generators`, `common_rotation_commutes_invariant`,
  `total_label_projectors`.

Chapter 5 (many-body theory)
* III.05.T04: `number_value_is_occupation`, `fock_number_value`.
* III.05.T05: `lowerMode`, `raiseMode`, `mode_number_apply`, `mode_commutator_same`,
  `mode_commutator_distinct`, `exists_bosonic_family`.
* III.05.T07: `fermi_occupation_ratio`, `occupation_sum_product`.

Chapter 6 (free fields and gauge structures)
* III.06.T01: `kernel_integral_apply`, `kernel_projects_on_span_integral`,
  `kernel_annihilates_orthogonal_integral`.

Chapter 7 (interacting fields; correlations and observations)
* III.10.T02: `dispersion_level_set_null`, `dispersion_no_eigenfunction` (the energy itself; not the statement III.08.P01).
* III.10.T04: `one_reading_many_pairs`, `ratio_rounded_values`.

Chapter 8 (quantum statistical mechanics)
* III.08.T01: `klein_term`, `free_energy_equality_only_gibbs`, `free_energy_minimum_iff`.
* III.08.T02: `exp_add_of_commute_complex`, `shifted_evolution`, `kms_gibbs_instance`,
  `kms_gibbs_matrix`.
* III.08.T04: `occupation_sum_product`, `modes_product_finite_only_if`.
* III.08.C01: `bose_occupation_variance_exp`, `fermi_occupation_sum`.
* III.08.T06: `hermitian_spectral_form`, `diagonal_partition_le_trace`,
  `partition_le_of_matrix_ge`, `partition_lower_matrix`, `free_energy_bounds_matrix`.

Chapter 9 (quantum thermodynamics)
* III.09.C01, remark: `entropy_product_state`, `reservoir_quantity_decomposition`.
* III.09.C02: `population_balance_log_form`, `currents_vanish_at_equilibrium`,
  `population_entropy_production`, `population_rate_inequality`.
-/

namespace PhaseOne.CoverageQuantumFurther

open PhaseOne.CoverageQuantum

/-! ## Chapter 1: abstract quantum structures and numbers -/

section CommonEigenvectors

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- III.01.X01, the first sentence in its direct form: two linear operators with a spanning set
of common eigenvectors commute. -/
theorem commute_of_spanning_common_eigenvectors (A B : V →ₗ[K] V) (S : Set V)
    (hS : ∀ v ∈ S, ∃ a b : K, A v = a • v ∧ B v = b • v) (hspan : Submodule.span K S = ⊤) :
    A * B = B * A := by
  apply LinearMap.ext_on hspan
  intro v hv
  obtain ⟨a, b, ha, hb⟩ := hS v hv
  simp only [mul_apply_eq_comp, ha, hb, map_smul]
  rw [smul_comm]

/-- III.01.X01, the first sentence: if `A` and `B` do not commute, joint labels do not resolve
the space: the common eigenvectors of `A` and `B` do not span it. -/
theorem joint_labels_do_not_resolve (A B : V →ₗ[K] V) (h : A * B ≠ B * A) :
    Submodule.span K {v : V | ∃ a b : K, A v = a • v ∧ B v = b • v} ≠ ⊤ :=
  fun hs => h (commute_of_spanning_common_eigenvectors A B _ (fun _ hv => hv) hs)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- III.01.T02 (1): projections that annihilate one another and add to the identity are
idempotent. -/
theorem complementary_projection_idempotent (P : ι → Module.End K V) (hsum : ∑ k, P k = 1)
    (horth : ∀ k l, k ≠ l → P k * P l = 0) (i : ι) (w : V) : P i (P i w) = P i w := by
  classical
  have hsumv : ∑ k, P k w = w := by
    have h := congrArg (fun f : Module.End K V => f w) hsum
    simpa [LinearMap.sum_apply] using h
  have h := congrArg (P i) hsumv
  rw [map_sum, Finset.sum_eq_single i
    (fun l _ hl => by
      have h := congrArg (fun f : Module.End K V => f w) (horth i l (Ne.symm hl))
      simpa using h)
    (fun hk => absurd (Finset.mem_univ i) hk)] at h
  exact h

/-- III.01.T02 (1), from an eigenspace to the range of a projection: for `A = ∑ aₖ Pₖ` with
distinct values and complementary projections, a vector has the value `aᵢ` of `A` exactly when
it lies in the range of `Pᵢ`. -/
theorem eigenvector_iff_in_range (P : ι → Module.End K V) (a : ι → K)
    (ha : Function.Injective a) (hsum : ∑ k, P k = 1) (horth : ∀ k l, k ≠ l → P k * P l = 0)
    (i : ι) (v : V) : (∑ k, a k • P k) v = a i • v ↔ P i v = v := by
  classical
  have hsumv : ∀ w : V, ∑ k, P k w = w := fun w => by
    have h := congrArg (fun f : Module.End K V => f w) hsum
    simpa [LinearMap.sum_apply] using h
  have horthv : ∀ k l, k ≠ l → ∀ w : V, P k (P l w) = 0 := fun k l hkl w => by
    have h := congrArg (fun f : Module.End K V => f w) (horth k l hkl)
    simpa using h
  have idem : ∀ k (w : V), P k (P k w) = P k w := fun k w => by
    have h := congrArg (P k) (hsumv w)
    rw [map_sum, Finset.sum_eq_single k (fun l _ hl => horthv k l (Ne.symm hl) w)
      (fun hk => absurd (Finset.mem_univ k) hk)] at h
    exact h
  have hA : ∀ w : V, (∑ k, a k • P k) w = ∑ k, a k • P k w := fun w => by
    simp [LinearMap.sum_apply]
  constructor
  · intro h
    have hk : ∀ k, k ≠ i → P k v = 0 := by
      intro k hki
      have h1 := congrArg (P k) h
      rw [hA, map_sum, Finset.sum_eq_single k
        (fun l _ hl => by rw [map_smul, horthv k l (Ne.symm hl) v, smul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), map_smul, idem, map_smul] at h1
      have h2 : (a k - a i) • P k v = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact absurd (ha (sub_eq_zero.mp h3)) hki
      · exact h3
    have h := hsumv v
    rw [Finset.sum_eq_single i (fun k _ hk' => hk k hk')
      (fun hi => absurd (Finset.mem_univ i) hi)] at h
    exact h
  · intro h
    rw [hA, ← h, Finset.sum_eq_single i
      (fun l _ hl => by rw [horthv l i hl v, smul_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), idem]

/-- III.01.T02 (1), the range of `PᵢQⱼ` is the joint eigenspace: for `A = ∑ aₖ Pₖ` and
`B = ∑ bₗ Qₗ` with distinct values, complementary projections, and every `Pₖ` commuting with
every `Qₗ`, a vector has the values `aᵢ` of `A` and `bⱼ` of `B` exactly when `Pᵢ Qⱼ` fixes it. -/
theorem joint_eigenspace_is_range (P : ι → Module.End K V) (Q : κ → Module.End K V) (a : ι → K)
    (b : κ → K) (ha : Function.Injective a) (hb : Function.Injective b)
    (hP : ∑ k, P k = 1) (hQ : ∑ l, Q l = 1)
    (oP : ∀ k l, k ≠ l → P k * P l = 0) (oQ : ∀ k l, k ≠ l → Q k * Q l = 0)
    (hc : ∀ k l, P k * Q l = Q l * P k) (i : ι) (j : κ) (v : V) :
    ((∑ k, a k • P k) v = a i • v ∧ (∑ l, b l • Q l) v = b j • v) ↔ P i (Q j v) = v := by
  rw [eigenvector_iff_in_range P a ha hP oP i v, eigenvector_iff_in_range Q b hb hQ oQ j v]
  have hcv : ∀ w : V, P i (Q j w) = Q j (P i w) := fun w => by
    have h := congrArg (fun f : Module.End K V => f w) (hc i j)
    simpa using h
  have idem : ∀ w : V, P i (P i w) = P i w := fun w =>
    complementary_projection_idempotent P hP oP i w
  have idemQ : ∀ w : V, Q j (Q j w) = Q j w := fun w =>
    complementary_projection_idempotent Q hQ oQ j w
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2, h1]
  · intro h
    have h' : Q j (P i v) = v := by rw [← hcv]; exact h
    exact ⟨calc P i v = P i (P i (Q j v)) := by rw [h]
        _ = P i (Q j v) := idem _
        _ = v := h,
      calc Q j v = Q j (Q j (P i v)) := by rw [h']
        _ = Q j (P i v) := idemQ _
        _ = v := h'⟩

end CommonEigenvectors

section JointPolynomial

variable {K R ι κ : Type*} [Field K] [Ring R] [Algebra K R] [Fintype ι] [Fintype κ]

omit [Field K] [Algebra K R] [Fintype ι] [Fintype κ] in
/-- III.01.T02 (3): an element that commutes with a projection `P` and with a projection `Q`
commutes with the product `P Q`; so an operator commuting with every `Pᵢ` and every `Qⱼ`
commutes with every joint projection `PᵢQⱼ`. -/
theorem operator_commutes_with_joint_projection (T P Q : R) (hP : T * P = P * T) (hQ : T * Q = Q * T) :
    T * (P * Q) = (P * Q) * T := by
  rw [← mul_assoc, hP, mul_assoc, hQ, mul_assoc]

/-- III.01.T02 (2), a general polynomial: for `A = ∑ aᵢ Pᵢ` and `B = ∑ bⱼ Qⱼ` with
complementary projections and every polynomial `p` in two variables, the element
`p(A, B) = ∑ₘ cₘ A^{m₀} B^{m₁}` (the sum over the monomials of `p` with their coefficients) is `∑ᵢⱼ p(aᵢ, bⱼ) Pᵢ Qⱼ`. -/
theorem joint_polynomial (P : ι → R) (Q : κ → R) (a : ι → K) (b : κ → K)
    (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1)
    (oP : ∀ i k, i ≠ k → P i * P k = 0) (oQ : ∀ j l, j ≠ l → Q j * Q l = 0)
    (p : MvPolynomial (Fin 2) K) :
    ∑ m ∈ p.support, p.coeff m • ((∑ i, a i • P i) ^ m 0 * (∑ j, b j • Q j) ^ m 1)
      = ∑ i, ∑ j, MvPolynomial.eval ![a i, b j] p • (P i * Q j) := by
  simp only [joint_monomial P Q a b hP hQ oP oQ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

end JointPolynomial

section JointPolynomialMean

open Matrix

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

/-- III.01.T02 (2), the mean of a general polynomial: `⟨p(A, B)⟩ = ∑ᵢⱼ p(aᵢ, bⱼ) wᵢⱼ` with the
weights `wᵢⱼ = Tr(ρ Pᵢ Qⱼ)`, for every polynomial `p` in two variables. -/
theorem joint_polynomial_expectation (P : ι → Matrix n n ℂ) (Q : κ → Matrix n n ℂ) (a : ι → ℂ)
    (b : κ → ℂ) (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1)
    (oP : ∀ i k, i ≠ k → P i * P k = 0) (oQ : ∀ j l, j ≠ l → Q j * Q l = 0)
    (ρ : Matrix n n ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    (ρ * ∑ m ∈ p.support, p.coeff m • ((∑ i, a i • P i) ^ m 0 * (∑ j, b j • Q j) ^ m 1)).trace
      = ∑ i, ∑ j, MvPolynomial.eval ![a i, b j] p * (ρ * (P i * Q j)).trace := by
  rw [joint_polynomial P Q a b hP hQ oP oQ, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end JointPolynomialMean

section Levels

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- III.01.T04 (1), only countably many levels carry any weight: for unit eigenvectors of a
symmetric operator at pairwise different real levels, the set of those on which a given vector
has a non-zero weight is countable. -/
theorem weighted_levels_countable {ι : Type*} (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (e : ι → E)
    (a : ι → ℝ) (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • e i)
    (hn : ∀ i, ‖e i‖ = 1) (ψ : E) : {i | inner ℂ (e i) ψ ≠ 0}.Countable := by
  have hsum : Summable fun i => ‖inner ℂ (e i) ψ‖ ^ 2 := by
    apply summable_of_sum_le (fun i => by positivity)
    intro s
    exact AbstractPhysics.AbstractStructure.QuantumTheory.atomic_weights_le T hT e a ha he hn s ψ
  have h := hsum.countable_support
  refine h.mono fun i hi => ?_
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hi ⊢
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)

/-- III.01.T03: the weight of the whole line is one for a function of norm one. -/
theorem place_weight_whole_line (ψ : ℝ → ℂ) (hm : AEStronglyMeasurable ψ volume)
    (hψ : eLpNorm ψ 2 volume = 1) : ∫⁻ x in Set.univ, ‖ψ x‖ₑ ^ 2 = 1 := by
  rw [Measure.restrict_univ]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := volume) two_ne_zero hm
  have h2 : ((2 : NNReal) : ENNReal) = 2 := by norm_num
  rw [h2, hψ] at h
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, one_pow] at h
  exact h.symm

/-- Remark after III.01.T03, the direction that needs only one level set: for multiplication by
a real function `h`, if the level set `{h = a}` is null, every function with `h ψ = a ψ` almost
everywhere vanishes almost everywhere. -/
theorem no_eigenfunction_of_null_level {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : α → ℝ) (a : ℝ) (hnull : μ {x | h x = a} = 0) (ψ : α → ℂ)
    (hψ : ∀ᵐ x ∂μ, (h x : ℂ) * ψ x = (a : ℂ) * ψ x) : ψ =ᵐ[μ] 0 := by
  have h1 : ∀ᵐ x ∂μ, x ∉ {x | h x = a} := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hψ, h1] with x hx hxa
  have h2 : ((h x : ℂ) - (a : ℂ)) * ψ x = 0 := by rw [sub_mul, hx, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hxa
  · exact h3

/-- Remark after III.01.T03: for multiplication by a real measurable function `h` on a
σ-finite measure space, a number `a` is an eigenvalue exactly when the level set `{h = a}` has
positive measure. -/
theorem multiplication_eigenvalue_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (h : α → ℝ) (hh : Measurable h) (a : ℝ) :
    (∃ ψ : α → ℂ, MemLp ψ 2 μ ∧ ¬ (ψ =ᵐ[μ] 0) ∧ ∀ᵐ x ∂μ, (h x : ℂ) * ψ x = (a : ℂ) * ψ x)
      ↔ 0 < μ {x | h x = a} := by
  constructor
  · rintro ⟨ψ, -, hne, hψ⟩
    by_contra hpos
    exact hne (no_eigenfunction_of_null_level μ h a (nonpos_iff_eq_zero.mp (not_lt.mp hpos)) ψ hψ)
  · intro hpos
    obtain ⟨ψ, h1, h2, h3⟩ := level_set_eigenfunction μ h hh a hpos
    exact ⟨ψ, h1, h2, Filter.Eventually.of_forall h3⟩

end Levels

section BoundedCostGeneral

/-- Remark after III.01.C01, a general bounded cost: if the non-zero weight spaces are
infinitely many and the cost `w` is bounded, `|w_k| ≤ M`, then infinitely many levels lie in
the one window `[−M, M]`. -/
theorem bounded_cost_window_general {ι : Type*} [Infinite ι] (w : ι → ℝ) (M : ℝ)
    (hw : ∀ k, |w k| ≤ M) : {k | -M ≤ w k ∧ w k ≤ M}.Infinite := by
  have h : {k | -M ≤ w k ∧ w k ≤ M} = Set.univ :=
    Set.eq_univ_of_forall fun k => abs_le.mp (hw k)
  rw [h]
  exact Set.infinite_univ

end BoundedCostGeneral

section Factorization

/-- Used for III.01.C02: the derivative of the hyperbolic tangent is `1 − tanh²`. -/
theorem hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [e]
  convert h using 1
  have h2 := Real.cosh_sq x
  rw [eq_div_iff (pow_ne_zero 2 hc)]
  show (1 - (Real.sinh x / Real.cosh x) ^ 2) * Real.cosh x ^ 2 = _
  rw [div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
  ring

/-- Used for III.01.C02: the square of the hyperbolic tangent is `1 − sech²`. -/
theorem tanh_sq_eq (x : ℝ) : Real.tanh x ^ 2 = 1 - 1 / Real.cosh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h2 := Real.cosh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hc)]
  linarith

/-- III.01.C02, the first product: with `A ψ = ψ' + tanh x · ψ` and
`A* φ = −φ' + tanh x · φ`, for a twice differentiable `ψ`,
`A*(Aψ) = −ψ'' + (1 − 2 sech² x) ψ` at every point. -/
theorem factor_product_first (ψ ψ' : ℝ → ℂ) (ψ'' : ℂ) (x : ℝ)
    (h1 : ∀ y, HasDerivAt ψ (ψ' y) y) (h2 : HasDerivAt ψ' ψ'' x) :
    ∃ d : ℂ, HasDerivAt (fun y => ψ' y + (Real.tanh y : ℂ) * ψ y) d x ∧
      -d + (Real.tanh x : ℂ) * (ψ' x + (Real.tanh x : ℂ) * ψ x)
        = -ψ'' + (1 - 2 / (Real.cosh x : ℂ) ^ 2) * ψ x := by
  have ht := (hasDerivAt_tanh_real x).ofReal_comp
  refine ⟨_, h2.add (ht.mul (h1 x)), ?_⟩
  have hT : (Real.tanh x : ℂ) ^ 2 = 1 - 1 / (Real.cosh x : ℂ) ^ 2 := by
    exact_mod_cast tanh_sq_eq x
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  linear_combination (2 * ψ x) * hT

/-- III.01.C02, the second product: for a twice differentiable `φ`,
`A(A*φ) = −φ'' + φ` at every point. -/
theorem factor_product_second (φ φ' : ℝ → ℂ) (φ'' : ℂ) (x : ℝ)
    (h1 : ∀ y, HasDerivAt φ (φ' y) y) (h2 : HasDerivAt φ' φ'' x) :
    ∃ d : ℂ, HasDerivAt (fun y => -φ' y + (Real.tanh y : ℂ) * φ y) d x ∧
      d + (Real.tanh x : ℂ) * (-φ' x + (Real.tanh x : ℂ) * φ x) = -φ'' + φ x := by
  have ht := (hasDerivAt_tanh_real x).ofReal_comp
  refine ⟨_, h2.neg.add (ht.mul (h1 x)), ?_⟩
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  ring

/-- III.01.C02: `X = tanh x` satisfies `X' + X² = 1`, the second principle with a constant
source. -/
theorem tanh_second_core_form (x : ℝ) :
    ∃ d : ℝ, HasDerivAt Real.tanh d x ∧ d + Real.tanh x ^ 2 = 1 :=
  ⟨_, hasDerivAt_tanh_real x, by ring⟩

/-- III.01.C02, the kernel of `A`: every differentiable solution of `ψ' + tanh x · ψ = 0` on the
line is a constant multiple of `sech x`, and `sech x` is a solution. -/
theorem factor_kernel (ψ ψ' : ℝ → ℂ) (h1 : ∀ y, HasDerivAt ψ (ψ' y) y)
    (h0 : ∀ y, ψ' y + (Real.tanh y : ℂ) * ψ y = 0) :
    ∃ C : ℂ, ∀ y, ψ y = C / (Real.cosh y : ℂ) := by
  have hd : ∀ y, HasDerivAt (fun z => ψ z * (Real.cosh z : ℂ)) 0 y := by
    intro y
    have h := (h1 y).mul (Real.hasDerivAt_cosh y).ofReal_comp
    convert h using 1
    have hc : (Real.cosh y : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos y).ne'
    have e : (Real.tanh y : ℂ) = (Real.sinh y : ℂ) / (Real.cosh y : ℂ) := by
      rw [Real.tanh_eq_sinh_div_cosh]; push_cast; rfl
    have h3 := h0 y
    rw [e] at h3
    field_simp at h3
    linear_combination -h3
  refine ⟨ψ 0 * (Real.cosh 0 : ℂ), fun y => ?_⟩
  have hc : (Real.cosh y : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos y).ne'
  have k := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  rw [← k]
  field_simp

/-- III.01.C02: `sech x` solves `A ψ = 0`. -/
theorem sech_in_kernel (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun y => 1 / Real.cosh y) d x ∧ d + Real.tanh x * (1 / Real.cosh x) = 0 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ⟨_, (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_cosh x) hc, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- III.01.C02, `A* φ = 0` has no square-integrable solution other than zero: every
differentiable solution of `−φ' + tanh x · φ = 0` on the line is a constant multiple of
`cosh x`, and it is square-integrable only when it vanishes. -/
theorem partner_kernel_trivial (φ φ' : ℝ → ℂ) (h1 : ∀ y, HasDerivAt φ (φ' y) y)
    (h0 : ∀ y, -φ' y + (Real.tanh y : ℂ) * φ y = 0)
    (hL : MeasureTheory.MemLp φ 2 MeasureTheory.volume) : ∀ y, φ y = 0 := by
  have hd : ∀ y, HasDerivAt (fun z => φ z / (Real.cosh z : ℂ)) 0 y := by
    intro y
    have hc : (Real.cosh y : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos y).ne'
    have h := (h1 y).div (Real.hasDerivAt_cosh y).ofReal_comp hc
    convert h using 1
    have e : (Real.tanh y : ℂ) = (Real.sinh y : ℂ) / (Real.cosh y : ℂ) := by
      rw [Real.tanh_eq_sinh_div_cosh]; push_cast; rfl
    have h3 := h0 y
    rw [e] at h3
    field_simp at h3
    rw [eq_comm, div_eq_zero_iff]
    left
    linear_combination -h3
  have hconst : ∀ y, φ y = φ 0 * (Real.cosh y : ℂ) := by
    intro y
    have hc : (Real.cosh y : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos y).ne'
    have k := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
      (fun z => (hd z).deriv) y 0
    simp only [Real.cosh_zero, Complex.ofReal_one, div_one] at k
    rw [← k]
    field_simp
  have hz : φ 0 = 0 := by
    have hconstL : MeasureTheory.MemLp (fun _ : ℝ => φ 0) 2 MeasureTheory.volume := by
      refine hL.mono MeasureTheory.aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun y => ?_)
      rw [hconst y, norm_mul]
      have : (1 : ℝ) ≤ ‖(Real.cosh y : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos y)]
        exact Real.one_le_cosh y
      nlinarith [norm_nonneg (φ 0)]
    rcases (MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)).mp hconstL with h | h
    · exact h
    · simp at h
  intro y
  rw [hconst y, hz, zero_mul]

end Factorization

/-! ## Chapter 2: quantum mechanics -/

section FreeMode

variable {ι : Type*} [Fintype ι]

/-- III.02.T02, the last relation in any finite number of dimensions: for a free mode with
`a ω = b |k|²` and the readings `E = a ω`, `p = a k`, one has `E = |p|²/2m` with
`m = a²/2b`. -/
theorem free_energy_momentum_general (a b ω : ℝ) (k : ι → ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * ω = b * (k ⬝ᵥ k)) :
    a * ω = ((a • k) ⬝ᵥ (a • k)) / (2 * (a ^ 2 / (2 * b))) := by
  rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- III.02.T02, both sentences together in any finite number of dimensions: a mode with
non-zero amplitude solves the equation with `V = 0` at a point exactly when the readings
`E = a ω`, `p = a k` satisfy `E = |p|²/2m`, `m = a²/2b`. -/
theorem free_mode_solves_iff (a b ω : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (k : ι → ℝ) (A : ℂ)
    (hA : A ≠ 0) (t : ℝ) (x : ι → ℝ) :
    Complex.I * a * (-Complex.I * ω * planeMode k ω A t x)
        = -(b : ℂ) * ∑ j, -((k j : ℂ) ^ 2) * planeMode k ω A t x
          + ((0 : ℝ) : ℂ) * planeMode k ω A t x
      ↔ a * ω = ((a • k) ⬝ᵥ (a • k)) / (2 * (a ^ 2 / (2 * b))) := by
  rw [mode_solves_iff a b 0 ω k A hA t x]
  have e : ((a • k) ⬝ᵥ (a • k)) / (2 * (a ^ 2 / (2 * b))) = b * ∑ j, k j ^ 2 + 0 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct]
    simp only [← sq, add_zero]
    field_simp
  rw [e]

end FreeMode

section FormSpace

open InnerProductSpace ContinuousLinearMap AbstractPhysics.QuantumPhysics.QuantumFieldTheory

variable {V Vt H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- III.02.C02 and III.07.C03 (1), the two form norms are equivalent: if the new form is the
old one plus the form of a bounded non-negative `B`, then
`‖e v‖ ≤ ‖v‖ ≤ √(1 + ‖B‖ ‖j‖²) ‖e v‖`, where `‖v‖` is the new form norm and `‖e v‖` the old
one. -/
theorem form_norms_comparable (j : V →L[ℂ] H) (jt : Vt →ₗ[ℂ] H) (e : Vt ≃ₗ[ℂ] V) (B : H →L[ℂ] H)
    (hj : ∀ v, j (e v) = jt v) (hB : ∀ x : H, 0 ≤ (inner ℂ x (B x)).re)
    (hform : ∀ v u : Vt, inner ℂ v u = inner ℂ (e v) (e u) + inner ℂ (jt v) (B (jt u)))
    (v : Vt) : ‖e v‖ ≤ ‖v‖ ∧ ‖v‖ ≤ Real.sqrt (1 + ‖B‖ * ‖j‖ ^ 2) * ‖e v‖ := by
  have h1 : ‖v‖ ^ 2 = ‖e v‖ ^ 2 + (inner ℂ (jt v) (B (jt v))).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, ← inner_self_eq_norm_sq (𝕜 := ℂ) (e v), hform v v]
    rfl
  have h2 : (inner ℂ (jt v) (B (jt v))).re ≤ ‖B‖ * ‖j‖ ^ 2 * ‖e v‖ ^ 2 := by
    have a1 : (inner ℂ (jt v) (B (jt v))).re ≤ ‖jt v‖ * ‖B (jt v)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have a2 : ‖B (jt v)‖ ≤ ‖B‖ * ‖jt v‖ := B.le_opNorm _
    have a3 : ‖jt v‖ ≤ ‖j‖ * ‖e v‖ := by rw [← hj]; exact j.le_opNorm _
    have a4 : ‖jt v‖ * ‖B (jt v)‖ ≤ ‖B‖ * ‖jt v‖ ^ 2 := by
      nlinarith [norm_nonneg (jt v)]
    have a5 : ‖jt v‖ ^ 2 ≤ (‖j‖ * ‖e v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) a3 2
    have a6 : ‖B‖ * ‖jt v‖ ^ 2 ≤ ‖B‖ * (‖j‖ * ‖e v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left a5 (norm_nonneg B)
    calc (inner ℂ (jt v) (B (jt v))).re ≤ ‖B‖ * (‖j‖ * ‖e v‖) ^ 2 := a1.trans (a4.trans a6)
      _ = ‖B‖ * ‖j‖ ^ 2 * ‖e v‖ ^ 2 := by ring
  have hc : 0 ≤ 1 + ‖B‖ * ‖j‖ ^ 2 := by positivity
  constructor
  · have := hB (jt v)
    nlinarith [norm_nonneg (e v), norm_nonneg v]
  · have h3 : ‖v‖ ^ 2 ≤ (Real.sqrt (1 + ‖B‖ * ‖j‖ ^ 2) * ‖e v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, h1]
      nlinarith
    exact le_of_sq_le_sq h3 (by positivity)

omit [CompleteSpace H] in
/-- III.02.C02 and III.07.C03, the completeness of the new form space: if the new form is
the old one plus the form of a bounded non-negative `B` and the old form space is complete
(the old form is closed), the new form space is complete (the new form is closed). -/
theorem new_form_space_complete (j : V →L[ℂ] H) (jt : Vt →ₗ[ℂ] H) (e : Vt ≃ₗ[ℂ] V)
    (B : H →L[ℂ] H) (hj : ∀ v, j (e v) = jt v) (hB : ∀ x : H, 0 ≤ (inner ℂ x (B x)).re)
    (hform : ∀ v u : Vt, inner ℂ v u = inner ℂ (e v) (e u) + inner ℂ (jt v) (B (jt u))) :
    CompleteSpace Vt := by
  have hc := form_norms_comparable j jt e B hj hB hform
  let E : Vt ≃L[ℂ] V := e.toContinuousLinearEquivOfBounds 1 (Real.sqrt (1 + ‖B‖ * ‖j‖ ^ 2))
    (fun v => by rw [one_mul]; exact (hc v).1)
    (fun w => by
      have h := (hc (e.symm w)).2
      rwa [LinearEquiv.apply_symm_apply] at h)
  exact (completeSpace_congr (e := E.toEquiv) E.isUniformEmbedding).mpr inferInstance

/-- III.02.C02 and III.07.C03 (2), the operator of the sum with the completeness derived: if
the new form is the old one plus the form of a bounded non-negative `B`, the new form space is
complete, and the operator of the new form has the same domain as that of the old one and is
its sum with `B` there. -/
theorem ham_of_sum_nonneg (j : V →L[ℂ] H) (jt : Vt →L[ℂ] H) (e : Vt ≃ₗ[ℂ] V) (B : H →L[ℂ] H)
    (hd : DenseRange j) (hj : ∀ v, j (e v) = jt v) (hB : ∀ x : H, 0 ≤ (inner ℂ x (B x)).re)
    (hform : ∀ v u : Vt, inner ℂ v u = inner ℂ (e v) (e u) + inner ℂ (jt v) (B (jt u))) :
    ∃ _ : CompleteSpace Vt, (Ham jt).domain = (Ham j).domain ∧
      ∀ (x : H) (hx : x ∈ (Ham j).domain) (hxt : x ∈ (Ham jt).domain),
        Ham jt ⟨x, hxt⟩ = Ham j ⟨x, hx⟩ + B x :=
  ⟨new_form_space_complete j (jt : Vt →ₗ[ℂ] H) e B hj hB hform,
    @ham_of_sum V Vt H _ _ _ _ _ (new_form_space_complete j (jt : Vt →ₗ[ℂ] H) e B hj hB hform)
      _ _ _ j jt e B hd hj hform⟩

end FormSpace

section Conservation

open Matrix AbstractPhysics.AbstractStructure.Statistics

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.02.T06, the states of matrices separate: a matrix whose mean vanishes in every state
(positive semidefinite, of trace one) is zero. -/
theorem matrix_states_separate (C : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (ρ * C).trace = 0) : C = 0 := by
  have q : ∀ v : n → ℂ, star v ⬝ᵥ C *ᵥ v = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    set r : ℝ := ∑ i, ‖v i‖ ^ 2 with hr
    have hvv : star v ⬝ᵥ v = (r : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hr, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ => by
        rw [RCLike.star_def, Complex.conj_mul']
    have hrpos : 0 < r := by
      have h0 : 0 ≤ r := Finset.sum_nonneg fun i _ => by positivity
      rcases h0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hv
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h1.symm i
          (Finset.mem_univ i)
        simpa using this
    set s : ℝ := (Real.sqrt r)⁻¹ with hs
    have hss : s * s * r = 1 := by
      rw [hs, ← mul_inv, Real.mul_self_sqrt hrpos.le, inv_mul_cancel₀ hrpos.ne']
    set w : n → ℂ := (s : ℂ) • v with hw
    have hsw : star w = (s : ℂ) • star v := by
      rw [hw, star_smul]; simp
    have h1 := h (vecMulVec w (star w)) (posSemidef_vecMulVec_self_star w) (by
      rw [Matrix.trace_vecMulVec, hsw, hw, smul_dotProduct, dotProduct_smul, dotProduct_comm, hvv]
      simp only [smul_eq_mul]
      exact_mod_cast (by rw [← mul_assoc]; exact hss : s * (s * r) = 1))
    rw [trace_vecMulVec_mul, hsw, hw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h1
    have hs0 : (s : ℂ) ≠ 0 := by
      have : s ≠ 0 := by
        rw [hs]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr hrpos)
      exact_mod_cast this
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hs0
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hs0
      · exact h3
  have b : ∀ u v : n → ℂ, star u ⬝ᵥ C *ᵥ v = 0 := by
    intro u v
    have h1 := q (u + v)
    have h2 := q (u + Complex.I • v)
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, q u, q v, star_smul,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_add, add_zero,
      RCLike.star_def, Complex.conj_I] at h1 h2
    have h3 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have h4 : Complex.I * (star u ⬝ᵥ C *ᵥ v) - Complex.I * (star v ⬝ᵥ C *ᵥ u) = 0 := by
      linear_combination h2
    have h5 : star u ⬝ᵥ C *ᵥ v - star v ⬝ᵥ C *ᵥ u = 0 := by
      linear_combination (-Complex.I) * h4 - (star u ⬝ᵥ C *ᵥ v - star v ⬝ᵥ C *ᵥ u) * h3
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h5
  ext i j
  have h1 := b (Pi.single i 1) (Pi.single j 1)
  simpa using h1

/-- III.02.T06 for matrices, with the restriction to states: the rate `Tr([H, ρ] A)/(i a)` of
the mean of `A` vanishes in every state `ρ` exactly when `A` commutes with `H`. -/
theorem constant_mean_iff_commute_states (H A : Matrix n n ℂ) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → ((H * ρ - ρ * H) * A).trace = 0)
      ↔ A * H = H * A := by
  constructor
  · intro h
    rw [← sub_eq_zero]
    exact matrix_states_separate _ fun ρ h1 h2 => by rw [← mean_rate_pairing]; exact h ρ h1 h2
  · intro h ρ _ _
    rw [mean_rate_pairing, h, sub_self, mul_zero, Matrix.trace_zero]

omit [DecidableEq n] in
/-- III.02.T06, the rate as a derivative: along a path of matrices `ρ` with the entrywise
derivative `ρ' = [H, ρ]/(i a)` at `t`, the mean `Tr(ρ A)` of an observable `A` without explicit
dependence on time has the derivative `Tr(ρ D_H A)` with `D_H A = [A, H]/(i a)`. -/
theorem mean_rate_derivative (H A : Matrix n n ℂ) (a : ℝ) (ρ : ℝ → Matrix n n ℂ) (t : ℝ)
    (hρ : ∀ i j, HasDerivAt (fun s => ρ s i j)
      (((1 / (Complex.I * a)) • (H * ρ t - ρ t * H)) i j) t) :
    HasDerivAt (fun s => (ρ s * A).trace)
      ((ρ t * ((1 / (Complex.I * a)) • (A * H - H * A))).trace) t := by
  have h := energy_rate_product_rule ρ (fun _ => A) ((1 / (Complex.I * a)) • (H * ρ t - ρ t * H))
    0 t hρ (fun i j => hasDerivAt_const t (A i j))
  convert h using 1
  rw [Matrix.mul_zero, Matrix.trace_zero, add_zero, Matrix.smul_mul, Matrix.trace_smul,
    mean_rate_pairing, Matrix.mul_smul, Matrix.trace_smul]

/-- III.02.T06, a constant mean in every state: for matrices, the derivative of the mean of `A`
along every path of states obeying `i a ρ' = [H, ρ]` is nought for every state exactly when
`A` commutes with `H` (here `a ≠ 0`). -/
theorem conserved_iff_commute_matrices (H A : Matrix n n ℂ) (a : ℝ) (ha : a ≠ 0) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
        (ρ * ((1 / (Complex.I * a)) • (A * H - H * A))).trace = 0) ↔ A * H = H * A := by
  have hne : (1 / (Complex.I * a)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha))
  constructor
  · intro h
    have h0 := matrix_states_separate _ h
    rw [← sub_eq_zero]
    exact (smul_eq_zero.mp h0).resolve_left hne
  · intro h ρ _ _
    rw [h, sub_self, smul_zero, mul_zero, Matrix.trace_zero]

omit [Fintype n] [DecidableEq n] in
/-- III.02.T06 in a realization whose states separate the elements of the algebra: an
observable `X` has the rate `φ(D_H X)`, `D_H X = [X, H]/(i a)`, equal to nought in every state
exactly when `[X, H] = 0`. -/
theorem conserved_iff_commute_of_separating {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (hsep : ∀ x : A, (∀ s : State A, s.φ x = 0) → x = 0) (X H : A) (a : ℝ)
    (ha : a ≠ 0) :
    (∀ s : State A, s.φ ((1 / (Complex.I * a)) • (X * H - H * X)) = 0) ↔ X * H = H * X := by
  have hne : (1 / (Complex.I * a)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha))
  constructor
  · intro h
    rw [← sub_eq_zero]
    apply hsep
    intro s
    have h1 := h s
    rw [map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hne
  · intro h s
    rw [h, sub_self, smul_zero, map_zero]

end Conservation

section MadelungRegion

/-- III.02.T08, the identity on a region: let `U` be an open set of the line (the region where
the amplitude is positive) containing `x`. For an amplitude `ρ` and a phase `σ` that are
differentiable in time at `(t, x)`, differentiable in the coordinate at every point of `U`, and
twice differentiable in the coordinate at `x`, the wave `ψ = ρ e^{iσ}` has the derivatives
`∂ₜψ` at `(t, x)`, `∂ₓψ` on `U` and `∂ₓ²ψ` at `x`, with
`i ∂ₜψ + c ∂ₓ²ψ − V ψ = e^{iσ}(i 𝒞 − ℋ)` at `(t, x)`; hence the wave equation holds at
`(t, x)` exactly when `𝒞 = 0` and `ℋ = 0` there. No derivative is assumed outside `U`. -/
theorem madelung_identity_on_region (c V : ℝ) (ρ σ : ℝ → ℝ → ℝ) (t x ρt σt : ℝ) (U : Set ℝ)
    (_hU : IsOpen U) (hxU : x ∈ U) (ρx σx : ℝ → ℝ) (ρxx σxx : ℝ)
    (hρt : HasDerivAt (fun s => ρ s x) ρt t) (hσt : HasDerivAt (fun s => σ s x) σt t)
    (hρx : ∀ y ∈ U, HasDerivAt (fun z => ρ t z) (ρx y) y)
    (hσx : ∀ y ∈ U, HasDerivAt (fun z => σ t z) (σx y) y)
    (hρxx : HasDerivAt ρx ρxx x) (hσxx : HasDerivAt σx σxx x) :
    ∃ (ψt : ℂ) (ψx : ℝ → ℂ) (ψxx : ℂ),
      HasDerivAt (fun s => (ρ s x : ℂ) * Complex.exp (Complex.I * (σ s x : ℂ))) ψt t ∧
      (∀ y ∈ U,
        HasDerivAt (fun z => (ρ t z : ℂ) * Complex.exp (Complex.I * (σ t z : ℂ))) (ψx y) y) ∧
      HasDerivAt ψx ψxx x ∧
      Complex.I * ψt + c * ψxx - V * ((ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ)))
        = Complex.exp (Complex.I * (σ t x : ℂ))
          * (Complex.I * ((ρt + 2 * c * (ρx x * σx x) + c * ρ t x * σxx : ℝ) : ℂ)
            - ((ρ t x * σt + c * ρ t x * (σx x * σx x) + V * ρ t x - c * ρxx : ℝ) : ℂ)) ∧
      (Complex.I * ψt + c * ψxx - V * ((ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ))) = 0
        ↔ ρt + 2 * c * (ρx x * σx x) + c * ρ t x * σxx = 0 ∧
          ρ t x * σt + c * ρ t x * (σx x * σx x) + V * ρ t x - c * ρxx = 0) := by
  have ht := hρt.ofReal_comp.mul ((hσt.ofReal_comp.const_mul Complex.I).cexp)
  have hx : ∀ y ∈ U, HasDerivAt (fun z => (ρ t z : ℂ) * Complex.exp (Complex.I * (σ t z : ℂ)))
      ((ρx y : ℂ) * Complex.exp (Complex.I * (σ t y : ℂ))
        + (ρ t y : ℂ) * (Complex.exp (Complex.I * (σ t y : ℂ)) * (Complex.I * (σx y : ℂ)))) y :=
    fun y hy => (hρx y hy).ofReal_comp.mul (((hσx y hy).ofReal_comp.const_mul Complex.I).cexp)
  have he := ((hσx x hxU).ofReal_comp.const_mul Complex.I).cexp
  have d1 := hρxx.ofReal_comp.mul he
  have d2 := (hρx x hxU).ofReal_comp.mul (he.mul (hσxx.ofReal_comp.const_mul Complex.I))
  have hxx : HasDerivAt (fun y => (ρx y : ℂ) * Complex.exp (Complex.I * (σ t y : ℂ))
        + (ρ t y : ℂ) * (Complex.exp (Complex.I * (σ t y : ℂ)) * (Complex.I * (σx y : ℂ)))) _ x :=
    d1.add d2
  have key : Complex.I * ((ρt : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ))
          + (ρ t x : ℂ) * (Complex.exp (Complex.I * (σ t x : ℂ)) * (Complex.I * (σt : ℂ))))
        + c * ((ρxx : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ))
            + (ρx x : ℂ) * (Complex.exp (Complex.I * (σ t x : ℂ)) * (Complex.I * (σx x : ℂ)))
          + ((ρx x : ℂ) * (Complex.exp (Complex.I * (σ t x : ℂ)) * (Complex.I * (σx x : ℂ)))
            + (ρ t x : ℂ) * (Complex.exp (Complex.I * (σ t x : ℂ)) * (Complex.I * (σx x : ℂ))
                * (Complex.I * (σx x : ℂ))
              + Complex.exp (Complex.I * (σ t x : ℂ)) * (Complex.I * (σxx : ℂ)))))
        - V * ((ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ)))
      = Complex.exp (Complex.I * (σ t x : ℂ))
          * (Complex.I * ((ρt + 2 * c * (ρx x * σx x) + c * ρ t x * σxx : ℝ) : ℂ)
            - ((ρ t x * σt + c * ρ t x * (σx x * σx x) + V * ρ t x - c * ρxx : ℝ) : ℂ)) := by
    push_cast
    linear_combination (c * (ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ)) * (σx x : ℂ) ^ 2
      + Complex.exp (Complex.I * (σ t x : ℂ)) * (ρ t x : ℂ) * σt) * Complex.I_mul_I
  refine ⟨_, _, _, ht, hx, hxx, by simp only [Pi.mul_apply]; exact key, ?_⟩
  simp only [Pi.mul_apply]
  rw [key]
  constructor
  · intro h
    have h1 := (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.mul_im, Complex.zero_im,
      zero_mul, one_mul, mul_zero, zero_sub, sub_zero, zero_add] at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- III.02.T08, the two statistical equations as statements on functions: with `r = ρ²`,
`σ = s/a`, `c = a/2m` and `V` replaced by `V/a`, where the amplitude `ρ` is not zero, the
density `r = ρ²` has the time derivative `2ρ ∂ₜρ`, the current `r ∂ₓs/m` has the derivative
`(2ρ ∂ₓρ ∂ₓs + ρ² ∂ₓ²s)/m` (the product rule), `𝒞 = 0` is the continuity equation
`∂ₜr + ∂ₓ(r ∂ₓs/m) = 0`, and `ℋ = 0` is
`∂ₜs + (∂ₓs)²/2m + V − (a²/2m) ∂ₓ²ρ/ρ = 0`. -/
theorem madelung_statistical_functions (a m V : ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
    (ρ s : ℝ → ℝ → ℝ) (t x ρt st : ℝ) (U : Set ℝ) (_hU : IsOpen U) (hxU : x ∈ U)
    (ρx sx : ℝ → ℝ) (ρxx sxx : ℝ) (hρ : ρ t x ≠ 0)
    (hρt : HasDerivAt (fun τ => ρ τ x) ρt t) (_hst : HasDerivAt (fun τ => s τ x) st t)
    (hρx : ∀ y ∈ U, HasDerivAt (fun z => ρ t z) (ρx y) y)
    (_hsx : ∀ y ∈ U, HasDerivAt (fun z => s t z) (sx y) y)
    (_hρxx : HasDerivAt ρx ρxx x) (hsxx : HasDerivAt sx sxx x) :
    ∃ rt jx : ℝ,
      HasDerivAt (fun τ => ρ τ x ^ 2) rt t ∧
      HasDerivAt (fun y => ρ t y ^ 2 * sx y / m) jx x ∧
      (ρt + 2 * (a / (2 * m)) * (ρx x * (sx x / a)) + a / (2 * m) * ρ t x * (sxx / a) = 0
        ↔ rt + jx = 0) ∧
      (ρ t x * (st / a) + a / (2 * m) * ρ t x * (sx x / a * (sx x / a)) + V / a * ρ t x
          - a / (2 * m) * ρxx = 0
        ↔ st + sx x ^ 2 / (2 * m) + V - a ^ 2 / (2 * m) * (ρxx / ρ t x) = 0) := by
  have d1 : HasDerivAt (fun τ => ρ τ x ^ 2) (2 * ρ t x * ρt) t := by
    have h := hρt.pow 2
    convert h using 1
    simp
  have d2 : HasDerivAt (fun y => ρ t y ^ 2 * sx y / m)
      ((2 * ρ t x * ρx x * sx x + ρ t x ^ 2 * sxx) / m) x := by
    have h := (((hρx x hxU).pow 2).mul hsxx).div_const m
    convert h using 1
    simp
  obtain ⟨e1, e2⟩ := madelung_statistical_form a m (ρ t x) ρt (ρx x) ρxx st (sx x) sxx V ha hm hρ
  refine ⟨_, _, d1, d2, ?_, ?_⟩
  · have e : 2 * (a / (2 * m)) * (ρx x * (sx x / a)) = 2 * (a / (2 * m)) * ρx x * (sx x / a) := by
      ring
    rw [e]
    exact e1
  · have e : sx x / a * (sx x / a) = (sx x / a) ^ 2 := by ring
    rw [e]
    exact e2

end MadelungRegion

section Superposition

open AbstractPhysics.Unification.FurtherStatements

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- III.02.T03, linearity as a statement on functions, in any finite number of dimensions: if
two waves have a time derivative at `(t, x)` and, along every coordinate line through `x`, a
first derivative at every point and a second derivative at `x`, then every complex combination
`α ψ₁ + β ψ₂` has these derivatives, namely the same combinations; and if both waves solve
`i a ∂ₜψ = −b ∑ⱼ ∂ⱼ²ψ + V ψ` at `(t, x)`, so does the combination. -/
theorem wave_superposition_functions (a b : ℝ) (V : (ι → ℝ) → ℝ) (α β : ℂ)
    (ψ₁ ψ₂ : ℝ → (ι → ℝ) → ℂ) (t : ℝ) (x : ι → ℝ) (τ₁ τ₂ : ℂ) (d₁ d₂ : ι → ℝ → ℂ)
    (l₁ l₂ : ι → ℂ)
    (ht₁ : HasDerivAt (fun s => ψ₁ s x) τ₁ t) (ht₂ : HasDerivAt (fun s => ψ₂ s x) τ₂ t)
    (hd₁ : ∀ j z, HasDerivAt (fun y => ψ₁ t (Function.update x j y)) (d₁ j z) z)
    (hd₂ : ∀ j z, HasDerivAt (fun y => ψ₂ t (Function.update x j y)) (d₂ j z) z)
    (hl₁ : ∀ j, HasDerivAt (d₁ j) (l₁ j) (x j)) (hl₂ : ∀ j, HasDerivAt (d₂ j) (l₂ j) (x j))
    (h₁ : Complex.I * a * τ₁ = -b * ∑ j, l₁ j + V x * ψ₁ t x)
    (h₂ : Complex.I * a * τ₂ = -b * ∑ j, l₂ j + V x * ψ₂ t x) :
    HasDerivAt (fun s => α * ψ₁ s x + β * ψ₂ s x) (α * τ₁ + β * τ₂) t ∧
    (∀ j z, HasDerivAt (fun y => α * ψ₁ t (Function.update x j y)
        + β * ψ₂ t (Function.update x j y)) (α * d₁ j z + β * d₂ j z) z) ∧
    (∀ j, HasDerivAt (fun z => α * d₁ j z + β * d₂ j z) (α * l₁ j + β * l₂ j) (x j)) ∧
    Complex.I * a * (α * τ₁ + β * τ₂)
      = -b * ∑ j, (α * l₁ j + β * l₂ j) + V x * (α * ψ₁ t x + β * ψ₂ t x) := by
  refine ⟨(ht₁.const_mul α).add (ht₂.const_mul β),
    fun j z => ((hd₁ j z).const_mul α).add ((hd₂ j z).const_mul β),
    fun j => ((hl₁ j).const_mul α).add ((hl₂ j).const_mul β), ?_⟩
  have h := schrodinger_superposition a b (V x) α β (ψ₁ t x) (ψ₂ t x) τ₁ τ₂ (∑ j, l₁ j)
    (∑ j, l₂ j) h₁ h₂
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Superposition

section Variations

open MeasureTheory

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- III.02.C01, the converse step: if a continuous function `R` on a finite-dimensional real
space (space and time) satisfies `∫ e R = 0` for every smooth `e` of compact support, then
`R = 0` at every point. With `R = i a ∂ₜψ + b ∇²ψ − V ψ` this gives the wave equation from the
vanishing of the variation for all variations. -/
theorem wave_variations_determine_equation (μ : Measure E) [μ.IsAddHaarMeasure] (R : E → ℂ)
    (hR : Continuous R)
    (h : ∀ e : E → ℂ, ContDiff ℝ ∞ e → HasCompactSupport e → ∫ x, e x * R x ∂μ = 0) :
    ∀ x, R x = 0 := by
  have hae : ∀ᵐ x ∂μ, R x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hR.locallyIntegrable fun g hg hgc => ?_
    have h1 := h (fun x => (g x : ℂ)) (Complex.ofRealCLM.contDiff.comp hg)
      (hgc.comp_left Complex.ofReal_zero)
    simpa [Complex.real_smul] using h1
  have hfun : R = fun _ => (0 : ℂ) :=
    (hR.ae_eq_iff_eq μ continuous_const).mp hae
  intro x
  rw [hfun]

end Variations

section RateOfPlace

/-- III.02.T11 (3), the group rate is strictly increasing in the momentum: for a rest reading
`ε₀ > 0` and `c ≠ 0`, `V(P) = c² P / √(ε₀² + c² P²)` is strictly increasing, so that a rate
determined exactly is a momentum determined exactly. -/
theorem group_rate_strictMono (c e : ℝ) (hc : c ≠ 0) (he : 0 < e) :
    StrictMono (fun p : ℝ => c ^ 2 * p / Real.sqrt (e ^ 2 + c ^ 2 * p ^ 2)) ∧
      Function.Injective (fun p : ℝ => c ^ 2 * p / Real.sqrt (e ^ 2 + c ^ 2 * p ^ 2)) := by
  have h : StrictMono (fun p : ℝ => c ^ 2 * p / Real.sqrt (e ^ 2 + c ^ 2 * p ^ 2)) := by
    apply strictMono_of_deriv_pos
    intro P
    rw [(AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.group_rate_derivative c e P he).deriv]
    have hpos : 0 < e ^ 2 + c ^ 2 * P ^ 2 := by positivity
    have hs : 0 < Real.sqrt (e ^ 2 + c ^ 2 * P ^ 2) := Real.sqrt_pos.mpr hpos
    positivity
  exact ⟨h, h.injective⟩

end RateOfPlace

section DensityIdentity

open MeasureTheory

/-- III.02.T09, the identity behind the inequality of Cramér and Rao: for a differentiable
density `r` on the line of integral one, with `(x − c) r` and `(x − c) r'` integrable,
`1 = −∫ (x − c) ∂ₓr dx` for every real `c`, in particular for the mean `c = ⟨x⟩`. -/
theorem density_score_identity (r r' : ℝ → ℝ) (c : ℝ) (hr : ∀ x, HasDerivAt r (r' x) x)
    (hint : Integrable r) (hnorm : ∫ x, r x = 1) (h2 : Integrable (fun x => (x - c) * r' x))
    (h3 : Integrable (fun x => (x - c) * r x)) : 1 = -∫ x, (x - c) * r' x := by
  have hu : ∀ x ∈ tsupport r, HasDerivAt (fun x : ℝ => x - c) ((fun _ : ℝ => (1 : ℝ)) x) x :=
    fun x _ => (hasDerivAt_id x).sub_const c
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x - c)
    (u' := fun _ => (1 : ℝ)) (v := r) (v' := r') hu (fun x _ => hr x) h2
    (by convert hint using 1; funext x; simp) h3
  rw [h]
  simp [hnorm]

end DensityIdentity

/-! ## Chapter 3: measurement -/

section Measurement

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- III.03.T05, independence of a phase: for a number `z` of modulus one, the image
`(zU) S (zU)†` of `S` is `U S U†`. -/
theorem conjugation_phase_independent (S U : Matrix n n ℂ) (z : ℂ) (hz : star z * z = 1) :
    (z • U) * S * (z • U)ᴴ = U * S * Uᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm z (star z), hz, one_smul]

omit [DecidableEq n] in
/-- III.03.T05, independence of a phase: the squared distance `Tr[(S − U S U†)²]` of a state
from its evolved image does not depend on a phase of `U`. -/
theorem projector_distance_phase_independent (S U : Matrix n n ℂ) (z : ℂ) (hz : star z * z = 1) :
    ((S - (z • U) * S * (z • U)ᴴ)ᴴ * (S - (z • U) * S * (z • U)ᴴ)).trace
      = ((S - U * S * Uᴴ)ᴴ * (S - U * S * Uᴴ)).trace := by
  rw [conjugation_phase_independent S U z hz]

/-- Used for the remark after III.03.C01: the sum of `E_{cb} M E_{bc}` over all pairs of indices
is `Tr(M)` times the identity. -/
theorem sum_single_mul_mul_single (M : Matrix n n ℂ) :
    ∑ p : n × n, Matrix.single p.2 p.1 (1 : ℂ) * M * Matrix.single p.1 p.2 (1 : ℂ)
      = M.trace • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    have hc : ¬ (c = i ∧ c = j) := by
      rintro ⟨rfl, rfl⟩
      exact hij rfl
    simp only [hc, ↓reduceIte]

/-- Remark after III.03.C01, the map `ρ ↦ Tr(Pρ) τ` is an operation with the weights of the
outcome: for a self-adjoint projection `P` and a state `τ`, there are operators `K_a` with
`∑ K_a ρ K_a† = Tr(Pρ) τ` for every `ρ` and `∑ K_a† K_a = P`. -/
theorem constant_update_is_operation (P τ : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (hτ : τ.PosSemidef) (tτ : τ.trace = 1) :
    ∃ K : n × n → Matrix n n ℂ,
      (∀ ρ : Matrix n n ℂ, ∑ a, K a * ρ * (K a)ᴴ = (P * ρ).trace • τ) ∧
        ∑ a, (K a)ᴴ * K a = P := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, τ = Bᴴ * B := by
    open scoped MatrixOrder in
    exact ⟨CFC.sqrt τ, by
      have h0 : (0 : Matrix n n ℂ) ≤ τ := hτ.nonneg
      have hsa : (CFC.sqrt τ)ᴴ = CFC.sqrt τ := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg τ))
      rw [hsa]
      exact (CFC.sqrt_mul_sqrt_self τ h0).symm⟩
  refine ⟨fun p => Bᴴ * Matrix.single p.2 p.1 (1 : ℂ) * P, fun ρ => ?_, ?_⟩
  · have e : ∀ p : n × n, Bᴴ * Matrix.single p.2 p.1 (1 : ℂ) * P * ρ
          * (Bᴴ * Matrix.single p.2 p.1 (1 : ℂ) * P)ᴴ
        = Bᴴ * (Matrix.single p.2 p.1 (1 : ℂ) * (P * ρ * P) * Matrix.single p.1 p.2 (1 : ℂ))
          * B := by
      intro p
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP,
        Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_mul_mul_single, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← hB, Matrix.trace_mul_cycle, hP2]
  · have e : ∀ p : n × n, (Bᴴ * Matrix.single p.2 p.1 (1 : ℂ) * P)ᴴ
          * (Bᴴ * Matrix.single p.2 p.1 (1 : ℂ) * P)
        = P * (Matrix.single p.1 p.2 (1 : ℂ) * (B * Bᴴ) * Matrix.single p.2 p.1 (1 : ℂ)) * P := by
      intro p
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP,
        Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : ∑ p : n × n, Matrix.single p.1 p.2 (1 : ℂ) * (B * Bᴴ) * Matrix.single p.2 p.1 (1 : ℂ)
        = (B * Bᴴ).trace • (1 : Matrix n n ℂ) := by
      rw [← sum_single_mul_mul_single (B * Bᴴ)]
      exact Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun p => rfl
    rw [h2, Matrix.trace_mul_comm, ← hB, tτ, one_smul, Matrix.mul_one, hP2]

omit [DecidableEq n] in
/-- Remark after III.03.C01: the map `Φ(ρ) = Tr(Pρ) τ`, with `τ` a state on the range of the
projection `P` (`P τ P = τ`), has the weight `Tr(Pρ)` of the outcome, excludes every outcome
`Q` with `Q P = 0`, and is unchanged when it is applied again. -/
theorem constant_update_properties (P τ Q ρ : Matrix n n ℂ) (hP2 : P * P = P)
    (tτ : τ.trace = 1) (hτP : P * τ * P = τ) (hQ : Q * P = 0) :
    ((P * ρ).trace • τ).trace = (P * ρ).trace ∧
      Q * ((P * ρ).trace • τ) * Q = 0 ∧
      (P * ((P * ρ).trace • τ)).trace • τ = (P * ρ).trace • τ := by
  have hPτ : P * τ = τ := by
    rw [← hτP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
  refine ⟨by rw [Matrix.trace_smul, tτ, smul_eq_mul, mul_one], ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← hPτ, ← Matrix.mul_assoc, hQ, Matrix.zero_mul,
      Matrix.zero_mul, smul_zero]
  · rw [Matrix.mul_smul, hPτ, Matrix.trace_smul, tτ, smul_eq_mul, mul_one]

omit [DecidableEq n] in
/-- Remark after III.03.C01, repeatability and exclusion do not single out the update when the
range of `P` carries two different states (rank at least two): for states `ρ ≠ τ` on the range
of `P`, the map `ρ ↦ Tr(Pρ) τ` sends `ρ` to `τ`, while `P ρ P = ρ`. -/
theorem constant_update_differs (P τ ρ : Matrix n n ℂ) (hP2 : P * P = P) (tρ : ρ.trace = 1)
    (hρP : P * ρ * P = ρ) (hne : ρ ≠ τ) : (P * ρ).trace • τ ≠ P * ρ * P := by
  have hPρ : P * ρ = ρ := by
    rw [← hρP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
  rw [hPρ, tρ, one_smul, ← hPρ, hρP]
  exact fun h => hne h.symm

end Measurement

section ReturnAmplitude

open MeasureTheory ComplexConjugate

/-- III.03.T04, the squared return amplitude as a double integral: for a finite measure `μ` on
the line (the spectral measure of the state) and the amplitude `∫ e^{−itλ} dμ(λ)`,
`|∫ e^{−itλ} dμ(λ)|² = ∬ e^{−it(λ−λ')} dμ(λ) dμ(λ')`. -/
theorem return_amplitude_double_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ((Complex.normSq (∫ l, Complex.exp (-Complex.I * t * l) ∂μ) : ℝ) : ℂ)
      = ∫ z : ℝ × ℝ, Complex.exp (-Complex.I * t * (z.1 - z.2)) ∂(μ.prod μ) := by
  have h := integral_prod_mul (μ := μ) (ν := μ) (fun l : ℝ => Complex.exp (-Complex.I * t * l))
    (fun l : ℝ => conj (Complex.exp (-Complex.I * t * l)))
  rw [integral_conj, Complex.mul_conj] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- III.03.T04, the kernel of the time average: the average over `−T ≤ t ≤ T` of
`e^{−itx}` is `sin(Tx)/(Tx)`, read as one at `x = 0`. -/
theorem time_average_kernel (T x : ℝ) (hT : 0 < T) :
    (1 / (2 * T) : ℂ) * ∫ t in (-T)..T, Complex.exp (-Complex.I * t * x)
      = (Real.sinc (T * x) : ℂ) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  by_cases hx : x = 0
  · subst hx
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Real.sinc_zero, Complex.ofReal_one]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hc : (-Complex.I * x : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast hx)
    have e : ∀ t : ℝ, Complex.exp (-Complex.I * t * x) = Complex.exp ((-Complex.I * x) * t) :=
      fun t => by congr 1; ring
    simp only [e]
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hT.ne' hx),
      Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    have e1 : -Complex.I * (x : ℂ) * (T : ℂ) = -((T * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : -Complex.I * (x : ℂ) * ((-T : ℝ) : ℂ) = ((T * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2]
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    push_cast
    field_simp
    linear_combination (Complex.exp (T * x * Complex.I) - Complex.exp (-(T * x * Complex.I)))
      * Complex.I_mul_I

/-- III.03.T04, the identity of the averaged kernel with the average of the squared amplitude:
for a finite measure `μ` on the line (the spectral measure of the state), the average over
`−T ≤ t ≤ T` of `|∫ e^{−itλ} dμ(λ)|²` is the integral of the kernel `sin(T(λ−λ'))/(T(λ−λ'))`
against `μ × μ`. -/
theorem time_average_return_probability (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ)
    (hT : 0 < T) :
    (1 / (2 * T) : ℂ) * ∫ t in (-T)..T,
        ((Complex.normSq (∫ l, Complex.exp (-Complex.I * t * l) ∂μ) : ℝ) : ℂ)
      = ∫ z : ℝ × ℝ, (Real.sinc (T * (z.1 - z.2)) : ℂ) ∂(μ.prod μ) := by
  have hle : -T ≤ T := by linarith
  simp only [return_amplitude_double_integral μ]
  rw [intervalIntegral.integral_of_le hle]
  have hnorm : ∀ (s : ℝ) (z : ℝ × ℝ), ‖Complex.exp (-Complex.I * s * (z.1 - z.2))‖ = 1 := by
    intro s z
    have e : -Complex.I * (s : ℂ) * ((z.1 : ℂ) - (z.2 : ℂ))
        = ((-(s * (z.1 - z.2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hint : Integrable (Function.uncurry fun (s : ℝ) (z : ℝ × ℝ) =>
      Complex.exp (-Complex.I * s * (z.1 - z.2)))
      ((volume.restrict (Set.Ioc (-T) T)).prod (μ.prod μ)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall fun p => (hnorm p.1 p.2).le)
    exact (by fun_prop : Continuous (Function.uncurry fun (s : ℝ) (z : ℝ × ℝ) =>
      Complex.exp (-Complex.I * s * (z.1 - z.2)))).aestronglyMeasurable
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← intervalIntegral.integral_of_le hle]
  have h := time_average_kernel T (z.1 - z.2) hT
  rw [Complex.ofReal_sub] at h
  exact h

/-- III.03.T04, the limit of the time average of the squared return amplitude: for a finite
measure `μ` on the line (the spectral measure of the state), the average over `−T ≤ t ≤ T` of
`|∫ e^{−itλ} dμ(λ)|²` tends, as `T → ∞`, to the mass that `μ × μ` gives to the diagonal
`λ = λ'`. -/
theorem return_probability_average_limit (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * T) : ℂ) * ∫ t in (-T)..T,
        ((Complex.normSq (∫ l, Complex.exp (-Complex.I * t * l) ∂μ) : ℝ) : ℂ)) Filter.atTop
      (nhds ((∫ p : ℝ × ℝ, (if p.1 = p.2 then (1 : ℝ) else 0) ∂(μ.prod μ) : ℝ) : ℂ)) := by
  have h := AbstractPhysics.AbstractStructure.QuantumTheory.time_average_limit (μ.prod μ)
  have h' := (Complex.continuous_ofReal.tendsto _).comp h
  refine h'.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [time_average_return_probability μ T hT]
  simp only [Function.comp_apply]
  exact (integral_ofReal).symm

/-- III.03.T04, the mass of the diagonal: for a finite measure `μ` on the line, the mass that
`μ × μ` gives to the diagonal `λ = λ'` is `∫ μ({λ}) dμ(λ)`, the sum of the squared weights of
the single values; it is nought exactly when no single value has a weight. -/
theorem diagonal_mass_zero_iff (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = ∫⁻ x, μ {x} ∂μ ∧
      ((μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 ↔ ∀ x, μ {x} = 0) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    intro x
    ext y
    simp [eq_comm]
  have h1 : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = ∫⁻ x, μ {x} ∂μ := by
    rw [Measure.prod_apply hm]
    simp only [hpre]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hmeas : Measurable fun x : ℝ => μ {x} := by
    have := measurable_measure_prodMk_left (ν := μ) hm
    simpa only [hpre] using this
  rw [lintegral_eq_zero_iff hmeas]
  constructor
  · intro h x
    by_contra hx
    have hsub : ({x} : Set ℝ) ⊆ {y | ¬ (fun x : ℝ => μ {x}) y = (0 : ℝ → ENNReal) y} := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hx
    exact hx (measure_mono_null hsub h)
  · intro h
    exact Filter.Eventually.of_forall fun x => h x

end ReturnAmplitude

/-! ## Chapter 4: composite systems and entanglement -/

section CorrelationReal

open Matrix AbstractPhysics.AbstractStructure.Statistics

variable {n : Type*} [Fintype n]

/-- III.04.T05, the mean is real: for a self-adjoint matrix `ρ` (in particular a state) and a
self-adjoint `C`, the mean `Tr(ρ C)` is a real number. -/
theorem mean_of_selfadjoint_real (ρ C : Matrix n n ℂ) (hρ : ρᴴ = ρ) (hC : Cᴴ = C) :
    (ρ * C).trace.im = 0 := by
  have h : star (ρ * C).trace = (ρ * C).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, hC, Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

omit [Fintype n] in
/-- III.04.T05, the mean is real, in an algebra with a state: the mean of a self-adjoint
element is a real number. -/
theorem state_mean_selfadjoint_real {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (s : State A) (C : A) (hC : star C = C) : (s.φ C).im = 0 := by
  have h := s.map_star C
  rw [hC] at h
  have h2 := congrArg Complex.im h
  rw [Complex.conj_im] at h2
  linarith

end CorrelationReal

section CorrelationNorm

open AbstractPhysics.AbstractStructure.Statistics AbstractPhysics.QuantumPhysics.QuantumMechanics

variable {A : Type*} [CStarAlgebra A]

/-- III.04.T05: a self-adjoint element with square one has norm at most one. -/
theorem norm_le_one_of_sq_one (X : A) (hX : star X = X) (h : X * X = 1) : ‖X‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · rw [Subsingleton.elim X 0, norm_zero]; exact zero_le_one
  · have h1 : ‖X‖ * ‖X‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hX, h, norm_one]
    nlinarith [norm_nonneg X]

/-- III.04.T05: the commutator of two self-adjoint elements with square one has norm at most
two. -/
theorem commutator_norm_le_two (X Y : A) (hX : star X = X) (hY : star Y = Y) (h1 : X * X = 1)
    (h2 : Y * Y = 1) : ‖X * Y - Y * X‖ ≤ 2 := by
  have a := norm_le_one_of_sq_one X hX h1
  have b := norm_le_one_of_sq_one Y hY h2
  have c1 : ‖X * Y‖ ≤ 1 := (norm_mul_le X Y).trans (by nlinarith [norm_nonneg X, norm_nonneg Y])
  have c2 : ‖Y * X‖ ≤ 1 := (norm_mul_le Y X).trans (by nlinarith [norm_nonneg X, norm_nonneg Y])
  exact (norm_sub_le _ _).trans (by linarith)

/-- III.04.T05, the bound from the norms of the commutators: with `Aᵢ`, `Bⱼ` self-adjoint of
square one and each `Aᵢ` commuting with each `Bⱼ`, the square of
`C = A₁(B₁+B₂) + A₂(B₁−B₂)` has norm at most `8`, and `‖C‖ ≤ 2√2`. -/
theorem chsh_square_norm_le (A₁ A₂ B₁ B₂ : A)
    (sA₁ : star A₁ = A₁) (sA₂ : star A₂ = A₂) (sB₁ : star B₁ = B₁) (sB₂ : star B₂ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    ‖(A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))‖ ≤ 8 ∧
      ‖A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)‖ ≤ 2 * Real.sqrt 2 := by
  set C := A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂) with hCdef
  have hsq : C * C = 4 - (A₁ * A₂ - A₂ * A₁) * (B₁ * B₂ - B₂ * B₁) :=
    chsh_square A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22
  have n4 : ‖(4 : A)‖ ≤ 4 := by
    have e : (4 : A) = 1 + 1 + 1 + 1 := by norm_num
    have o : ‖(1 : A)‖ ≤ 1 := norm_le_one_of_sq_one 1 (star_one A) (one_mul 1)
    rw [e]
    calc ‖(1 : A) + 1 + 1 + 1‖ ≤ ‖(1 : A)‖ + ‖(1 : A)‖ + ‖(1 : A)‖ + ‖(1 : A)‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ 4 := by linarith
  have ca := commutator_norm_le_two A₁ A₂ sA₁ sA₂ hA₁ hA₂
  have cb := commutator_norm_le_two B₁ B₂ sB₁ sB₂ hB₁ hB₂
  have h8 : ‖C * C‖ ≤ 8 := by
    rw [hsq]
    have na := norm_nonneg (A₁ * A₂ - A₂ * A₁)
    have nb := norm_nonneg (B₁ * B₂ - B₂ * B₁)
    have p : ‖(A₁ * A₂ - A₂ * A₁) * (B₁ * B₂ - B₂ * B₁)‖ ≤ 4 :=
      (norm_mul_le _ _).trans (by nlinarith)
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨h8, ?_⟩
  have hC : star C = C := chsh_selfadjoint A₁ A₂ B₁ B₂ sA₁ sA₂ sB₁ sB₂ h11 h12 h21 h22
  have hn : ‖C‖ * ‖C‖ ≤ 8 := by
    rw [← CStarRing.norm_star_mul_self, hC]; exact h8
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [norm_nonneg C]

variable [PartialOrder A] [StarOrderedRing A]

/-- III.04.T05, `C² ≤ 8` in the order of the algebra, and the bound `2√2` for every state: with
`Aᵢ`, `Bⱼ` self-adjoint of square one and each `Aᵢ` commuting with each `Bⱼ`,
`C² ≤ 8` and `|φ(C)|² ≤ 8` for every state `φ`. -/
theorem chsh_square_le_eight (A₁ A₂ B₁ B₂ : A)
    (sA₁ : star A₁ = A₁) (sA₂ : star A₂ = A₂) (sB₁ : star B₁ = B₁) (sB₂ : star B₂ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) ≤ algebraMap ℝ A 8 ∧
      ∀ s : State A, Complex.normSq (s.φ (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))) ≤ 8 := by
  set C := A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂) with hCdef
  have hC : star C = C := chsh_selfadjoint A₁ A₂ B₁ B₂ sA₁ sA₂ sB₁ sB₂ h11 h12 h21 h22
  have h8 := (chsh_square_norm_le A₁ A₂ B₁ B₂ sA₁ sA₂ sB₁ sB₂ hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22).1
  have hpos : 0 ≤ C * C := by
    have := star_mul_self_nonneg C
    rwa [hC] at this
  have hle : C * C ≤ algebraMap ℝ A 8 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap (C * C) (by norm_num) hpos).mp h8
  refine ⟨hle, fun s => ?_⟩
  have hd : 0 ≤ algebraMap ℝ A 8 - C * C := sub_nonneg.mpr hle
  set y := CFC.sqrt (algebraMap ℝ A 8 - C * C) with hy
  have hy1 : y * y = algebraMap ℝ A 8 - C * C := CFC.sqrt_mul_sqrt_self _ hd
  have hy2 : star y = y := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _))
  have h1 := s.nonneg y
  rw [hy2, hy1, map_sub] at h1
  have e8 : s.φ (algebraMap ℝ A 8) = 8 := by
    have e : algebraMap ℝ A 8 = (8 : ℂ) • (1 : A) := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      norm_num
    rw [e, map_smul, s.map_one]
    norm_num
  rw [e8] at h1
  have h2 := s.sq_mean_le C hC
  simp only [Complex.sub_re] at h1
  norm_num at h1
  linarith

end CorrelationNorm

section ProductStates

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory

open scoped ComplexOrder Kronecker

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Remark after III.04.T05: in a product state the mean of a product of an observable of the
first part and one of the second is the product of the means,
`Tr((ρ₁ ⊗ ρ₂)(A ⊗ 1)(1 ⊗ B)) = Tr(ρ₁ A) Tr(ρ₂ B)`. -/
theorem product_state_mean (ρ₁ A : Matrix n n ℂ) (ρ₂ B : Matrix m m ℂ) :
    ((ρ₁ ⊗ₖ ρ₂) * ((A ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B))).trace
      = (ρ₁ * A).trace * (ρ₂ * B).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

/-- Remark after III.04.T05: in a state, the mean of a self-adjoint observable with square one
is a real number of modulus at most one. -/
theorem unit_observable_mean (ρ A : Matrix n n ℂ) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (sA : Aᴴ = A) (hA : A * A = 1) : (ρ * A).trace.im = 0 ∧ |(ρ * A).trace.re| ≤ 1 := by
  refine ⟨mean_of_selfadjoint_real ρ A hρ.isHermitian sA, ?_⟩
  have p1 := effect_weight_nonneg ρ (1 + A) hρ
  have p2 := effect_weight_nonneg ρ (1 - A) hρ
  have e1 : (1 + A)ᴴ * (1 + A) = (2 : ℂ) • (1 : Matrix n n ℂ) + (2 : ℂ) • A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, sA, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hA, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul, two_smul]
    abel
  have e2 : (1 - A)ᴴ * (1 - A) = (2 : ℂ) • (1 : Matrix n n ℂ) - (2 : ℂ) • A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sA, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hA, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul, two_smul]
    abel
  rw [e1, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.mul_one, tρ] at p1
  rw [e2, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.mul_one, tρ] at p2
  have q1 := (Complex.nonneg_iff.mp p1).1
  have q2 := (Complex.nonneg_iff.mp p2).1
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, mul_one, sub_zero, zero_mul] at q1 q2
  rw [abs_le]
  constructor <;> linarith

/-- Remark after III.04.T05, a product state: for states `ρ₁`, `ρ₂` of the two parts and
self-adjoint observables `Aᵢ` of the first and `Bⱼ` of the second with squares one, the mean of
`C = A₁(B₁+B₂) + A₂(B₁−B₂)` in `ρ₁ ⊗ ρ₂` is `a₁(b₁+b₂) + a₂(b₁−b₂)` with the means
`aᵢ = Tr(ρ₁ Aᵢ)`, `bⱼ = Tr(ρ₂ Bⱼ)`; it is real and at most two in modulus. -/
theorem product_state_chsh (ρ₁ A₁ A₂ : Matrix n n ℂ) (ρ₂ B₁ B₂ : Matrix m m ℂ)
    (hρ₁ : ρ₁.PosSemidef) (tρ₁ : ρ₁.trace = 1) (hρ₂ : ρ₂.PosSemidef) (tρ₂ : ρ₂.trace = 1)
    (sA₁ : A₁ᴴ = A₁) (sA₂ : A₂ᴴ = A₂) (sB₁ : B₁ᴴ = B₁) (sB₂ : B₂ᴴ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1) :
    ((ρ₁ ⊗ₖ ρ₂) * ((A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          - (1 : Matrix n n ℂ) ⊗ₖ B₂))).trace
      = (ρ₁ * A₁).trace * ((ρ₂ * B₁).trace + (ρ₂ * B₂).trace)
        + (ρ₁ * A₂).trace * ((ρ₂ * B₁).trace - (ρ₂ * B₂).trace) ∧
    ((ρ₁ ⊗ₖ ρ₂) * ((A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          - (1 : Matrix n n ℂ) ⊗ₖ B₂))).trace.im = 0 ∧
    |((ρ₁ ⊗ₖ ρ₂) * ((A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          - (1 : Matrix n n ℂ) ⊗ₖ B₂))).trace.re| ≤ 2 := by
  have key : ((ρ₁ ⊗ₖ ρ₂) * ((A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          - (1 : Matrix n n ℂ) ⊗ₖ B₂))).trace
      = (ρ₁ * A₁).trace * ((ρ₂ * B₁).trace + (ρ₂ * B₂).trace)
        + (ρ₁ * A₂).trace * ((ρ₂ * B₁).trace - (ρ₂ * B₂).trace) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      product_state_mean]
    ring
  obtain ⟨ia₁, ra₁⟩ := unit_observable_mean ρ₁ A₁ hρ₁ tρ₁ sA₁ hA₁
  obtain ⟨ia₂, ra₂⟩ := unit_observable_mean ρ₁ A₂ hρ₁ tρ₁ sA₂ hA₂
  obtain ⟨ib₁, rb₁⟩ := unit_observable_mean ρ₂ B₁ hρ₂ tρ₂ sB₁ hB₁
  obtain ⟨ib₂, rb₂⟩ := unit_observable_mean ρ₂ B₂ hρ₂ tρ₂ sB₂ hB₂
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.sub_re,
      ia₁, ia₂, ib₁, ib₂]
    ring
  · rw [key]
    have e : ((ρ₁ * A₁).trace * ((ρ₂ * B₁).trace + (ρ₂ * B₂).trace)
        + (ρ₁ * A₂).trace * ((ρ₂ * B₁).trace - (ρ₂ * B₂).trace)).re
        = (ρ₁ * A₁).trace.re * ((ρ₂ * B₁).trace.re + (ρ₂ * B₂).trace.re)
          + (ρ₁ * A₂).trace.re * ((ρ₂ * B₁).trace.re - (ρ₂ * B₂).trace.re) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        ia₁, ia₂, ib₁, ib₂]
      ring
    rw [e]
    exact product_state_correlation_bound _ _ _ _ ra₁ ra₂ rb₁ rb₂

/-- Remark after III.04.T05, separable states: for a mixture `∑ₖ wₖ σₖ ⊗ τₖ` of products of
states with weights `wₖ ≥ 0` of sum one, the mean of `C = A₁(B₁+B₂) + A₂(B₁−B₂)` is at most
two in modulus. -/
theorem separable_state_chsh {κ : Type*} [Fintype κ] (w : κ → ℝ) (σ : κ → Matrix n n ℂ)
    (τ : κ → Matrix m m ℂ) (A₁ A₂ : Matrix n n ℂ) (B₁ B₂ : Matrix m m ℂ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hσ : ∀ k, (σ k).PosSemidef) (tσ : ∀ k, (σ k).trace = 1)
    (hτ : ∀ k, (τ k).PosSemidef) (tτ : ∀ k, (τ k).trace = 1)
    (sA₁ : A₁ᴴ = A₁) (sA₂ : A₂ᴴ = A₂) (sB₁ : B₁ᴴ = B₁) (sB₂ : B₂ᴴ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1) :
    |((∑ k, (w k : ℂ) • (σ k ⊗ₖ τ k)) * ((A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁
          - (1 : Matrix n n ℂ) ⊗ₖ B₂))).trace.re| ≤ 2 := by
  set C := (A₁ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁ + (1 : Matrix n n ℂ) ⊗ₖ B₂)
        + (A₂ ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B₁ - (1 : Matrix n n ℂ) ⊗ₖ B₂)
    with hC
  have e : ((∑ k, (w k : ℂ) • (σ k ⊗ₖ τ k)) * C).trace.re
      = ∑ k, w k * ((σ k ⊗ₖ τ k) * C).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [e]
  calc |∑ k, w k * ((σ k ⊗ₖ τ k) * C).trace.re|
      ≤ ∑ k, |w k * ((σ k ⊗ₖ τ k) * C).trace.re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * 2 := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hw k)]
        exact mul_le_mul_of_nonneg_left
          (product_state_chsh (σ k) A₁ A₂ (τ k) B₁ B₂ (hσ k) (tσ k) (hτ k) (tτ k) sA₁ sA₂ sB₁ sB₂
            hA₁ hA₂ hB₁ hB₂).2.2 (hw k)
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

end ProductStates

section CompressionBounded

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- III.04.T07, the step that uses the adjoint, for bounded operators: in an algebra of bounded
operators with the norm identity `‖x* x‖ = ‖x‖²` (the bounded operators on a complex Hilbert
space are one), for a self-adjoint `H` and a self-adjoint projection `P`, if
`P H² P = (P H P)²` then `(1 − P) H P = 0`, and `P` commutes with `H`. -/
theorem compression_commutes_bounded (P H : A) (hP : star P = P) (hP2 : P * P = P)
    (hH : star H = H) (h : P * H * H * P = (P * H * P) * (P * H * P)) :
    (1 - P) * H * P = 0 ∧ P * H = H * P := by
  have h2 := AbstractPhysics.Unification.FurtherStatements.compression_second_order P H hP2
  rw [h, sub_self] at h2
  have hq : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hP2]; simp
  have hs : star ((1 - P) * H * P) * ((1 - P) * H * P) = 0 := by
    rw [star_mul, star_mul, star_sub, star_one, hP, hH]
    calc P * (H * (1 - P)) * ((1 - P) * H * P)
        = P * H * ((1 - P) * (1 - P)) * H * P := by simp only [mul_assoc]
      _ = P * H * (1 - P) * H * P := by rw [hq]
      _ = 0 := h2.symm
  have h0 : (1 - P) * H * P = 0 := star_mul_self_eq_zero.mp hs
  refine ⟨h0, ?_⟩
  have h1 : H * P = P * H * P := by
    have := h0
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at this
    exact this
  have h3 : P * H = P * H * P := by
    have := congrArg star h1
    rw [star_mul, star_mul, star_mul, hP, hH, ← mul_assoc] at this
    exact this
  rw [h3, ← h1]

end CompressionBounded

section CompressionExponential

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- III.04.T07, first sentence: if the projection `P` commutes with `H`, the part of the
evolution on the range of `P` is the evolution generated by `P H P` there:
`e^{z H} P = e^{z P H P} P` for every number `z` (in particular `z = −i t`). -/
theorem compression_evolution_of_commute (P H : 𝔸) (hP2 : P * P = P) (hc : P * H = H * P)
    (z : ℂ) : NormedSpace.exp (z • H) * P = NormedSpace.exp (z • (P * H * P)) * P := by
  have hpow : ∀ k : ℕ, (z • (P * H * P)) ^ k * P = (z • H) ^ k * P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : (z • (P * H * P)) * P = P * (z • H) := by
        rw [smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, hP2, ← hc, ← mul_assoc, hP2]
      have e2 : P * (z • H) = (z • H) * P := by
        rw [mul_smul_comm, smul_mul_assoc, hc]
      rw [pow_succ, mul_assoc, e1, ← mul_assoc, ih, mul_assoc, e2, ← mul_assoc, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp only
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • H)).tsum_mul_right,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • (P * H * P))).tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [smul_mul_assoc, smul_mul_assoc, hpow]

/-- III.04.T07, the second order in the time: if the compressed evolution `e^{−itPHP}` and the
compression `P e^{−itH} P` of the evolution agree on the range of `P` at every time `t`, then
`P H² P = (P H P)²`. -/
theorem compression_second_order_of_evolutions (P H : 𝔸) (hP2 : P * P = P)
    (h : ∀ t : ℝ, NormedSpace.exp (t • (-Complex.I • (P * H * P))) * P
      = P * NormedSpace.exp (t • (-Complex.I • H)) * P) :
    P * H * H * P = (P * H * P) * (P * H * P) := by
  set X : 𝔸 := -Complex.I • (P * H * P) with hX
  set Y : 𝔸 := -Complex.I • H with hY
  have f1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) * P)
      (NormedSpace.exp (t • X) * X * P) t := fun t =>
    (hasDerivAt_exp_smul_const X t).mul_const P
  have g1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => P * NormedSpace.exp (u • Y) * P)
      (P * (NormedSpace.exp (t • Y) * Y) * P) t := fun t =>
    ((hasDerivAt_exp_smul_const Y t).const_mul P).mul_const P
  have hfg : (fun u : ℝ => NormedSpace.exp (u • X) * P)
      = fun u : ℝ => P * NormedSpace.exp (u • Y) * P := funext h
  have d1 : ∀ t : ℝ, NormedSpace.exp (t • X) * X * P = P * (NormedSpace.exp (t • Y) * Y) * P :=
    fun t => (f1 t).unique (hfg ▸ g1 t)
  have f2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) * X * P)
      (NormedSpace.exp ((0 : ℝ) • X) * X * X * P) 0 :=
    ((hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const X).mul_const P
  have g2 : HasDerivAt (fun u : ℝ => P * (NormedSpace.exp (u • Y) * Y) * P)
      (P * (NormedSpace.exp ((0 : ℝ) • Y) * Y * Y) * P) 0 :=
    (((hasDerivAt_exp_smul_const Y (0 : ℝ)).mul_const Y).const_mul P).mul_const P
  have hfg2 : (fun u : ℝ => NormedSpace.exp (u • X) * X * P)
      = fun u : ℝ => P * (NormedSpace.exp (u • Y) * Y) * P := funext d1
  have d2 := f2.unique (hfg2 ▸ g2)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at d2
  have e1 : X * X * P = -((P * H * P) * (P * H * P)) := by
    rw [hX]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hP2]
    rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  have e2 : P * (Y * Y) * P = -(P * H * H * P) := by
    rw [hY]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  rw [e1, e2] at d2
  exact (neg_injective d2).symm

end CompressionExponential

section CompressionDiffers

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- III.04.T07, the whole statement for bounded operators: for a self-adjoint `H` and a
self-adjoint projection `P` that does not commute with `H`, the evolution `e^{−itPHP}` and the
compression `P e^{−itH} P` differ on the range of `P` at some time. -/
theorem compression_differs_at_some_time (P H : 𝔸) (hP : star P = P) (hP2 : P * P = P)
    (hH : star H = H) (hne : P * H ≠ H * P) :
    ∃ t : ℝ, NormedSpace.exp (t • (-Complex.I • (P * H * P))) * P
      ≠ P * NormedSpace.exp (t • (-Complex.I • H)) * P := by
  by_contra hall
  push Not at hall
  exact hne (compression_commutes_bounded P H hP hP2 hH
    (compression_second_order_of_evolutions P H hP2 hall)).2

end CompressionDiffers

section ReducedDynamics

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory

open scoped Kronecker

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] in
/-- Remark after III.04.T06, the operators of the reduced dynamics: for a matrix `U` on the
product space and the state `σ = ∑ₖ sₖ |k⟩⟨k|` of the second part, with `sₖ ≥ 0`, the reduced
evolution is `tr₂(U (ρ ⊗ σ) U†) = ∑_{l,k} K_{lk} ρ K_{lk}†` with
`K_{lk} = √sₖ ⟨l|U|k⟩`, the partial matrix elements of `U` in the second factor. -/
theorem reduced_dynamics_kraus (U : Matrix (n × m) (n × m) ℂ) (ρ : Matrix n n ℂ) (s : m → ℝ)
    (hs : ∀ k, 0 ≤ s k) :
    partialTrace (U * (ρ ⊗ₖ Matrix.diagonal fun k => (s k : ℂ)) * Uᴴ)
      = ∑ p : m × m, (((Real.sqrt (s p.2) : ℝ) : ℂ) • Matrix.of fun i j => U (i, p.1) (j, p.2))
          * ρ * (((Real.sqrt (s p.2) : ℝ) : ℂ) • Matrix.of fun i j => U (i, p.1) (j, p.2))ᴴ := by
  ext i i'
  have hsq : ∀ k, ((Real.sqrt (s k) : ℝ) : ℂ) * ((Real.sqrt (s k) : ℝ) : ℂ) = (s k : ℂ) := by
    intro k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs k)]
  simp only [partialTrace, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fintype.sum_prod_type, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    linear_combination -(U (i, l) (j, k) * ρ j j' * (starRingEnd ℂ) (U (i', l) (j', k))) * hsq k
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

end ReducedDynamics

section TotalLabels

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- III.04.C01: with the brackets `[J₁, J₂] = i J₃` and cyclically, each generator commutes
with the invariant `C = J₁² + J₂² + J₃²`. -/
theorem invariant_commutes_generators (J₁ J₂ J₃ : R)
    (h12 : J₁ * J₂ - J₂ * J₁ = Complex.I • J₃) (h23 : J₂ * J₃ - J₃ * J₂ = Complex.I • J₁)
    (h31 : J₃ * J₁ - J₁ * J₃ = Complex.I • J₂) :
    J₁ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) = (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₁ ∧
    J₂ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) = (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₂ ∧
    J₃ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) = (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero]
    have e : J₁ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₁
        = (J₁ * J₂ - J₂ * J₁) * J₂ + J₂ * (J₁ * J₂ - J₂ * J₁)
          - (J₃ * J₁ - J₁ * J₃) * J₃ - J₃ * (J₃ * J₁ - J₁ * J₃) := by noncomm_ring
    rw [e, h12, h31]
    simp only [smul_mul_assoc, mul_smul_comm]
    abel
  · rw [← sub_eq_zero]
    have e : J₂ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₂
        = (J₂ * J₃ - J₃ * J₂) * J₃ + J₃ * (J₂ * J₃ - J₃ * J₂)
          - (J₁ * J₂ - J₂ * J₁) * J₁ - J₁ * (J₁ * J₂ - J₂ * J₁) := by noncomm_ring
    rw [e, h12, h23]
    simp only [smul_mul_assoc, mul_smul_comm]
    abel
  · rw [← sub_eq_zero]
    have e : J₃ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₃
        = (J₃ * J₁ - J₁ * J₃) * J₁ + J₁ * (J₃ * J₁ - J₁ * J₃)
          - (J₂ * J₃ - J₃ * J₂) * J₂ - J₂ * (J₂ * J₃ - J₃ * J₂) := by noncomm_ring
    rw [e, h23, h31]
    simp only [smul_mul_assoc, mul_smul_comm]
    abel

end TotalLabels

section CommonRotation

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- III.04.C01, a common rotation commutes with the invariant: with the brackets
`[J₁, J₂] = i J₃` and cyclically for the total generators, the rotation
`e^{z (u₁J₁ + u₂J₂ + u₃J₃)}` (for a rotation, `z = −iθ` and `u` a unit vector) commutes with
`C = J₁² + J₂² + J₃²`, and therefore with every polynomial in `C`, in particular with the
projection on a total label. -/
theorem common_rotation_commutes_invariant (J₁ J₂ J₃ : 𝔸)
    (h12 : J₁ * J₂ - J₂ * J₁ = Complex.I • J₃) (h23 : J₂ * J₃ - J₃ * J₂ = Complex.I • J₁)
    (h31 : J₃ * J₁ - J₁ * J₃ = Complex.I • J₂) (z u₁ u₂ u₃ : ℂ) (p : Polynomial ℂ) :
    NormedSpace.exp (z • (u₁ • J₁ + u₂ • J₂ + u₃ • J₃))
        * Polynomial.aeval (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) p
      = Polynomial.aeval (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) p
        * NormedSpace.exp (z • (u₁ • J₁ + u₂ • J₂ + u₃ • J₃)) := by
  obtain ⟨c1, c2, c3⟩ := invariant_commutes_generators J₁ J₂ J₃ h12 h23 h31
  set C := J₁ * J₁ + J₂ * J₂ + J₃ * J₃ with hC
  have hG : Commute (z • (u₁ • J₁ + u₂ • J₂ + u₃ • J₃)) C := by
    have a1 : Commute J₁ C := c1
    have a2 : Commute J₂ C := c2
    have a3 : Commute J₃ C := c3
    exact (((a1.smul_left u₁).add_left (a2.smul_left u₂)).add_left (a3.smul_left u₃)).smul_left z
  have hE : Commute (NormedSpace.exp (z • (u₁ • J₁ + u₂ • J₂ + u₃ • J₃))) C := hG.exp_left
  have hp : Commute (NormedSpace.exp (z • (u₁ • J₁ + u₂ • J₂ + u₃ • J₃)))
      (Polynomial.aeval C p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right a _).mul_right (hE.pow_right k)
  exact hp

end CommonRotation

section InterpolationProjectors

open Polynomial

variable {K R ι : Type*} [Field K] [Ring R] [Algebra K R] [DecidableEq ι]

/-- III.04.C01, any number of candidate values: if the invariant `C` satisfies
`∏ₖ (C − cₖ) = 0` for finitely many distinct candidate values `cₖ`, the elements
`Pᵢ = Lᵢ(C)`, with `Lᵢ` the interpolation polynomial that is one at `cᵢ` and nought at the
other candidates, are polynomials in `C` with `C Pᵢ = cᵢ Pᵢ`, `Pᵢ² = Pᵢ`, `Pᵢ Pⱼ = 0` for
`i ≠ j`, and `∑ᵢ Pᵢ = 1`: the projections on the total labels. -/
theorem total_label_projectors (s : Finset ι) (c : ι → K) (hc : Set.InjOn c s) (C : R)
    (h0 : aeval C (∏ k ∈ s, (X - Polynomial.C (c k))) = 0) :
    (∀ i ∈ s, C * aeval C (Lagrange.basis s c i) = c i • aeval C (Lagrange.basis s c i)) ∧
    (∀ i ∈ s, aeval C (Lagrange.basis s c i) * aeval C (Lagrange.basis s c i)
        = aeval C (Lagrange.basis s c i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        aeval C (Lagrange.basis s c i) * aeval C (Lagrange.basis s c j) = 0) ∧
    (s.Nonempty → ∑ i ∈ s, aeval C (Lagrange.basis s c i) = 1) := by
  have key : ∀ i ∈ s, aeval C ((X - Polynomial.C (c i)) * Lagrange.basis s c i) = 0 := by
    intro i hi
    have e : (X - Polynomial.C (c i)) * Lagrange.basis s c i
        = Polynomial.C (∏ j ∈ s.erase i, (c i - c j)⁻¹) * ∏ k ∈ s, (X - Polynomial.C (c k)) := by
      rw [Lagrange.basis]
      simp only [Lagrange.basisDivisor]
      rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase s _ hi, map_prod]
      ring
    rw [e, map_mul, h0, mul_zero]
  have vanish : ∀ i ∈ s, ∀ q : K[X], (X - Polynomial.C (c i)) ∣ q →
      aeval C (q * Lagrange.basis s c i) = 0 := by
    intro i hi q hq
    obtain ⟨r, rfl⟩ := hq
    have e : (X - Polynomial.C (c i)) * r * Lagrange.basis s c i
        = r * ((X - Polynomial.C (c i)) * Lagrange.basis s c i) := by ring
    rw [e, map_mul, key i hi, mul_zero]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_, fun hs => ?_⟩
  · have h := key i hi
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero] at h
    rw [h, Algebra.smul_def]
  · have hd : (X - Polynomial.C (c i)) ∣ (Lagrange.basis s c i - 1) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_one,
        Lagrange.eval_basis_self hc hi, sub_self]
    have h := vanish i hi _ hd
    rw [sub_mul, one_mul, map_sub, map_mul, sub_eq_zero] at h
    exact h
  · have hd : (X - Polynomial.C (c j)) ∣ Lagrange.basis s c i := by
      rw [Polynomial.dvd_iff_isRoot]
      exact Lagrange.eval_basis_of_ne hij hj
    have h := vanish j hj _ hd
    rw [map_mul] at h
    exact h
  · rw [← map_sum, Lagrange.sum_basis hc hs, map_one]

end InterpolationProjectors

/-! ## Chapter 5: many-body theory -/

section NumberOperators

open AbstractPhysics.QuantumPhysics.ManyBody

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq ι]

/-- III.05.T04, the value of a number operator is the occupation: let `b_i`, `b_i†` satisfy
the anticommutation relations on a space with a vector `Ω` that every `b_i` annihilates. On the
vector `b†_{i₁} ⋯ b†_{i_k} Ω` of a list of modes, `N_j = b_j† b_j` has the value one when the
mode `j` is in the list and nought when it is not. -/
theorem number_value_is_occupation (b bd : ι → Module.End ℂ V)
    (h1 : ∀ i j, b i * bd j + bd j * b i = if i = j then 1 else 0)
    (h3 : ∀ i j, bd i * bd j + bd j * bd i = 0) (Ω : V) (hΩ : ∀ i, b i Ω = 0) (j : ι)
    (l : List ι) :
    (bd j * b j) ((l.map bd).prod Ω) = if j ∈ l then (l.map bd).prod Ω else 0 := by
  have sq : ∀ x : Module.End ℂ V, x + x = 0 → x = 0 := fun x hx => by
    have : (2 : ℂ) • x = 0 := by rw [two_smul]; exact hx
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hdd : bd j * bd j = 0 := sq _ (h3 j j)
  have same : (bd j * b j) * bd j = bd j := by
    have e : b j * bd j = 1 - bd j * b j := eq_sub_of_add_eq (by simpa using h1 j j)
    calc bd j * b j * bd j = bd j * (b j * bd j) := by rw [mul_assoc]
      _ = bd j - (bd j * bd j) * b j := by rw [e, mul_sub, mul_one, mul_assoc]
      _ = bd j := by rw [hdd, zero_mul, sub_zero]
  have other : ∀ i, i ≠ j → (bd j * b j) * bd i = bd i * (bd j * b j) := by
    intro i hij
    have e1 : b j * bd i = -(bd i * b j) := by
      have := h1 j i
      have hji : ¬ j = i := fun h => hij h.symm
      simp only [hji, ↓reduceIte] at this
      exact eq_neg_of_add_eq_zero_left this
    have e2 : bd j * bd i = -(bd i * bd j) := eq_neg_of_add_eq_zero_left (h3 j i)
    calc bd j * b j * bd i = bd j * (b j * bd i) := by rw [mul_assoc]
      _ = -(bd j * bd i) * b j := by rw [e1, mul_neg, neg_mul, mul_assoc]
      _ = bd i * (bd j * b j) := by rw [e2, neg_neg, mul_assoc]
  induction l with
  | nil => simp [hΩ]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hij : i = j
    · subst hij
      have h := congrArg (fun f : Module.End ℂ V => f ((l.map bd).prod Ω)) same
      simp only [mul_apply_eq_comp] at h ⊢
      simp [h]
    · have h := congrArg (fun f : Module.End ℂ V => f ((l.map bd).prod Ω)) (other i hij)
      simp only [mul_apply_eq_comp] at h ih ⊢
      rw [h, ih]
      by_cases hj : j ∈ l
      · simp [hj]
      · simp [hj, Ne.symm hij]

/-- III.05.T04, the value of a number operator on the exterior algebra of the space of modes:
on the product `e_{i₁} ∧ ⋯ ∧ e_{i_k}` of basis vectors, `N_j = b_j† b_j` (multiplication by
`e_j` after contraction with the `j`-th coordinate) has the value one when `j` is among the
`i`'s and nought when it is not. -/
theorem fock_number_value (κ : Type*) [Fintype κ] [DecidableEq κ] (j : κ) (l : List κ) :
    (create κ j * annihilate κ j) ((l.map (create κ)).prod 1)
      = if j ∈ l then (l.map (create κ)).prod 1 else 0 :=
  number_value_is_occupation (annihilate κ) (create κ) (fock_car κ) (fock_create_anticomm κ) 1
    (fun _ => CliffordAlgebra.contractLeft_one _ _) j l

end NumberOperators

section BosonicModes

variable {ι : Type*} [DecidableEq ι]

/-- III.05.T05: the lowering operator of the mode `i` on functions of the occupations of any family of
modes: `(a_i f)(n) = √(n_i + 1) f(n + e_i)`; on the basis this is `a_i |n⟩ = √n_i |n − e_i⟩`. -/
noncomputable def lowerMode (i : ι) (f : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  fun n => (Real.sqrt (n i + 1) : ℂ) * f (Function.update n i (n i + 1))

/-- III.05.T05: the raising operator of the mode `i` on functions of the occupations:
`(a_i† f)(n) = √n_i f(n − e_i)`, nought where `n_i = 0`; on the basis this is
`a_i† |n⟩ = √(n_i + 1) |n + e_i⟩`. -/
noncomputable def raiseMode (i : ι) (f : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  fun n => if n i = 0 then 0 else (Real.sqrt (n i) : ℂ) * f (Function.update n i (n i - 1))

/-- III.05.T05, the number operator of a mode among any number of modes:
`(a_i† a_i f)(n) = n_i f(n)`. -/
theorem mode_number_apply (i : ι) (f : (ι → ℕ) → ℂ) (n : ι → ℕ) :
    raiseMode i (lowerMode i f) n = (n i : ℂ) * f n := by
  unfold raiseMode lowerMode
  by_cases h : n i = 0
  · simp [h]
  · have h1 : n i - 1 + 1 = n i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
    have hs : (Real.sqrt (n i) : ℂ) * (Real.sqrt (n i) : ℂ) = (n i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp
    simp only [h, ↓reduceIte, Function.update_self, Function.update_idem]
    have e : (((n i - 1 : ℕ) : ℝ) + 1) = (n i : ℝ) := by exact_mod_cast h1
    rw [e, h1, Function.update_eq_self, ← mul_assoc, hs]

/-- III.05.T05, the relation of one mode among any number of modes: `[a_i, a_i†] = 1`. -/
theorem mode_commutator_same (i : ι) (f : (ι → ℕ) → ℂ) (n : ι → ℕ) :
    lowerMode i (raiseMode i f) n - raiseMode i (lowerMode i f) n = f n := by
  rw [mode_number_apply]
  unfold raiseMode lowerMode
  have hs : (Real.sqrt (n i + 1) : ℂ) * (Real.sqrt (n i + 1) : ℂ) = (n i : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  simp only [Function.update_self, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Function.update_idem, Function.update_eq_self, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, hs]
  ring

/-- III.05.T05, different modes: for `i ≠ j`, `a_i` commutes with `a_j†`, `a_i` with `a_j`, and
`a_i†` with `a_j†`. -/
theorem mode_commutator_distinct (i j : ι) (hij : i ≠ j) (f : (ι → ℕ) → ℂ) :
    lowerMode i (raiseMode j f) = raiseMode j (lowerMode i f) ∧
    lowerMode i (lowerMode j f) = lowerMode j (lowerMode i f) ∧
    raiseMode i (raiseMode j f) = raiseMode j (raiseMode i f) := by
  have hji : j ≠ i := Ne.symm hij
  refine ⟨?_, ?_, ?_⟩
  · funext n
    unfold raiseMode lowerMode
    simp only [Function.update_of_ne hji, Function.update_of_ne hij]
    by_cases h : n j = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [Function.update_comm hij]
      ring
  · funext n
    unfold lowerMode
    simp only [Function.update_of_ne hji, Function.update_of_ne hij]
    rw [Function.update_comm hij]
    ring
  · funext n
    unfold raiseMode
    simp only [Function.update_of_ne hji, Function.update_of_ne hij]
    by_cases h : n j = 0 <;> by_cases h' : n i = 0
    · simp [h, h']
    · simp [h, h']
    · simp [h, h']
    · simp only [h, h', ↓reduceIte]
      rw [Function.update_comm hij]
      ring

/-- III.05.T05, all the relations for any family of modes: on the functions of the occupations
there are linear operators `a_i`, `a_i†` with `[a_i, a_j†] = δ_ij`, `[a_i, a_j] = 0`,
`[a_i†, a_j†] = 0`, and `a_i† a_i` multiplies by the occupation `n_i`. -/
theorem exists_bosonic_family (ι : Type*) [DecidableEq ι] :
    ∃ a ad : ι → Module.End ℂ ((ι → ℕ) → ℂ),
      (∀ i j, a i * ad j - ad j * a i = if i = j then 1 else 0) ∧
      (∀ i j, a i * a j - a j * a i = 0) ∧
      (∀ i j, ad i * ad j - ad j * ad i = 0) ∧
      ∀ i (f : (ι → ℕ) → ℂ) (n : ι → ℕ), (ad i * a i) f n = (n i : ℂ) * f n := by
  let a : ι → Module.End ℂ ((ι → ℕ) → ℂ) := fun i =>
    { toFun := lowerMode i
      map_add' := fun f g => by funext n; simp [lowerMode, mul_add]
      map_smul' := fun c f => by funext n; simp [lowerMode, mul_left_comm] }
  let ad : ι → Module.End ℂ ((ι → ℕ) → ℂ) := fun i =>
    { toFun := raiseMode i
      map_add' := fun f g => by
        funext n
        by_cases h : n i = 0 <;> simp [raiseMode, h, mul_add]
      map_smul' := fun c f => by
        funext n
        by_cases h : n i = 0 <;> simp [raiseMode, h, mul_left_comm] }
  refine ⟨a, ad, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i f n => ?_⟩
  · refine LinearMap.ext fun f => ?_
    by_cases hij : i = j
    · subst hij
      funext n
      simpa [a, ad] using mode_commutator_same i f n
    · have h := (mode_commutator_distinct i j hij f).1
      simp only [hij, ↓reduceIte]
      show lowerMode i (raiseMode j f) - raiseMode j (lowerMode i f) = 0
      rw [h, sub_self]
  · refine LinearMap.ext fun f => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have h := (mode_commutator_distinct i j hij f).2.1
      show lowerMode i (lowerMode j f) - lowerMode j (lowerMode i f) = 0
      rw [h, sub_self]
  · refine LinearMap.ext fun f => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have h := (mode_commutator_distinct i j hij f).2.2
      show raiseMode i (raiseMode j f) - raiseMode j (raiseMode i f) = 0
      rw [h, sub_self]
  · exact mode_number_apply i f n

end BosonicModes

/-! ## Chapter 6: free fields and gauge structures -/

section KernelIntegral

open MeasureTheory ComplexConjugate

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- III.06.T01, the kernel under integration: for finitely many modes `u_j` and a function `f`
with every `ū_j f` integrable, `∫ K(x, z) f(z) dz = ∑ⱼ u_j(x) ∫ ū_j f`, where
`K(x, z) = ∑ⱼ u_j(x) ū_j(z)`. -/
theorem kernel_integral_apply (μ : Measure X) (u : ι → X → ℂ) (f : X → ℂ)
    (hf : ∀ j, Integrable (fun z => conj (u j z) * f z) μ) (x : X) :
    ∫ z, (∑ j, u j x * conj (u j z)) * f z ∂μ = ∑ j, u j x * ∫ z, conj (u j z) * f z ∂μ := by
  have e : (fun z => (∑ j, u j x * conj (u j z)) * f z)
      = fun z => ∑ j, u j x * (conj (u j z) * f z) := by
    funext z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [e, integral_finsetSum _ fun j _ => (hf j).const_mul (u j x)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- III.06.T01, the kernel is that of the projection on the span of the modes, for an
integral: for orthonormal modes, the kernel reproduces every combination of the modes,
`∫ K(x, z) (∑ₖ cₖ uₖ(z)) dz = ∑ₖ cₖ uₖ(x)`. -/
theorem kernel_projects_on_span_integral [DecidableEq ι] (μ : Measure X) (u : ι → X → ℂ)
    (hi : ∀ j k, Integrable (fun z => conj (u j z) * u k z) μ)
    (hon : ∀ j k, ∫ z, conj (u j z) * u k z ∂μ = if j = k then 1 else 0) (c : ι → ℂ) (x : X) :
    ∫ z, (∑ j, u j x * conj (u j z)) * (∑ k, c k * u k z) ∂μ = ∑ k, c k * u k x := by
  have e : ∀ j, (fun z => conj (u j z) * ∑ k, c k * u k z)
      = fun z => ∑ k, c k * (conj (u j z) * u k z) := by
    intro j
    funext z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ j, Integrable (fun z => conj (u j z) * ∑ k, c k * u k z) μ := by
    intro j
    rw [e j]
    exact integrable_finsetSum _ fun k _ => (hi j k).const_mul (c k)
  rw [kernel_integral_apply μ u _ hint x]
  have hval : ∀ j, ∫ z, conj (u j z) * ∑ k, c k * u k z ∂μ = c j := by
    intro j
    rw [e j, integral_finsetSum _ fun k _ => (hi j k).const_mul (c k)]
    simp only [integral_const_mul, hon]
    simp
  simp only [hval]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- III.06.T01, the kernel is that of the projection on the span of the modes, for an
integral: it annihilates every function orthogonal to all the modes. -/
theorem kernel_annihilates_orthogonal_integral (μ : Measure X) (u : ι → X → ℂ) (g : X → ℂ)
    (hi : ∀ j, Integrable (fun z => conj (u j z) * g z) μ)
    (hg : ∀ j, ∫ z, conj (u j z) * g z ∂μ = 0) (x : X) :
    ∫ z, (∑ j, u j x * conj (u j z)) * g z ∂μ = 0 := by
  rw [kernel_integral_apply μ u g hi x]
  simp [hg]

end KernelIntegral

/-! ## Chapter 7: interacting fields; correlations and observations -/

section Readings

/-- III.10.T04, every given reading is given by different pairs: for a reading `S > 0` and a
factor `r > 0`, there are two different pairs `(γ, L)` of non-negative numbers with
`γ + L r = S`. -/
theorem one_reading_many_pairs (S r : ℝ) (hS : 0 < S) (hr : 0 < r) :
    ∃ γ L γ' L' : ℝ, 0 ≤ γ ∧ 0 ≤ L ∧ 0 ≤ γ' ∧ 0 ≤ L' ∧ (γ, L) ≠ (γ', L') ∧
      γ + L * r = S ∧ γ' + L' * r = S := by
  refine ⟨S, 0, 0, S / r, hS.le, le_rfl, le_rfl, (div_pos hS hr).le, ?_, by ring, ?_⟩
  · intro h
    have := (Prod.mk.inj h).1
    linarith
  · rw [zero_add, div_mul_cancel₀ _ hr.ne']

/-- III.10.T04, the rounded values: to three decimals `e^{−2}` is `0.135` and
`(1 + e^{−2})/2` is `0.568`; each differs from its rounded value by less than `0.0005`. -/
theorem ratio_rounded_values :
    |Real.exp (-2) - 0.135| < 0.0005 ∧ |(1 + Real.exp (-2)) / 2 - 0.568| < 0.0005 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hl : (7.389 : ℝ) < Real.exp 2 := by rw [e2]; nlinarith
  have hu : Real.exp 2 < (7.39 : ℝ) := by rw [e2]; nlinarith
  have hy : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-2) := Real.exp_pos _
  have a1 : 0.1353 < Real.exp (-2) := by nlinarith
  have a2 : Real.exp (-2) < 0.1354 := by nlinarith
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

end Readings

section FreeDispersion

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- III.10.T02 and III.08.P01, from the level sets to spheres: for `κ ≠ 0` and `s > 0`, a
level set of `ε + κ |k|^{2s}` lies in a sphere `|k| = r`, and so has measure nought. -/
theorem dispersion_level_set_null (μ : Measure E) [μ.IsAddHaarMeasure] (ε κ s : ℝ)
    (hκ : κ ≠ 0) (hs : 0 < s) (c : ℝ) : μ {k : E | ε + κ * ‖k‖ ^ (2 * s) = c} = 0 := by
  have h2s : 2 * s ≠ 0 := by positivity
  refine measure_mono_null (fun k hk => ?_)
    (Measure.addHaar_sphere μ (0 : E) (((c - ε) / κ) ^ (2 * s)⁻¹))
  simp only [Set.mem_ofPred_eq] at hk
  rw [mem_sphere_zero_iff_norm]
  have hq : ‖k‖ ^ (2 * s) = (c - ε) / κ := by
    rw [eq_div_iff hκ]; linarith
  rw [← hq, Real.rpow_rpow_inv (norm_nonneg k) h2s]

/-- Multiplication by the energy `ε + κ |k|^{2s}`, `κ ≠ 0`, `s > 0`, on the whole of space has no
eigenfunction other than nought. (III.08.P01 concerns the function `e^{-β(ε + κ |k|^{2s})}` of this
energy; that statement is not made here.) -/
theorem dispersion_no_eigenfunction (μ : Measure E) [μ.IsAddHaarMeasure] (ε κ s : ℝ)
    (hκ : κ ≠ 0) (hs : 0 < s) (f : E → ℂ) (c : ℂ)
    (h : ∀ᵐ k ∂μ, ((ε + κ * ‖k‖ ^ (2 * s) : ℝ) : ℂ) * f k = c * f k) : ∀ᵐ k ∂μ, f k = 0 :=
  AbstractPhysics.Unification.FurtherStatements.multiplication_no_eigenfunction_of_null_levels
    μ (fun k => ε + κ * ‖k‖ ^ (2 * s)) f c (fun t => dispersion_level_set_null μ ε κ s hκ hs t) h

end FreeDispersion

/-! ## Chapter 8: quantum statistical mechanics -/

section EquilibriumRelation

open AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- Used for III.08.T02: in a complete normed complex algebra, the exponential of a sum of two
commuting elements is the product of their exponentials. -/
theorem exp_add_of_commute_complex {x y : 𝔸} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

/-- III.08.T02, the shifted evolution: with `α_z(B) = e^{izH} B e^{−izH}` and `E = e^{−βH}`,
the evolution at the complex time `t + iβ` is `α_{t+iβ}(B) = E α_t(B) E⁻¹`. -/
theorem shifted_evolution (H b : 𝔸) (β t : ℝ) :
    NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * β)) • H) * b
        * NormedSpace.exp ((-(Complex.I * ((t : ℂ) + Complex.I * β))) • H)
      = NormedSpace.exp ((-β : ℂ) • H)
        * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * b
          * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H))
        * NormedSpace.exp ((β : ℂ) • H) := by
  have hc : ∀ x y : ℂ, Commute (x • H) (y • H) := fun x y =>
    ((Commute.refl H).smul_left x).smul_right y
  have e1 : (Complex.I * ((t : ℂ) + Complex.I * β)) • H
      = (-β : ℂ) • H + (Complex.I * (t : ℂ)) • H := by
    rw [← add_smul]
    congr 1
    linear_combination (β : ℂ) * Complex.I_mul_I
  have e2 : (-(Complex.I * ((t : ℂ) + Complex.I * β))) • H
      = (-(Complex.I * (t : ℂ))) • H + (β : ℂ) • H := by
    rw [← add_smul]
    congr 1
    linear_combination (-(β : ℂ)) * Complex.I_mul_I
  rw [e1, e2, exp_add_of_commute_complex (hc _ _), exp_add_of_commute_complex (hc _ _)]
  simp only [mul_assoc]

/-- III.08.T02, the instance `E = e^{−βH}` with the shifted evolution: for an additive `τ` with
`τ(XY) = τ(YX)` and `α_z(B) = e^{izH} B e^{−izH}`,
`τ(e^{−βH} A α_{t+iβ}(B)) = τ(e^{−βH} α_t(B) A)`; divided by `τ(e^{−βH})` this is
`φ_β(A α_{t+iβ}(B)) = φ_β(α_t(B) A)`. -/
theorem kms_gibbs_instance {R : Type*} [AddCommGroup R] (τ : 𝔸 →+ R)
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (H a b : 𝔸) (β t : ℝ) :
    τ (NormedSpace.exp ((-β : ℂ) • H) * a
        * (NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * β)) • H) * b
          * NormedSpace.exp ((-(Complex.I * ((t : ℂ) + Complex.I * β))) • H)))
      = τ (NormedSpace.exp ((-β : ℂ) • H)
        * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * b
          * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) * a) := by
  rw [shifted_evolution]
  refine kms_relation τ hτ _ _ a _ ?_
  have hc : Commute ((β : ℂ) • H) ((-β : ℂ) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  rw [← exp_add_of_commute_complex hc, ← add_smul]
  simp

end EquilibriumRelation

section EquilibriumRelationMatrix

open Matrix AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- III.08.T02 for matrices, in the equilibrium state `ρ_β = e^{−βH}/Tr e^{−βH}`: with
`α_z(B) = e^{izH} B e^{−izH}`,
`Tr(ρ_β A α_{t+iβ}(B)) = Tr(ρ_β α_t(B) A)`. -/
theorem kms_gibbs_matrix (H A B : Matrix m m ℂ) (β t : ℝ) :
    (gibbs β H * A
        * (NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * β)) • H) * B
          * NormedSpace.exp ((-(Complex.I * ((t : ℂ) + Complex.I * β))) • H))).trace
      = (gibbs β H
        * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * B
          * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) * A).trace := by
  have h : (NormedSpace.exp ((-β : ℂ) • H) * A
        * (NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * β)) • H) * B
          * NormedSpace.exp ((-(Complex.I * ((t : ℂ) + Complex.I * β))) • H))).trace
      = (NormedSpace.exp ((-β : ℂ) • H)
        * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * B
          * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) * A).trace := by
    open scoped Matrix.Norms.Operator in
    exact kms_gibbs_instance (Matrix.traceAddMonoidHom m ℂ)
      (fun X Y => Matrix.trace_mul_comm X Y) H A B β t
  unfold gibbs
  simp only [Matrix.smul_mul, Matrix.trace_smul]
  rw [h]

end EquilibriumRelationMatrix

section OccupationLaws

universe u

/-- III.08.C01 (1), the substitution `r = e^{−x}` in the bosonic mean and variance: for
`x = β(ε − μ) > 0` and the weights `(1 − e^{−x}) e^{−xn}` of the occupations `n = 0, 1, 2, …`,
the mean occupation is `1/(eˣ − 1)` and the variance is `⟨N⟩(1 + ⟨N⟩)`. -/
theorem bose_occupation_variance_exp (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (n : ℝ) * ((1 - Real.exp (-x)) * Real.exp (-(x * n)))) = 1 / (Real.exp x - 1) ∧
    (∑' n : ℕ, (n : ℝ) ^ 2 * ((1 - Real.exp (-x)) * Real.exp (-(x * n))))
        - (∑' n : ℕ, (n : ℝ) * ((1 - Real.exp (-x)) * Real.exp (-(x * n)))) ^ 2
      = 1 / (Real.exp x - 1) * (1 + 1 / (Real.exp x - 1)) := by
  have h0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have h1 : Real.exp (-x) < 1 := by
    have h := Real.exp_lt_exp.mpr (by linarith : -x < 0)
    rwa [Real.exp_zero] at h
  have hpow : ∀ n : ℕ, Real.exp (-(x * n)) = Real.exp (-x) ^ n := by
    intro n
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hr : Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) := by
    rw [Real.exp_neg]
    have hy : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hy0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hy1 : Real.exp x - 1 ≠ 0 := by linarith
    field_simp
  obtain ⟨m, v⟩ := bose_occupation_variance (Real.exp (-x)) h0 h1
  simp only [hpow]
  rw [m, hr] at v
  rw [m, hr]
  exact ⟨rfl, v⟩

/-- III.08.C01 (2), the sum of the two terms for fermions: with occupations `0, 1` and
`x = β(ε − μ)`, the sum over occupations is `1 + e^{−x}`, for every `x`. -/
theorem fermi_occupation_sum (x : ℝ) :
    ∑ n ∈ Finset.range 2, Real.exp (-(x * n)) = 1 + Real.exp (-x) := by
  simp [Finset.sum_range_succ]

/-- III.05.T07, occupation `0` or `1` written in the ratio `r`: with the weights `1` and `r`
(`r ≥ 0`) of the occupations `0` and `1`, the sum over occupations is `1 + r`, the mean
occupation is `r/(1 + r)` and the variance is `⟨N⟩(1 − ⟨N⟩)`. -/
theorem fermi_occupation_ratio (r : ℝ) (hr : 0 ≤ r) :
    ∑ n ∈ Finset.range 2, r ^ n = 1 + r ∧
    (∑ n ∈ Finset.range 2, (n : ℝ) * r ^ n) / (∑ n ∈ Finset.range 2, r ^ n) = r / (1 + r) ∧
    (∑ n ∈ Finset.range 2, (n : ℝ) ^ 2 * r ^ n) / (∑ n ∈ Finset.range 2, r ^ n)
        - ((∑ n ∈ Finset.range 2, (n : ℝ) * r ^ n) / (∑ n ∈ Finset.range 2, r ^ n)) ^ 2
      = r / (1 + r) * (1 - r / (1 + r)) := by
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    pow_zero, pow_one, zero_mul, one_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow]
  refine ⟨trivial, trivial, ?_⟩
  field_simp

/-- III.05.T07 and III.08.T04, the sum over the occupations of finitely many modes: for modes
`a` with ratios `0 ≤ r_a < 1`, the sum of `∏ₐ r_a^{n_a}` over all occupation patterns
`(n_a)` is `∏ₐ 1/(1 − r_a)`: the product of the one-mode functions. -/
theorem occupation_sum_product : ∀ (ι : Type u) [Fintype ι] (r : ι → ℝ), (∀ a, 0 ≤ r a) →
    (∀ a, r a < 1) → HasSum (fun n : ι → ℕ => ∏ a, r a ^ n a) (∏ a, (1 - r a)⁻¹) := by
  intro ι _
  refine Fintype.induction_empty_option
    (P := fun (ι : Type u) [Fintype ι] => ∀ r : ι → ℝ, (∀ a, 0 ≤ r a) → (∀ a, r a < 1) →
      HasSum (fun n : ι → ℕ => ∏ a, r a ^ n a) (∏ a, (1 - r a)⁻¹)) ?_ ?_ ?_ ι
  · intro α β _ e h r h0 h1
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h' := h (fun a => r (e a)) (fun a => h0 _) (fun a => h1 _)
    have e1 : ∏ a, (1 - r (e a))⁻¹ = ∏ b, (1 - r b)⁻¹ :=
      Fintype.prod_equiv e _ _ fun a => rfl
    rw [e1] at h'
    refine ((Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff).mp ?_
    convert h' using 1
    funext n
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
    exact (Fintype.prod_equiv e _ _ fun a => by simp).symm
  · intro r _ _
    simp
  · intro α _ h r h0 h1
    have g := hasSum_geometric_of_lt_one (h0 none) (h1 none)
    have h' := h (fun a => r (some a)) (fun a => h0 _) (fun a => h1 _)
    have hs : Summable fun x : ℕ × (α → ℕ) => r none ^ x.1 * ∏ a, r (some a) ^ x.2 a :=
      g.summable.mul_of_nonneg h'.summable (fun k => pow_nonneg (h0 none) k)
        (fun n => Finset.prod_nonneg fun a _ => pow_nonneg (h0 _) _)
    have hm := g.mul h' hs
    rw [Fintype.prod_option]
    refine ((Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).symm.hasSum_iff).mp ?_
    convert hm using 1
    funext x
    simp [Fintype.prod_option, Equiv.piOptionEquivProd]

/-- III.08.T04, the converse for infinitely many modes: for ratios `0 ≤ r_j < 1` (that is
`r_j = e^{−βε_j}` with `ε_j > 0`), if the partial products of `∏ⱼ (1 − r_j)⁻¹` are bounded,
the one-particle sum `∑ⱼ r_j` is finite. -/
theorem modes_product_finite_only_if {ι : Type*} (r : ι → ℝ) (h0 : ∀ a, 0 ≤ r a)
    (h1 : ∀ a, r a < 1) (M : ℝ) (hM : ∀ s : Finset ι, ∏ a ∈ s, (1 - r a)⁻¹ ≤ M) :
    Summable r := by
  classical
  have key : ∀ s : Finset ι, 1 + ∑ a ∈ s, r a ≤ ∏ a ∈ s, (1 - r a)⁻¹ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hpos : 0 < 1 - r a := by linarith [h1 a]
      have h2 : 1 + r a ≤ (1 - r a)⁻¹ := by
        rw [le_inv_comm₀ (by linarith [h0 a]) hpos, inv_eq_one_div, le_div_iff₀ (by linarith [h0 a])]
        nlinarith [h0 a]
      have h3 : 0 ≤ ∑ b ∈ s, r b := Finset.sum_nonneg fun b _ => h0 b
      calc 1 + (r a + ∑ b ∈ s, r b) ≤ (1 + r a) * (1 + ∑ b ∈ s, r b) := by nlinarith [h0 a]
        _ ≤ (1 - r a)⁻¹ * ∏ b ∈ s, (1 - r b)⁻¹ :=
          mul_le_mul h2 ih (by linarith) (inv_nonneg.mpr hpos.le)
  exact summable_of_sum_le h0 (c := M - 1) fun s => by linarith [key s, hM s]

end OccupationLaws

section EquilibriumEquality

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.AbstractStructure.Statistics
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- III.08.T01 (2), one term of the inequality of Klein: for `p ≥ 0` and `q > 0`,
`p ln p − p ln q − p + q ≥ 0`, with equality only for `p = q`. -/
theorem klein_term (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log p - p * Real.log q - p + q ∧
      (p * Real.log p - p * Real.log q - p + q = 0 → p = q) := by
  rcases hp.lt_or_eq with hpos | h0
  · have hx : 0 < q / p := div_pos hq hpos
    have hlog : Real.log (q / p) = Real.log q - Real.log p :=
      Real.log_div hq.ne' hpos.ne'
    have e : p * Real.log p - p * Real.log q - p + q = p * (q / p - 1 - Real.log (q / p)) := by
      rw [hlog]
      field_simp
      ring
    rw [e]
    constructor
    · exact mul_nonneg hpos.le (by linarith [Real.log_le_sub_one_of_pos hx])
    · intro h
      by_contra hne
      have hne1 : q / p ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hpos.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos hx hne1
      have : 0 < p * (q / p - 1 - Real.log (q / p)) := mul_pos hpos (by linarith)
      linarith
  · subst h0
    simp only [zero_mul, sub_zero, zero_add]
    refine ⟨by linarith, fun h => ?_⟩
    linarith

/-- III.08.T01 (2), equality only for the equilibrium state: in finite dimension, for a
self-adjoint `H`, `β T = 1`, a state `ρ` that reaches the bound,
`Tr(ρH) − T S(ρ) = −T ln Z`, is the equilibrium state `ρ_β`. -/
theorem free_energy_equality_only_gibbs [Nonempty m] (β T : ℝ) (hT : β * T = 1)
    (H ρ : Matrix m m ℂ) (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (heq : (ρ * H).trace.re - T * entropy ρ
      = -T * Real.log (NormedSpace.exp ((-β : ℂ) • H)).trace.re) :
    ρ = gibbs β H := by
  rw [partition_trace_spectral β H hH, Complex.ofReal_re] at heq
  set p := hρ.isHermitian.eigenvalues with hp
  set E := hH.eigenvalues with hE
  set Vr : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) with hVr
  set W : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hW
  have vr1 : Vrᴴ * Vr = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have vr2 : Vr * Vrᴴ = 1 := mul_eq_one_comm.mp vr1
  have w1 : Wᴴ * W = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have w2 : W * Wᴴ = 1 := mul_eq_one_comm.mp w1
  have sρ : ρ = Vr * Matrix.diagonal (fun k => (p k : ℂ)) * Vrᴴ := by
    have := hρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have sH : H = W * Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set A : Matrix m m ℂ := Vrᴴ * W with hA
  have hAA : A * Aᴴ = 1 := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vrᴴ * W * (Wᴴ * Vr) = Vrᴴ * (W * Wᴴ) * Vr := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [w2, Matrix.mul_one, vr1]
  have hAA' : Aᴴ * A = 1 := mul_eq_one_comm.mp hAA
  have e0 : ρ * H = Vr * Matrix.diagonal (fun k => (p k : ℂ)) * Vrᴴ
      * (W * Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ) := by rw [← sρ, ← sH]
  have ht : (ρ * H).trace = ∑ a, ∑ b, (p a : ℂ) * (Complex.normSq (A a b) : ℂ) * (E b : ℂ) := by
    rw [← trace_spectral A p E, e0, hA, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (Vr * Matrix.diagonal (fun k => (p k : ℂ)) * Vrᴴ
            * (W * Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ)).trace
        = (Vr * (Matrix.diagonal (fun k => (p k : ℂ)) * (Vrᴴ
            * (W * (Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ))))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun k => (p k : ℂ)) * (Vrᴴ
            * (W * (Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ)))) * Vr).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hre : (ρ * H).trace.re = ∑ a, ∑ b, p a * Complex.normSq (A a b) * E b := by
    have : (∑ a, ∑ b, (p a : ℂ) * (Complex.normSq (A a b) : ℂ) * (E b : ℂ))
        = ((∑ a, ∑ b, p a * Complex.normSq (A a b) * E b : ℝ) : ℂ) := by push_cast; rfl
    rw [ht, this, Complex.ofReal_re]
  set Z : ℝ := ∑ b, Real.exp (-β * E b) with hZ
  have Zp : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hq : ∀ b, 0 < gw β E b := fun b => div_pos (Real.exp_pos _) Zp
  have q1 : ∑ b, gw β E b = 1 := by
    simp only [gw]; rw [← Finset.sum_div]; exact div_self Zp.ne'
  have hlogq : ∀ b, Real.log (gw β E b) = -β * E b - Real.log Z := by
    intro b
    simp only [gw]
    rw [Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_exp]
  have p0 : ∀ a, 0 ≤ p a := hρ.eigenvalues_nonneg
  have p1 : ∑ a, p a = 1 := eigenvalues_sum_of_trace_one ρ hρ.isHermitian tρ
  have row : ∀ a, ∑ b, Complex.normSq (A a b) = 1 := unitary_row_sum A hAA
  have col : ∀ b, ∑ a, Complex.normSq (A a b) = 1 := unitary_col_sum A hAA'
  have hS : entropy ρ = -∑ a, p a * Real.log (p a) := by
    rw [entropy_eigenvalues ρ hρ.isHermitian]
    simp [Real.negMulLog, Finset.sum_neg_distrib, hp]
  have total : ∑ a, ∑ b, Complex.normSq (A a b)
        * (p a * Real.log (p a) - p a * Real.log (gw β E b) - p a + gw β E b)
      = β * ((ρ * H).trace.re - T * entropy ρ + T * Real.log Z) := by
    have s1 : ∑ a, ∑ b, Complex.normSq (A a b) * (p a * Real.log (p a))
        = ∑ a, p a * Real.log (p a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, row a, one_mul]
    have s2 : ∑ a, ∑ b, Complex.normSq (A a b) * (p a * Real.log (gw β E b))
        = -β * (ρ * H).trace.re - Real.log Z := by
      have e : ∀ a, ∑ b, Complex.normSq (A a b) * (p a * Real.log (gw β E b))
          = -β * ∑ b, p a * Complex.normSq (A a b) * E b - Real.log Z * p a := by
        intro a
        rw [Finset.mul_sum]
        have : Real.log Z * p a = ∑ b, Complex.normSq (A a b) * (p a * Real.log Z) := by
          rw [← Finset.sum_mul, row a]; ring
        rw [this, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hlogq b]; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p1, hre]
      ring
    have s3 : ∑ a, ∑ b, Complex.normSq (A a b) * p a = 1 := by
      have : ∀ a, ∑ b, Complex.normSq (A a b) * p a = p a := fun a => by
        rw [← Finset.sum_mul, row a, one_mul]
      simp only [this, p1]
    have s4 : ∑ a, ∑ b, Complex.normSq (A a b) * gw β E b = 1 := by
      rw [Finset.sum_comm]
      have : ∀ b, ∑ a, Complex.normSq (A a b) * gw β E b = gw β E b := fun b => by
        rw [← Finset.sum_mul, col b, one_mul]
      simp only [this, q1]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [s1, s2, s3, s4, hS]
    linear_combination (-(∑ a, p a * Real.log (p a)) - Real.log Z) * hT
  have tz : ∑ a, ∑ b, Complex.normSq (A a b)
        * (p a * Real.log (p a) - p a * Real.log (gw β E b) - p a + gw β E b) = 0 := by
    rw [total]
    have : (ρ * H).trace.re - T * entropy ρ + T * Real.log Z = 0 := by linarith
    rw [this, mul_zero]
  have tnn : ∀ a b, 0 ≤ Complex.normSq (A a b)
      * (p a * Real.log (p a) - p a * Real.log (gw β E b) - p a + gw β E b) := fun a b =>
    mul_nonneg (Complex.normSq_nonneg _) (klein_term (p a) (gw β E b) (p0 a) (hq b)).1
  have each : ∀ a b, A a b = 0 ∨ p a = gw β E b := by
    intro a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => tnn a b)).mp tz a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => tnn a b)).mp h1 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (Complex.normSq_eq_zero.mp h3)
    · exact Or.inr ((klein_term (p a) (gw β E b) (p0 a) (hq b)).2 h3)
  have comm : Matrix.diagonal (fun k => (p k : ℂ)) * A
      = A * Matrix.diagonal (fun k => (gw β E k : ℂ)) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases each a b with h | h
    · rw [h, mul_zero, zero_mul]
    · rw [h, mul_comm]
  have hVA : Vr * A = W := by
    rw [hA, ← Matrix.mul_assoc, vr2, Matrix.one_mul]
  have hAV : Aᴴ * Vrᴴ = Wᴴ := by
    rw [← Matrix.conjTranspose_mul, hVA]
  rw [gibbs_spectral β H hH, sρ]
  calc Vr * Matrix.diagonal (fun k => (p k : ℂ)) * Vrᴴ
      = Vr * (Matrix.diagonal (fun k => (p k : ℂ)) * A) * (Aᴴ * Vrᴴ) := by
        rw [Matrix.mul_assoc Vr, Matrix.mul_assoc Vr, Matrix.mul_assoc _ A, ← Matrix.mul_assoc A,
          hAA, Matrix.one_mul]
    _ = Vr * A * Matrix.diagonal (fun k => (gw β E k : ℂ)) * (Aᴴ * Vrᴴ) := by
        rw [comm, ← Matrix.mul_assoc Vr]
    _ = W * Matrix.diagonal (fun r => (gw β hH.eigenvalues r : ℂ)) * Wᴴ := by
        rw [hVA, hAV]

/-- III.08.T01 (2), the statement as worded: in finite dimension, for a self-adjoint `H`,
`β T = 1`, `T > 0`, every state `ρ` satisfies `Tr(ρH) − T S(ρ) ≥ −T ln Z`, with equality
exactly for `ρ = ρ_β`. -/
theorem free_energy_minimum_iff [Nonempty m] (β T : ℝ) (hT0 : 0 < T) (hT : β * T = 1)
    (H ρ : Matrix m m ℂ) (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1) :
    -T * Real.log (NormedSpace.exp ((-β : ℂ) • H)).trace.re
        ≤ (ρ * H).trace.re - T * entropy ρ ∧
      ((ρ * H).trace.re - T * entropy ρ
          = -T * Real.log (NormedSpace.exp ((-β : ℂ) • H)).trace.re ↔ ρ = gibbs β H) :=
  ⟨free_energy_minimum_matrix β T hT0.le hT H ρ hH hρ tρ,
    fun h => free_energy_equality_only_gibbs β T hT H ρ hH hρ tρ h,
    fun h => by rw [h]; exact gibbs_free_energy_value β T hT H hH⟩

end EquilibriumEquality

section PartitionBounds

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Used for III.08.T06 and III.09.C01, the spectral form of a self-adjoint matrix: `H = V diag(E) V†` with `V` the unitary of its
eigenvectors and `E` its eigenvalues, and then `V† H V = diag(E)`. -/
theorem hermitian_spectral_form (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix m m ℂ) = 1 ∧
    (hH.eigenvectorUnitary : Matrix m m ℂ) * (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ = 1 ∧
    H = (hH.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))
      * (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ ∧
    (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ * H * (hH.eigenvectorUnitary : Matrix m m ℂ)
      = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have sH : H = V * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  refine ⟨v1, v2, sH, ?_⟩
  calc Vᴴ * H * V = Vᴴ * (V * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Vᴴ) * V := by
        rw [← sH]
    _ = (Vᴴ * V) * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * (Vᴴ * V) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [v1, Matrix.one_mul, Matrix.mul_one]

/-- III.08.T06, the first inequality for matrices: for a self-adjoint `H`, every real `β` and
every orthonormal basis (the columns of a unitary `B`),
`∑_b e^{−β⟨b|H|b⟩} ≤ Tr e^{−βH}`. -/
theorem diagonal_partition_le_trace (β : ℝ) (H B : Matrix m m ℂ) (hH : H.IsHermitian)
    (hB : B * Bᴴ = 1) :
    ∑ k, Real.exp (-β * ((Bᴴ * H * B) k k).re) ≤ (NormedSpace.exp ((-β : ℂ) • H)).trace.re := by
  rw [partition_trace_spectral β H hH, Complex.ofReal_re]
  obtain ⟨D, d0, d1, d2, d3⟩ := diag_weights H B hH hB
  have h := diagonal_sum_le (fun a b => D b a) hH.eigenvalues β (fun a b => d0 b a)
    (fun a => d2 a) (fun b => d1 b)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d3 k]

/-- III.08.T06, the second inequality for matrices: for self-adjoint `H ≥ H₀` and `β ≥ 0`,
`Z ≤ Z₀`. -/
theorem partition_le_of_matrix_ge (β : ℝ) (hβ : 0 ≤ β) (H H₀ : Matrix m m ℂ)
    (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian) (hge : (H - H₀).PosSemidef) :
    (NormedSpace.exp ((-β : ℂ) • H)).trace.re ≤ (NormedSpace.exp ((-β : ℂ) • H₀)).trace.re := by
  rw [partition_trace_spectral β H hH, partition_trace_spectral β H₀ hH₀, Complex.ofReal_re,
    Complex.ofReal_re]
  obtain ⟨-, w2, -, sd⟩ := hermitian_spectral_form H hH
  set W : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hW
  obtain ⟨D, d0, d1, d2, d3⟩ := diag_weights H₀ W hH₀ w2
  refine partition_le_of_energy_ge hH.eigenvalues hH₀.eigenvalues (fun a b => D b a) β hβ
    (fun a b => d0 b a) (fun a => d2 a) (fun b => d1 b) fun a => ?_
  rw [← d3 a]
  have hp : (Wᴴ * (H - H₀) * W).PosSemidef := hge.conjTranspose_mul_mul_same W
  have hd := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := a))).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sd, Matrix.diagonal_apply_eq,
    Complex.sub_re, Complex.ofReal_re] at hd
  linarith

/-- III.08.T06, the third inequality for matrices: for self-adjoint `H₀` and `H = H₀ + V`,
`Z ≥ Z₀ e^{−β⟨V⟩₀}`, the mean of `V` being taken in the equilibrium state of `H₀`. -/
theorem partition_lower_matrix [Nonempty m] (β : ℝ) (H₀ V : Matrix m m ℂ) (hH₀ : H₀.IsHermitian)
    (hH : (H₀ + V).IsHermitian) :
    (NormedSpace.exp ((-β : ℂ) • H₀)).trace.re * Real.exp (-β * (gibbs β H₀ * V).trace.re)
      ≤ (NormedSpace.exp ((-β : ℂ) • (H₀ + V))).trace.re := by
  rw [partition_trace_spectral β (H₀ + V) hH, partition_trace_spectral β H₀ hH₀,
    Complex.ofReal_re, Complex.ofReal_re]
  obtain ⟨w1, w2, -, sd⟩ := hermitian_spectral_form H₀ hH₀
  set W : Matrix m m ℂ := (hH₀.eigenvectorUnitary : Matrix m m ℂ) with hW
  set E0 := hH₀.eigenvalues with hE0
  obtain ⟨D, d0, d1, d2, d3⟩ := diag_weights (H₀ + V) W hH w2
  have Zp : 0 < ∑ b, Real.exp (-β * E0 b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hmean : (gibbs β H₀ * V).trace.re
      = ∑ b, Real.exp (-β * E0 b) / (∑ s, Real.exp (-β * E0 s)) * ((Wᴴ * V * W) b b).re := by
    rw [gibbs_spectral β H₀ hH₀]
    have e : (W * Matrix.diagonal (fun r => (gw β E0 r : ℂ)) * Wᴴ * V).trace
        = (Matrix.diagonal (fun r => (gw β E0 r : ℂ)) * (Wᴴ * V * W)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
    rfl
  have h := partition_lower (hH.eigenvalues) E0 (fun b => ((Wᴴ * V * W) b b).re) D β
    (∑ b, Real.exp (-β * E0 b)) (fun b a => d0 a b) d1 d2 (fun b => ?_) rfl Zp
  · rw [hmean]
    exact h
  · rw [← d3 b, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, sd, Matrix.diagonal_apply_eq,
      Complex.add_re, Complex.ofReal_re]

/-- III.08.T06, the bounds on the free energy for matrices: for self-adjoint `H₀`, a
non-negative `V`, `H = H₀ + V` and `β > 0`, `F₀ ≤ F ≤ F₀ + ⟨V⟩₀`, where `F = −(1/β) ln Z`. -/
theorem free_energy_bounds_matrix [Nonempty m] (β : ℝ) (hβ : 0 < β) (H₀ V : Matrix m m ℂ)
    (hH₀ : H₀.IsHermitian) (hV : V.PosSemidef) :
    -(1 / β) * Real.log (NormedSpace.exp ((-β : ℂ) • H₀)).trace.re
        ≤ -(1 / β) * Real.log (NormedSpace.exp ((-β : ℂ) • (H₀ + V))).trace.re ∧
      -(1 / β) * Real.log (NormedSpace.exp ((-β : ℂ) • (H₀ + V))).trace.re
        ≤ -(1 / β) * Real.log (NormedSpace.exp ((-β : ℂ) • H₀)).trace.re
          + (gibbs β H₀ * V).trace.re := by
  have hH : (H₀ + V).IsHermitian := hH₀.add hV.isHermitian
  have pos : ∀ (K : Matrix m m ℂ) (hK : K.IsHermitian),
      0 < (NormedSpace.exp ((-β : ℂ) • K)).trace.re := fun K hK => by
    rw [partition_trace_spectral β K hK, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  exact free_energy_bounds β _ _ _ hβ (pos _ hH) (pos _ hH₀)
    (partition_le_of_matrix_ge β hβ.le (H₀ + V) H₀ hH hH₀ (by simpa using hV))
    (partition_lower_matrix β H₀ V hH₀ hH)

end PartitionBounds

/-! ## Chapter 9: quantum thermodynamics -/

section PopulationBalance

open AbstractPhysics.AbstractStructure.Statistics
  AbstractPhysics.ClassicalPhysics.StatisticalMechanics

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- III.09.C02, the passage to the logarithmic form of the balance: positive rates in detailed
balance at `β`, `W_ij e^{−βE_j} = W_ji e^{−βE_i}`, satisfy
`ln W_ij − ln W_ji = β (E_j − E_i)`. -/
theorem population_balance_log_form (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) (i j : ι) :
    Real.log (W i j) - Real.log (W j i) = β * (E j - E i) := by
  have h := congrArg Real.log (hdb i j)
  rw [Real.log_mul (hW i j).ne' (Real.exp_pos _).ne', Real.log_mul (hW j i).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h
  linarith

/-- III.09.C02, the currents vanish at the equilibrium weights: with rates in detailed balance
at `β`, the weights `pᵢ = e^{−βEᵢ}/∑ⱼ e^{−βEⱼ}` give `J_ij = W_ij p_j − W_ji p_i = 0` for
every pair of levels. -/
theorem currents_vanish_at_equilibrium (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) (i j : ι) :
    W i j * (Real.exp (-β * E j) / ∑ k, Real.exp (-β * E k))
      - W j i * (Real.exp (-β * E i) / ∑ k, Real.exp (-β * E k)) = 0 := by
  rw [← mul_div_assoc, ← mul_div_assoc, hdb i j, sub_self]

/-- III.09.C02, the statement as worded: let the weights `p_j` be positive with sum one, and
let the rates `W_ij` be positive and in detailed balance at `β`,
`W_ij e^{−βE_j} = W_ji e^{−βE_i}`. Then the expression of `Ṡ − β Q̇`,
`∑ᵢⱼ J_ij (−ln p_i − β E_i)` with `J_ij = W_ij p_j − W_ji p_i`, is non-negative, and it is
nought exactly at the equilibrium weights `pᵢ = e^{−βEᵢ}/∑ⱼ e^{−βEⱼ}`. -/
theorem population_entropy_production (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) :
    0 ≤ ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) ∧
    (∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0
      ↔ ∀ i, p i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)) := by
  have hlog := population_balance_log_form W E β hW hdb
  refine ⟨entropy_production_nonneg W E p β hW hp hlog, ?_⟩
  rw [entropy_production_eq_zero_iff W E p β hW hp hlog]
  constructor
  · intro h i
    exact vanishing_currents_equilibrium W E p β hW hp hp1 hlog h i
  · intro h i j
    rw [h i, h j]
    have := currents_vanish_at_equilibrium W E β hdb i j
    linarith

/-- III.09.C02 as a statement on the rates: along weights that change by jumps,
`ṗᵢ = ∑ⱼ (W_ij p_j − W_ji p_i)`, with positive rates in detailed balance at `β`, the function
`S − β ∑ᵢ pᵢEᵢ` has at each time a non-negative derivative: `Ṡ − β Q̇ ≥ 0`. -/
theorem population_rate_inequality (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (p : ℝ → ι → ℝ) (t : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p t i)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i))
    (hdot : ∀ i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t) :
    ∃ d : ℝ, HasDerivAt (fun s => shannon (p s) - β * ∑ i, p s i * E i) d t ∧ 0 ≤ d :=
  ⟨_, entropy_production_is_rate W E β p t hp hdot,
    entropy_production_nonneg W E (p t) β hW hp (population_balance_log_form W E β hW hdb)⟩

end PopulationBalance

section ReservoirIdentity

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped Kronecker ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Used for III.09.C01: the entropy of a product of two states is the sum of their
entropies, `S(ρ ⊗ γ) = S(ρ) + S(γ)`. -/
theorem entropy_product_state (ρ : Matrix n n ℂ) (γ : Matrix m m ℂ) (hρ : ρ.IsHermitian)
    (tρ : ρ.trace = 1) (hγ : γ.IsHermitian) (tγ : γ.trace = 1) :
    entropy (ρ ⊗ₖ γ) = entropy ρ + entropy γ := by
  obtain ⟨-, v2, sρ, -⟩ := hermitian_spectral_form ρ hρ
  obtain ⟨-, w2, sγ, -⟩ := hermitian_spectral_form γ hγ
  set V : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hV
  set W : Matrix m m ℂ := (hγ.eigenvectorUnitary : Matrix m m ℂ) with hW
  set p := hρ.eigenvalues with hp
  set q := hγ.eigenvalues with hq
  have p1 : ∑ a, p a = 1 := eigenvalues_sum_of_trace_one ρ hρ tρ
  have q1 : ∑ b, q b = 1 := eigenvalues_sum_of_trace_one γ hγ tγ
  have e : ρ ⊗ₖ γ = (V ⊗ₖ W) * Matrix.diagonal (fun x : n × m => ((p x.1 * q x.2 : ℝ) : ℂ))
      * (V ⊗ₖ W)ᴴ := by
    have hd : Matrix.diagonal (fun x : n × m => ((p x.1 * q x.2 : ℝ) : ℂ))
        = Matrix.diagonal (fun k => (p k : ℂ)) ⊗ₖ Matrix.diagonal (fun k => (q k : ℂ)) := by
      rw [Matrix.diagonal_kronecker_diagonal]
      congr 1
      funext x
      push_cast
      rfl
    rw [hd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← sρ, ← sγ]
  have hU : (V ⊗ₖ W) * (V ⊗ₖ W)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, v2, w2,
      Matrix.one_kronecker_one]
  rw [e, entropy_unitary _ _ hU, entropy_diagonal, entropy_eigenvalues ρ hρ,
    entropy_eigenvalues γ hγ, Fintype.sum_prod_type]
  have hterm : ∀ a b, Real.negMulLog (p a * q b)
      = q b * Real.negMulLog (p a) + p a * Real.negMulLog (q b) := by
    intro a b
    by_cases ha : p a = 0
    · simp [ha]
    by_cases hb : q b = 0
    · simp [hb]
    simp only [Real.negMulLog]
    rw [Real.log_mul ha hb]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, q1, p1, one_mul]
  rfl

/-- Remark after III.09.C01, the quantity is the correlation created plus the distance of the
reservoir from its equilibrium state: with `τ' = U (ρ ⊗ γ) U†` the final joint state, `τ'_S` and
`τ'_R` its restrictions to the system and to the reservoir, and `γ = e^{−βH}/Z`,
`ΔS_S + β ΔE_R = [S(τ'_S) + S(τ'_R) − S(τ')] + [β ΔE_R − (S(τ'_R) − S(γ))]`.
The first bracket is the correlation of the two parts; the second is the distance
`Tr τ'_R (ln τ'_R − ln γ)` written with the entropy and the energy. -/
theorem reservoir_quantity_decomposition [Nonempty m] (β : ℝ) (H : Matrix m m ℂ)
    (hH : H.IsHermitian) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (U : Matrix (n × m) (n × m) ℂ) (hU : U * Uᴴ = 1) :
    entropy (partialTrace (U * (ρ ⊗ₖ gibbs β H) * Uᴴ)) - entropy ρ
        + β * (((1 : Matrix n n ℂ) ⊗ₖ H * (U * (ρ ⊗ₖ gibbs β H) * Uᴴ)).trace.re
          - (H * gibbs β H).trace.re)
      = (entropy (partialTrace (U * (ρ ⊗ₖ gibbs β H) * Uᴴ))
          + entropy (partialTrace ((U * (ρ ⊗ₖ gibbs β H) * Uᴴ).submatrix Prod.swap Prod.swap))
          - entropy (U * (ρ ⊗ₖ gibbs β H) * Uᴴ))
        + (β * (((1 : Matrix n n ℂ) ⊗ₖ H * (U * (ρ ⊗ₖ gibbs β H) * Uᴴ)).trace.re
            - (H * gibbs β H).trace.re)
          - (entropy (partialTrace ((U * (ρ ⊗ₖ gibbs β H) * Uᴴ).submatrix Prod.swap Prod.swap))
            - entropy (gibbs β H))) := by
  obtain ⟨g1, g2⟩ := gibbs_state β H hH
  rw [entropy_unitary U _ hU, entropy_product_state ρ (gibbs β H) hρ.isHermitian tρ
    g1.isHermitian g2]
  ring

end ReservoirIdentity


end PhaseOne.CoverageQuantumFurther
