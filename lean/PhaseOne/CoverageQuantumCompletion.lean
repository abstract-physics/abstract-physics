import Mathlib
import PhaseOne.CoverageQuantum
import PhaseOne.CoverageQuantumFurther
import AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria
import AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference
import AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.KmsRelation
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.InteractingPartition
import AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry
import AbstractPhysics.Unification.FurtherStatements.RemainingStatements
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalOperator
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalPhases
import AbstractPhysics.AbstractStructure.Action.ScaleWeights
import AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans
import AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts

/-!
# Completion of the formal steps of Paper III (quantum physics)

Formal statements, with proofs, of steps in the derivations of the paper on quantum physics that
the earlier modules of this package leave to the text. Each declaration names in its docstring the
statement of the paper and the clause that it covers. The declarations, by statement:

Chapter 1 (abstract quantum structures and numbers)
* III.01.T04: `selfadjoint_symmetric_on_domain`, `eigenvectors_orthonormal_on_domain`,
  `atomic_weights_le_on_domain`, `heavy_levels_card_on_domain`,
  `weighted_levels_countable_on_domain` (item 1 for an operator defined on a domain only);
  `point_weight_eq_sum` (item 2: the total weight on levels is the sum of the weights).
* III.01.C01, remark: `weighted_sum_level` (the numbers `w k` are levels of `∑ w k Pₖ`).
* III.01.C02: `cosh_ge_quadratic`, `sech_square_integrable`, `kernel_of_product_is_kernel`.
* III.01.C04: `scale_projections_selfadjoint` (the projections are orthogonal).

Chapter 2 (quantum mechanics)
* III.02.T05: `position_momentum_commutator_on_functions`, `coordinates_commute_on_functions`,
  `momenta_commute_on_functions` (the wave realization as statements on functions).
* III.02.T06: `evolution_commutes_iff_generator_commutes`, `mean_constant_of_commute`,
  `mean_constant_in_time_iff_commute` (means constant in time; the weights of the labels).

Chapter 3 (measurement)
* III.03.T02: `productVector`, `actOnCopy`, `sectorVector`, `actOnCopy_productVector`,
  `productVector_inner`, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`,
  `sectorVector_inner`, `sector_combination_norm_sq`, `projection_parts`,
  `frequency_deviation_norm`, `wrong_frequency_part_norm` (the two statements as norms in the
  product vector).
* III.03.T04: `atoms_countable`, `diagonal_mass_eq_sum_sq`,
  `return_probability_average_tends_to_sum`, `sum_sq_atoms_pos_of_finite_support` (the limit as the
  sum of the squared weights of the levels; it is not zero for a measure carried by finitely many
  values).

Chapter 4 (composite systems and entanglement)
* III.04.T05: `fourteen_fifths_lt_two_sqrt_two` (the comparison of numbers).
* III.04.C01: `commutator_of_sums`, `total_generators_brackets`, `common_rotation_is_product`,
  `common_rotation_two_systems`, `two_spin_values_occur`, `two_spin_weight_in_state`.

Chapter 6 (free fields and gauge structures)
* III.06.C02: `first_order_solution_second_order` (the consequence for a solution, for operators).
* III.06.T03: `curvature_from_commutator_module`, `field_strength_gauge_transform` (fields with
  several components; the transformed field strength).

Chapter 7a (interacting fields)
* III.07.T01: `levelPhase`, `diagonalEvolution`, `levelPhase_norm`, `levelPhase_memℓp`,
  `diagonalEvolution_apply`, `diagonalEvolution_add`, `diagonalEvolution_zero`,
  `diagonalEvolution_sub`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`,
  `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt` (the statements on `U(t)` as an
  operator on square-summable sequences, with the constant `ħ`).
* III.07.C01, remark: `weight_comparison_real` (the comparison of weights for real order).

Chapter 7b (correlations and observations)
* III.10.C01: `insertion_at_time_bound`, `insertions_product_bound`, `mixture_correlation_bound`,
  `smeared_lowering_bound`.
* III.10.T04: `three_ratios_any_strength`, `overlap_ratio_at_two_sigma`,
  `three_ratios_at_two_sigma`.

Chapter 8 (quantum statistical mechanics)
* III.08.T03: `covariance_expansion`, `interpolation_integral_bounds`,
  `two_covariances_inequality` (the expansion in the eigenbasis of the state and both bounds).
* III.08.T04: `summable_weights_bounded_below_one`, `free_modes_product_of_one_particle_sum`.
* III.08.P01: `boltzmann_dispersion_level_set_null`, `boltzmann_dispersion_no_eigenfunction`.
* III.08.C02: `balance_without_number_iff`, `balance_fails_without_number_conservation`.
* III.08.T07: `occupation_count_bound_finite_window` (the bound for infinitely many modes).

Chapter 9 (quantum thermodynamics)
* III.09.X01, remark: `level_entropy_difference`, `level_entropy_le`, `level_entropy_lt`,
  `grouped_levels_entropy`, `degenerate_level_entropy_smaller`.
* III.09.X02: `exchangeMatrix`, `exchange_conj_apply`, `exchange_unitary_involution`,
  `exchange_product`, `pure_state_entropy_zero`, `gibbs_entropy_value`, `pure_state_energy`,
  `exchange_quantity_after_one`, `exchange_quantity_after_one_pos`, `exchange_quantity_after_two`.
-/

namespace PhaseOne.CoverageQuantumCompletion

/-! ## Chapter 1: weights on the levels of an operator with a domain -/

section LevelsOnDomain

open scoped InnerProductSpace ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- III.01.T04, for an unbounded `H`: a self-adjoint operator with its domain (in the sense of the
adjoint of a partially defined operator) is symmetric on its domain. The statements below assume
only this symmetry. -/
theorem selfadjoint_symmetric_on_domain [CompleteSpace E] (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) : ⟪A x, (y : E)⟫_ℂ = ⟪(x : E), A y⟫_ℂ := by
  have h : A.IsFormalAdjoint A := by
    have h' := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h'
  exact h x y

/-- III.01.T04 (1), for an operator defined on a domain only: unit eigenvectors, in the domain, of
an operator symmetric on its domain, at pairwise different real levels, are orthonormal. -/
theorem eigenvectors_orthonormal_on_domain {ι : Type*} (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) (e : ι → D) (a : ι → ℝ)
    (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • (e i : E))
    (hn : ∀ i, ‖(e i : E)‖ = 1) : Orthonormal ℂ fun i => (e i : E) := by
  refine ⟨hn, fun i j hij => ?_⟩
  have h := hT (e i) (e j)
  rw [he i, he j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have h2 : ((a i : ℂ) - (a j : ℂ)) * ⟪(e i : E), (e j : E)⟫_ℂ = 0 := by
    rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (ha (by exact_mod_cast sub_eq_zero.mp h3)) hij
  · exact h3

/-- III.01.T04 (1), for an unbounded `H`: for unit eigenvectors `e i`, in the domain, of an
operator symmetric on its domain, at pairwise different real levels,
`∑ᵢ |⟨e i, ψ⟩|² ≤ ‖ψ‖²` for every vector `ψ` of the space. -/
theorem atomic_weights_le_on_domain {ι : Type*} (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) (e : ι → D) (a : ι → ℝ)
    (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • (e i : E))
    (hn : ∀ i, ‖(e i : E)‖ = 1) (s : Finset ι) (ψ : E) :
    ∑ i ∈ s, ‖⟪(e i : E), ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
  (eigenvectors_orthonormal_on_domain D T hT e a ha he hn).sum_inner_products_le ψ

/-- III.01.T04 (1), for an unbounded `H`: for a unit vector `ψ` at most `n` levels carry a weight
of at least `1/n`. -/
theorem heavy_levels_card_on_domain {ι : Type*} (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) (e : ι → D) (a : ι → ℝ)
    (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • (e i : E))
    (hn : ∀ i, ‖(e i : E)‖ = 1) (s : Finset ι) (ψ : E) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn0 : 0 < n) :
    (s.filter fun i => 1 / (n : ℝ) ≤ ‖⟪(e i : E), ψ⟫_ℂ‖ ^ 2).card ≤ n := by
  have h := atomic_weights_le_on_domain D T hT e a ha he hn s ψ
  rw [hψ, one_pow] at h
  exact AbstractPhysics.AbstractStructure.QuantumTheory.heavy_levels_card s
    (fun i => ‖⟪(e i : E), ψ⟫_ℂ‖ ^ 2) (fun i _ => by positivity) h n hn0

/-- III.01.T04 (1), for an unbounded `H`: only countably many levels carry any weight. -/
theorem weighted_levels_countable_on_domain {ι : Type*} (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) (e : ι → D) (a : ι → ℝ)
    (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • (e i : E))
    (hn : ∀ i, ‖(e i : E)‖ = 1) (ψ : E) : {i | ⟪(e i : E), ψ⟫_ℂ ≠ 0}.Countable := by
  have hsum : Summable fun i => ‖⟪(e i : E), ψ⟫_ℂ‖ ^ 2 := by
    apply summable_of_sum_le (fun i => by positivity)
    intro s
    exact atomic_weights_le_on_domain D T hT e a ha he hn s ψ
  refine hsum.countable_support.mono fun i hi => ?_
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hi ⊢
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)

/-- III.01.T04 (2), the total weight on levels is the sum of the weights: for an orthonormal
family `v` (of eigenvectors) and `K` the closed span of the family, the weight
`‖P_K ψ‖²` of a vector on `K` is the sum `∑ᵢ |⟨v i, ψ⟩|²`. (For levels of multiplicity greater than
one the family contains an orthonormal basis of each level, and the terms of one level add to the
weight `‖P ψ‖²` of that level.) -/
theorem point_weight_eq_sum [CompleteSpace E] {ι : Type*} (v : ι → E) (hv : Orthonormal ℂ v)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (hK : (Submodule.span ℂ (Set.range v)).topologicalClosure = K) (ψ : E) :
    HasSum (fun i => ‖⟪v i, ψ⟫_ℂ‖ ^ 2) (‖K.starProjection ψ‖ ^ 2) := by
  have hmem : ∀ i, v i ∈ K := fun i => by
    rw [← hK]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hclosed : IsClosed (K : Set E) := by
    rw [← hK]; exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hclosed.completeSpace_coe
  set v' : ι → K := fun i => ⟨v i, hmem i⟩ with hv'
  have hv'o : Orthonormal ℂ v' := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact hv.1 i
    · exact hv.2 hij
  have hbot : (Submodule.span ℂ (Set.range v'))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxv : ∀ i, ⟪v i, (x : E)⟫_ℂ = 0 := fun i => by
      have hi : v' i ∈ Submodule.span ℂ (Set.range v') :=
        Submodule.subset_span (Set.mem_range_self i)
      have h0 : ⟪v' i, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hi hx
      exact h0
    have hxs : (x : E) ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩; exact hxv i
      · exact inner_zero_left _
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    have hxK : (x : E) ∈ Kᗮ := by
      have hc : (Submodule.span ℂ (Set.range v)).topologicalClosureᗮ
          = (Submodule.span ℂ (Set.range v))ᗮ := Submodule.orthogonal_closure _
      have hKo : Kᗮ = (Submodule.span ℂ (Set.range v))ᗮ := by rw [← hc, hK]
      rw [hKo]; exact hxs
    have h0 : ⟪(x : E), (x : E)⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal x.2 hxK
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  set b : HilbertBasis ι ℂ K := HilbertBasis.mkOfOrthogonalEqBot hv'o hbot with hb
  have hbv : ∀ i, b i = v' i := fun i => by
    rw [hb, HilbertBasis.coe_mkOfOrthogonalEqBot]
  set x : K := ⟨K.starProjection ψ, Submodule.starProjection_apply_mem K ψ⟩ with hx
  have h := b.hasSum_norm_inner_sq x
  have hcoef : ∀ i, ⟪b i, x⟫_ℂ = ⟪v i, ψ⟫_ℂ := by
    intro i
    rw [hbv i]
    have h1 : ⟪v' i, x⟫_ℂ = ⟪v i, K.starProjection ψ⟫_ℂ := rfl
    have h2 : ⟪v i, ψ - K.starProjection ψ⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hmem i) (K.sub_starProjection_mem_orthogonal ψ)
    rw [h1]
    rw [inner_sub_right, sub_eq_zero] at h2
    exact h2.symm
  have hnorm : ‖x‖ = ‖K.starProjection ψ‖ := rfl
  simp_rw [hcoef, hnorm] at h
  exact h

end LevelsOnDomain

/-! ## Chapter 1: further clauses on levels, the factorized action and the scale action -/

section LevelsOfWeightedSum

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- III.01.C01, the remark on a bounded cost: the numbers `w k` are levels of the energy
`∑ₖ w k Pₖ`. For projections that annihilate one another, a vector of the weight space `j`
(`P j v = v`) is an eigenvector of `∑_{k ∈ s} w k Pₖ` with the value `w j`, for every finite set
`s` of weights that contains `j`. -/
theorem weighted_sum_level (s : Finset ι) (P : ι → M →ₗ[K] M) (w : ι → K)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∘ₗ P j = 0) (j : ι) (hj : j ∈ s) (v : M)
    (hv : P j v = v) : (∑ k ∈ s, w k • P k) v = w j • v := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem j hj]
  · rw [LinearMap.smul_apply, hv]
  · intro k hk hkj
    have h0 : P k (P j v) = 0 := by
      have := congrArg (fun f => f v) (horth k hk j hj hkj)
      simpa using this
    rw [LinearMap.smul_apply, ← hv, h0, smul_zero]

end LevelsOfWeightedSum

section FactorizedAction

open MeasureTheory

open scoped InnerProductSpace

/-- III.01.C02, auxiliary: `cosh x ≥ 1 + x²/4`. -/
theorem cosh_ge_quadratic (x : ℝ) : 1 + x ^ 2 / 4 ≤ Real.cosh x := by
  have key : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 4 ≤ Real.cosh y := by
    intro y hy
    rw [Real.cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg hy
    have h2 := Real.add_one_le_exp (-y)
    linarith
  have h := key |x| (abs_nonneg x)
  rwa [Real.cosh_abs, sq_abs] at h

/-- III.01.C02: the solution `sech x = 1/cosh x` of `Aψ = 0` is square-integrable on the line. -/
theorem sech_square_integrable :
    Integrable (fun x : ℝ => (1 / Real.cosh x) ^ 2) ∧ MemLp (fun x : ℝ => 1 / Real.cosh x) 2 := by
  have hcont : Continuous fun x : ℝ => 1 / Real.cosh x := by
    simp only [one_div]
    exact Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
  have hint : Integrable (fun x : ℝ => (1 / Real.cosh x) ^ 2) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 4)
      (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hc := cosh_ge_quadratic x
    have hpos := Real.cosh_pos x
    have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    rw [Real.norm_of_nonneg (by positivity)]
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have e1 : (1 / Real.cosh x) ^ 2 ≤ 1 / Real.cosh x := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le hpos (by nlinarith)
    have e2 : 1 / Real.cosh x ≤ 4 * (1 + x ^ 2)⁻¹ := by
      rw [div_le_iff₀ hpos, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hx]
      nlinarith
    exact e1.trans e2
  refine ⟨hint, ?_⟩
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  exact hint

/-- III.01.C02: the kernel of `A*A` is that of `A`. For a vector `ψ` with
`⟨A*(Aψ), ψ⟩ = ‖Aψ‖²`, `A*(Aψ) = 0` exactly when `Aψ = 0`. -/
theorem kernel_of_product_is_kernel {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E → F) (Astar : F → E) (h0 : Astar 0 = 0)
    (ψ : E) (hadj : ⟪Astar (A ψ), ψ⟫_ℂ = ⟪A ψ, A ψ⟫_ℂ) : Astar (A ψ) = 0 ↔ A ψ = 0 := by
  constructor
  · intro h
    rw [h, inner_zero_left] at hadj
    exact inner_self_eq_zero.mp hadj.symm
  · intro h
    rw [h, h0]

end FactorizedAction

section ScaleProjections

open Matrix AbstractPhysics.AbstractStructure.Action

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.01.C04, the projections are orthogonal: if the matrices `F(r) = ∑ₖ rᵏ Pₖ` are self-adjoint
for the ratios `r` of an infinite set of non-zero real numbers, every `Pₖ` is self-adjoint; with
`Pₖ² = Pₖ` it is an orthogonal projection. -/
theorem scale_projections_selfadjoint (S : Set ℂ) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (hreal : ∀ x ∈ S, star x = x) (s : Finset ℤ) (P : ℤ → Matrix n n ℂ)
    (hF : ∀ r ∈ S, (scaleFamily s P r)ᴴ = scaleFamily s P r) : ∀ k ∈ s, (P k)ᴴ = P k := by
  refine scaleFamily_coefficients_unique_on S hS hS0 s (fun k => (P k)ᴴ) P fun r hr => ?_
  rw [← hF r hr]
  simp only [scaleFamily, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_zpow₀, hreal r hr]

end ScaleProjections

/-! ## Chapter 6: fields with several components -/

section GaugeModule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- III.06.T03, for fields with values in another space: let the potentials `A₁`, `A₂` be elements
of a ring `R` (functions with matrix values) acting on a module `M` (functions with several
components), and let the derivatives act on both, additively on `M` and with the product rule
`δ(A ψ) = (δA) ψ + A (δψ)`. If the two derivatives commute on `ψ`, the covariant derivatives
`Dᵢ ψ = δᵢ ψ + Aᵢ ψ` satisfy `[D₁, D₂] ψ = F ψ` with `F = δ₁A₂ − δ₂A₁ + [A₁, A₂]`. -/
theorem curvature_from_commutator_module (d₁ d₂ : R → R) (δ₁ δ₂ : M → M) (A₁ A₂ : R) (ψ : M)
    (add₁ : ∀ x y, δ₁ (x + y) = δ₁ x + δ₁ y) (add₂ : ∀ x y, δ₂ (x + y) = δ₂ x + δ₂ y)
    (leib₁ : ∀ (a : R) (x : M), δ₁ (a • x) = d₁ a • x + a • δ₁ x)
    (leib₂ : ∀ (a : R) (x : M), δ₂ (a • x) = d₂ a • x + a • δ₂ x)
    (comm : δ₁ (δ₂ ψ) = δ₂ (δ₁ ψ)) :
    (δ₁ (δ₂ ψ + A₂ • ψ) + A₁ • (δ₂ ψ + A₂ • ψ)) - (δ₂ (δ₁ ψ + A₁ • ψ) + A₂ • (δ₁ ψ + A₁ • ψ))
      = (d₁ A₂ - d₂ A₁ + (A₁ * A₂ - A₂ * A₁)) • ψ := by
  rw [add₁, add₂, leib₁, leib₂, comm]
  simp only [smul_add, add_smul, sub_smul, mul_smul]
  abel

/-- III.06.T03, the gauge transformation of the field strength: if `[D₁, D₂] ψ = F ψ` for every
`ψ`, and `D'ᵢ = U Dᵢ U⁻¹` (here `V = U⁻¹`, `V U = 1`), then `[D'₁, D'₂] ψ = (U F U⁻¹) ψ` for every
`ψ`: `F' = U F U⁻¹`. -/
theorem field_strength_gauge_transform (U V F : R) (hVU : V * U = 1) (D₁ D₂ : M → M)
    (hF : ∀ ψ, D₁ (D₂ ψ) - D₂ (D₁ ψ) = F • ψ) (ψ : M) :
    U • D₁ (V • (U • D₂ (V • ψ))) - U • D₂ (V • (U • D₁ (V • ψ))) = (U * F * V) • ψ := by
  have h : ∀ x : M, V • (U • x) = x := fun x => by rw [← mul_smul, hVU, one_smul]
  rw [h, h, ← smul_sub, hF, mul_smul, mul_smul]

end GaugeModule

section FirstOrderSolution

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- III.06.C02, the consequence for a solution, for operators on fields with several components:
if `Γ` is a linear operator with `Γ² = □` (as an operator), a solution of `(iΓ − μ)ψ = 0`
satisfies `(□ + μ²)ψ = 0`. -/
theorem first_order_solution_second_order (Γ Box : M →ₗ[ℂ] M) (hΓ : Γ ∘ₗ Γ = Box) (μ : ℂ) (ψ : M)
    (hψ : Complex.I • Γ ψ - μ • ψ = 0) : Box ψ + μ ^ 2 • ψ = 0 := by
  have h1 : Γ ψ = (-Complex.I * μ) • ψ := by
    have h2 : Complex.I • Γ ψ = μ • ψ := sub_eq_zero.mp hψ
    have h3 : (-Complex.I) • (Complex.I • Γ ψ) = Γ ψ := by
      rw [smul_smul]; simp
    rw [← h3, h2, smul_smul]
  have h4 : Box ψ = Γ (Γ ψ) := by rw [← hΓ]; rfl
  rw [h4, h1, map_smul, h1, smul_smul, ← add_smul]
  have : -Complex.I * μ * (-Complex.I * μ) + μ ^ 2 = 0 := by
    have hI := Complex.I_mul_I
    linear_combination (μ ^ 2) * hI
  rw [this, zero_smul]

end FirstOrderSolution

/-! ## Chapter 8: the exchange condition without conservation of the number -/

section BalanceWithoutNumber

/-- III.08.C02, the example without conservation of the number: for the mode with the states
`(E, N) = (0, 0)` and `(ε, 1)` and the reservoir with two states of energies `0`, `ε` and number
`0`, weights `1` and `e^{-βε}`, the symmetric exchange of `(1, r₀)` with `(0, r₁)` at the rate `k`
gives the reduced rates `k · 1` (from the state `1` to `0`) and `k · e^{-βε}` (from `0` to `1`).
The balance for the weights `e^{-β(E − μN)}`, that is `e^{-β(ε − μ)} · k = 1 · k e^{-βε}`, holds
exactly when `μ = 0` (for `β ≠ 0`, `k ≠ 0`). -/
theorem balance_without_number_iff (β ε μ k : ℝ) (hβ : β ≠ 0) (hk : k ≠ 0) :
    Real.exp (-(β * (ε - μ * 1))) * (k * 1)
        = Real.exp (-(β * (0 - μ * 0))) * (k * Real.exp (-(β * ε))) ↔ μ = 0 := by
  have e : Real.exp (-(β * (ε - μ * 1))) = Real.exp (β * μ) * Real.exp (-(β * ε)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  simp only [mul_zero, sub_zero, neg_zero, Real.exp_zero, one_mul, mul_one]
  have hpos : 0 < Real.exp (-(β * ε)) := Real.exp_pos _
  constructor
  · intro h
    have h1 : Real.exp (β * μ) = 1 := by
      have h2 : (Real.exp (β * μ) - 1) * (Real.exp (-(β * ε)) * k) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 (mul_ne_zero hpos.ne' hk)
    have h4 : β * μ = 0 := by
      have := Real.exp_eq_one_iff (β * μ)
      exact this.mp h1
    exact (mul_eq_zero.mp h4).resolve_left hβ
  · intro h
    rw [h]; simp; ring

/-- III.08.C02, the example without conservation of the number, with its kernel: the system has
the states `false`, `true` with `(E, N) = (0, 0)`, `(ε, 1)`; the reservoir has the states `false`,
`true` with energies `0`, `ε` and number `0`; the joint kernel exchanges `(true, false)` with
`(false, true)` at the rate `k ≠ 0` and is zero otherwise. It is symmetric and keeps the total
energy, and the balance of the reduced kernel for the weights `e^{-β(E − μN)}` (the conclusion of
`reduced_kernel_grand_balance` between the two states of the system) holds exactly when
`μ = 0`, for `β ≠ 0`. -/
theorem balance_fails_without_number_conservation (β ε μ k : ℝ) (hβ : β ≠ 0) (hk : k ≠ 0) :
    let T : Bool × Bool → Bool × Bool → ℝ := fun x y =>
      if (x = (true, false) ∧ y = (false, true)) ∨ (x = (false, true) ∧ y = (true, false))
      then k else 0
    let E : Bool → ℝ := fun b => if b then ε else 0
    let N : Bool → ℝ := fun b => if b then 1 else 0
    let εR : Bool → ℝ := fun b => if b then ε else 0
    let nR : Bool → ℝ := fun _ => 0
    (∀ x y, T x y = T y x) ∧ (∀ x y, T x y ≠ 0 → E x.1 + εR x.2 = E y.1 + εR y.2) ∧
      ((∑ r, ∑ s, T (false, s) (true, r) * Real.exp (-(β * (εR r - μ * nR r))))
            * Real.exp (-(β * (E true - μ * N true)))
          = (∑ r, ∑ s, T (true, s) (false, r) * Real.exp (-(β * (εR r - μ * nR r))))
            * Real.exp (-(β * (E false - μ * N false))) ↔ μ = 0) := by
  intro T E N εR nR
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [T]
    exact if_congr ⟨fun h => h.elim (fun h' => Or.inr ⟨h'.2, h'.1⟩) (fun h' => Or.inl ⟨h'.2, h'.1⟩),
      fun h => h.elim (fun h' => Or.inr ⟨h'.2, h'.1⟩) (fun h' => Or.inl ⟨h'.2, h'.1⟩)⟩ rfl rfl
  · intro x y hxy
    simp only [T] at hxy
    by_cases h : (x = (true, false) ∧ y = (false, true)) ∨ (x = (false, true) ∧ y = (true, false))
    · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy, E, εR]
    · simp [h] at hxy
  · simp only [T, E, N, εR, nR, Fintype.sum_bool]
    simp [hβ, hk]

end BalanceWithoutNumber

/-! ## Chapter 2: conservation in time; the commutation relations on functions -/

section ConservationInTime

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- III.02.T06: an element `A` commutes with the evolution `e^{tX}` at every real time exactly
when it commutes with the generator `X` (for the evolution of an energy `H`, `X = H/(ia)`). -/
theorem evolution_commutes_iff_generator_commutes (X A : 𝔸) :
    (∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) * A = A * NormedSpace.exp ((t : ℂ) • X))
      ↔ X * A = A * X := by
  constructor
  · intro h
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by
      have h0 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X ((0 : ℝ) : ℂ)
      have h1 := h0.scomp (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
      simpa [Function.comp_def] using h1
    have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) * A
        - A * NormedSpace.exp ((t : ℂ) • X)) (X * A - A * X) 0 :=
      (hd.mul_const A).sub (hd.const_mul A)
    have hz : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) * A
        - A * NormedSpace.exp ((t : ℂ) • X)) = fun _ => 0 := by
      funext t; rw [h t, sub_self]
    rw [hz] at hf
    exact sub_eq_zero.mp (hf.unique (hasDerivAt_const 0 (0 : 𝔸)))
  · intro h t
    have hc : Commute ((t : ℂ) • X) A := Commute.smul_left h _
    exact hc.exp_left

end ConservationInTime

section ConservationMatrices

open Matrix

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- III.02.T06, the weights of the labels: if `B` commutes with the energy `H`, its mean
`Tr(ρ(t) B)` in the evolved state `ρ(t) = U(t) ρ U(t)⁻¹`, `U(t) = e^{-itH/a}`, is the same at every
time, for every matrix `ρ`. With `B` a spectral projection of an observable that commutes with `H`
this is the constancy of the weight of a label. -/
theorem mean_constant_of_commute (H B ρ : Matrix n n ℂ) (a t : ℝ) (hc : B * H = H * B) :
    (NormedSpace.exp ((-Complex.I * t / a) • H) * ρ * NormedSpace.exp (-((-Complex.I * t / a) • H))
        * B).trace = (ρ * B).trace := by
  set z : ℂ := -Complex.I * t / a with hz
  have hU : NormedSpace.exp (-(z • H)) * NormedSpace.exp (z • H) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (z • H)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have hcomm : Commute (NormedSpace.exp (z • H)) B := by
    have h1 : Commute (z • H) B := Commute.smul_left hc.symm _
    exact h1.exp_left
  calc (NormedSpace.exp (z • H) * ρ * NormedSpace.exp (-(z • H)) * B).trace
      = (NormedSpace.exp (z • H) * (ρ * NormedSpace.exp (-(z • H)) * B)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ * NormedSpace.exp (-(z • H)) * B * NormedSpace.exp (z • H)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (ρ * (NormedSpace.exp (-(z • H)) * (B * NormedSpace.exp (z • H)))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ * B).trace := by
        rw [← hcomm.eq, ← Matrix.mul_assoc (NormedSpace.exp (-(z • H))), hU, Matrix.one_mul]

open scoped Matrix.Norms.Operator in
/-- III.02.T06, the statement on means in time, for matrices: for `a ≠ 0` an observable `A`
without explicit dependence on time has, in every state `ρ`, a mean `Tr(ρ(t) A)` in the evolved
state `ρ(t) = e^{-itH/a} ρ e^{itH/a}` that is constant in time, exactly when `[A, H] = 0`. -/
theorem mean_constant_in_time_iff_commute (H A : Matrix n n ℂ) (a : ℝ) (ha : a ≠ 0) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → ∀ t : ℝ,
        (NormedSpace.exp ((-Complex.I * t / a) • H) * ρ
          * NormedSpace.exp (-((-Complex.I * t / a) • H)) * A).trace = (ρ * A).trace)
      ↔ A * H = H * A := by
  constructor
  · intro h
    have hX : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • ((-Complex.I / a) • H)) * A
        = A * NormedSpace.exp ((t : ℂ) • ((-Complex.I / a) • H)) := by
      intro t
      have e : (t : ℂ) • ((-Complex.I / a) • H) = (-Complex.I * t / a) • H := by
        rw [smul_smul]; congr 1; ring
      rw [e]
      set z : ℂ := -Complex.I * t / a with hz
      have hU : NormedSpace.exp (z • H) * NormedSpace.exp (-(z • H)) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (z • H)).neg_right), add_neg_cancel,
          NormedSpace.exp_zero]
      have hsep : NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H) - A = 0 := by
        apply PhaseOne.CoverageQuantumFurther.matrix_states_separate
        intro ρ hρ tρ
        have h1 := h ρ hρ tρ t
        rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero, ← h1]
        calc (ρ * (NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H))).trace
            = (ρ * NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (NormedSpace.exp (z • H) * (ρ * NormedSpace.exp (-(z • H)) * A)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (NormedSpace.exp (z • H) * ρ * NormedSpace.exp (-(z • H)) * A).trace := by
              simp only [Matrix.mul_assoc]
      have h2 : NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H) = A := sub_eq_zero.mp hsep
      calc NormedSpace.exp (z • H) * A
          = NormedSpace.exp (z • H) * (NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H)) := by
            rw [h2]
        _ = A * NormedSpace.exp (z • H) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h3 := (evolution_commutes_iff_generator_commutes ((-Complex.I / a) • H) A).mp hX
    rw [smul_mul_assoc, mul_smul_comm] at h3
    have hne : (-Complex.I / (a : ℂ)) ≠ 0 := by
      refine div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      exact_mod_cast ha
    exact (smul_right_injective _ hne h3).symm
  · intro h ρ _ _ t
    exact mean_constant_of_commute H A ρ a t h

end ConservationMatrices

section CommutationOnFunctions

variable {n : ℕ}

/-- III.02.T05, the wave realization as a statement on functions: for a function `ψ` of `n` real
coordinates, differentiable at the point `x`, with `(x̂ᵢ φ)(y) = yᵢ φ(y)` and
`(p̂ⱼ φ)(y) = -i a ∂ⱼφ(y)`, one has `(x̂ᵢ p̂ⱼ ψ − p̂ⱼ x̂ᵢ ψ)(x) = i a δᵢⱼ ψ(x)`. -/
theorem position_momentum_commutator_on_functions (a : ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) (hψ : DifferentiableAt ℝ ψ x) (i j : Fin n) :
    (x i : ℂ) * (-Complex.I * a * fderiv ℝ ψ x (Pi.single j 1))
        - (-Complex.I * a * fderiv ℝ (fun y => (y i : ℂ) * ψ y) x (Pi.single j 1))
      = Complex.I * a * (if i = j then 1 else 0) * ψ x := by
  have hc : HasFDerivAt (fun y : Fin n → ℝ => (y i : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x :=
    (Complex.ofRealCLM.hasFDerivAt).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  have hp : HasFDerivAt (fun y : Fin n → ℝ => (y i : ℂ) * ψ y)
      ((x i : ℂ) • fderiv ℝ ψ x + ψ x • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))) x :=
    hc.mul hψ.hasFDerivAt
  rw [hp.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]; ring

/-- III.02.T05: the coordinates commute among themselves, as operators of multiplication. -/
theorem coordinates_commute_on_functions (ψ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (i j : Fin n) :
    (x i : ℂ) * ((x j : ℂ) * ψ x) = (x j : ℂ) * ((x i : ℂ) * ψ x) := by ring

end CommutationOnFunctions

/-! ## Chapter 8: counting occupations of infinitely many modes with a finite window -/

section OccupationCountInfinite

/-- III.08.T07, the bound for infinitely many modes: for modes with positive costs `ε j` such that
the set `J_E = {j : ε j ≤ E}` is finite, the number of occupation patterns (finitely many
occupied modes) of total cost at most `E` is at most `∏_{j ∈ J_E} (1 + ⌊E/ε j⌋)`. -/
theorem occupation_count_bound_finite_window {ι : Type*} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j) (E : ℝ)
    (hJ : {j | ε j ≤ E}.Finite) :
    Set.ncard {n : ι →₀ ℕ | (n.sum fun j k => ε j * k) ≤ E}
      ≤ ∏ j ∈ hJ.toFinset, (1 + ⌊E / ε j⌋₊) := by
  classical
  have hterm : ∀ n : ι →₀ ℕ, (n.sum fun j k => ε j * k) ≤ E → ∀ j, n j ≠ 0 →
      ε j * n j ≤ E := by
    intro n hn j hj
    have hmem : j ∈ n.support := Finsupp.mem_support_iff.mpr hj
    have h1 : ε j * n j ≤ ∑ i ∈ n.support, ε i * n i :=
      Finset.single_le_sum (f := fun i => ε i * (n i : ℝ))
        (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)) hmem
    exact h1.trans hn
  have hsupp : ∀ n : ι →₀ ℕ, (n.sum fun j k => ε j * k) ≤ E → ∀ j, n j ≠ 0 → ε j ≤ E := by
    intro n hn j hj
    have h1 := hterm n hn j hj
    have h2 : (1 : ℝ) ≤ n j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    nlinarith [hε j]
  have hle : ∀ n : ι →₀ ℕ, (n.sum fun j k => ε j * k) ≤ E → ∀ j, n j ≤ ⌊E / ε j⌋₊ := by
    intro n hn j
    by_cases hj : n j = 0
    · rw [hj]; exact Nat.zero_le _
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ (hε j)]
      have := hterm n hn j hj
      linarith
  set T : Finset (hJ.toFinset → ℕ) :=
    Fintype.piFinset fun j : hJ.toFinset => Finset.range (1 + ⌊E / ε (j : ι)⌋₊) with hT
  have hcard : T.card = ∏ j ∈ hJ.toFinset, (1 + ⌊E / ε j⌋₊) := by
    rw [hT, Fintype.card_piFinset]
    simp only [Finset.card_range]
    exact Finset.prod_coe_sort hJ.toFinset fun j => 1 + ⌊E / ε j⌋₊
  rw [← hcard, ← Set.ncard_coe_finset T]
  refine Set.ncard_le_ncard_of_injOn (fun n : ι →₀ ℕ => fun j : hJ.toFinset => n (j : ι)) ?_ ?_
    T.finite_toSet
  · intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    have := hle n hn (j : ι)
    omega
  · intro n hn n' hn' hEq
    simp only [Set.mem_ofPred_eq] at hn hn'
    ext j
    by_cases hj : ε j ≤ E
    · have hjJ : j ∈ hJ.toFinset := hJ.mem_toFinset.mpr hj
      exact congrFun hEq ⟨j, hjJ⟩
    · have h1 : n j = 0 := by
        by_contra h; exact hj (hsupp n hn j h)
      have h2 : n' j = 0 := by
        by_contra h; exact hj (hsupp n' hn' j h)
      rw [h1, h2]

end OccupationCountInfinite

/-! ## Chapter 2: the momenta commute on functions -/

section MomentaCommute

variable {n : ℕ}

/-- III.02.T05, the momenta commute among themselves, as a statement on functions: for a function
`ψ` of `n` real coordinates that is twice continuously differentiable at `x`, with
`(p̂ⱼ φ)(y) = -i a ∂ⱼφ(y)`, one has `(p̂ᵢ p̂ⱼ ψ)(x) = (p̂ⱼ p̂ᵢ ψ)(x)`. -/
theorem momenta_commute_on_functions (a : ℝ) (ψ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ x) (i j : Fin n) :
    -Complex.I * a * fderiv ℝ (fun y => -Complex.I * a * fderiv ℝ ψ y (Pi.single j 1)) x
        (Pi.single i 1)
      = -Complex.I * a * fderiv ℝ (fun y => -Complex.I * a * fderiv ℝ ψ y (Pi.single i 1)) x
        (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ ψ x := hψ.isSymmSndFDerivAt (by simp)
  have key : ∀ v w : Fin n → ℝ,
      fderiv ℝ (fun y => -Complex.I * a * fderiv ℝ ψ y v) x w
        = -Complex.I * a * fderiv ℝ (fderiv ℝ ψ) x w v := by
    intro v w
    have h1 : HasFDerivAt (fun y => fderiv ℝ ψ y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd.hasFDerivAt
    have h2 := h1.const_mul (-Complex.I * a)
    rw [h2.fderiv]
    simp
  rw [key, key, hsymm.eq]

end MomentaCommute

/-! ## Chapter 3: the time average of the return amplitude -/

section ReturnAmplitude

open MeasureTheory

/-- III.03.T04: for a finite measure on the line only countably many single values carry a
weight. -/
theorem atoms_countable (μ : Measure ℝ) [IsFiniteMeasure μ] : {x : ℝ | μ {x} ≠ 0}.Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : ℝ => ({x} : Set ℝ))
    (fun x => measurableSet_singleton x)
    (fun x y hxy => Set.disjoint_singleton.mpr hxy)
  simpa [pos_iff_ne_zero] using h

/-- III.03.T04: for a finite measure `μ` on the line, `∫ μ({λ}) dμ(λ)` is the sum
`∑_λ μ({λ})²` of the squared weights of the single values (the sum runs over all real `λ`; only
countably many terms are different from zero). -/
theorem diagonal_mass_eq_sum_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫⁻ x, μ {x} ∂μ = ∑' x : ℝ, μ {x} ^ 2 := by
  set A : Set ℝ := {x : ℝ | μ {x} ≠ 0} with hA
  have hAc : A.Countable := atoms_countable μ
  have hAm : MeasurableSet A := hAc.measurableSet
  have h1 : ∫⁻ x, μ {x} ∂μ = ∫⁻ x in A, μ {x} ∂μ := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · have : μ {x} = 0 := by simpa [hA] using hx
      simp [hx, this]
  rw [h1, lintegral_countable _ hAc]
  have h2 : ∑' x : ℝ, μ {x} ^ 2 = ∑' x : A, μ {(x : ℝ)} ^ 2 := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun x : ℝ => μ {x} ^ 2)
    intro x hx
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hx
    exact hx
  rw [h2]
  exact tsum_congr fun x => by rw [sq]

/-- III.03.T04, the statement of the limit as worded, for a finite measure `μ` on the line: the
average over `-T ≤ t ≤ T` of the squared amplitude `|∫ e^{-itλ} dμ(λ)|²` tends, as `T → ∞`, to
`∑_λ μ({λ})²`. (That the return amplitude of a unit vector is the amplitude of its spectral
measure is the spectral theorem and is not part of this statement.) -/
theorem return_probability_average_tends_to_sum (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * T) : ℂ) * ∫ t in (-T)..T,
        ((Complex.normSq (∫ l, Complex.exp (-Complex.I * t * l) ∂μ) : ℝ) : ℂ)) Filter.atTop
      (nhds (((∑' x : ℝ, μ {x} ^ 2).toReal : ℝ) : ℂ)) := by
  have h := PhaseOne.CoverageQuantumFurther.return_probability_average_limit μ
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h3 : (∫ p : ℝ × ℝ, (if p.1 = p.2 then (1 : ℝ) else 0) ∂(μ.prod μ))
      = (∑' x : ℝ, μ {x} ^ 2).toReal := by
    rw [← diagonal_mass_eq_sum_sq, ← (PhaseOne.CoverageQuantumFurther.diagonal_mass_zero_iff μ).1]
    have : (fun p : ℝ × ℝ => (if p.1 = p.2 then (1 : ℝ) else 0))
        = Set.indicator {p : ℝ × ℝ | p.1 = p.2} (fun _ => (1 : ℝ)) := by
      funext p; simp [Set.indicator]
    rw [this, integral_indicator hD]
    simp [Measure.real]
  rw [h3] at h
  exact h

/-- III.03.T04, finite dimension: a finite measure on the line that is not zero and is carried by
finitely many values (as the spectral measure of a non-zero vector is in finite dimension, where
it is carried by the eigenvalues) has `∑_λ μ({λ})² > 0`: the limit of the averaged squared return
amplitude is never zero. -/
theorem sum_sq_atoms_pos_of_finite_support (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0) : 0 < ∑' x : ℝ, μ {x} ^ 2 := by
  rw [pos_iff_ne_zero, ← diagonal_mass_eq_sum_sq,
    ← (PhaseOne.CoverageQuantumFurther.diagonal_mass_zero_iff μ).1,
    Ne, (PhaseOne.CoverageQuantumFurther.diagonal_mass_zero_iff μ).2]
  intro h0
  apply hμ
  have hs0 : μ (↑s : Set ℝ) = 0 := by
    have : (↑s : Set ℝ) = ⋃ x ∈ s, ({x} : Set ℝ) := by ext y; simp
    rw [this]
    exact (measure_biUnion_null_iff s.countable_toSet).mpr fun x _ => h0 x
  have : μ Set.univ = 0 := by
    rw [← Set.union_compl_self (↑s : Set ℝ)]
    exact measure_union_null hs0 hs
  exact Measure.measure_univ_eq_zero.mp this

end ReturnAmplitude

/-! ## Chapter 3: repeated preparation, in the product vector -/

section RepeatedPreparation

open Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Used for III.03.T02. The product vector `φ₁ ⊗ ⋯ ⊗ φ_N` of `N` vectors with components labelled by `ι`, as a function
of `N` labels. The squared norm of such a function `f` is `∑ₓ |f x|²`. -/
def productVector (φ : Fin N → ι → ℂ) : (Fin N → ι) → ℂ := fun x => ∏ k, φ k (x k)

/-- Used for III.03.T02. The operator that acts with the matrix `A` on the copy `k` and with the identity on the
others, on functions of `N` labels. -/
def actOnCopy (k : Fin N) (A : Matrix ι ι ℂ) (f : (Fin N → ι) → ℂ) : (Fin N → ι) → ℂ :=
  fun x => ∑ y, A (x k) y * f (Function.update x k y)

/-- III.03.T02: an operator acting on one copy carries a product vector to the product vector in
which that factor is replaced by its image. -/
theorem actOnCopy_productVector (k : Fin N) (A : Matrix ι ι ℂ) (φ : Fin N → ι → ℂ) :
    actOnCopy k A (productVector φ) = productVector (Function.update φ k (A *ᵥ φ k)) := by
  funext x
  have hrest : ∀ (g : Fin N → ι → ℂ) (z : Fin N → ι), (∀ j, j ≠ k → g j = φ j) →
      (∀ j, j ≠ k → z j = x j) →
      ∏ j ∈ Finset.univ.erase k, g j (z j) = ∏ j ∈ Finset.univ.erase k, φ j (x j) := by
    intro g z hg hz
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [hg j hjk, hz j hjk]
  have h1 : productVector (Function.update φ k (A *ᵥ φ k)) x
      = (A *ᵥ φ k) (x k) * ∏ j ∈ Finset.univ.erase k, φ j (x j) := by
    rw [productVector, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      hrest (Function.update φ k (A *ᵥ φ k)) x (fun j hj => Function.update_of_ne hj _ _)
        (fun _ _ => rfl), Function.update_self]
  have h2 : ∀ y, productVector φ (Function.update x k y)
      = φ k y * ∏ j ∈ Finset.univ.erase k, φ j (x j) := by
    intro y
    rw [productVector, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      hrest φ (Function.update x k y) (fun _ _ => rfl) (fun j hj => Function.update_of_ne hj _ _),
      Function.update_self]
  rw [h1, actOnCopy, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h2 y]; ring

/-- III.03.T02: the inner product of two product vectors is the product of the inner products of
their factors. -/
theorem productVector_inner (φ χ : Fin N → ι → ℂ) :
    ∑ x, conj (productVector φ x) * productVector χ x = ∏ k, ∑ y, conj (φ k y) * χ k y := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [productVector]
  rw [map_prod, Finset.prod_mul_distrib]

/-- Used for III.03.T02. The product vector in which the copies of the set `S` carry the vector `u` and the others the
vector `w`. With `u = Pψ` and `w = ψ − Pψ` it is the part of `ψ^{⊗N}` in which the outcome occurs
exactly on the copies of `S`. -/
def sectorVector (u w : ι → ℂ) (S : Finset (Fin N)) : (Fin N → ι) → ℂ :=
  productVector fun k => if k ∈ S then u else w

omit [Fintype ι] in
/-- III.03.T02: the product vector `ψ^{⊗N}` is the sum, over the sets `S` of copies, of its parts
in which the outcome occurs exactly on `S`. -/
theorem productVector_eq_sum_sectors (u w : ι → ℂ) (x : Fin N → ι) :
    productVector (fun _ : Fin N => u + w) x = ∑ S : Finset (Fin N), sectorVector u w S x := by
  simp only [productVector, sectorVector, Pi.add_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : ∀ k : Fin N, (if k ∈ S then u else w) (x k) = if k ∈ S then u (x k) else w (x k) := by
    intro k; split_ifs <;> rfl
  simp_rw [h]
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext k; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext k; simp) fun _ _ => rfl

/-- III.03.T02: each part is a joint eigenvector of the `N` projections: the projection acting on
the copy `k` keeps the part when `k` is in `S` and annihilates it otherwise. Hence the mean `F_N`
of the `N` projections has the value `|S|/N`, the frequency of the outcome, on it. -/
theorem actOnCopy_sectorVector (P : Matrix ι ι ℂ) (u w : ι → ℂ) (hu : P *ᵥ u = u)
    (hw : P *ᵥ w = 0) (k : Fin N) (S : Finset (Fin N)) :
    actOnCopy k P (sectorVector u w S) = if k ∈ S then sectorVector u w S else 0 := by
  rw [sectorVector, actOnCopy_productVector]
  by_cases hk : k ∈ S
  · simp only [hk, ite_true]
    rw [hu]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [Function.update_of_ne hj]
  · simp only [hk, ite_false]
    rw [hw]
    funext x
    simp only [productVector, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- III.03.T02: the parts are orthogonal, and the squared norm of the part on `S` is
`a^{|S|} b^{N−|S|}` when `⟨u,u⟩ = a`, `⟨w,w⟩ = b` and `⟨u,w⟩ = ⟨w,u⟩ = 0`. -/
theorem sectorVector_inner (u w : ι → ℂ) (a b : ℂ) (huu : ∑ y, conj (u y) * u y = a)
    (hww : ∑ y, conj (w y) * w y = b) (huw : ∑ y, conj (u y) * w y = 0)
    (hwu : ∑ y, conj (w y) * u y = 0) (S T : Finset (Fin N)) :
    ∑ x, conj (sectorVector u w S x) * sectorVector u w T x
      = if S = T then a ^ S.card * b ^ (N - S.card) else 0 := by
  rw [sectorVector, sectorVector, productVector_inner]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    have h : ∀ k : Fin N, ∑ y, conj ((if k ∈ S then u else w) y) * (if k ∈ S then u else w) y
        = if k ∈ S then a else b := by
      intro k; split_ifs
      · exact huu
      · exact hww
    simp_rw [h]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · congr 1; ext k; simp
    · have : (Finset.univ.filter fun k : Fin N => ¬ k ∈ S) = Sᶜ := by ext k; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
  · simp only [hST, ite_false]
    have hex : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext hcon)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hS : k ∈ S
    · have hT : k ∉ T := fun h => hk ⟨fun _ => h, fun _ => hS⟩
      simp only [hS, hT, ite_true, ite_false]; exact huw
    · have hT : k ∈ T := by
        by_contra h
        exact hk ⟨fun h' => absurd h' hS, fun h' => absurd h' h⟩
      simp only [hS, hT, ite_true, ite_false]; exact hwu

/-- III.03.T02: the squared norm of a combination of the parts with real coefficients is the sum
of the squared coefficients times the squared norms `p^{|S|} (1−p)^{N−|S|}` of the parts. -/
theorem sector_combination_norm_sq (u w : ι → ℂ) (p : ℝ) (huu : ∑ y, conj (u y) * u y = (p : ℂ))
    (hww : ∑ y, conj (w y) * w y = ((1 - p : ℝ) : ℂ)) (huw : ∑ y, conj (u y) * w y = 0)
    (hwu : ∑ y, conj (w y) * u y = 0) (A : Finset (Finset (Fin N))) (c : Finset (Fin N) → ℝ) :
    ∑ x, Complex.normSq (∑ S ∈ A, (c S : ℂ) * sectorVector u w S x)
      = ∑ S ∈ A, c S ^ 2 * (p ^ S.card * (1 - p) ^ (N - S.card)) := by
  have key : ∑ x, conj (∑ S ∈ A, (c S : ℂ) * sectorVector u w S x)
        * (∑ T ∈ A, (c T : ℂ) * sectorVector u w T x)
      = ((∑ S ∈ A, c S ^ 2 * (p ^ S.card * (1 - p) ^ (N - S.card)) : ℝ) : ℂ) := by
    have e1 : ∀ x, conj (∑ S ∈ A, (c S : ℂ) * sectorVector u w S x)
          * (∑ T ∈ A, (c T : ℂ) * sectorVector u w T x)
        = ∑ S ∈ A, ∑ T ∈ A, ((c S : ℂ) * c T)
            * (conj (sectorVector u w S x) * sectorVector u w T x) := by
      intro x
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sectorVector_inner u w (p : ℂ) ((1 - p : ℝ) : ℂ) huu hww huw hwu]
    rw [Finset.sum_eq_single_of_mem S hS]
    · simp only [ite_true]; push_cast; ring
    · intro T _ hTS
      simp [Ne.symm hTS]
  have h2 : ((∑ x, Complex.normSq (∑ S ∈ A, (c S : ℂ) * sectorVector u w S x) : ℝ) : ℂ)
      = ((∑ S ∈ A, c S ^ 2 * (p ^ S.card * (1 - p) ^ (N - S.card)) : ℝ) : ℂ) := by
    rw [← key]
    push_cast
    exact Finset.sum_congr rfl fun x _ => Complex.normSq_eq_conj_mul_self
  exact_mod_cast h2

/-- III.03.T02, the inner products of the two parts of a vector under a projection: for a
self-adjoint idempotent `P` and a unit vector `ψ`, with `u = Pψ`, `w = ψ − Pψ` and
`p = ⟨ψ, Pψ⟩`: `p` is real, equal to `‖Pψ‖²`, `0 ≤ p ≤ 1`, `⟨u,u⟩ = p`, `⟨w,w⟩ = 1 − p`,
`⟨u,w⟩ = ⟨w,u⟩ = 0`, `P u = u` and `P w = 0`. -/
theorem projection_parts (P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (ψ : ι → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    (star ψ ⬝ᵥ P *ᵥ ψ).re = ∑ y, Complex.normSq ((P *ᵥ ψ) y) ∧
      0 ≤ (star ψ ⬝ᵥ P *ᵥ ψ).re ∧ (star ψ ⬝ᵥ P *ᵥ ψ).re ≤ 1 ∧
      ∑ y, conj ((P *ᵥ ψ) y) * (P *ᵥ ψ) y = (((star ψ ⬝ᵥ P *ᵥ ψ).re : ℝ) : ℂ) ∧
      ∑ y, conj ((ψ - P *ᵥ ψ) y) * (ψ - P *ᵥ ψ) y = ((1 - (star ψ ⬝ᵥ P *ᵥ ψ).re : ℝ) : ℂ) ∧
      ∑ y, conj ((P *ᵥ ψ) y) * (ψ - P *ᵥ ψ) y = 0 ∧
      ∑ y, conj ((ψ - P *ᵥ ψ) y) * (P *ᵥ ψ) y = 0 ∧
      P *ᵥ (P *ᵥ ψ) = P *ᵥ ψ ∧ P *ᵥ (ψ - P *ᵥ ψ) = 0 := by
  set u : ι → ℂ := P *ᵥ ψ with hu
  have hdot : ∀ a b : ι → ℂ, ∑ y, conj (a y) * b y = star a ⬝ᵥ b := fun a b => rfl
  have hPu : P *ᵥ u = u := by rw [hu, Matrix.mulVec_mulVec, hPP]
  have hstar : star u = star ψ ᵥ* P := by rw [hu, Matrix.star_mulVec, hP]
  have huu : star u ⬝ᵥ u = star ψ ⬝ᵥ u := by
    rw [hstar, ← Matrix.dotProduct_mulVec, hPu]
  have hup : star u ⬝ᵥ ψ = star ψ ⬝ᵥ u := by
    rw [hstar, ← Matrix.dotProduct_mulVec]
  have hns : star u ⬝ᵥ u = ((∑ y, Complex.normSq (u y) : ℝ) : ℂ) := by
    rw [← hdot]; push_cast
    exact Finset.sum_congr rfl fun y _ => Complex.normSq_eq_conj_mul_self.symm
  have hre : (star ψ ⬝ᵥ u).re = ∑ y, Complex.normSq (u y) := by
    rw [← huu, hns, Complex.ofReal_re]
  have hpc : star ψ ⬝ᵥ u = (((star ψ ⬝ᵥ u).re : ℝ) : ℂ) := by
    rw [hre, ← hns, huu]
  have hww : star (ψ - u) ⬝ᵥ (ψ - u) = ((1 - (star ψ ⬝ᵥ u).re : ℝ) : ℂ) := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hψ, hup, huu]
    push_cast; rw [← hpc]; ring
  have hwns : star (ψ - u) ⬝ᵥ (ψ - u) = ((∑ y, Complex.normSq ((ψ - u) y) : ℝ) : ℂ) := by
    rw [← hdot]; push_cast
    exact Finset.sum_congr rfl fun y _ => Complex.normSq_eq_conj_mul_self.symm
  have h1p : 1 - (star ψ ⬝ᵥ u).re = ∑ y, Complex.normSq ((ψ - u) y) := by
    have := hww.symm.trans hwns
    exact_mod_cast this
  refine ⟨hre, ?_, ?_, ?_, ?_, ?_, ?_, hPu, ?_⟩
  · rw [hre]; exact Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  · have : 0 ≤ ∑ y, Complex.normSq ((ψ - u) y) :=
      Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
    linarith
  · rw [hdot, huu]; exact hpc
  · rw [hdot]; exact hww
  · rw [hdot, dotProduct_sub, hup, huu, sub_self]
  · rw [hdot, star_sub, sub_dotProduct, huu, sub_self]
  · rw [Matrix.mulVec_sub, hPu, sub_self]

/-- III.03.T02, the first statement, in the product vector: for `N > 0` copies of a unit vector
`ψ`, a self-adjoint projection `P`, `p = ⟨ψ, Pψ⟩ = ‖Pψ‖²` and `F_N` the mean of the `N`
projections, each acting on one copy, `‖(F_N − p) ψ^{⊗N}‖² = p (1 − p)/N`. -/
theorem frequency_deviation_norm (hN : 0 < N) (P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ x, Complex.normSq ((1 / (N : ℂ)) * ∑ k, actOnCopy k P (productVector fun _ : Fin N => ψ) x
        - (((star ψ ⬝ᵥ P *ᵥ ψ).re : ℝ) : ℂ) * productVector (fun _ : Fin N => ψ) x)
      = (star ψ ⬝ᵥ P *ᵥ ψ).re * (1 - (star ψ ⬝ᵥ P *ᵥ ψ).re) / N := by
  obtain ⟨-, -, -, huu, hww, huw, hwu, hPu, hPw⟩ := projection_parts P hP hPP ψ hψ
  set p : ℝ := (star ψ ⬝ᵥ P *ᵥ ψ).re with hp
  set u : ι → ℂ := P *ᵥ ψ with hu
  set w : ι → ℂ := ψ - P *ᵥ ψ with hw
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsplit : (fun _ : Fin N => ψ) = fun _ : Fin N => u + w := by
    funext _; rw [hw, hu]; abel
  have hΨ : productVector (fun _ : Fin N => ψ) = fun x => ∑ S : Finset (Fin N), sectorVector u w S x := by
    funext x; rw [hsplit]; exact productVector_eq_sum_sectors u w x
  have hact : ∀ k x, actOnCopy k P (productVector fun _ : Fin N => ψ) x
      = ∑ S : Finset (Fin N), if k ∈ S then sectorVector u w S x else 0 := by
    intro k x
    rw [hΨ]
    have : actOnCopy k P (fun x => ∑ S : Finset (Fin N), sectorVector u w S x) x
        = ∑ S : Finset (Fin N), actOnCopy k P (sectorVector u w S) x := by
      simp only [actOnCopy]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
    rw [this]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [actOnCopy_sectorVector P u w hPu hPw k S]
    split_ifs <;> rfl
  have hpoint : ∀ x, (1 / (N : ℂ)) * ∑ k, actOnCopy k P (productVector fun _ : Fin N => ψ) x
        - (p : ℂ) * productVector (fun _ : Fin N => ψ) x
      = ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))),
          (((S.card : ℝ) / N - p : ℝ) : ℂ) * sectorVector u w S x := by
    intro x
    simp_rw [hact]
    rw [Finset.sum_comm, hΨ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    field_simp
  simp_rw [hpoint]
  rw [sector_combination_norm_sq u w p huu hww huw hwu Finset.univ
    (fun S => (S.card : ℝ) / N - p)]
  rw [← AbstractPhysics.QuantumPhysics.QuantumMechanics.frequency_mean_square_div N hN p]
  have hpow := Finset.sum_powerset_apply_card (α := ℝ) (x := (Finset.univ : Finset (Fin N)))
    (fun m => ((m : ℝ) / N - p) ^ 2 * (p ^ m * (1 - p) ^ (N - m)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]; ring

/-- III.03.T02, the second statement, in the product vector: the squared norm of the part of
`ψ^{⊗N}` in which the frequency `|S|/N` of the outcome differs from `p` by more than `δ > 0` is at
most `p (1 − p)/(N δ²)`. -/
theorem wrong_frequency_part_norm (hN : 0 < N) (P : Matrix ι ι ℂ) (hP : Pᴴ = P)
    (hPP : P * P = P) (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∑ x, Complex.normSq (∑ S : Finset (Fin N) with
          δ < |(S.card : ℝ) / N - (star ψ ⬝ᵥ P *ᵥ ψ).re|,
          sectorVector (P *ᵥ ψ) (ψ - P *ᵥ ψ) S x)
      ≤ (star ψ ⬝ᵥ P *ᵥ ψ).re * (1 - (star ψ ⬝ᵥ P *ᵥ ψ).re) / (N * δ ^ 2) := by
  obtain ⟨-, hp0, hp1, huu, hww, huw, hwu, -, -⟩ := projection_parts P hP hPP ψ hψ
  set p : ℝ := (star ψ ⬝ᵥ P *ᵥ ψ).re with hp
  set u : ι → ℂ := P *ᵥ ψ with hu
  set w : ι → ℂ := ψ - P *ᵥ ψ with hw
  have h1 := sector_combination_norm_sq u w p huu hww huw hwu
    (Finset.univ.filter fun S : Finset (Fin N) => δ < |(S.card : ℝ) / N - p|) (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul, one_pow] at h1
  rw [h1, Finset.sum_filter]
  have hpow := Finset.sum_powerset_apply_card (α := ℝ) (x := (Finset.univ : Finset (Fin N)))
    (fun m => if δ < |(m : ℝ) / N - p| then p ^ m * (1 - p) ^ (N - m) else 0)
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hpow
  rw [hpow]
  refine le_of_eq_of_le ?_
    (AbstractPhysics.QuantumPhysics.QuantumMechanics.wrong_frequency_weight N hN p δ hp0 hp1 hδ)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [nsmul_eq_mul]; ring
  · simp

end RepeatedPreparation

/-! ## Chapter 4: total generators, common rotations, two two-component systems -/

section TotalGenerators

variable {R ι : Type*} [Ring R] [Algebra ℂ R]

omit [Algebra ℂ R] in
/-- III.04.C01, auxiliary: for two families whose members with different indices commute, the
commutator of the sums is the sum of the commutators of the members with equal index. -/
theorem commutator_of_sums (s : Finset ι) (A B : ι → R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i * B j = B j * A i) :
    (∑ i ∈ s, A i) * (∑ j ∈ s, B j) - (∑ j ∈ s, B j) * (∑ i ∈ s, A i)
      = ∑ i ∈ s, (A i * B i - B i * A i) := by
  classical
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => B j * A i),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi]
  intro j hj hji
  rw [h i hi j hj (Ne.symm hji), sub_self]

/-- III.04.C01: the total generators have the brackets of III.01.C03. For finitely many systems
with generators `J₁ i`, `J₂ i`, `J₃ i` that satisfy `[J₁, J₂] = i J₃` and cyclically in each system,
and such that generators of different systems commute, the sums `J_k = ∑ᵢ J_k i` satisfy the same
brackets. -/
theorem total_generators_brackets (s : Finset ι) (J₁ J₂ J₃ : ι → R)
    (h12 : ∀ i ∈ s, J₁ i * J₂ i - J₂ i * J₁ i = Complex.I • J₃ i)
    (h23 : ∀ i ∈ s, J₂ i * J₃ i - J₃ i * J₂ i = Complex.I • J₁ i)
    (h31 : ∀ i ∈ s, J₃ i * J₁ i - J₁ i * J₃ i = Complex.I • J₂ i)
    (c12 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → J₁ i * J₂ j = J₂ j * J₁ i)
    (c23 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → J₂ i * J₃ j = J₃ j * J₂ i)
    (c31 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → J₃ i * J₁ j = J₁ j * J₃ i) :
    (∑ i ∈ s, J₁ i) * (∑ i ∈ s, J₂ i) - (∑ i ∈ s, J₂ i) * (∑ i ∈ s, J₁ i)
        = Complex.I • ∑ i ∈ s, J₃ i ∧
      (∑ i ∈ s, J₂ i) * (∑ i ∈ s, J₃ i) - (∑ i ∈ s, J₃ i) * (∑ i ∈ s, J₂ i)
        = Complex.I • ∑ i ∈ s, J₁ i ∧
      (∑ i ∈ s, J₃ i) * (∑ i ∈ s, J₁ i) - (∑ i ∈ s, J₁ i) * (∑ i ∈ s, J₃ i)
        = Complex.I • ∑ i ∈ s, J₂ i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [commutator_of_sums s J₁ J₂ c12, Finset.smul_sum]
    exact Finset.sum_congr rfl h12
  · rw [commutator_of_sums s J₂ J₃ c23, Finset.smul_sum]
    exact Finset.sum_congr rfl h23
  · rw [commutator_of_sums s J₃ J₁ c31, Finset.smul_sum]
    exact Finset.sum_congr rfl h31

end TotalGenerators

section CommonRotation

variable {𝔸 ι : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- III.04.C01: a common rotation of the systems is the rotation generated by the total
generator. If the generators `G i` (for a rotation, `G i = u·J⁽ⁱ⁾`) of the different systems of a
list commute, then `e^{z ∑ᵢ G i}` is the product of the rotations `e^{z G i}` of the single
systems (for a rotation by the angle `θ`, `z = −iθ`). -/
theorem common_rotation_is_product (l : List ι) (G : ι → 𝔸)
    (h : l.Pairwise fun i j => Commute (G i) (G j)) (z : ℂ) :
    NormedSpace.exp (z • (l.map G).sum) = (l.map fun i => NormedSpace.exp (z • G i)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, smul_add,
      PhaseOne.CoverageQuantumFurther.exp_add_of_commute_complex, ih h.2]
    refine Commute.smul_left (Commute.smul_right ?_ z) z
    refine Commute.list_sum_right _ _ fun b hb => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h.1 i hi

/-- III.04.C01, two systems: for commuting generators `G₁`, `G₂` of the two systems,
`e^{z (G₁ + G₂)} = e^{z G₁} e^{z G₂}`. -/
theorem common_rotation_two_systems (G₁ G₂ : 𝔸) (h : Commute G₁ G₂) (z : ℂ) :
    NormedSpace.exp (z • (G₁ + G₂)) = NormedSpace.exp (z • G₁) * NormedSpace.exp (z • G₂) := by
  rw [smul_add]
  exact PhaseOne.CoverageQuantumFurther.exp_add_of_commute_complex ((h.smul_left z).smul_right z)

end CommonRotation

section TwoSpins

open Matrix

/-- III.04.C01, two two-component systems: both values `0` and `2` of the invariant
`C = ∑ₖ J_k²`, `J_k = (σ_k ⊗ 1 + 1 ⊗ σ_k)/2`, occur: there is a non-zero vector with `C v = 0` and
a non-zero vector with `C w = 2 w`. -/
theorem two_spin_values_occur :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
    let J : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k =>
      (1 / 2 : ℂ) • (kroneckerMap (· * ·) (σ k) 1 + kroneckerMap (· * ·) 1 (σ k))
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ k, J k * J k
    (∃ v : Fin 2 × Fin 2 → ℂ, v ≠ 0 ∧ C *ᵥ v = 0) ∧
      (∃ w : Fin 2 × Fin 2 → ℂ, w ≠ 0 ∧ C *ᵥ w = (2 : ℂ) • w) := by
  intro σ J C
  have hC : C = (3 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • ∑ k, kroneckerMap (· * ·) (σ k) (σ k) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [C, J, σ, Fin.sum_univ_three, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp <;> ring_nf
  constructor
  · refine ⟨fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h (0, 1)
      simp at this
    · rw [hC]
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [σ, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply] <;> ring_nf
  · refine ⟨fun p => if p = (0, 0) then 1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h (0, 0)
      simp at this
    · rw [hC]
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [σ, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Matrix.one_apply,
          Matrix.add_apply, Matrix.smul_apply]
      ring_nf

/-- III.04.C01, two two-component systems: the weight of the total label one in a state `ρ` of
trace one, the mean `Tr(ρ P₁)` of the projection `P₁ = C/2`, is
`3/4 + (1/4) ∑ₖ Tr(ρ σ_k ⊗ σ_k)`. -/
theorem two_spin_weight_in_state (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρ.trace = 1) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
    let J : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k =>
      (1 / 2 : ℂ) • (kroneckerMap (· * ·) (σ k) 1 + kroneckerMap (· * ·) 1 (σ k))
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ k, J k * J k
    (ρ * (((2 : ℂ) - 0)⁻¹ • (C - (0 : ℂ) • 1))).trace
      = 3 / 4 + (1 / 4 : ℂ) * ∑ k, (ρ * kroneckerMap (· * ·) (σ k) (σ k)).trace := by
  intro σ J C
  have h := PhaseOne.CoverageQuantum.two_spin_invariant.2
  simp only at h
  rw [show ((2 : ℂ) - 0)⁻¹ • (C - (0 : ℂ) • 1)
      = (3 / 4 : ℂ) • 1 + (1 / 4 : ℂ) • ∑ k, kroneckerMap (· * ·) (σ k) (σ k) from h]
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, hρ,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp

end TwoSpins

/-! ## Chapter 7a: the evolution of a diagonal generator on square-summable sequences -/

section DiagonalEvolution

open Filter Topology AbstractPhysics.QuantumPhysics.QuantumFieldTheory

open scoped ENNReal

variable {ι : Type*}

/-- Used for III.07.T01. The phase of the level `E` at the time `t`, with the action constant `ħ`: `e^{-iEt/ħ}`. -/
noncomputable def levelPhase (E ħ t : ℝ) : ℂ := Complex.exp (-(Complex.I * (((E / ħ : ℝ) : ℂ) * t)))

/-- III.07.T01, auxiliary: the phases have modulus one. -/
theorem levelPhase_norm (E ħ t : ℝ) : ‖levelPhase E ħ t‖ = 1 := by
  rw [levelPhase, show -(Complex.I * (((E / ħ : ℝ) : ℂ) * t)) = ((-(E / ħ * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- III.07.T01, auxiliary: multiplication by the phases keeps square-summable sequences. -/
theorem levelPhase_memℓp (E : ι → ℝ) (ħ t : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => levelPhase (E i) ħ t * c i) 2 := by
  have h := lp.memℓp c
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2] at h ⊢
  refine h.congr fun i => ?_
  rw [norm_mul, levelPhase_norm, one_mul]

/-- III.07.T01. The evolution `U(t)` of the diagonal generator with the levels `E i`, on square-summable
sequences: `U(t)` multiplies the component `i` by `e^{-i E_i t/ħ}`. -/
noncomputable def diagonalEvolution (E : ι → ℝ) (ħ t : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    lp (fun _ : ι => ℂ) 2 :=
  ⟨fun i => levelPhase (E i) ħ t * c i, levelPhase_memℓp E ħ t c⟩

/-- III.07.T01: `U(t)` multiplies each basis component by its phase, `U(t)|i⟩ = e^{-iE_i t/ħ}|i⟩`. -/
theorem diagonalEvolution_apply (E : ι → ℝ) (ħ t : ℝ) (c : lp (fun _ : ι => ℂ) 2) (i : ι) :
    diagonalEvolution E ħ t c i = Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t))) * c i :=
  rfl

/-- III.07.T01, the group law as a statement on `U(t)`: `U(t + s) = U(t) U(s)`. -/
theorem diagonalEvolution_add (E : ι → ℝ) (ħ t s : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    diagonalEvolution E ħ (t + s) c = diagonalEvolution E ħ t (diagonalEvolution E ħ s c) := by
  ext i
  change Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * ((t + s : ℝ) : ℂ)))) * c i
    = Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t)))
      * (Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * s))) * c i)
  have hexp : Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * ((t + s : ℝ) : ℂ))))
      = Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t)))
        * Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * s))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [hexp, mul_assoc]

/-- III.07.T01: `U(0)` is the identity. -/
theorem diagonalEvolution_zero (E : ι → ℝ) (ħ : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    diagonalEvolution E ħ 0 c = c := by
  ext i
  simp [diagonalEvolution_apply]

/-- III.07.T01: `U(t)` is linear (differences). -/
theorem diagonalEvolution_sub (E : ι → ℝ) (ħ t : ℝ) (c d : lp (fun _ : ι => ℂ) 2) :
    diagonalEvolution E ħ t (c - d) = diagonalEvolution E ħ t c - diagonalEvolution E ħ t d := by
  ext i
  simp only [diagonalEvolution_apply, lp.coeFn_sub, Pi.sub_apply]
  ring

/-- III.07.T01, the norm as a statement on `U(t)`: `U(t)` preserves `∑ |c_i|²`, the squared norm. -/
theorem diagonalEvolution_norm (E : ι → ℝ) (ħ t : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    ‖diagonalEvolution E ħ t c‖ = ‖c‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 2
  funext i
  rw [diagonalEvolution_apply, norm_mul]
  have := levelPhase_norm (E i) ħ t
  rw [levelPhase] at this
  rw [this, one_mul]

/-- III.07.T01, strong continuity as a statement on `U(t)`, at every time: for every
square-summable `c` the map `t ↦ U(t) c` is continuous in the norm. -/
theorem diagonalEvolution_continuous (E : ι → ℝ) (ħ : ℝ) (c : lp (fun _ : ι => ℂ) 2) :
    Continuous fun t : ℝ => diagonalEvolution E ħ t c := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hc : Summable fun i => ‖c i‖ ^ 2 := by
    have h := lp.memℓp c
    rw [memℓp_gen_iff h2] at h
    refine h.congr fun i => ?_
    norm_num
  have h0 := phase_strongly_continuous (fun i => E i / ħ) (fun i => c i) hc
  have hsq : ∀ h : ℝ, ‖diagonalEvolution E ħ h c - c‖ ^ 2
      = ∑' i, ‖(Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * h))) - 1) * c i‖ ^ 2 := by
    intro h
    have := lp.norm_rpow_eq_tsum h2 (diagonalEvolution E ħ h c - c)
    norm_num at this
    rw [this]
    refine tsum_congr fun i => ?_
    rw [diagonalEvolution_apply, sub_mul, one_mul]
  have hlim : Tendsto (fun h : ℝ => ‖diagonalEvolution E ħ h c - c‖) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => ‖diagonalEvolution E ħ h c - c‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hsq]; exact h0
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub continuous_const).tendsto t
    simpa using this
  have h4 := hlim.comp hshift
  refine h4.congr fun s => ?_
  simp only [Function.comp_def]
  have e : diagonalEvolution E ħ s c - diagonalEvolution E ħ t c
      = diagonalEvolution E ħ t (diagonalEvolution E ħ (s - t) c - c) := by
    rw [diagonalEvolution_sub, ← diagonalEvolution_add]
    congr 2; ring
  rw [e, diagonalEvolution_norm]

/-- III.07.T01: `U(t)` maps the domain of the generator into itself and commutes with the
generator there. -/
theorem diagonalEvolution_domain [DecidableEq ι] (E : ι → ℝ) (ħ t : ℝ) (c : (diag E).domain) :
    ∃ h : diagonalEvolution E ħ t c ∈ (diag E).domain,
      diag E ⟨diagonalEvolution E ħ t c, h⟩ = diagonalEvolution E ħ t (diag E c) := by
  have hmem : diagonalEvolution E ħ t c ∈ (diag E).domain := by
    change Memℓp (fun i => (E i : ℂ) * diagonalEvolution E ħ t (c : lp (fun _ : ι => ℂ) 2) i) 2
    have h := levelPhase_memℓp E ħ t (diag E c)
    refine (congrArg (Memℓp · 2) ?_).mp h
    funext i
    rw [diag_apply, diagonalEvolution_apply, levelPhase]; ring
  refine ⟨hmem, ?_⟩
  ext i
  rw [diag_apply, diagonalEvolution_apply, diagonalEvolution_apply, diag_apply]; ring

/-- III.07.T01, the equation at every time as a statement on `U(t)`, with the constant `ħ ≠ 0`:
for `c` in the domain of the diagonal generator `H`, the map `t ↦ U(t) c` is differentiable in the
norm at every time, with derivative `(-i/ħ) U(t) H c`; that is, `iħ ċ = H c(t)`. -/
theorem diagonalEvolution_hasDerivAt [DecidableEq ι] (E : ι → ℝ) (ħ : ℝ) (hħ : ħ ≠ 0)
    (c : (diag E).domain) (t : ℝ) :
    HasDerivAt (fun t : ℝ => diagonalEvolution E ħ t c)
      ((-Complex.I / (ħ : ℂ)) • diagonalEvolution E ħ t (diag E c)) t := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hdom : Memℓp (fun i => (E i : ℂ) * (c : lp (fun _ : ι => ℂ) 2) i) 2 := c.2
  have hc : Summable fun i => (E i / ħ) ^ 2 * ‖(c : lp (fun _ : ι => ℂ) 2) i‖ ^ 2 := by
    rw [memℓp_gen_iff h2] at hdom
    have h' : Summable fun i => (ħ ^ 2)⁻¹ * ‖(E i : ℂ) * (c : lp (fun _ : ι => ℂ) 2) i‖ ^ 2 := by
      refine Summable.mul_left _ (hdom.congr fun i => ?_)
      norm_num
    refine h'.congr fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  have h0 := phase_equation_every_time (fun i => E i / ħ)
    (fun i => (c : lp (fun _ : ι => ℂ) 2) i) hc t
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ h : ℝ, ‖h⁻¹ • (diagonalEvolution E ħ (t + h) c - diagonalEvolution E ħ t c)
        - (-Complex.I / (ħ : ℂ)) • diagonalEvolution E ħ t (diag E c)‖ ^ 2
      = ∑' i, ‖((Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * ((t : ℂ) + h))))
            - Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t)))) / h
          + Complex.I * ((E i / ħ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t))))
          * (c : lp (fun _ : ι => ℂ) 2) i‖ ^ 2 := by
    intro h
    have := lp.norm_rpow_eq_tsum h2 (h⁻¹ • (diagonalEvolution E ħ (t + h) c
      - diagonalEvolution E ħ t c) - (-Complex.I / (ħ : ℂ)) • diagonalEvolution E ħ t (diag E c))
    norm_num at this
    rw [this]
    refine tsum_congr fun i => ?_
    congr 2
    change (h⁻¹ : ℝ) • (Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * ((t + h : ℝ) : ℂ))))
          * (c : lp (fun _ : ι => ℂ) 2) i
        - Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t))) * (c : lp (fun _ : ι => ℂ) 2) i)
        - (-Complex.I / (ħ : ℂ)) • (Complex.exp (-(Complex.I * (((E i / ħ : ℝ) : ℂ) * t)))
          * ((E i : ℂ) * (c : lp (fun _ : ι => ℂ) 2) i)) = _
    rw [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have h1 : Tendsto (fun h : ℝ => ‖h⁻¹ • (diagonalEvolution E ħ (t + h) c
        - diagonalEvolution E ħ t c)
        - (-Complex.I / (ħ : ℂ)) • diagonalEvolution E ħ t (diag E c)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simp_rw [hsq]; exact h0
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3

end DiagonalEvolution

/-! ## Chapters 7a and 7b: the comparison of weights for real order; products of insertions -/

section WeightComparisonReal

/-- III.07.C01, the remark: the comparison `(1 + ∑ⱼ aⱼ)^s ≤ (n+1)^{s−1} (1 + ∑ⱼ aⱼ^s)` holds for
every real `s ≥ 1` and non-negative `aⱼ` (the convexity of `t ↦ t^s`). -/
theorem weight_comparison_real (n : ℕ) (s : ℝ) (hs : 1 ≤ s) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (1 + ∑ j, a j) ^ s ≤ ((n : ℝ) + 1) ^ (s - 1) * (1 + ∑ j, a j ^ s) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1)) (Fin.cons 1 a) (by intro i _; positivity)
    (by simp; field_simp) (by intro i _; refine Fin.cases ?_ ?_ i <;> simp [ha]) hs
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
    Real.one_rpow] at h
  have hsum : 0 ≤ 1 + ∑ j, a j := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ha j
    linarith
  rw [Real.mul_rpow (by positivity) hsum, Real.div_rpow zero_le_one hn.le, Real.one_rpow] at h
  have hpow : ((n : ℝ) + 1) ^ s = ((n : ℝ) + 1) ^ (s - 1) * ((n : ℝ) + 1) := by
    rw [Real.rpow_sub_one hn.ne']; field_simp
  have hp : 0 < ((n : ℝ) + 1) ^ (s - 1) := Real.rpow_pos_of_pos hn _
  have hps : 0 < ((n : ℝ) + 1) ^ s := Real.rpow_pos_of_pos hn _
  have h' := mul_le_mul_of_nonneg_left h hps.le
  have e1 : ((n : ℝ) + 1) ^ s * (1 / ((n : ℝ) + 1) ^ s * (1 + ∑ j, a j) ^ s)
      = (1 + ∑ j, a j) ^ s := by field_simp
  have e2 : ((n : ℝ) + 1) ^ s * (1 / ((n : ℝ) + 1) * (1 + ∑ j, a j ^ s))
      = ((n : ℝ) + 1) ^ (s - 1) * (1 + ∑ j, a j ^ s) := by
    rw [hpow]; field_simp
  rw [e1, e2] at h'
  exact h'

end WeightComparisonReal

section ProductsOfInsertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- III.10.C01, an insertion at a time: if `B` maps the vectors with at most `k` particles into
those with at most `k + 1` with `‖B ξ‖ ≤ √(k+1) c ‖ξ‖`, and `U`, `U'` keep each of these subspaces
and the norm (the evolution keeps the number of particles), then `U' B U` has the same two
properties. -/
theorem insertion_at_time_bound (F : ℕ → Submodule ℂ E) (B U U' : E → E) (c : ℝ)
    (hB : ∀ k, ∀ ξ ∈ F k, B ξ ∈ F (k + 1) ∧ ‖B ξ‖ ≤ Real.sqrt (k + 1) * c * ‖ξ‖)
    (hU : ∀ k, ∀ ξ ∈ F k, U ξ ∈ F k ∧ ‖U ξ‖ = ‖ξ‖)
    (hU' : ∀ k, ∀ ξ ∈ F k, U' ξ ∈ F k ∧ ‖U' ξ‖ = ‖ξ‖) :
    ∀ k, ∀ ξ ∈ F k, U' (B (U ξ)) ∈ F (k + 1) ∧ ‖U' (B (U ξ))‖ ≤ Real.sqrt (k + 1) * c * ‖ξ‖ := by
  intro k ξ hξ
  obtain ⟨h1, h2⟩ := hU k ξ hξ
  obtain ⟨h3, h4⟩ := hB k (U ξ) h1
  obtain ⟨h5, h6⟩ := hU' (k + 1) (B (U ξ)) h3
  exact ⟨h5, by rw [h6, ← h2]; exact h4⟩

/-- III.10.C01, the bound on a product of insertions: let `F k` be the vectors with at most `k`
particles, and let each insertion `B_j` (with its constant `c_j = ‖f_j‖ ≥ 0`) map `F k` into
`F (k+1)` with `‖B_j ξ‖ ≤ √(k+1) c_j ‖ξ‖`, as the smeared operators `a(f_j)`, `a†(f_j)` at a time
do. Then for a vector `ψ` with at most `N` particles and `m` insertions,
`‖B₁ ⋯ B_m ψ‖ ≤ √((N+m)!/N!) ∏ⱼ c_j ‖ψ‖`, and the product has at most `N + m` particles. -/
theorem insertions_product_bound (F : ℕ → Submodule ℂ E) (l : List ((E → E) × ℝ))
    (hl : ∀ b ∈ l, 0 ≤ b.2 ∧ ∀ k, ∀ ξ ∈ F k, b.1 ξ ∈ F (k + 1)
      ∧ ‖b.1 ξ‖ ≤ Real.sqrt (k + 1) * b.2 * ‖ξ‖)
    (N : ℕ) (ψ : E) (hψ : ψ ∈ F N) :
    l.foldr (fun b ξ => b.1 ξ) ψ ∈ F (N + l.length) ∧
      ‖l.foldr (fun b ξ => b.1 ξ) ψ‖
        ≤ Real.sqrt (((N + l.length).factorial : ℝ) / N.factorial) * (l.map Prod.snd).prod * ‖ψ‖ := by
  induction l with
  | nil =>
    refine ⟨by simpa using hψ, ?_⟩
    have hN : ((N.factorial : ℝ)) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    simp [div_self hN]
  | cons b l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')
    obtain ⟨hb0, hb⟩ := hl b List.mem_cons_self
    obtain ⟨h1, h2⟩ := hb (N + l.length) _ ih1
    refine ⟨by simpa [List.length_cons, add_assoc] using h1, ?_⟩
    simp only [List.foldr_cons, List.length_cons, List.map_cons, List.prod_cons]
    have hfact : (((N + (l.length + 1)).factorial : ℝ)) / N.factorial
        = ((N + l.length : ℕ) + 1 : ℝ) * (((N + l.length).factorial : ℝ) / N.factorial) := by
      rw [show N + (l.length + 1) = (N + l.length) + 1 by ring, Nat.factorial_succ]
      push_cast; ring
    rw [hfact, Real.sqrt_mul (by positivity)]
    have hs0 : 0 ≤ Real.sqrt ((N + l.length : ℕ) + 1 : ℝ) := Real.sqrt_nonneg _
    calc ‖b.1 (List.foldr (fun b ξ => b.1 ξ) ψ l)‖
        ≤ Real.sqrt ((N + l.length : ℕ) + 1) * b.2 * ‖List.foldr (fun b ξ => b.1 ξ) ψ l‖ := h2
      _ ≤ Real.sqrt ((N + l.length : ℕ) + 1) * b.2
            * (Real.sqrt (((N + l.length).factorial : ℝ) / N.factorial)
              * (l.map Prod.snd).prod * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left ih2 (mul_nonneg hs0 hb0)
      _ = _ := by ring

end ProductsOfInsertions

section MixtureCorrelation

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- III.10.C01, the passage from vectors to mixtures: if `‖A ψ‖ ≤ M ‖ψ‖` for every vector `ψ` of
a set (the vectors with at most `N` particles), the correlation `∑ₖ wₖ ⟨ψₖ, A ψₖ⟩` in a mixture of
unit vectors `ψₖ` of the set, with weights `wₖ ≥ 0` of sum one, is bounded by `M`. -/
theorem mixture_correlation_bound {κ : Type*} (s : Finset κ) (w : κ → ℝ) (ψ : κ → E) (A : E → E)
    (M : ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (hψ : ∀ k ∈ s, ‖ψ k‖ = 1)
    (hA : ∀ k ∈ s, ‖A (ψ k)‖ ≤ M * ‖ψ k‖) :
    ‖∑ k ∈ s, (w k : ℂ) * ⟪ψ k, A (ψ k)⟫_ℂ‖ ≤ M := by
  calc ‖∑ k ∈ s, (w k : ℂ) * ⟪ψ k, A (ψ k)⟫_ℂ‖
      ≤ ∑ k ∈ s, ‖(w k : ℂ) * ⟪ψ k, A (ψ k)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, w k * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k hk)]
        refine mul_le_mul_of_nonneg_left ?_ (hw k hk)
        calc ‖⟪ψ k, A (ψ k)⟫_ℂ‖ ≤ ‖ψ k‖ * ‖A (ψ k)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (M * 1) := by
              rw [hψ k hk]
              have := hA k hk
              rw [hψ k hk] at this
              simpa using this
          _ = M := by ring
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

end MixtureCorrelation

/-! ## Chapter 7b: the bound of a smeared lowering operator in the continuum -/

section SmearedLowering

open MeasureTheory ComplexConjugate

open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- III.10.C01, the continuum: for a measurable `f` on the space `X` of one point and a
measurable `ψ` on `X × Y` (a function of `n` points, with `Y` the space of the other `n − 1`),
the function `y ↦ ∫ conj f(x) ψ(x, y) dx` has squared norm at most `‖f‖² ‖ψ‖²`. The smeared
lowering operator on the sector of `n` particles is `√n` times this map, whence
`‖a(f) ψ‖ ≤ √n ‖f‖ ‖ψ‖`. -/
theorem smeared_lowering_bound (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℂ) (ψ : X × Y → ℂ) (hf : Measurable f) (hψ : Measurable ψ) :
    ∫⁻ y, ‖∫ x, conj (f x) * ψ (x, y) ∂μ‖ₑ ^ 2 ∂ν
      ≤ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod ν) := by
  have hpoint : ∀ y, ‖∫ x, conj (f x) * ψ (x, y) ∂μ‖ₑ ^ 2
      ≤ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖ψ (x, y)‖ₑ ^ 2 ∂μ := by
    intro y
    have h1 : ‖∫ x, conj (f x) * ψ (x, y) ∂μ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ * ‖ψ (x, y)‖ₑ ∂μ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun x => ?_
      rw [eNorm_mul, RCLike.eNorm_conj]
    have hm1 : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.eNorm.aemeasurable
    have hm2 : AEMeasurable (fun x => ‖ψ (x, y)‖ₑ) μ :=
      (hψ.comp measurable_prodMk_right).eNorm.aemeasurable
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hm1 hm2
    have h3 : (∫⁻ x, ‖f x‖ₑ * ‖ψ (x, y)‖ₑ ∂μ) ^ 2
        ≤ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖ψ (x, y)‖ₑ ^ 2 ∂μ := by
      have h4 := pow_le_pow_left₀ zero_le h2 2
      simp only [Pi.mul_apply] at h4
      refine h4.trans (le_of_eq ?_)
      rw [mul_pow]
      congr 1
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    exact (pow_le_pow_left₀ zero_le h1 2).trans h3
  calc ∫⁻ y, ‖∫ x, conj (f x) * ψ (x, y) ∂μ‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ y, (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖ψ (x, y)‖ₑ ^ 2 ∂μ ∂ν := lintegral_mono hpoint
    _ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ y, ∫⁻ x, ‖ψ (x, y)‖ₑ ^ 2 ∂μ ∂ν := by
        rw [lintegral_const_mul]
        exact (hψ.eNorm.pow_const 2).lintegral_prod_left'
    _ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod ν) := by
        rw [lintegral_prod_symm _ (hψ.eNorm.pow_const 2).aemeasurable]

end SmearedLowering

/-! ## Elementary numerical clauses -/

section Numbers

/-- III.04.T05, the comparison of numbers: the value `14/5` lies strictly below the bound
`2√2`. -/
theorem fourteen_fifths_lt_two_sqrt_two : (14 / 5 : ℝ) < 2 * Real.sqrt 2 := by
  have h : (7 / 5 : ℝ) < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith

/-- III.10.T04: with the reading `S(r) = γ + L r` and `r = 1` at distance zero, the three ratios
`S(r)/S(1)` do not depend on the strength: equal strengths `L = γ = g > 0` give `(1 + r)/2`, a
contact term alone (`γ = 0`, `L = g > 0`) gives `r`, a collective term alone (`L = 0`,
`γ = g > 0`) gives one. -/
theorem three_ratios_any_strength (g r : ℝ) (hg : 0 < g) :
    (g + g * r) / (g + g * 1) = (1 + r) / 2 ∧ (0 + g * r) / (0 + g * 1) = r ∧
      (g + 0 * r) / (g + 0 * 1) = 1 := by
  have hg' : g ≠ 0 := hg.ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- III.10.T04: the overlap ratio `r = e^{-ℓ²/2σ²}` is `e^{-2}` at the distance `ℓ = 2σ`, and one
at distance zero. -/
theorem overlap_ratio_at_two_sigma (σ : ℝ) (hσ : σ ≠ 0) :
    Real.exp (-(2 * σ) ^ 2 / (2 * σ ^ 2)) = Real.exp (-2) ∧
      Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2)) = 1 := by
  constructor
  · congr 1; field_simp
  · simp

/-- III.10.T04, the three values at `ℓ = 2σ` for every positive strength `g`: with
`S(ℓ) = γ + L e^{-ℓ²/2σ²}`, the ratio `S(2σ)/S(0)` is `(1 + e^{-2})/2` for `L = γ = g`, `e^{-2}` for
a contact term alone, and one for a collective term alone. -/
theorem three_ratios_at_two_sigma (g σ : ℝ) (hg : 0 < g) (hσ : σ ≠ 0) :
    (g + g * Real.exp (-(2 * σ) ^ 2 / (2 * σ ^ 2))) / (g + g * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2)))
        = (1 + Real.exp (-2)) / 2 ∧
      (0 + g * Real.exp (-(2 * σ) ^ 2 / (2 * σ ^ 2))) /
          (0 + g * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2))) = Real.exp (-2) ∧
      (g + 0 * Real.exp (-(2 * σ) ^ 2 / (2 * σ ^ 2))) /
          (g + 0 * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2))) = 1 := by
  obtain ⟨h1, h2⟩ := overlap_ratio_at_two_sigma σ hσ
  rw [h1, h2]
  exact three_ratios_any_strength g (Real.exp (-2)) hg

/-- III.08.T04: weights below one with a finite sum are bounded by one number below
one (they tend to zero, so all but finitely many lie below one half). -/
theorem summable_weights_bounded_below_one {ι : Type*} (r : ι → ℝ)
    (h1 : ∀ a, r a < 1) (hs : Summable r) : ∃ c : ℝ, c < 1 ∧ ∀ a, r a ≤ c := by
  have ht := hs.tendsto_cofinite_zero
  have hev : ∀ᶠ a in Filter.cofinite, r a < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hfin : {a | ¬ r a < 1 / 2}.Finite := hev
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨b, hb, hmax⟩ := hfin.toFinset.exists_max_image r hne
    refine ⟨max (1 / 2) (r b), max_lt (by norm_num) (h1 b), fun a => ?_⟩
    by_cases ha : r a < 1 / 2
    · exact le_max_of_le_left ha.le
    · exact le_max_of_le_right (hmax a (hfin.mem_toFinset.mpr ha))
  · refine ⟨1 / 2, by norm_num, fun a => ?_⟩
    by_contra hcon
    exact hne ⟨a, hfin.mem_toFinset.mpr (fun h => hcon h.le)⟩

/-- III.08.T04, the statement for infinitely many modes as worded: for `β > 0` and modes with
positive spacings `ε_j`, the product `∏_j (1 - e^{-β ε_j})⁻¹` converges when the one-particle sum
`∑_j e^{-β ε_j}` is finite. -/
theorem free_modes_product_of_one_particle_sum {ι : Type*} (ε : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hε : ∀ j, 0 < ε j) (hs : Summable fun j => Real.exp (-β * ε j)) :
    Multipliable fun j => (1 - Real.exp (-β * ε j))⁻¹ := by
  have h0 : ∀ j, 0 ≤ Real.exp (-β * ε j) := fun j => (Real.exp_pos _).le
  have h1 : ∀ j, Real.exp (-β * ε j) < 1 := fun j => by
    have h := Real.exp_lt_exp.mpr (show -β * ε j < 0 by nlinarith [hε j])
    simpa using h
  obtain ⟨c, hc, hle⟩ := summable_weights_bounded_below_one _ h1 hs
  exact AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.infinite_modes_multipliable
    _ c hc h0 hle hs

end Numbers

section FreeParticleWeights

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- III.08.P01: for `β ≠ 0`, `κ ≠ 0`, `s > 0` the level sets of the weight
`k ↦ e^{-β(ε + κ|k|^{2s})}` are level sets of `ε + κ|k|^{2s}` (or empty), hence null. -/
theorem boltzmann_dispersion_level_set_null (μ : Measure E) [μ.IsAddHaarMeasure] (β ε κ s : ℝ)
    (hβ : β ≠ 0) (hκ : κ ≠ 0) (hs : 0 < s) (c : ℝ) :
    μ {k : E | Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) = c} = 0 := by
  refine measure_mono_null (fun k hk => ?_)
    (PhaseOne.CoverageQuantumFurther.dispersion_level_set_null μ ε κ s hκ hs (-(Real.log c) / β))
  simp only [Set.mem_ofPred_eq] at hk ⊢
  rw [← hk, Real.log_exp]
  field_simp

/-- III.08.P01: for `β ≠ 0`, `κ ≠ 0`, `s > 0`, multiplication by `e^{-β(ε + κ|k|^{2s})}` on the
whole of space (the operator `e^{-β h₀}` in the variable of the Fourier transform) has no
eigenfunction other than nought; in particular it has no eigenvalue, as a positive operator with a
trace would. -/
theorem boltzmann_dispersion_no_eigenfunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (β ε κ s : ℝ) (hβ : β ≠ 0) (hκ : κ ≠ 0) (hs : 0 < s) (f : E → ℂ) (c : ℂ)
    (h : ∀ᵐ k ∂μ, ((Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s))) : ℝ) : ℂ) * f k = c * f k) :
    ∀ᵐ k ∂μ, f k = 0 :=
  AbstractPhysics.Unification.FurtherStatements.multiplication_no_eigenfunction_of_null_levels
    μ (fun k => Real.exp (-β * (ε + κ * ‖k‖ ^ (2 * s)))) f c
    (fun t => boltzmann_dispersion_level_set_null μ β ε κ s hβ hκ hs t) h

end FreeParticleWeights

/-! ## Chapter 8: the two covariances in the eigenbasis of the state -/

section TwoCovariances

open Matrix AbstractPhysics.AbstractStructure.Statistics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.08.T03, the expansion in the eigenbasis of the state: for a state with positive
eigenvalues `p a`, written in its eigenbasis (`ρ^u = diag(p^u)`), and a self-adjoint `A`,
`Tr(ρ^{1−u} A ρ^u A) = ∑_{ab} |A_ab|² p_a e^{u (ln p_b − ln p_a)}`, and
`Tr(ρ A²) = ∑_{ab} |A_ab|² p_a`. -/
theorem covariance_expansion (p : n → ℝ) (hp : ∀ a, 0 < p a) (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (u : ℝ) :
    (Matrix.diagonal (fun a => ((p a ^ (1 - u) : ℝ) : ℂ)) * A
        * Matrix.diagonal (fun a => ((p a ^ u : ℝ) : ℂ)) * A).trace
      = ((∑ a, ∑ b, Complex.normSq (A a b)
          * (p a * Real.exp (u * (Real.log (p b) - Real.log (p a)))) : ℝ) : ℂ) ∧
    (Matrix.diagonal (fun a => (p a : ℂ)) * A * A).trace
      = ((∑ a, ∑ b, Complex.normSq (A a b) * p a : ℝ) : ℂ) := by
  have hconj : ∀ a b, A a b * A b a = ((Complex.normSq (A a b) : ℝ) : ℂ) := by
    intro a b
    rw [← hA.apply b a, RCLike.star_def, Complex.mul_conj]
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hpow : p a ^ (1 - u) * p b ^ u
        = p a * Real.exp (u * (Real.log (p b) - Real.log (p a))) := by
      rw [Real.rpow_def_of_pos (hp a), Real.rpow_def_of_pos (hp b)]
      calc Real.exp (Real.log (p a) * (1 - u)) * Real.exp (Real.log (p b) * u)
          = Real.exp (Real.log (p a) + u * (Real.log (p b) - Real.log (p a))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = p a * Real.exp (u * (Real.log (p b) - Real.log (p a))) := by
            rw [Real.exp_add, Real.exp_log (hp a)]
    calc ((p a ^ (1 - u) : ℝ) : ℂ) * A a b * ((p b ^ u : ℝ) : ℂ) * A b a
        = ((p a ^ (1 - u) * p b ^ u : ℝ) : ℂ) * (A a b * A b a) := by push_cast; ring
      _ = _ := by rw [hpow, hconj]; push_cast; ring
  · simp only [Matrix.trace, Matrix.diag_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hconj]; ring

/-- III.08.T03, auxiliary: the integral of the interpolation between two positive eigenvalues is
non-negative and at most their arithmetic mean. -/
theorem interpolation_integral_bounds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ ∫ u in (0 : ℝ)..1, a * Real.exp (u * (Real.log b - Real.log a)) ∧
      ∫ u in (0 : ℝ)..1, a * Real.exp (u * (Real.log b - Real.log a)) ≤ (a + b) / 2 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      mul_nonneg ha.le (Real.exp_pos _).le
  · rcases lt_trichotomy a b with h | h | h
    · rw [integral_interpolation a b ha hb h.ne]
      exact logMean_le_arith a b ha h
    · subst h
      exact le_of_eq_of_le (PhaseOne.CoverageQuantum.interpolation_equal_levels a).1
        (PhaseOne.CoverageQuantum.interpolation_equal_levels a).2
    · rw [integral_interpolation a b ha hb h.ne']
      have h2 := logMean_le_arith b a hb h
      have e : (b - a) / (Real.log b - Real.log a) = (a - b) / (Real.log a - Real.log b) := by
        rw [← neg_sub a b, ← neg_sub (Real.log a) (Real.log b), neg_div_neg_eq]
      rw [e]; linarith

/-- III.08.T03, the two covariances, for a state in its eigenbasis: with positive eigenvalues
`p a`, `ρ^u = diag(p^u)` and a self-adjoint `A`,
`0 ≤ ∫₀¹ Tr(ρ^{1−u} A ρ^u A) du ≤ Tr(ρ A²)`. -/
theorem two_covariances_inequality (p : n → ℝ) (hp : ∀ a, 0 < p a) (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    0 ≤ ∫ u in (0 : ℝ)..1, ((Matrix.diagonal (fun a => ((p a ^ (1 - u) : ℝ) : ℂ)) * A
          * Matrix.diagonal (fun a => ((p a ^ u : ℝ) : ℂ)) * A).trace).re ∧
      ∫ u in (0 : ℝ)..1, ((Matrix.diagonal (fun a => ((p a ^ (1 - u) : ℝ) : ℂ)) * A
          * Matrix.diagonal (fun a => ((p a ^ u : ℝ) : ℂ)) * A).trace).re
        ≤ ((Matrix.diagonal (fun a => (p a : ℂ)) * A * A).trace).re := by
  have hexp : ∀ u : ℝ, ((Matrix.diagonal (fun a => ((p a ^ (1 - u) : ℝ) : ℂ)) * A
          * Matrix.diagonal (fun a => ((p a ^ u : ℝ) : ℂ)) * A).trace).re
      = ∑ a, ∑ b, Complex.normSq (A a b)
          * (p a * Real.exp (u * (Real.log (p b) - Real.log (p a)))) := by
    intro u
    rw [(covariance_expansion p hp A hA u).1, Complex.ofReal_re]
  have hright : ((Matrix.diagonal (fun a => (p a : ℂ)) * A * A).trace).re
      = ∑ a, ∑ b, Complex.normSq (A a b) * p a := by
    rw [(covariance_expansion p hp A hA 0).2, Complex.ofReal_re]
  simp_rw [hexp]
  have hint : ∀ a b, IntervalIntegrable (fun u : ℝ => Complex.normSq (A a b)
      * (p a * Real.exp (u * (Real.log (p b) - Real.log (p a))))) MeasureTheory.volume 0 1 :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) 0 1
  have hI : ∫ u in (0 : ℝ)..1, ∑ a, ∑ b, Complex.normSq (A a b)
        * (p a * Real.exp (u * (Real.log (p b) - Real.log (p a))))
      = ∑ a, ∑ b, Complex.normSq (A a b)
        * ∫ u in (0 : ℝ)..1, p a * Real.exp (u * (Real.log (p b) - Real.log (p a))) := by
    have hint2 : ∀ a, IntervalIntegrable (fun u : ℝ => ∑ b, Complex.normSq (A a b)
        * (p a * Real.exp (u * (Real.log (p b) - Real.log (p a))))) MeasureTheory.volume 0 1 :=
      fun a => Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_finsetSum fun a _ => hint2 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ => hint a b]
    exact Finset.sum_congr rfl fun b _ => intervalIntegral.integral_const_mul _ _
  rw [hI, hright]
  constructor
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (Complex.normSq_nonneg _) (interpolation_integral_bounds _ _ (hp a) (hp b)).1
  · have hsym : ∑ a, ∑ b, Complex.normSq (A a b) * p a
        = ∑ a, ∑ b, Complex.normSq (A a b) * ((p a + p b) / 2) := by
      have hswap : ∑ a, ∑ b, Complex.normSq (A a b) * p b
          = ∑ a, ∑ b, Complex.normSq (A a b) * p a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h := hA.apply a b
        rw [← h, RCLike.star_def, Complex.normSq_conj]
      have : ∑ a, ∑ b, Complex.normSq (A a b) * ((p a + p b) / 2)
          = (∑ a, ∑ b, Complex.normSq (A a b) * p a
            + ∑ a, ∑ b, Complex.normSq (A a b) * p b) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, hswap]; ring
    rw [hsym]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (interpolation_integral_bounds _ _ (hp a) (hp b)).2
        (Complex.normSq_nonneg _)

end TwoCovariances

/-! ## Chapter 9: the exchange of two parts -/

section Exchange

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics PhaseOne.CoverageQuantum
  PhaseOne.CoverageQuantumFurther

open scoped Kronecker

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Used for III.09.X02. The exchange of the two parts of a pair of equal systems, as a matrix: it carries the basis
vector `(k, l)` to `(l, k)`. -/
def exchangeMatrix (m : Type*) [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  fun x y => if x = y.swap then 1 else 0

/-- III.09.X02, the action of the exchange on operators of the pair: conjugation by the exchange
permutes the two labels of rows and of columns. -/
theorem exchange_conj_apply (A : Matrix (m × m) (m × m) ℂ) :
    exchangeMatrix m * A * (exchangeMatrix m)ᴴ = A.submatrix Prod.swap Prod.swap := by
  ext x y
  simp only [Matrix.mul_apply, exchangeMatrix, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single y.swap]
  · rw [Finset.sum_eq_single x.swap]
    · simp
    · intro z _ hz
      have : x ≠ z.swap := fun h => hz (by rw [h, Prod.swap_swap])
      simp [this]
    · simp
  · intro z _ hz
    have : ¬ y = z.swap := fun h => hz (by rw [h, Prod.swap_swap])
    simp [this]
  · simp

/-- III.09.X02: the exchange is unitary and, applied twice, is the identity. -/
theorem exchange_unitary_involution :
    exchangeMatrix m * (exchangeMatrix m)ᴴ = 1 ∧ exchangeMatrix m * exchangeMatrix m = 1 := by
  have h1 : exchangeMatrix m * (exchangeMatrix m)ᴴ = 1 := by
    have h := exchange_conj_apply (m := m) 1
    rw [Matrix.mul_one] at h
    rw [h]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · have : ¬ x.swap = y.swap := fun h => hxy (Prod.swap_injective h)
      simp [hxy, this]
  have h2 : (exchangeMatrix m)ᴴ = exchangeMatrix m := by
    ext x y
    simp only [Matrix.conjTranspose_apply, exchangeMatrix]
    by_cases h : y = x.swap
    · subst h
      simp
    · have : ¬ x = y.swap := fun h' => h (by rw [h', Prod.swap_swap])
      simp [h, this]
  exact ⟨h1, by rw [h2] at h1; exact h1⟩

/-- III.09.X02, the action of the exchange on joint states: a product `A ⊗ B` goes to `B ⊗ A`. -/
theorem exchange_product (A B : Matrix m m ℂ) :
    exchangeMatrix m * (A ⊗ₖ B) * (exchangeMatrix m)ᴴ = B ⊗ₖ A := by
  rw [exchange_conj_apply]
  ext x y
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- III.09.X02: the entropy of a pure state `|ψ⟩⟨ψ|`, `ψ` a unit vector, is zero. -/
theorem pure_state_entropy_zero (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    entropy (vecMulVec ψ (star ψ)) = 0 := by
  set ρ : Matrix m m ℂ := vecMulVec ψ (star ψ) with hρ
  have hH : ρ.IsHermitian := by
    ext i j
    simp [hρ, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  have hI : ρ * ρ = ρ := by
    rw [hρ, Matrix.vecMulVec_mul_vecMulVec, hψ, one_smul]
  obtain ⟨v1, v2, -, sD⟩ := hermitian_spectral_form ρ hH
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  have hDD : Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))
      = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    rw [← sD]
    calc Vᴴ * ρ * V * (Vᴴ * ρ * V) = Vᴴ * ρ * (V * Vᴴ) * ρ * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (ρ * ρ) * V := by rw [v2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * ρ * V := by rw [hI]
  rw [entropy_eigenvalues ρ hH]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := congrFun (congrFun hDD k) k
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hk
  have hk' : hH.eigenvalues k * hH.eigenvalues k = hH.eigenvalues k := by exact_mod_cast hk
  have : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    have h0 : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases this with h | h <;> simp [h]

/-- III.09.X02: the entropy of the equilibrium state `γ = e^{-βH}/Z` is
`β Tr(Hγ) + ln Z`, with `Z = ∑ e^{-β E}` over the eigenvalues of `H`. -/
theorem gibbs_entropy_value [Nonempty m] (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    entropy (gibbs β H) = β * (H * gibbs β H).trace.re
      + Real.log (∑ s, Real.exp (-β * hH.eigenvalues s)) := by
  obtain ⟨v1, v2, sH, -⟩ := hermitian_spectral_form H hH
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  set E := hH.eigenvalues with hE
  have Zp : 0 < ∑ s, Real.exp (-β * E s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have g1 : ∑ r, gw β E r = 1 := by
    simp only [gw]; rw [← Finset.sum_div, div_self Zp.ne']
  have hg : gibbs β H = V * Matrix.diagonal (fun r => (gw β E r : ℂ)) * Vᴴ := gibbs_spectral β H hH
  have hS : entropy (gibbs β H) = ∑ r, Real.negMulLog (gw β E r) := by
    rw [hg, entropy_unitary V _ v2, entropy_diagonal]
  have hT : (H * gibbs β H).trace.re = ∑ r, E r * gw β E r := by
    have e : H * gibbs β H = V * Matrix.diagonal (fun r => ((E r * gw β E r : ℝ) : ℂ)) * Vᴴ := by
      rw [hg]
      conv_lhs => rw [sH]
      calc V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ * (V * Matrix.diagonal (fun r => (gw β E r : ℂ)) * Vᴴ)
          = V * (Matrix.diagonal (fun k => (E k : ℂ)) * (Vᴴ * V) * Matrix.diagonal (fun r => (gw β E r : ℂ))) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun r => ((E r * gw β E r : ℝ) : ℂ)) * Vᴴ := by
            rw [v1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 3; ext r; push_cast; rfl
    rw [e, Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  rw [hS, hT, Finset.mul_sum]
  have hlog : ∀ r, Real.log (gw β E r) = -β * E r - Real.log (∑ s, Real.exp (-β * E s)) := by
    intro r
    rw [gw, Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_exp]
  calc ∑ r, Real.negMulLog (gw β E r)
      = ∑ r, (β * (E r * gw β E r) + gw β E r * Real.log (∑ s, Real.exp (-β * E s))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Real.negMulLog, hlog r]; ring
    _ = ∑ r, β * (E r * gw β E r) + Real.log (∑ s, Real.exp (-β * E s)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, g1, one_mul]

/-- III.09.X02: the mean energy of a pure state `|ψ⟩⟨ψ|` is `∑ᵢ |cᵢ|² Eᵢ`, with `cᵢ` the components
of `ψ` in the eigenbasis of the energy and `Eᵢ` its eigenvalues; the squared moduli `|cᵢ|²` add to
one for a unit vector. -/
theorem pure_state_energy (H : Matrix m m ℂ) (hH : H.IsHermitian) (ψ : m → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    (H * vecMulVec ψ (star ψ)).trace.re
        = ∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i) * hH.eigenvalues i ∧
      ∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i) = 1 := by
  obtain ⟨v1, v2, sH, -⟩ := hermitian_spectral_form H hH
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  set E := hH.eigenvalues with hE
  set c : m → ℂ := Vᴴ *ᵥ ψ with hc
  have hconj : Vᴴ * vecMulVec ψ (star ψ) * V = vecMulVec c (star c) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hc, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
  have hdiag : ∀ i, (vecMulVec c (star c)) i i = ((Complex.normSq (c i) : ℝ) : ℂ) := by
    intro i
    rw [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj]
  constructor
  · have e : (H * vecMulVec ψ (star ψ)).trace
        = (Matrix.diagonal (fun k => (E k : ℂ)) * vecMulVec c (star c)).trace := by
      conv_lhs => rw [sH]
      rw [← hconj]
      calc (V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ * vecMulVec ψ (star ψ)).trace
          = (V * (Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ * vecMulVec ψ (star ψ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ * vecMulVec ψ (star ψ) * V).trace := by
            rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun k => (E k : ℂ)) * (Vᴴ * vecMulVec ψ (star ψ) * V)).trace := by
            simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, hdiag i, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  · have t : (vecMulVec c (star c)).trace = 1 := by
      rw [← hconj, Matrix.trace_mul_cycle, v2, Matrix.one_mul, Matrix.trace_vecMulVec, dotProduct_comm]
      exact hψ
    have t' := congrArg Complex.re t
    rw [Matrix.trace, Complex.re_sum, Complex.one_re] at t'
    rw [← t']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, hdiag i, Complex.ofReal_re]

/-- III.09.X02, the quantity after one exchange: for two equal systems, the first in a pure state
`|ψ⟩⟨ψ|` and the second (the reservoir) in its equilibrium state `γ = e^{-βH}/Z`, with the
exchange of the two parts as the joint evolution, `ΔS_S + β ΔE_R` is `-∑ᵢ |cᵢ|² ln pᵢ`, with
`cᵢ` the components of `ψ` in the eigenbasis of the energy of the reservoir and `pᵢ` the weights of
`γ`. The quantity is written as in `reservoir_inequality`. -/
theorem exchange_quantity_after_one [Nonempty m] (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    entropy (partialTrace (exchangeMatrix m * (vecMulVec ψ (star ψ) ⊗ₖ gibbs β H)
          * (exchangeMatrix m)ᴴ)) - entropy (vecMulVec ψ (star ψ))
        + β * (((1 : Matrix m m ℂ) ⊗ₖ H * (exchangeMatrix m * (vecMulVec ψ (star ψ) ⊗ₖ gibbs β H)
            * (exchangeMatrix m)ᴴ)).trace.re - (H * gibbs β H).trace.re)
      = -∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i)
          * Real.log (gw β hH.eigenvalues i) := by
  obtain ⟨-, g2⟩ := gibbs_state β H hH
  obtain ⟨e1, e2⟩ := pure_state_energy H hH ψ hψ
  have tρ : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm]; exact hψ
  have Zp : 0 < ∑ s, Real.exp (-β * hH.eigenvalues s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog : ∀ r, Real.log (gw β hH.eigenvalues r)
      = -β * hH.eigenvalues r - Real.log (∑ s, Real.exp (-β * hH.eigenvalues s)) := by
    intro r
    rw [gw, Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_exp]
  have hE : ((1 : Matrix m m ℂ) ⊗ₖ H * (gibbs β H ⊗ₖ vecMulVec ψ (star ψ))).trace
      = (H * vecMulVec ψ (star ψ)).trace := by
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.one_mul, g2, one_mul]
  rw [exchange_product, partialTrace_product, tρ, one_smul, pure_state_entropy_zero ψ hψ, hE,
    gibbs_entropy_value β H hH, e1]
  simp_rw [hlog]
  have : ∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i)
        * (-β * hH.eigenvalues i - Real.log (∑ s, Real.exp (-β * hH.eigenvalues s)))
      = -β * ∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i) * hH.eigenvalues i
        - Real.log (∑ s, Real.exp (-β * hH.eigenvalues s)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, e2, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- III.09.X02, the quantity after one exchange is positive: when the reservoir has at least two
states, every weight of `γ` lies strictly between nought and one, and `-∑ᵢ |cᵢ|² ln pᵢ > 0`. -/
theorem exchange_quantity_after_one_pos [Nontrivial m] (β : ℝ) (H : Matrix m m ℂ)
    (hH : H.IsHermitian) (ψ : m → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    0 < -∑ i, Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i)
          * Real.log (gw β hH.eigenvalues i) := by
  obtain ⟨-, e2⟩ := pure_state_energy H hH ψ hψ
  have Zp : 0 < ∑ s, Real.exp (-β * hH.eigenvalues s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp0 : ∀ i, 0 < gw β hH.eigenvalues i := fun i => div_pos (Real.exp_pos _) Zp
  have hp1 : ∀ i, gw β hH.eigenvalues i < 1 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    rw [gw, div_lt_one Zp]
    calc Real.exp (-β * hH.eigenvalues i)
        < Real.exp (-β * hH.eigenvalues i) + Real.exp (-β * hH.eigenvalues j) := by
          linarith [Real.exp_pos (-β * hH.eigenvalues j)]
      _ = ∑ s ∈ ({i, j} : Finset m), Real.exp (-β * hH.eigenvalues s) := by
          rw [Finset.sum_pair hj.symm]
      _ ≤ ∑ s, Real.exp (-β * hH.eigenvalues s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h := AbstractPhysics.Unification.FurtherStatements.exchange_quantity_positive_mean
    (fun i => Complex.normSq (((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *ᵥ ψ) i))
    (gw β hH.eigenvalues) (fun _ => Complex.normSq_nonneg _) e2 hp0 hp1
  rw [← Finset.sum_neg_distrib]
  refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ => by ring)

/-- III.09.X02, the quantity after two exchanges: the joint state has returned, and
`ΔS_S + β ΔE_R = 0`, for every state `ρ` of trace one of the first system. -/
theorem exchange_quantity_after_two [Nonempty m] (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (ρ : Matrix m m ℂ) (tρ : ρ.trace = 1) :
    exchangeMatrix m * exchangeMatrix m * (ρ ⊗ₖ gibbs β H)
        * (exchangeMatrix m * exchangeMatrix m)ᴴ = ρ ⊗ₖ gibbs β H ∧
    entropy (partialTrace (exchangeMatrix m * exchangeMatrix m * (ρ ⊗ₖ gibbs β H)
          * (exchangeMatrix m * exchangeMatrix m)ᴴ)) - entropy ρ
        + β * (((1 : Matrix m m ℂ) ⊗ₖ H * (exchangeMatrix m * exchangeMatrix m * (ρ ⊗ₖ gibbs β H)
            * (exchangeMatrix m * exchangeMatrix m)ᴴ)).trace.re - (H * gibbs β H).trace.re)
      = 0 := by
  obtain ⟨-, g2⟩ := gibbs_state β H hH
  have hE : ((1 : Matrix m m ℂ) ⊗ₖ H * (ρ ⊗ₖ gibbs β H)).trace
      = ρ.trace * (H * gibbs β H).trace := by
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.one_mul]
  have h1 : exchangeMatrix m * exchangeMatrix m * (ρ ⊗ₖ gibbs β H)
        * (exchangeMatrix m * exchangeMatrix m)ᴴ = ρ ⊗ₖ gibbs β H := by
    rw [exchange_unitary_involution.2, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, partialTrace_product, g2, one_smul, hE, tρ, one_mul]
  ring

end Exchange

/-! ## Chapter 9: weights of degenerate levels taken together -/

section DegenerateLevels

/-- III.09.X01, the remark on degenerate levels, one level: for non-negative weights `w i` of the
states of one level, with total `W = ∑ w i`, the entropy of the weights exceeds the entropy term
of the total by `∑ w i (ln W − ln w i)`. -/
theorem level_entropy_difference {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∑ i ∈ s, Real.negMulLog (w i) - Real.negMulLog (∑ i ∈ s, w i)
      = ∑ i ∈ s, w i * (Real.log (∑ j ∈ s, w j) - Real.log (w i)) := by
  have h : Real.negMulLog (∑ i ∈ s, w i) = ∑ i ∈ s, -(w i * Real.log (∑ j ∈ s, w j)) := by
    rw [Real.negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog]; ring

/-- III.09.X01, the remark on degenerate levels, one level: the entropy term of the total weight
of a level is at most the sum of the entropy terms of the weights of its states. -/
theorem level_entropy_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ s, w i) ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  have h := level_entropy_difference s w
  have hnn : 0 ≤ ∑ i ∈ s, w i * (Real.log (∑ j ∈ s, w j) - Real.log (w i)) := by
    refine Finset.sum_nonneg fun i hi => ?_
    rcases (hw i hi).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · refine mul_nonneg hpos.le (sub_nonneg.mpr (Real.log_le_log hpos ?_))
      exact Finset.single_le_sum hw hi
  linarith

/-- III.09.X01, the remark on degenerate levels, one level: if two different states of the level
have positive weights, the entropy term of the total weight is strictly smaller. -/
theorem level_entropy_lt {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (wa : 0 < w a) (wb : 0 < w b) :
    Real.negMulLog (∑ i ∈ s, w i) < ∑ i ∈ s, Real.negMulLog (w i) := by
  classical
  have h := level_entropy_difference s w
  have hterm : ∀ i ∈ s, 0 ≤ w i * (Real.log (∑ j ∈ s, w j) - Real.log (w i)) := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · refine mul_nonneg hpos.le (sub_nonneg.mpr (Real.log_le_log hpos ?_))
      exact Finset.single_le_sum hw hi
  have hlt : w a < ∑ j ∈ s, w j := by
    have hsub : ({a, b} : Finset ι) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact hb
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw i hi)
    rw [Finset.sum_pair hab] at this
    linarith
  have hpos : 0 < ∑ i ∈ s, w i * (Real.log (∑ j ∈ s, w j) - Real.log (w i)) := by
    refine Finset.sum_pos' hterm ⟨a, ha, ?_⟩
    exact mul_pos wa (sub_pos.mpr (Real.log_lt_log wa hlt))
  linarith

/-- III.09.X01, the remark on degenerate levels: let the states `i` carry non-negative weights
`w i` and belong to the levels `f i`. The entropy of the weights of the levels, each the sum of
the weights of its states, is at most the entropy of the weights of the states, and it is strictly
smaller when two different states of one level have positive weights. -/
theorem grouped_levels_entropy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ι → κ) :
    ∑ k, Real.negMulLog (∑ i with f i = k, w i) ≤ ∑ i, Real.negMulLog (w i) ∧
      (∀ a b, a ≠ b → f a = f b → 0 < w a → 0 < w b →
        ∑ k, Real.negMulLog (∑ i with f i = k, w i) < ∑ i, Real.negMulLog (w i)) := by
  have hfib : ∑ i, Real.negMulLog (w i) = ∑ k, ∑ i with f i = k, Real.negMulLog (w i) :=
    (Finset.sum_fiberwise Finset.univ f fun i => Real.negMulLog (w i)).symm
  have hle : ∀ k, Real.negMulLog (∑ i with f i = k, w i)
      ≤ ∑ i with f i = k, Real.negMulLog (w i) :=
    fun k => level_entropy_le _ w fun i _ => hw i
  refine ⟨?_, ?_⟩
  · rw [hfib]
    exact Finset.sum_le_sum fun k _ => hle k
  · intro a b hab hf wa wb
    rw [hfib]
    refine Finset.sum_lt_sum (fun k _ => hle k) ⟨f a, Finset.mem_univ _, ?_⟩
    exact level_entropy_lt _ w (fun i _ => hw i) a b (by simp) (by simp [hf]) hab wa wb

/-- III.09.X01, the remark on degenerate levels, an instance below `S(ρ)`: for the state with the
weights `1/2`, `1/2` on two states that form one level, the entropy of the weight of the level is
zero, below the entropy `ln 2` of the state. -/
theorem degenerate_level_entropy_smaller :
    Real.negMulLog ((1 / 2 : ℝ) + 1 / 2) = 0 ∧
      Real.negMulLog (1 / 2 : ℝ) + Real.negMulLog (1 / 2) = Real.log 2 ∧ 0 < Real.log 2 := by
  refine ⟨by norm_num, ?_, Real.log_pos (by norm_num)⟩
  rw [Real.negMulLog, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

end DegenerateLevels

end PhaseOne.CoverageQuantumCompletion
