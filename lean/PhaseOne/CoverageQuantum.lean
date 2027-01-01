import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum
import AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm
import AbstractPhysics.Unification.FurtherStatements.ElementaryStatements
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.OpenEvolution
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition
import AbstractPhysics.AbstractStructure.QuantumTheory.Measurement
import AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts
import AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals
import AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState
import AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin

/-!
# Steps of the derivations of Paper III (quantum physics)

Formal statements, with proofs, of steps in the derivations of the paper on quantum physics.
Each declaration names in its docstring the statement of the paper and the step that it
covers. The declarations, by statement:

Chapter 1 (abstract quantum structures and numbers)
* III.01.T01, remark: `action_well_defined`, `action_respects_classes`.
* III.01.T02: `commutes_with_spectral_projection`, `spectral_projections_commute`,
  `spectral_pow`, `joint_monomial`, `joint_monomial_expectation`, `joint_weights_sum_one`,
  `joint_projection_selfadjoint`.
* III.01.X01: `cross_eq_zero_unit`, `no_common_eigenvector`.
* III.01.T03: `place_weight_properties`, `level_set_eigenfunction`.
* III.01.C01, remark: `bounded_cost_window`.

Chapter 2 (quantum mechanics)
* III.02.T01 (1): `inner_product_conserved`, `inner_product_conserved_symmetric`,
  `inner_product_constant`.
* III.02.C02 (and III.07.C02, III.07.C03): `ham_domain_iff`, `ham_nonneg`, `ham_inner_real`,
  `ham_of_sum`.
* III.02.T02: `planeMode`, `mode_time_derivative`, `mode_space_derivative`,
  `mode_space_second_derivative`, `mode_solves_iff`.
* III.02.T05: `canonical_pow_central`, `heisenberg_position_central`,
  `canonical_polynomial_central`, `heisenberg_momentum_central`.
* III.02.T06: `mean_rate_pairing`, `constant_mean_iff_commute`.
* III.02.T07, remark: `no_bounded_canonical_pair`.
* III.02.T08: `madelung_identity_functions`, `madelung_statistical_form`.
* III.02.T09: `kinetic_two_variances`.
* III.02.T10: `stationary_riccati_pointwise`.

Chapter 3 (measurement)
* III.03.T01 (3): `trace_vecMulVec_mul`, `projection_weight_squared_norm`,
  `basis_weight_squared_overlap`.
* III.03.T05: `projector_distance_rank_one`.
* III.03.C02, remark: `nonselective_reduction`.

Chapter 4 (composite systems and entanglement)
* III.04.X01: `diagonal_pair_unit_vector`, `half_identity_not_pure`.
* III.04.T03: `product_iff_rank_le_one`.
* III.04.T05: `chsh_selfadjoint`, `chsh_matrix_upper`, `chsh_matrix_bound`,
  `chsh_value_fourteen_fifths`, `chsh_value_attained`; remark: `product_state_correlation_bound`,
  `separable_correlation_bound`.
* III.04.T07: `compression_commutes_of_second_order`.
* III.04.C01: `two_spin_invariant`.

Chapter 5 (many-body theory)
* III.05.T04: `number_selfadjoint`, `number_values`.
* III.05.T07: `restricted_occupation_sum`, `bose_second_moment`, `bose_occupation_variance`.

Chapter 6 (free fields and gauge structures)
* III.06.T01: `field_commutator_finite`, `kernel_projects_on_span`,
  `kernel_annihilates_orthogonal`.

Chapter 7 (interacting fields)
* III.07.T03: `quadratic_relation_on_domain`.
* III.10.T04: `ratio_decimal_values`; remark: `further_term_bias`.

Chapter 8 (quantum statistical mechanics)
* III.08.T01: `eigenvalues_sum_of_trace_one`, `gibbs_state`, `partition_trace_spectral`,
  `free_energy_minimum_matrix`, `gibbs_free_energy_value`.
* III.08.T02: `kms_converse`.
* III.08.T03: `interpolation_equal_levels`.
* III.08.T05: `two_mode_energy_from_log`.
* III.08.T06: `free_energy_bounds`.
* III.08.C01: `fermi_occupation_variance`, `grand_log_second_deriv`.
* III.08.T07, remark: `log_levels_partition_diverges`.

Chapter 9 (quantum thermodynamics)
* III.09.D01: `closed_evolution_no_heat`, `closed_evolution_heat_rate_zero`,
  `energy_rate_product_rule`.
* III.09.X01: `sudden_change_weights`, `entropy_of_spectral_weights`,
  `sudden_change_entropy_larger`.
* III.09.T02: `entropy_nondecreasing_keeps_identity`; remark: `decay_lowers_entropy`.
* III.09.T03: `energy_not_kept_counterexample`.
* III.09.C01: `reservoir_work_bound`.
* III.09.C02: `entropy_production_is_rate`, `vanishing_currents_equilibrium`.
-/

namespace PhaseOne.CoverageQuantum

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory
open AbstractPhysics.QuantumPhysics.QuantumMechanics

/-! ## Chapter 2: quantum mechanics -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- III.02.T01 (1): for two differentiable solutions `φ`, `ψ` of `i a ψ' = H ψ` with values in a
subspace on which `H` is symmetric, the inner product `⟨φ, ψ⟩` has derivative nought at every
time. The case of a map symmetric everywhere is `D = ⊤`. -/
theorem inner_product_conserved (H : E →ₗ[ℂ] E) (D : Submodule ℂ E)
    (hs : ∀ x ∈ D, ∀ y ∈ D, inner ℂ (H x) y = inner ℂ x (H y)) (a : ℝ) (φ ψ : ℝ → E)
    (hφD : ∀ t, φ t ∈ D) (hψD : ∀ t, ψ t ∈ D)
    (hφ : ∀ t, HasDerivAt φ ((-(Complex.I / a)) • H (φ t)) t)
    (hψ : ∀ t, HasDerivAt ψ ((-(Complex.I / a)) • H (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => inner ℂ (φ t) (ψ t)) (0 : ℂ) t := by
  have h := (hφ t).inner ℂ (hψ t)
  convert h using 1
  rw [inner_smul_right, inner_smul_left, hs _ (hφD t) _ (hψD t)]
  simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- III.02.T01 (1), the case stated in the paper: `H` symmetric on the whole inner product
space. -/
theorem inner_product_conserved_symmetric (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ)
    (φ ψ : ℝ → E) (hφ : ∀ t, HasDerivAt φ ((-(Complex.I / a)) • H (φ t)) t)
    (hψ : ∀ t, HasDerivAt ψ ((-(Complex.I / a)) • H (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun t => inner ℂ (φ t) (ψ t)) (0 : ℂ) t :=
  inner_product_conserved H ⊤ (fun x _ y _ => hH x y) a φ ψ (fun _ => trivial) (fun _ => trivial)
    hφ hψ t

/-- III.02.T01 (1), consequence: the inner product of two such solutions is the same at all
times. -/
theorem inner_product_constant (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ)
    (φ ψ : ℝ → E) (hφ : ∀ t, HasDerivAt φ ((-(Complex.I / a)) • H (φ t)) t)
    (hψ : ∀ t, HasDerivAt ψ ((-(Complex.I / a)) • H (ψ t)) t) (t s : ℝ) :
    inner ℂ (φ t) (ψ t) = inner ℂ (φ s) (ψ s) := by
  have k := inner_product_conserved_symmetric H hH a φ ψ hφ hψ
  exact is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t s

end InnerProduct

section FormOperator

open InnerProductSpace ContinuousLinearMap

variable {V Vt H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt] [CompleteSpace Vt]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- III.02.C02, the domain: the domain of the operator of a form is the range of `R = j j*`,
with `j` the continuous map of the form space into the space. -/
theorem ham_domain_iff (j : V →L[ℂ] H) (x : H) :
    x ∈ (Ham j).domain ↔ ∃ f, x = j (adjoint j f) := by
  constructor
  · intro hx
    have hx' : x ∈ (T j).toFun.range := by
      change x ∈ (T j).inverse.domain at hx
      rwa [LinearPMap.inverse_domain] at hx
    obtain ⟨f, hf⟩ := hx'
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    exact ham_mem j f

/-- III.02.C02 and III.07.C02, non-negativity: for a form given by a continuous map `j` with
dense range that does not increase norms, the operator `Ham j` of the form satisfies
`0 ≤ Re ⟨Ham j u, u⟩` for every `u` of its domain. -/
theorem ham_nonneg (j : V →L[ℂ] H) (hj : DenseRange j) (h1 : ‖j‖ ≤ 1) (u : (Ham j).domain) :
    0 ≤ (inner ℂ (Ham j u) (u : H)).re := by
  obtain ⟨f, hf⟩ := (ham_domain_iff j u).mp u.2
  have hu : u = ⟨_, ham_mem j f⟩ := Subtype.ext hf
  rw [hu, ham_val j hj]
  change 0 ≤ (inner ℂ (f - j (adjoint j f)) (j (adjoint j f))).re
  rw [inner_sub_left, R_positive, inner_self_eq_norm_sq_to_K, Complex.sub_re]
  have := H_nonneg j h1 f
  norm_cast

/-- III.02.C02 and III.07.C02: the value `⟨Ham j u, u⟩` is real, namely the number
`‖j* f‖² − ‖j j* f‖²` for `u = j j* f`. -/
theorem ham_inner_real (j : V →L[ℂ] H) (hj : DenseRange j) (f : H) :
    inner ℂ (Ham j ⟨_, ham_mem j f⟩) (j (adjoint j f))
      = ((‖adjoint j f‖ ^ 2 - ‖j (adjoint j f)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ham_val j hj, inner_sub_left, R_positive, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- III.02.C02 and III.07.C03, the operator of the sum: if the new form is the old form plus
the form of a bounded operator `B` (on the same form space, with the new norm complete), then
the operator of the new form has the same domain as that of the old one and is its sum with
`B` there. -/
theorem ham_of_sum (j : V →L[ℂ] H) (jt : Vt →L[ℂ] H) (e : Vt ≃ₗ[ℂ] V) (B : H →L[ℂ] H)
    (hd : DenseRange j) (hj : ∀ v, j (e v) = jt v)
    (hform : ∀ v u : Vt, inner ℂ v u = inner ℂ (e v) (e u) + inner ℂ (jt v) (B (jt u))) :
    (Ham jt).domain = (Ham j).domain ∧
      ∀ (x : H) (hx : x ∈ (Ham j).domain) (hxt : x ∈ (Ham jt).domain),
        Ham jt ⟨x, hxt⟩ = Ham j ⟨x, hx⟩ + B x := by
  have hdt : DenseRange jt := by
    have : (jt : Vt → H) = j ∘ e := funext fun v => (hj v).symm
    rw [this]
    exact hd.comp e.surjective.denseRange j.continuous
  refine ⟨?_, ?_⟩
  · ext x
    rw [ham_domain_iff, ham_domain_iff]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg, -⟩ := (operator_of_sum j jt e B hj hform x f).mp hf
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g + B x, (operator_of_sum j jt e B hj hform x (g + B x)).mpr ⟨g, hg, rfl⟩⟩
  · intro x hx hxt
    obtain ⟨f, hf⟩ := (ham_domain_iff jt x).mp hxt
    obtain ⟨g, hg, hgf⟩ := (operator_of_sum j jt e B hj hform x f).mp hf
    have e1 : (⟨x, hxt⟩ : (Ham jt).domain) = ⟨_, ham_mem jt f⟩ := Subtype.ext hf
    have e2 : (⟨x, hx⟩ : (Ham j).domain) = ⟨_, ham_mem j g⟩ := Subtype.ext hg
    rw [e1, e2, ham_val jt hdt, ham_val j hd, ← hf, ← hg, ← hgf]
    abel

end FormOperator

section Riccati

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']

/-- III.02.T10, pointwise form for differentiable functions: if `u` has the derivative `u' x` at
`x`, `u'` has the derivative `u''` at `x`, `u x ≠ 0`, `c ≠ 0` and
`−c u'' + V u = E u` holds at `x`, then `B = u'/u` has at `x` the derivative
`(V − E)/c − B²`, that is `B' + B² = (V − E)/c`. No smoothness of `V` is used. -/
theorem stationary_riccati_pointwise (u u' : 𝕜 → 𝕜') (u2 V E c : 𝕜') (x : 𝕜)
    (hu : HasDerivAt u (u' x) x) (hu' : HasDerivAt u' u2 x) (hx : u x ≠ 0) (hc : c ≠ 0)
    (h : -(c * u2) + V * u x = E * u x) :
    HasDerivAt (fun y => u' y / u y) ((V - E) / c - (u' x / u x) ^ 2) x := by
  have hd := hu'.div hu hx
  convert hd using 1
  have h2 : u2 = (V - E) * u x / c := by
    field_simp
    linear_combination (-1 : 𝕜') * h
  rw [h2]
  field_simp

end Riccati

section Bounded

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]

/-- Remark after III.02.T07 (the theorem of Wintner and Wielandt): in a normed algebra, in
particular among bounded operators on any space, no two elements satisfy `Q P − P Q = h` with a
scalar `h ≠ 0`; the canonical relation is the case `h = i a`. -/
theorem no_bounded_canonical_pair (Q P : A) (h : ℂ) (hh : h ≠ 0) :
    Q * P - P * Q ≠ h • (1 : A) := by
  intro hc
  -- `Q Pⁿ⁺¹ − Pⁿ⁺¹ Q = (n+1) h Pⁿ`
  have hpow : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q = (((n + 1 : ℕ) : ℂ) * h) • P ^ n := by
    have hc' : P * Q - Q * P = (-h) • (1 : A) := by rw [neg_smul, ← hc]; abel
    intro n
    have := canonical_pow P Q (-h) hc' n
    rw [show (-((n + 1 : ℕ) : ℂ) * -h) = ((n + 1 : ℕ) : ℂ) * h by ring] at this
    exact this
  have hne : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have h1 := hpow n
      rw [h0, mul_zero, zero_mul, sub_zero] at h1
      have hk : (((n + 1 : ℕ) : ℂ) * h) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hh
      exact ih ((smul_eq_zero.mp h1.symm).resolve_left hk)
  have hbound : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * (‖Q‖ * ‖P‖) := by
    intro n
    have hp : 0 < ‖P ^ n‖ := norm_pos_iff.mpr (hne n)
    have h1 : ‖(((n + 1 : ℕ) : ℂ) * h) • P ^ n‖ = ((n + 1 : ℕ) : ℝ) * ‖h‖ * ‖P ^ n‖ := by
      rw [norm_smul, norm_mul, Complex.norm_natCast]
    have h2 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ 2 * (‖Q‖ * ‖P‖) * ‖P ^ n‖ := by
      have e1 : ‖Q * P ^ (n + 1)‖ ≤ ‖Q‖ * (‖P‖ * ‖P ^ n‖) := by
        rw [pow_succ']
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      have e2 : ‖P ^ (n + 1) * Q‖ ≤ ‖P ^ n‖ * ‖P‖ * ‖Q‖ := by
        rw [pow_succ]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖
          ≤ ‖Q * P ^ (n + 1)‖ + ‖P ^ (n + 1) * Q‖ := norm_sub_le _ _
        _ ≤ ‖Q‖ * (‖P‖ * ‖P ^ n‖) + ‖P ^ n‖ * ‖P‖ * ‖Q‖ := add_le_add e1 e2
        _ = 2 * (‖Q‖ * ‖P‖) * ‖P ^ n‖ := by ring
    rw [hpow n, h1] at h2
    exact le_of_mul_le_mul_right h2 hp
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (‖Q‖ * ‖P‖) / ‖h‖)
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have h3 := hbound n
  rw [div_lt_iff₀ hpos] at hn
  push_cast at h3
  nlinarith

end Bounded

section Mode

variable {ι : Type*} [Fintype ι]

/-- The mode `A e^{i(k·x − ω t)}` of III.02.T02, in any number of dimensions. -/
noncomputable def planeMode (k : ι → ℝ) (ω : ℝ) (A : ℂ) (t : ℝ) (x : ι → ℝ) : ℂ :=
  A * Complex.exp (Complex.I * (((∑ j, k j * x j) - ω * t : ℝ) : ℂ))

/-- III.02.T02, derivative of the exponential in time: `∂ₜψ = −i ω ψ` for the mode. -/
theorem mode_time_derivative (k : ι → ℝ) (ω : ℝ) (A : ℂ) (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => planeMode k ω A s x) (-Complex.I * ω * planeMode k ω A t x) t := by
  have h1 : HasDerivAt (fun s : ℝ => (∑ j, k j * x j) - ω * s) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).const_sub (∑ j, k j * x j)
  have h4 := ((h1.ofReal_comp.const_mul Complex.I).cexp).const_mul A
  unfold planeMode
  convert h4 using 1
  push_cast
  ring

/-- III.02.T02, derivative of the exponential along the coordinate `j`:
`∂ⱼψ = i kⱼ ψ` at every point of the coordinate line through `x`. -/
theorem mode_space_derivative [DecidableEq ι] (k : ι → ℝ) (ω : ℝ) (A : ℂ) (t : ℝ) (x : ι → ℝ) (j : ι) (y : ℝ) :
    HasDerivAt (fun z => planeMode k ω A t (Function.update x j z))
      (Complex.I * k j * planeMode k ω A t (Function.update x j y)) y := by
  have h0 : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun z : ℝ => k i * Function.update x j z i) (if i = j then k j else 0) y := by
    intro i _
    by_cases hij : i = j
    · subst hij
      simpa using (hasDerivAt_id y).const_mul (k i)
    · simp only [Function.update_of_ne hij, hij, ite_false]
      exact hasDerivAt_const y _
  have h1 : HasDerivAt (fun z : ℝ => (∑ i, k i * Function.update x j z i) - ω * t) (k j) y := by
    have := (HasDerivAt.fun_sum h0).sub_const (ω * t)
    simpa using this
  have h4 := ((h1.ofReal_comp.const_mul Complex.I).cexp).const_mul A
  unfold planeMode
  convert h4 using 1
  ring

/-- III.02.T02, the second derivative along the coordinate `j`: `∂ⱼ²ψ = −kⱼ² ψ`. -/
theorem mode_space_second_derivative [DecidableEq ι] (k : ι → ℝ) (ω : ℝ) (A : ℂ) (t : ℝ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun z => Complex.I * k j * planeMode k ω A t (Function.update x j z))
      (-((k j : ℂ) ^ 2) * planeMode k ω A t x) (x j) := by
  have h := (mode_space_derivative k ω A t x j (x j)).const_mul (Complex.I * k j)
  rw [Function.update_eq_self] at h
  convert h using 1
  linear_combination (-(k j : ℂ) ^ 2 * planeMode k ω A t x) * Complex.I_mul_I

/-- III.02.T02: with the derivatives of the mode as found above, the mode with non-zero
amplitude solves `i a ∂ₜψ = −b ∑ⱼ ∂ⱼ²ψ + V ψ` at a point exactly when `a ω = b |k|² + V`. -/
theorem mode_solves_iff (a b V ω : ℝ) (k : ι → ℝ) (A : ℂ) (hA : A ≠ 0) (t : ℝ) (x : ι → ℝ) :
    Complex.I * a * (-Complex.I * ω * planeMode k ω A t x)
        = -(b : ℂ) * ∑ j, -((k j : ℂ) ^ 2) * planeMode k ω A t x + V * planeMode k ω A t x
      ↔ a * ω = b * ∑ j, k j ^ 2 + V := by
  have hne : planeMode k ω A t x ≠ 0 := mul_ne_zero hA (Complex.exp_ne_zero _)
  have e1 : Complex.I * a * (-Complex.I * ω * planeMode k ω A t x)
      = ((a * ω : ℝ) : ℂ) * planeMode k ω A t x := by
    push_cast
    linear_combination (-(a : ℂ) * ω * planeMode k ω A t x) * Complex.I_mul_I
  have e2 : -(b : ℂ) * ∑ j, -((k j : ℂ) ^ 2) * planeMode k ω A t x + V * planeMode k ω A t x
      = ((b * ∑ j, k j ^ 2 + V : ℝ) : ℂ) * planeMode k ω A t x := by
    rw [← Finset.sum_mul]
    push_cast
    rw [Finset.sum_neg_distrib]
    ring
  rw [e1, e2]
  constructor
  · intro h
    exact_mod_cast mul_right_cancel₀ hne h
  · intro h
    rw [h]

end Mode

section Central

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- III.02.T05, for an element `h` that commutes with `Q` (not only a scalar): from
`[Q, P] = h`, `P Qⁿ⁺¹ − Qⁿ⁺¹ P = −(n+1) h Qⁿ`. -/
theorem canonical_pow_central (Q P h : A) (hc : Q * P - P * Q = h) (hQ : h * Q = Q * h)
    (n : ℕ) : P * Q ^ (n + 1) - Q ^ (n + 1) * P = -(((n + 1 : ℕ) : ℂ) • (h * Q ^ n)) := by
  have hpow : ∀ m : ℕ, h * Q ^ m = Q ^ m * h := fun m => (Commute.pow_right hQ m).eq
  have e3 : P * Q - Q * P = -h := by rw [← hc]; abel
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, mul_one]
    exact e3
  | succ n ih =>
    have e : ∀ X : A, P * (X * Q) - X * Q * P = (P * X - X * P) * Q + X * (P * Q - Q * P) := by
      intro X; noncomm_ring
    rw [pow_succ Q (n + 1), e, ih, e3, mul_neg, ← hpow (n + 1), neg_mul, smul_mul_assoc,
      mul_assoc, ← pow_succ]
    push_cast
    module

/-- III.02.T05, for an element `h` commuting with `P`: with `[Q, P] = h` and `V` commuting
with `Q`, `[Q, c P² + V] = 2 c h P`. -/
theorem heisenberg_position_central (Q P V h : A) (c : ℂ) (hc : Q * P - P * Q = h)
    (hP : h * P = P * h) (hV : Q * V = V * Q) :
    Q * (c • (P * P) + V) - (c • (P * P) + V) * Q = (2 * c) • (h * P) := by
  have e : Q * (P * P) - (P * P) * Q = h * P + P * h := by rw [← hc]; noncomm_ring
  have e2 : Q * (c • (P * P) + V) - (c • (P * P) + V) * Q
      = c • (Q * (P * P) - (P * P) * Q) + (Q * V - V * Q) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
  rw [e2, e, ← hP, hV, sub_self, add_zero]
  module

/-- III.02.T05, for an element `h` commuting with `Q`: from `[Q, P] = h`, for every polynomial
`V`, `P V(Q) − V(Q) P = −h V'(Q)`. -/
theorem canonical_polynomial_central (Q P h : A) (hc : Q * P - P * Q = h) (hQ : h * Q = Q * h)
    (V : Polynomial ℂ) :
    P * Polynomial.aeval Q V - Polynomial.aeval Q V * P
      = -(h * Polynomial.aeval Q (Polynomial.derivative V)) := by
  induction V using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul]
    rw [neg_add, ← hp, ← hq]; abel
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      ← Algebra.smul_def, ← Algebra.smul_def]
    cases n with
    | zero => simp
    | succ n =>
      have := canonical_pow_central Q P h hc hQ n
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, this, Nat.add_sub_cancel, mul_smul_comm]
      push_cast
      module

/-- III.02.T05, for an element `h` commuting with `Q`: with `[Q, P] = h`, a scalar `c` and a
polynomial `V`, `[P, c P² + V(Q)] = −h V'(Q)`. -/
theorem heisenberg_momentum_central (Q P h : A) (c : ℂ) (hc : Q * P - P * Q = h)
    (hQ : h * Q = Q * h) (V : Polynomial ℂ) :
    P * (c • (P * P) + Polynomial.aeval Q V) - (c • (P * P) + Polynomial.aeval Q V) * P
      = -(h * Polynomial.aeval Q (Polynomial.derivative V)) := by
  rw [← canonical_polynomial_central Q P h hc hQ V]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

end Central

section MeanRate

variable {n : Type*} [Fintype n]

/-- III.02.T06, the rate of a mean as a pairing: for matrices,
`Tr([H, ρ] A) = Tr(ρ [A, H])`. With `ρ' = [H, ρ]/(i a)` the rate of the mean of `A` is the
mean of `[A, H]/(i a)`. -/
theorem mean_rate_pairing (H ρ A : Matrix n n ℂ) :
    ((H * ρ - ρ * H) * A).trace = (ρ * (A * H - H * A)).trace := by
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc H ρ A,
    Matrix.trace_mul_comm H (ρ * A), Matrix.mul_assoc ρ A H, Matrix.mul_assoc ρ H A]

/-- III.02.T06 for matrices: the rate `Tr([H, ρ] A)/(i a)` of the mean of `A` vanishes for
every `ρ` exactly when `A` commutes with `H`. -/
theorem constant_mean_iff_commute (H A : Matrix n n ℂ) :
    (∀ ρ : Matrix n n ℂ, ((H * ρ - ρ * H) * A).trace = 0) ↔ A * H = H * A := by
  rw [← sub_eq_zero (a := A * H),
    ← AbstractPhysics.Unification.FurtherStatements.trace_pairing_separates]
  exact forall_congr' fun ρ => by rw [mean_rate_pairing]

end MeanRate

section Statistical

/-- III.02.T08, the substitution `σ = s/a`, `c = a/2m`, `V → V/a`, in point values: where
`ρ ≠ 0`, the first equation `𝒞 = 0` is the continuity equation for `r = ρ²` (with
`∂ₜr = 2ρ ρₜ` and `∂ₓ(r sₓ/m) = (2ρ ρₓ sₓ + ρ² sₓₓ)/m`), and the second equation `ℋ = 0` is
`sₜ + sₓ²/2m + V − (a²/2m) ρₓₓ/ρ = 0`. -/
theorem madelung_statistical_form (a m ρ ρt ρx ρxx st sx sxx V : ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
    (hρ : ρ ≠ 0) :
    (ρt + 2 * (a / (2 * m)) * ρx * (sx / a) + a / (2 * m) * ρ * (sxx / a) = 0
        ↔ 2 * ρ * ρt + (2 * ρ * ρx * sx + ρ ^ 2 * sxx) / m = 0) ∧
    (ρ * (st / a) + a / (2 * m) * ρ * (sx / a) ^ 2 + V / a * ρ - a / (2 * m) * ρxx = 0
        ↔ st + sx ^ 2 / (2 * m) + V - a ^ 2 / (2 * m) * (ρxx / ρ) = 0) := by
  constructor
  · have e : 2 * ρ * ρt + (2 * ρ * ρx * sx + ρ ^ 2 * sxx) / m
        = 2 * ρ * (ρt + 2 * (a / (2 * m)) * ρx * (sx / a) + a / (2 * m) * ρ * (sxx / a)) := by
      field_simp
      ring
    rw [e]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hρ)
  · have e : st + sx ^ 2 / (2 * m) + V - a ^ 2 / (2 * m) * (ρxx / ρ)
        = a / ρ * (ρ * (st / a) + a / (2 * m) * ρ * (sx / a) ^ 2 + V / a * ρ
            - a / (2 * m) * ρxx) := by
      field_simp
    rw [e]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero ha hρ)

/-- III.02.T09, the pointwise identity: where `r > 0` and `r`, `s` are differentiable, the
wave `ψ = √r e^{i s/a}` is differentiable and
`a² |∂ₓψ|² = r (∂ₓs)² + (a²/4) (∂ₓr)²/r`. -/
theorem kinetic_two_variances (a : ℝ) (ha : a ≠ 0) (r s : ℝ → ℝ) (r' s' x : ℝ)
    (hr : HasDerivAt r r' x) (hs : HasDerivAt s s' x) (hpos : 0 < r x) :
    ∃ ψ' : ℂ,
      HasDerivAt (fun y => (Real.sqrt (r y) : ℂ) * Complex.exp (Complex.I * (s y / a : ℝ))) ψ' x
        ∧ a ^ 2 * Complex.normSq ψ' = r x * s' ^ 2 + a ^ 2 / 4 * r' ^ 2 / r x := by
  have h1 := (hr.sqrt hpos.ne').ofReal_comp
  have h2 := (((hs.div_const a).ofReal_comp).const_mul Complex.I).cexp
  have h3 := h1.mul h2
  refine ⟨_, h3, ?_⟩
  have hsq : 0 < Real.sqrt (r x) := Real.sqrt_pos.mpr hpos
  have e : ((r' / (2 * Real.sqrt (r x)) : ℝ) : ℂ) * Complex.exp (Complex.I * (s x / a : ℝ))
        + (Real.sqrt (r x) : ℂ)
          * (Complex.exp (Complex.I * (s x / a : ℝ)) * (Complex.I * ((s' / a : ℝ) : ℂ)))
      = Complex.exp (((s x / a : ℝ) : ℂ) * Complex.I)
          * (((r' / (2 * Real.sqrt (r x)) : ℝ) : ℂ)
              + ((Real.sqrt (r x) * (s' / a) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_comm Complex.I ((s x / a : ℝ) : ℂ)]
    push_cast
    ring
  rw [e, Complex.normSq_mul, Complex.normSq_add_mul_I, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  have h4 : Real.sqrt (r x) ^ 2 = r x := Real.sq_sqrt hpos.le
  generalize Real.sqrt (r x) = q at h4 hsq ⊢
  rw [← h4]
  field_simp
  ring

end Statistical

/-! ## Chapter 9: quantum thermodynamics -/

section Thermodynamics

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.AbstractStructure.Statistics
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

omit [DecidableEq n] in
/-- III.09.D01, the remark on closed evolution: `Tr([H, ρ] H) = 0`. -/
theorem closed_evolution_no_heat (H ρ : Matrix n n ℂ) : ((H * ρ - ρ * H) * H).trace = 0 := by
  rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc H ρ H, Matrix.trace_mul_comm H (ρ * H),
    sub_self]

omit [DecidableEq n] in
/-- III.09.D01, the remark on closed evolution: when the state changes at the rate
`ρ' = [H, ρ]/(i ħ)` generated by the energy itself, the rate of heat `Tr(ρ' H)` is nought. -/
theorem closed_evolution_heat_rate_zero (H ρ : Matrix n n ℂ) (hbar : ℂ) :
    (((Complex.I * hbar)⁻¹ • (H * ρ - ρ * H)) * H).trace = 0 := by
  rw [Matrix.smul_mul, Matrix.trace_smul, closed_evolution_no_heat, smul_zero]

omit [DecidableEq n] in
/-- III.09.D01, the product rule: for a path of states and energies with entrywise derivatives
`ρ'`, `H'` at `t`, the mean energy `U = Tr(ρ H)` has the derivative `Tr(ρ' H) + Tr(ρ H')`. -/
theorem energy_rate_product_rule (ρ H : ℝ → Matrix n n ℂ) (ρ' H' : Matrix n n ℂ) (t : ℝ)
    (hρ : ∀ i j, HasDerivAt (fun s => ρ s i j) (ρ' i j) t)
    (hH : ∀ i j, HasDerivAt (fun s => H s i j) (H' i j) t) :
    HasDerivAt (fun s => (ρ s * H s).trace) ((ρ' * H t).trace + (ρ t * H').trace) t := by
  have h : ∀ i ∈ (Finset.univ : Finset n),
      HasDerivAt (fun s => ∑ j, ρ s i j * H s j i)
        (∑ j, (ρ' i j * H t j i + ρ t i j * H' j i)) t :=
    fun i _ => HasDerivAt.fun_sum fun j _ => (hρ i j).mul (hH j i)
  have h2 := HasDerivAt.fun_sum h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  convert h2 using 1
  simp [Finset.sum_add_distrib]

/-- III.09.T02 (2), the converse: in finite dimension, an operation that keeps the trace and
lowers the entropy of no state keeps the identity, `∑ Kᵢ Kᵢ† = 1`. -/
theorem entropy_nondecreasing_keeps_identity [Nonempty n] (K : κ → Matrix n n ℂ)
    (h2 : ∑ i, (K i)ᴴ * K i = 1)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      entropy ρ ≤ entropy (∑ i, K i * ρ * (K i)ᴴ)) :
    ∑ i, K i * (K i)ᴴ = 1 := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set u : Matrix n n ℂ := Matrix.diagonal (fun _ => ((1 / N : ℝ) : ℂ)) with hu
  have hu1 : u = ((1 / N : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hu, Matrix.smul_one_eq_diagonal]
  have upsd : u.PosSemidef := by
    rw [hu, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (by positivity)
  have utr : u.trace = 1 := by
    rw [hu, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : ((Fintype.card n : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by rw [hN]; push_cast; rfl
    rw [e, ← Complex.ofReal_mul, mul_one_div_cancel hNpos.ne', Complex.ofReal_one]
  set σ : Matrix n n ℂ := ∑ i, K i * u * (K i)ᴴ with hσdef
  have σpsd : σ.PosSemidef := kraus_posSemidef K u upsd
  have σtr : σ.trace = 1 := by rw [hσdef, kraus_trace_preserved K u h2, utr]
  have hσ : σ.IsHermitian := σpsd.isHermitian
  have hle := h u upsd utr
  rw [← hσdef, entropy_eigenvalues σ hσ, hu, entropy_diagonal, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← hN] at hle
  have l0 : ∀ i, 0 ≤ hσ.eigenvalues i := σpsd.eigenvalues_nonneg
  have l1 : ∑ i, hσ.eigenvalues i = 1 := by
    have := hσ.trace_eq_sum_eigenvalues
    rw [σtr] at this
    have h' := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    exact Finset.sum_congr rfl fun i _ => rfl
  have hw1 : ∑ _i : n, (1 / N) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; field_simp
  have hmean : ∑ i, (1 / N) • hσ.eigenvalues i = 1 / N := by
    rw [← Finset.smul_sum, l1, smul_eq_mul, mul_one]
  have jensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : n => 1 / N) (p := hσ.eigenvalues) (fun _ _ => by positivity) hw1
    (fun i _ => l0 i)
  have heq : Real.negMulLog (∑ i, (1 / N) • hσ.eigenvalues i)
      = ∑ i, (1 / N) • Real.negMulLog (hσ.eigenvalues i) := by
    apply le_antisymm _ jensen
    rw [hmean, ← Finset.smul_sum, smul_eq_mul]
    have : Real.negMulLog (1 / N) = 1 / N * (N * Real.negMulLog (1 / N)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hall := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff (t := Finset.univ)
    (w := fun _ : n => 1 / N) (p := hσ.eigenvalues) (fun _ _ => by positivity) hw1
    (fun i _ => l0 i)).mp heq
  have hval : ∀ j, hσ.eigenvalues j = 1 / N := fun j => by
    rw [hall j (Finset.mem_univ j), hmean]
  set V : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have s2 : σ = V * Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) * Vᴴ := by
    have := hσ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have s3 : σ = u := by
    rw [s2, hu1]
    simp only [hval]
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, v2]
  have s4 : σ = ((1 / N : ℝ) : ℂ) • ∑ i, K i * (K i)ᴴ := by
    rw [hσdef, hu1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hne : ((1 / N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (one_div_pos.mpr hNpos).ne'
  rw [s4, hu1] at s3
  exact smul_right_injective _ hne s3

/-- Remark after III.09.T02: the decay of the upper of two levels, `K₀ = |0⟩⟨0|`,
`K₁ = |0⟩⟨1|`, keeps the trace and lowers the entropy of the uniform state. -/
theorem decay_lowers_entropy :
    (∑ i, ((![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ
        * (![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i = 1) ∧
    entropy (∑ i, (![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i
        * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        * ((![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ)
      < entropy ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have e1 : (∑ i, (![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i
        * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        * ((![!![1, 0; 0, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ)
        = Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then 1 else 0 : ℝ)) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      norm_num
    have e2 : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      rw [Matrix.smul_one_eq_diagonal]; norm_num
    rw [e1, e2, entropy_diagonal, entropy_diagonal]
    simp only [Fin.sum_univ_two, Real.negMulLog]
    have : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    norm_num
    linarith

/-- III.09.X01: the diagonal of the state `diag(p)` in a new basis, given by a matrix `U`, is
`∑ₐ |U b a|² pₐ`. -/
theorem sudden_change_weights (U : Matrix n n ℂ) (p : n → ℝ) (b : n) :
    (U * Matrix.diagonal (fun a => (p a : ℂ)) * Uᴴ) b b
      = ((∑ a, Complex.normSq (U b a) * p a : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.mul_conj]
  ring

/-- III.09.X01: the state `V diag(p) V†`, with `V` unitary, has the entropy of the weights
`p`. -/
theorem entropy_of_spectral_weights (V : Matrix n n ℂ) (hV : V * Vᴴ = 1) (p : n → ℝ) :
    entropy (V * Matrix.diagonal (fun a => (p a : ℂ)) * Vᴴ) = shannon p := by
  rw [entropy_unitary V _ hV, entropy_diagonal]; rfl

/-- III.09.X01, "can be larger": for the pure state of weights `(1, 0)` and the new basis
`(|0⟩ ± |1⟩)/√2` the new weights are `(1/2, 1/2)`, of entropy `ln 2 > 0`. -/
theorem sudden_change_entropy_larger :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ), U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      shannon p < shannon (fun b => ∑ a, Complex.normSq (U b a) * p a) := by
  set c : ℝ := Real.sqrt (1 / 2) with hc
  have hcc : c * c = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hccC : (c : ℂ) * c = 1 / 2 := by rw [← Complex.ofReal_mul, hcc]; norm_num
  refine ⟨!![(c : ℂ), c; c, -c], ![1, 0], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      linear_combination 2 * hccC
  · intro a; fin_cases a <;> simp
  · simp
  · simp only [shannon, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.normSq_ofReal, Complex.normSq_neg, mul_one, mul_zero,
      add_zero, hcc, Real.negMulLog_one, Real.negMulLog_zero]
    have : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    simp only [Real.negMulLog]
    linarith

end Thermodynamics

section Populations

open AbstractPhysics.AbstractStructure.Statistics

variable {ι : Type*} [Fintype ι]

/-- III.09.C02: when the weights change by jumps, `ṗᵢ = ∑ⱼ (W i j pⱼ − W j i pᵢ)`, the
expression of `entropy_production_nonneg` is the rate of the entropy less `β` times the rate
of heat `Q̇ = ∑ᵢ ṗᵢ Eᵢ`. -/
theorem entropy_production_is_rate (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (p : ℝ → ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 < p t i)
    (hdot : ∀ i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t) :
    HasDerivAt (fun s => shannon (p s) - β * ∑ i, p s i * E i)
      (∑ i, ∑ j, (W i j * p t j - W j i * p t i) * (-Real.log (p t i) - β * E i)) t := by
  have hzero : ∑ i, ∑ j, (W i j * p t j - W j i * p t i) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have hS : HasDerivAt (fun s => ∑ i, Real.negMulLog (p s i))
      (∑ i, (-Real.log (p t i) - 1) * ∑ j, (W i j * p t j - W j i * p t i)) t :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.comp (h₂ := Real.negMulLog) t (Real.hasDerivAt_negMulLog (hp i).ne') (hdot i)
  have hQ : HasDerivAt (fun s => ∑ i, p s i * E i)
      (∑ i, (∑ j, (W i j * p t j - W j i * p t i)) * E i) t :=
    HasDerivAt.fun_sum fun i _ => (hdot i).mul_const (E i)
  have h := hS.sub (hQ.const_mul β)
  unfold shannon
  convert h using 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e : ∀ i, ∑ j, (W i j * p t j - W j i * p t i) * (-Real.log (p t i) - β * E i)
      = ((-Real.log (p t i) - 1) * ∑ j, (W i j * p t j - W j i * p t i)
          - β * ((∑ j, (W i j * p t j - W j i * p t i)) * E i))
        + ∑ j, (W i j * p t j - W j i * p t i) := by
    intro i
    rw [← Finset.sum_mul]
    ring
  simp only [e]
  rw [Finset.sum_add_distrib, hzero, add_zero]

/-- III.09.C02: with rates in detailed balance at `β`, vanishing currents are the equilibrium
weights: `pᵢ = e^{−β Eᵢ} / ∑ⱼ e^{−β Eⱼ}`. -/
theorem vanishing_currents_equilibrium (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i))
    (h : ∀ i j, W i j * p j = W j i * p i) (i : ι) :
    p i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j) := by
  have key : ∀ j, p j = p i * Real.exp (β * E i) * Real.exp (-β * E j) := by
    intro j
    have h1 := congrArg Real.log (h i j)
    rw [Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne'] at h1
    have h2 : Real.log (p j) = Real.log (p i) + β * E i + -β * E j := by
      linarith [hdb i j]
    rw [← Real.exp_log (hp j), h2, Real.exp_add, Real.exp_add, Real.exp_log (hp i)]
  have hs : ∑ j, p j = p i * Real.exp (β * E i) * ∑ j, Real.exp (-β * E j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j
  rw [hp1] at hs
  have hZ : 0 < ∑ j, Real.exp (-β * E j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have hone : Real.exp (-β * E i) * Real.exp (β * E i) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [eq_div_iff hZ.ne']
  linear_combination (-(p i * ∑ j, Real.exp (-β * E j))) * hone - Real.exp (-β * E i) * hs

end Populations

/-! ## Chapter 8: quantum statistical mechanics -/

section Equilibrium

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.AbstractStructure.Statistics
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- III.08.T01, used for the weights of a state: the eigenvalues of a Hermitian matrix of
trace one add to one. -/
theorem eigenvalues_sum_of_trace_one (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) (tρ : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have := hρ.trace_eq_sum_eigenvalues
  rw [tρ] at this
  have h' := congrArg Complex.re this
  simp only [Complex.one_re, Complex.re_sum] at h'
  rw [h']
  exact Finset.sum_congr rfl fun i _ => rfl

/-- III.08.T01 (1): in finite dimension, for a self-adjoint `H` and real `β`, the equilibrium
state `e^{−βH}/Tr e^{−βH}` is positive semidefinite with trace one. -/
theorem gibbs_state [Nonempty m] (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    (gibbs β H).PosSemidef ∧ (gibbs β H).trace = 1 := by
  have v1 : (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have Zp : 0 < ∑ s, Real.exp (-β * hH.eigenvalues s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have g0 : ∀ r, 0 ≤ gw β hH.eigenvalues r := fun r => (div_pos (Real.exp_pos _) Zp).le
  have g1 : ∑ r, gw β hH.eigenvalues r = 1 := by
    simp only [gw]; rw [← Finset.sum_div, div_self Zp.ne']
  rw [gibbs_spectral β H hH]
  constructor
  · apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (g0 i)
  · rw [Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.trace_diagonal]
    exact_mod_cast g1

/-- III.08.T01: the partition function `Tr e^{−βH}` of a self-adjoint matrix is the sum of
`e^{−β E_b}` over its eigenvalues. -/
theorem partition_trace_spectral (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    (NormedSpace.exp ((-β : ℂ) • H)).trace
      = ((∑ s, Real.exp (-β * hH.eigenvalues s) : ℝ) : ℂ) := by
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have s2 : H = V * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have inv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv v2
  have e : NormedSpace.exp ((-β : ℂ) • H)
      = V * Matrix.diagonal (fun r => (Real.exp (-β * hH.eigenvalues r) : ℂ)) * Vᴴ := by
    have a : (-β : ℂ) • H
        = V * Matrix.diagonal (fun k => ((-β * hH.eigenvalues k : ℝ) : ℂ)) * V⁻¹ := by
      rw [inv]; conv_lhs => rw [s2]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 3; ext k; simp
    rw [a, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ v2), Matrix.exp_diagonal, inv]
    congr 3; ext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [e, Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.trace_diagonal]; push_cast; rfl

/-- III.08.T01 (2), the inequality for matrices: in finite dimension, for a self-adjoint `H`,
`β T = 1`, `T ≥ 0` and every state `ρ` (commuting with `H` or not),
`Tr(ρH) − T S(ρ) ≥ −T ln Z` with `Z = Tr e^{−βH}`; here `−S(ρ)` is `Tr(ρ ln ρ)`. The passage
from the matrices to eigenvalues and overlap weights is part of the statement. -/
theorem free_energy_minimum_matrix [Nonempty m] (β T : ℝ) (hT0 : 0 ≤ T) (hT : β * T = 1)
    (H ρ : Matrix m m ℂ) (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1) :
    -T * Real.log (NormedSpace.exp ((-β : ℂ) • H)).trace.re
      ≤ (ρ * H).trace.re - T * entropy ρ := by
  rw [partition_trace_spectral β H hH, Complex.ofReal_re]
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
  have Zp : 0 < ∑ b, Real.exp (-β * E b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have gm := gibbs_minimizes_general Finset.univ Finset.univ p E
    (fun a b => Complex.normSq (A a b)) β T _ hT0 hT rfl Zp
    (fun a _ => hρ.eigenvalues_nonneg a) (eigenvalues_sum_of_trace_one ρ hρ.isHermitian tρ)
    (fun a _ b _ => Complex.normSq_nonneg _) (fun a _ => unitary_row_sum A hAA a)
    (fun b _ => unitary_col_sum A hAA' b)
  rw [hre, entropy_eigenvalues ρ hρ.isHermitian]
  have hS : ∑ a, Real.negMulLog (p a) = -∑ a, p a * Real.log (p a) := by
    simp [Real.negMulLog, Finset.sum_neg_distrib]
  rw [← hp, hS]
  linarith [gm]

omit [DecidableEq m] in
/-- III.08.T02, the converse: in finite dimension, with `E` invertible, a matrix `ρ` with
`Tr(ρ A E B E⁻¹) = Tr(ρ B A)` for all `A`, `B` is a multiple of `E`. -/
theorem kms_converse [DecidableEq m] (E Ei ρ : Matrix m m ℂ) (h1 : E * Ei = 1)
    (h : ∀ A B : Matrix m m ℂ, (ρ * A * (E * B * Ei)).trace = (ρ * B * A).trace) :
    ∃ c : ℂ, ρ = c • E := by
  have h1' : Ei * E = 1 := mul_eq_one_comm.mp h1
  have hB : ∀ B : Matrix m m ℂ, E * B * Ei * ρ = ρ * B := by
    intro B
    rw [← sub_eq_zero,
      ← AbstractPhysics.Unification.FurtherStatements.trace_pairing_separates]
    intro A
    rw [mul_sub, Matrix.trace_sub, sub_eq_zero]
    calc (A * (E * B * Ei * ρ)).trace = ((A * (E * B * Ei)) * ρ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (ρ * (A * (E * B * Ei))).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * A * (E * B * Ei)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * B * A).trace := h A B
      _ = (A * (ρ * B)).trace := Matrix.trace_mul_comm _ _
  have hcomm : ∀ B : Matrix m m ℂ, B * (Ei * ρ) = Ei * ρ * B := by
    intro B
    have : Ei * (E * B * Ei * ρ) = Ei * (ρ * B) := congrArg (fun X => Ei * X) (hB B)
    rw [← Matrix.mul_assoc Ei ρ B] at this
    rw [← this]
    calc B * (Ei * ρ) = (Ei * E) * B * (Ei * ρ) := by rw [h1', Matrix.one_mul]
      _ = Ei * (E * B * Ei * ρ) := by simp only [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := Ei * ρ)).mpr
    fun i j => hcomm _
  refine ⟨c, ?_⟩
  have : ρ = E * (Ei * ρ) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [this, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
    Matrix.mul_one]

/-- III.08.T03, the terms with equal eigenvalues: for `a > 0` the interpolation
`a^{1−u} a^u` has the integral `a` over `[0, 1]`, which is the arithmetic mean of `a` and
`a`. -/
theorem interpolation_equal_levels (a : ℝ) :
    (∫ u in (0 : ℝ)..1, a * Real.exp (u * (Real.log a - Real.log a))) = a ∧ a ≤ (a + a) / 2 := by
  constructor
  · simp
  · linarith

/-- III.08.T05: for two modes with coupling the mean energy is `U = −∂_β ln Z`: the logarithm
of the partition function has the derivative `−(∑ E e^{−βE}) / Z`. -/
theorem two_mode_energy_from_log (e₁ e₂ g β : ℝ) (h1 : 0 < e₁) (h2 : 0 < e₂) (hg : 0 ≤ g)
    (hβ : 0 < β) :
    HasDerivAt
      (fun b : ℝ => Real.log
        (∑' p : ℕ × ℕ, Real.exp (-(b * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2)))))
      (-((∑' p : ℕ × ℕ, (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2)
            * Real.exp (-(β * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2))))
          / ∑' p : ℕ × ℕ, Real.exp (-(β * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2))))) β := by
  have hZ := two_mode_partition_hasDerivAt e₁ e₂ g β h1 h2 hg hβ
  have Zpos : 0 < ∑' p : ℕ × ℕ, Real.exp (-(β * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2))) :=
    (two_mode_partition_summable e₁ e₂ g β h1 h2 hg hβ).tsum_pos
      (fun _ => (Real.exp_pos _).le) (0, 0) (Real.exp_pos _)
  have h := hZ.log Zpos.ne'
  convert h using 1
  simp only [neg_mul, tsum_neg, neg_div]

/-- III.08.T06, from the bounds on `Z` to the bounds on `F = −T ln Z`, `T = 1/β > 0`: if
`Z ≤ Z₀` and `Z ≥ Z₀ e^{−β v}` (with `v` the mean of `V` in the equilibrium state of `H₀`),
then `F₀ ≤ F ≤ F₀ + v`. -/
theorem free_energy_bounds (β Z Z0 v : ℝ) (hβ : 0 < β) (hZ : 0 < Z) (hZ0 : 0 < Z0)
    (h1 : Z ≤ Z0) (h2 : Z0 * Real.exp (-β * v) ≤ Z) :
    -(1 / β) * Real.log Z0 ≤ -(1 / β) * Real.log Z ∧
      -(1 / β) * Real.log Z ≤ -(1 / β) * Real.log Z0 + v := by
  have hb : 0 < 1 / β := one_div_pos.mpr hβ
  have l1 : Real.log Z ≤ Real.log Z0 := Real.log_le_log hZ h1
  have l2 : Real.log Z0 - β * v ≤ Real.log Z := by
    have := Real.log_le_log (mul_pos hZ0 (Real.exp_pos _)) h2
    rw [Real.log_mul hZ0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have hv : 1 / β * (β * v) = v := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left l1 hb.le
    linarith
  · have := mul_le_mul_of_nonneg_left l2 hb.le
    rw [mul_sub, hv] at this
    linarith

/-- III.08.C01 (2), the variance of the occupation of a fermionic mode: with occupations
`0, 1` and `x = β(ε − μ)`, `⟨N²⟩ − ⟨N⟩² = ⟨N⟩ (1 − ⟨N⟩)` with `⟨N⟩ = 1/(eˣ + 1)`. -/
theorem fermi_occupation_variance (x : ℝ) :
    (∑ n ∈ Finset.range 2, (n : ℝ) ^ 2 * Real.exp (-(x * n)))
          / (∑ n ∈ Finset.range 2, Real.exp (-(x * n)))
        - ((∑ n ∈ Finset.range 2, (n : ℝ) * Real.exp (-(x * n)))
          / (∑ n ∈ Finset.range 2, Real.exp (-(x * n)))) ^ 2
      = 1 / (Real.exp x + 1) * (1 - 1 / (Real.exp x + 1)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, neg_zero, Real.exp_zero, zero_add, one_pow, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.exp_neg]
  have hy : 0 < Real.exp x := Real.exp_pos x
  generalize Real.exp x = y at hy
  field_simp

/-- III.08.C01 (3), the second derivative: for a finite system, `β ⟨N⟩`, the first derivative
of `ln Ξ` in `μ`, has the derivative `β² Var(N)`. -/
theorem grand_log_second_deriv {ι : Type*} [Fintype ι] [Nonempty ι] (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt
      (fun x : ℝ => β * ((∑ i, N i * Real.exp (-(β * (E i - x * N i))))
        / ∑ i, Real.exp (-(β * (E i - x * N i)))))
      (β ^ 2 * ((∑ i, N i ^ 2 * Real.exp (-(β * (E i - μ * N i))))
            / ∑ i, Real.exp (-(β * (E i - μ * N i)))
          - ((∑ i, N i * Real.exp (-(β * (E i - μ * N i))))
            / ∑ i, Real.exp (-(β * (E i - μ * N i)))) ^ 2)) μ := by
  have hexp : ∀ i, HasDerivAt (fun x : ℝ => Real.exp (-(β * (E i - x * N i))))
      (Real.exp (-(β * (E i - μ * N i))) * (β * N i)) μ := by
    intro i
    have h00 := ((hasDerivAt_id μ).const_mul (β * N i)).add_const (-(β * E i))
    have h0' : (fun x : ℝ => -(β * (E i - x * N i))) = fun x => β * N i * x + -(β * E i) := by
      funext x; ring
    have h0 : HasDerivAt (fun x : ℝ => -(β * (E i - x * N i))) (β * N i) μ := by
      rw [h0']; simpa using h00
    exact h0.exp
  have Zpos : 0 < ∑ i, Real.exp (-(β * (E i - μ * N i))) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hnum : HasDerivAt (fun x : ℝ => ∑ i, N i * Real.exp (-(β * (E i - x * N i))))
      (∑ i, N i * (Real.exp (-(β * (E i - μ * N i))) * (β * N i))) μ :=
    HasDerivAt.fun_sum fun i _ => (hexp i).const_mul (N i)
  have hden : HasDerivAt (fun x : ℝ => ∑ i, Real.exp (-(β * (E i - x * N i))))
      (∑ i, Real.exp (-(β * (E i - μ * N i))) * (β * N i)) μ :=
    HasDerivAt.fun_sum fun i _ => hexp i
  have h := (hnum.div hden Zpos.ne').const_mul β
  convert h using 1
  have e1 : ∑ i, N i * (Real.exp (-(β * (E i - μ * N i))) * (β * N i))
      = β * ∑ i, N i ^ 2 * Real.exp (-(β * (E i - μ * N i))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, Real.exp (-(β * (E i - μ * N i))) * (β * N i)
      = β * ∑ i, N i * Real.exp (-(β * (E i - μ * N i))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  generalize (∑ i, N i ^ 2 * Real.exp (-(β * (E i - μ * N i)))) = S2
  generalize (∑ i, N i * Real.exp (-(β * (E i - μ * N i)))) = S1
  generalize (∑ i, Real.exp (-(β * (E i - μ * N i)))) = Z at Zpos
  field_simp

/-- Remark after III.08.T07: the levels `ε_j = ln j`, `j ≥ 2`, have finitely many members in
every window, and `∑ e^{−β ε_j}` diverges for `β ≤ 1`. -/
theorem log_levels_partition_diverges (β : ℝ) (hβ : β ≤ 1) :
    (∀ E : ℝ, {j : ℕ | Real.log ((j : ℝ) + 2) ≤ E}.Finite) ∧
      ¬ Summable (fun j : ℕ => Real.exp (-β * Real.log ((j : ℝ) + 2))) := by
  constructor
  · intro E
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range (⌈Real.exp E⌉₊ + 1)))
    intro j hj
    have h1 : (j : ℝ) + 2 ≤ Real.exp E := by
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      calc (j : ℝ) + 2 = Real.exp (Real.log ((j : ℝ) + 2)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp E := Real.exp_le_exp.mpr hj
    have h2 : (j : ℝ) ≤ ⌈Real.exp E⌉₊ := by linarith [Nat.le_ceil (Real.exp E)]
    have h3 : j ≤ ⌈Real.exp E⌉₊ := by exact_mod_cast h2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro hs
    have e : ∀ j : ℕ, Real.exp (-β * Real.log ((j : ℝ) + 2)) = 1 / ((j + 2 : ℕ) : ℝ) ^ β := by
      intro j
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      rw [Nat.cast_add, Nat.cast_ofNat, Real.rpow_def_of_pos hpos, one_div, ← Real.exp_neg]
      congr 1
      ring
    have hs' : Summable (fun j : ℕ => 1 / ((j + 2 : ℕ) : ℝ) ^ β) :=
      hs.congr fun j => e j
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ β) 2).mp hs'
    exact absurd (Real.summable_one_div_nat_rpow.mp this) (not_lt.mpr hβ)

end Equilibrium

/-! ## Chapter 3: measurement -/

section Measurement

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] in
/-- III.03.T01 (3), the trace against a matrix of rank one: `Tr(a bᵀ M) = b ⬝ M a`. -/
theorem trace_vecMulVec_mul (a b : n → ℂ) (M : Matrix n n ℂ) :
    (vecMulVec a b * M).trace = b ⬝ᵥ M *ᵥ a := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

omit [DecidableEq n] in
/-- III.03.T01 (3): for a vector state `ψ` and a self-adjoint projection `P`, the weight is a
squared norm, `Tr(ψψ† P) = ⟨Pψ, Pψ⟩ = ‖Pψ‖²`. -/
theorem projection_weight_squared_norm (ψ : n → ℂ) (P : Matrix n n ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) :
    (vecMulVec ψ (star ψ) * P).trace = star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) := by
  rw [trace_vecMulVec_mul, Matrix.star_mulVec, hP, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hP2]

omit [DecidableEq n] in
/-- III.03.T01 (3): for a unit vector `e` of an orthonormal basis the weight of its projection
`e e†` in the vector state `ψ` is `|⟨e, ψ⟩|²`. -/
theorem basis_weight_squared_overlap (ψ e : n → ℂ) :
    (vecMulVec ψ (star ψ) * vecMulVec e (star e)).trace
      = (Complex.normSq (star e ⬝ᵥ ψ) : ℂ) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    Matrix.star_dotProduct, dotProduct_comm ψ (star e), Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self]

omit [DecidableEq n] in
/-- III.03.T05, the value for a projection of rank one: for a unit vector `ψ`, its projection
`S = ψψ†` and a unitary `U`, `Tr[(S − U S U†)²] = 2 − 2 |⟨ψ, Uψ⟩|²`. -/
theorem projector_distance_rank_one [DecidableEq n] (ψ : n → ℂ) (U : Matrix n n ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hU : Uᴴ * U = 1) :
    ((vecMulVec ψ (star ψ) - U * vecMulVec ψ (star ψ) * Uᴴ)ᴴ
        * (vecMulVec ψ (star ψ) - U * vecMulVec ψ (star ψ) * Uᴴ)).trace
      = 2 - 2 * (Complex.normSq (star ψ ⬝ᵥ U *ᵥ ψ) : ℂ) := by
  have hS : (vecMulVec ψ (star ψ))ᴴ = vecMulVec ψ (star ψ) := by
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  rw [projector_distance _ U hS hU]
  have e1 : (vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ)).trace = 1 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, hψ, one_smul,
      dotProduct_comm, hψ]
  have e2 : (vecMulVec ψ (star ψ) * (U * vecMulVec ψ (star ψ) * Uᴴ)).trace
      = (Complex.normSq (star ψ ⬝ᵥ U *ᵥ ψ) : ℂ) := by
    have e3 : U * vecMulVec ψ (star ψ) * Uᴴ = vecMulVec (U *ᵥ ψ) (star (U *ᵥ ψ)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
    rw [e3, basis_weight_squared_overlap, Matrix.star_dotProduct, Complex.star_def,
      Complex.normSq_conj]
  rw [e1, e2]
  ring

/-- Remark after III.03.C02: the reduction of the whole coupled matrix to the system, without
selection, is `∑ₐ Pₐ ρ Pₐ`. -/
theorem nonselective_reduction (c : n → m) (ρ : Matrix n n ℂ) :
    partialTrace (fun p q : n × m => if c p.1 = p.2 ∧ c q.1 = q.2 then ρ p.1 q.1 else 0)
      = ∑ a, Matrix.diagonal (fun i => if c i = a then (1 : ℂ) else 0) * ρ
          * Matrix.diagonal (fun i => if c i = a then (1 : ℂ) else 0) := by
  ext i j
  simp only [partialTrace, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : c i = a <;> by_cases h2 : c j = a <;> simp [h1, h2]

end Measurement

/-! ## Chapter 4: composite systems and entanglement -/

section Composite

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory

/-- III.04.X01, the whole is pure: the vector with components `c` on the two diagonal pairs,
`c² = 1/2`, is a unit vector. -/
theorem diagonal_pair_unit_vector (c : ℝ) (hc : c * c = 1 / 2) :
    ∑ i : Fin 2, ∑ j : Fin 2, (if i = j then c else 0) ^ 2 = 1 := by
  simp
  nlinarith

/-- III.04.X01, each part is mixed: one half of the identity on two components is the
projection `v v†` of no vector. -/
theorem half_identity_not_pure :
    ¬ ∃ v : Fin 2 → ℂ, (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = vecMulVec v (star v) := by
  rintro ⟨v, h⟩
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [vecMulVec_apply] at h00 h01 h11
  rcases h01 with h0 | h1
  · rw [h0] at h00; simp at h00
  · rw [h1] at h11; simp at h11

section Rank

variable {n m : Type*} [Fintype n] [Fintype m]

/-- III.04.T03: a vector of two parts is a product `aᵢ bⱼ` exactly when its matrix of
coefficients has rank at most one. With `product_iff_minors` this is the vanishing of the
two-by-two minors. -/
theorem product_iff_rank_le_one (ψ : n → m → ℂ) :
    (∃ a : n → ℂ, ∃ b : m → ℂ, ∀ i j, ψ i j = a i * b j) ↔ (Matrix.of ψ).rank ≤ 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    have : Matrix.of ψ = vecMulVec a b := by
      ext i j; simp [vecMulVec_apply, h]
    rw [this]
    exact Matrix.rank_vecMulVec_le a b
  · intro h
    rw [← Matrix.finrank_span_range_row] at h
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
    have hrow : ∀ i, ∃ c : ℂ, c • v = ⟨(Matrix.of ψ).row i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
      fun i => hv _
    choose a ha using hrow
    refine ⟨a, v.1, fun i j => ?_⟩
    have := congrArg (fun w : Submodule.span ℂ (Set.range (Matrix.of ψ).row) => w.1 j) (ha i)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm

end Rank

/-- III.04.T05: the correlation element `C = A₁(B₁+B₂) + A₂(B₁−B₂)` of self-adjoint elements,
those of one part commuting with those of the other, is self-adjoint. -/
theorem chsh_selfadjoint {A : Type*} [Ring A] [StarRing A] (A₁ A₂ B₁ B₂ : A)
    (hA₁ : star A₁ = A₁) (hA₂ : star A₂ = A₂) (hB₁ : star B₁ = B₁) (hB₂ : star B₂ = B₂)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    star (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) = A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂) := by
  simp only [star_add, star_mul, star_sub, hA₁, hA₂, hB₁, hB₂, mul_add,
    mul_sub, h11, h12, h21, h22]

section Bound

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.04.T05, the bound `2√2` for matrices, upper half: for self-adjoint `Aᵢ`, `Bⱼ` with
squares one, each `Aᵢ` commuting with each `Bⱼ`, and every state `ρ`,
`Re Tr(ρ C) ≤ 2√2`. -/
theorem chsh_matrix_upper (A₁ A₂ B₁ B₂ ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (sA₁ : A₁ᴴ = A₁) (sA₂ : A₂ᴴ = A₂) (sB₁ : B₁ᴴ = B₁) (sB₂ : B₂ᴴ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h₁₁ : A₁ * B₁ = B₁ * A₁) (h₁₂ : A₁ * B₂ = B₂ * A₁)
    (h₂₁ : A₂ * B₁ = B₁ * A₂) (h₂₂ : A₂ * B₂ = B₂ * A₂) :
    (ρ * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))).trace.re ≤ 2 * Real.sqrt 2 := by
  set r : ℝ := Real.sqrt 2 with hr
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have id := AbstractPhysics.Unification.FurtherStatements.two_pairs_sharp_identity
    A₁ A₂ B₁ B₂ r hrr hA₁ hA₂ hB₁ hB₂ h₁₁ h₁₂ h₂₁ h₂₂
  have s1 : (r • A₁ - (B₁ + B₂))ᴴ = r • A₁ - (B₁ + B₂) := by
    rw [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, sA₁, sB₁, sB₂, star_trivial]
  have s2 : (r • A₂ - (B₁ - B₂))ᴴ = r • A₂ - (B₁ - B₂) := by
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, sA₂, sB₁, sB₂, star_trivial]
  have n1 := effect_weight_nonneg ρ (r • A₁ - (B₁ + B₂)) hρ
  have n2 := effect_weight_nonneg ρ (r • A₂ - (B₁ - B₂)) hρ
  rw [s1] at n1
  rw [s2] at n2
  have hsum : (ρ * ((r • A₁ - (B₁ + B₂)) * (r • A₁ - (B₁ + B₂)))).trace
      + (ρ * ((r • A₂ - (B₁ - B₂)) * (r • A₂ - (B₁ - B₂)))).trace
      = ((8 : ℝ) : ℂ)
        - ((2 * r : ℝ) : ℂ) * (ρ * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, id, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one,
      tρ, Complex.real_smul, Complex.real_smul, mul_one]
  have h0 : 0 ≤ ((8 : ℝ) : ℂ)
      - ((2 * r : ℝ) : ℂ) * (ρ * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))).trace := by
    rw [← hsum]; exact add_nonneg n1 n2
  have h0re := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0re
  nlinarith

/-- III.04.T05, the bound `2√2` for matrices: `|Re Tr(ρ C)| ≤ 2√2` for every state; with `C`
self-adjoint the mean `Tr(ρ C)` is real. -/
theorem chsh_matrix_bound (A₁ A₂ B₁ B₂ ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (sA₁ : A₁ᴴ = A₁) (sA₂ : A₂ᴴ = A₂) (sB₁ : B₁ᴴ = B₁) (sB₂ : B₂ᴴ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h₁₁ : A₁ * B₁ = B₁ * A₁) (h₁₂ : A₁ * B₂ = B₂ * A₁)
    (h₂₁ : A₂ * B₁ = B₁ * A₂) (h₂₂ : A₂ * B₂ = B₂ * A₂) :
    |(ρ * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))).trace.re| ≤ 2 * Real.sqrt 2 := by
  rw [abs_le]
  constructor
  · have h := chsh_matrix_upper (-A₁) (-A₂) B₁ B₂ ρ hρ tρ (by rw [conjTranspose_neg, sA₁])
      (by rw [conjTranspose_neg, sA₂]) sB₁ sB₂ (by rw [neg_mul_neg, hA₁]) (by rw [neg_mul_neg, hA₂])
      hB₁ hB₂ (by rw [neg_mul, mul_neg, h₁₁]) (by rw [neg_mul, mul_neg, h₁₂])
      (by rw [neg_mul, mul_neg, h₂₁]) (by rw [neg_mul, mul_neg, h₂₂])
    have e : ρ * (-A₁ * (B₁ + B₂) + -A₂ * (B₁ - B₂))
        = -(ρ * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))) := by
      rw [neg_mul, neg_mul, ← neg_add, Matrix.mul_neg]
    rw [e, Matrix.trace_neg, Complex.neg_re] at h
    linarith
  · exact chsh_matrix_upper A₁ A₂ B₁ B₂ ρ hρ tρ sA₁ sA₂ sB₁ sB₂ hA₁ hA₂ hB₁ hB₂ h₁₁ h₁₂ h₂₁ h₂₂

end Bound

/-- Remark after III.04.T05: in a product vector state the mean of `C` is
`a₁(b₁+b₂) + a₂(b₁−b₂)` with means of modulus at most one, and this is at most two in
modulus. -/
theorem product_state_correlation_bound (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1) : |a₁ * (b₁ + b₂) + a₂ * (b₁ - b₂)| ≤ 2 := by
  have h1 : |a₁ * (b₁ + b₂)| ≤ |b₁ + b₂| := by
    rw [abs_mul]; nlinarith [abs_nonneg (b₁ + b₂), abs_nonneg a₁]
  have h2 : |a₂ * (b₁ - b₂)| ≤ |b₁ - b₂| := by
    rw [abs_mul]; nlinarith [abs_nonneg (b₁ - b₂), abs_nonneg a₂]
  have h3 : |b₁ + b₂| + |b₁ - b₂| ≤ 2 := by
    obtain ⟨l1, u1⟩ := abs_le.mp hb₁
    obtain ⟨l2, u2⟩ := abs_le.mp hb₂
    rcases abs_cases (b₁ + b₂) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (b₁ - b₂) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;> linarith
  calc |a₁ * (b₁ + b₂) + a₂ * (b₁ - b₂)| ≤ |a₁ * (b₁ + b₂)| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- Remark after III.04.T05, convexity: a mixture of product states, with weights `w ≥ 0` of
sum one, has a mean of `C` of modulus at most two. -/
theorem separable_correlation_bound {κ : Type*} [Fintype κ] (w a₁ a₂ b₁ b₂ : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ha₁ : ∀ k, |a₁ k| ≤ 1) (ha₂ : ∀ k, |a₂ k| ≤ 1)
    (hb₁ : ∀ k, |b₁ k| ≤ 1) (hb₂ : ∀ k, |b₂ k| ≤ 1) :
    |∑ k, w k * (a₁ k * (b₁ k + b₂ k) + a₂ k * (b₁ k - b₂ k))| ≤ 2 := by
  calc |∑ k, w k * (a₁ k * (b₁ k + b₂ k) + a₂ k * (b₁ k - b₂ k))|
      ≤ ∑ k, |w k * (a₁ k * (b₁ k + b₂ k) + a₂ k * (b₁ k - b₂ k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * 2 := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hw k)]
        exact mul_le_mul_of_nonneg_left
          (product_state_correlation_bound _ _ _ _ (ha₁ k) (ha₂ k) (hb₁ k) (hb₂ k)) (hw k)
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

section Compression

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.04.T07, the step that uses the adjoint: for a self-adjoint `H` and a self-adjoint
projection `P`, if `P H² P = (P H P)²` then `(1 − P) H P = 0`, and `P` commutes with `H`. -/
theorem compression_commutes_of_second_order (P H : Matrix n n ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) (hH : Hᴴ = H) (h : P * H * H * P = (P * H * P) * (P * H * P)) :
    (1 - P) * H * P = 0 ∧ P * H = H * P := by
  have h2 := AbstractPhysics.Unification.FurtherStatements.compression_second_order P H hP2
  rw [h, sub_self] at h2
  have hq : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]; simp
  have hX : ((1 - P) * H * P)ᴴ * ((1 - P) * H * P) = P * H * (1 - P) * H * P := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, hH]
    calc P * (H * (1 - P)) * ((1 - P) * H * P) = P * H * ((1 - P) * (1 - P)) * H * P := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq]
  have hzero : (1 - P) * H * P = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, hX, ← h2]
  have hHP : H * P = P * H * P := by
    have := hzero
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this
  refine ⟨hzero, ?_⟩
  have hPH : P * H = P * H * P := by
    have := congrArg conjTranspose hHP
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hP, hH, ← Matrix.mul_assoc]
      at this
    exact this
  rw [hPH, ← hHP]

end Compression

end Composite

section Values

open Matrix

/-- III.04.T05, the value `14/5`: in the state of III.04.X01 (the vector with components `c`
on the two diagonal pairs, `c² = 1/2`), with `A₁ = σ_z`, `A₂ = σ_x` on the first part and
`B₁,₂ = (4σ_z ± 3σ_x)/5` on the second, the mean of `C` is `14/5`. -/
theorem chsh_value_fourteen_fifths (c : ℝ) (hc : c * c = 1 / 2) :
    star (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (c : ℂ) else 0)
      ⬝ᵥ (kroneckerMap (· * ·) (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) 1
            * (kroneckerMap (· * ·) 1 (!![4 / 5, 3 / 5; 3 / 5, -4 / 5] : Matrix (Fin 2) (Fin 2) ℂ)
              + kroneckerMap (· * ·) 1 (!![4 / 5, -3 / 5; -3 / 5, -4 / 5] : Matrix (Fin 2) (Fin 2) ℂ))
          + kroneckerMap (· * ·) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1
            * (kroneckerMap (· * ·) 1 (!![4 / 5, 3 / 5; 3 / 5, -4 / 5] : Matrix (Fin 2) (Fin 2) ℂ)
              - kroneckerMap (· * ·) 1 (!![4 / 5, -3 / 5; -3 / 5, -4 / 5] : Matrix (Fin 2) (Fin 2) ℂ)))
        *ᵥ (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (c : ℂ) else 0)
      = 14 / 5 := by
  have hC : (c : ℂ) * c = 1 / 2 := by rw [← Complex.ofReal_mul, hc]; norm_num
  simp [dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  linear_combination (28 / 5 : ℂ) * hC

/-- III.04.T05, the bound is reached: in the same state, with `A₁ = σ_z`, `A₂ = σ_x` and
`B₁,₂ = (σ_z ± σ_x)/√2` (entries `s = 1/√2`), the mean of `C` is `2√2`. -/
theorem chsh_value_attained (c s : ℝ) (hc : c * c = 1 / 2) (hs : s * s = 1 / 2) (hs0 : 0 < s) :
    star (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (c : ℂ) else 0)
      ⬝ᵥ (kroneckerMap (· * ·) (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) 1
            * (kroneckerMap (· * ·) 1 (!![(s : ℂ), s; s, -s] : Matrix (Fin 2) (Fin 2) ℂ)
              + kroneckerMap (· * ·) 1 (!![(s : ℂ), -s; -s, -s] : Matrix (Fin 2) (Fin 2) ℂ))
          + kroneckerMap (· * ·) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1
            * (kroneckerMap (· * ·) 1 (!![(s : ℂ), s; s, -s] : Matrix (Fin 2) (Fin 2) ℂ)
              - kroneckerMap (· * ·) 1 (!![(s : ℂ), -s; -s, -s] : Matrix (Fin 2) (Fin 2) ℂ)))
        *ᵥ (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (c : ℂ) else 0)
      = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  have hC : (c : ℂ) * c = 1 / 2 := by rw [← Complex.ofReal_mul, hc]; norm_num
  have hsq : Real.sqrt 2 = 2 * s := by
    have h2 : (2 * s) ^ 2 = 2 := by nlinarith
    calc Real.sqrt 2 = Real.sqrt ((2 * s) ^ 2) := by rw [h2]
      _ = 2 * s := Real.sqrt_sq (by linarith)
  rw [hsq]
  simp [dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  linear_combination (8 * (s : ℂ)) * hC

/-- III.04.C01, two two-component systems: with `J_k = (σ_k ⊗ 1 + 1 ⊗ σ_k)/2` and
`C = ∑ J_k²`, the invariant satisfies `C (C − 2) = 0` (its values are `0` and `2`), and the
projection on the total label one, `C/2`, is `3/4 + (1/4) ∑ σ_k ⊗ σ_k`; its mean in a state is
the displayed weight. -/
theorem two_spin_invariant :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
    let J : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k =>
      (1 / 2 : ℂ) • (kroneckerMap (· * ·) (σ k) 1 + kroneckerMap (· * ·) 1 (σ k))
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ k, J k * J k
    (C - (0 : ℂ) • 1) * (C - (2 : ℂ) • 1) = 0 ∧
      ((2 : ℂ) - 0)⁻¹ • (C - (0 : ℂ) • 1)
        = (3 / 4 : ℂ) • 1 + (1 / 4 : ℂ) • ∑ k, kroneckerMap (· * ·) (σ k) (σ k) := by
  intro σ J C
  have hC : C = (3 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • ∑ k, kroneckerMap (· * ·) (σ k) (σ k) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [C, J, σ, Fin.sum_univ_three, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp <;> ring_nf
  constructor
  · rw [hC]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [σ, Fin.sum_univ_three, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp
  · rw [hC]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [σ, Fin.sum_univ_three] <;> ring_nf

end Values

/-! ## Chapter 1: abstract quantum structures and numbers -/

section StateSpace

open AbstractPhysics.AbstractStructure.Statistics

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Remark after III.01.T01: the action `[y] ↦ [a y]` of an element on classes is well
defined: if `y` is null, so is `a y`. -/
theorem action_well_defined (s : State A) (a y : A) (hy : s.toHilbert y = 0) :
    s.toHilbert (a * y) = 0 := by
  have h := s.inner_mul_left a (a * y) y
  rw [hy, inner_zero_right] at h
  exact inner_self_eq_zero.mp h

/-- Remark after III.01.T01: two elements of one class are carried to one class. -/
theorem action_respects_classes (s : State A) (a y y' : A)
    (h : s.toHilbert y = s.toHilbert y') : s.toHilbert (a * y) = s.toHilbert (a * y') := by
  have h0 : s.toHilbert (y - y') = 0 := by rw [map_sub, h, sub_self]
  have h1 := action_well_defined s a (y - y') h0
  rw [mul_sub, map_sub, sub_eq_zero] at h1
  exact h1

end StateSpace

section JointLabels

variable {K R ι κ : Type*} [Field K] [Ring R] [Algebra K R] [Fintype ι] [Fintype κ]

/-- III.01.T02 (1), first step: if `A = ∑ aᵢ Pᵢ` with distinct values `aᵢ` and complementary
projections `Pᵢ` (they annihilate one another and add to the identity), every element that
commutes with `A` commutes with every `Pᵢ`. -/
theorem commutes_with_spectral_projection (P : ι → R) (a : ι → K) (ha : Function.Injective a)
    (hsum : ∑ i, P i = 1) (horth : ∀ i k, i ≠ k → P i * P k = 0) (T : R)
    (hT : T * ∑ i, a i • P i = (∑ i, a i • P i) * T) (k : ι) : T * P k = P k * T := by
  have idem : ∀ i, P i * P i = P i := fun i => by
    have h := congrArg (fun X => P i * X) hsum
    simp only [Finset.mul_sum, mul_one] at h
    rw [Finset.sum_eq_single i (fun k _ hk => horth i k hk.symm) (by simp)] at h
    exact h
  have PA : ∀ i, P i * ∑ l, a l • P l = a i • P i := fun i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, idem]
    · intro l _ hl; rw [mul_smul_comm, horth i l hl.symm, smul_zero]
    · simp
  have AP : ∀ i, (∑ l, a l • P l) * P i = a i • P i := fun i => by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, idem]
    · intro l _ hl; rw [smul_mul_assoc, horth l i hl, smul_zero]
    · simp
  have key : ∀ i l, i ≠ l → P i * T * P l = 0 := by
    intro i l hil
    have e1 : P i * (T * ∑ j, a j • P j) * P l = a l • (P i * T * P l) := by
      rw [mul_assoc, mul_assoc T, AP, mul_smul_comm, mul_smul_comm, mul_assoc]
    have e2 : P i * ((∑ j, a j • P j) * T) * P l = a i • (P i * T * P l) := by
      rw [← mul_assoc, PA, smul_mul_assoc, smul_mul_assoc]
    rw [hT, e2] at e1
    have e3 : (a i - a l) • (P i * T * P l) = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr fun h => hil (ha h))
  have l1 : T * P k = P k * T * P k := by
    calc T * P k = (∑ i, P i) * T * P k := by rw [hsum, one_mul]
      _ = ∑ i, P i * T * P k := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = P k * T * P k := Finset.sum_eq_single k (fun i _ hi => key i k hi) (by simp)
  have l2 : P k * T = P k * T * P k := by
    calc P k * T = P k * T * ∑ i, P i := by rw [hsum, mul_one]
      _ = ∑ i, P k * T * P i := by rw [Finset.mul_sum]
      _ = P k * T * P k := Finset.sum_eq_single k (fun i _ hi => key k i hi.symm) (by simp)
  exact l1.trans l2.symm

/-- III.01.T02 (1): if `A = ∑ aᵢ Pᵢ` and `B = ∑ bⱼ Qⱼ`, with distinct values and complementary
projections, commute, then every `Pᵢ` commutes with every `Qⱼ`. This is the hypothesis of the
statements on joint projections. -/
theorem spectral_projections_commute (P : ι → R) (Q : κ → R) (a : ι → K) (b : κ → K)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1)
    (oP : ∀ i k, i ≠ k → P i * P k = 0) (oQ : ∀ j l, j ≠ l → Q j * Q l = 0)
    (hAB : (∑ i, a i • P i) * (∑ j, b j • Q j) = (∑ j, b j • Q j) * (∑ i, a i • P i))
    (i : ι) (j : κ) : P i * Q j = Q j * P i := by
  have h1 : (∑ j, b j • Q j) * P i = P i * ∑ j, b j • Q j :=
    commutes_with_spectral_projection P a ha hP oP _ hAB.symm i
  exact commutes_with_spectral_projection Q b hb hQ oQ (P i) h1.symm j

omit [Fintype κ] in
/-- III.01.T02 (2), powers: for `A = ∑ aᵢ Pᵢ` with complementary projections,
`Aʳ = ∑ aᵢʳ Pᵢ`. -/
theorem spectral_pow (P : ι → R) (a : ι → K) (hsum : ∑ i, P i = 1)
    (horth : ∀ i k, i ≠ k → P i * P k = 0) (r : ℕ) :
    (∑ i, a i • P i) ^ r = ∑ i, a i ^ r • P i := by
  have idem : ∀ i, P i * P i = P i := fun i => by
    have h := congrArg (fun X => P i * X) hsum
    simp only [Finset.mul_sum, mul_one] at h
    rw [Finset.sum_eq_single i (fun k _ hk => horth i k hk.symm) (by simp)] at h
    exact h
  induction r with
  | zero => simp [hsum]
  | succ r ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, idem, pow_succ]
    · intro l _ hl; rw [smul_mul_smul_comm, horth i l hl.symm, smul_zero]
    · simp

/-- III.01.T02 (2), a monomial in `A` and `B`: `Aʳ Bˢ = ∑ᵢⱼ aᵢʳ bⱼˢ Pᵢ Qⱼ`. Every polynomial
in the commuting `A`, `B` is a finite combination of such monomials. -/
theorem joint_monomial (P : ι → R) (Q : κ → R) (a : ι → K) (b : κ → K)
    (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1)
    (oP : ∀ i k, i ≠ k → P i * P k = 0) (oQ : ∀ j l, j ≠ l → Q j * Q l = 0) (r s : ℕ) :
    (∑ i, a i • P i) ^ r * (∑ j, b j • Q j) ^ s
      = ∑ i, ∑ j, (a i ^ r * b j ^ s) • (P i * Q j) := by
  rw [spectral_pow P a hP oP, spectral_pow Q b hQ oQ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_mul_smul_comm _ _ _ _

end JointLabels

section JointWeights

open Matrix

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

/-- III.01.T02 (2), the mean of a monomial: `Tr(ρ Aʳ Bˢ) = ∑ᵢⱼ aᵢʳ bⱼˢ wᵢⱼ` with the weights
`wᵢⱼ = Tr(ρ Pᵢ Qⱼ)`; by linearity the mean of every polynomial in `A`, `B` is read from the
weights. -/
theorem joint_monomial_expectation (P : ι → Matrix n n ℂ) (Q : κ → Matrix n n ℂ) (a : ι → ℂ)
    (b : κ → ℂ) (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1)
    (oP : ∀ i k, i ≠ k → P i * P k = 0) (oQ : ∀ j l, j ≠ l → Q j * Q l = 0)
    (ρ : Matrix n n ℂ) (r s : ℕ) :
    (ρ * ((∑ i, a i • P i) ^ r * (∑ j, b j • Q j) ^ s)).trace
      = ∑ i, ∑ j, a i ^ r * b j ^ s * (ρ * (P i * Q j)).trace := by
  rw [joint_monomial P Q a b hP hQ oP oQ, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- III.01.T02 (2): the weights `wᵢⱼ = Tr(ρ Pᵢ Qⱼ)` of a state add to one. -/
theorem joint_weights_sum_one (P : ι → Matrix n n ℂ) (Q : κ → Matrix n n ℂ)
    (hP : ∑ i, P i = 1) (hQ : ∑ j, Q j = 1) (ρ : Matrix n n ℂ) (tρ : ρ.trace = 1) :
    ∑ i, ∑ j, (ρ * (P i * Q j)).trace = 1 := by
  have h : ∑ i, ∑ j, P i * Q j = 1 := by
    simp only [← Finset.mul_sum, hQ, mul_one, hP]
  have e : ∑ i, ∑ j, (ρ * (P i * Q j)).trace = (ρ * ∑ i, ∑ j, P i * Q j).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
  rw [e, h, Matrix.mul_one, tρ]

omit [DecidableEq n] in
/-- III.01.T02 (2): the product of two commuting self-adjoint projections is a self-adjoint
projection, so that the positivity of a weight applies to `Pᵢ Qⱼ`. -/
theorem joint_projection_selfadjoint (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q) (hc : P * Q = Q * P) :
    (P * Q)ᴴ = P * Q ∧ (P * Q) * (P * Q) = P * Q := by
  constructor
  · rw [Matrix.conjTranspose_mul, hP, hQ, hc]
  · calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [hc]
      _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hP2, hQ2]

end JointWeights

section Directions

open Matrix AbstractPhysics.AbstractStructure.Action

/-- III.01.X01: two unit directions whose vector product vanishes are parallel or opposite;
so for directions neither parallel nor opposite `u × v ≠ 0`. -/
theorem cross_eq_zero_unit (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (h : u ⨯₃ v = 0) : u = v ∨ u = -v := by
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at c0 c1 c2
  simp only [dotProduct, Fin.sum_univ_three] at hu hv
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := ⟨_, rfl⟩
  have k0 : u 0 = t * v 0 := by linear_combination v 1 * c2 - v 2 * c1 - u 0 * hv - v 0 * ht
  have k1 : u 1 = t * v 1 := by linear_combination v 2 * c0 - v 0 * c2 - u 1 * hv - v 1 * ht
  have k2 : u 2 = t * v 2 := by linear_combination v 0 * c1 - v 1 * c0 - u 2 * hv - v 2 * ht
  have ht2 : t * t = 1 := by
    linear_combination hu - t ^ 2 * hv - (u 0 + t * v 0) * k0 - (u 1 + t * v 1) * k1
      - (u 2 + t * v 2) * k2
  rcases mul_self_eq_one_iff.mp ht2 with h1 | h1
  · left
    funext i
    fin_cases i <;> simp [k0, k1, k2, h1]
  · right
    funext i
    fin_cases i <;> simp [k0, k1, k2, h1]

/-- III.01.X01: the two readings of one two-component system along directions `u`, `v` with
`u × v ≠ 0` have no common eigenvector. -/
theorem no_common_eigenvector (u v : Fin 3 → ℝ) (h : u ⨯₃ v ≠ 0) (ψ : Fin 2 → ℂ) (a b : ℂ)
    (hu : dirMatrix u *ᵥ ψ = a • ψ) (hv : dirMatrix v *ᵥ ψ = b • ψ) : ψ = 0 := by
  have hc : (dirMatrix u * dirMatrix v - dirMatrix v * dirMatrix u) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hv,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_smul, smul_smul, mul_comm, sub_self]
  rw [dirMatrix_bracket, Matrix.smul_mulVec] at hc
  have h1 : dirMatrix (u ⨯₃ v) *ᵥ ψ = 0 :=
    (smul_eq_zero.mp hc).resolve_left (by simp)
  have h2 : (dirMatrix (u ⨯₃ v) * dirMatrix (u ⨯₃ v)) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  rw [dirMatrix_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have hne : ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) : ℝ) ≠ 0 := fun h0 => h (dotProduct_self_eq_zero.mp h0)
  exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast hne)

end Directions

section BoundedCost

/-- Remark after III.01.C01: for the bounded cost `w_k = k²/(1 + k²)` every level lies below
one, so infinitely many levels lie in one window. -/
theorem bounded_cost_window :
    (∀ k : ℤ, (k : ℝ) ^ 2 / (1 + (k : ℝ) ^ 2) < 1) ∧
      {k : ℤ | (k : ℝ) ^ 2 / (1 + (k : ℝ) ^ 2) ≤ 1}.Infinite := by
  have h : ∀ k : ℤ, (k : ℝ) ^ 2 / (1 + (k : ℝ) ^ 2) < 1 := by
    intro k
    have hpos : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
    rw [div_lt_one hpos]
    linarith
  refine ⟨h, ?_⟩
  have : {k : ℤ | (k : ℝ) ^ 2 / (1 + (k : ℝ) ^ 2) ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun k => (h k).le
  rw [this]
  exact Set.infinite_univ

end BoundedCost

/-! ## Chapter 5: many-body theory -/

section Occupations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- III.05.T07, occupations restricted to `0, 1`: the sum over all occupation patterns of the
products `∏ r_a^{n_a}` is `∏ (1 + r_a)`, with no condition on the `r_a`. -/
theorem restricted_occupation_sum (r : ι → ℝ) :
    ∑ n : ι → Fin 2, ∏ a, r a ^ (n a : ℕ) = ∏ a, (1 + r a) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin 2)))
    (fun a (k : Fin 2) => r a ^ (k : ℕ))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [Fin.sum_univ_two]

/-- III.05.T07, one mode with unrestricted occupation and weights `(1 − r) rⁿ`: the second
moment of the occupation is `r (1 + r)/(1 − r)²`. -/
theorem bose_second_moment (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ((1 - r) * r ^ n)) (r * (1 + r) / (1 - r) ^ 2) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have g2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have g1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have g0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hr
  have h := (((g2.mul_left 2).sub (g1.mul_left 3)).add g0).mul_left (1 - r)
  convert h using 1
  · funext n
    rw [Nat.cast_choose_two]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, add_zero]
    push_cast
    ring
  · have hne : (1 - r) ≠ 0 := by linarith
    field_simp
    ring

/-- III.05.T07, one mode with unrestricted occupation and weights `(1 − r) rⁿ`: the mean is
`r/(1 − r)` and the variance is `⟨N⟩ (1 + ⟨N⟩)`. -/
theorem bose_occupation_variance (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) * ((1 - r) * r ^ n)) = r / (1 - r) ∧
    (∑' n : ℕ, (n : ℝ) ^ 2 * ((1 - r) * r ^ n)) - (∑' n : ℕ, (n : ℝ) * ((1 - r) * r ^ n)) ^ 2
      = r / (1 - r) * (1 + r / (1 - r)) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hne : (1 - r) ≠ 0 := by linarith
  have m := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1 - r)
  have m' : HasSum (fun n : ℕ => (n : ℝ) * ((1 - r) * r ^ n)) (r / (1 - r)) := by
    convert m using 1
    · funext n; ring
    · field_simp
  rw [(bose_second_moment r h0 h1).tsum_eq, m'.tsum_eq]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

end Occupations

/-! ## Chapter 6: free fields and gauge structures -/

section Fields

open ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- III.06.T01, for any finite number of modes: with mode operators satisfying
`[aᵢ, a†ⱼ] = δᵢⱼ`, the field `Ψ = ∑ uⱼ aⱼ` and the combination `Ψ† = ∑ conj(wₖ) a†ₖ` have the
commutator `∑ⱼ uⱼ conj(wⱼ)`, the kernel `K(x, y)` when `uⱼ = uⱼ(x)`, `wⱼ = uⱼ(y)`. -/
theorem field_commutator_finite {A : Type*} [Ring A] [Algebra ℂ A] (a ad : ι → A)
    (h : ∀ i j, a i * ad j - ad j * a i = if i = j then 1 else 0) (u w : ι → ℂ) :
    (∑ j, u j • a j) * (∑ k, conj (w k) • ad k) - (∑ k, conj (w k) • ad k) * (∑ j, u j • a j)
      = (∑ j, u j * conj (w j)) • (1 : A) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (γ := ι) (α := ι)
    (f := fun k j => conj (w k) • ad k * u j • a j), ← Finset.sum_sub_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  have e : ∀ k, u j • a j * conj (w k) • ad k - conj (w k) • ad k * u j • a j
      = if j = k then (u j * conj (w j)) • (1 : A) else 0 := by
    intro k
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (conj (w k)) (u j), ← smul_sub, h]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- III.06.T01, the kernel is that of the projection on the span of the modes: for an
orthonormal family on a finite set of points, the kernel reproduces every combination of the
modes. -/
theorem kernel_projects_on_span {X : Type*} (s : Finset X) (u : ι → X → ℂ)
    (hon : ∀ j k, ∑ z ∈ s, conj (u j z) * u k z = if j = k then 1 else 0) (c : ι → ℂ) (x : X) :
    ∑ z ∈ s, (∑ j, u j x * conj (u j z)) * (∑ k, c k * u k z) = ∑ k, c k * u k x := by
  calc ∑ z ∈ s, (∑ j, u j x * conj (u j z)) * (∑ k, c k * u k z)
      = ∑ k, ∑ j, (u j x * c k) * ∑ z ∈ s, conj (u j z) * u k z := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ k, ∑ j, (u j x * c k) * (if j = k then 1 else 0) := by simp only [hon]
    _ = ∑ k, c k * u k x := by simp [mul_comm]

omit [DecidableEq ι] in
/-- III.06.T01, the kernel is that of the projection on the span of the modes: it annihilates
every function orthogonal to all the modes. -/
theorem kernel_annihilates_orthogonal {X : Type*} (s : Finset X) (u : ι → X → ℂ) (g : X → ℂ)
    (hg : ∀ j, ∑ z ∈ s, conj (u j z) * g z = 0) (x : X) :
    ∑ z ∈ s, (∑ j, u j x * conj (u j z)) * g z = 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ∑ z ∈ s, u j x * conj (u j z) * g z = u j x * ∑ z ∈ s, conj (u j z) * g z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [this, hg, mul_zero]

end Fields

/-! ## Chapter 7: interacting fields -/

section Interacting

/-- III.07.T03, the quadratic relation on the domain of `H²`: with `X = −i H/ħ`, for every
`x` of the domain of `H` with `H x` in the domain, `X (X x) = −(1/ħ²) H (H x)`; with `X' = 0`
this is `X' + X² = −H²/ħ²`. -/
theorem quadratic_relation_on_domain {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ.[ℂ] E) (hbar : ℝ) (hh : hbar ≠ 0) (x : H.domain) (hx : H x ∈ H.domain) :
    ∃ (h1 : (x : E) ∈ ((-(Complex.I / hbar)) • H).domain)
      (h2 : ((-(Complex.I / hbar)) • H) ⟨x, h1⟩ ∈ ((-(Complex.I / hbar)) • H).domain),
      ((-(Complex.I / hbar)) • H) ⟨_, h2⟩ = (-(1 / (hbar : ℂ) ^ 2)) • H ⟨H x, hx⟩ := by
  have hsm : (-(Complex.I / hbar)) • H x ∈ H.domain := H.domain.smul_mem _ hx
  refine ⟨x.2, hsm, ?_⟩
  have e : H ⟨(-(Complex.I / hbar)) • H x, hsm⟩ = (-(Complex.I / hbar)) • H ⟨H x, hx⟩ :=
    H.map_smul (-(Complex.I / hbar)) ⟨H x, hx⟩
  have hc : (-(Complex.I / hbar)) * (-(Complex.I / hbar)) = -(1 / (hbar : ℂ) ^ 2) := by
    have hI := Complex.I_mul_I
    have hC : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh
    field_simp
    linear_combination hI
  rw [LinearPMap.smul_apply]
  change (-(Complex.I / hbar)) • H ⟨(-(Complex.I / hbar)) • H x, hsm⟩ = _
  rw [e, smul_smul, hc]

/-- III.10.T04, the decimal values: at `ℓ = 2σ` the overlap ratio is `e^{−2}`, between
`0.135` and `0.136`, and with equal strengths the ratio `(1 + e^{−2})/2` lies between `0.567`
and `0.568`. -/
theorem ratio_decimal_values :
    (0.135 < Real.exp (-2) ∧ Real.exp (-2) < 0.136) ∧
      (0.567 < (1 + Real.exp (-2)) / 2 ∧ (1 + Real.exp (-2)) / 2 < 0.568) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hl : (7.38 : ℝ) < Real.exp 2 := by rw [e2]; nlinarith
  have hu : Real.exp 2 < (7.39 : ℝ) := by rw [e2]; nlinarith
  have hy : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-2) := Real.exp_pos _
  have a1 : 0.1353 < Real.exp (-2) := by nlinarith
  have a2 : Real.exp (-2) < 0.1356 := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Remark after III.10.T04: a further term `K(ℓ)` in the reading, `S_j = γ + L r_j + K_j`,
changes the value read for `γ` by `(r₁ K₂ − r₂ K₁)/(r₁ − r₂)`. -/
theorem further_term_bias (γ L r₁ r₂ K₁ K₂ S₁ S₂ : ℝ) (h1 : S₁ = γ + L * r₁ + K₁)
    (h2 : S₂ = γ + L * r₂ + K₂) (hr : r₁ ≠ r₂) :
    (r₁ * S₂ - r₂ * S₁) / (r₁ - r₂) = γ + (r₁ * K₂ - r₂ * K₁) / (r₁ - r₂) := by
  have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  rw [h1, h2]
  field_simp
  ring

end Interacting

/-! ## Further statements of chapters 8 and 9 -/

section Reservoir

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- III.09.C01, the bound on work: with `ΔS_S` and `ΔE_R` the changes in one contact with an
uncorrelated reservoir in equilibrium at `β > 0`, `Q = −ΔE_R`, `W = ΔU_S − Q` and `T = 1/β`,
`W ≥ ΔU_S − T ΔS_S`, for every value `ΔU_S` of the change of the energy of the system. -/
theorem reservoir_work_bound [Nonempty m] (β : ℝ) (hβ : 0 < β) (H : Matrix m m ℂ)
    (hH : H.IsHermitian) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1)
    (U : Matrix (n × m) (n × m) ℂ) (hU : U * Uᴴ = 1) (ΔU : ℝ) :
    ΔU - 1 / β * (entropy (partialTrace (U * kroneckerMap (· * ·) ρ (gibbs β H) * Uᴴ))
          - entropy ρ)
      ≤ ΔU - -((kroneckerMap (· * ·) (1 : Matrix n n ℂ) H
            * (U * kroneckerMap (· * ·) ρ (gibbs β H) * Uᴴ)).trace.re
          - (H * gibbs β H).trace.re) := by
  have h := reservoir_inequality β H hH ρ hρ tρ U hU
  exact AbstractPhysics.Unification.FurtherStatements.work_bound_of_heat_bound β _ _ ΔU hβ
    (by linarith)

/-- III.08.T01 (2), the case of equality: the equilibrium state reaches the bound,
`Tr(ρ_β H) − T S(ρ_β) = −T ln Z`, for `β T = 1`. -/
theorem gibbs_free_energy_value [Nonempty m] (β T : ℝ) (hT : β * T = 1) (H : Matrix m m ℂ)
    (hH : H.IsHermitian) :
    (gibbs β H * H).trace.re - T * entropy (gibbs β H)
      = -T * Real.log (NormedSpace.exp ((-β : ℂ) • H)).trace.re := by
  rw [partition_trace_spectral β H hH, Complex.ofReal_re]
  set E := hH.eigenvalues with hE
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have sH : H = V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have sG : gibbs β H = V * Matrix.diagonal (fun r => (gw β E r : ℂ)) * Vᴴ :=
    gibbs_spectral β H hH
  have Zp : 0 < ∑ s, Real.exp (-β * E s) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have g1 : ∑ r, gw β E r = 1 := by
    simp only [gw]; rw [← Finset.sum_div, div_self Zp.ne']
  have hS : entropy (gibbs β H) = ∑ r, Real.negMulLog (gw β E r) := by
    rw [sG, entropy_unitary V _ v2, entropy_diagonal]
  have hTr : (gibbs β H * H).trace = ((∑ r, gw β E r * E r : ℝ) : ℂ) := by
    have e0 : gibbs β H * H
        = V * (Matrix.diagonal (fun r => (gw β E r : ℂ)) * Matrix.diagonal (fun k => (E k : ℂ)))
          * Vᴴ := by
      calc gibbs β H * H = (V * Matrix.diagonal (fun r => (gw β E r : ℂ)) * Vᴴ)
            * (V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ) := by rw [← sG, ← sH]
        _ = V * Matrix.diagonal (fun r => (gw β E r : ℂ)) * (Vᴴ * V)
            * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [v1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e0, Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    push_cast
    rfl
  have hlog : ∀ r, Real.log (gw β E r) = -β * E r - Real.log (∑ s, Real.exp (-β * E s)) := by
    intro r
    simp only [gw]
    rw [Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_exp]
  have hsum : ∑ r, Real.negMulLog (gw β E r)
      = β * ∑ r, gw β E r * E r + Real.log (∑ s, Real.exp (-β * E s)) := by
    have e : ∀ r, Real.negMulLog (gw β E r)
        = β * (gw β E r * E r) + gw β E r * Real.log (∑ s, Real.exp (-β * E s)) := fun r => by
      rw [Real.negMulLog, hlog]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, g1, one_mul]
  rw [hTr, Complex.ofReal_re, hS, hsum]
  linear_combination (-(∑ r, gw β E r * E r)) * hT

end Reservoir

/-! ## Further statements of chapters 2, 5 and 9 -/

section MadelungFunctions

/-- III.02.T08, the identity for functions: for an amplitude `ρ` and a phase `σ` of time and of
one coordinate, differentiable in time at `(t, x)` and twice differentiable in the coordinate,
the wave `ψ = ρ e^{iσ}` has the derivatives `∂ₜψ`, `∂ₓψ`, `∂ₓ²ψ`, and
`i ∂ₜψ + c ∂ₓ²ψ − V ψ = e^{iσ}(i 𝒞 − ℋ)` at `(t, x)`, with `𝒞`, `ℋ` as in the statement. -/
theorem madelung_identity_functions (c V : ℝ) (ρ σ : ℝ → ℝ → ℝ) (t x ρt σt : ℝ)
    (ρx σx : ℝ → ℝ) (ρxx σxx : ℝ)
    (hρt : HasDerivAt (fun s => ρ s x) ρt t) (hσt : HasDerivAt (fun s => σ s x) σt t)
    (hρx : ∀ y, HasDerivAt (fun z => ρ t z) (ρx y) y)
    (hσx : ∀ y, HasDerivAt (fun z => σ t z) (σx y) y)
    (hρxx : HasDerivAt ρx ρxx x) (hσxx : HasDerivAt σx σxx x) :
    ∃ (ψt : ℂ) (ψx : ℝ → ℂ) (ψxx : ℂ),
      HasDerivAt (fun s => (ρ s x : ℂ) * Complex.exp (Complex.I * (σ s x : ℂ))) ψt t ∧
      (∀ y, HasDerivAt (fun z => (ρ t z : ℂ) * Complex.exp (Complex.I * (σ t z : ℂ))) (ψx y) y) ∧
      HasDerivAt ψx ψxx x ∧
      Complex.I * ψt + c * ψxx - V * ((ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ)))
        = Complex.exp (Complex.I * (σ t x : ℂ))
          * (Complex.I * ((ρt + 2 * c * (ρx x * σx x) + c * ρ t x * σxx : ℝ) : ℂ)
            - ((ρ t x * σt + c * ρ t x * (σx x * σx x) + V * ρ t x - c * ρxx : ℝ) : ℂ)) := by
  have ht := hρt.ofReal_comp.mul ((hσt.ofReal_comp.const_mul Complex.I).cexp)
  have hx : ∀ y, HasDerivAt (fun z => (ρ t z : ℂ) * Complex.exp (Complex.I * (σ t z : ℂ)))
      ((ρx y : ℂ) * Complex.exp (Complex.I * (σ t y : ℂ))
        + (ρ t y : ℂ) * (Complex.exp (Complex.I * (σ t y : ℂ)) * (Complex.I * (σx y : ℂ)))) y :=
    fun y => (hρx y).ofReal_comp.mul (((hσx y).ofReal_comp.const_mul Complex.I).cexp)
  have he := ((hσx x).ofReal_comp.const_mul Complex.I).cexp
  have d1 := hρxx.ofReal_comp.mul he
  have d2 := (hρx x).ofReal_comp.mul (he.mul (hσxx.ofReal_comp.const_mul Complex.I))
  have hxx : HasDerivAt (fun y => (ρx y : ℂ) * Complex.exp (Complex.I * (σ t y : ℂ))
        + (ρ t y : ℂ) * (Complex.exp (Complex.I * (σ t y : ℂ)) * (Complex.I * (σx y : ℂ)))) _ x :=
    d1.add d2
  refine ⟨_, _, _, ht, hx, hxx, ?_⟩
  simp only [Pi.mul_apply]
  push_cast
  linear_combination (c * (ρ t x : ℂ) * Complex.exp (Complex.I * (σ t x : ℂ)) * (σx x : ℂ) ^ 2
    + Complex.exp (Complex.I * (σ t x : ℂ)) * (ρ t x : ℂ) * σt) * Complex.I_mul_I

end MadelungFunctions

section NumberOperators

/-- III.05.T04: the number operator `N = b† b` is self-adjoint. -/
theorem number_selfadjoint {A : Type*} [Ring A] [StarRing A] (b : A) :
    star (star b * b) = star b * b := by
  rw [star_mul, star_star]

/-- III.05.T04: a number operator that is a projection, `N² = N`, has only the occupations
`0` and `1` as values. -/
theorem number_values {V : Type*} [AddCommGroup V] [Module ℂ V] (N : V →ₗ[ℂ] V)
    (hN : N * N = N) (v : V) (hv : v ≠ 0) (lam : ℂ) (h : N v = lam • v) : lam = 0 ∨ lam = 1 := by
  have h2 : N (N v) = N v := by
    have := congrArg (fun f : V →ₗ[ℂ] V => f v) hN
    simpa using this
  rw [h, map_smul, h, smul_smul] at h2
  have h3 : (lam * lam - lam) • v = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have : lam * (lam - 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.mp h5)
  · exact absurd h4 hv

end NumberOperators

section EnergyCounterexample

open Matrix ComplexConjugate

/-- III.09.T03, the counterexample: on two levels with energies `E₀ ≠ E₁`, the operation with
`K₀ = |0⟩⟨1|`, `K₁ = |1⟩⟨0|` (raising and lowering with equal weights) keeps the trace and
commutes with every diagonal unitary, in particular with the evolution generated by the
energy, and it changes the mean energy of the state `|0⟩⟨0|`. -/
theorem energy_not_kept_counterexample (E₀ E₁ : ℝ) (hE : E₀ ≠ E₁) (u₀ u₁ : ℂ)
    (h₀ : u₀ * conj u₀ = 1) (h₁ : u₁ * conj u₁ = 1) :
    (∑ i, ((![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ
        * (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i = 1) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ i, (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i
          * (!![u₀, 0; 0, u₁] * ρ * (!![u₀, 0; 0, u₁] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          * ((![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ
        = !![u₀, 0; 0, u₁]
          * (∑ i, (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i * ρ
              * ((![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ)
          * (!![u₀, 0; 0, u₁] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
    ((!![(E₀ : ℂ), 0; 0, E₁] : Matrix (Fin 2) (Fin 2) ℂ)
        * ∑ i, (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i
          * !![1, 0; 0, 0]
          * ((![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)ᴴ).trace
      ≠ ((!![(E₀ : ℂ), 0; 0, E₁] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0]).trace := by
  have k0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have k1 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have ku : (!![u₀, 0; 0, u₁] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![conj u₀, 0; 0, conj u₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, k0, k1, ku]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro ρ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · linear_combination ρ 1 1 * h₁ - ρ 1 1 * h₀
    · linear_combination ρ 0 0 * h₀ - ρ 0 0 * h₁
  · simp [Fin.sum_univ_two, Matrix.trace]
    exact_mod_cast hE.symm

end EnergyCounterexample

/-! ## Further statements of chapter 1 -/

section ContinuousLabel

open MeasureTheory

open scoped ENNReal

/-- III.01.T03, the properties of the weight `∫_B |ψ|²` of a set of values of the place: it is
countably additive over disjoint measurable sets, and it is zero for each single value. -/
theorem place_weight_properties (ψ : ℝ → ℂ) :
    (∀ B : ℕ → Set ℝ, (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
        ∫⁻ x in ⋃ i, B i, ‖ψ x‖ₑ ^ 2 = ∑' i, ∫⁻ x in B i, ‖ψ x‖ₑ ^ 2) ∧
      ∀ c : ℝ, ∫⁻ x in ({c} : Set ℝ), ‖ψ x‖ₑ ^ 2 = 0 :=
  ⟨fun _ hm hd => lintegral_iUnion hm hd _,
    fun _ => setLIntegral_measure_zero _ _ Real.volume_singleton⟩

/-- Remark after III.01.T03, the converse: for multiplication by a real measurable function
`h` on a σ-finite measure space, a level set `{h = a}` of positive measure carries a
square-integrable function, not zero almost everywhere, with `h ψ = a ψ`. -/
theorem level_set_eigenfunction {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (h : α → ℝ) (hh : Measurable h) (a : ℝ) (hpos : 0 < μ {x | h x = a}) :
    ∃ ψ : α → ℂ, MemLp ψ 2 μ ∧ ¬ (ψ =ᵐ[μ] 0) ∧ ∀ x, (h x : ℂ) * ψ x = (a : ℂ) * ψ x := by
  have hm : MeasurableSet {x | h x = a} := measurableSet_eq_fun hh measurable_const
  obtain ⟨S, mS, hS, pS, fS⟩ := Measure.exists_subset_measure_lt_top hm hpos
  refine ⟨S.indicator (fun _ => (1 : ℂ)),
    memLp_indicator_const 2 mS.nullMeasurableSet 1 (Or.inr fS.ne), ?_, ?_⟩
  · intro h0
    have h1 : ∀ᵐ x ∂μ, x ∉ S := h0.mono fun x hx hxS => by
      simp [Set.indicator_of_mem hxS] at hx
    exact pS.ne' (measure_eq_zero_iff_ae_notMem.mpr h1)
  · intro x
    by_cases hx : x ∈ S
    · have hxa : h x = a := hS hx
      rw [hxa]
    · simp [Set.indicator_of_notMem hx]

end ContinuousLabel

end PhaseOne.CoverageQuantum
