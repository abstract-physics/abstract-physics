import Mathlib
import PhaseOne.CoverageCorrespondencesFurther
import AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations
import AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates

/-!
# Steps of the correspondences between descriptions, completed

Steps of the derivations of the paper on the unified theory, stated with their hypotheses and proved.
The declarations, by statement:

* IV.02.T06, map 5: `first_degree_of_two_point_means`.
* IV.02.T07: `gibbs_mean_energy_strictly_between`, `gibbs_thermal_relation`,
  `thermal_reading_no_inverse`.
* IV.04.D01: `klein_matrix_eq`, `statState_unique_basis`, `statState_unique_largest_entropy`.
* IV.04.T01 (1), (2): `spectral_power`, `spectral_polynomial`, `spectral_exponential`,
  `time_average_hilbert_schmidt_bound`, `time_average_tends_to_dephase`.
* IV.04.X01: `largest_entropy_composition`, `statState_all_labels`.
* IV.04.T03: `ordered_product_average_bound`, `statistical_state_depends_on_labels`.
* IV.04.T05: `diagonal_mass_sum_squares`.
* IV.03.T02: `second_order_remainder_bound`, `mean_force_error_measure`,
  `first_degree_force_exact_measure`, `cubic_force_mean_measure`.
* IV.03.C01: `comparison_bound`, `mean_trajectory_distance`.
* IV.03.T04: `poisson_relative_fluctuation`.
* IV.03.X02: `thermal_mixture_mean_amplitude_zero`, `random_amplitude_identity`,
  `ensemble_matches_mean_number`.
* IV.03.T06: `oscillator_expansions`.
* IV.05.T01: `counted_force_gradient`.
* IV.05.T02: `slow_body_mean_energy`, `entropic_part_from_rates`.
* IV.05.T03: `beam_differs_first_order`.
* IV.06.T02 (2): `transverse_wave_fields_nonzero`.
* IV.06.P01, condition 2: `body_rate_in_background`.
* IV.06.T03: `slow_body_acceleration_factor`.
* IV.01.D01: `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`.
* IV.01.C01: `sqrt_branch_rate_norm_below`.
* IV.01.X01: `quadratic_branch_rest_energies`.
* IV.01.T02: `softRelation_rate_below_one_tends`.
* IV.01.T03: `shift_leaves_rays`.
* IV.07.C01: `gaussian_aggregation_zero_drift`.
* IV.07.C03: `chainVariable`, `chain_configuration_sum`.
* IV.07.X01: `chain_factor_four_values`.
* IV.07.T03: `aggregation_not_injective_iff_kernel`.
* IV.08.X02: `holomorphic_multiplicative_integral_weight`.
* IV.08.X03: `dense_reading_step_size`.
* IV.08.T06: `scale_action_adapted_diagonal`.
* IV.08.T07 (2): `return_average_term_bound`, `two_bands_return_zero`,
  `band_return_amplitude_close_all_levels`.
* IV.09.T02: `number_expectation_norm_sq`, `random_amplitude_identity`,
  `ensemble_matches_mean_number`.
* IV.09.T03 (7): `diagonal_iff_commutes_hilbert`, `eigenvalue_weights_weighted_zero_iff_hilbert`.
-/

namespace PhaseOne.CoverageCorrespondencesCompletion

open MeasureTheory Filter Topology

/-! ### Scale actions and aggregation -/

section Aggregation

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- IV.07.T03, the last sentence, "the aggregation is a reduction in the strict sense when its kernel
is not zero": a linear aggregation is not one to one exactly when its kernel is not zero; then two
different states have the same aggregated readings. -/
theorem aggregation_not_injective_iff_kernel (A : V →ₗ[K] W) :
    (LinearMap.ker A ≠ ⊥ ↔ ¬ Function.Injective A)
      ∧ (LinearMap.ker A ≠ ⊥ → ∃ x y : V, x ≠ y ∧ A x = A y) := by
  have h1 : LinearMap.ker A ≠ ⊥ ↔ ¬ Function.Injective A := by
    rw [Ne, LinearMap.ker_eq_bot]
  refine ⟨h1, fun h => ?_⟩
  have h2 := h1.1 h
  simp only [Function.Injective, not_forall] at h2
  obtain ⟨x, y, hxy, hne⟩ := h2
  exact ⟨x, y, hne, hxy⟩

end Aggregation

/-! ### One Gaussian parameter without drift -/

section ZeroDrift

open PhaseOne.CoverageCorrespondencesFurther

/-- IV.07.C01, the case `c = 0` of "the parameter `y = 1/k` is changed by `Φ_s`": without drift the
aggregation over `s ≥ 0` keeps the mean `x` and adds the variance `2 D s`; the weight
`exp (-x² / (2y))` is carried to a constant multiple of the weight with `y` replaced by
`Φ_s(y) = y + 2 D s`. -/
theorem gaussian_aggregation_zero_drift (D s y x : ℝ) (hy : 0 < y) (hD : 0 ≤ D) (hs : 0 ≤ s) :
    ∫ z : ℝ, Real.exp (-(1 / y * (x + Real.sqrt (2 * D * s) * z) ^ 2 / 2))
          * (Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
        = (1 + 1 / y * (2 * D * s)) ^ (-(1 / 2 : ℝ))
          * Real.exp (-(x ^ 2 / (2 * (y + 2 * D * s)))) := by
  have hv : 0 ≤ 2 * D * s := by positivity
  rw [gaussian_aggregation (1 / y) x (2 * D * s) (by positivity) hv]
  congr 2
  have hpos : 0 < y + 2 * D * s := by linarith
  field_simp

end ZeroDrift

/-! ### The chain: the sum over all configurations -/

section ChainConfigurations

open PhaseOne.CoverageCorrespondencesFurther

/-- The variables of a chain with ends `s`, `s'` and `b` variables between them, the configuration
`σ` giving the value `1` or `-1` of each of these: the variable at the place `0` is `s`, at the places
`1, …, b` it is given by `σ`, and at the place `b + 1` it is `s'`. -/
noncomputable def chainVariable (b : ℕ) (s s' : ℝ) (σ : Fin b → Bool) (i : ℕ) : ℝ :=
  if i = 0 then s else if h : i - 1 < b then (if σ ⟨i - 1, h⟩ then 1 else -1) else s'

private lemma chainVariable_snoc (b : ℕ) (s s' : ℝ) (τ : Fin b → Bool) (x : Bool) (i : ℕ)
    (hi : i ≤ b + 1) :
    chainVariable (b + 1) s s' (Fin.snoc (α := fun _ => Bool) τ x) i
      = chainVariable b s (if x then 1 else -1) τ i := by
  unfold chainVariable
  by_cases h0 : i = 0
  · simp [h0]
  · have h1 : i - 1 < b + 1 := by omega
    by_cases h2 : i - 1 < b
    · have e : (⟨i - 1, h1⟩ : Fin (b + 1)) = Fin.castSucc ⟨i - 1, h2⟩ := rfl
      simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
      rw [e, Fin.snoc_castSucc]
    · have e : (⟨i - 1, h1⟩ : Fin (b + 1)) = Fin.last b := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
      rw [e, Fin.snoc_last]

private lemma chainVariable_last (b : ℕ) (s s' : ℝ) (σ : Fin b → Bool) :
    chainVariable b s s' σ (b + 1) = s' := by
  unfold chainVariable
  simp

private lemma chain_configuration_sum_aux (K : ℝ) (b : ℕ) (s s' : ℝ) :
    ∑ σ : Fin b → Bool, ∏ i ∈ Finset.range (b + 1),
        Real.exp (K * chainVariable b s s' σ i * chainVariable b s s' σ (i + 1))
      = chainBondSum K b s s' := by
  induction b generalizing s' with
  | zero =>
    simp [chainVariable, chainBondSum]
  | succ b ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (b + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have step : ∀ x : Bool, ∑ τ : Fin b → Bool, ∏ i ∈ Finset.range (b + 1 + 1),
          Real.exp (K * chainVariable (b + 1) s s'
              (Fin.snocEquiv (fun _ : Fin (b + 1) => Bool) (x, τ)) i
            * chainVariable (b + 1) s s'
              (Fin.snocEquiv (fun _ : Fin (b + 1) => Bool) (x, τ)) (i + 1))
        = chainBondSum K b s (if x then 1 else -1) * Real.exp (K * (if x then 1 else -1) * s') := by
      intro x
      rw [← ih (if x then 1 else -1), Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_range_succ]
      have e : (Fin.snocEquiv (fun _ : Fin (b + 1) => Bool) (x, τ))
          = Fin.snoc (α := fun _ => Bool) τ x := rfl
      rw [e, chainVariable_last, chainVariable_snoc b s s' τ x (b + 1) le_rfl,
        chainVariable_last]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i < b + 1 := Finset.mem_range.1 hi
      rw [chainVariable_snoc b s s' τ x i (by omega),
        chainVariable_snoc b s s' τ x (i + 1) (by omega)]
    rw [step true, step false]
    simp [chainBondSum]

/-- IV.07.C03, the clause "the sum over all configurations of the variables between the ends is the
repeated sum": for end variables `s`, `s'` equal to `1` or `-1`, the weight `∏ exp (K sᵢ sᵢ₊₁)` of
`b + 1` successive bonds, summed over all `2^b` configurations of the `b` variables between the ends,
is the sum taken one variable after the other (`chainBondSum`), and so it is
`2^b cosh^{b+1} K (1 + tanh^{b+1} K · s s')`: a weight of the same form with `tanh K_b = tanh^{b+1} K`. -/
theorem chain_configuration_sum (K : ℝ) (b : ℕ) (s s' : ℝ) (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) :
    ∑ σ : Fin b → Bool, ∏ i ∈ Finset.range (b + 1),
        Real.exp (K * chainVariable b s s' σ i * chainVariable b s s' σ (i + 1))
      = chainBondSum K b s s'
    ∧ ∑ σ : Fin b → Bool, ∏ i ∈ Finset.range (b + 1),
        Real.exp (K * chainVariable b s s' σ i * chainVariable b s s' σ (i + 1))
      = 2 ^ b * Real.cosh K ^ (b + 1) * (1 + Real.tanh K ^ (b + 1) * s * s') := by
  refine ⟨chain_configuration_sum_aux K b s s', ?_⟩
  rw [chain_configuration_sum_aux, chain_bond_sum K b s s' hs hs']

end ChainConfigurations

/-! ### Readings of mass -/

section MassReadings

open AbstractPhysics.SpacetimePhysics.MassAndInertia PhaseOne.CoverageCorrespondencesFurther

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- IV.01.C01, the clause "the rate of place is `c² k / ω`, of magnitude below `c`": in any dimension,
for `c > 0` and `Ω > 0`, the magnitude of the rate of place of the square-root branch is below `c`. -/
theorem sqrt_branch_rate_norm_below (c Ω : ℝ) (k : E) (hc : 0 < c) (hΩ : 0 < Ω) :
    ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ < c := by
  have h := (rate_gap_space c Ω k hΩ hc.ne').2
  exact lt_of_pow_lt_pow_left₀ 2 hc.le h

omit [InnerProductSpace ℝ E] in
/-- IV.01.X01, the clause "two species with one `a`, one `b`, a common reference of energy and different
`V` have different rest energies and the same mass": for the branch `a ω = b |k|² + V` the rest energy
`a ω(0)` is `V`, so that with a common reference `C` the rest energies `V₁ - C`, `V₂ - C` of two
levels differ exactly when the levels differ, while the inertia `a² / (2b)` does not contain the
level. -/
theorem quadratic_branch_rest_energies (a b V₁ V₂ C : ℝ) (ha : a ≠ 0) :
    a * ((b * ‖(0 : E)‖ ^ 2 + V₁) / a) = V₁
      ∧ a * ((b * ‖(0 : E)‖ ^ 2 + V₂) / a) = V₂
      ∧ (a * ((b * ‖(0 : E)‖ ^ 2 + V₁) / a) - C ≠ a * ((b * ‖(0 : E)‖ ^ 2 + V₂) / a) - C
          ↔ V₁ ≠ V₂) := by
  have e : ∀ V : ℝ, a * ((b * ‖(0 : E)‖ ^ 2 + V) / a) = V := fun V => by
    rw [norm_zero]; field_simp; ring
  refine ⟨e V₁, e V₂, ?_⟩
  rw [e V₁, e V₂]
  constructor
  · intro h h'
    exact h (by rw [h'])
  · intro h h'
    exact h (by linarith)

/-- IV.01.T02, the clause on the counterexample `ω = 1 + ln cosh k`, "a rate of place below one that
tends to one": its rate of place `sinh k / cosh k` has modulus below one for every `k` and tends to one
at large wave numbers. -/
theorem softRelation_rate_below_one_tends :
    (∀ k : ℝ, |Real.sinh k / Real.cosh k| < 1)
      ∧ Tendsto (fun k : ℝ => Real.sinh k / Real.cosh k) atTop (𝓝 1) := by
  constructor
  · intro k
    have h := softRelation_rate_below k
    have h1 : |Real.sinh k / Real.cosh k| ^ 2 < 1 ^ 2 := by rw [sq_abs]; simpa using h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
  · have e : ∀ k : ℝ, Real.sinh k / Real.cosh k = 1 - Real.exp (-k) / Real.cosh k := fun k => by
      have hp := (Real.cosh_pos k).ne'
      have h := Real.cosh_sub_sinh k
      field_simp
      linarith
    simp_rw [e]
    have h0 : Tendsto (fun k : ℝ => Real.exp (-k) / Real.cosh k) atTop (𝓝 0) := by
      have hexp : Tendsto (fun k : ℝ => Real.exp (-k)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      refine squeeze_zero (fun k => by have := Real.cosh_pos k; positivity) (fun k => ?_) hexp
      have h1 := Real.one_le_cosh k
      exact div_le_self (Real.exp_pos _).le h1
    simpa using h0.const_sub 1

/-- IV.01.D01, the clause "`u(0) = 0` because the relation is differentiable at rest": if a relation
`ω(k) = w(|k|)` on a space of dimension at least one is differentiable at `k = 0`, and the profile `w`
has the one-sided derivative `u₀` at zero, then `u₀ = 0`. -/
theorem radial_profile_rate_zero_at_rest [Nontrivial E] (w : ℝ → ℝ) (u₀ : ℝ)
    (hw : HasDerivWithinAt w u₀ (Set.Ici 0) 0)
    (hd : DifferentiableAt ℝ (fun κ : E => w ‖κ‖) 0) : u₀ = 0 := by
  obtain ⟨L, hL⟩ := hd
  have key : ∀ v : E, ‖v‖ = 1 → L v = u₀ := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hL' : HasFDerivAt (fun κ : E => w ‖κ‖) L ((fun t : ℝ => t • v) 0) := by
      simpa using hL
    have hcomp : HasDerivAt ((fun κ : E => w ‖κ‖) ∘ fun t : ℝ => t • v) (L v) 0 :=
      hL'.comp_hasDerivAt 0 hline
    have hwithin : HasDerivWithinAt w (L v) (Set.Ici 0) 0 := by
      refine hcomp.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · simp only [Function.comp_apply]
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
      · simp
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hwithin hw
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have h1 := key v hv
  have h2 := key (-v) (by rw [norm_neg, hv])
  rw [map_neg, h1] at h2
  linarith

/-- IV.01.D01, the gradient of a relation in `|k|` alone without the hypothesis `u(0) = 0`: for a
relation `ω(k) = w(|k|)` that is differentiable at rest, with `w' = u` on `[0, ∞)`, the gradient at
every `k` is `(u(|k|)/|k|) k`. -/
theorem radial_relation_gradient_of_differentiable [Nontrivial E] (w u : ℝ → ℝ)
    (hw : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt w (u r) (Set.Ici 0) r)
    (hd : DifferentiableAt ℝ (fun κ : E => w ‖κ‖) 0) (k : E) :
    u 0 = 0 ∧ HasFDerivAt (fun κ : E => w ‖κ‖) (innerSL ℝ ((u ‖k‖ / ‖k‖) • k)) k := by
  have h0 := radial_profile_rate_zero_at_rest (E := E) w (u 0) (hw 0 le_rfl) hd
  exact ⟨h0, radial_relation_gradient w u hw h0 k⟩

end MassReadings

/-! ### The step of the dense group -/

set_option maxRecDepth 100000 in
/-- IV.08.X03, the clause "a step of about `2·10⁻³`": the step `53 ln 3 - 84 ln 2` lies between
`2·10⁻³` and `2.2·10⁻³`. -/
theorem dense_reading_step_size :
    2 / 1000 < 53 * Real.log 3 - 84 * Real.log 2
      ∧ 53 * Real.log 3 - 84 * Real.log 2 < 22 / 10000 := by
  refine ⟨?_, AbstractPhysics.Unification.FurtherStatements.dense_reading_step.2⟩
  have h1' : (2 : ℝ) ^ 84 * 1000 < 3 ^ 53 * 998 := by
    exact_mod_cast (by norm_num : (2 : ℕ) ^ 84 * 1000 < 3 ^ 53 * 998)
  have h1 : (2 : ℝ) ^ 84 < 3 ^ 53 * (998 / 1000) := by
    have e : (3 : ℝ) ^ 53 * (998 / 1000) = 3 ^ 53 * 998 / 1000 := by ring
    rw [e, lt_div_iff₀ (by norm_num)]
    exact h1'
  have e2 : Real.log ((2 : ℝ) ^ 84) = 84 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have e3 : Real.log ((3 : ℝ) ^ 53) = 53 * Real.log 3 := by rw [Real.log_pow]; norm_num
  have p1 := Real.log_lt_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by norm_num), e2, e3] at p1
  have p3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 998 / 1000 by norm_num)
  linarith

/-! ### The time average and the state of largest entropy -/

section TimeAverageLimit

open Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- IV.04.T01 (2), the form of a power of the generator: for sectors `P_E` that are orthogonal
idempotents adding to one and `H = ∑ E P_E`, `H^m = ∑ E^m P_E`. -/
theorem spectral_power (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℂ) (m : ℕ) :
    (∑ i, E i • P i) ^ m = ∑ i, E i ^ m • P i := by
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have hii : P i * P i = P i := by simpa using hP i i
      rw [Matrix.smul_mul, Matrix.mul_smul, hii, smul_smul, pow_succ]
    · intro j _ hji
      have hij : P i * P j = 0 := by simpa [Ne.symm hji] using hP i j
      rw [Matrix.smul_mul, Matrix.mul_smul, hij]
      simp
    · intro h; exact absurd (Finset.mem_univ i) h

/-- IV.04.T01 (2), the clause "`f(H) = ∑_E f(E) P_E`", for every polynomial `f`: with `H = ∑ E P_E`
and sectors that are orthogonal idempotents adding to one, the polynomial `f` of the matrix `H` is
`∑ f(E) P_E`. In finite dimension every function of `H` is a polynomial of `H`. -/
theorem spectral_polynomial (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℂ)
    (f : Polynomial ℂ) :
    Polynomial.aeval (∑ i, E i • P i) f = ∑ i, f.eval (E i) • P i := by
  rw [Polynomial.aeval_eq_sum_range]
  simp_rw [spectral_power P hP h1 E, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

/-- IV.04.T01 (2), the clause "`f(H) = ∑_E f(E) P_E`", for the exponential, which gives the evolution
`e^{-iHt}` of IV.04.D01: with `H = ∑ E P_E`, the exponential series of `z H` is `∑ e^{zE} P_E`. -/
theorem spectral_exponential (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℂ) (z : ℂ) :
    NormedSpace.exp (z • ∑ i, E i • P i) = ∑ i, Complex.exp (z * E i) • P i := by
  have hpow : ∀ m : ℕ, (z • ∑ i, E i • P i) ^ m = ∑ i, (z * E i) ^ m • P i := by
    intro m
    have e : z • ∑ i, E i • P i = ∑ i, (z * E i) • P i := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
    rw [e, spectral_power P hP h1]
  have hsum : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (z • ∑ i, E i • P i) ^ m)
      (∑ i, Complex.exp (z * E i) • P i) := by
    have hterm : ∀ i, HasSum (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • (z * E i) ^ m) • P i)
        (Complex.exp (z * E i) • P i) := by
      intro i
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * E i)
      rw [← Complex.exp_eq_exp_ℂ] at h
      exact h.smul_const (P i)
    have h := hasSum_sum (s := Finset.univ) fun i _ => hterm i
    refine h.congr_fun fun m => ?_
    rw [hpow m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_eq_mul]
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hsum.tsum_eq


omit [DecidableEq n] in
private lemma hs_trace (X : Matrix n n ℂ) :
    (Xᴴ * X).trace = ((∑ a, ∑ b, ‖X a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.conj_mul']
  rfl

omit [DecidableEq n] in
private lemma hs_orthogonal_family {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : κ → Matrix n n ℂ) (hY : ∀ p q, p ≠ q → ((Y p)ᴴ * Y q).trace = 0) (c : κ → ℂ) :
    ∑ a, ∑ b, ‖(∑ p, c p • Y p) a b‖ ^ 2 = ∑ p, ‖c p‖ ^ 2 * ∑ a, ∑ b, ‖Y p a b‖ ^ 2 := by
  have key : ((∑ p, c p • Y p)ᴴ * (∑ q, c q • Y q)).trace
      = ∑ p, ((‖c p‖ ^ 2 : ℝ) : ℂ) * ((Y p)ᴴ * Y p).trace := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single p]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      push_cast
      rw [← Complex.conj_mul']
      rfl
    · intro q _ hqp
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, hY p q (Ne.symm hqp)]
      simp
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hs_trace] at key
  simp_rw [hs_trace] at key
  exact_mod_cast key

omit [DecidableEq n] [Fintype ι] in
private lemma block_orthogonal (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (ρ : Matrix n n ℂ) (p q : ι × ι)
    (hpq : p ≠ q) :
    ((P p.1 * ρ * P p.2)ᴴ * (P q.1 * ρ * P q.2)).trace = 0 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hH p.1).eq, (hH p.2).eq]
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    have hz : P q.2 * P p.2 = 0 := by simpa [Ne.symm h2] using hP q.2 p.2
    rw [Matrix.trace_mul_comm]
    have e : P q.1 * ρ * P q.2 * (P p.2 * (ρᴴ * P p.1))
        = P q.1 * ρ * (P q.2 * P p.2) * (ρᴴ * P p.1) := by
      simp only [Matrix.mul_assoc]
    rw [e, hz]
    simp
  · have hz : P p.1 * P q.1 = 0 := by simpa [h1] using hP p.1 q.1
    have e : P p.2 * (ρᴴ * P p.1) * (P q.1 * ρ * P q.2)
        = P p.2 * ρᴴ * (P p.1 * P q.1) * (ρ * P q.2) := by
      simp only [Matrix.mul_assoc]
    rw [e, hz]
    simp

private lemma evolved_blocks (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℝ)
    (ρ : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
        * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)
      = ∑ p : ι × ι, Complex.exp ((((-(E p.1 - E p.2) : ℝ) : ℂ) * Complex.I) * t)
          • (P p.1 * ρ * P p.2) := by
  rw [spectral_exponential P hP h1, spectral_exponential P hP h1, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- IV.04.T01 (1), the bound in the Hilbert–Schmidt norm: for self-adjoint sectors `P_E` that are
orthogonal idempotents adding to one, `H = ∑ E P_E`, the evolution `ρ_t = e^{-iHt} ρ e^{iHt}` and its
average `ρ̄_T = (1/T) ∫₀ᵀ ρ_t dt` (taken entry by entry), and `g > 0` not larger than the distance
between any two distinct values of the label: the sum of the squared moduli of the entries of
`ρ̄_T - ρ̄`, with `ρ̄ = ∑ P_E ρ P_E`, is at most `(2/(T g))²` times that of `ρ - ρ̄`; that is,
`‖ρ̄_T - ρ̄‖ ≤ 2 ‖ρ - ρ̄‖ / (T g)` in the Hilbert–Schmidt norm. With one value of the label the right
side is zero. -/
theorem time_average_hilbert_schmidt_bound (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℝ)
    (g : ℝ) (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ |E i - E j|) (ρ : Matrix n n ℂ)
    (T : ℝ) (hT : 0 < T) :
    ∑ a, ∑ b, ‖(1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
          (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
            * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b)
          - PhaseOne.dephase P ρ a b‖ ^ 2
      ≤ (2 / (T * g)) ^ 2 * ∑ a, ∑ b, ‖(ρ - PhaseOne.dephase P ρ) a b‖ ^ 2 := by
  classical
  set Y : ι × ι → Matrix n n ℂ := fun p => P p.1 * ρ * P p.2 with hYdef
  set φ : ι × ι → ℝ → ℂ := fun p t =>
    Complex.exp ((((-(E p.1 - E p.2) : ℝ) : ℂ) * Complex.I) * t) with hφdef
  set c : ι × ι → ℂ := fun p => (1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T, φ p t with hcdef
  have hYorth : ∀ p q, p ≠ q → ((Y p)ᴴ * Y q).trace = 0 :=
    fun p q hpq => block_orthogonal P hH hP ρ p q hpq
  -- the evolved preparation in blocks
  have hevol : ∀ t : ℝ, NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
        * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i) = ∑ p, φ p t • Y p := by
    intro t
    rw [evolved_blocks P hP h1 E ρ t]
  have hφc : ∀ p, Continuous (φ p) := by
    intro p
    simp only [hφdef]
    fun_prop
  have hint : ∀ a b, (1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
        (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
          * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b)
      = (∑ p, c p • Y p) a b := by
    intro a b
    simp_rw [hevol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_mul_const, ← mul_assoc]
    · intro p _
      exact ((hφc p).mul continuous_const).intervalIntegrable _ _
  have hdiag : ∀ p : ι × ι, p.1 = p.2 → c p = 1 := by
    intro p hp
    have e : ∀ t, φ p t = 1 := fun t => by simp [hφdef, hp]
    simp only [hcdef]
    simp_rw [e]
    rw [intervalIntegral.integral_const]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp
    field_simp
  have hdeph : PhaseOne.dephase P ρ = ∑ p, (if p.1 = p.2 then (1 : ℂ) else 0) • Y p := by
    unfold PhaseOne.dephase
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hYdef]
  have hρ : ρ = ∑ p, Y p := by
    rw [Fintype.sum_prod_type]
    simp only [hYdef]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1]
    simp
  have hD : ∀ a b, (1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
        (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
          * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b)
        - PhaseOne.dephase P ρ a b
      = (∑ p, (if p.1 = p.2 then (0 : ℂ) else c p) • Y p) a b := by
    intro a b
    have e : (∑ p, c p • Y p) - ∑ p, (if p.1 = p.2 then (1 : ℂ) else 0) • Y p
        = ∑ p, (if p.1 = p.2 then (0 : ℂ) else c p) • Y p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = p.2
      · simp [hp, hdiag p hp]
      · simp [hp]
    rw [hint, hdeph, ← Matrix.sub_apply, e]
  have hR : ρ - PhaseOne.dephase P ρ = ∑ p, (if p.1 = p.2 then (0 : ℂ) else 1) • Y p := by
    rw [hdeph]
    nth_rewrite 1 [hρ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp [hp]
  simp_rw [hD]
  rw [hR, hs_orthogonal_family Y hYorth, hs_orthogonal_family Y hYorth, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hnn : 0 ≤ ∑ a, ∑ b, ‖Y p a b‖ ^ 2 := by positivity
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simp only [hp, ite_false, norm_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ hnn
    have hω : (-(E p.1 - E p.2)) ≠ 0 := by
      have := hgap p.1 p.2 hp
      intro h0
      rw [neg_eq_zero] at h0
      rw [h0, abs_zero] at this
      linarith
    have hb := PhaseOne.time_average_bound (-(E p.1 - E p.2)) T hω hT
    have hcb : ‖c p‖ ≤ 2 / (T * g) := by
      refine le_trans hb ?_
      rw [abs_neg]
      have := hgap p.1 p.2 hp
      gcongr
    exact pow_le_pow_left₀ (norm_nonneg _) hcb 2


/-- IV.04.T01 (1), the limit of the analysis side, "`ρ̄_T → ρ̄ = ∑ P_E ρ P_E`": for distinct values of
the label on the sectors, the squared Hilbert–Schmidt distance of the time average over `[0, T]` from
`ρ̄` tends to zero as `T` grows. -/
theorem time_average_tends_to_dephase (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℝ)
    (hE : Function.Injective E) (ρ : Matrix n n ℂ) :
    Tendsto (fun T : ℝ => ∑ a, ∑ b, ‖(1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
          (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
            * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b)
          - PhaseOne.dephase P ρ a b‖ ^ 2) atTop (𝓝 0) := by
  classical
  obtain ⟨g, hg, hgap⟩ : ∃ g : ℝ, 0 < g ∧ ∀ i j, i ≠ j → g ≤ |E i - E j| := by
    by_cases hne : (Finset.univ.filter fun p : ι × ι => p.1 ≠ p.2).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : ι × ι => |E p.1 - E p.2|) hne
      refine ⟨|E p.1 - E p.2|, ?_, fun i j hij => ?_⟩
      · have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        exact abs_pos.2 (sub_ne_zero.2 fun h => hp' (hE h))
      · exact hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
    · refine ⟨1, one_pos, fun i j hij => ?_⟩
      exact absurd ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩ hne
  have hlim : Tendsto (fun T : ℝ => (2 / (T * g)) ^ 2
      * ∑ a, ∑ b, ‖(ρ - PhaseOne.dephase P ρ) a b‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => 2 / (T * g)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hg)
    have h2 := (h0.pow 2).mul_const (∑ a, ∑ b, ‖(ρ - PhaseOne.dephase P ρ) a b‖ ^ 2)
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact time_average_hilbert_schmidt_bound P hH hP h1 E g hg hgap ρ T hT

/-- IV.04.T03, the clause "the average over `0 ≤ s ≤ T` of `Tr (ρ_s M)` tends to `Tr (ρ̄ M)`, at the
rate of IV.04.T01 (1)": for any matrix `M` (the ordered product of the insertions),
`|(1/T) ∫₀ᵀ Tr (ρ_s M) ds - Tr (ρ̄ M)| ≤ (2/(T g)) ‖ρ - ρ̄‖ ‖M‖` with Hilbert–Schmidt norms, stated
for the squares. -/
theorem ordered_product_average_bound (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) (E : ι → ℝ)
    (g : ℝ) (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ |E i - E j|) (ρ M : Matrix n n ℂ)
    (T : ℝ) (hT : 0 < T) :
    ‖(1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
          (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
            * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i) * M).trace)
          - (PhaseOne.dephase P ρ * M).trace‖ ^ 2
      ≤ (2 / (T * g)) ^ 2 * (∑ a, ∑ b, ‖(ρ - PhaseOne.dephase P ρ) a b‖ ^ 2)
          * ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  classical
  have hcont : ∀ a b, Continuous fun t : ℝ =>
      (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
        * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b := by
    intro a b
    simp_rw [evolved_blocks P hP h1 E ρ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  set D : n → n → ℂ := fun a b => (1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
      (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
        * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i)) a b)
      - PhaseOne.dephase P ρ a b with hD
  have hsplit : (1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T,
        (NormedSpace.exp ((-(t * Complex.I)) • ∑ i, (E i : ℂ) • P i) * ρ
          * NormedSpace.exp ((t * Complex.I) • ∑ i, (E i : ℂ) • P i) * M).trace)
        - (PhaseOne.dephase P ρ * M).trace
      = ∑ q : n × n, D q.1 q.2 * M q.2 q.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (N := M)]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hD]
        rw [intervalIntegral.integral_mul_const]
        ring
      · intro b _
        exact ((hcont a b).mul continuous_const).intervalIntegrable _ _
    · intro a _
      refine (Continuous.intervalIntegrable ?_ _ _)
      exact continuous_finsetSum _ fun b _ => (hcont a b).mul continuous_const
  rw [hsplit]
  have hcs : ‖∑ q : n × n, D q.1 q.2 * M q.2 q.1‖ ^ 2
      ≤ (∑ q : n × n, ‖D q.1 q.2‖ ^ 2) * ∑ q : n × n, ‖M q.2 q.1‖ ^ 2 := by
    have h1' : ‖∑ q : n × n, D q.1 q.2 * M q.2 q.1‖ ≤ ∑ q : n × n, ‖D q.1 q.2‖ * ‖M q.2 q.1‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul]
    have h2' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun q => ‖D q.1 q.2‖) (fun q => ‖M q.2 q.1‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans h2'
  have hDsum : ∑ q : n × n, ‖D q.1 q.2‖ ^ 2 = ∑ a, ∑ b, ‖D a b‖ ^ 2 :=
    Fintype.sum_prod_type _
  have hMsum : ∑ q : n × n, ‖M q.2 q.1‖ ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hDsum, hMsum] at hcs
  refine hcs.trans ?_
  have hb := time_average_hilbert_schmidt_bound P hH hP h1 E g hg hgap ρ T hT
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end TimeAverageLimit

/-! ### Levels and the mass of the diagonal -/

/-- IV.04.T05, the clause "the long average of the squared return amplitude is the sum of the squared
weights of the levels; a continuous part of the spectral weight contributes nothing to it": for a finite
measure `μ` on the line the values that carry a weight are countably many, and the mass of the diagonal,
`∫ μ({λ}) dμ(λ)`, is the sum of `μ({λ})²` over them. A part of `μ` without weight on single values does
not enter. -/
theorem diagonal_mass_sum_squares (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Set.Countable {x : ℝ | μ {x} ≠ 0}
      ∧ ∫⁻ x, μ {x} ∂μ = ∑' x : {x : ℝ | μ {x} ≠ 0}, μ {(x : ℝ)} ^ 2 := by
  have hc : Set.Countable {x : ℝ | μ {x} ≠ 0} := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : ℝ => ({x} : Set ℝ))
      (fun x => measurableSet_singleton x)
      (fun x y hxy => Set.disjoint_singleton.2 hxy)
    simpa [pos_iff_ne_zero] using h
  refine ⟨hc, ?_⟩
  have hind : (fun x : ℝ => μ {x}) = Set.indicator {x : ℝ | μ {x} ≠ 0} (fun x : ℝ => μ {x}) := by
    funext x
    by_cases hx : μ {x} = 0
    · simp [hx]
    · simp [hx]
  rw [hind, lintegral_indicator hc.measurableSet, lintegral_countable _ hc]
  refine tsum_congr fun x => ?_
  rw [sq]

/-- IV.04.T03, the clause "the statistical state depends on which family of labels is given": on two
levels, for the preparation on the first level, the law with one sector (the two levels not
distinguished by the label) gives the uniform state, and the law with the two levels as separate sectors
of a further label gives the preparation itself; the coarse sector is the sum of the two fine ones. -/
theorem statistical_state_depends_on_labels :
    (!![1, 0; 0, 0] + !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1
      ∧ PhaseOne.statState (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℂ)) !![1, 0; 0, 0]
        ≠ PhaseOne.statState (![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
            !![1, 0; 0, 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [PhaseOne.statState, Matrix.trace, Fin.sum_univ_two] at h00


/-! ### The error of the mean force -/

section MeanForce

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- IV.03.T02, the remainder of Taylor's formula, "`F(x) = F(a) + F'(a)(x - a) + R` with
`|R| ≤ (M/2) |x - a|²`": for a force `F` between normed spaces of any dimension that is twice
differentiable with its second derivative, as a bilinear map, bounded in norm by `M`. -/
theorem second_order_remainder_bound (F : E → G) (F' : E → E →L[ℝ] G)
    (F'' : E → E →L[ℝ] E →L[ℝ] G) (M : ℝ) (hF : ∀ x, HasFDerivAt F (F' x) x)
    (hF' : ∀ x, HasFDerivAt F' (F'' x) x) (hM : ∀ x, ‖F'' x‖ ≤ M) (a y : E) :
    ‖F y - F a - F' a (y - a)‖ ≤ M / 2 * ‖y - a‖ ^ 2 := by
  set v : E := y - a with hv
  have hlip : ∀ x : E, ‖F' x - F' a‖ ≤ M * ‖x - a‖ := fun x =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ)
      (fun z _ => (hF' z).hasFDerivWithinAt) (fun z _ => hM z) convex_univ (Set.mem_univ a)
      (Set.mem_univ x)
  set φ : ℝ → G := fun t => F (a + t • v) - F a - t • F' a v with hφ
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have hφd : ∀ t : ℝ, HasDerivAt φ (F' (a + t • v) v - F' a v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => F (a + t • v)) (F' (a + t • v) v) t :=
      (hF (a + t • v)).comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun t : ℝ => t • F' a v) (F' a v) t := by
      simpa using (hasDerivAt_id t).smul_const (F' a v)
    exact (h1.sub_const (F a)).sub h2
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => M / 2 * ‖v‖ ^ 2 * t ^ 2) (M * ‖v‖ ^ 2 * t) t := by
    intro t
    have h := (hasDerivAt_pow 2 t).const_mul (M / 2 * ‖v‖ ^ 2)
    convert h using 1
    simp
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖F' (a + t • v) v - F' a v‖ ≤ M * ‖v‖ ^ 2 * t := by
    intro t ht
    have h1 : ‖F' (a + t • v) v - F' a v‖ ≤ ‖F' (a + t • v) - F' a‖ * ‖v‖ := by
      rw [← sub_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 := hlip (a + t • v)
    have h3 : ‖a + t • v - a‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [h3] at h2
    calc ‖F' (a + t • v) v - F' a v‖ ≤ ‖F' (a + t • v) - F' a‖ * ‖v‖ := h1
      _ ≤ M * (t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = M * ‖v‖ ^ 2 * t := by ring
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := 0) (b := 1)
    (fun t _ => (hφd t).continuousAt.continuousWithinAt)
    (fun t _ => (hφd t).hasDerivWithinAt) (B := fun t : ℝ => M / 2 * ‖v‖ ^ 2 * t ^ 2)
    (by simp [hφ]) hB hbound (Set.right_mem_Icc.2 zero_le_one)
  have e1 : φ 1 = F y - F a - F' a v := by
    simp only [hφ, one_smul]
    rw [hv, add_sub_cancel]
  rw [e1] at hmain
  simpa using hmain

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace G]

/-- IV.03.T02, the bound of the error of the mean force for a wave, with integrals in the place of
finite sums: for a probability measure on a space of finite dimension (the weight `|ψ|²` of the wave)
with mean place `a` and a finite second moment, and a force whose second derivative is bounded in norm
by `M`: `|⟨F(x)⟩ - F(a)| ≤ (M/2) ⟨|x - a|²⟩`. The remainder of Taylor's formula is not a hypothesis. -/
theorem mean_force_error_measure (μ : Measure E) [IsProbabilityMeasure μ] (F : E → G)
    (F' : E → E →L[ℝ] G) (F'' : E → E →L[ℝ] E →L[ℝ] G) (M : ℝ)
    (hF : ∀ x, HasFDerivAt F (F' x) x) (hF' : ∀ x, HasFDerivAt F' (F'' x) x)
    (hM : ∀ x, ‖F'' x‖ ≤ M) (a : E) (ha : ∫ x, x ∂μ = a)
    (h2 : Integrable (fun x : E => ‖x - a‖ ^ 2) μ) :
    ‖∫ x, F x ∂μ - F a‖ ≤ M / 2 * ∫ x, ‖x - a‖ ^ 2 ∂μ := by
  have hcF : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hsub : Integrable (fun x : E => x - a) μ := by
    refine Integrable.mono' (h2.add (integrable_const (1 : ℝ)))
      (continuous_id.sub continuous_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖x - a‖ - 1), norm_nonneg (x - a)]
  have hid : Integrable (fun x : E => x) μ := by
    exact (hsub.add (integrable_const a)).congr (Eventually.of_forall fun x => by simp)
  have hzero : ∫ x, (x - a) ∂μ = 0 := by
    rw [integral_sub hid (integrable_const a), ha]
    simp
  set R : E → G := fun x => F x - F a - F' a (x - a) with hR
  have hRb : ∀ x, ‖R x‖ ≤ M / 2 * ‖x - a‖ ^ 2 := fun x =>
    second_order_remainder_bound F F' F'' M hF hF' hM a x
  have hRc : Continuous R := by
    simp only [hR]
    exact (hcF.sub continuous_const).sub ((F' a).continuous.comp (continuous_id.sub continuous_const))
  have hRi : Integrable R μ :=
    Integrable.mono' (h2.const_mul (M / 2)) hRc.aestronglyMeasurable (Eventually.of_forall hRb)
  have hlin : Integrable (fun x : E => F' a (x - a)) μ := (F' a).integrable_comp hsub
  have hFe : ∀ x, F x = F a + F' a (x - a) + R x := fun x => by simp only [hR]; abel
  have hint : ∫ x, F x ∂μ = F a + ∫ x, R x ∂μ := by
    have e0 : ∫ x, F x ∂μ = ∫ x, (F a + F' a (x - a) + R x) ∂μ :=
      integral_congr_ae (Eventually.of_forall hFe)
    rw [e0, integral_add (f := fun x => F a + F' a (x - a)) (g := R)
        ((integrable_const (F a)).add hlin) hRi,
      integral_add (f := fun _ => F a) (g := fun x => F' a (x - a)) (integrable_const (F a)) hlin,
      (F' a).integral_comp_comm hsub, hzero]
    simp
  rw [hint, add_sub_cancel_left]
  calc ‖∫ x, R x ∂μ‖ ≤ ∫ x, ‖R x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M / 2 * ‖x - a‖ ^ 2 ∂μ :=
      integral_mono hRi.norm (h2.const_mul (M / 2)) hRb
    _ = M / 2 * ∫ x, ‖x - a‖ ^ 2 ∂μ := integral_const_mul _ _

omit [BorelSpace E] in
/-- IV.03.T02, the clause "for a force of first degree the error is zero", in any dimension and for
a wave: for a probability measure with mean place `a`, the mean of `F(x) = c x + f₀`, `c` linear, is
`F(a)`. -/
theorem first_degree_force_exact_measure (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E →L[ℝ] G) (f₀ : G) (a : E) (hint : Integrable (fun x : E => x) μ)
    (ha : ∫ x, x ∂μ = a) : ∫ x, (c x + f₀) ∂μ = c a + f₀ := by
  rw [integral_add (c.integrable_comp hint) (integrable_const f₀), c.integral_comp_comm hint, ha]
  simp

end MeanForce

/-! ### The distance of the mean trajectory from the classical one -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma scaled_power_deriv (ω : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (ω * r) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (ω * ((ω * s) ^ k / (k.factorial : ℝ))) s := by
  have h1 : HasDerivAt (fun r : ℝ => ω * r) ω s := by
    simpa using (hasDerivAt_id s).const_mul ω
  have h2 := (h1.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
  convert h2 using 1
  have hk : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hk]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

/-- IV.03.C01, the comparison "`m |δ''| ≤ L |δ| + ε` with zero data gives `|δ| ≤ y`", where
`y = (ε/L)(cosh (√(L/m) t) - 1)` is the solution of `m y'' = L y + ε` with zero data: for a function `δ`
with values in a normed space, twice differentiable on `[0, T]`, with `δ(0) = 0`, `δ'(0) = 0` and
`m |δ''| ≤ L |δ| + ε` on `[0, T]`: `|δ| ≤ y` and `m |δ'| ≤ m y' = ε √(m/L) sinh (√(L/m) t)` there. -/
theorem comparison_bound (m L ε T : ℝ) (hm : 0 < m) (hL : 0 < L) (δ δ' δ'' : ℝ → E)
    (hδ : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt δ (δ' s) s)
    (hδ' : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt δ' (δ'' s) s)
    (h0 : δ 0 = 0) (h0' : δ' 0 = 0)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) T, m * ‖δ'' s‖ ≤ L * ‖δ s‖ + ε) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖δ s‖ ≤ ε / L * (Real.cosh (Real.sqrt (L / m) * s) - 1)
        ∧ m * ‖δ' s‖ ≤ ε * Real.sqrt (m / L) * Real.sinh (Real.sqrt (L / m) * s) := by
  intro s₀ hs₀
  have hT : 0 ≤ T := hs₀.1.trans hs₀.2
  have hε : 0 ≤ ε := by
    have := hb 0 ⟨le_rfl, hT⟩
    rw [h0, norm_zero, mul_zero, zero_add] at this
    exact le_trans (mul_nonneg hm.le (norm_nonneg _)) this
  set ω : ℝ := Real.sqrt (L / m) with hω
  have hω2 : ω * ω = L / m := Real.mul_self_sqrt (by positivity)
  have hωpos : 0 < ω := Real.sqrt_pos.2 (by positivity)
  set Y : ℝ → ℝ := fun s => ε / L * (Real.cosh (ω * s) - 1) with hY
  set Y1 : ℝ → ℝ := fun s => ε / L * ω * Real.sinh (ω * s) with hY1
  have hYd : ∀ s, HasDerivAt Y (Y1 s) s := fun s =>
    (AbstractPhysics.Unification.FurtherStatements.comparison_solution m L ε s hm hL).1
  have hY1d : ∀ s, HasDerivAt Y1 ((L * Y s + ε) / m) s := fun s =>
    (AbstractPhysics.Unification.FurtherStatements.comparison_solution m L ε s hm hL).2
  have hcontδ : ContinuousOn δ (Set.Icc 0 T) := fun s hs =>
    (hδ s hs).continuousAt.continuousWithinAt
  have hcontδ' : ContinuousOn δ' (Set.Icc 0 T) := fun s hs =>
    (hδ' s hs).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontδ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  have hYnn : ∀ s, 0 ≤ Y s := fun s => by
    have := Real.one_le_cosh (ω * s)
    simp only [hY]
    have : 0 ≤ ε / L := div_nonneg hε hL.le
    nlinarith
  -- the bounds improve by two orders at each step
  have step : ∀ n : ℕ, (∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖δ s‖ ≤ Y s + C * ((ω * s) ^ (2 * n) / ((2 * n).factorial : ℝ)))
      ∧ (∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖δ' s‖ ≤ Y1 s + C * (ω * ((ω * s) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))) := by
    have rate : ∀ n : ℕ, (∀ s ∈ Set.Icc (0 : ℝ) T,
          ‖δ s‖ ≤ Y s + C * ((ω * s) ^ (2 * n) / ((2 * n).factorial : ℝ))) →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
          ‖δ' s‖ ≤ Y1 s + C * (ω * ((ω * s) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) := by
      intro n hn
      have hBd : ∀ s : ℝ, HasDerivAt
          (fun s => Y1 s + C * (ω * ((ω * s) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))))
          ((L * Y s + ε) / m + C * (ω * (ω * ((ω * s) ^ (2 * n) / ((2 * n).factorial : ℝ))))) s :=
        fun s => (hY1d s).add (((scaled_power_deriv ω (2 * n) s).const_mul ω).const_mul C)
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary hcontδ'
        (fun s hs => (hδ' s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) ?_ hBd ?_
      · rw [h0']
        simp [hY1]
      · intro s hs
        have hs' := Set.Ico_subset_Icc_self hs
        have h1 := hb s hs'
        have h2 := hn s hs'
        have h3 : ‖δ'' s‖ ≤ (L * ‖δ s‖ + ε) / m := by
          rw [le_div_iff₀ hm]; linarith
        refine h3.trans ?_
        have h4 : (L * ‖δ s‖ + ε) / m
            ≤ (L * (Y s + C * ((ω * s) ^ (2 * n) / ((2 * n).factorial : ℝ))) + ε) / m := by
          gcongr
        refine h4.trans (le_of_eq ?_)
        have : L = m * (ω * ω) := by rw [hω2]; field_simp
        rw [this]
        field_simp
        ring
    intro n
    induction n with
    | zero =>
      have base : ∀ s ∈ Set.Icc (0 : ℝ) T,
          ‖δ s‖ ≤ Y s + C * ((ω * s) ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
        intro s hs
        have := hC s hs
        have := hYnn s
        simp
        linarith
      exact ⟨base, rate 0 base⟩
    | succ n ih =>
      have next : ∀ s ∈ Set.Icc (0 : ℝ) T,
          ‖δ s‖ ≤ Y s + C * ((ω * s) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) := by
        have hBd : ∀ s : ℝ, HasDerivAt
            (fun s => Y s + C * ((ω * s) ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ)))
            (Y1 s + C * (ω * ((ω * s) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))) s :=
          fun s => (hYd s).add ((scaled_power_deriv ω (2 * n + 1) s).const_mul C)
        have := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcontδ
          (fun s hs => (hδ s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
          (B := fun s => Y s + C * ((ω * s) ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ)))
          (by rw [h0]; simp [hY]) hBd (fun s hs => ih.2 s (Set.Ico_subset_Icc_self hs))
        exact this
      exact ⟨next, rate (n + 1) next⟩
  have hlim0 : ∀ x : ℝ, Tendsto (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ)) atTop (𝓝 0) :=
    fun x => (FloorSemiring.tendsto_pow_div_factorial_atTop x).comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have hlim1 : ∀ x : ℝ,
      Tendsto (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) atTop (𝓝 0) :=
    fun x => (FloorSemiring.tendsto_pow_div_factorial_atTop x).comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have r1 : ‖δ s₀‖ ≤ Y s₀ := by
    have hl : Tendsto (fun n : ℕ => Y s₀ + C * ((ω * s₀) ^ (2 * n) / ((2 * n).factorial : ℝ)))
        atTop (𝓝 (Y s₀ + C * 0)) := tendsto_const_nhds.add ((hlim0 (ω * s₀)).const_mul C)
    rw [mul_zero, add_zero] at hl
    exact ge_of_tendsto' hl fun n => (step n).1 s₀ hs₀
  have r2 : ‖δ' s₀‖ ≤ Y1 s₀ := by
    have hl : Tendsto (fun n : ℕ => Y1 s₀
        + C * (ω * ((ω * s₀) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))))
        atTop (𝓝 (Y1 s₀ + C * (ω * 0))) :=
      tendsto_const_nhds.add (((hlim1 (ω * s₀)).const_mul ω).const_mul C)
    rw [mul_zero, mul_zero, add_zero] at hl
    exact ge_of_tendsto' hl fun n => (step n).2 s₀ hs₀
  refine ⟨r1, ?_⟩
  have hsq : Real.sqrt (m / L) = m / L * ω := by
    have h1 : Real.sqrt (m / L) * ω = 1 := by
      rw [hω, ← Real.sqrt_mul (by positivity)]
      have : m / L * (L / m) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    have : m / L * ω * ω = 1 := by rw [mul_assoc, hω2]; field_simp
    have hω0 := hωpos.ne'
    field_simp at h1 this ⊢
    nlinarith
  calc m * ‖δ' s₀‖ ≤ m * Y1 s₀ := mul_le_mul_of_nonneg_left r2 hm.le
    _ = ε * Real.sqrt (m / L) * Real.sinh (ω * s₀) := by
      rw [hsq]; simp only [hY1]; field_simp

/-- IV.03.C01, the statement: let the mean place `X` and the mean momentum `P` obey `m X' = P`,
`P' = F(X) + e` with the error `|e| ≤ ε` of IV.03.T02, let the classical trajectory obey `m x' = p`,
`p' = F(x)`, let both start with the same place and momentum, and let `F` satisfy the Lipschitz bound
with the constant `L` between the two trajectories, all up to the time `T`. Then
`|X - x| ≤ (ε/L)(cosh (√(L/m) t) - 1)` and `|P - p| ≤ ε √(m/L) sinh (√(L/m) t)` for `0 ≤ t ≤ T`. -/
theorem mean_trajectory_distance (m L ε T : ℝ) (hm : 0 < m) (hL : 0 < L) (F : E → E)
    (X Pm xc pc e : ℝ → E)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖F (X s) - F (xc s)‖ ≤ L * ‖X s - xc s‖)
    (hX : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt X ((1 / m) • Pm s) s)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt Pm (F (X s) + e s) s)
    (hx : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt xc ((1 / m) • pc s) s)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt pc (F (xc s)) s)
    (he : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖e s‖ ≤ ε)
    (hX0 : X 0 = xc 0) (hP0 : Pm 0 = pc 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖X s - xc s‖ ≤ ε / L * (Real.cosh (Real.sqrt (L / m) * s) - 1)
        ∧ ‖Pm s - pc s‖ ≤ ε * Real.sqrt (m / L) * Real.sinh (Real.sqrt (L / m) * s) := by
  intro s hs
  have hmain := comparison_bound m L ε T hm hL (fun s => X s - xc s)
    (fun s => (1 / m) • (Pm s - pc s)) (fun s => (1 / m) • (F (X s) + e s - F (xc s)))
    (fun s hs => by
      have := (hX s hs).sub (hx s hs)
      rwa [← smul_sub] at this)
    (fun s hs => ((hP s hs).sub (hp s hs)).const_smul (1 / m))
    (by simp [hX0]) (by simp [hP0])
    (fun s hs => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / m), ← mul_assoc,
        mul_one_div_cancel hm.ne', one_mul]
      have e1 : F (X s) + e s - F (xc s) = (F (X s) - F (xc s)) + e s := by abel
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add (hLip s hs) (he s hs))) s hs
  refine ⟨hmain.1, ?_⟩
  have h2 := hmain.2
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / m), ← mul_assoc,
    mul_one_div_cancel hm.ne', one_mul] at h2

end Comparison

/-! ### Ensembles, counted forces, a ray and a body, derived fields -/

section Ensembles

/-- IV.03.T04, the relative fluctuation of the number in an eigenvector of the lowering operator with
the value `α ≠ 0`: the mean and the variance of the weights `e^{-|α|²} |α|^{2n}/n!` are both `|α|²`,
and the quotient of the root of the variance by the mean is `1/|α|`. -/
theorem poisson_relative_fluctuation (α : ℂ) (hα : α ≠ 0) :
    Real.sqrt (‖α‖ ^ 2) / ‖α‖ ^ 2 = 1 / ‖α‖ := by
  have h : 0 < ‖α‖ := norm_pos_iff.2 hα
  rw [Real.sqrt_sq h.le]
  field_simp

/-- IV.03.X02 and IV.09.T02, the identity "`⟨|α|²⟩ = |⟨α⟩|² + Var α`" for a general random amplitude:
for a probability measure and an amplitude with a finite mean and a finite mean square. -/
theorem random_amplitude_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (α : Ω → ℂ) (hα : Integrable α μ)
    (hα2 : Integrable (fun x => ‖α x‖ ^ 2) μ) :
    ∫ x, ‖α x‖ ^ 2 ∂μ = ‖∫ x, α x ∂μ‖ ^ 2 + ∫ x, ‖α x - ∫ y, α y ∂μ‖ ^ 2 ∂μ := by
  set mα : ℂ := ∫ y, α y ∂μ with hm
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : ∫ x, (α x).re ∂μ = mα.re := by
    have := Complex.reCLM.integral_comp_comm hα
    simpa using this
  have him : ∫ x, (α x).im ∂μ = mα.im := by
    have := Complex.imCLM.integral_comp_comm hα
    simpa using this
  have hrei : Integrable (fun x => (α x).re) μ := hα.re
  have himi : Integrable (fun x => (α x).im) μ := hα.im
  have hpt : ∀ x, ‖α x - mα‖ ^ 2
      = ‖α x‖ ^ 2 - 2 * mα.re * (α x).re - 2 * mα.im * (α x).im + ‖mα‖ ^ 2 := by
    intro x
    rw [hsq, hsq, hsq, Complex.sub_re, Complex.sub_im]
    ring
  have e : ∫ x, ‖α x - mα‖ ^ 2 ∂μ
      = ∫ x, ‖α x‖ ^ 2 ∂μ - 2 * mα.re * mα.re - 2 * mα.im * mα.im + ‖mα‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (f := fun x => ‖α x‖ ^ 2 - 2 * mα.re * (α x).re - 2 * mα.im * (α x).im)
        (g := fun _ => ‖mα‖ ^ 2)
        ((hα2.sub (hrei.const_mul _)).sub (himi.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => ‖α x‖ ^ 2 - 2 * mα.re * (α x).re)
        (g := fun x => 2 * mα.im * (α x).im) (hα2.sub (hrei.const_mul _)) (himi.const_mul _),
      integral_sub (f := fun x => ‖α x‖ ^ 2) (g := fun x => 2 * mα.re * (α x).re) hα2
        (hrei.const_mul _),
      integral_const_mul, integral_const_mul, hre, him]
    simp
  rw [e, hsq mα]
  ring

/-- IV.03.X02 and IV.09.T02, the clause "a classical ensemble of amplitudes can reproduce the mean
number, with a suitable variance": for every `n̄ ≥ 0` the ensemble of the two amplitudes `±√n̄` with
equal weights has mean amplitude zero and mean square `n̄`, the mean number of the thermal mixture when
`n̄` is that number. -/
theorem ensemble_matches_mean_number (nbar : ℝ) (h : 0 ≤ nbar) :
    ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt nbar : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (-(Real.sqrt nbar : ℝ) : ℂ) = 0
      ∧ (1 / 2 : ℝ) * ‖((Real.sqrt nbar : ℝ) : ℂ)‖ ^ 2
          + (1 / 2 : ℝ) * ‖(-(Real.sqrt nbar : ℝ) : ℂ)‖ ^ 2 = nbar := by
  constructor
  · ring
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]
    ring

end Ensembles

section CountedForce

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open PhaseOne.CoverageCorrespondencesFurther

/-- IV.05.T01, the step from the rate in `N` to the gradient in the place, for any measure of the
momentum states under the condition of the statement: where the clock rate `N` has the gradient `g`,
`(1/β) ∇ ln z = -⟨ε⟩ ∇N`. -/
theorem counted_force_gradient (μ : Measure Ω) (ε : Ω → ℝ) (β : ℝ) (hβ : β ≠ 0) (N : E → ℝ)
    (g x : E) (hN : HasGradientAt N g x)
    (hz : 0 < ∫ p, Real.exp (-(β * N x * ε p)) ∂μ)
    (hterm : HasDerivAt (fun n : ℝ => ∫ p, Real.exp (-(β * n * ε p)) ∂μ)
      (∫ p, -(β * ε p) * Real.exp (-(β * N x * ε p)) ∂μ) (N x)) :
    HasGradientAt (fun y : E => 1 / β * Real.log (∫ p, Real.exp (-(β * N y * ε p)) ∂μ))
      ((-((∫ p, ε p * Real.exp (-(β * N x * ε p)) ∂μ) / ∫ p, Real.exp (-(β * N x * ε p)) ∂μ))
        • g) x := by
  have h := counted_force_any_states μ ε β (N x) hβ hz hterm
  rw [hasGradientAt_iff_hasFDerivAt] at hN ⊢
  have hc := h.comp_hasFDerivAt x hN
  rw [map_smul]
  exact hc

/-- IV.05.T02, for slow bodies, with `ln z = -β E₀ N - (3/2) ln N + (3/2) ln (2π E₀/(β c²))`: the mean
energy `-∂_β ln z` is `E₀ N + 3/(2β)`; the mean `⟨ε⟩ = -(1/β) ∂_N ln z` is `E₀ + 3/(2βN)`, and `N ⟨ε⟩`
is that mean energy; the rate of the mean energy in `N` is `E₀`. -/
theorem slow_body_mean_energy (β E₀ c N : ℝ) (hβ : 0 < β) (hE : 0 < E₀) (hc : c ≠ 0)
    (hN : 0 < N) :
    HasDerivAt (fun b : ℝ => -(-(b * E₀ * N) - 3 / 2 * Real.log N
        + 3 / 2 * Real.log (2 * Real.pi * E₀ / (b * c ^ 2)))) (E₀ * N + 3 / (2 * β)) β
      ∧ -(1 / β * (-(β * E₀) - 3 / (2 * N))) = E₀ + 3 / (2 * β * N)
      ∧ N * (E₀ + 3 / (2 * β * N)) = E₀ * N + 3 / (2 * β)
      ∧ HasDerivAt (fun n : ℝ => E₀ * n + 3 / (2 * β)) E₀ N := by
  have hc2 : 0 < c ^ 2 := by positivity
  refine ⟨?_, by field_simp; ring, by field_simp, ?_⟩
  · have hinner : HasDerivAt (fun b : ℝ => 2 * Real.pi * E₀ / (b * c ^ 2))
        (-(2 * Real.pi * E₀ * c ^ 2) / (β * c ^ 2) ^ 2) β := by
      have h1 : HasDerivAt (fun b : ℝ => b * c ^ 2) (c ^ 2) β := by
        simpa using (hasDerivAt_id β).mul_const (c ^ 2)
      have h2 := (hasDerivAt_const β (2 * Real.pi * E₀)).div h1 (by positivity)
      convert h2 using 1
      ring
    have hlog := hinner.log (by positivity)
    have h1 : HasDerivAt (fun b : ℝ => b * E₀ * N) (E₀ * N) β := by
      have := ((hasDerivAt_id β).mul_const E₀).mul_const N
      simpa using this
    have h := ((h1.neg.sub_const (3 / 2 * Real.log N)).add (hlog.const_mul (3 / 2))).neg
    convert h using 1
    have hπ := Real.pi_pos
    field_simp
    ring
  · have := ((hasDerivAt_id N).const_mul E₀).add_const (3 / (2 * β))
    simpa using this

omit [CompleteSpace E] in
/-- IV.05.T02, the substitution of the rates in the split `f = -∇U + T∇S`: with the force
`f = -⟨ε⟩ ∇N` and `∇U = (⟨ε⟩ - β N Var ε) ∇N`, the entropic part `f + ∇U` is `-β N Var ε ∇N`. -/
theorem entropic_part_from_rates (ebar var β N : ℝ) (g : E) :
    (-ebar) • g + (ebar - β * N * var) • g = (-(β * N * var)) • g := by
  rw [← add_smul]
  congr 1
  ring

open AbstractPhysics.Unification.FurtherStatements AbstractPhysics.AbstractStructure.Statistics in
/-- IV.05.T03, the first-order difference: for a beam with the energy `ε_beam` of its one momentum
matched to the counted mean force at the background `N_A`, `ε_beam = ⟨ε⟩` at `N_A`, the coefficient of
`∇N` in the difference of the force of the beam and the counted force, `-ε_beam + ⟨ε⟩_N`, is zero at
`N = N_A` and has there the rate `-β Var ε` in `N`, for finitely many levels. -/
theorem beam_differs_first_order {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ)
    (β NA εb : ℝ) (hmatch : εb = levelMoment s ε 1 (β * NA) / levelMoment s ε 0 (β * NA)) :
    (-εb) - (-(levelMoment s ε 1 (β * NA) / levelMoment s ε 0 (β * NA))) = 0
      ∧ HasDerivAt (fun n : ℝ => (-εb) - (-(levelMoment s ε 1 (β * n) / levelMoment s ε 0 (β * n))))
        (-(β * (levelMoment s ε 2 (β * NA) / levelMoment s ε 0 (β * NA)
          - (levelMoment s ε 1 (β * NA) / levelMoment s ε 0 (β * NA)) ^ 2))) NA := by
  refine ⟨by rw [hmatch]; ring, ?_⟩
  have h := mean_energy_response s hs ε β NA
  have h2 := (h.neg).const_sub (-εb)
  convert h2 using 1
  ring

end CountedForce

section RayAndBody

/-- IV.06.T03, the acceleration of a slow body in the factor of cycles `N = e^{-κσ/c²}`: the
acceleration at rest `-c² N ∇N` is `κ N² ∇σ`; its coefficient `κ N²` is `κ` at `σ = 0` and differs from
`κ` by at most `|κ| · 4 |κσ|/c²` where `2|κσ|/c² ≤ 1`, so that the acceleration is `κ ∇σ` to first
order in `σ`. -/
theorem slow_body_acceleration_factor (κ c σ : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.exp (-(κ / c ^ 2) * s))
        (-(κ / c ^ 2) * Real.exp (-(κ / c ^ 2) * σ)) σ
      ∧ -c ^ 2 * Real.exp (-(κ / c ^ 2) * σ) * (-(κ / c ^ 2) * Real.exp (-(κ / c ^ 2) * σ))
          = κ * Real.exp (-(κ / c ^ 2) * σ) ^ 2
      ∧ κ * Real.exp (-(κ / c ^ 2) * 0) ^ 2 = κ
      ∧ (|2 * (κ / c ^ 2) * σ| ≤ 1 →
          |κ * Real.exp (-(κ / c ^ 2) * σ) ^ 2 - κ| ≤ |κ| * (2 * |2 * (κ / c ^ 2) * σ|)) := by
  refine ⟨?_, by field_simp, by simp, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => -(κ / c ^ 2) * s) (-(κ / c ^ 2)) σ := by
      simpa using (hasDerivAt_id σ).const_mul (-(κ / c ^ 2))
    have := h1.exp
    convert this using 1
    ring
  · intro hsmall
    have e : κ * Real.exp (-(κ / c ^ 2) * σ) ^ 2 - κ
        = κ * (Real.exp (-(2 * (κ / c ^ 2) * σ)) - 1) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hx : |-(2 * (κ / c ^ 2) * σ)| ≤ 1 := by rwa [abs_neg]
    have := Real.abs_exp_sub_one_le hx
    rwa [abs_neg] at this

end RayAndBody

section DerivedFields

open AbstractPhysics.ClassicalPhysics.Electromagnetism Matrix

/-- IV.06.T02 (2), the clause "plane waves with non-zero derived fields": for `k ≠ 0`, a transverse
amplitude `a ≠ 0` and the relation `ρ_s ω² = H |k|²` with `H > 0`, the derived fields `X` and `Y` of
the wave are not zero. -/
theorem transverse_wave_fields_nonzero (ρs H s : ℝ) (k a : Fin 3 → ℝ) (hH : 0 < H)
    (hk : k ≠ 0) (ha : a ≠ 0) (hT : k ⬝ᵥ a = 0) (hd : ρs * s ^ 2 = H * (k ⬝ᵥ k)) :
    genX s k a 0 ≠ 0 ∧ genY k a ≠ 0 := by
  have hkk : 0 < k ⬝ᵥ k := by
    simpa using dotProduct_star_self_pos_iff.2 hk
  have haa : 0 < a ⬝ᵥ a := by
    simpa using dotProduct_star_self_pos_iff.2 ha
  have hs : s ≠ 0 := by
    intro h0
    rw [h0] at hd
    have : 0 < H * (k ⬝ᵥ k) := mul_pos hH hkk
    simp at hd
    rcases hd with h | h
    · exact hH.ne' h
    · exact hk h
  constructor
  · intro h
    have : s • a = 0 := by simpa [genX] using h
    rcases smul_eq_zero.1 this with h | h
    · exact hs h
    · exact ha h
  · intro h
    have hcc := cross_dot_cross k a k a
    rw [show k ⨯₃ a = 0 from h] at hcc
    rw [hT, dotProduct_comm a k, hT] at hcc
    simp at hcc
    rcases hcc with h | h
    · exact hk h
    · exact ha h

end DerivedFields

section BodyRate

open AbstractPhysics.SpacetimePhysics.MassAndInertia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- IV.06.P01, condition 2, "a body has, in the reference time, the constant `N c_*`": the rate of
place of a body with the energy `N ε(k)`, `ε = √(c² |k|² + Ω²)`, is `N c² k / ε` in any dimension; along
a unit direction it is the function `N c² κ / √(c² κ² + Ω²)`, whose limit at large wave numbers is
`N c`. -/
theorem body_rate_in_background (N c Ω : ℝ) (k : E) (hΩ : 0 < Ω) :
    HasFDerivAt (fun κ : E => N * Real.sqrt (c ^ 2 * ‖κ‖ ^ 2 + Ω ^ 2))
        (innerSL ℝ ((N * (c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2))) • k)) k
      ∧ ∀ (e : E) (t : ℝ), ‖e‖ = 1 →
          inner ℝ e ((N * (c ^ 2 / Real.sqrt (c ^ 2 * ‖t • e‖ ^ 2 + Ω ^ 2))) • (t • e))
            = N * (c ^ 2 * t / Real.sqrt (c ^ 2 * t ^ 2 + Ω ^ 2)) := by
  constructor
  · have h := (rate_of_place_space c Ω k hΩ).const_mul N
    convert h using 1
    ext y
    simp
    ring
  · intro e t he
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he, norm_smul, he,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring

end BodyRate

/-! ### Integral weights, finite observation, the number of quanta, thermal readings -/

section Holomorphic

/-- IV.08.X02, the remark "integrality needs a further condition, such as a holomorphic and
single-valued continuation to the non-zero complex numbers": a function that is holomorphic on the
non-zero complex numbers, multiplicative there and not identically zero is `z ↦ z^k` for a whole
number `k`. -/
theorem holomorphic_multiplicative_integral_weight (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {z : ℂ | z ≠ 0})
    (hmul : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → F (z * w) = F z * F w)
    (hne : ∃ z : ℂ, z ≠ 0 ∧ F z ≠ 0) :
    ∃ k : ℤ, ∀ z : ℂ, z ≠ 0 → F z = z ^ k := by
  obtain ⟨z₀, hz₀, hFz₀⟩ := hne
  have hF1 : F 1 = 1 := by
    have h := hmul z₀ 1 hz₀ one_ne_zero
    rw [mul_one] at h
    have h' : F z₀ * F 1 = F z₀ * 1 := by rw [mul_one]; exact h.symm
    exact mul_left_cancel₀ hFz₀ h'
  set g : ℂ → ℂ := fun w => F (Complex.exp w) with hg
  have hgd : Differentiable ℂ g := by
    intro w
    have h1 : DifferentiableAt ℂ F (Complex.exp w) :=
      hF.differentiableAt (isOpen_ne.mem_nhds (Complex.exp_ne_zero w))
    exact h1.comp w Complex.differentiable_exp.differentiableAt
  have hgadd : ∀ w h : ℂ, g (w + h) = g w * g h := by
    intro w h
    simp only [hg]
    rw [Complex.exp_add]
    exact hmul _ _ (Complex.exp_ne_zero w) (Complex.exp_ne_zero h)
  have hg0 : g 0 = 1 := by simp [hg, hF1]
  set c : ℂ := deriv g 0 with hc
  have hderiv : ∀ w : ℂ, HasDerivAt g (g w * c) w := by
    intro w
    have h1 : HasDerivAt (fun h : ℂ => g (w + h)) (deriv g w) 0 := by
      have h0 : HasDerivAt g (deriv g w) (w + 0) := by
        rw [add_zero]; exact (hgd w).hasDerivAt
      exact h0.comp_const_add w 0
    have h2 : HasDerivAt (fun h : ℂ => g w * g h) (g w * c) 0 :=
      ((hgd 0).hasDerivAt).const_mul (g w)
    have e : (fun h : ℂ => g (w + h)) = fun h : ℂ => g w * g h := funext fun h => hgadd w h
    rw [e] at h1
    have := h1.unique h2
    rw [← this]
    exact (hgd w).hasDerivAt
  set φ : ℂ → ℂ := fun w => g w * Complex.exp (-(c * w)) with hφ
  have hφd : ∀ w : ℂ, HasDerivAt φ 0 w := by
    intro w
    have h1 : HasDerivAt (fun w : ℂ => -(c * w)) (-c) w := by
      have h := (hasDerivAt_id w).const_mul (-c)
      rw [mul_one] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp
    have h2 := (hderiv w).mul h1.cexp
    convert h2 using 1
    ring
  have hconst : ∀ w : ℂ, φ w = φ 0 :=
    fun w => is_const_of_deriv_eq_zero (fun w => (hφd w).differentiableAt)
      (fun w => (hφd w).deriv) w 0
  have hgexp : ∀ w : ℂ, g w = Complex.exp (c * w) := by
    intro w
    have h := hconst w
    simp only [hφ, mul_zero, neg_zero, Complex.exp_zero, mul_one, hg0] at h
    have hne0 : Complex.exp (-(c * w)) ≠ 0 := Complex.exp_ne_zero _
    have : g w = Complex.exp (c * w) * (g w * Complex.exp (-(c * w))) := by
      rw [mul_comm (g w), ← mul_assoc, ← Complex.exp_add]
      simp
    rw [this, h, mul_one]
  have hper : Complex.exp (c * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← hgexp]
    simp only [hg]
    rw [Complex.exp_two_pi_mul_I, hF1]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hper
  have hck : c = k := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero]
    exact mul_right_cancel₀ h2pi hk
  refine ⟨k, fun z hz => ?_⟩
  have h1 : F z = g (Complex.log z) := by
    simp only [hg]
    rw [Complex.exp_log hz]
  rw [h1, hgexp, hck, Complex.exp_intCast_mul, Complex.exp_log hz]

end Holomorphic

section FiniteObservationTerms

/-- IV.08.T07 (2), the clause "the average of the squared return amplitude over `[-T, T]` differs
from its limit by terms of the order `a/(T |E - E'|)` for each pair of energies": the term of the pair
of levels `E ≠ E'` with weights `p`, `p'` is `p p' sinc (T (E - E')/a)`, the average over `[-T, T]` of
the phase `e^{-it(E - E')/a}` being that kernel, and its modulus is at most `p p' a/(T |E - E'|)`. -/
theorem return_average_term_bound (p p' E E' a T : ℝ) (hp : 0 ≤ p) (hp' : 0 ≤ p') (ha : 0 < a)
    (hT : 0 < T) (hE : E ≠ E') :
    |p * p' * Real.sinc (T * ((E - E') / a))| ≤ p * p' * (a / (T * |E - E'|)) := by
  have hd : E - E' ≠ 0 := sub_ne_zero.2 hE
  have hx : T * ((E - E') / a) ≠ 0 := by positivity
  rw [abs_mul, abs_of_nonneg (mul_nonneg hp hp')]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hp')
  rw [Real.sinc_of_ne_zero hx, abs_div, abs_mul, abs_div, abs_of_pos hT, abs_of_pos ha]
  have h1 : |Real.sin (T * ((E - E') / a))| ≤ 1 := Real.abs_sin_le_one _
  have hpos : 0 < T * (|E - E'| / a) := by have := abs_pos.2 hd; positivity
  rw [div_le_iff₀ hpos]
  have e : a / (T * |E - E'|) * (T * (|E - E'| / a)) = 1 := by
    have := abs_pos.2 hd
    field_simp
  rw [e]
  exact h1

/-- IV.08.T07 (2), the clause "two levels of equal weight at the distance `Δ` and their bands of one
shape both have return amplitude zero at `t = π a/Δ`", for the bands: for two bands of equal weight
whose spectral weights are one distribution `ν` placed at `E` and at `E + Δ`, the return amplitude at
`t = π a/Δ` is zero. -/
theorem two_bands_return_zero (ν : Measure ℝ) (E Δ a : ℝ) (hΔ : Δ ≠ 0) (ha : a ≠ 0) :
    (1 / 2 : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(Real.pi * a / Δ * (E + x) / a) : ℝ) : ℂ)) ∂ν
      + (1 / 2 : ℂ)
        * ∫ x, Complex.exp (Complex.I * ((-(Real.pi * a / Δ * (E + Δ + x) / a) : ℝ) : ℂ)) ∂ν
      = 0 := by
  have e : ∀ x : ℝ, Complex.exp (Complex.I * ((-(Real.pi * a / Δ * (E + Δ + x) / a) : ℝ) : ℂ))
      = -Complex.exp (Complex.I * ((-(Real.pi * a / Δ * (E + x) / a) : ℝ) : ℂ)) := by
    intro x
    have e1 : (-(Real.pi * a / Δ * (E + Δ + x) / a) : ℝ)
        = -(Real.pi * a / Δ * (E + x) / a) - Real.pi := by
      field_simp
      ring
    rw [e1]
    push_cast
    rw [mul_sub, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  simp_rw [e]
  rw [integral_neg]
  ring

end FiniteObservationTerms

section NumberExpectation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open AbstractPhysics.Unification.QuantumClassicalCorrespondence in
/-- IV.09.T02, the clause "`⟨a† a⟩ = ‖a ψ‖²`" and with it the equivalence of the statement: for
lowering and raising operators that are adjoint to each other and a unit vector `ψ`, the mean number
`⟨ψ, a† a ψ⟩` is `‖a ψ‖²`, and it equals the square `|⟨a⟩|²` of the modulus of the mean amplitude, the
energy of the classical field of that amplitude in units of `a ω`, exactly when `ψ` is an eigenvector
of the lowering operator. -/
theorem number_expectation_norm_sq (a ad : V →ₗ[ℂ] V)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ : V) (hψ : ‖ψ‖ = 1) :
    inner ℂ ψ ((ad * a) ψ) = ((‖a ψ‖ ^ 2 : ℝ) : ℂ)
      ∧ (inner ℂ ψ ((ad * a) ψ) = ((‖inner ℂ ψ (a ψ)‖ ^ 2 : ℝ) : ℂ) ↔ ∃ α : ℂ, a ψ = α • ψ) := by
  have h1 : inner ℂ ψ ((ad * a) ψ) = ((‖a ψ‖ ^ 2 : ℝ) : ℂ) := by
    have e : (ad * a) ψ = ad (a ψ) := rfl
    rw [e, ← inner_conj_symm, hadj, inner_self_eq_norm_sq_to_K]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, ← energy_equals_mean_field_iff ψ (a ψ) hψ]
  constructor
  · intro h
    exact_mod_cast h.symm
  · intro h
    exact_mod_cast h.symm

end NumberExpectation

section ThermalReadings

open AbstractPhysics.AbstractStructure.Statistics

variable {ι : Type*}

/-- IV.02.T07 (1), the clause "its values fill the open interval between the least and the greatest
level", the part that no other value is attained: on the Gibbs family of levels that are not all equal,
the mean energy at every `β` lies strictly above some level and strictly below another. -/
theorem gibbs_mean_energy_strictly_between (s : Finset ι) (E : ι → ℝ)
    (h : ∃ i ∈ s, ∃ j ∈ s, E i ≠ E j) (β : ℝ) :
    (∃ i ∈ s, E i < levelMoment s E 1 β / levelMoment s E 0 β)
      ∧ ∃ j ∈ s, levelMoment s E 1 β / levelMoment s E 0 β < E j := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  have hs : s.Nonempty := ⟨i, hi⟩
  obtain ⟨lo, hlo, hlomin⟩ := Finset.exists_min_image s E hs
  obtain ⟨hi', hhi, hhimax⟩ := Finset.exists_max_image s E hs
  have hlt : E lo < E hi' := by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact lt_of_le_of_lt (hlomin i hi) (lt_of_lt_of_le h1 (hhimax j hj))
    · exact lt_of_le_of_lt (hlomin j hj) (lt_of_lt_of_le h1 (hhimax i hi))
  have hZ : 0 < levelMoment s E 0 β := by
    unfold levelMoment
    exact Finset.sum_pos (fun k _ => by positivity) hs
  have e0 : ∀ c : ℝ, c * levelMoment s E 0 β = ∑ k ∈ s, c * Real.exp (-β * E k) := by
    intro c
    unfold levelMoment
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : levelMoment s E 1 β = ∑ k ∈ s, E k * Real.exp (-β * E k) := by
    unfold levelMoment
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨⟨lo, hlo, ?_⟩, ⟨hi', hhi, ?_⟩⟩
  · rw [lt_div_iff₀ hZ, e0, e1]
    exact Finset.sum_lt_sum
      (fun k hk => mul_le_mul_of_nonneg_right (hlomin k hk) (Real.exp_pos _).le)
      ⟨hi', hhi, mul_lt_mul_of_pos_right hlt (Real.exp_pos _)⟩
  · rw [div_lt_iff₀ hZ, e0, e1]
    exact Finset.sum_lt_sum
      (fun k hk => mul_le_mul_of_nonneg_right (hhimax k hk) (Real.exp_pos _).le)
      ⟨lo, hlo, mul_lt_mul_of_pos_right hlt (Real.exp_pos _)⟩

open AbstractPhysics.ClassicalPhysics.Thermodynamics in
/-- IV.02.T07 (1), the clause "when the levels are also moved, `Ṡ = β (U̇ - ∑ pᵢ Ėᵢ)`": for Gibbs
weights with `ln pᵢ = -β Eᵢ - ln Z` at the time considered, the entropy and the mean energy have rates
related in this way. -/
theorem gibbs_thermal_relation (s : Finset ι) (p E : ι → ℝ → ℝ) (dp dE : ι → ℝ)
    (β lnZ t : ℝ) (hβ : β ≠ 0)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (dp i) t) (hE : ∀ i ∈ s, HasDerivAt (E i) (dE i) t)
    (hpos : ∀ i ∈ s, p i t ≠ 0)
    (hG : ∀ i ∈ s, Real.log (p i t) = -β * E i t - lnZ) (hsum : ∑ i ∈ s, dp i = 0) :
    ∃ S' U' : ℝ, HasDerivAt (fun x => ∑ i ∈ s, Real.negMulLog (p i x)) S' t
      ∧ HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x) U' t
      ∧ S' = β * (U' - ∑ i ∈ s, p i t * dE i) := by
  obtain ⟨h1, h2⟩ := gibbs_energy_rate s p E dp dE β lnZ t hβ hp hE hpos hG hsum
  refine ⟨_, _, h1, h2, ?_⟩
  field_simp
  ring

end ThermalReadings

/-! ### Numbers of the chain, mixtures, rays, the cubic force, composition of the law -/

section ChainNumbers

private lemma tanh_eq_exp_two (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h2]
  field_simp

set_option maxRecDepth 100000 in
/-- IV.07.X01 (b), the two numbers: for `K = 1` and the factor four the rule `K ↦ K/b` gives `0.25`,
while the change of the chain, `tanh K' = tanh⁴ K`, gives a coupling within `5·10⁻⁵` of `0.3501`. -/
theorem chain_factor_four_values :
    (1 : ℝ) / 4 = 0.25
      ∧ ∀ K' : ℝ, Real.tanh K' = Real.tanh 1 ^ 4 → |K' - 0.3501| < 0.00005 := by
  refine ⟨by norm_num, fun K' hK' => ?_⟩
  -- bounds for `tanh 1`
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hexp2 : Real.exp (2 * 1) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h2lo : (7.389056 : ℝ) < Real.exp (2 * 1) := by rw [hexp2]; nlinarith
  have h2hi : Real.exp (2 * 1) < (7.389057 : ℝ) := by rw [hexp2]; nlinarith
  have ht := tanh_eq_exp_two 1
  have htlo : (0.7615941 : ℝ) < Real.tanh 1 := by
    rw [ht, lt_div_iff₀ (by positivity)]; linarith
  have hthi : Real.tanh 1 < (0.7615942 : ℝ) := by
    rw [ht, div_lt_iff₀ (by positivity)]; linarith
  have hqlo : (0.336429 : ℝ) < Real.tanh 1 ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ htlo (by norm_num) (by norm_num))
  have hqhi : Real.tanh 1 ^ 4 < (0.336431 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hthi (by linarith) (by norm_num)) (by norm_num)
  -- the exponential of `2 K'`
  set q : ℝ := Real.tanh 1 ^ 4 with hq
  have hK := tanh_eq_exp_two K'
  rw [hK'] at hK
  have hpos := Real.exp_pos (2 * K')
  have hr : Real.exp (2 * K') = (1 + q) / (1 - q) := by
    have h1 : q * (Real.exp (2 * K') + 1) = Real.exp (2 * K') - 1 := by
      rw [hK]; field_simp
    rw [eq_div_iff (by linarith)]
    linarith
  have hrlo : (2.01396 : ℝ) < Real.exp (2 * K') := by
    rw [hr, lt_div_iff₀ (by linarith)]; linarith
  have hrhi : Real.exp (2 * K') < (2.0143 : ℝ) := by
    rw [hr, div_lt_iff₀ (by linarith)]; linarith
  -- the exponentials of `0.7001` and `0.7003`
  have hb1 := Real.exp_bound (x := (0.7001 : ℝ)) (by rw [abs_of_pos] <;> norm_num) (n := 10)
    (by norm_num)
  have hb2 := Real.exp_bound (x := (0.7003 : ℝ)) (by rw [abs_of_pos] <;> norm_num) (n := 10)
    (by norm_num)
  have hu : Real.exp (0.7001 : ℝ) < 2.01396 := by
    have h := (abs_sub_le_iff.1 hb1).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.7001)] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hl : (2.0143 : ℝ) < Real.exp (0.7003 : ℝ) := by
    have h := (abs_sub_le_iff.1 hb2).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.7003)] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1 : (0.7001 : ℝ) < 2 * K' := Real.exp_lt_exp.1 (hu.trans hrlo)
  have h2 : 2 * K' < (0.7003 : ℝ) := Real.exp_lt_exp.1 (hrhi.trans hl)
  rw [abs_lt]
  constructor <;> linarith

end ChainNumbers

section ThermalMixture

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open AbstractPhysics.Unification.FurtherStatements in
/-- IV.03.X02, the clause "a thermal mixture also has mean amplitude zero": for states `ψ_n` of
exactly `n` quanta and any weights `w_n`, the mean amplitude `∑ w_n ⟨ψ_n, a ψ_n⟩` of the mixture is
zero. -/
theorem thermal_mixture_mean_amplitude_zero (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hN : ∀ x y, inner ℂ ((ad * a) x) y = inner ℂ x ((ad * a) y)) (ψ : ℕ → V)
    (hnum : ∀ n : ℕ, (ad * a) (ψ n) = (n : ℂ) • ψ n) (w : ℕ → ℝ) :
    ∑' n : ℕ, (w n : ℂ) * inner ℂ (ψ n) (a (ψ n)) = 0 := by
  have hz : ∀ n : ℕ, (w n : ℂ) * inner ℂ (ψ n) (a (ψ n)) = 0 := by
    intro n
    have := number_state_mean_amplitude_zero a ad h hN (ψ n) (n : ℝ) (by simpa using hnum n)
    rw [this, mul_zero]
  simp_rw [hz]
  exact tsum_zero

end ThermalMixture

section Rays

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

open PhaseOne.CoverageCorrespondencesFurther in
/-- IV.01.T03, the clause "the group itself changes by a phase", read on the vectors, for a bounded
`H`: the vector evolved with `H + C` is the vector evolved with `H` times a factor of modulus one, so
the ray is the same. -/
theorem shift_leaves_rays (H : V →L[ℂ] V) (C a t : ℝ) (ψ : V) :
    NormedSpace.exp ((-(Complex.I * (t / a)) : ℂ) • (H + (C : ℂ) • (1 : V →L[ℂ] V))) ψ
        = Complex.exp (-(Complex.I * (t * C / a))) • NormedSpace.exp ((-(Complex.I * (t / a)) : ℂ) • H) ψ
      ∧ ‖Complex.exp (-(Complex.I * (t * C / a)))‖ = 1 := by
  constructor
  · rw [(shift_is_phase_of_group H C a t).1]
    rfl
  · have e : -(Complex.I * ((t : ℂ) * C / a)) = ((-(t * C / a) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]

end Rays

section CubicForce

/-- IV.03.T02, the cubic case for a wave: for a probability measure on the line with mean place `a`
and finite second and third central moments, `⟨x³⟩ - a³ = 3 a σ² + μ₃`. -/
theorem cubic_force_mean_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (h1 : Integrable (fun x : ℝ => x) μ) (ha : ∫ x, x ∂μ = a)
    (h2 : Integrable (fun x : ℝ => (x - a) ^ 2) μ) (h3 : Integrable (fun x : ℝ => (x - a) ^ 3) μ) :
    ∫ x, x ^ 3 ∂μ - a ^ 3 = 3 * a * ∫ x, (x - a) ^ 2 ∂μ + ∫ x, (x - a) ^ 3 ∂μ := by
  have hsub : Integrable (fun x : ℝ => x - a) μ := h1.sub (integrable_const a)
  have hzero : ∫ x, (x - a) ∂μ = 0 := by
    rw [integral_sub h1 (integrable_const a), ha]; simp
  have e : ∀ x : ℝ, x ^ 3 = a ^ 3 + 3 * a ^ 2 * (x - a) + 3 * a * (x - a) ^ 2 + (x - a) ^ 3 :=
    fun x => by ring
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_add (f := fun x => a ^ 3 + 3 * a ^ 2 * (x - a) + 3 * a * (x - a) ^ 2)
      (g := fun x => (x - a) ^ 3)
      (((integrable_const _).add (hsub.const_mul _)).add (h2.const_mul _)) h3,
    integral_add (f := fun x => a ^ 3 + 3 * a ^ 2 * (x - a)) (g := fun x => 3 * a * (x - a) ^ 2)
      ((integrable_const _).add (hsub.const_mul _)) (h2.const_mul _),
    integral_add (f := fun _ => a ^ 3) (g := fun x => 3 * a ^ 2 * (x - a)) (integrable_const _)
      (hsub.const_mul _),
    integral_const_mul, integral_const_mul, hzero]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

end CubicForce

section Composition

open Matrix

/-- IV.04.X01: two uncoupled systems of two levels with equal gaps and weights `p₁`, `p₂` on the
lower levels. The product of the two states is diagonal with the weights `w(i, j)`; the statistical
state of the whole, with the total energy as its one label, gives to each of the two states of the
middle sector the weight `(p₁(1 - p₂) + (1 - p₁)p₂)/2` and leaves the other two weights; it is the
product state exactly when `p₁(1 - p₂) = (1 - p₁)p₂`, that is, for equal ratios of the weights in the
two systems. -/
theorem largest_entropy_composition (p₁ p₂ : ℝ) :
    let w : Fin 2 × Fin 2 → ℝ := fun q => ![p₁, 1 - p₁] q.1 * ![p₂, 1 - p₂] q.2
    let P : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun e =>
      Matrix.diagonal fun q => if q.1.val + q.2.val = e.val then 1 else 0
    PhaseOne.statState P (Matrix.diagonal w)
        = Matrix.diagonal (fun q : Fin 2 × Fin 2 =>
            if q.1.val + q.2.val = 1 then (p₁ * (1 - p₂) + (1 - p₁) * p₂) / 2 else w q)
      ∧ (PhaseOne.statState P (Matrix.diagonal w) = Matrix.diagonal w
          ↔ p₁ * (1 - p₂) = (1 - p₁) * p₂) := by
  intro w P
  have hstat : PhaseOne.statState P (Matrix.diagonal w)
      = Matrix.diagonal (fun q : Fin 2 × Fin 2 =>
          if q.1.val + q.2.val = 1 then (p₁ * (1 - p₂) + (1 - p₁) * p₂) / 2 else w q) := by
    have c0 : (Finset.univ.filter fun x : Fin 2 × Fin 2 => x.1 = 0 ∧ x.2 = 0).card = 1 := by decide
    have c1 : (Finset.univ.filter fun x : Fin 2 × Fin 2 => x.1.val + x.2.val = 1).card = 2 := by
      decide
    have c2 : (Finset.univ.filter fun x : Fin 2 × Fin 2 => x.1.val + x.2.val = 2).card = 1 := by
      decide
    ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [PhaseOne.statState, P, w, Fin.sum_univ_three, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.trace, c0, c1, c2]
  refine ⟨hstat, ?_⟩
  rw [hstat, Matrix.diagonal_eq_diagonal_iff]
  constructor
  · intro h
    have h01 := h (0, 1)
    simp [w] at h01
    linarith
  · intro h q
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [w] <;> linarith

end Composition

/-! ### One oscillator at a temperature; every configuration its own sector -/

section Oscillator

private lemma exp_third_order_tendsto :
    Tendsto (fun x : ℝ => (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have hb : ∀ᶠ x : ℝ in 𝓝[≠] 0,
      ‖(Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3 - 1 / 6‖ ≤ 5 / 96 * |x| := by
    have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx hx0
    have hx1 : |x| ≤ 1 := abs_le.2 hx
    have hne : x ≠ 0 := hx0
    have h := Real.exp_bound hx1 (n := 4) (by norm_num)
    have hs : ∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hs] at h
    have e : (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3 - 1 / 6
        = (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 3 := by
      field_simp
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
    ring
  have h0 : Tendsto (fun x : ℝ => 5 / 96 * |x|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 5 / 96 * |x|) (𝓝 0) (𝓝 (5 / 96 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simp only [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := squeeze_zero_norm' hb h0
  have h2 := h1.add_const (1 / 6 : ℝ)
  simpa using h2

/-- IV.03.T06, the expansions, with `x = β a ω → 0` from above: the excess of the mean energy with
the half quantum over the classical `1/β`, in units of `1/β`, divided by `x²`, tends to `1/12` (the
excess is `β (aω)²/12` to leading order); with the ground level as reference the ratio `x/(e^x - 1)` of
the quantum to the classical mean energy is `1 - x/2` to first order; the ratio of the variances of the
energy, `e^x/(e^x - 1)²` against `1/x²` in units of `(aω)²`, tends to one, and their difference tends to
`-1/12`. -/
theorem oscillator_expansions :
    Tendsto (fun x : ℝ => (x * (1 / 2 + 1 / (Real.exp x - 1)) - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 12))
      ∧ Tendsto (fun x : ℝ => (x / (Real.exp x - 1) - 1) / x) (𝓝[>] 0) (𝓝 (-(1 / 2)))
      ∧ Tendsto (fun x : ℝ => Real.exp x / (Real.exp x - 1) ^ 2 / (1 / x ^ 2)) (𝓝[>] 0) (𝓝 1)
      ∧ Tendsto (fun x : ℝ => Real.exp x / (Real.exp x - 1) ^ 2 - 1 / x ^ 2) (𝓝[>] 0)
          (𝓝 (-(1 / 12))) := by
  set E2 : ℝ → ℝ := fun x => (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3 with hE2
  have hlt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have t2 : Tendsto E2 (𝓝[>] 0) (𝓝 (1 / 6)) := exp_third_order_tendsto.mono_left hlt
  have tx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- `(e^x - 1)/x` in terms of the third-order quotient
  set E0 : ℝ → ℝ := fun x => 1 + x / 2 + x ^ 2 * E2 x with hE0
  have t0 : Tendsto E0 (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tx.div_const 2) |>.add ((tx.pow 2).mul t2)
    simpa using h
  have hexp : ∀ x : ℝ, 0 < x → Real.exp x = 1 + x * E0 x := by
    intro x hx
    simp only [hE0, hE2]
    field_simp
    ring
  have hpos : ∀ x : ℝ, 0 < x → 0 < E0 x := by
    intro x hx
    have h1 := Real.add_one_lt_exp hx.ne'
    rw [hexp x hx] at h1
    have : 0 < x * E0 x := by linarith
    exact (mul_pos_iff_of_pos_left hx).1 this
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => (1 / 2 - 2 * E2 x + x * E2 x) / (2 * E0 x)) (𝓝[>] 0)
        (𝓝 ((1 / 2 - 2 * (1 / 6) + 0 * (1 / 6)) / (2 * 1))) :=
      (((tendsto_const_nhds.sub (t2.const_mul 2)).add (tx.mul t2)).div (t0.const_mul 2)
        (by norm_num))
    have hv : ((1 / 2 - 2 * (1 / 6) + 0 * (1 / 6)) / (2 * 1) : ℝ) = 1 / 12 := by norm_num
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [ev] with x hx
    have hE := hpos x hx
    rw [hexp x hx]
    have e1 : 1 + x * E0 x - 1 = x * E0 x := by ring
    rw [e1]
    have e3 : E0 x = 1 + x / 2 + x ^ 2 * E2 x := rfl
    field_simp
    rw [e3]
    ring
  · have h : Tendsto (fun x : ℝ => -(1 / 2 + x * E2 x) / E0 x) (𝓝[>] 0)
        (𝓝 (-(1 / 2 + 0 * (1 / 6)) / 1)) :=
      ((tendsto_const_nhds.add (tx.mul t2)).neg).div t0 (by norm_num)
    have hv : (-(1 / 2 + 0 * (1 / 6)) / 1 : ℝ) = -(1 / 2) := by norm_num
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [ev] with x hx
    have hE := hpos x hx
    rw [hexp x hx]
    have e1 : 1 + x * E0 x - 1 = x * E0 x := by ring
    rw [e1]
    have e3 : E0 x = 1 + x / 2 + x ^ 2 * E2 x := rfl
    field_simp
    rw [e3]
    ring
  · have h : Tendsto (fun x : ℝ => (1 + x * E0 x) / E0 x ^ 2) (𝓝[>] 0) (𝓝 ((1 + 0 * 1) / 1 ^ 2)) :=
      (tendsto_const_nhds.add (tx.mul t0)).div (t0.pow 2) (by norm_num)
    have hv : ((1 + 0 * 1) / 1 ^ 2 : ℝ) = 1 := by norm_num
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [ev] with x hx
    have hE := hpos x hx
    rw [hexp x hx]
    have e1 : 1 + x * E0 x - 1 = x * E0 x := by ring
    rw [e1]
    field_simp
  · have h : Tendsto (fun x : ℝ => (1 / 4 - 2 * E2 x - x ^ 2 * E2 x ^ 2) / E0 x ^ 2) (𝓝[>] 0)
        (𝓝 ((1 / 4 - 2 * (1 / 6) - 0 ^ 2 * (1 / 6) ^ 2) / 1 ^ 2)) :=
      ((tendsto_const_nhds.sub (t2.const_mul 2)).sub ((tx.pow 2).mul (t2.pow 2))).div (t0.pow 2)
        (by norm_num)
    have hv : ((1 / 4 - 2 * (1 / 6) - 0 ^ 2 * (1 / 6) ^ 2) / 1 ^ 2 : ℝ) = -(1 / 12) := by norm_num
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [ev] with x hx
    have hE := hpos x hx
    rw [hexp x hx]
    have e1 : 1 + x * E0 x - 1 = x * E0 x := by ring
    rw [e1]
    have e3 : E0 x = 1 + x / 2 + x ^ 2 * E2 x := rfl
    field_simp
    rw [e3]
    ring

end Oscillator

section BothLabels

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- IV.04.X01, the clause "with both energies kept as labels the two orders agree": when every
configuration is its own sector (as for two systems of two levels with both energies as labels), the
statistical state of a diagonal state is that state; in particular the statistical state of the whole
is then the product of the statistical states of the parts. -/
theorem statState_all_labels (w : n → ℝ) :
    PhaseOne.statState (fun q : n => Matrix.diagonal (Pi.single q (1 : ℝ))) (Matrix.diagonal w)
      = Matrix.diagonal w := by
  unfold PhaseOne.statState
  ext i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply]
    · intro q _ hq
      simp [Pi.single_apply, hq.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Matrix.diagonal_apply_ne _ hij, mul_zero]

end BothLabels

/-! ### Bands about any family of levels; forces of first degree -/

section ManyLevels

/-- IV.08.T07 (2), the bounds "replacing each level by a band of half-width `δ` about it changes the
return amplitude for `|t| ≤ T` by at most `T δ/a` and its squared modulus by at most `2 T δ/a`", for
any family of levels, finite or infinite, with weights that add to one. -/
theorem band_return_amplitude_close_all_levels {ι : Type*} (p E : ι → ℝ) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (δ a t T : ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1)
    (hsupp : ∀ i, ∀ᵐ x ∂ν i, |x - E i| ≤ δ) (hδ : 0 ≤ δ) (ht : |t| ≤ T) :
    ‖∑' i, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
        - ∑' i, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ≤ T * δ / |a|
      ∧ |‖∑' i, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i‖ ^ 2
          - ‖∑' i, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ^ 2|
        ≤ 2 * (T * δ / |a|) := by
  have hunit : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y
  have hcont : Continuous fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) := by
    fun_prop
  have hint : ∀ i, Integrable (fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))) (ν i) :=
    fun i => Integrable.of_bound hcont.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (hunit _).le)
  have hCT : |t| * δ / |a| ≤ T * δ / |a| := by gcongr
  set u : ι → ℂ := fun i => ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i with hu
  set v : ι → ℂ := fun i => Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ)) with hv
  have hone : ∀ i, ‖u i - v i‖ ≤ |t| * δ / |a| := by
    intro i
    have e : u i - v i = ∫ x, (Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))
          - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))) ∂ν i := by
      rw [integral_sub (hint i) (integrable_const _), integral_const]
      simp [hu, hv]
    rw [e]
    have hb := norm_integral_le_of_norm_le_const (μ := ν i)
      (f := fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))
          - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))) (C := |t| * δ / |a|) (by
        filter_upwards [hsupp i] with x hx
        refine (AbstractPhysics.Unification.FurtherStatements.phase_change_le t x (E i) a).trans ?_
        gcongr)
    simpa using hb
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := by
    intro i
    have hb := norm_integral_le_of_norm_le_const (μ := ν i)
      (f := fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))) (C := 1)
      (Eventually.of_forall fun x => (hunit _).le)
    rw [probReal_univ, mul_one] at hb
    exact hb
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => (hunit _).le
  have hnorm : ∀ (z : ι → ℂ) (i : ι), ‖(p i : ℂ) * z i‖ = p i * ‖z i‖ := fun z i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
  have hsu : Summable fun i => (p i : ℂ) * u i :=
    Summable.of_norm_bounded hsum.summable fun i => by
      rw [hnorm u i]
      exact mul_le_of_le_one_right (hp i) (hu1 i)
  have hsv : Summable fun i => (p i : ℂ) * v i :=
    Summable.of_norm_bounded hsum.summable fun i => by
      rw [hnorm v i]
      exact mul_le_of_le_one_right (hp i) (hv1 i)
  have hA : ‖∑' i, (p i : ℂ) * u i‖ ≤ 1 :=
    tsum_of_norm_bounded hsum fun i => by
      rw [hnorm u i]
      exact mul_le_of_le_one_right (hp i) (hu1 i)
  have hB : ‖∑' i, (p i : ℂ) * v i‖ ≤ 1 :=
    tsum_of_norm_bounded hsum fun i => by
      rw [hnorm v i]
      exact mul_le_of_le_one_right (hp i) (hv1 i)
  have hdiff : ‖∑' i, (p i : ℂ) * u i - ∑' i, (p i : ℂ) * v i‖ ≤ |t| * δ / |a| := by
    rw [← hsu.tsum_sub hsv]
    have hg : HasSum (fun i => p i * (|t| * δ / |a|)) (1 * (|t| * δ / |a|)) :=
      hsum.mul_right _
    rw [one_mul] at hg
    refine tsum_of_norm_bounded hg fun i => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hone i) (hp i)
  refine ⟨hdiff.trans hCT, ?_⟩
  have hfac : ‖∑' i, (p i : ℂ) * u i‖ ^ 2 - ‖∑' i, (p i : ℂ) * v i‖ ^ 2
      = (‖∑' i, (p i : ℂ) * u i‖ - ‖∑' i, (p i : ℂ) * v i‖)
        * (‖∑' i, (p i : ℂ) * u i‖ + ‖∑' i, (p i : ℂ) * v i‖) := by ring
  rw [hfac, abs_mul]
  have h1 : |‖∑' i, (p i : ℂ) * u i‖ - ‖∑' i, (p i : ℂ) * v i‖| ≤ T * δ / |a| :=
    (abs_norm_sub_norm_le _ _).trans (hdiff.trans hCT)
  have h2 : |‖∑' i, (p i : ℂ) * u i‖ + ‖∑' i, (p i : ℂ) * v i‖| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h3 : 0 ≤ T * δ / |a| := le_trans (by positivity) hCT
  calc _ ≤ T * δ / |a| * 2 := mul_le_mul h1 h2 (abs_nonneg _) h3
    _ = 2 * (T * δ / |a|) := by ring

end ManyLevels

section FirstDegree

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]

/-- IV.02.T06, map 5, the last step of "only forces of first degree reduce": a force for which the
mean over every distribution on two points, `(1 - λ) F(x) + λ F(y)`, is the force at the mean place
`(1 - λ) x + λ y`, is of first degree, `F(x) = c x + F(0)` with `c` linear, in any dimension. The
passage from waves concentrated near two points to the two points is not part of this statement. -/
theorem first_degree_of_two_point_means (F : E → G)
    (h : ∀ (x y : E) (l : ℝ), 0 ≤ l → l ≤ 1 →
      (1 - l) • F x + l • F y = F ((1 - l) • x + l • y)) :
    ∃ c : E →ₗ[ℝ] G, ∀ x, F x = c x + F 0 := by
  set L : E → G := fun x => F x - F 0 with hL
  have hhom : ∀ (x : E) (l : ℝ), 0 ≤ l → l ≤ 1 → L (l • x) = l • L x := by
    intro x l h0 h1
    have := h 0 x l h0 h1
    simp only [hL]
    rw [smul_zero, zero_add] at this
    rw [← this, smul_sub]
    module
  have hmid : ∀ x y : E, L ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • L x + (1 / 2 : ℝ) • L y := by
    intro x y
    have := h x y (1 / 2) (by norm_num) (by norm_num)
    simp only [hL]
    have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [e] at this
    rw [← this]
    module
  have hadd : ∀ x y : E, L (x + y) = L x + L y := by
    intro x y
    have h1 := hhom (x + y) (1 / 2) (by norm_num) (by norm_num)
    have h2 := hmid x y
    have e : (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := smul_add _ _ _
    rw [e, h2] at h1
    have h3 : (2 : ℝ) • ((1 / 2 : ℝ) • L x + (1 / 2 : ℝ) • L y) = (2 : ℝ) • ((1 / 2 : ℝ) • L (x + y)) := by
      rw [h1]
    have h4 : (2 : ℝ) • ((1 / 2 : ℝ) • L x + (1 / 2 : ℝ) • L y) = L x + L y := by module
    have h5 : (2 : ℝ) • ((1 / 2 : ℝ) • L (x + y)) = L (x + y) := by module
    rw [h4, h5] at h3
    exact h3.symm
  have hL0 : L 0 = 0 := by simp [hL]
  have hneg : ∀ x : E, L (-x) = -L x := by
    intro x
    have := hadd x (-x)
    rw [add_neg_cancel, hL0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hpos : ∀ (x : E) (l : ℝ), 0 ≤ l → L (l • x) = l • L x := by
    intro x l h0
    by_cases h1 : l ≤ 1
    · exact hhom x l h0 h1
    · have hl : 0 < l := lt_of_lt_of_le zero_lt_one (not_le.1 h1).le
      have := hhom (l • x) l⁻¹ (inv_nonneg.2 h0) (inv_le_one_of_one_le₀ (not_le.1 h1).le)
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at this
      rw [this, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have hsmul : ∀ (l : ℝ) (x : E), L (l • x) = l • L x := by
    intro l x
    by_cases h0 : 0 ≤ l
    · exact hpos x l h0
    · have h1 : 0 ≤ -l := by linarith
      have := hpos (-x) (-l) h1
      rw [neg_smul_neg, hneg, smul_neg, neg_smul, neg_neg] at this
      exact this
  refine ⟨{ toFun := L, map_add' := hadd, map_smul' := fun l x => by simpa using hsmul l x }, fun x => ?_⟩
  simp [hL]

end FirstDegree

/-! ### The eigenbasis of a state in any dimension -/

section EigenbasisOfState

open PhaseOne.CoverageCorrespondencesFurther

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- IV.09.T03 (7), the relation with commutation without a restriction on the dimension: for a
bounded self-adjoint state `ρ` with an orthonormal eigenbasis `e_i` (a Hilbert basis) and eigenvalues
`p_i`, a bounded `Q` that is diagonal in that eigenbasis commutes with `ρ`; when the `p_i` are distinct,
a `Q` that commutes with `ρ` is diagonal in it. -/
theorem diagonal_iff_commutes_hilbert (b : HilbertBasis ι ℂ H) (ρ Q : H →L[ℂ] H)
    (hρs : IsSelfAdjoint ρ) (p : ι → ℝ) (hρ : ∀ i, ρ (b i) = (p i : ℂ) • b i) :
    ((∀ i j, j ≠ i → inner ℂ (b j) (Q (b i)) = 0) → Q ∘L ρ = ρ ∘L Q)
      ∧ (Function.Injective p → Q ∘L ρ = ρ ∘L Q → ∀ i j, j ≠ i → inner ℂ (b j) (Q (b i)) = 0) := by
  classical
  have hsym : ∀ x y : H, inner ℂ (ρ x) y = inner ℂ x (ρ y) := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hρs) x y
  constructor
  · intro hdiag
    have hQb : ∀ i, Q (b i) = inner ℂ (b i) (Q (b i)) • b i := by
      intro i
      have hs := b.hasSum_repr (Q (b i))
      have hsingle : HasSum (fun j => b.repr (Q (b i)) j • b j) (b.repr (Q (b i)) i • b i) := by
        refine hasSum_single i fun j hj => ?_
        rw [b.repr_apply_apply, hdiag i j hj, zero_smul]
      have h := hs.unique hsingle
      rw [b.repr_apply_apply] at h
      exact h
    have hdense : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨i, rfl⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [hρ i, map_smul, hQb i, map_smul, hρ i, smul_smul, smul_smul, mul_comm]
  · intro hinj hcomm i j hji
    have h1 : inner ℂ (b j) (Q (ρ (b i))) = (p i : ℂ) * inner ℂ (b j) (Q (b i)) := by
      rw [hρ i, map_smul, inner_smul_right]
    have h2 : inner ℂ (b j) (ρ (Q (b i))) = (p j : ℂ) * inner ℂ (b j) (Q (b i)) := by
      rw [← hsym, hρ j, inner_smul_left, Complex.conj_ofReal]
    have h3 : Q (ρ (b i)) = ρ (Q (b i)) := by
      have := congrArg (fun A : H →L[ℂ] H => A (b i)) hcomm
      simpa using this
    rw [h3, h2] at h1
    have h4 : ((p j : ℂ) - (p i : ℂ)) * inner ℂ (b j) (Q (b i)) = 0 := by
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 h4 with h | h
    · exfalso
      have : (p j : ℂ) = (p i : ℂ) := sub_eq_zero.1 h
      exact hji (hinj (by exact_mod_cast this))
    · exact h

/-- IV.09.T03 (7), the sum with the weights `p_i` without a restriction on the dimension: for a
bounded self-adjoint `Q`, eigenvalues `p_i > 0` of the state with a finite sum and its orthonormal
eigenbasis, the weighted sum `∑ p_i (⟨e_i, Q² e_i⟩ - ⟨e_i, Q e_i⟩²)` converges, and it is zero exactly
when `Q` is diagonal in that eigenbasis. That this sum is `Tr (ρ Q²) - ∑ p_i Q_ii²` is the reading of
the trace in the eigenbasis and is not part of the statement. -/
theorem eigenvalue_weights_weighted_zero_iff_hilbert (b : HilbertBasis ι ℂ H) (Q : H →L[ℂ] H)
    (hQ : IsSelfAdjoint Q) (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hps : Summable p) :
    Summable (fun i => p i * ((inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2))
      ∧ (∑' i, p i * ((inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2) = 0
        ↔ ∀ i j, j ≠ i → inner ℂ (b j) (Q (b i)) = 0) := by
  have hsym : ∀ x y : H, inner ℂ (Q x) y = inner ℂ x (Q y) := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hQ) x y
  obtain ⟨hnn, hiff⟩ := eigenvalue_weights_zero_iff_hilbert b Q hQ
  have hle : ∀ i, (inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2 ≤ ‖Q‖ ^ 2 := by
    intro i
    have h1 : (inner ℂ (b i) (Q (Q (b i)))).re = ‖Q (b i)‖ ^ 2 := by
      rw [← hsym, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ‖Q (b i)‖ ≤ ‖Q‖ := by
      have := Q.le_opNorm (b i)
      rwa [b.orthonormal.norm_eq_one i, mul_one] at this
    rw [h1]
    nlinarith [sq_nonneg (inner ℂ (b i) (Q (b i))).re, norm_nonneg (Q (b i)), norm_nonneg Q,
      pow_le_pow_left₀ (norm_nonneg (Q (b i))) h2 2]
  have hsummable : Summable (fun i => p i
      * ((inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2)) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i).le (hnn i))
      (fun i => mul_le_mul_of_nonneg_left (hle i) (hp i).le) (hps.mul_right _)
  refine ⟨hsummable, ?_⟩
  rw [← hiff, ← hsummable.hasSum_iff,
    hasSum_zero_iff_of_nonneg (fun i => mul_nonneg (hp i).le (hnn i))]
  constructor
  · intro h i
    have := congrFun h i
    simp only [Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hp i).ne'
    · exact h0
  · intro h
    funext i
    simp [h i]

end EigenbasisOfState

/-! ### The state of largest entropy is the only one -/

section UniqueLargestEntropy

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics PhaseOne.CoverageCorrespondences

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- IV.04.D01, the case of equality in the comparison of entropies used for the law of largest
entropy: let `τ` be positive semidefinite, `W` an orthonormal basis and `q ≥ 0` weights with the total
of the diagonal of `τ` in that basis, zero only where that diagonal is zero. If the entropy of `τ`
equals `-∑ τ_kk ln q_k`, the bound of Klein's inequality, then `τ` is diagonal in the basis with the
entries `q`. -/
theorem klein_matrix_eq (τ W : Matrix n n ℂ) (hτ : τ.PosSemidef) (hW : W * Wᴴ = 1) (q : n → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hs : ∑ k, q k = ∑ k, ((Wᴴ * τ * W) k k).re)
    (h0 : ∀ k, q k = 0 → ((Wᴴ * τ * W) k k).re = 0)
    (heq : entropy τ = -∑ k, ((Wᴴ * τ * W) k k).re * Real.log (q k)) :
    τ = W * Matrix.diagonal (fun k => (q k : ℂ)) * Wᴴ := by
  classical
  have hτh := hτ.isHermitian
  set V : Matrix n n ℂ := (hτh.eigenvectorUnitary : Matrix n n ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hτh.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have w1 : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have s2 : τ = V * Matrix.diagonal (fun k => (hτh.eigenvalues k : ℂ)) * Vᴴ := by
    have := hτh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set A := Wᴴ * V with hA
  have a1 : A * Aᴴ = 1 := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Wᴴ * (V * Vᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [v2, Matrix.mul_one, w1]
  have a2 : Aᴴ * A = 1 := mul_eq_one_comm.mp a1
  set p := hτh.eigenvalues with hp
  have p0 : ∀ j, 0 ≤ p j := hτ.eigenvalues_nonneg
  set D : n → n → ℝ := fun j k => Complex.normSq (A k j) with hD
  have d0 : ∀ j k, 0 ≤ D j k := fun _ _ => Complex.normSq_nonneg _
  have d1 : ∀ j, ∑ k, D j k = 1 := by
    intro j
    have := congrFun (congrFun a2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    simpa [hD, Matrix.conjTranspose_apply, Complex.normSq_apply] using h2
  have d2 : ∀ k, ∑ j, D j k = 1 := by
    intro k
    have := congrFun (congrFun a1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    simpa [hD, Matrix.conjTranspose_apply, Complex.normSq_apply] using h2
  have eT : Wᴴ * τ * W = A * Matrix.diagonal (fun k => (p k : ℂ)) * Aᴴ := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    conv_lhs => rw [s2]
    simp only [Matrix.mul_assoc]
  have d3 : ∀ k, ((Wᴴ * τ * W) k k).re = ∑ j, D j k * p j := by
    intro k
    rw [eT, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp [hD, Complex.normSq_apply]; ring
  have key : ∀ j k, D j k * (p j * Real.log (q k)) ≤ D j k * (p j * Real.log (p j) + (q k - p j)) := by
    intro j k
    rcases (hq k).eq_or_lt with h | h
    · have z := h0 k h.symm
      rw [d3, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (d0 j k) (p0 j)] at z
      have z' := z j (Finset.mem_univ j)
      rcases mul_eq_zero.mp z' with a | a
      · simp [a]
      · simp [a, ← h]
    · refine mul_le_mul_of_nonneg_left ?_ (d0 j k)
      rcases (p0 j).eq_or_lt with h' | h'
      · rw [← h']; simpa using h.le
      · have := Real.log_le_sub_one_of_pos (div_pos h h')
        rw [Real.log_div h.ne' h'.ne'] at this
        have h2 := mul_le_mul_of_nonneg_left this h'.le
        have h3 : p j * (q k / p j - 1) = q k - p j := by field_simp
        rw [h3] at h2; linarith
  have tot : ∑ k, ((Wᴴ * τ * W) k k).re = ∑ j, p j := by
    simp_rw [d3]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, d1, one_mul]
  have L : ∑ k, ((Wᴴ * τ * W) k k).re * Real.log (q k) = ∑ j, ∑ k, D j k * (p j * Real.log (q k)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [d3, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have R : ∑ j, ∑ k, D j k * (p j * Real.log (p j) + (q k - p j)) = ∑ j, p j * Real.log (p j) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, d1, one_mul]
    rw [Finset.sum_comm (f := fun j k => D j k * q k)]
    simp_rw [← Finset.sum_mul, d2, one_mul]
    rw [hs, tot, sub_self, add_zero]
  have hent : ∑ j, p j * Real.log (p j) = ∑ k, ((Wᴴ * τ * W) k k).re * Real.log (q k) := by
    rw [entropy_eigenvalues τ hτh] at heq
    have : ∑ j, Real.negMulLog (p j) = - ∑ j, p j * Real.log (p j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Real.negMulLog]; ring
    rw [this] at heq
    linarith
  have hzero : ∑ j, ∑ k, (D j k * (p j * Real.log (p j) + (q k - p j))
      - D j k * (p j * Real.log (q k))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [R, ← L, hent, sub_self]
  have hterm : ∀ j k, D j k * (p j * Real.log (p j) + (q k - p j))
      - D j k * (p j * Real.log (q k)) = 0 := by
    intro j k
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun k _ => sub_nonneg.2 (key j k))).1 hzero j (Finset.mem_univ j)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.2 (key j k))).1 hj k
      (Finset.mem_univ k)
  have hpq : ∀ j k, D j k ≠ 0 → p j = q k := by
    intro j k hDne
    have h1 := hterm j k
    rw [← mul_sub] at h1
    have h2 : p j * Real.log (p j) + (q k - p j) - p j * Real.log (q k) = 0 :=
      (mul_eq_zero.1 h1).resolve_left hDne
    rcases (hq k).eq_or_lt with h | h
    · have z := h0 k h.symm
      rw [d3, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (d0 j k) (p0 j)] at z
      have z' := z j (Finset.mem_univ j)
      rw [← h]
      exact (mul_eq_zero.1 z').resolve_left hDne
    · rcases (p0 j).eq_or_lt with h' | h'
      · rw [← h'] at h2
        simp at h2
        linarith
      · by_contra hne
        have hratio : q k / p j ≠ 1 := by
          intro h1'
          rw [div_eq_one_iff_eq h'.ne'] at h1'
          exact hne h1'.symm
        have hlt := Real.log_lt_sub_one_of_pos (div_pos h h') hratio
        rw [Real.log_div h.ne' h'.ne'] at hlt
        have h3 := mul_lt_mul_of_pos_left hlt h'
        have h4 : p j * (q k / p j - 1) = q k - p j := by field_simp
        rw [h4] at h3
        linarith
  have hTdiag : Wᴴ * τ * W = Matrix.diagonal (fun k => (q k : ℂ)) := by
    rw [eT]
    ext k l
    rw [Matrix.mul_apply]
    have hsum : ∑ j, (A * Matrix.diagonal fun k => (p k : ℂ)) k j * Aᴴ j l
        = ∑ j, (q k : ℂ) * (A k j * Aᴴ j l) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal]
      by_cases hA0 : A k j = 0
      · rw [hA0]; simp
      · have hDne : D j k ≠ 0 := by
          simp only [hD]
          exact fun h => hA0 (Complex.normSq_eq_zero.1 h)
        rw [hpq j k hDne]
        ring
    rw [hsum, ← Finset.mul_sum, ← Matrix.mul_apply, a1]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  calc τ = (W * Wᴴ) * τ * (W * Wᴴ) := by rw [hW, Matrix.one_mul, Matrix.mul_one]
    _ = W * (Wᴴ * τ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun k => (q k : ℂ)) * Wᴴ := by rw [hTdiag]

/-- IV.04.D01, uniqueness of the state of largest entropy, for sectors given by a labelling of an
orthonormal basis: a positive semidefinite `τ` with the weights of the preparation whose entropy is that
of the statistical state is the statistical state. -/
theorem statState_unique_basis (W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (lab : n → ι)
    (ρ τ : Matrix n n ℂ) (hτ : τ.PosSemidef)
    (hw : ∀ i, (τ * basisSector W lab i).trace = (ρ * basisSector W lab i).trace)
    (hS : entropy τ = entropy (PhaseOne.statState (basisSector W lab) ρ)) :
    τ = PhaseOne.statState (basisSector W lab) ρ := by
  classical
  have w1 : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have hTp : (Wᴴ * τ * W).PosSemidef := hτ.conjTranspose_mul_mul_same W
  set T := Wᴴ * τ * W with hT
  set t : n → ℝ := fun k => (T k k).re with ht
  have tk : ∀ k, t k = (T k k).re := fun _ => rfl
  have t0 : ∀ k, 0 ≤ t k := fun k => (Complex.nonneg_iff.1 (hTp.diag_nonneg (i := k))).1
  have tT : ∀ k, T k k = (t k : ℂ) := fun k =>
    Complex.ext (by simp [tk]) (by simpa using (Complex.nonneg_iff.1 (hTp.diag_nonneg (i := k))).2.symm)
  set c : ι → ℝ := fun i => ∑ k ∈ Finset.univ.filter (fun k => lab k = i), t k with hc
  set m : ι → ℝ := fun i => ((Finset.univ.filter (fun k => lab k = i)).card : ℝ) with hm
  set q : n → ℝ := fun k => c (lab k) / m (lab k) with hq'
  have ck : ∀ i, c i = ∑ k ∈ Finset.univ.filter (fun k => lab k = i), t k := fun _ => rfl
  have mk : ∀ i, m i = ((Finset.univ.filter (fun k => lab k = i)).card : ℝ) := fun _ => rfl
  have qk : ∀ k, q k = c (lab k) / m (lab k) := fun _ => rfl
  have key : ∀ g : ι → ℝ, ∑ k, q k * g (lab k) = ∑ k, t k * g (lab k) := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ lab (fun k => q k * g (lab k)),
      ← Finset.sum_fiberwise Finset.univ lab (fun k => t k * g (lab k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ k ∈ Finset.univ.filter (fun k => lab k = i), q k * g (lab k)
        = m i * (c i / m i * g i) := by
      rw [mk, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [qk, (Finset.mem_filter.1 hk).2]
    have e2 : ∑ k ∈ Finset.univ.filter (fun k => lab k = i), t k * g (lab k) = c i * g i := by
      rw [ck, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.1 hk).2]
    rw [e1, e2]
    by_cases h0 : m i = 0
    · have hempty : Finset.univ.filter (fun k => lab k = i) = ∅ := by
        rw [mk] at h0
        exact Finset.card_eq_zero.1 (by exact_mod_cast h0)
      have : c i = 0 := by rw [ck, hempty, Finset.sum_empty]
      rw [h0, this]; ring
    · field_simp
  have hd : ∀ i, (basisSector W lab i).trace = (m i : ℂ) := by
    intro i
    unfold basisSector
    rw [Matrix.trace_mul_cycle, w1, Matrix.one_mul, Matrix.trace_diagonal, mk]
    simp
  have hwt : ∀ i, (τ * basisSector W lab i).trace = (c i : ℂ) := by
    intro i
    unfold basisSector
    have e : τ * (W * Matrix.diagonal (fun k => if lab k = i then (1 : ℂ) else 0) * Wᴴ)
        = τ * W * Matrix.diagonal (fun k => if lab k = i then (1 : ℂ) else 0) * Wᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← hT, ck]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, tT]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hσ : PhaseOne.statState (basisSector W lab) ρ
      = W * Matrix.diagonal (fun k => (q k : ℂ)) * Wᴴ := by
    unfold PhaseOne.statState
    simp_rw [← hw, hwt, hd]
    have e : ∀ (a : ℂ) (i : ι), a • basisSector W lab i
        = W * (a • Matrix.diagonal (fun k => if lab k = i then (1 : ℂ) else 0)) * Wᴴ := by
      intro a i
      unfold basisSector
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext k l
    rw [Matrix.sum_apply]
    by_cases hkl : k = l
    · subst hkl
      simp [qk]
    · simp [hkl]
  have hq : ∀ k, 0 ≤ q k := fun k =>
    div_nonneg (Finset.sum_nonneg fun j _ => t0 j) (Nat.cast_nonneg _)
  have hs : ∑ k, q k = ∑ k, (T k k).re := by
    simpa using key (fun _ => 1)
  have h0 : ∀ k, q k = 0 → (T k k).re = 0 := by
    intro k hk
    have hmem : k ∈ Finset.univ.filter (fun k' => lab k' = lab k) := by simp
    have mpos : m (lab k) ≠ 0 := by
      rw [mk]
      exact_mod_cast (Finset.card_pos.2 ⟨k, hmem⟩).ne'
    have c0 : c (lab k) = 0 := by
      rcases div_eq_zero_iff.1 hk with h | h
      · exact h
      · exact absurd h mpos
    rw [ck, Finset.sum_eq_zero_iff_of_nonneg fun j _ => t0 j] at c0
    exact c0 k hmem
  rw [hσ, entropy_unitary W _ hW, entropy_diagonal] at hS
  have e : ∑ k, Real.negMulLog (q k) = -∑ k, (T k k).re * Real.log (q k) := by
    have h := key (fun i => Real.log (c i / m i))
    rw [← Finset.sum_neg_distrib]
    have h' : ∑ k, (T k k).re * Real.log (q k) = ∑ k, q k * Real.log (q k) := h.symm
    rw [Finset.sum_neg_distrib, h', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.negMulLog]; ring
  rw [e] at hS
  rw [hσ]
  exact klein_matrix_eq τ W hτ hW q hq hs h0 hS

/-- IV.04.D01, the clause "among all states with these weights, the one of largest entropy", its
uniqueness: for self-adjoint sectors `P_E` that are orthogonal idempotents adding to one, a positive
semidefinite `τ` with the weights `Tr (τ P_E) = Tr (ρ P_E)` of the preparation whose entropy equals that
of `σ = ∑ (w_E/d_E) P_E` is `σ`. With the inequality for every such `τ`, `σ` is the only state of largest
entropy. -/
theorem statState_unique_largest_entropy (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1)
    (ρ τ : Matrix n n ℂ) (hτ : τ.PosSemidef)
    (hw : ∀ i, (τ * P i).trace = (ρ * P i).trace)
    (hS : entropy τ = entropy (PhaseOne.statState P ρ)) :
    τ = PhaseOne.statState P ρ := by
  obtain ⟨W, lab, hW, hPi⟩ := sectors_eq_basisSector P hH hP h1
  have e : P = basisSector W lab := funext hPi
  subst e
  exact statState_unique_basis W hW lab ρ τ hτ hw hS

end UniqueLargestEntropy

/-! ### No inverse of the thermal readings on three levels or more -/

section NoInverse

/-- IV.02.T07 (2), the clause "on all states with three levels or more there is no inverse": for any
levels `E` on a finite set with at least three members there are two different states with the same
mean energy and the same entropy. (They are found on the segment of states of one mean energy through
the uniform state, on which the entropy is continuous and largest at the uniform state.) -/
theorem thermal_reading_no_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p q : ι → ℝ, p ≠ q ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, p i = 1 ∧ ∑ i, q i = 1
      ∧ ∑ i, p i * E i = ∑ i, q i * E i
      ∧ ∑ i, Real.negMulLog (p i) = ∑ i, Real.negMulLog (q i) := by
  classical
  set B : ℝ := |E b - E c| + |E c - E a| + |E a - E b| with hB
  by_cases hB0 : B = 0
  · have h1 : E b - E c = 0 := by
      have := abs_nonneg (E b - E c); have := abs_nonneg (E c - E a); have := abs_nonneg (E a - E b)
      exact abs_eq_zero.1 (by linarith)
    have h3 : E a - E b = 0 := by
      have := abs_nonneg (E b - E c); have := abs_nonneg (E c - E a); have := abs_nonneg (E a - E b)
      exact abs_eq_zero.1 (by linarith)
    have hent : ∀ x : ι, ∑ i, Real.negMulLog ((Pi.single x (1 : ℝ) : ι → ℝ) i) = 0 := by
      intro x
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = x
      · subst hi; simp
      · simp [hi]
    refine ⟨Pi.single a 1, Pi.single b 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h a
      simp [hab] at this
    · intro i; by_cases hi : i = a <;> simp [hi]
    · intro i; by_cases hi : i = b <;> simp [hi]
    · simp
    · simp
    · simp [Pi.single_apply]
      linarith
    · rw [hent a, hent b]
  · have hBpos : 0 < B := lt_of_le_of_ne (by positivity) (Ne.symm hB0)
    set N : ℝ := (Fintype.card ι : ℝ) with hN
    have hNpos : 0 < N := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨a⟩
      rw [hN]
      exact_mod_cast this
    set d : ι → ℝ := fun i => (if i = a then E b - E c else 0) + (if i = b then E c - E a else 0)
      + (if i = c then E a - E b else 0) with hd
    have hd0 : ∑ i, d i = 0 := by
      simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hdE : ∑ i, d i * E i = 0 := by
      simp only [hd, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have hite : ∀ (P : Prop) [Decidable P] (x : ℝ), |if P then x else 0| ≤ |x| := by
      intro P _ x
      split_ifs <;> simp
    have hdB : ∀ i, |d i| ≤ B := by
      intro i
      simp only [hd, hB]
      refine (abs_add_three _ _ _).trans ?_
      exact add_le_add (add_le_add (hite _ _) (hite _ _)) (hite _ _)
    have hdne : ∃ i, d i ≠ 0 := by
      by_contra hall
      have hall' : ∀ i, d i = 0 := fun i => by
        by_contra hne
        exact hall ⟨i, hne⟩
      have ha := hall' a
      have hb := hall' b
      have hc := hall' c
      simp only [hd, hab, hac, hab.symm, hbc, hac.symm, hbc.symm, ite_true, ite_false, add_zero,
        zero_add] at ha hb hc
      apply hB0
      simp only [hB]
      rw [ha, hb, hc]
      simp
    obtain ⟨i₀, hi₀⟩ := hdne
    set ε : ℝ := 1 / (N * B) with hε
    have hεpos : 0 < ε := by positivity
    set P : ℝ → ι → ℝ := fun s i => 1 / N + s * d i with hP
    have hsum : ∀ s, ∑ i, P s i = 1 := by
      intro s
      simp only [hP, Finset.sum_add_distrib, ← Finset.mul_sum, hd0, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hN]
      field_simp
    have hen : ∀ s, ∑ i, P s i * E i = 1 / N * ∑ i, E i := by
      intro s
      simp only [hP, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hdE, mul_zero,
        add_zero]
    have hnn : ∀ s, |s| ≤ ε → ∀ i, 0 ≤ P s i := by
      intro s hs i
      have h1 : |s * d i| ≤ ε * B := by
        rw [abs_mul]
        exact mul_le_mul hs (hdB i) (abs_nonneg _) hεpos.le
      have h2 : ε * B = 1 / N := by
        simp only [hε]; field_simp
      have h3 := (abs_le.1 h1).1
      simp only [hP]
      linarith
    set h : ℝ → ℝ := fun s => ∑ i, Real.negMulLog (P s i) with hh
    have hcont : Continuous h := by
      simp only [hh, hP]
      refine continuous_finsetSum _ fun i _ => ?_
      exact Real.continuous_negMulLog.comp (continuous_const.add (continuous_id.mul continuous_const))
    have hh0 : h 0 = N * Real.negMulLog (1 / N) := by
      simp only [hh, hP, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hN]
    have hmax : ∀ s, |s| ≤ ε → h s ≤ h 0 := by
      intro s hs
      have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ : ι => 1 / N)
        (p := fun i => P s i) (fun _ _ => by positivity)
        (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [← hN]; field_simp)
        (fun i _ => hnn s hs i)
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum s, mul_one] at hj
      rw [hh0]
      have : h s = N * (1 / N * ∑ i, Real.negMulLog (P s i)) := by
        simp only [hh]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hj hNpos.le
    have hdist : ∀ s s', s ≠ s' → P s ≠ P s' := by
      intro s s' hss heq
      have := congrFun heq i₀
      simp only [hP] at this
      have h2 : (s - s') * d i₀ = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hss (sub_eq_zero.1 h3)
      · exact hi₀ h3
    have habsε : |ε| ≤ ε := (abs_of_pos hεpos).le
    have habsnε : |-ε| ≤ ε := by rw [abs_neg]; exact habsε
    have hfinal : ∃ s s', s ≠ s' ∧ |s| ≤ ε ∧ |s'| ≤ ε ∧ h s = h s' := by
      by_cases hcmp : h (-ε) ≤ h ε
      · have hmem : h ε ∈ Set.Icc (h (-ε)) (h 0) := ⟨hcmp, hmax ε habsε⟩
        obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (by linarith : -ε ≤ 0) hcont.continuousOn hmem
        refine ⟨s, ε, ?_, ?_, habsε, hs'⟩
        · intro h1; rw [h1] at hs; linarith [hs.2]
        · rw [abs_le]; exact ⟨hs.1, by linarith [hs.2]⟩
      · have hmem : h (-ε) ∈ Set.Icc (h ε) (h 0) := ⟨(not_le.1 hcmp).le, hmax (-ε) habsnε⟩
        obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hεpos.le hcont.continuousOn hmem
        refine ⟨s, -ε, ?_, ?_, habsnε, hs'⟩
        · intro h1; rw [h1] at hs; linarith [hs.1]
        · rw [abs_le]; exact ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨s, s', hss, hs, hs', heq⟩ := hfinal
    exact ⟨P s, P s', hdist s s' hss, hnn s hs, hnn s' hs', hsum s, hsum s', by rw [hen s, hen s'],
      heq⟩

end NoInverse

/-! ### A scale action in an adapted lattice -/

section AdaptedBasis

open Matrix AbstractPhysics.AbstractStructure.Action

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- IV.08.T06, the clause "at a prime `p` and with a whole `N ≥ max |k|` the matrix `p^N F(p)` in a
lattice adapted to the projections is diagonal with the entries `p^{N+k}`": in a basis in which every
basis vector has one weight `k(i)`, so that `P_k` is the diagonal projection on the vectors of weight
`k`, and for `N + k(i) ≥ 0`, the matrix `p^N F(p)` is diagonal with the whole numbers `p^{N + k(i)}`. -/
theorem scale_action_adapted_diagonal (s : Finset ℤ) (wt : n → ℤ) (hwt : ∀ i, wt i ∈ s) (p : ℕ)
    (hp : p ≠ 0) (N : ℕ) (hN : ∀ i, 0 ≤ (N : ℤ) + wt i) :
    ((p : ℂ) ^ N) • scaleFamily s
        (fun k => Matrix.diagonal fun i => if wt i = k then (1 : ℂ) else 0) (p : ℂ)
      = Matrix.diagonal (fun i => ((p ^ ((N : ℤ) + wt i).toNat : ℕ) : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold scaleFamily
  ext i j
  rw [Matrix.smul_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (wt i)]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, ↓reduceIte, smul_eq_mul, mul_one]
      rw [← zpow_natCast, ← zpow_add₀ hp']
      have e : ((N : ℤ) + wt i) = (((N : ℤ) + wt i).toNat : ℤ) := (Int.toNat_of_nonneg (hN i)).symm
      rw [e, zpow_natCast]
      push_cast
      rw [← e]
    · intro k _ hk
      simp [Matrix.smul_apply, Ne.symm hk]
    · intro h; exact absurd (hwt i) h
  · rw [Matrix.diagonal_apply_ne _ hij]
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

end AdaptedBasis

end PhaseOne.CoverageCorrespondencesCompletion
