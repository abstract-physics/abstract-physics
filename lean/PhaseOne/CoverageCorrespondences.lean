import Mathlib
import AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults
import AbstractPhysics.Unification.FurtherStatements.RemainingStatements
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality
import PhaseOne.TimeAverage
import AbstractPhysics.Unification.FurtherStatements.ElementaryStatements
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions
import AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters
import PhaseOne.FoundationGeneral
import AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector
import AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain
import AbstractPhysics.AbstractStructure.Action.ScaleWeights
import AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout

/-!
# Further steps of the correspondences between descriptions

Steps of the derivations of the paper on the unified theory, stated with their hypotheses and proved.
The declarations, by statement:

* IV.02.T05: `agree_of_net_on`.
* IV.02.T06, map 11, and IV.01.T05: `state_posSemidef_iff`.
* IV.02.T06, map 13, and IV.08.T05: `chain_symbol_strict`, `chainFrequency`, `chainFrequency_sq`,
  `chain_solution`, `standing_wave_chain_bound`.
* IV.04.D01, IV.04.T01 (5), IV.04.T03: `basisSector`, `entropy_le_statState_basis`,
  `sectors_eq_basisSector`, `entropy_le_statState`, `dephase_posSemidef`, `dephase_weights`,
  `entropy_dephase_le_statState`, `statState_posSemidef`, `entropy_chain_further_label`.
* IV.04.T02: `reservoir_configurations_count`, `reservoir_gap_order`.
* IV.04.T04: `periodic_sum_split`, `cycle_average_bound`, `periodic_window_sum`, `cycle_sum_any_start`.
* IV.03.T05: `occupation_laws_within` (the remark of IV.09.P01), `occupation_variance_first_law`,
  `occupation_variance_third_law`, `entropy_differences_leading_order`.
* IV.03.T07: `local_time_frequency_product`.
* IV.05.T02 and the text after it: `mean_energy_rate_in_background`, `entropic_part_whole_force_iff`.
* IV.05.X01: `entropy_count_common_factor`. IV.05.X02: `kernel_shortfall_asymptotic`.
* IV.06.P01 (2): `wave_constant_in_background`, `constants_equal_iff_matching`.
* IV.01.D01, IV.01.C01, IV.01.T02: `radial_rate_of_place_derivative`, `rate_of_place_acceleration_at_rest`,
  `radial_acceleration_at_rest`, `sqrt_branch_rate_derivative_at_rest`, `rest_energy_mass_iff`,
  `first_degree_sufficient`.
* IV.01.T03: `shift_is_phase_and_second_order_even`.
* The discussion after IV.01.P01: `evolved_amplitude_norm`.
* IV.07.T01 (3): `coarse_reading_mean`, `transported_product_differs`.
* IV.07.C01: `parameter_step_solves`, `parameter_step_zero_drift_solves`.
* IV.07.C03: `chain_continuation_unique`. IV.07.C04: `truncated_flow_composes`.
* IV.07.T02: `no_effective_coupling_two_spreads`.
* IV.07.T03: `laurent_module_coefficients_zero_on`, `kernel_invariant_iff_projections_linear`,
  `induced_action_on_readings_iff`.
* IV.08.X01: `finite_tests_do_not_separate`. IV.08.X03: `dense_reading_no_bound`.
* IV.08.C01: `occupied_weights_determined`.
* IV.08.T01: `sample_scales_dense`, `continuous_extension_unique`, `error_propagation`, `error_at_mesh`.
* The paragraph after IV.08.T05: `cos_samples_linearIndependent`, `chainSampling`, `firstBandSpan`,
  `sampling_injOn_firstBandSpan`, `exact_sample_evolution`, `finite_range_factor_not_square`;
  the remark of IV.09.P01 on the samples: `alias_samples_opposite`.
* IV.08.T06: `weighted_variance_identity`, `weighted_variance_zero_iff`, `geometric_reading_limit`,
  `arithmetic_reading_rate`, `three_weights_example`.
* IV.09.T02: `number_state_energy`, `number_state_energy_not_classical`.
* IV.09.T03 (2): `dispersion_level_sets_spheres`, `no_mode_kept_by_free_evolution`.
* IV.09.T03 (7): `eigenvalue_weights_identity`, `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`.
-/

namespace PhaseOne.CoverageCorrespondences

open MeasureTheory

/-! ## A wave and a chain: the exact evolution of the samples (after IV.08.T05) -/

/-- After IV.08.T05, the step "the sequences `n ↦ cos (θ n)` for distinct `θ` in `[0, π)` are linearly
independent": they are eigenvectors of the sum of the two neighbours with the distinct factors `2 cos θ`. -/
theorem cos_samples_linearIndependent :
    LinearIndependent ℝ (fun θ : Set.Ico (0 : ℝ) Real.pi => fun n : ℤ => Real.cos (θ * n)) := by
  let S : Module.End ℝ (ℤ → ℝ) :=
    { toFun := fun u n => u (n + 1) + u (n - 1)
      map_add' := by intro u v; funext n; simp only [Pi.add_apply]; ring
      map_smul' := by intro c u; funext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine Module.End.eigenvectors_linearIndependent' S
    (fun θ : Set.Ico (0 : ℝ) Real.pi => 2 * Real.cos θ) ?_ _ ?_
  · intro θ φ h
    have h' : Real.cos θ = Real.cos φ := by
      have h2 : 2 * Real.cos θ = 2 * Real.cos φ := h
      linarith
    exact Subtype.ext (Real.injOn_cos ⟨θ.2.1, θ.2.2.le⟩ ⟨φ.2.1, φ.2.2.le⟩ h')
  · intro θ
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · funext n
      show Real.cos (θ * ((n + 1 : ℤ) : ℝ)) + Real.cos (θ * ((n - 1 : ℤ) : ℝ))
        = (2 * Real.cos θ) * Real.cos (θ * n)
      push_cast
      rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
      ring
    · intro h
      have := congrFun h 0
      simp at this

/-- The sampling of a function of the line on the chain of spacing `a`, as a linear map. -/
def chainSampling (a : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun f n := f (n * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The span of the waves `cos (k x)` with `0 ≤ k a < π`. -/
noncomputable def firstBandSpan (a : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun k : {k : ℝ // 0 ≤ k * a ∧ k * a < Real.pi} =>
    fun x : ℝ => Real.cos (k * x))

/-- After IV.08.T05, the step "on this span the sampling is one to one": the sampling on a chain of
spacing `a ≠ 0` is injective on the span of the waves `cos (k x)` with `0 ≤ k a < π`. -/
theorem sampling_injOn_firstBandSpan (a : ℝ) (ha : a ≠ 0) :
    Set.InjOn (chainSampling a) (firstBandSpan a : Set (ℝ → ℝ)) := by
  have li : LinearIndependent ℝ (fun k : {k : ℝ // 0 ≤ k * a ∧ k * a < Real.pi} =>
      chainSampling a (fun x : ℝ => Real.cos (k * x))) := by
    have inj : Function.Injective
        (fun k : {k : ℝ // 0 ≤ k * a ∧ k * a < Real.pi} => (⟨k.1 * a, k.2⟩ : Set.Ico (0 : ℝ) Real.pi)) := by
      intro k l h
      have h' : k.1 * a = l.1 * a := congrArg Subtype.val h
      exact Subtype.ext (mul_right_cancel₀ ha h')
    have h := cos_samples_linearIndependent.comp _ inj
    convert h using 1
    funext k n
    show Real.cos (k.1 * (n * a)) = Real.cos (k.1 * a * n)
    ring_nf
  intro f hf g hg h
  have hsub : f - g ∈ firstBandSpan a := Submodule.sub_mem _ hf hg
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hsub
  have hl' : Finsupp.linearCombination ℝ
      (fun k : {k : ℝ // 0 ≤ k * a ∧ k * a < Real.pi} => fun x : ℝ => Real.cos (k * x)) l = f - g := by
    rw [Finsupp.linearCombination_apply]; exact hl
  have hz : chainSampling a (f - g) = 0 := by rw [map_sub, h, sub_self]
  rw [← hl', Finsupp.apply_linearCombination] at hz
  have l0 : l = 0 := linearIndependent_iff.1 li l hz
  have : f - g = 0 := by rw [← hl', l0, map_zero]
  exact sub_eq_zero.1 this

/-- After IV.08.T05, the step "`V = F U F⁻¹`, defined on the image of `F`, is an evolution of the samples
with `F U = V F` exactly": for every evolution `U` of the pairs of a displacement and its rate in the span
of the waves of the first band, a map `V` of pairs of sequences intertwines it with the sampling of both
members. -/
theorem exact_sample_evolution (a : ℝ) (ha : a ≠ 0)
    (U : firstBandSpan a × firstBandSpan a → firstBandSpan a × firstBandSpan a) :
    ∃ V : (ℤ → ℝ) × (ℤ → ℝ) → (ℤ → ℝ) × (ℤ → ℝ), ∀ g : firstBandSpan a × firstBandSpan a,
      V (chainSampling a g.1, chainSampling a g.2)
        = (chainSampling a (U g).1, chainSampling a (U g).2) := by
  refine (AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff
    (fun g : firstBandSpan a × firstBandSpan a =>
      ((chainSampling a g.1, chainSampling a g.2) : (ℤ → ℝ) × (ℤ → ℝ))) U).2 ?_
  intro g₁ g₂ h
  have h1 : g₁.1 = g₂.1 :=
    Subtype.ext (sampling_injOn_firstBandSpan a ha g₁.1.2 g₂.1.2 (congrArg Prod.fst h))
  have h2 : g₁.2 = g₂.2 :=
    Subtype.ext (sampling_injOn_firstBandSpan a ha g₁.2.2 g₂.2.2 (congrArg Prod.snd h))
  have : g₁ = g₂ := Prod.ext h1 h2
  rw [this]

/-- After IV.08.T05, the step "a difference operator of finite range has a trigonometric polynomial as
its factor on `cos (k x)`, which cannot equal `k²` on an interval": no operator
`u ↦ (n ↦ ∑ j ∈ s, c j * u (n + j))` with a finite set `s` of shifts has the samples of `cos (k x)` as
eigenvectors with the factor `k²` for all `k` of an open interval. -/
theorem finite_range_factor_not_square (s : Finset ℤ) (c : ℤ → ℝ) (a α β : ℝ) (hαβ : α < β) :
    ¬ ∀ k ∈ Set.Ioo α β, ∀ n : ℤ,
      ∑ j ∈ s, c j * Real.cos (k * (((n + j : ℤ) : ℝ) * a)) = k ^ 2 * Real.cos (k * (n * a)) := by
  intro h
  have h0 : ∀ k ∈ Set.Ioo α β, ∑ j ∈ s, c j * Real.cos (k * (j * a)) = k ^ 2 := by
    intro k hk
    have := h k hk 0
    simpa using this
  have hf : AnalyticOnNhd ℝ (fun k : ℝ => ∑ j ∈ s, c j * Real.cos (k * (j * a))) Set.univ := by
    intro k _
    refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
    refine analyticAt_const.mul ?_
    exact (Real.analyticAt_cos).comp (analyticAt_id.mul analyticAt_const)
  have hg : AnalyticOnNhd ℝ (fun k : ℝ => k ^ 2) Set.univ := fun k _ => analyticAt_id.pow 2
  have hev : (fun k : ℝ => ∑ j ∈ s, c j * Real.cos (k * (j * a))) =ᶠ[nhds ((α + β) / 2)]
      (fun k : ℝ => k ^ 2) := by
    have : Set.Ioo α β ∈ nhds ((α + β) / 2) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with k hk using h0 k hk
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ _) hev
  set B : ℝ := ∑ j ∈ s, |c j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hle : ∑ j ∈ s, c j * Real.cos ((B + 1) * (j * a)) ≤ B := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc c j * Real.cos ((B + 1) * (j * a)) ≤ |c j * Real.cos ((B + 1) * (j * a))| := le_abs_self _
      _ = |c j| * |Real.cos ((B + 1) * (j * a))| := abs_mul _ _
      _ ≤ |c j| * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |c j| := mul_one _
  have := heq (Set.mem_univ (B + 1))
  simp only at this
  nlinarith

/-- IV.09.P01, the remark on a wave and its samples: the standing waves `cos (k x) cos (c k t)` of the
wave numbers `0` and `2π/a` have equal samples on the chain at the start and opposite samples at
`t = a / (2 c)`. -/
theorem alias_samples_opposite (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    Real.cos (2 * Real.pi / a * (n * a)) * Real.cos (c * (2 * Real.pi / a) * 0)
        = Real.cos (0 * (n * a)) * Real.cos (c * 0 * 0)
      ∧ Real.cos (2 * Real.pi / a * (n * a)) * Real.cos (c * (2 * Real.pi / a) * (a / (2 * c)))
        = -(Real.cos (0 * (n * a)) * Real.cos (c * 0 * (a / (2 * c)))) := by
  have e1 : 2 * Real.pi / a * (n * a) = n * (2 * Real.pi) := by field_simp
  have e2 : c * (2 * Real.pi / a) * (a / (2 * c)) = Real.pi := by field_simp
  rw [e1, e2, Real.cos_int_mul_two_pi]
  simp

/-! ## The three occupation laws (IV.09.P01, IV.03.T05) -/

/-- IV.09.P01, the remark on the three occupation laws: for `e^{-x} ≤ δ < 1` each quantum law differs from
the dilute form by at most `δ² / (1 - δ)`, and the two from each other by at most `2 δ² / (1 - δ²)`; the
three differences are not negative. -/
theorem occupation_laws_within (x δ : ℝ) (h : Real.exp (-x) ≤ δ) (hδ : δ < 1) :
    (0 ≤ 1 / (Real.exp x - 1) - Real.exp (-x)
        ∧ 1 / (Real.exp x - 1) - Real.exp (-x) ≤ δ ^ 2 / (1 - δ))
      ∧ (0 ≤ Real.exp (-x) - 1 / (Real.exp x + 1)
        ∧ Real.exp (-x) - 1 / (Real.exp x + 1) ≤ δ ^ 2 / (1 - δ))
      ∧ (0 ≤ 1 / (Real.exp x - 1) - 1 / (Real.exp x + 1)
        ∧ 1 / (Real.exp x - 1) - 1 / (Real.exp x + 1) ≤ 2 * δ ^ 2 / (1 - δ ^ 2)) := by
  set y := Real.exp (-x) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y < 1 := lt_of_le_of_lt h hδ
  have ex : Real.exp x = 1 / y := by rw [hy, Real.exp_neg]; simp
  have δ0 : 0 < δ := lt_of_lt_of_le y0 h
  have eB : 1 / (Real.exp x - 1) = y / (1 - y) := by
    rw [ex]; field_simp
  have eF : 1 / (Real.exp x + 1) = y / (1 + y) := by
    rw [ex]; field_simp
  have d1 : y / (1 - y) - y = y ^ 2 / (1 - y) := by
    have : (1 - y) ≠ 0 := by linarith
    field_simp; ring
  have d2 : y - y / (1 + y) = y ^ 2 / (1 + y) := by
    field_simp; ring
  have d3 : y / (1 - y) - y / (1 + y) = 2 * y ^ 2 / (1 - y ^ 2) := by
    have h1 : (1 - y) ≠ 0 := by linarith
    have h2 : (1 - y ^ 2) ≠ 0 := by nlinarith
    field_simp; ring
  have sq : y ^ 2 ≤ δ ^ 2 := by nlinarith
  have b1 : y ^ 2 / (1 - y) ≤ δ ^ 2 / (1 - δ) :=
    div_le_div₀ (by positivity) sq (by linarith) (by linarith)
  rw [eB, eF, d1, d2, d3]
  have p1 : 0 < 1 - y := by linarith
  refine ⟨⟨by positivity, b1⟩, ⟨by positivity, ?_⟩, ⟨?_, ?_⟩⟩
  · have : y ^ 2 / (1 + y) ≤ y ^ 2 / (1 - y) :=
      div_le_div₀ (by positivity) le_rfl (by linarith) (by linarith)
    linarith
  · have : 0 < 1 - y ^ 2 := by nlinarith
    positivity
  · have hp : 0 < 1 - δ ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) (by linarith) hp (by nlinarith)

/-! ## The two constants in one background (IV.06.P01) -/

/-- IV.06.P01 (2), the constant of a wave of the generator: with the kinetic part divided by the clock
rate `N` and the stored part multiplied by it, the relation `(ρ / N) ω² = (N H) k²` of frequency and wave
number is `ω² = (N √(H/ρ))² k²`. -/
theorem wave_constant_in_background (N ρ H ω k : ℝ) (hN : 0 < N) (hρ : 0 < ρ) (hH : 0 ≤ H) :
    ρ / N * ω ^ 2 = N * H * k ^ 2 ↔ ω ^ 2 = (N * Real.sqrt (H / ρ)) ^ 2 * k ^ 2 := by
  have hs : Real.sqrt (H / ρ) ^ 2 = H / ρ := Real.sq_sqrt (div_nonneg hH hρ.le)
  rw [mul_pow, hs]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

/-- IV.06.P01 (2), the step "the two constants are equal exactly under the matching condition": for a
clock rate `N > 0`, the constants `N √(H/ρ)` of the wave and `N c` of the body are equal exactly when
`H / ρ = c²`. -/
theorem constants_equal_iff_matching (N ρ H c : ℝ) (hN : 0 < N) (hρ : 0 < ρ) (hH : 0 ≤ H) (hc : 0 < c) :
    N * Real.sqrt (H / ρ) = N * c ↔ H / ρ = c ^ 2 := by
  constructor
  · intro h
    have h' : Real.sqrt (H / ρ) = c := mul_left_cancel₀ hN.ne' h
    rw [← h', Real.sq_sqrt (div_nonneg hH hρ.le)]
  · intro h
    rw [h, Real.sqrt_sq hc.le]

/-! ## Two modes and the continuum (IV.09.T03 (2)) -/

/-- IV.09.T03 (2), the step from a level set to a sphere: for `κ ≠ 0` and `s > 0` the level sets of
`ε + κ |k|^{2s}` are spheres. -/
theorem dispersion_level_sets_spheres {E : Type*} [NormedAddCommGroup E] (ε κ s : ℝ) (hκ : κ ≠ 0)
    (hs : 0 < s) (k l : E) (h : ε + κ * ‖k‖ ^ (2 * s) = ε + κ * ‖l‖ ^ (2 * s)) : ‖k‖ = ‖l‖ := by
  have h1 : ‖k‖ ^ (2 * s) = ‖l‖ ^ (2 * s) := mul_left_cancel₀ hκ (add_left_cancel h)
  have h2s : (2 * s) ≠ 0 := by positivity
  have : (‖k‖ ^ (2 * s)) ^ (1 / (2 * s)) = (‖l‖ ^ (2 * s)) ^ (1 / (2 * s)) := by rw [h1]
  rwa [← Real.rpow_mul (norm_nonneg k), ← Real.rpow_mul (norm_nonneg l), mul_one_div_cancel h2s,
    Real.rpow_one, Real.rpow_one] at this

/-- IV.09.T03 (2), in the Fourier variable: for `κ ≠ 0`, `s > 0` and `ω(k) = ε + κ |k|^{2s}` on the whole
space of dimension `d + 1`, an amplitude that the free evolution `e^{i t ω(k)}` preserves up to a factor at
every time is zero almost everywhere. -/
theorem no_mode_kept_by_free_evolution (d : ℕ) (ε κ s : ℝ) (hκ : κ ≠ 0) (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (h : ∀ t : ℝ, ∃ l : ℂ, ∀ᵐ k : EuclideanSpace ℝ (Fin (d + 1)),
      Complex.exp (t * ((ε + κ * ‖k‖ ^ (2 * s) : ℝ) : ℂ) * Complex.I) * f k = l * f k) :
    f =ᵐ[volume] 0 := by
  obtain ⟨r, hr⟩ := AbstractPhysics.QuantumPhysics.QuantumFieldTheory.invariant_mode_on_level_set
    volume (fun k : EuclideanSpace ℝ (Fin (d + 1)) => ε + κ * ‖k‖ ^ (2 * s)) f h
  by_cases hex : ∃ k₀ : EuclideanSpace ℝ (Fin (d + 1)), ε + κ * ‖k₀‖ ^ (2 * s) = r
  · obtain ⟨k₀, hk₀⟩ := hex
    refine AbstractPhysics.QuantumPhysics.QuantumFieldTheory.no_invariant_single_mode d f ‖k₀‖ ?_
    filter_upwards [hr] with k hk hne
    refine hk fun heq => hne ?_
    exact dispersion_level_sets_spheres ε κ s hκ hs k k₀ (heq.trans hk₀.symm)
  · filter_upwards [hr] with k hk
    exact hk fun heq => hex ⟨k, heq⟩

/-! ## The norm of an evolved amplitude (discussion after IV.01.P01) -/

/-- Discussion after IV.01.P01, fourth row of the table, the step "hence the norm": the evolution
`b(k) ↦ e^{-i t ω(k)} b(k)` with a real spectral function keeps the integral of `|b(k)|²`. -/
theorem evolved_amplitude_norm {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : E → ℝ)
    (b : E → ℂ) (t : ℝ) :
    ∫ k, ‖Complex.exp (-(Complex.I * (t * ω k))) * b k‖ ^ 2 ∂μ = ∫ k, ‖b k‖ ^ 2 ∂μ := by
  congr 1
  funext k
  rw [AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.spectral_evolution_modulus]

/-! ## The state of largest entropy with given weights of the sectors (IV.04.D01, IV.04.T01 (5)) -/

section EntropyMaximum

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The sector of the label `i`: the projection on the vectors of the orthonormal basis `W` (the columns
of a unitary matrix) that carry the label `i` under the labelling `lab`. -/
def basisSector (W : Matrix n n ℂ) (lab : n → ι) (i : ι) : Matrix n n ℂ :=
  W * Matrix.diagonal (fun k => if lab k = i then (1 : ℂ) else 0) * Wᴴ

/-- IV.04.D01, the step "among all states with these weights, the one of largest entropy is
`σ = ∑ (w_E / d_E) P_E`", for sectors given by a labelling of an orthonormal basis: every positive
semidefinite `τ` whose weights `Tr (τ P_E)` are those of the preparation `ρ` has entropy at most that of
the statistical state of `ρ`. -/
theorem entropy_le_statState_basis (W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (lab : n → ι)
    (ρ τ : Matrix n n ℂ) (hτ : τ.PosSemidef)
    (hw : ∀ i, (τ * basisSector W lab i).trace = (ρ * basisSector W lab i).trace) :
    entropy τ ≤ entropy (PhaseOne.statState (basisSector W lab) ρ) := by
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
  have hk := klein_matrix τ W hτ hW q hq hs h0
  rw [hσ, entropy_unitary W _ hW, entropy_diagonal]
  have e : ∑ k, Real.negMulLog (q k) = -∑ k, (T k k).re * Real.log (q k) := by
    have h := key (fun i => Real.log (c i / m i))
    rw [← Finset.sum_neg_distrib]
    have h' : ∑ k, (T k k).re * Real.log (q k) = ∑ k, q k * Real.log (q k) := h.symm
    rw [Finset.sum_neg_distrib, h', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.negMulLog]; ring
  rw [e]
  exact hk

/-- A complete family of pairwise orthogonal self-adjoint projections is the family of sectors of a
labelling of an orthonormal basis. -/
theorem sectors_eq_basisSector (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1) :
    ∃ (W : Matrix n n ℂ) (lab : n → ι), W * Wᴴ = 1 ∧ ∀ i, P i = basisSector W lab i := by
  classical
  let cf : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have cinj : Function.Injective cf := by
    intro i j h
    have h' : ((Fintype.equivFin ι i : ℕ) : ℝ) = ((Fintype.equivFin ι j : ℕ) : ℝ) := h
    exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h'))
  have hK : (∑ i, (cf i : ℂ) • P i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, (hH i).eq]
    simp
  set K : Matrix n n ℂ := ∑ i, (cf i : ℂ) • P i with hKdef
  set V : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  set D : Matrix n n ℂ := Matrix.diagonal (fun k => (hK.eigenvalues k : ℂ)) with hD
  have s2 : K = V * D * Vᴴ := by
    have := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set Q : ι → Matrix n n ℂ := fun i => Vᴴ * P i * V with hQ
  have Qk : ∀ i, Q i = Vᴴ * P i * V := fun _ => rfl
  have hQQ : ∀ i j, Q i * Q j = if i = j then Q i else 0 := by
    intro i j
    have e : Q i * Q j = Vᴴ * (P i * P j) * V := by
      rw [Qk, Qk]
      calc Vᴴ * P i * V * (Vᴴ * P j * V) = Vᴴ * (P i * ((V * Vᴴ) * (P j * V))) := by
            simp only [Matrix.mul_assoc]
        _ = Vᴴ * (P i * P j) * V := by rw [v2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [e, hP]
    split_ifs with h
    · subst h; rfl
    · simp
  have hQ1 : ∑ i, Q i = 1 := by
    show ∑ i, Vᴴ * P i * V = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1, Matrix.mul_one, v1]
  have hQD : ∑ i, (cf i : ℂ) • Q i = D := by
    have e : ∀ i, (cf i : ℂ) • Q i = Vᴴ * ((cf i : ℂ) • P i) * V := by
      intro i
      rw [Qk, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hKdef]
    have s3 : Vᴴ * K * V = Vᴴ * (V * D * Vᴴ) * V := by rw [← s2]
    rw [s3]
    calc Vᴴ * (V * D * Vᴴ) * V = (Vᴴ * V) * D * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [v1]; simp
  have hr : ∀ i, Q i * D = (cf i : ℂ) • Q i := by
    intro i
    rw [← hQD, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, hQQ]
    simp
  have hl : ∀ i, D * Q i = (cf i : ℂ) • Q i := by
    intro i
    rw [← hQD, Finset.sum_mul]
    simp_rw [Matrix.smul_mul, hQQ]
    simp
  have er : ∀ i k l, Q i k l ≠ 0 → hK.eigenvalues l = cf i := by
    intro i k l hne
    have h := congrFun (congrFun (hr i) k) l
    rw [hD, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hne h)
  have offd : ∀ i k l, k ≠ l → Q i k l = 0 := by
    intro i k l hkl
    by_contra hne
    have hsum : ∑ j, Q j k l = 0 := by
      have := congrFun (congrFun hQ1 k) l
      rwa [Matrix.sum_apply, Matrix.one_apply_ne hkl] at this
    rw [Finset.sum_eq_single i] at hsum
    · exact hne hsum
    · intro j _ hji
      by_contra hj
      exact hji (cinj ((er j k l hj).symm.trans (er i k l hne)))
    · simp
  have idem : ∀ i k, Q i k k * Q i k k = Q i k k := by
    intro i k
    have hii : Q i * Q i = Q i := by simpa using hQQ i i
    have := congrFun (congrFun hii k) k
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at this
    · exact this
    · intro l _ hlk
      rw [offd i k l (Ne.symm hlk), zero_mul]
    · simp
  have ex : ∀ k, ∃ i, Q i k k ≠ 0 := by
    intro k
    by_contra h
    push Not at h
    have := congrFun (congrFun hQ1 k) k
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at this
    simp [h] at this
  choose lab hlab using ex
  have hval : ∀ i k, Q i k k = if lab k = i then 1 else 0 := by
    intro i k
    split_ifs with h
    · subst h
      exact (mul_eq_left₀ (hlab k)).1 (idem (lab k) k)
    · by_contra hne
      exact h (cinj ((er _ k k (hlab k)).symm.trans (er i k k hne)))
  refine ⟨V, lab, v2, fun i => ?_⟩
  have hQi : Q i = Matrix.diagonal (fun k => if lab k = i then (1 : ℂ) else 0) := by
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp [hval]
    · rw [offd i k l hkl, Matrix.diagonal_apply_ne _ hkl]
  unfold basisSector
  rw [← hQi, Qk]
  calc P i = (V * Vᴴ) * P i * (V * Vᴴ) := by rw [v2]; simp
    _ = V * (Vᴴ * P i * V) * Vᴴ := by simp only [Matrix.mul_assoc]

/-- IV.04.D01, the step "among all states with these weights, the one of largest entropy is
`σ = ∑ (w_E / d_E) P_E`": for a complete family of pairwise orthogonal self-adjoint projections `P_E`, every
positive semidefinite `τ` whose weights `Tr (τ P_E)` are those of the preparation `ρ` has entropy at most
that of the statistical state of `ρ`. -/
theorem entropy_le_statState (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1)
    (ρ τ : Matrix n n ℂ) (hτ : τ.PosSemidef)
    (hw : ∀ i, (τ * P i).trace = (ρ * P i).trace) :
    entropy τ ≤ entropy (PhaseOne.statState P ρ) := by
  obtain ⟨W, lab, hW, hPi⟩ := sectors_eq_basisSector P hH hP h1
  have e : P = basisSector W lab := funext hPi
  subst e
  exact entropy_le_statState_basis W hW lab ρ τ hτ hw

omit [DecidableEq n] [DecidableEq ι] in
/-- The limit of the time average, `∑ P_E ρ P_E`, of a positive semidefinite preparation is positive
semidefinite, for self-adjoint `P_E`. -/
theorem dephase_posSemidef (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : (PhaseOne.dephase P ρ).PosSemidef := by
  unfold PhaseOne.dephase
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    fun i _ => ?_
  have := hρ.mul_mul_conjTranspose_same (P i)
  rwa [(hH i).eq] at this

/-- The limit of the time average has the weights of the preparation. -/
theorem dephase_weights (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (ρ : Matrix n n ℂ) (j : ι) :
    (PhaseOne.dephase P ρ * P j).trace = (ρ * P j).trace := by
  have h := PhaseOne.dephase_reads_functions P ρ (fun i => if i = j then (1 : ℂ) else 0) hP
  simpa using h

/-- IV.04.T01 (5), the inequality `S(ρ̄) ≤ S(σ)`: the limit of the time average of a preparation has
entropy at most that of its statistical state. -/
theorem entropy_dephase_le_statState (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (h1 : ∑ i, P i = 1)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    entropy (PhaseOne.dephase P ρ) ≤ entropy (PhaseOne.statState P ρ) :=
  entropy_le_statState P hH hP h1 ρ _ (dephase_posSemidef P hH ρ hρ) (dephase_weights P hP ρ)

omit [DecidableEq n] in
/-- The statistical state of a positive semidefinite preparation is positive semidefinite, for pairwise
orthogonal self-adjoint projections. -/
theorem statState_posSemidef (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : (PhaseOne.statState P ρ).PosSemidef := by
  unfold PhaseOne.statState
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    fun i _ => ?_
  have hii : P i * P i = P i := by simpa using hP i i
  have hPi : (P i).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (P i)
    rwa [(hH i).eq, hii] at this
  have hw : 0 ≤ (ρ * P i).trace := by
    have h := (hρ.mul_mul_conjTranspose_same (P i)).trace_nonneg
    rwa [(hH i).eq, PhaseOne.trace_block P ρ hP i] at h
  have hd : 0 ≤ (P i).trace := hPi.trace_nonneg
  have ha : 0 ≤ (ρ * P i).trace / (P i).trace := by
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 hw
    obtain ⟨h3, h4⟩ := Complex.nonneg_iff.1 hd
    have e1 : (ρ * P i).trace = (((ρ * P i).trace.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h2.symm)
    have e2 : (P i).trace = (((P i).trace.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4.symm)
    rw [e1, e2, ← Complex.ofReal_div]
    exact Complex.zero_le_real.2 (div_nonneg h1 h3)
  exact hPi.smul ha

/-- IV.04.T03, the chain `S(ρ̄) ≤ S(σ') ≤ S(σ)` for a further conserved label: with joint sectors `P'`
(complete, pairwise orthogonal, self-adjoint, occupied) that refine the sectors `P_E = ∑ P'` of the first
label along a map `π` of the labels, the limit of the time average has entropy at most that of the
statistical state on the joint sectors, which has entropy at most that of the statistical state on the
sectors of the first label. -/
theorem entropy_chain_further_label {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P' : κ → Matrix n n ℂ) (hH : ∀ j, (P' j).IsHermitian)
    (hP : ∀ j j', P' j * P' j' = if j = j' then P' j else 0) (h1 : ∑ j, P' j = 1)
    (hd : ∀ j, (P' j).trace ≠ 0) (π : κ → ι) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    entropy (PhaseOne.dephase (fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i), P' j) ρ)
        ≤ entropy (PhaseOne.statState P' ρ)
      ∧ entropy (PhaseOne.statState P' ρ)
        ≤ entropy (PhaseOne.statState
            (fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i), P' j) ρ) := by
  classical
  set P : ι → Matrix n n ℂ := fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i), P' j with hPdef
  have Pk : ∀ i, P i = ∑ j ∈ Finset.univ.filter (fun j => π j = i), P' j := fun _ => rfl
  have PH : ∀ i, (P i).IsHermitian := by
    intro i
    unfold Matrix.IsHermitian
    rw [Pk, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hH j).eq
  have PP' : ∀ i j, P i * P' j = if π j = i then P' j else 0 := by
    intro i j
    rw [Pk, Finset.sum_mul]
    simp_rw [hP]
    rw [Finset.sum_ite_eq' ]
    simp
  have P'P : ∀ i j, P' j * P i = if π j = i then P' j else 0 := by
    intro i j
    rw [Pk, Finset.mul_sum]
    simp_rw [hP]
    rw [Finset.sum_ite_eq]
    simp
  have PP : ∀ i i', P i * P i' = if i = i' then P i else 0 := by
    intro i i'
    rw [Pk i', Finset.mul_sum]
    simp_rw [PP']
    split_ifs with h
    · subst h
      rw [Pk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (Finset.mem_filter.1 hj).2]
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]
      rw [(Finset.mem_filter.1 hj).2]
      exact fun h' => h h'.symm
  have P1 : ∑ i, P i = 1 := by
    rw [← h1]
    exact Finset.sum_fiberwise Finset.univ π P'
  have w1 : ∀ j, (PhaseOne.dephase P ρ * P' j).trace = (ρ * P' j).trace := by
    intro j
    unfold PhaseOne.dephase
    rw [Finset.sum_mul]
    have e : ∀ i, P i * ρ * P i * P' j = if π j = i then P i * ρ * P' j else 0 := by
      intro i
      rw [Matrix.mul_assoc (P i * ρ), PP']
      split_ifs <;> simp
    simp_rw [e]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Matrix.trace_mul_cycle, P'P, if_pos rfl,
      Matrix.trace_mul_comm]
  have w2 : ∀ i, (PhaseOne.statState P' ρ * P i).trace = (ρ * P i).trace := by
    intro i
    have h := PhaseOne.statState_reads_functions P' ρ (fun j => if π j = i then (1 : ℂ) else 0) hP hd
    have e : ∑ j, (if π j = i then (1 : ℂ) else 0) • P' j = P i := by
      rw [Pk, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at h
    rw [h, Pk, Finset.mul_sum, Matrix.trace_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  exact ⟨entropy_le_statState P' hH hP h1 ρ _ (dephase_posSemidef P PH ρ hρ) w1,
    entropy_le_statState P PH PP P1 ρ _ (statState_posSemidef P' hH hP ρ hρ) w2⟩

end EntropyMaximum

/-! ## A scale action under a linear aggregation, in any dimension (IV.07.T03) -/

section ScaleActionAggregation

open AbstractPhysics.AbstractStructure.Action

/-- A finite Laurent sum with coefficients in a vector space that vanishes on an infinite set of non-zero
points has all its coefficients nought. -/
theorem laurent_module_coefficients_zero_on {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0) (s : Finset ℤ) (w : ℤ → M)
    (h : ∀ x ∈ S, ∑ k ∈ s, x ^ k • w k = 0) : ∀ k ∈ s, w k = 0 := by
  intro k hk
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K M, φ (w k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ((Module.forall_dual_apply_eq_zero_iff K (w k)).1 hall)
  refine hφ (laurent_coefficients_zero_on S hS hS0 s (fun j => φ (w j)) (fun x hx => ?_) k hk)
  have := congrArg φ (h x hx)
  simpa [map_sum, mul_comm] using this

variable {K V W : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- IV.07.T03 without a restriction on the dimension: for a scale action `F(r) = ∑ r^k P_k` with finitely
many integral weights on a vector space over an infinite field, and a linear aggregation `A`, the kernel
of `A` is invariant under every `F(r)`, `r ≠ 0`, exactly when it is invariant under every `P_k`. -/
theorem kernel_invariant_iff_projections_linear (s : Finset ℤ) (P : ℤ → V →ₗ[K] V) (A : V →ₗ[K] W) :
    (∀ r : K, r ≠ 0 → ∀ x : V, A x = 0 → A ((∑ k ∈ s, r ^ k • P k) x) = 0)
      ↔ ∀ k ∈ s, ∀ x : V, A x = 0 → A (P k x) = 0 := by
  constructor
  · intro h k hk x hx
    refine laurent_module_coefficients_zero_on {r : K | r ≠ 0} (nonzero_infinite K) (fun _ hr => hr) s
      (fun j => A (P j x)) (fun r hr => ?_) k hk
    have := h r hr x hx
    simpa [LinearMap.sum_apply, map_sum] using this
  · intro h r _ x hx
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_eq_zero fun k hk => by rw [h k hk x hx, smul_zero]

/-- IV.07.T03, the step "and then, and only then, an induced scale action exists on the aggregated
readings", without a restriction on the dimension: a map `G` of the aggregated readings with
`G (A x) = A (F(r) x)` exists for every `r ≠ 0` exactly when the kernel of `A` is invariant under every
`P_k`. -/
theorem induced_action_on_readings_iff (s : Finset ℤ) (P : ℤ → V →ₗ[K] V) (A : V →ₗ[K] W) :
    (∀ r : K, r ≠ 0 → ∃ G : W → W, ∀ x : V, G (A x) = A ((∑ k ∈ s, r ^ k • P k) x))
      ↔ ∀ k ∈ s, ∀ x : V, A x = 0 → A (P k x) = 0 := by
  rw [← kernel_invariant_iff_projections_linear]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff]
  constructor
  · intro h x hx
    have := h x 0 (by rw [hx, map_zero])
    rwa [map_zero, map_zero] at this
  · intro h x y hxy
    have := h (x - y) (by rw [map_sub, hxy, sub_self])
    rw [map_sub, map_sub] at this
    exact sub_eq_zero.1 this

end ScaleActionAggregation

/-! ## The reading of mass as an inertia (IV.01.D01, IV.01.C01, IV.01.T02) -/

section Inertia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- IV.01.D01, the second derivative at rest of a relation that depends on the magnitude of the wave
number alone: if `ω(k) = w(|k|)` with `w' = u`, `u 0 = 0` and `u' 0 = ω''(0)`, the rate of place
`(u(|k|) / |k|) k` has at `k = 0` the derivative `ω''(0)` times the identity. -/
theorem radial_rate_of_place_derivative (u : ℝ → ℝ) (w2 : ℝ) (hu0 : u 0 = 0)
    (hu : HasDerivAt u w2 0) :
    HasFDerivAt (fun k : E => (u ‖k‖ / ‖k‖) • k) (w2 • ContinuousLinearMap.id ℝ E) 0 := by
  have h1 : (fun x : ℝ => u x - w2 * x) =o[nhds 0] (fun x : ℝ => x) := by
    have := hasDerivAt_iff_isLittleO_nhds_zero.1 hu
    simpa [hu0, mul_comm] using this
  have h2 : (fun k : E => u ‖k‖ - w2 * ‖k‖) =o[nhds 0] (fun k : E => ‖k‖) :=
    h1.comp_tendsto (tendsto_norm_zero (E := E))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_norm_left.1 (Asymptotics.isLittleO_norm_right.1 ?_)
  refine (Asymptotics.isLittleO_norm_left.2 h2).congr_left fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp [hu0]
  · have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
    have e : (u ‖0 + k‖ / ‖0 + k‖) • (0 + k) - (u ‖(0 : E)‖ / ‖(0 : E)‖) • (0 : E)
        - (w2 • ContinuousLinearMap.id ℝ E) k = ((u ‖k‖ - w2 * ‖k‖) / ‖k‖) • k := by
      simp only [zero_add, smul_zero, sub_zero, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [← sub_smul]
      congr 1
      field_simp
    rw [e, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hn]

/-- IV.01.D01, the step "hence the acceleration of a packet at rest is `ω''(0) F / a`": if a force `F`
changes the wave number at the rate `F / a`, and the rate of place has at rest the derivative `ω''(0)`
times the identity, then the rate of place of a packet at rest changes at the rate `(ω''(0) / a) F`. -/
theorem rate_of_place_acceleration_at_rest (v : E → E) (w2 a : ℝ) (F : E) (k : ℝ → E) (t₀ : ℝ)
    (hv : HasFDerivAt v (w2 • ContinuousLinearMap.id ℝ E) 0) (hk0 : k t₀ = 0)
    (hk : HasDerivAt k (a⁻¹ • F) t₀) :
    HasDerivAt (fun t => v (k t)) ((w2 / a) • F) t₀ := by
  have hv' : HasFDerivAt v (w2 • ContinuousLinearMap.id ℝ E) (k t₀) := by rw [hk0]; exact hv
  have h := hv'.comp_hasDerivAt t₀ hk
  have e : (w2 • ContinuousLinearMap.id ℝ E) (a⁻¹ • F) = (w2 / a) • F := by
    simp [smul_smul, div_eq_mul_inv, mul_comm]
  rw [e] at h
  exact h

/-- IV.01.D01 with IV.01.C01: the acceleration at rest of a packet of a relation that depends on the
magnitude of the wave number alone, `ω(k) = w(|k|)` with `w' = u`, is `(ω''(0) / a) F`. -/
theorem radial_acceleration_at_rest (u : ℝ → ℝ) (w2 a : ℝ) (hu0 : u 0 = 0) (hu : HasDerivAt u w2 0)
    (F : E) (k : ℝ → E) (t₀ : ℝ) (hk0 : k t₀ = 0) (hk : HasDerivAt k (a⁻¹ • F) t₀) :
    HasDerivAt (fun t => (u ‖k t‖ / ‖k t‖) • k t) ((w2 / a) • F) t₀ :=
  rate_of_place_acceleration_at_rest _ w2 a F k t₀ (radial_rate_of_place_derivative u w2 hu0 hu) hk0 hk

/-- IV.01.C01, `ω''(0) = c² / Ω` in any dimension: the rate of place `c² k / ω(k)` of the square-root
branch has at rest the derivative `c² / Ω` times the identity. -/
theorem sqrt_branch_rate_derivative_at_rest (c Ω : ℝ) (hΩ : 0 < Ω) :
    HasFDerivAt (fun k : E => (c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k)
      ((c ^ 2 / Ω) • ContinuousLinearMap.id ℝ E) 0 := by
  have h := radial_rate_of_place_derivative (E := E)
    (fun κ : ℝ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) (c ^ 2 / Ω) (by simp)
    (AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest c Ω hΩ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp
  · have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
    show (c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k
      = (c ^ 2 * ‖k‖ / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2) / ‖k‖) • k
    congr 1
    field_simp

/-- IV.01.T02, the exact condition: with `E^rest = a ω(0)` and `m = a / ω''(0)`, for `a ≠ 0` and
`ω''(0) ≠ 0`, the relation `E^rest = m c²` holds exactly when `ω(0) ω''(0) = c²`. -/
theorem rest_energy_mass_iff (a w0 w2 c : ℝ) (ha : a ≠ 0) (hw : w2 ≠ 0) :
    a * w0 = a / w2 * c ^ 2 ↔ w0 * w2 = c ^ 2 := by
  constructor
  · intro h
    field_simp at h
    exact h
  · intro h
    field_simp
    exact h

/-- IV.01.T02, the sufficiency: for `ω² = c² κ² + Ω²` of first degree in `κ²`, with `Ω > 0`, the product
of the frequency at rest and its second derivative at rest is `c²`. -/
theorem first_degree_sufficient (c Ω : ℝ) (hΩ : 0 < Ω) :
    Real.sqrt (c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2)
      * deriv (deriv fun κ : ℝ => Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) 0 = c ^ 2 := by
  have h1 : (deriv fun κ : ℝ => Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2))
      = fun κ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) :=
    funext fun k => (AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_of_place c Ω k hΩ).deriv
  rw [h1, (AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest c Ω hΩ).deriv,
    show c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  field_simp

end Inertia

/-! ## Agreement to a tolerance from samples (IV.02.T05) -/

/-- IV.02.T05, the last sentence as stated: if `O₁` and `O₂ ∘ F` are Lipschitz with constant `L` on a set
containing the domain and the samples, and every point of the domain is within `δ` of a sample, agreement
to `ε` on the samples becomes agreement to `ε + 2 L δ` on the domain. -/
theorem agree_of_net_on {Z₁ Z₂ M : Type*} [PseudoMetricSpace Z₁] [PseudoMetricSpace M]
    (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂) (L : NNReal) (S D D' : Set Z₁) (ε δ : ℝ)
    (h₁ : LipschitzOnWith L O₁ S) (h₂ : LipschitzOnWith L (O₂ ∘ F) S) (hD : D ⊆ S) (hD' : D' ⊆ S)
    (hnet : ∀ z ∈ D, ∃ z' ∈ D', dist z z' ≤ δ) (h : PhaseOne.Agree O₁ O₂ F D' ε) :
    PhaseOne.Agree O₁ O₂ F D (ε + 2 * L * δ) := by
  intro z hz
  obtain ⟨z', hz', hd⟩ := hnet z hz
  have a1 : dist (O₁ z) (O₁ z') ≤ L * δ :=
    (h₁.dist_le_mul z (hD hz) z' (hD' hz')).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  have a2 : dist (O₂ (F z')) (O₂ (F z)) ≤ L * δ := by
    rw [dist_comm z z'] at hd
    exact (h₂.dist_le_mul z' (hD' hz') z (hD hz)).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  have a3 : dist (O₁ z') (O₂ (F z')) ≤ ε := h z' hz'
  have t := dist_triangle4 (O₁ z) (O₁ z') (O₂ (F z')) (O₂ (F z))
  linarith

/-! ## A state of two components and its vector (IV.02.T06, map 11; IV.01.T05) -/

section TwoComponents

open Matrix AbstractPhysics.Unification.QuantumClassicalCorrespondence
  AbstractPhysics.AbstractStructure.Action

open scoped ComplexOrder

/-- IV.02.T06, map 11, and IV.01.T05: the matrix `½ (1 + r · σ)` of a real vector `r` is positive
semidefinite exactly when `|r| ≤ 1`. -/
theorem state_posSemidef_iff (r : Fin 3 → ℝ) :
    (stateOfVector r).PosSemidef ↔ r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≤ 1 := by
  constructor
  · intro h
    have hd := h.det_nonneg
    rw [state_det] at hd
    have := Complex.zero_le_real.1 hd
    linarith
  · intro h
    have key : stateOfVector r = (stateOfVector r)ᴴ * stateOfVector r
        + (((1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [state_hermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [stateOfVector, dirMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq]
    rw [key]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith)))

end TwoComponents

/-! ## A wave and a chain: the strict sign and the bound in time (IV.02.T06, map 13; IV.08.T05) -/

/-- IV.08.T05, the step "and is never equal to it for `k ≠ 0`" (map 13, the strict sign): the factor
`2 (1 - cos (k a)) / a²` of the chain is strictly below `k²`. -/
theorem chain_symbol_strict (k a : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    2 * (1 - Real.cos (k * a)) / a ^ 2 < k ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have h := Real.one_sub_sq_div_two_lt_cos (x := k * a) (mul_ne_zero hk ha)
  rw [div_lt_iff₀ ha2]
  nlinarith

/-- The frequency of the chain of spacing `a` for the samples of `cos (k x)`. -/
noncomputable def chainFrequency (k a c : ℝ) : ℝ := 2 * c / |a| * |Real.sin (k * a / 2)|

/-- The square of the frequency of the chain is `c²` times the factor of the second difference. -/
theorem chainFrequency_sq (k a c : ℝ) (ha : a ≠ 0) :
    chainFrequency k a c ^ 2 = c ^ 2 * (2 * (1 - Real.cos (k * a)) / a ^ 2) := by
  unfold chainFrequency
  have h := Real.sin_sq_eq_half_sub (k * a / 2)
  have e : 2 * (k * a / 2) = k * a := by ring
  rw [e] at h
  rw [mul_pow, div_pow, sq_abs, sq_abs, h]
  field_simp

/-- IV.02.T06, map 13: the chain started at rest from the samples of `cos (k x)`,
`u_n(t) = cos (k n a) cos (Ω t)` with the frequency `Ω` of the chain, solves the equation of the chain
`ü_n = c² (u_{n+1} + u_{n-1} - 2 u_n) / a²`. -/
theorem chain_solution (k a c : ℝ) (ha : a ≠ 0) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun τ => Real.cos (k * (n * a)) * Real.cos (chainFrequency k a c * τ))
        (-(chainFrequency k a c * (Real.cos (k * (n * a)) * Real.sin (chainFrequency k a c * t)))) t
      ∧ HasDerivAt
        (fun τ => -(chainFrequency k a c * (Real.cos (k * (n * a)) * Real.sin (chainFrequency k a c * τ))))
        (c ^ 2 * ((Real.cos (k * (((n + 1 : ℤ) : ℝ) * a)) * Real.cos (chainFrequency k a c * t)
          + Real.cos (k * (((n - 1 : ℤ) : ℝ) * a)) * Real.cos (chainFrequency k a c * t)
          - 2 * (Real.cos (k * (n * a)) * Real.cos (chainFrequency k a c * t))) / a ^ 2)) t := by
  set Ω := chainFrequency k a c with hΩ
  have hlin : HasDerivAt (fun τ : ℝ => Ω * τ) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  constructor
  · have h := (hlin.cos).const_mul (Real.cos (k * (n * a)))
    convert h using 1
    ring
  · have h := (((hlin.sin).const_mul (Real.cos (k * (n * a)))).const_mul Ω).neg
    convert h using 1
    have hsq := chainFrequency_sq k a c ha
    rw [← hΩ] at hsq
    have e1 : Real.cos (k * (((n + 1 : ℤ) : ℝ) * a)) + Real.cos (k * (((n - 1 : ℤ) : ℝ) * a))
        = 2 * Real.cos (k * a) * Real.cos (k * (n * a)) := by
      push_cast
      rw [show k * ((n + 1) * a) = k * (n * a) + k * a by ring,
        show k * (((n : ℝ) - 1) * a) = k * (n * a) - k * a by ring, Real.cos_add, Real.cos_sub]
      ring
    have e2 : c ^ 2 * ((Real.cos (k * (((n + 1 : ℤ) : ℝ) * a)) * Real.cos (Ω * t)
          + Real.cos (k * (((n - 1 : ℤ) : ℝ) * a)) * Real.cos (Ω * t)
          - 2 * (Real.cos (k * (n * a)) * Real.cos (Ω * t))) / a ^ 2)
        = -(c ^ 2 * (2 * (1 - Real.cos (k * a)) / a ^ 2))
          * (Real.cos (k * (n * a)) * Real.cos (Ω * t)) := by
      rw [← add_mul, e1]
      field_simp
      ring
    rw [e2, ← hsq]
    ring

/-- IV.02.T06, map 13, the bound in time: a standing wave `cos (k x) cos (c k t)` started at rest and the
chain started from its samples at rest differ at the sites by at most `t c |k|³ a² / 24`. -/
theorem standing_wave_chain_bound (k a c t : ℝ) (ha : a ≠ 0) (hc : 0 ≤ c) (ht : 0 ≤ t) (n : ℤ) :
    |Real.cos (k * (n * a)) * Real.cos (c * k * t)
        - Real.cos (k * (n * a)) * Real.cos (chainFrequency k a c * t)|
      ≤ t * c * |k| ^ 3 * a ^ 2 / 24 := by
  have ha' : 0 < |a| := abs_pos.2 ha
  set y : ℝ := |k * a / 2| with hy
  have y0 : 0 ≤ y := abs_nonneg _
  have hs1 : |Real.sin (k * a / 2)| ≤ y := Real.abs_sin_le_abs
  have hs2 : y - y ^ 3 / 6 ≤ |Real.sin (k * a / 2)| := by
    have h1 := AbstractPhysics.Unification.DiscreteContinuousEquivalence.sin_cubic_lower y y0
    have h2 : |Real.sin y| = |Real.sin (k * a / 2)| := by
      rw [hy]
      rcases abs_cases (k * a / 2) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, Real.sin_neg, abs_neg]
    rw [← h2]
    exact h1.trans (le_abs_self _)
  have yk : y = |k| * |a| / 2 := by
    rw [hy, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have ck : c * |k| = 2 * c / |a| * y := by
    rw [yk]; field_simp
  have e1 : Real.cos (c * k * t) = Real.cos (c * |k| * t) := by
    rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, show c * -k * t = -(c * k * t) by ring, Real.cos_neg]
  have hd : |c * |k| * t - chainFrequency k a c * t| ≤ t * c * |k| ^ 3 * a ^ 2 / 24 := by
    unfold chainFrequency
    rw [ck, ← sub_mul, ← mul_sub]
    have hnn : 0 ≤ 2 * c / |a| * (y - |Real.sin (k * a / 2)|) * t :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) ht
    rw [abs_of_nonneg hnn]
    have hb : 2 * c / |a| * (y - |Real.sin (k * a / 2)|) ≤ 2 * c / |a| * (y ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hb' : 2 * c / |a| * (y ^ 3 / 6) = c * |k| ^ 3 * a ^ 2 / 24 := by
      rw [yk, ← sq_abs a]
      field_simp
      ring
    calc 2 * c / |a| * (y - |Real.sin (k * a / 2)|) * t ≤ 2 * c / |a| * (y ^ 3 / 6) * t :=
          mul_le_mul_of_nonneg_right hb ht
      _ = t * c * |k| ^ 3 * a ^ 2 / 24 := by rw [hb']; ring
  rw [← mul_sub, abs_mul, e1]
  calc |Real.cos (k * (n * a))| * |Real.cos (c * |k| * t) - Real.cos (chainFrequency k a c * t)|
      ≤ 1 * |c * |k| * t - chainFrequency k a c * t| :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _) zero_le_one
    _ ≤ t * c * |k| ^ 3 * a ^ 2 / 24 := by rw [one_mul]; exact hd

/-! ## The counted weights of a system with a finite reservoir (IV.04.T02) -/

/-- IV.04.T02, the step "count the ways to place `n - k` quanta on `M` units": the configurations of a
reservoir of `M` two-level units that hold `n - k` quanta are `M` choose `n - k` in number. -/
theorem reservoir_configurations_count (M n k : ℕ) :
    Fintype.card {s : Finset (Fin M) // s.card = n - k} = M.choose (n - k) := by
  simp

/-- IV.04.T02, the step "which is of order `1/M` at fixed filling": with `n = f M`, `0 < f < 1`, and
`k ≥ 0`, the gap `(k M + n) / ((M - n) (M - n + k + 1))` is at most `(k + f) / (1 - f)²` times `1 / M`. -/
theorem reservoir_gap_order (M f k : ℝ) (hM : 0 < M) (hf0 : 0 < f) (hf1 : f < 1) (hk : 0 ≤ k) :
    (k * M + f * M) / ((M - f * M) * (M - f * M + k + 1)) ≤ (k + f) / (1 - f) ^ 2 * (1 / M) := by
  have h1 : 0 < 1 - f := by linarith
  have hA : 0 < (1 - f) * M := mul_pos h1 hM
  have e1 : (k * M + f * M) / ((M - f * M) * (M - f * M + k + 1))
      = (k + f) / ((1 - f) * ((1 - f) * M + k + 1)) := by
    have : M - f * M = (1 - f) * M := by ring
    rw [this]
    have h2 : (1 - f) * M + k + 1 ≠ 0 := by positivity
    field_simp
  have e2 : (k + f) / (1 - f) ^ 2 * (1 / M) = (k + f) / ((1 - f) * ((1 - f) * M)) := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) h1.le)

/-! ## The eigenvalues of a state as classical weights (IV.09.T03 (7)) -/

section EigenvalueWeights

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- IV.09.T03 (7), the identity: in an eigenbasis of `ρ` with eigenvalues `p_i`, for `Q` self-adjoint,
`Tr (ρ Q²) - ∑ p_i Q_ii² = ∑ p_i ∑_{j ≠ i} |Q_ij|²`. -/
theorem eigenvalue_weights_identity (p : n → ℝ) (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    ((Matrix.diagonal fun i => (p i : ℂ)) * (Q * Q)).trace.re - ∑ i, p i * (Q i i).re ^ 2
      = ∑ i, p i * ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 := by
  have hji : ∀ i j, Q j i = star (Q i j) := by
    intro i j
    have := congrFun (congrFun hQ.eq j) i
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hd : ∀ i, ‖Q i i‖ ^ 2 = (Q i i).re ^ 2 := by
    intro i
    have h := hji i i
    have him : (Q i i).im = 0 := by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring
  have ht : ((Matrix.diagonal fun i => (p i : ℂ)) * (Q * Q)).trace.re
      = ∑ i, p i * ∑ j, ‖Q i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Complex.re_sum, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hji i j, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  rw [ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hd]
  ring

/-- IV.09.T03 (7), the case of equality: when all `p_i > 0`, the difference is zero exactly when `Q` is
diagonal in the eigenbasis of the state. -/
theorem eigenvalue_weights_zero_iff (p : n → ℝ) (hp : ∀ i, 0 < p i) (Q : Matrix n n ℂ) :
    ∑ i, p i * ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 = 0 ↔ ∀ i j, i ≠ j → Q i j = 0 := by
  have nn : ∀ i ∈ Finset.univ, 0 ≤ p i * ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 := fun i _ =>
    mul_nonneg (hp i).le (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro h i j hij
    have h1 := h i (Finset.mem_univ i)
    have h2 : ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 (hp i).ne'
      · exact h3
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h2
    have := h2 j (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact norm_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 this)
  · intro h i _
    have : ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [h i j (Ne.symm (Finset.mem_erase.1 hj).1), norm_zero]; ring
    rw [this, mul_zero]

/-- IV.09.T03 (7), the last clause: a `Q` that is diagonal in the eigenbasis of the state commutes with
the state, and when the eigenvalues `p_i` are distinct the two conditions are equivalent. -/
theorem diagonal_iff_commutes (p : n → ℝ) (Q : Matrix n n ℂ) :
    ((∀ i j, i ≠ j → Q i j = 0)
        → Q * (Matrix.diagonal fun i => (p i : ℂ)) = (Matrix.diagonal fun i => (p i : ℂ)) * Q)
      ∧ (Function.Injective p
        → Q * (Matrix.diagonal fun i => (p i : ℂ)) = (Matrix.diagonal fun i => (p i : ℂ)) * Q
        → ∀ i j, i ≠ j → Q i j = 0) := by
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij; ring
    · rw [h i j hij]; ring
  · intro hinj h i j hij
    have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have hne : (p j : ℂ) - (p i : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h' => hij (hinj (Complex.ofReal_injective h')).symm
    have h0 : ((p j : ℂ) - (p i : ℂ)) * Q i j = 0 := by linear_combination this
    exact (mul_eq_zero.1 h0).resolve_left hne

end EigenvalueWeights

/-! ## The entropic part of the mean force (IV.05.T02 and the text after it) -/

section EntropicPart

open AbstractPhysics.AbstractStructure.Statistics

/-- IV.05.T02, the step `∂_N U = ⟨ε⟩ - β N Var(ε)` of the proof, for finitely many levels: with the
place entering through the clock rate `N`, the mean energy `U = N ⟨ε⟩` has this rate in `N`. -/
theorem mean_energy_rate_in_background {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ)
    (β N : ℝ) :
    HasDerivAt (fun n => n * (levelMoment s ε 1 (β * n) / levelMoment s ε 0 (β * n)))
      (levelMoment s ε 1 (β * N) / levelMoment s ε 0 (β * N)
        - β * N * (levelMoment s ε 2 (β * N) / levelMoment s ε 0 (β * N)
          - (levelMoment s ε 1 (β * N) / levelMoment s ε 0 (β * N)) ^ 2)) N := by
  have h := (hasDerivAt_id' N).mul
    (AbstractPhysics.Unification.FurtherStatements.mean_energy_response s hs ε β N)
  convert h using 1
  ring

/-- The text after IV.05.T02: where `∇N ≠ 0`, the entropic part `-β N Var(ε) ∇N` equals the mean force
`-⟨ε⟩ ∇N` exactly when `⟨ε⟩ = β N Var(ε)`. -/
theorem entropic_part_whole_force_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.IsTorsionFree ℝ E] (β N var mean : ℝ) (g : E) (hg : g ≠ 0) :
    (-(β * N * var)) • g = (-mean) • g ↔ mean = β * N * var := by
  constructor
  · intro h
    have := smul_left_injective ℝ hg h
    linarith
  · intro h
    rw [h]

end EntropicPart

/-! ## Changes of scale: readings, one Gaussian parameter, a truncated flow, two spreads
(IV.07.T01, IV.07.C01, IV.07.C04, IV.07.T02) -/

section ScaleChanges

open AbstractPhysics.Unification.ScaleAndRenormalization
  AbstractPhysics.QuantumPhysics.QuantumFieldTheory

/-- IV.07.T01 (3), the first sentence: a reading `f` that depends only on the coarsest description has the
same weighted mean at the finer level `Ω` as at the level `X` with the aggregated weights. -/
theorem coarse_reading_mean {Ω X Z : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    (π₂ : Ω → X) (π₃ : X → Z) (p : Ω → ℝ) (f : Z → ℝ) :
    ∑ ω, p ω * f (π₃ (π₂ ω))
      = ∑ x, (∑ ω ∈ Finset.univ.filter (fun ω => π₂ ω = x), p ω) * f (π₃ x) := by
  rw [← Finset.sum_fiberwise Finset.univ π₂ (fun ω => p ω * f (π₃ (π₂ ω)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

/-- IV.07.T01 (3), the last sentence: the mean of a product of two readings over a cell is in general not
the product of their means; on a cell of two states of equal weight, the reading that is one on the first
state and nought on the second has mean `1/2` and its square has mean `1/2`, not `1/4`. -/
theorem transported_product_differs :
    ∃ p g h : Bool → ℝ, (∑ ω, p ω * (g ω * h ω)) / ∑ ω, p ω
      ≠ ((∑ ω, p ω * g ω) / ∑ ω, p ω) * ((∑ ω, p ω * h ω) / ∑ ω, p ω) := by
  refine ⟨fun _ => 1 / 2, fun b => if b then 1 else 0, fun b => if b then 1 else 0, ?_⟩
  norm_num

/-- IV.07.C01, the step "`Φ_s` solves `y' = 2 c y + 2 D`", for `c ≠ 0`. -/
theorem parameter_step_solves (c D y s : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun σ => parameterStep c D σ y) (2 * c * parameterStep c D s y + 2 * D) s := by
  unfold parameterStep
  have hlin : HasDerivAt (fun σ : ℝ => 2 * c * σ) (2 * c) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * c)
  have he := hlin.exp
  have h := (he.mul_const y).add ((he.sub_const 1).const_mul (D / c))
  convert h using 1
  field_simp
  ring

/-- IV.07.C01, the case `c = 0`: `Φ_s(y) = y + 2 D s` solves `y' = 2 D`, and is positive on the domain
`y > 0`, `D ≥ 0`, `s ≥ 0`. -/
theorem parameter_step_zero_drift_solves (D y s : ℝ) :
    HasDerivAt (fun σ => y + 2 * D * σ) (2 * 0 * (y + 2 * D * s) + 2 * D) s
      ∧ (0 < y → 0 ≤ D → 0 ≤ s → 0 < y + 2 * D * s) := by
  constructor
  · have h : HasDerivAt (fun σ : ℝ => y + 2 * D * σ) (2 * D * 1) s :=
      ((hasDerivAt_id' s).const_mul (2 * D)).const_add y
    have e : 2 * 0 * (y + 2 * D * s) + 2 * D = 2 * D * 1 := by ring
    rw [e]
    exact h
  · intro hy hD hs
    have : 0 ≤ 2 * D * s := by positivity
    linarith

/-- IV.07.C04, the composition of the maps themselves: on the domain `1 + c g² ln r₁ > 0`,
`1 + c g² ln (r₁ r₂) > 0`, the change over `r₁` followed by the change over `r₂` is the change over
`r₁ r₂`. -/
theorem truncated_flow_composes (g c r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : 0 < 1 + c * g ^ 2 * Real.log r₁) (h₂ : 0 < 1 + c * g ^ 2 * Real.log (r₁ * r₂)) :
    g / Real.sqrt (1 + c * g ^ 2 * Real.log r₁)
        / Real.sqrt (1 + c * (g / Real.sqrt (1 + c * g ^ 2 * Real.log r₁)) ^ 2 * Real.log r₂)
      = g / Real.sqrt (1 + c * g ^ 2 * Real.log (r₁ * r₂)) := by
  set A := 1 + c * g ^ 2 * Real.log r₁ with hA
  have hlog : Real.log (r₁ * r₂) = Real.log r₁ + Real.log r₂ := Real.log_mul hr₁.ne' hr₂.ne'
  have e : 1 + c * (g / Real.sqrt A) ^ 2 * Real.log r₂
      = (1 + c * g ^ 2 * Real.log (r₁ * r₂)) / A := by
    have hA' : 1 + c * g ^ 2 * (Real.log r₁ + Real.log r₂) = A + c * g ^ 2 * Real.log r₂ := by
      rw [hA]; ring
    have hA0 : A ≠ 0 := h₁.ne'
    rw [div_pow, Real.sq_sqrt h₁.le, hlog, hA']
    field_simp
  rw [e, Real.sqrt_div h₂.le]
  have hs : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 h₁).ne'
  have hB : Real.sqrt (1 + c * g ^ 2 * Real.log (r₁ * r₂)) ≠ 0 := (Real.sqrt_pos.2 h₂).ne'
  field_simp

/-- IV.07.T02 (3) for two independent spreads: where the factor `cos (d₁ θ) cos (d₂ θ)` has modulus below
one, no single real coupling gives the averaged phase at that `θ`. -/
theorem no_effective_coupling_two_spreads (g₀ d₁ d₂ θ : ℝ)
    (h : |Real.cos (d₁ * θ) * Real.cos (d₂ * θ)| < 1) :
    ¬ ∃ g' : ℝ, ph (g' * θ) = (Real.cos (d₁ * θ) : ℂ) * (Real.cos (d₂ * θ) : ℂ) * ph (g₀ * θ) := by
  rintro ⟨g', hg⟩
  have hn : ∀ x : ℝ, ‖ph x‖ = 1 := by
    intro x
    unfold ph
    rw [Complex.norm_exp]
    simp
  have := congrArg norm hg
  rw [norm_mul, norm_mul, hn, hn, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← abs_mul] at this
  linarith

end ScaleChanges

/-! ## Occupations and frequencies (IV.03.T05, IV.03.T07) -/

/-- IV.03.T05, the variance `n (1 - n)` of the first law: for the occupations `0` and `1` with weights
proportional to `1` and `e^{-x}`, the mean is `n_F = 1 / (e^x + 1)` and the variance is `n_F (1 - n_F)`. -/
theorem occupation_variance_first_law (x : ℝ) :
    0 * (1 / (1 + Real.exp (-x))) + 1 * (Real.exp (-x) / (1 + Real.exp (-x))) = 1 / (Real.exp x + 1)
      ∧ (0 - 1 / (Real.exp x + 1)) ^ 2 * (1 / (1 + Real.exp (-x)))
          + (1 - 1 / (Real.exp x + 1)) ^ 2 * (Real.exp (-x) / (1 + Real.exp (-x)))
        = 1 / (Real.exp x + 1) * (1 - 1 / (Real.exp x + 1)) := by
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- IV.03.T05, the variance `n (1 + n)` of the third law: for the occupations `m = 0, 1, 2, …` with the
normalized weights `(1 - e^{-x}) e^{-x m}`, `x > 0`, the weights sum to one, the mean is
`n_B = 1 / (e^x - 1)` and the variance is `n_B (1 + n_B)`. -/
theorem occupation_variance_third_law (x : ℝ) (hx : 0 < x) :
    HasSum (fun m : ℕ => (1 - Real.exp (-x)) * Real.exp (-x) ^ m) 1
      ∧ HasSum (fun m : ℕ => (m : ℝ) * ((1 - Real.exp (-x)) * Real.exp (-x) ^ m))
          (1 / (Real.exp x - 1))
      ∧ HasSum (fun m : ℕ => ((m : ℝ) - 1 / (Real.exp x - 1)) ^ 2
            * ((1 - Real.exp (-x)) * Real.exp (-x) ^ m))
          (1 / (Real.exp x - 1) * (1 + 1 / (Real.exp x - 1))) := by
  set y := Real.exp (-x) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y < 1 := by
    rw [hy, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hy1 : (1 - y) ≠ 0 := by linarith
  have ex : Real.exp x = 1 / y := by rw [hy, Real.exp_neg]; simp
  have hn : 1 / (Real.exp x - 1) = y / (1 - y) := by
    rw [ex]; field_simp
  rw [hn]
  have hnorm : ‖y‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos y0]; exact y1
  have g0 := hasSum_geometric_of_lt_one y0.le y1
  have g1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have g2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm
  have gsq : HasSum (fun m : ℕ => (m : ℝ) ^ 2 * y ^ m)
      (2 * (1 / (1 - y) ^ (2 + 1)) - 3 * (y / (1 - y) ^ 2 + (1 - y)⁻¹) + (1 - y)⁻¹) := by
    have h := ((g2.mul_left 2).sub ((g1.add g0).mul_left 3)).add g0
    convert h using 1
    funext m
    rw [Nat.cast_choose_two]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h := g0.mul_left (1 - y)
    convert h using 1
    field_simp
  · have h := g1.mul_left (1 - y)
    convert h using 1
    · funext m; ring
    · field_simp
  · have h := ((gsq.sub (g1.mul_left (2 * (y / (1 - y))))).add
      (g0.mul_left ((y / (1 - y)) ^ 2))).mul_left (1 - y)
    convert h using 1
    · funext m; ring
    · field_simp
      ring

/-- IV.03.T07 (i), the last clause: with `N₁ ω₁ = N₂ ω₂`, the product of the local time `N dt` and the
local frequency is the same at both places. -/
theorem local_time_frequency_product (N₁ N₂ ω₁ ω₂ dt : ℝ) (h : N₁ * ω₁ = N₂ * ω₂) :
    (N₁ * dt) * ω₁ = (N₂ * dt) * ω₂ := by
  linear_combination dt * h

/-! ## Discrete and continuous descriptions (IV.08.X01, IV.08.X03, IV.08.T01, IV.08.T06) -/

section DiscreteContinuous

open Filter Topology

/-- IV.08.X01, the example of the strings: for every string and every finite list of places tested, a
string that is eventually zero gives the same records; and not every string is eventually zero. -/
theorem finite_tests_do_not_separate :
    (∀ (ω : ℕ → Bool) (T : Finset ℕ),
        ∃ η : ℕ → Bool, (∃ N, ∀ n ≥ N, η n = false) ∧ ∀ n ∈ T, η n = ω n)
      ∧ ∃ ω : ℕ → Bool, ¬ ∃ N, ∀ n ≥ N, ω n = false := by
  classical
  constructor
  · intro ω T
    refine ⟨fun n => if n ∈ T then ω n else false, ⟨T.sup id + 1, fun n hn => ?_⟩, fun n hn => ?_⟩
    · have hnot : n ∉ T := by
        intro hmem
        have : n ≤ T.sup id := Finset.le_sup (f := id) hmem
        omega
      simp [hnot]
    · simp [hn]
  · refine ⟨fun _ => true, ?_⟩
    rintro ⟨N, hN⟩
    have := hN N le_rfl
    simp at this

/-- IV.08.X03, the step "no bound `|F(s)| ≤ C |s|` holds": for the additive reading
`F (i ln 2 + j ln 3) = i` there is no constant `C` with `|i| ≤ C |i ln 2 + j ln 3|` for all whole `i`,
`j`. -/
theorem dense_reading_no_bound :
    ¬ ∃ C : ℝ, ∀ i j : ℤ, |(i : ℝ)| ≤ C * |i * Real.log 2 + j * Real.log 3| := by
  rintro ⟨C, h⟩
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hε : 0 < min (Real.log 3) (1 / (|C| + 1)) := lt_min hl3 (by positivity)
  obtain ⟨s, hs, hs0, hsε⟩ :=
    AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense.exists_between hε
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 hs
  simp only [zsmul_eq_mul] at hij
  have hs3 : s < Real.log 3 := lt_of_lt_of_le hsε (min_le_left _ _)
  have hsC : s < 1 / (|C| + 1) := lt_of_lt_of_le hsε (min_le_right _ _)
  have hi : i ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hij
    have hjpos : 0 < (j : ℝ) := by
      by_contra hneg
      push Not at hneg
      have : (j : ℝ) * Real.log 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hl3.le
      linarith
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Int.cast_pos.1 hjpos
    nlinarith
  have hi1 : (1 : ℝ) ≤ |(i : ℝ)| := by
    have : (1 : ℤ) ≤ |i| := Int.one_le_abs hi
    exact_mod_cast this
  have hb := h i j
  rw [hij, abs_of_pos hs0] at hb
  have hC : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs0.le
  have hlt : |C| * s < 1 := by
    have h1 : |C| * s ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hsC.le (abs_nonneg C)
    have h2 : |C| * (1 / (|C| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  linarith

/-- IV.08.T01, the density of the sample scales: the scales `2^i 3^j` with whole `i`, `j` are dense in the
positive scales. -/
theorem sample_scales_dense :
    Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ i j : ℤ, x = (2 : ℝ) ^ i * (3 : ℝ) ^ j} := by
  intro x hx
  have hx' : 0 < x := hx
  have hmem : Real.log x ∈ closure
      ((AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : AddSubgroup ℝ) : Set ℝ) :=
    AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense (Real.log x)
  have h1 : Real.exp (Real.log x) ∈ Real.exp ''
      closure ((AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : AddSubgroup ℝ) : Set ℝ) :=
    Set.mem_image_of_mem _ hmem
  rw [Real.exp_log hx'] at h1
  refine closure_mono ?_ (image_closure_subset_closure_image Real.continuous_exp h1)
  rintro y ⟨u, hu, rfl⟩
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 hu
  simp only [zsmul_eq_mul] at hij
  refine ⟨i, j, ?_⟩
  rw [← hij, Real.exp_add, mul_comm (i : ℝ), mul_comm (j : ℝ), Real.exp_mul, Real.exp_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.rpow_intCast, Real.rpow_intCast]

/-- IV.08.T01 (1), uniqueness among continuous maps: two maps that are continuous on the positive scales
and agree on a dense set of sample scales agree on all positive scales. -/
theorem continuous_extension_unique {M : Type*} [TopologicalSpace M] [T2Space M] (F G : ℝ → M)
    (S : Set ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hG : ContinuousOn G (Set.Ioi 0))
    (hS : S ⊆ Set.Ioi 0) (hdense : Set.Ioi (0 : ℝ) ⊆ closure S) (hFG : Set.EqOn F G S) :
    Set.EqOn F G (Set.Ioi 0) :=
  hFG.of_subset_closure hF hG hS hdense

/-- IV.08.T01 (4), the propagation of an error: if the response, Lipschitz with constant `h` on the
positive scales, is known at a scale `a` to within `ε`, then at a scale `b` it is known to within
`ε + |b - a| h`. -/
theorem error_propagation {M : Type*} [PseudoMetricSpace M] (L : ℝ → M) (h : NNReal)
    (hL : LipschitzOnWith h L (Set.Ioi 0)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (est : M) (ε : ℝ)
    (he : dist est (L a) ≤ ε) : dist est (L b) ≤ ε + |b - a| * h := by
  have h1 : dist (L a) (L b) ≤ h * dist a b := hL.dist_le_mul a ha b hb
  have h2 := dist_triangle est (L a) (L b)
  rw [Real.dist_eq, abs_sub_comm] at h1
  linarith

/-- IV.08.T01 (4), the second clause: for a set of samples of mesh `δ`, each known to within `ε`, the
response at any positive scale is known, from a sample within the mesh, to within `ε + δ h`. -/
theorem error_at_mesh {M : Type*} [PseudoMetricSpace M] (L : ℝ → M) (h : NNReal)
    (hL : LipschitzOnWith h L (Set.Ioi 0)) (S : Set ℝ) (hS : S ⊆ Set.Ioi 0) (est : ℝ → M) (ε δ : ℝ)
    (hest : ∀ a ∈ S, dist (est a) (L a) ≤ ε) (b : ℝ) (hb : 0 < b)
    (hmesh : ∃ a ∈ S, |b - a| ≤ δ) : ∃ a ∈ S, dist (est a) (L b) ≤ ε + δ * h := by
  obtain ⟨a, haS, hab⟩ := hmesh
  refine ⟨a, haS, ?_⟩
  have h1 := error_propagation L h hL a b (hS haS) hb (est a) ε (hest a haS)
  have h2 : |b - a| * (h : ℝ) ≤ δ * h := mul_le_mul_of_nonneg_right hab h.coe_nonneg
  linarith

/-- IV.08.T06 with multiplicities, the identity: for ranks `d_k` with sum `d ≠ 0` and the mean weight
`k̄ = (1/d) ∑ d_k k`, `(1/d) ∑ d_k k² - k̄² = (1/d) ∑ d_k (k - k̄)²`. -/
theorem weighted_variance_identity {ι : Type*} (s : Finset ι) (d k : ι → ℝ) (hd : ∑ i ∈ s, d i ≠ 0) :
    (∑ i ∈ s, d i * k i ^ 2) / (∑ i ∈ s, d i) - ((∑ i ∈ s, d i * k i) / (∑ i ∈ s, d i)) ^ 2
      = (∑ i ∈ s, d i * (k i - (∑ i ∈ s, d i * k i) / (∑ i ∈ s, d i)) ^ 2) / (∑ i ∈ s, d i) := by
  set m := (∑ i ∈ s, d i * k i) / (∑ i ∈ s, d i) with hm
  have e : ∑ i ∈ s, d i * (k i - m) ^ 2
      = ∑ i ∈ s, d i * k i ^ 2 - 2 * m * ∑ i ∈ s, d i * k i + m ^ 2 * ∑ i ∈ s, d i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmk : ∑ i ∈ s, d i * k i = m * ∑ i ∈ s, d i := by
    rw [hm]; field_simp
  rw [e, hmk]
  field_simp
  ring

/-- IV.08.T06 with multiplicities, the case of equality: for positive ranks, the variance of the weights
is not negative, and it is zero exactly when all occupied weights are equal. -/
theorem weighted_variance_zero_iff {ι : Type*} (s : Finset ι) (d k : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i)
    (m : ℝ) (hm : m = (∑ i ∈ s, d i * k i) / (∑ i ∈ s, d i)) :
    0 ≤ ∑ i ∈ s, d i * (k i - m) ^ 2
      ∧ (∑ i ∈ s, d i * (k i - m) ^ 2 = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, k i = k j) := by
  have nn : ∀ i ∈ s, 0 ≤ d i * (k i - m) ^ 2 := fun i hi => mul_nonneg (hd i hi).le (sq_nonneg _)
  refine ⟨Finset.sum_nonneg nn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro h i hi j hj
    have hi0 : k i - m = 0 := by
      rcases mul_eq_zero.1 (h i hi) with h1 | h1
      · exact absurd h1 (hd i hi).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    have hj0 : k j - m = 0 := by
      rcases mul_eq_zero.1 (h j hj) with h1 | h1
      · exact absurd h1 (hd j hj).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    linarith
  · intro h i hi
    have hsum : 0 < ∑ j ∈ s, d j := Finset.sum_pos hd ⟨i, hi⟩
    have hmi : m = k i := by
      rw [hm]
      have : ∑ j ∈ s, d j * k j = k i * ∑ j ∈ s, d j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [h j hj i hi]; ring
      rw [this]
      field_simp
    rw [hmi]
    ring

/-- IV.08.T06, the limit that gives the geometric reading: with `D(δ)² = ∑ d_k (e^{kδ} - 1)²`,
`D(δ)² / δ²` tends to `∑ d_k k²` as `δ → 0`. -/
theorem geometric_reading_limit {ι : Type*} (s : Finset ι) (d k : ι → ℝ) :
    Tendsto (fun δ : ℝ => (∑ i ∈ s, d i * (Real.exp (k i * δ) - 1) ^ 2) / δ ^ 2) (𝓝[≠] 0)
      (𝓝 (∑ i ∈ s, d i * k i ^ 2)) := by
  have hterm : ∀ i ∈ s, Tendsto (fun δ : ℝ => d i * (δ⁻¹ * (Real.exp (k i * δ) - 1)) ^ 2) (𝓝[≠] 0)
      (𝓝 (d i * k i ^ 2)) := by
    intro i _
    have h := (AbstractPhysics.AbstractStructure.DiscreteAndContinuous.geometric_reading_rate
      (k i)).tendsto_slope_zero
    simp only [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
    exact (h.pow 2).const_mul (d i)
  have hsum := tendsto_finsetSum s hterm
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := hδ
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- IV.08.T06, the limit that gives the arithmetic reading, with multiplicities: for positive ranks `d_k`
and `c = ln p`, the loss `L_p(λ) = ln d - ln ∑ d_k p^{-λ (N + k)}` has at `λ = 0` the rate
`c ∑ d_k (N + k) / d`, so that `L_p'(0) / ln p - N` is the mean weight `(1/d) ∑ d_k k`. -/
theorem arithmetic_reading_rate {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (d k : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (N c : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun lam : ℝ => Real.log (∑ i ∈ s, d i)
        - Real.log (∑ i ∈ s, d i * Real.exp (-(lam * (N + k i) * c))))
      ((∑ i ∈ s, d i * ((N + k i) * c)) / (∑ i ∈ s, d i)) 0
    ∧ (∑ i ∈ s, d i * ((N + k i) * c)) / (∑ i ∈ s, d i) / c - N
      = (∑ i ∈ s, d i * k i) / (∑ i ∈ s, d i) := by
  have hsum : 0 < ∑ i ∈ s, d i := Finset.sum_pos hd hs
  constructor
  · have hterm : ∀ i ∈ s, HasDerivAt (fun lam : ℝ => d i * Real.exp (-(lam * (N + k i) * c)))
        (d i * (Real.exp (-((0 : ℝ) * (N + k i) * c)) * (-((N + k i) * c)))) 0 := by
      intro i _
      have hlin : HasDerivAt (fun lam : ℝ => -(lam * (N + k i) * c)) (-((N + k i) * c)) 0 := by
        have h := (hasDerivAt_id' (0 : ℝ)).const_mul (-((N + k i) * c))
        have e : (fun lam : ℝ => -(lam * (N + k i) * c)) = fun lam => -((N + k i) * c) * lam := by
          funext lam; ring
        rw [e]
        simpa using h
      exact (hlin.exp).const_mul (d i)
    have hS := HasDerivAt.fun_sum hterm
    have h0 : ∑ i ∈ s, d i * Real.exp (-((0 : ℝ) * (N + k i) * c)) = ∑ i ∈ s, d i := by
      simp
    have hlog := hS.log (by rw [h0]; exact hsum.ne')
    have h := hlog.const_sub (Real.log (∑ i ∈ s, d i))
    convert h using 1
    rw [h0]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · have e : ∑ i ∈ s, d i * ((N + k i) * c) = c * (N * ∑ i ∈ s, d i + ∑ i ∈ s, d i * k i) := by
      have ht : ∀ i ∈ s, d i * ((N + k i) * c) = c * N * d i + c * (d i * k i) := fun i _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [e]
    field_simp
    ring

/-- IV.08.T06, the example `diag (r, 1, r⁻¹)`: the weights `1, 0, -1`, each of rank one, have mean zero
and variance `2/3`. -/
theorem three_weights_example :
    ((1 : ℝ) + 0 + (-1)) / 3 = 0
      ∧ (((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (-1 - 0) ^ 2) / 3 = 2 / 3 := by
  norm_num

end DiscreteContinuous

/-! ## Gravitation: geometry and statistics (IV.05.X01, IV.05.X02) -/

/-- IV.05.X01, the step "multiplying the count and the gradient of the entropy by one factor leaves the
force unchanged": with the temperature `2 M c² / (n k_B)` of equipartition over a count `n`, the product
with the gradient of the entropy is the same for `(n, S')` and for `(λ n, λ S')`, `λ ≠ 0`. -/
theorem entropy_count_common_factor (M c kB count dS lam : ℝ) (hlam : lam ≠ 0) :
    2 * M * c ^ 2 / (lam * count * kB) * (lam * dS) = 2 * M * c ^ 2 / (count * kB) * dS := by
  by_cases hc : count * kB = 0
  · have : lam * count * kB = 0 := by rw [mul_assoc, hc, mul_zero]
    rw [this, hc]; simp
  · have h1 : count ≠ 0 := left_ne_zero_of_mul hc
    have h2 : kB ≠ 0 := right_ne_zero_of_mul hc
    field_simp

/-- IV.05.X02, the asymptotic amount: for `K ≠ 0` and `K² < r⁴`, the rule `K / r²` is below the exact
exterior gradient `K / √(r⁴ - K²)` by a relative amount between `K² / (2 r⁴)` and
`K² / (2 r⁴) + K⁴ / (2 r⁸)`. -/
theorem kernel_shortfall_asymptotic (K r : ℝ) (hK : K ≠ 0) (h : K ^ 2 < r ^ 4) :
    K ^ 2 / (2 * r ^ 4) ≤ 1 - K / r ^ 2 / (K / Real.sqrt (r ^ 4 - K ^ 2))
      ∧ 1 - K / r ^ 2 / (K / Real.sqrt (r ^ 4 - K ^ 2)) ≤ K ^ 2 / (2 * r ^ 4) + K ^ 4 / (2 * r ^ 8) := by
  have hd : 0 < r ^ 4 - K ^ 2 := sub_pos.mpr h
  have hs : 0 < Real.sqrt (r ^ 4 - K ^ 2) := Real.sqrt_pos.mpr hd
  have hr4 : 0 < r ^ 4 := lt_of_le_of_lt (sq_nonneg K) h
  have hr : r ≠ 0 := fun e => by rw [e] at hr4; simp at hr4
  have hr2 : 0 < r ^ 2 := by positivity
  set w : ℝ := Real.sqrt (r ^ 4 - K ^ 2) / r ^ 2 with hw
  have e : K / r ^ 2 / (K / Real.sqrt (r ^ 4 - K ^ 2)) = w := by
    rw [hw]; field_simp
  have hw0 : 0 ≤ w := by positivity
  have hw2 : w ^ 2 = 1 - K ^ 2 / r ^ 4 := by
    rw [hw, div_pow, Real.sq_sqrt hd.le]
    field_simp
  have hw1 : w ≤ 1 := by
    have : w ^ 2 ≤ 1 := by
      rw [hw2]
      have : 0 ≤ K ^ 2 / r ^ 4 := by positivity
      linarith
    nlinarith
  have hu : K ^ 2 / r ^ 4 = 1 - w ^ 2 := by rw [hw2]; ring
  have e1 : K ^ 2 / (2 * r ^ 4) = (1 - w ^ 2) / 2 := by rw [← hu]; ring
  have e2 : K ^ 4 / (2 * r ^ 8) = (1 - w ^ 2) ^ 2 / 2 := by rw [← hu]; ring
  rw [e, e1, e2]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (1 - w)) hw0) (by linarith : (0 : ℝ) ≤ 2 + w)]

/-! ## Weights and response: different sets of occupied weights (IV.08.C01) -/

section OccupiedWeights

open AbstractPhysics.AbstractStructure.Action

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- IV.08.C01, the step "two responses with different sets of occupied weights differ": if two scale
actions `∑_{k ∈ s} r^k P_k` and `∑_{k ∈ s'} r^k P'_k`, all of whose listed coefficients are not nought,
agree on an infinite set of non-zero ratios, then the sets of weights are the same and so are the
coefficients. -/
theorem occupied_weights_determined (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s s' : Finset ℤ) (P P' : ℤ → Matrix n n K) (hP : ∀ k ∈ s, P k ≠ 0) (hP' : ∀ k ∈ s', P' k ≠ 0)
    (h : ∀ r ∈ S, scaleFamily s P r = scaleFamily s' P' r) : s = s' ∧ ∀ k ∈ s, P k = P' k := by
  classical
  have ext1 : ∀ (t : Finset ℤ) (R : ℤ → Matrix n n K) (r : K),
      scaleFamily (s ∪ s') (fun k => if k ∈ t then R k else 0) r
        = ∑ k ∈ s ∪ s', if k ∈ t then r ^ k • R k else 0 := by
    intro t R r
    unfold scaleFamily
    exact Finset.sum_congr rfl fun k _ => by rw [smul_ite, smul_zero]
  have ext2 : ∀ (t : Finset ℤ) (R : ℤ → Matrix n n K) (r : K), t ⊆ s ∪ s' →
      scaleFamily (s ∪ s') (fun k => if k ∈ t then R k else 0) r = scaleFamily t R r := by
    intro t R r ht
    rw [ext1, ← Finset.sum_filter]
    unfold scaleFamily
    congr 1
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun hk => hk.2, fun hk => ⟨ht hk, hk⟩⟩
  have key := scaleFamily_coefficients_unique_on S hS hS0 (s ∪ s')
    (fun k => if k ∈ s then P k else 0) (fun k => if k ∈ s' then P' k else 0) (fun r hr => by
      rw [ext2 s P r Finset.subset_union_left, ext2 s' P' r Finset.subset_union_right]
      exact h r hr)
  have hss : s = s' := by
    ext k
    constructor
    · intro hk
      by_contra hk'
      have := key k (Finset.mem_union_left _ hk)
      simp only [hk, hk', ite_true, ite_false] at this
      exact hP k hk this
    · intro hk
      by_contra hk'
      have := key k (Finset.mem_union_right _ hk)
      simp only [hk, hk', ite_true, ite_false] at this
      exact hP' k hk this.symm
  refine ⟨hss, fun k hk => ?_⟩
  have := key k (Finset.mem_union_left _ hk)
  have hk' : k ∈ s' := hss ▸ hk
  simpa only [hk, hk', ite_true] using this

end OccupiedWeights

/-! ## A state of a field mode and a classical amplitude (IV.09.T02) -/

section FieldMode

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- IV.09.T02, the energy of the example: with the energy `c a† a` of the mode, a unit state of exactly
`n` quanta has the energy `c n` above the state without quanta. -/
theorem number_state_energy (a ad : V →ₗ[ℂ] V) (ψ ψ₀ : V) (hψ : ‖ψ‖ = 1) (n c : ℝ)
    (h1 : (ad * a) ψ = (n : ℂ) • ψ) (h0 : a ψ₀ = 0) :
    inner ℂ ψ (((c : ℂ) • (ad * a)) ψ) - inner ℂ ψ₀ (((c : ℂ) • (ad * a)) ψ₀) = (c : ℂ) * n := by
  have e0 : (ad * a) ψ₀ = 0 := by
    show ad (a ψ₀) = 0
    rw [h0, map_zero]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h1, e0, smul_zero, inner_zero_right, sub_zero,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- IV.09.T02, the closing sentence, for the example: a unit state of exactly `n ≠ 0` quanta has, for
`c ≠ 0`, an energy `c ⟨a† a⟩` that differs from the classical energy `c |⟨a⟩|²` of its mean amplitude. -/
theorem number_state_energy_not_classical (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hN : ∀ x y, inner ℂ ((ad * a) x) y = inner ℂ x ((ad * a) y)) (ψ : V) (hψ : ‖ψ‖ = 1) (n c : ℝ)
    (hn : n ≠ 0) (hc : c ≠ 0) (h1 : (ad * a) ψ = (n : ℂ) • ψ) :
    inner ℂ ψ (((c : ℂ) • (ad * a)) ψ) ≠ (c : ℂ) * ((‖inner ℂ ψ (a ψ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [AbstractPhysics.Unification.FurtherStatements.number_state_mean_amplitude_zero a ad h hN ψ n h1,
    LinearMap.smul_apply, h1, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp [hn, hc]

end FieldMode

/-! ## Time averages on a cycle (IV.04.T04) -/

section CycleAverage

/-- A sum of `m p + r` successive values of a sequence of period `p` is `m` times the sum over a period
plus the sum of the first `r` values. -/
theorem periodic_sum_split (h : ℕ → ℝ) (p : ℕ) (hper : ∀ i, h (i + p) = h i) (m r : ℕ) :
    ∑ i ∈ Finset.range (m * p + r), h i
      = m * ∑ i ∈ Finset.range p, h i + ∑ i ∈ Finset.range r, h i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (m + 1) * p + r = p + (m * p + r) := by ring
    rw [e, Finset.sum_range_add]
    have : ∑ i ∈ Finset.range (m * p + r), h (p + i) = ∑ i ∈ Finset.range (m * p + r), h i :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm, hper]
    rw [this, ih]
    push_cast
    ring

/-- IV.04.T04, a general map and the bound over `N` steps: if the start `x` returns after `p > 0` steps
of the map `f`, and `|g| ≤ B` along the cycle, the average of the reading `g` over `N > 0` steps from `x`
is within `p B / (2 N)` of its mean over the cycle. -/
theorem cycle_average_bound {α : Type*} (f : α → α) (x : α) (p : ℕ) (hp : 0 < p)
    (hper : f^[p] x = x) (g : α → ℝ) (B : ℝ) (hB : ∀ i, |g (f^[i] x)| ≤ B) (N : ℕ) (hN : 0 < N) :
    |(∑ i ∈ Finset.range N, g (f^[i] x)) / N - (∑ i ∈ Finset.range p, g (f^[i] x)) / p|
      ≤ p * B / (2 * N) := by
  set h : ℕ → ℝ := fun i => g (f^[i] x) with hh
  have hperh : ∀ i, h (i + p) = h i := by
    intro i
    show g (f^[i + p] x) = g (f^[i] x)
    rw [Function.iterate_add_apply, hper]
  set m := N / p
  set r := N % p
  have hNr : N = m * p + r := by
    have := Nat.div_add_mod N p
    rw [mul_comm] at this
    exact this.symm
  have hr : r < p := Nat.mod_lt N hp
  have hsplit := periodic_sum_split h p hperh m r
  rw [← hNr] at hsplit
  set S := ∑ i ∈ Finset.range p, h i with hS
  set R := ∑ i ∈ Finset.range r, h i with hR
  have hRb : |R| ≤ r * B := by
    calc |R| ≤ ∑ i ∈ Finset.range r, |h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range r, B := Finset.sum_le_sum fun i _ => hB i
      _ = r * B := by simp
  have hSR : S - R = ∑ i ∈ Finset.range (p - r), h (r + i) := by
    have e : p = r + (p - r) := by omega
    rw [hS, hR]
    conv_lhs => rw [e, Finset.sum_range_add]
    ring
  have hR'b : |S - R| ≤ ((p : ℝ) - r) * B := by
    rw [hSR]
    calc |∑ i ∈ Finset.range (p - r), h (r + i)| ≤ ∑ i ∈ Finset.range (p - r), |h (r + i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (p - r), B := Finset.sum_le_sum fun i _ => hB (r + i)
      _ = ((p : ℝ) - r) * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [Nat.cast_sub hr.le]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast hr.le
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hNc : (N : ℝ) = m * p + r := by exact_mod_cast hNr
  have key : (∑ i ∈ Finset.range N, h i) / N - S / p = ((p - r) * R - r * (S - R)) / (N * p) := by
    rw [hsplit]
    field_simp
    rw [hNc]
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hN' hp'), div_le_div_iff₀ (mul_pos hN' hp') (by positivity)]
  have h1 : |((p : ℝ) - r) * R - r * (S - R)| ≤ (p - r) * (r * B) + r * ((p - r) * B) := by
    calc |((p : ℝ) - r) * R - r * (S - R)| ≤ |((p : ℝ) - r) * R| + |r * (S - R)| := abs_sub _ _
      _ = (p - r) * |R| + r * |S - R| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - r), abs_of_nonneg hr0]
      _ ≤ (p - r) * (r * B) + r * ((p - r) * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hRb (by linarith))
            (mul_le_mul_of_nonneg_left hR'b hr0)
  have h2 : ((p : ℝ) - r) * (r * B) + r * ((p - r) * B) ≤ p ^ 2 * B / 2 := by
    have : 4 * ((p : ℝ) - r) * r ≤ p ^ 2 := by nlinarith [sq_nonneg ((p : ℝ) - 2 * r)]
    nlinarith
  calc |((p : ℝ) - r) * R - r * (S - R)| * (2 * N) ≤ p ^ 2 * B / 2 * (2 * N) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = p * B * (N * p) := by ring

end CycleAverage

/-- IV.04.T04, "from any start": the sum of a sequence of period `p` over a window of `p` successive
values does not depend on where the window starts. -/
theorem periodic_window_sum (h : ℕ → ℝ) (p : ℕ) (hper : ∀ i, h (i + p) = h i) (j : ℕ) :
    ∑ i ∈ Finset.range p, h (i + j) = ∑ i ∈ Finset.range p, h i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ (fun i => h (i + j)) p
    have h2 := Finset.sum_range_succ' (fun i => h (i + j)) p
    have e : ∑ i ∈ Finset.range p, h (i + (j + 1)) = ∑ i ∈ Finset.range p, h (i + 1 + j) :=
      Finset.sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 j]
    have e2 : h (p + j) = h (0 + j) := by rw [add_comm p j, hper, zero_add]
    rw [e]
    linarith

/-- IV.04.T04, the first sentence for a general map: if the start `x` returns after `p` steps of the map
`f`, the sum of a reading over `p` steps is the same from every point `f^[j] x` of the cycle of `x`. -/
theorem cycle_sum_any_start {α : Type*} (f : α → α) (x : α) (p : ℕ) (hper : f^[p] x = x)
    (g : α → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range p, g (f^[i] (f^[j] x)) = ∑ i ∈ Finset.range p, g (f^[i] x) := by
  have h := periodic_window_sum (fun i => g (f^[i] x)) p
    (fun i => by rw [Function.iterate_add_apply, hper]) j
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [← Function.iterate_add_apply]

/-! ## Further steps: entropies of the occupation laws, the free zero, the continuation of the chain
(IV.03.T05, IV.01.T03, IV.07.C03) -/

/-- IV.03.T05, the step "each differing from the middle form by `n² / 2` to leading order": for
`0 < n < 1` the middle entropy exceeds the first by `n² / 2` up to `3 n³ / 2`, and the third exceeds the
middle one by `n² / 2` up to `n³ / 2 + (1 + n) n³ / (1 - n)`. -/
theorem entropy_differences_leading_order (n : ℝ) (h0 : 0 < n) (h1 : n < 1) :
    |(n - n * Real.log n) - (-n * Real.log n - (1 - n) * Real.log (1 - n)) - n ^ 2 / 2|
        ≤ 3 * n ^ 3 / 2
      ∧ |((1 + n) * Real.log (1 + n) - n * Real.log n) - (n - n * Real.log n) - n ^ 2 / 2|
        ≤ n ^ 3 / 2 + (1 + n) * n ^ 3 / (1 - n) := by
  have hpos : 0 < 1 - n := by linarith
  have habs : |n| = n := abs_of_pos h0
  have a1 := Real.abs_log_sub_add_sum_range_le (x := n) (by rw [habs]; exact h1) 2
  have a2 := Real.abs_log_sub_add_sum_range_le (x := -n) (by rw [abs_neg, habs]; exact h1) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    pow_one, div_one, habs, abs_neg, sub_neg_eq_add] at a1 a2
  norm_num at a1 a2
  have b1 : (1 - n) * |n + n ^ 2 / 2 + Real.log (1 - n)| ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_left a1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have b2 : (1 + n) * |-n + n ^ 2 / 2 + Real.log (1 + n)| ≤ (1 + n) * n ^ 3 / (1 - n) := by
    have := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 + n)
    rwa [← mul_div_assoc] at this
  constructor
  · have e : (n - n * Real.log n) - (-n * Real.log n - (1 - n) * Real.log (1 - n)) - n ^ 2 / 2
        = n ^ 3 / 2 + (1 - n) * (n + n ^ 2 / 2 + Real.log (1 - n)) := by ring
    rw [e]
    calc |n ^ 3 / 2 + (1 - n) * (n + n ^ 2 / 2 + Real.log (1 - n))|
        ≤ |n ^ 3 / 2| + |(1 - n) * (n + n ^ 2 / 2 + Real.log (1 - n))| := abs_add_le _ _
      _ = n ^ 3 / 2 + (1 - n) * |n + n ^ 2 / 2 + Real.log (1 - n)| := by
          rw [abs_mul, abs_of_pos hpos, abs_of_nonneg (by positivity)]
      _ ≤ 3 * n ^ 3 / 2 := by linarith
  · have e : ((1 + n) * Real.log (1 + n) - n * Real.log n) - (n - n * Real.log n) - n ^ 2 / 2
        = -(n ^ 3 / 2) + (1 + n) * (-n + n ^ 2 / 2 + Real.log (1 + n)) := by ring
    rw [e]
    calc |-(n ^ 3 / 2) + (1 + n) * (-n + n ^ 2 / 2 + Real.log (1 + n))|
        ≤ |-(n ^ 3 / 2)| + |(1 + n) * (-n + n ^ 2 / 2 + Real.log (1 + n))| := abs_add_le _ _
      _ = n ^ 3 / 2 + (1 + n) * |-n + n ^ 2 / 2 + Real.log (1 + n)| := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + n), abs_neg,
            abs_of_nonneg (by positivity)]
      _ ≤ n ^ 3 / 2 + (1 + n) * n ^ 3 / (1 - n) := by linarith

/-- IV.01.T03, on each level: adding a constant `C` to the energy multiplies the factor `e^{-i t E / a}`
of every level by the one phase `e^{-i t C / a}`, and the reading of second order `-E² / a²` is the same
for `E` and `-E`. -/
theorem shift_is_phase_and_second_order_even (t E C a : ℝ) :
    Complex.exp (-(Complex.I * (t * (E + C) / a)))
        = Complex.exp (-(Complex.I * (t * C / a))) * Complex.exp (-(Complex.I * (t * E / a)))
      ∧ -(E ^ 2 / a ^ 2) = -((-E) ^ 2 / a ^ 2) := by
  constructor
  · rw [← Complex.exp_add]
    congr 1
    ring
  · ring

/-- IV.07.C03, the uniqueness of the continuation: a family of changes `Φ_l` of `t` in `(0, 1)`, for
every positive factor `l`, that is the power `t^n` at whole factors, composes, and is continuous in the
factor, is `Φ_l(t) = t^l`. -/
theorem chain_continuation_unique (Φ : ℝ → ℝ → ℝ)
    (hmap : ∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ l t ∈ Set.Ioo (0 : ℝ) 1)
    (hwhole : ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ n t = t ^ n)
    (hcomp : ∀ l : ℝ, 0 < l → ∀ m : ℝ, 0 < m → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ l (Φ m t) = Φ (l * m) t)
    (hcont : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun l => Φ l t) (Set.Ioi 0)) :
    ∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ l t = t ^ l := by
  have hinv : ∀ q : ℕ, 0 < q → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ ((q : ℝ)⁻¹) t = t ^ ((q : ℝ)⁻¹) := by
    intro q hq t ht
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hu := hmap ((q : ℝ)⁻¹) (inv_pos.2 hq') t ht
    have h1 : Φ q (Φ ((q : ℝ)⁻¹) t) = t := by
      rw [hcomp q hq' _ (inv_pos.2 hq') t ht, mul_inv_cancel₀ hq'.ne']
      have := hwhole 1 one_pos t ht
      simpa using this
    rw [hwhole q hq _ hu] at h1
    have := Real.pow_rpow_inv_natCast hu.1.le hq.ne'
    rw [h1] at this
    exact this.symm
  have hrat : ∀ p q : ℕ, 0 < p → 0 < q → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Φ ((p : ℝ) / q) t = t ^ ((p : ℝ) / q) := by
    intro p q hp hq t ht
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hu := hmap ((q : ℝ)⁻¹) (inv_pos.2 hq') t ht
    rw [div_eq_mul_inv, ← hcomp p hp' _ (inv_pos.2 hq') t ht, hwhole p hp _ hu, hinv q hq t ht,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, mul_comm]
  intro l hl t ht
  have hdense : Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ x = (p : ℝ) / q} := by
    intro x hx
    have hx' : 0 < x := hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (x - ε) 0 < x from max_lt (by linarith) hx')
    have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr1
    have hrε : x - ε < r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
    have hnum : 0 < r.num := Rat.num_pos.2 hrq
    refine ⟨(r : ℝ), ⟨r.num.toNat, r.den, by omega, r.den_pos, ?_⟩, ?_⟩
    · have hc : ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg hnum.le
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
      rw [hc]
      exact Rat.cast_def r
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hEq : Set.EqOn (fun l => Φ l t) (fun l => t ^ l)
      {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ x = (p : ℝ) / q} := by
    rintro x ⟨p, q, hp, hq, rfl⟩
    exact hrat p q hp hq t ht
  have hsub : {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ x = (p : ℝ) / q} ⊆ Set.Ioi 0 := by
    rintro x ⟨p, q, hp, hq, rfl⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    exact div_pos hp' hq'
  have hcont2 : ContinuousOn (fun l : ℝ => t ^ l) (Set.Ioi 0) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl ht.1.ne')).continuousOn
  exact hEq.of_subset_closure (hcont t ht) hcont2 hsub hdense hl

end PhaseOne.CoverageCorrespondences
