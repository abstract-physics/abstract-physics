import Mathlib
import PhaseOne.CoverageCorrespondencesCompletion
import AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings
import AbstractPhysics.ClassicalPhysics.Thermodynamics.EnergyDifferential
import AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout
import PhaseOne.CoverageClassicalFurther
import PhaseOne.DenseScales
import PhaseOne.FurtherParts

/-!
# Steps of the correspondences between descriptions, the remainder

Steps of the derivations of the paper on the unified theory, stated with their hypotheses and proved.
The declarations, by statement:

* IV.02.T06, map 1: `forgotten_scale_separates`, `forgotten_scale_no_reduced_evolution`.
* IV.02.T06, map 5: `bump_mean_force_tendsto`, `two_point_means_of_bumps`,
  `first_degree_of_bump_means`.
* IV.02.T07: `thermal_example_mean_energies`, `gibbs_thermal_relation_every_parameter`.
* IV.04.C01: `vacuumMean`, `connected_four_point_partition_sum`.
* IV.03.T02: `mean_rate_from_commutator`, `mean_momentum_rate`.
* IV.03.C02: `mean_rate_from_commutator`, `mean_amplitude_equation`.
* IV.03.T04: `number_weights_add_to_one`.
* IV.05.T02: `entropic_part_gradient`, `entropic_part_gradient_finite_levels`,
  `moment_integral_hasDerivAt`, `mean_energy_rate_measure`.
* IV.05.T03: `beam_differs_first_order_measure`, `force_variance_measure`, `beam_variance_zero`.
* IV.01.T04: `free_fall_does_not_distinguish_pair`.
* IV.07.C03: `chain_continuation_exists`, `chain_continuation_exists_unique`.
* IV.07.X01 (a): `truncated_step_first_order`.
* IV.08.X02: `holomorphic_multiplicative_of_positive`, `holomorphic_continuation_integral_weight`.
* IV.08.T01: `losses_lipschitz_in_integrable_functions`, `invariants_pass_to_extension`.
-/

namespace PhaseOne.CoverageCorrespondencesRemainder

open MeasureTheory Filter Topology

/-! ### Thermal readings -/

section ThermalExample

open AbstractPhysics.ClassicalPhysics.Thermodynamics

/-- IV.02.T07 (2), the numbers of the example: on the levels `0, 1, 2, 3` the weights `(3, 1, 2, 4)/10`
and `(1, 3, 4, 2)/10` both have the mean energy `17/10`; after the exchange of the weights of the first
two levels their mean energies are `19/10` and `15/10`. -/
theorem thermal_example_mean_energies :
    (thermalReading ![0, 1, 2, 3] ![3 / 10, 1 / 10, 2 / 10, 4 / 10]).1 = 17 / 10
      ∧ (thermalReading ![0, 1, 2, 3] ![1 / 10, 3 / 10, 4 / 10, 2 / 10]).1 = 17 / 10
      ∧ (thermalReading ![0, 1, 2, 3] (![3 / 10, 1 / 10, 2 / 10, 4 / 10] ∘ Equiv.swap 0 1)).1
          = 19 / 10
      ∧ (thermalReading ![0, 1, 2, 3] (![1 / 10, 3 / 10, 4 / 10, 2 / 10] ∘ Equiv.swap 0 1)).1
          = 15 / 10 := by
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have s3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [thermalReading, Fin.sum_univ_four, s2, s3] <;> norm_num

end ThermalExample

/-! ### The entropic part of the force and the beam -/

section EntropicGradient

open AbstractPhysics.AbstractStructure.Statistics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma comp_gradient (f : ℝ → ℝ) (f' : ℝ) (Nf : E → ℝ) (g x : E)
    (hf : HasDerivAt f f' (Nf x)) (hN : HasGradientAt Nf g x) :
    HasGradientAt (fun y => f (Nf y)) (f' • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hN ⊢
  have h := hf.comp_hasFDerivAt x hN
  rw [map_smul]
  exact h

/-- IV.05.T02, the chain rule "the place enters through `N`", by which the part named is `T∇S`: let the
clock rate `N` have the gradient `∇N` at a place, and let `ln z` and the mean energy `U`, as functions
of `N`, have there the rates `∂_N ln z = -β ⟨ε⟩` and `∂_N U = ⟨ε⟩ - β N Var ε`. Then, as functions of the
place, the force `f = β⁻¹ ∇ ln z` is `-⟨ε⟩ ∇N`, the mean energy has the gradient
`(⟨ε⟩ - β N Var ε) ∇N`, the entropy `S = ln z + β U` has the gradient `-β (β N Var ε) ∇N`, so that
`T∇S = β⁻¹ ∇S = -β N Var ε ∇N`, and `f = -∇U + T∇S`. -/
theorem entropic_part_gradient (Nf : E → ℝ) (g x : E) (lnz U : ℝ → ℝ) (β ebar var : ℝ)
    (hβ : β ≠ 0) (hN : HasGradientAt Nf g x)
    (hz : HasDerivAt lnz (-β * ebar) (Nf x))
    (hU : HasDerivAt U (ebar - β * Nf x * var) (Nf x)) :
    ∃ f gU gS : E, HasGradientAt (fun y => lnz (Nf y)) (β • f) x
      ∧ HasGradientAt (fun y => U (Nf y)) gU x
      ∧ HasGradientAt (fun y => lnz (Nf y) + β * U (Nf y)) gS x
      ∧ f = (-ebar) • g
      ∧ gU = (ebar - β * Nf x * var) • g
      ∧ β⁻¹ • gS = (-(β * Nf x * var)) • g
      ∧ f = -gU + β⁻¹ • gS := by
  have h1 := comp_gradient lnz _ Nf g x hz hN
  have h2 := comp_gradient U _ Nf g x hU hN
  have h3 := comp_gradient (fun n => lnz n + β * U n) _ Nf g x (hz.add (hU.const_mul β)) hN
  refine ⟨(-ebar) • g, (ebar - β * Nf x * var) • g,
    (-β * ebar + β * (ebar - β * Nf x * var)) • g, ?_, h2, h3, rfl, rfl, ?_, ?_⟩
  · rw [smul_smul]
    convert h1 using 2
    ring
  · rw [smul_smul]
    congr 1
    field_simp
    ring
  · rw [smul_smul, ← neg_smul, ← add_smul]
    congr 1
    field_simp
    ring

private lemma levelMoment_zero_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ) (b : ℝ) :
    0 < levelMoment s ε 0 b := by
  unfold levelMoment
  exact Finset.sum_pos (fun i _ => by positivity) hs

/-- IV.05.T02 for finitely many levels, with nothing taken as given but the gradient of `N`: with
`z = ∑ e^{-β N ε}`, `⟨ε⟩` and `Var ε` the mean and the variance with these weights, `U = N ⟨ε⟩` and
`S = ln z + β U`, at a place where `N` has the gradient `∇N` the force `f = β⁻¹ ∇ ln z` is
`-⟨ε⟩ ∇N`, `T∇S = β⁻¹ ∇S` is `-β N Var ε ∇N`, and `f = -∇U + T∇S`. -/
theorem entropic_part_gradient_finite_levels {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (ε : ι → ℝ) (β : ℝ) (hβ : β ≠ 0) (Nf : E → ℝ) (g x : E) (hN : HasGradientAt Nf g x) :
    ∃ f gU gS : E,
      HasGradientAt (fun y => Real.log (levelMoment s ε 0 (β * Nf y))) (β • f) x
      ∧ HasGradientAt
          (fun y => Nf y * (levelMoment s ε 1 (β * Nf y) / levelMoment s ε 0 (β * Nf y))) gU x
      ∧ HasGradientAt (fun y => Real.log (levelMoment s ε 0 (β * Nf y))
          + β * (Nf y * (levelMoment s ε 1 (β * Nf y) / levelMoment s ε 0 (β * Nf y)))) gS x
      ∧ f = (-(levelMoment s ε 1 (β * Nf x) / levelMoment s ε 0 (β * Nf x))) • g
      ∧ β⁻¹ • gS = (-(β * Nf x * (levelMoment s ε 2 (β * Nf x) / levelMoment s ε 0 (β * Nf x)
          - (levelMoment s ε 1 (β * Nf x) / levelMoment s ε 0 (β * Nf x)) ^ 2))) • g
      ∧ f = -gU + β⁻¹ • gS := by
  have hpos := levelMoment_zero_pos s hs ε (β * Nf x)
  have hlin : HasDerivAt (fun n : ℝ => β * n) β (Nf x) := by
    simpa using (hasDerivAt_id (Nf x)).const_mul β
  have hz : HasDerivAt (fun n : ℝ => Real.log (levelMoment s ε 0 (β * n)))
      (-β * (levelMoment s ε 1 (β * Nf x) / levelMoment s ε 0 (β * Nf x))) (Nf x) := by
    have h0 := (moment_deriv s ε 0 (β * Nf x)).comp (Nf x) hlin
    have h := h0.log hpos.ne'
    refine h.congr_deriv ?_
    simp only [Function.comp, zero_add]
    field_simp
  have hU := CoverageCorrespondences.mean_energy_rate_in_background s hs ε β (Nf x)
  obtain ⟨f, gU, gS, a1, a2, a3, a4, -, a6, a7⟩ :=
    entropic_part_gradient Nf g x (fun n => Real.log (levelMoment s ε 0 (β * n)))
      (fun n => n * (levelMoment s ε 1 (β * n) / levelMoment s ε 0 (β * n))) β _ _ hβ hN hz hU
  exact ⟨f, gU, gS, a1, a2, a3, a4, a6, a7⟩

end EntropicGradient

section AnyMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_le_two_ends (b₁ b₂ c e : ℝ) (hc : c ∈ Set.Ioo b₁ b₂) :
    Real.exp (-(c * e)) ≤ Real.exp (-(b₁ * e)) + Real.exp (-(b₂ * e)) := by
  rcases le_total 0 e with h | h
  · have : Real.exp (-(c * e)) ≤ Real.exp (-(b₁ * e)) :=
      Real.exp_le_exp.2 (by nlinarith [hc.1])
    linarith [Real.exp_pos (-(b₂ * e))]
  · have : Real.exp (-(c * e)) ≤ Real.exp (-(b₂ * e)) :=
      Real.exp_le_exp.2 (by nlinarith [hc.2])
    linarith [Real.exp_pos (-(b₁ * e))]

private lemma abs_pow_le_one_add_sq (e : ℝ) (j : ℕ) (hj : j ≤ 2) : |e| ^ j ≤ 1 + e ^ 2 := by
  have h2 : |e| ^ 2 = e ^ 2 := sq_abs e
  interval_cases j
  · simp; positivity
  · simp only [pow_one]; nlinarith [sq_nonneg (|e| - 1), abs_nonneg e]
  · rw [h2]; linarith

/-- IV.05.T02 and IV.05.T03, differentiation under the sum for any measure of the momentum states: if
the sums `∫ (1 + ε²) e^{-b ε}` converge at two parameters `b₁ < b₂`, then at every `b` between them the
sums `∫ e^{-b ε}` and `∫ ε e^{-b ε}` have the derivatives in `b` obtained under the integral,
`-∫ ε e^{-b ε}` and `-∫ ε² e^{-b ε}`. -/
theorem moment_integral_hasDerivAt (μ : Measure Ω) (ε : Ω → ℝ) (hε : AEMeasurable ε μ)
    (b₁ b₂ b : ℝ) (hb : b ∈ Set.Ioo b₁ b₂)
    (h₁ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₁ * ε p))) μ)
    (h₂ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₂ * ε p))) μ)
    (k : ℕ) (hk : k ≤ 1) :
    HasDerivAt (fun c : ℝ => ∫ p, ε p ^ k * Real.exp (-(c * ε p)) ∂μ)
      (-∫ p, ε p ^ (k + 1) * Real.exp (-(b * ε p)) ∂μ) b := by
  have hbound : Integrable (fun p => (1 + ε p ^ 2) * (Real.exp (-(b₁ * ε p))
      + Real.exp (-(b₂ * ε p)))) μ := by
    have := h₁.add h₂
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]
    ring
  have hmeas : ∀ (j : ℕ) (c : ℝ),
      AEStronglyMeasurable (fun p => ε p ^ j * Real.exp (-(c * ε p))) μ := fun j c =>
    ((hε.pow_const j).mul (Real.measurable_exp.comp_aemeasurable
      (hε.const_mul c).neg)).aestronglyMeasurable
  have hdom : ∀ (j : ℕ), j ≤ 2 → ∀ c ∈ Set.Ioo b₁ b₂, ∀ p,
      ‖ε p ^ j * Real.exp (-(c * ε p))‖ ≤ (1 + ε p ^ 2) * (Real.exp (-(b₁ * ε p))
        + Real.exp (-(b₂ * ε p))) := by
    intro j hj c hc p
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (abs_pow_le_one_add_sq _ j hj) (exp_le_two_ends b₁ b₂ c _ hc)
      (Real.exp_pos _).le (by positivity)
  have hint : Integrable (fun p => ε p ^ k * Real.exp (-(b * ε p))) μ :=
    hbound.mono' (hmeas k b) (Eventually.of_forall (hdom k (by omega) b hb))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun c p => ε p ^ k * Real.exp (-(c * ε p)))
    (F' := fun c p => -(ε p ^ (k + 1) * Real.exp (-(c * ε p))))
    (x₀ := b) (s := Set.Ioo b₁ b₂)
    (bound := fun p => (1 + ε p ^ 2) * (Real.exp (-(b₁ * ε p)) + Real.exp (-(b₂ * ε p))))
    (Ioo_mem_nhds hb.1 hb.2) (Eventually.of_forall (hmeas k)) hint (hmeas (k + 1) b).neg
    (Eventually.of_forall fun p c hc => by
      rw [norm_neg]; exact hdom (k + 1) (by omega) c hc p)
    hbound
    (Eventually.of_forall fun p c _ => by
      have h1 : HasDerivAt (fun c : ℝ => -(c * ε p)) (-(ε p)) c :=
        (hasDerivAt_mul_const (ε p)).fun_neg
      have h := h1.exp.const_mul (ε p ^ k)
      convert h using 1
      ring)
  have h := key.2
  rw [integral_neg] at h
  exact h

private lemma moment_background (μ : Measure Ω) (ε : Ω → ℝ) (hε : AEMeasurable ε μ)
    (β N b₁ b₂ : ℝ) (hb : β * N ∈ Set.Ioo b₁ b₂)
    (h₁ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₁ * ε p))) μ)
    (h₂ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₂ * ε p))) μ) :
    HasDerivAt (fun n : ℝ => ∫ p, Real.exp (-(β * n * ε p)) ∂μ)
        (-β * ∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) N
      ∧ HasDerivAt (fun n : ℝ => ∫ p, ε p * Real.exp (-(β * n * ε p)) ∂μ)
        (-β * ∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) N := by
  have hlin : HasDerivAt (fun n : ℝ => β * n) β N := by
    simpa using (hasDerivAt_id N).const_mul β
  have d0 := ((moment_integral_hasDerivAt μ ε hε b₁ b₂ (β * N) hb h₁ h₂ 0 (by norm_num)).comp N
    hlin).congr_deriv (by ring : _ = -β * ∫ p, ε p ^ (0 + 1) * Real.exp (-(β * N * ε p)) ∂μ)
  have d1 := ((moment_integral_hasDerivAt μ ε hε b₁ b₂ (β * N) hb h₁ h₂ 1 (by norm_num)).comp N
    hlin).congr_deriv (by ring : _ = -β * ∫ p, ε p ^ (1 + 1) * Real.exp (-(β * N * ε p)) ∂μ)
  simp only [Function.comp_def, pow_zero, one_mul, zero_add, pow_one, Nat.reduceAdd] at d0 d1
  exact ⟨d0, d1⟩

/-- IV.05.T02, the step `∂_N U = ⟨ε⟩ - β N Var(ε)` of the proof, for any measure of the momentum
states, with the differentiation under the sum proved: if the sums `∫ (1 + ε²) e^{-b ε}` converge at
two parameters `b₁ < β N < b₂` and `z = ∫ e^{-β N ε}` is not zero, the mean energy `U = N ⟨ε⟩` has
this rate in `N`. -/
theorem mean_energy_rate_measure (μ : Measure Ω) (ε : Ω → ℝ) (hε : AEMeasurable ε μ)
    (β N b₁ b₂ : ℝ) (hb : β * N ∈ Set.Ioo b₁ b₂)
    (h₁ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₁ * ε p))) μ)
    (h₂ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₂ * ε p))) μ)
    (hz : (∫ p, Real.exp (-(β * N * ε p)) ∂μ) ≠ 0) :
    HasDerivAt (fun n : ℝ => n * ((∫ p, ε p * Real.exp (-(β * n * ε p)) ∂μ)
        / ∫ p, Real.exp (-(β * n * ε p)) ∂μ))
      ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
        - β * N * ((∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
          - ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)) ^ 2)) N := by
  obtain ⟨d0, d1⟩ := moment_background μ ε hε β N b₁ b₂ hb h₁ h₂
  exact CoverageCorrespondencesFurther.mean_energy_rate_any_states μ ε β N hz d0 d1

/-- IV.05.T03 for any measure of the momentum states, finitely or infinitely many: if the sums
`∫ (1 + ε²) e^{-b ε}` converge at two parameters `b₁ < β N_A < b₂` and `z` is not zero at `N_A`, then
for a beam with the energy `ε_beam` of its one momentum matched to the counted mean force at the
background `N_A`, the coefficient of `∇N` in the difference of the force of the beam and the counted
force, `-ε_beam + ⟨ε⟩_N`, is zero at `N = N_A` and has there the rate `-β Var ε` in `N`. -/
theorem beam_differs_first_order_measure (μ : Measure Ω) (ε : Ω → ℝ) (hε : AEMeasurable ε μ)
    (β NA b₁ b₂ εb : ℝ) (hb : β * NA ∈ Set.Ioo b₁ b₂)
    (h₁ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₁ * ε p))) μ)
    (h₂ : Integrable (fun p => (1 + ε p ^ 2) * Real.exp (-(b₂ * ε p))) μ)
    (hz : (∫ p, Real.exp (-(β * NA * ε p)) ∂μ) ≠ 0)
    (hmatch : εb = (∫ p, ε p * Real.exp (-(β * NA * ε p)) ∂μ)
      / ∫ p, Real.exp (-(β * NA * ε p)) ∂μ) :
    (-εb) - (-((∫ p, ε p * Real.exp (-(β * NA * ε p)) ∂μ)
        / ∫ p, Real.exp (-(β * NA * ε p)) ∂μ)) = 0
      ∧ HasDerivAt (fun n : ℝ => (-εb) - (-((∫ p, ε p * Real.exp (-(β * n * ε p)) ∂μ)
          / ∫ p, Real.exp (-(β * n * ε p)) ∂μ)))
        (-(β * ((∫ p, ε p ^ 2 * Real.exp (-(β * NA * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * NA * ε p)) ∂μ)
          - ((∫ p, ε p * Real.exp (-(β * NA * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * NA * ε p)) ∂μ)) ^ 2))) NA := by
  refine ⟨by rw [hmatch]; ring, ?_⟩
  obtain ⟨d0, d1⟩ := moment_background μ ε hε β NA b₁ b₂ hb h₁ h₂
  have h := ((d1.div d0 hz).neg).const_sub (-εb)
  refine h.congr_deriv ?_
  generalize (∫ p, ε p ^ 2 * Real.exp (-(β * NA * ε p)) ∂μ) = M2
  generalize (∫ p, ε p * Real.exp (-(β * NA * ε p)) ∂μ) = M1
  generalize (∫ p, Real.exp (-(β * NA * ε p)) ∂μ) = z at hz
  field_simp
  ring

/-- IV.05.T03, the variance of the force for any distribution of the momentum states: with the force
`-ε ∇N` on a body of energy `ε`, the mean of the squared deviation of the force from its mean is
`Var(ε) |∇N|²`. -/
theorem force_variance_measure {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (P : Measure Ω) (ε : Ω → ℝ) (v : V) :
    ∫ p, ‖(-ε p) • v - (-∫ q, ε q ∂P) • v‖ ^ 2 ∂P
      = (∫ p, (ε p - ∫ q, ε q ∂P) ^ 2 ∂P) * ‖v‖ ^ 2 := by
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- IV.05.T03, "zero for the beam": for a beam, all bodies in one momentum state `p₀`, the variance of
the energy, and with it that of the force, is zero. -/
theorem beam_variance_zero [MeasurableSingletonClass Ω] (ε : Ω → ℝ) (p₀ : Ω) :
    ∫ p, (ε p - ∫ q, ε q ∂(Measure.dirac p₀)) ^ 2 ∂(Measure.dirac p₀) = 0 := by
  simp

end AnyMeasure

/-! ### Changes of scale -/

section Scale

open AbstractPhysics.Unification.ScaleAndRenormalization

/-- IV.07.C03, the existence of the continuation: the powers `Φ_l(t) = t^l`, `l > 0`, map `(0, 1)`
into itself, are the powers `t^n` at whole factors, compose, and are continuous in the factor. With
`chain_continuation_unique` they are the only family with these properties. -/
theorem chain_continuation_exists :
    (∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ l ∈ Set.Ioo (0 : ℝ) 1)
      ∧ (∀ n : ℕ, 0 < n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (n : ℝ) = t ^ n)
      ∧ (∀ l : ℝ, 0 < l → ∀ m : ℝ, 0 < m → ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t ^ m) ^ l = t ^ (l * m))
      ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun l : ℝ => t ^ l) (Set.Ioi 0)) := by
  refine ⟨fun l hl t ht => ⟨Real.rpow_pos_of_pos ht.1 l, Real.rpow_lt_one ht.1.le ht.2 hl⟩,
    fun n _ t _ => Real.rpow_natCast t n, fun l _ m _ t ht => ?_, fun t ht => ?_⟩
  · rw [← Real.rpow_mul ht.1.le, mul_comm]
  · exact (Real.continuous_const_rpow ht.1.ne').continuousOn

/-- IV.07.C03, existence and uniqueness together: there is exactly one family of changes of `t` in
`(0, 1)`, for every positive factor, that maps `(0, 1)` into itself, is the power `t^n` at whole
factors, composes and is continuous in the factor; it is `t ↦ t^l`. -/
theorem chain_continuation_exists_unique :
    ∃ Φ : ℝ → ℝ → ℝ,
      ((∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ l t ∈ Set.Ioo (0 : ℝ) 1)
        ∧ (∀ n : ℕ, 0 < n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ n t = t ^ n)
        ∧ (∀ l : ℝ, 0 < l → ∀ m : ℝ, 0 < m → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ l (Φ m t) = Φ (l * m) t)
        ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun l => Φ l t) (Set.Ioi 0)))
      ∧ ∀ Ψ : ℝ → ℝ → ℝ,
        (∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Ψ l t ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ n : ℕ, 0 < n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Ψ n t = t ^ n) →
        (∀ l : ℝ, 0 < l → ∀ m : ℝ, 0 < m → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Ψ l (Ψ m t) = Ψ (l * m) t) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun l => Ψ l t) (Set.Ioi 0)) →
        ∀ l : ℝ, 0 < l → ∀ t ∈ Set.Ioo (0 : ℝ) 1, Ψ l t = Φ l t := by
  obtain ⟨a, b, c, d⟩ := chain_continuation_exists
  exact ⟨fun l t => t ^ l, ⟨a, b, c, d⟩, fun Ψ h1 h2 h3 h4 =>
    CoverageCorrespondences.chain_continuation_unique Ψ h1 h2 h3 h4⟩

/-- IV.07.X01 (a), the agreement to first order: the exact change of IV.07.C01 at `c = 1`, `D = 0` is
`k ↦ e^{-2s} k`; it and the change of first order `k ↦ (1 - 2s) k` have at `s = 0` the same value `k`
and the same rate `-2k` in `s`, and they differ by at most `4 s² |k|` for `|2s| ≤ 1`. -/
theorem truncated_step_first_order (k : ℝ) :
    (∀ s : ℝ, kStep 0 s k = Real.exp (-2 * s) * k)
      ∧ kStep 0 0 k = (1 - 2 * 0) * k
      ∧ HasDerivAt (fun s : ℝ => kStep 0 s k) (-2 * k) 0
      ∧ HasDerivAt (fun s : ℝ => (1 - 2 * s) * k) (-2 * k) 0
      ∧ ∀ s : ℝ, |2 * s| ≤ 1 → |kStep 0 s k - (1 - 2 * s) * k| ≤ 4 * s ^ 2 * |k| := by
  have hk : ∀ s : ℝ, kStep 0 s k = Real.exp (-2 * s) * k := by
    intro s
    unfold kStep
    simp [mul_comm]
  refine ⟨hk, by rw [hk]; simp, ?_, ?_, ?_⟩
  · have e : (fun s : ℝ => kStep 0 s k) = fun s : ℝ => Real.exp (-2 * s) * k := funext hk
    rw [e]
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have h := h1.exp.mul_const k
    convert h using 1
    simp
  · have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1).mul_const k
    exact h.congr_deriv (by ring)
  · intro s hs
    rw [hk]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -2 * s) (by simpa [abs_mul] using hs)
    have e : Real.exp (-2 * s) * k - (1 - 2 * s) * k = (Real.exp (-2 * s) - 1 - -2 * s) * k := by
      ring
    rw [e, abs_mul]
    have : (-2 * s) ^ 2 = 4 * s ^ 2 := by ring
    rw [this] at h
    exact mul_le_mul_of_nonneg_right h (abs_nonneg k)

end Scale

/-! ### Integral weights -/

section IdentityTheorem

private lemma frequently_pos_real_near_one (p : ℂ → Prop) (hp : ∀ t : ℝ, 0 < t → p (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), p z := by
  have ht : Tendsto (fun n : ℕ => (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 : Tendsto (fun n : ℕ => (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop
          (𝓝 ((1 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
      rwa [Complex.ofReal_one] at h2
    · refine Eventually.of_forall fun n => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine ht.frequently (Frequently.of_forall fun n => ?_)
  exact hp _ (by positivity)

/-- IV.08.X02, the step by the identity theorem: a function holomorphic on the non-zero complex
numbers that is multiplicative on the positive real numbers is multiplicative on the non-zero complex
numbers. -/
theorem holomorphic_multiplicative_of_positive (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {z : ℂ | z ≠ 0})
    (hmul : ∀ r t : ℝ, 0 < r → 0 < t → F ((r : ℂ) * t) = F r * F t) :
    ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → F (z * w) = F z * F w := by
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hconn : IsPreconnected {z : ℂ | z ≠ 0} :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have hone : (1 : ℂ) ∈ {z : ℂ | z ≠ 0} := one_ne_zero
  -- first: one factor a positive real number
  have step1 : ∀ t : ℝ, 0 < t → ∀ z : ℂ, z ≠ 0 → F (z * t) = F z * F t := by
    intro t ht z hz
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h1 : AnalyticOnNhd ℂ (fun z : ℂ => F (z * t)) {z : ℂ | z ≠ 0} :=
      (hF.comp (differentiableOn_id.mul_const _) (fun z hz => mul_ne_zero hz ht')).analyticOnNhd
        hopen
    have h2 : AnalyticOnNhd ℂ (fun z : ℂ => F z * F t) {z : ℂ | z ≠ 0} :=
      (hF.mul_const _).analyticOnNhd hopen
    exact h1.eqOn_of_preconnected_of_frequently_eq h2 hconn hone
      (frequently_pos_real_near_one _ fun r hr => hmul r t hr ht) hz
  intro z w hz hw
  have h1 : AnalyticOnNhd ℂ (fun w : ℂ => F (z * w)) {z : ℂ | z ≠ 0} :=
    (hF.comp (differentiableOn_id.const_mul _) (fun w hw => mul_ne_zero hz hw)).analyticOnNhd hopen
  have h2 : AnalyticOnNhd ℂ (fun w : ℂ => F z * F w) {z : ℂ | z ≠ 0} :=
    (hF.const_mul _).analyticOnNhd hopen
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hconn hone
    (frequently_pos_real_near_one _ fun r hr => step1 r hr z hz) hw

/-- IV.08.X02, the remark "integrality needs a further condition, such as a holomorphic and
single-valued continuation to the non-zero complex numbers", as worded: a family multiplicative on
the positive ratios, `F(rt) = F(r) F(t)`, not identically zero, that has a holomorphic continuation
to the non-zero complex numbers, is `z ↦ z^k` for a whole number `k`. -/
theorem holomorphic_continuation_integral_weight (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {z : ℂ | z ≠ 0})
    (hmul : ∀ r t : ℝ, 0 < r → 0 < t → F ((r : ℂ) * t) = F r * F t)
    (hne : ∃ z : ℂ, z ≠ 0 ∧ F z ≠ 0) :
    ∃ k : ℤ, ∀ z : ℂ, z ≠ 0 → F z = z ^ k :=
  CoverageCorrespondencesCompletion.holomorphic_multiplicative_integral_weight F hF
    (holomorphic_multiplicative_of_positive F hF hmul) hne

end IdentityTheorem

/-! ### The thermal relation at every parameter -/

section ThermalRelation

open AbstractPhysics.ClassicalPhysics.Thermodynamics

/-- IV.02.T07 (1), the clause "when the levels are also moved, `Ṡ = β (U̇ - ∑ pᵢ Ėᵢ)`", with `β`
ranging over all real numbers, zero included: for Gibbs weights with `ln pᵢ = -β Eᵢ - ln Z` at the
time considered, the entropy and the mean energy have rates related in this way. -/
theorem gibbs_thermal_relation_every_parameter {ι : Type*} (s : Finset ι) (p E : ι → ℝ → ℝ)
    (dp dE : ι → ℝ) (β lnZ t : ℝ)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (dp i) t) (hE : ∀ i ∈ s, HasDerivAt (E i) (dE i) t)
    (hpos : ∀ i ∈ s, p i t ≠ 0)
    (hG : ∀ i ∈ s, Real.log (p i t) = -β * E i t - lnZ) (hsum : ∑ i ∈ s, dp i = 0) :
    ∃ S' U' : ℝ, HasDerivAt (fun x => ∑ i ∈ s, Real.negMulLog (p i x)) S' t
      ∧ HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x) U' t
      ∧ S' = β * (U' - ∑ i ∈ s, p i t * dE i) := by
  have h1 := gibbs_entropy_rate s p dp (fun i => E i t) β lnZ t hp hpos hG hsum
  have h2 := energy_differential_split s p E (fun i _ => dp i) (fun i _ => dE i) t hp hE
  exact ⟨_, _, h1, h2, by ring⟩

end ThermalRelation

/-! ### The projection that forgets the scale -/

section ForgottenScale

/-- IV.02.T06, map 1, the example of the loss: for `ẋ = -a x + b s` with `b ≠ 0`, two states with
one `x` and different `s` separate: their coordinates `x` do not stay equal at all times. Only the
first equation is used; the second, `ṡ = -c s`, fixes how `s` moves and is not needed. -/
theorem forgotten_scale_separates (a b : ℝ) (hb : b ≠ 0) (x s x' s' : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-a * x t + b * s t) t)
    (hx' : ∀ t, HasDerivAt x' (-a * x' t + b * s' t) t)
    (hs : s 0 ≠ s' 0) : ∃ t, x t ≠ x' t := by
  by_contra hcon
  push Not at hcon
  have e : x = x' := funext hcon
  subst e
  have h := (hx 0).unique (hx' 0)
  have h2 : b * (s 0 - s' 0) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hb h3
  · exact hs (sub_eq_zero.1 h3)

/-- IV.02.T06, map 1, the same example with the flow written out: the system `ẋ = -a x + b s`,
`ṡ = -c s` with `b ≠ 0` has no reduced evolution of `x` alone over all times: there is no family of
maps `V_t` with `x(t) = V_t (x(0))` for all solutions. -/
theorem forgotten_scale_no_reduced_evolution (a b c : ℝ) (hb : b ≠ 0) :
    ¬ ∃ V : ℝ → ℝ → ℝ, ∀ x s : ℝ → ℝ, (∀ t, HasDerivAt x (-a * x t + b * s t) t) →
      (∀ t, HasDerivAt s (-c * s t) t) → ∀ t, x t = V t (x 0) := by
  rintro ⟨V, hV⟩
  -- the solution with `s = 0`, `x = 0`
  have h0 := hV (fun _ => 0) (fun _ => 0) (fun t => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t => by simpa using hasDerivAt_const t (0 : ℝ))
  -- a solution with `x(0) = 0` and `s(0) = 1`
  by_cases hac : c = a
  · subst hac
    have hs : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have := h1.exp
      convert this using 1
      ring
    have hx : ∀ t, HasDerivAt (fun t : ℝ => b * t * Real.exp (-c * t))
        (-c * (b * t * Real.exp (-c * t)) + b * Real.exp (-c * t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => b * t) b t := by
        simpa using (hasDerivAt_id t).const_mul b
      have := h1.mul (hs t)
      convert this using 1
      ring
    have h1 := hV _ _ hx hs 1
    have h2 := h0 1
    simp only [mul_zero, zero_mul] at h1
    rw [← h2] at h1
    have : b * Real.exp (-c) = 0 := by simpa using h1
    rcases mul_eq_zero.1 this with h3 | h3
    · exact hb h3
    · exact (Real.exp_pos _).ne' h3
  · have hs : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have := h1.exp
      convert this using 1
      ring
    have ha : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      have := h1.exp
      convert this using 1
      ring
    have hca : a - c ≠ 0 := fun h => hac (by linarith)
    have hx : ∀ t, HasDerivAt
        (fun t : ℝ => b / (a - c) * (Real.exp (-c * t) - Real.exp (-a * t)))
        (-a * (b / (a - c) * (Real.exp (-c * t) - Real.exp (-a * t))) + b * Real.exp (-c * t))
        t := by
      intro t
      have := ((hs t).sub (ha t)).const_mul (b / (a - c))
      convert this using 1
      field_simp
      ring
    have h1 := hV _ _ hx hs 1
    have h2 := h0 1
    simp only [mul_zero, sub_self] at h1
    rw [← h2] at h1
    have hne : Real.exp (-c * 1) - Real.exp (-a * 1) ≠ 0 := by
      intro h
      have := Real.exp_injective (sub_eq_zero.1 h)
      exact hac (by linarith)
    have : b / (a - c) * (Real.exp (-c * 1) - Real.exp (-a * 1)) = 0 := h1
    rcases mul_eq_zero.1 this with h3 | h3
    · exact (div_ne_zero hb hca) h3
    · exact hne h3

end ForgottenScale

/-! ### Free fall and the pair of masses -/

section FreeFallPair

open PhaseOne.CoverageClassical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- IV.01.T04, the application to the pair of IV.01.T01: two branches of the square-root form with
one action constant `a ≠ 0`, one constant `c ≠ 0` and different frequencies at rest `Ω₁ ≠ Ω₂`, both
positive, have different masses `a Ωᵢ / c²` (read as inertias, `a / ω''(0)` with `ω''(0) = c²/Ωᵢ`);
yet two bodies of these branches, with the rest readings `a Ω₁` and `a Ω₂`, that obey the canonical
equations in a background of clock rates and have at one time the same place and the same rate of
place, have the same acceleration at that time. So free fall does not distinguish the pair. -/
theorem free_fall_does_not_distinguish_pair (N : E → ℝ) (g : E) (a c Ω₁ Ω₂ : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (hΩ : Ω₁ ≠ Ω₂)
    (x p x' p' : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hN0 : N (x t) ≠ 0)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x ((N (x s) * c ^ 2 / branchEnergy (c ^ 2) (a * Ω₁) (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy (c ^ 2) (a * Ω₁) (p t) • g)) t)
    (hx' : ∀ᶠ s in 𝓝 t,
      HasDerivAt x' ((N (x' s) * c ^ 2 / branchEnergy (c ^ 2) (a * Ω₂) (p' s)) • p' s) s)
    (hp' : HasDerivAt p' (-(branchEnergy (c ^ 2) (a * Ω₂) (p' t) • g)) t)
    (hplace : x' t = x t) (hrate : deriv x' t = deriv x t) :
    a / (c ^ 2 / Ω₁) ≠ a / (c ^ 2 / Ω₂) ∧ deriv (deriv x') t = deriv (deriv x) t := by
  refine ⟨(AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_preserved a c Ω₁ Ω₂
    h₁ h₂ ha hc).2.2 hΩ, ?_⟩
  have hpos : ∀ (Ω : ℝ) (q : E), 0 < Ω → 0 < c ^ 2 * ‖q‖ ^ 2 + (a * Ω) ^ 2 := by
    intro Ω q hΩ'
    have : 0 < (a * Ω) ^ 2 := by positivity
    positivity
  exact CoverageClassicalFurther.free_fall_universal_motion_local N g (c ^ 2) (a * Ω₁) (a * Ω₂)
    x p x' p' t hN hN0 (hpos Ω₁ _ h₁) (hpos Ω₂ _ h₂) hx hp hx' hp' hplace hrate

end FreeFallPair

/-! ### The weights of the numbers of quanta add to one -/

section NumberStates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma number_vectors_inner (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ n m : ℕ, inner ℂ ((ad ^ n) ψ₀) ((ad ^ m) ψ₀) = if n = m then (n.factorial : ℂ) else 0 := by
  have hc : ∀ x, a (ad x) = ad (a x) + x := by
    intro x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  have hpow : ∀ m : ℕ, (ad ^ (m + 1)) ψ₀ = ad ((ad ^ m) ψ₀) := by
    intro m
    rw [pow_succ', mul_apply_eq_comp]
  have hlow : ∀ m : ℕ, a (ad ((ad ^ m) ψ₀)) = ((m : ℂ) + 1) • (ad ^ m) ψ₀ := by
    intro m
    induction m with
    | zero => simp [hc, h0]
    | succ m ih =>
      rw [hc, hpow, ih, map_smul]
      push_cast
      module
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, ite_true, Nat.factorial_zero, Nat.cast_one]
      rw [inner_self_eq_norm_sq_to_K, hψ₀]
      simp
    | succ m =>
      rw [hpow, ← inner_conj_symm, hadj]
      simp [h0]
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      rw [hpow, hadj]
      simp [h0]
    | succ m =>
      rw [hpow, hadj, hpow, hlow, inner_smul_right, ih m]
      by_cases hnm : n = m
      · subst hnm
        simp [Nat.factorial_succ]
      · simp [hnm]

open UniformSpace in
/-- IV.03.T04, "in the representation with one state without quanta" the weights of the numbers of
quanta add to one: with the raising operator the adjoint of the lowering operator, `[a, a†] = 1`, a
unit state `ψ₀` without quanta, and the span of the vectors `(a†)^n ψ₀` dense (the representation
is generated by the one state without quanta), every unit vector `ψ` has weights
`|⟨(a†)^n ψ₀, ψ⟩|² / n!` of sum one. The operators act on a space with an inner product that need
not be complete (a common invariant domain). -/
theorem number_weights_add_to_one (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1)
    (hdense : Dense ((Submodule.span ℂ (Set.range fun n : ℕ => (ad ^ n) ψ₀) : Submodule ℂ V) : Set V))
    (ψ : V) (hψ : ‖ψ‖ = 1) :
    HasSum (fun n : ℕ => ‖inner ℂ ((ad ^ n) ψ₀) ψ‖ ^ 2 / n.factorial) 1 := by
  have hin := number_vectors_inner a ad h hadj ψ₀ h0 hψ₀
  have hfpos : ∀ n : ℕ, (0 : ℝ) < Real.sqrt n.factorial := fun n =>
    Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)
  let e : ℕ → Completion V := fun n =>
    (((((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) • (ad ^ n) ψ₀ : V) : Completion V)
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro n m
    simp only [e]
    rw [Completion.inner_coe, inner_smul_left, inner_smul_right, hin]
    by_cases hnm : n = m
    · subst hnm
      simp only [ite_true, Complex.conj_ofReal]
      have h1 : (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ)
          * (n.factorial : ℂ)) = (((Real.sqrt n.factorial)⁻¹ * ((Real.sqrt n.factorial)⁻¹
            * (n.factorial : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      have h2 : (Real.sqrt n.factorial)⁻¹ * ((Real.sqrt n.factorial)⁻¹ * (n.factorial : ℝ)) = 1 := by
        have hs : Real.sqrt n.factorial * Real.sqrt n.factorial = (n.factorial : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have := hfpos n
        field_simp
        linarith
      rw [h2]; simp
    · simp [hnm]
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    intro z _
    have hsub : (Submodule.span ℂ (Set.range fun n : ℕ => (ad ^ n) ψ₀) : Submodule ℂ V)
        ≤ (Submodule.span ℂ (Set.range e)).comap
          (Completion.toComplₗᵢ (𝕜 := ℂ) (E := V)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      show ((((ad ^ n) ψ₀ : V) : Completion V)) ∈ Submodule.span ℂ (Set.range e)
      have he : (((ad ^ n) ψ₀ : V) : Completion V) = ((Real.sqrt n.factorial : ℝ) : ℂ) • e n := by
        simp only [e]
        rw [← Completion.coe_smul, smul_smul]
        have : ((Real.sqrt n.factorial : ℝ) : ℂ) * (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hfpos n).ne']; simp
        rw [this, one_smul]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    have hcl : ∀ x : V, (x : Completion V) ∈ closure
        ((Submodule.span ℂ (Set.range e) : Submodule ℂ (Completion V)) : Set (Completion V)) := by
      intro x
      have hx : x ∈ closure ((Submodule.span ℂ (Set.range fun n : ℕ => (ad ^ n) ψ₀) :
          Submodule ℂ V) : Set V) := hdense x
      have := image_closure_subset_closure_image (Completion.continuous_coe V)
        (Set.mem_image_of_mem _ hx)
      refine closure_mono ?_ this
      rintro _ ⟨y, hy, rfl⟩
      exact hsub hy
    have hrange : Set.range ((↑) : V → Completion V) ⊆ closure
        ((Submodule.span ℂ (Set.range e) : Submodule ℂ (Completion V)) : Set (Completion V)) := by
      rintro _ ⟨x, rfl⟩
      exact hcl x
    have := closure_minimal hrange isClosed_closure
    rw [Completion.denseRange_coe.closure_range] at this
    exact this (Set.mem_univ z)
  have hsum := (HilbertBasis.mk horth hsp).hasSum_norm_inner_sq (ψ : Completion V)
  rw [Completion.norm_coe, hψ, one_pow] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [HilbertBasis.coe_mk]
  simp only [e]
  rw [Completion.inner_coe, inner_smul_left, norm_mul, mul_pow, Complex.conj_ofReal,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

end NumberStates

/-! ### The losses as a Lipschitz family of integrable functions -/

section Losses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- IV.08.T01, the steps "a non-negative measurable loss with (H3) is integrable" and "the losses, as
elements of the complete space of integrable functions with the distance `∫ |L - L'|`, are a
Lipschitz family with the constant `h`": for a family `L(λ)` of measurable functions with (H1) `L ≥ 0`
and non-decreasing in the scale, (H2) `L(λ)/λ` non-increasing, and (H3) `∫ L(λ) ≤ λ h`, every `L(λ)`,
`λ > 0`, is integrable, and the classes of the `L(λ)` in the space of integrable functions form a
family that is Lipschitz with the constant `h` on the positive scales. The integral in (H3) is that
of a non-negative measurable function, with values in `[0, ∞]`. -/
theorem losses_lipschitz_in_integrable_functions (μ : Measure Ω) (L : ℝ → Ω → ℝ) (h : NNReal)
    (hmeas : ∀ a : ℝ, 0 < a → Measurable (L a))
    (H1 : ∀ a : ℝ, 0 < a → ∀ ω, 0 ≤ L a ω)
    (H1' : ∀ a b : ℝ, 0 < a → a < b → ∀ ω, L a ω ≤ L b ω)
    (H2 : ∀ a b : ℝ, 0 < a → a < b → ∀ ω, L b ω / b ≤ L a ω / a)
    (H3 : ∀ a : ℝ, 0 < a → ∫⁻ ω, ENNReal.ofReal (L a ω) ∂μ ≤ ENNReal.ofReal (a * h)) :
    (∀ a : ℝ, 0 < a → Integrable (L a) μ)
      ∧ ∃ F : ℝ → Lp ℝ 1 μ, (∀ a : ℝ, 0 < a → F a =ᵐ[μ] L a)
        ∧ LipschitzOnWith h F (Set.Ioi 0) := by
  have hint : ∀ a : ℝ, 0 < a → Integrable (L a) μ := fun a ha =>
    ⟨(hmeas a ha).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (H1 a ha))).2
        ((H3 a ha).trans_lt ENNReal.ofReal_lt_top)⟩
  have hmean : ∀ a : ℝ, 0 < a → ∫ ω, L a ω ∂μ ≤ a * h := by
    intro a ha
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (H1 a ha))
      (hmeas a ha).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (H3 a ha)
  refine ⟨hint, ?_⟩
  classical
  let F : ℝ → Lp ℝ 1 μ := fun a => if ha : 0 < a then (hint a ha).toL1 (L a) else 0
  have hF : ∀ a (ha : 0 < a), F a = (hint a ha).toL1 (L a) := fun a ha => by simp [F, ha]
  refine ⟨F, fun a ha => ?_, ?_⟩
  · rw [hF a ha]
    exact Integrable.coeFn_toL1 _
  · refine lipschitz_of_mean_bound F h fun a b ha hab => ?_
    have hb : 0 < b := ha.trans hab
    rw [hF a ha, hF b hb, dist_eq_norm, ← Integrable.toL1_sub,
      L1.norm_of_fun_eq_integral_norm]
    have := mean_scale_change μ (L a) (L b) a b h ha hab (H1' a b ha hab) (H2 a b ha hab)
      (hint a ha) (hint b hb) (hmean a ha)
    simpa [Real.norm_eq_abs] using this

private lemma ordered_sample_sequences (S : Set ℝ) (hdense : Set.Ioi (0 : ℝ) ⊆ closure S)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ u v : ℕ → ℝ, (∀ n, u n ∈ S) ∧ (∀ n, v n ∈ S) ∧ (∀ n, u n ≤ v n)
      ∧ Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.1 (hdense (Set.mem_Ioi.2 ha))
  obtain ⟨v, hv, hvb⟩ := mem_closure_iff_seq_limit.1 (hdense (Set.mem_Ioi.2 (ha.trans hab)))
  have hev : ∀ᶠ n in atTop, u n < v n := hua.eventually_lt hvb hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨fun n => u (n + N), fun n => v (n + N), fun n => hu _, fun n => hv _,
    fun n => (hN (n + N) (Nat.le_add_left N n)).le,
    hua.comp (tendsto_add_atTop_nat N), hvb.comp (tendsto_add_atTop_nat N)⟩

private lemma tendsto_along_samples {X : Type*} [TopologicalSpace X] (G : ℝ → X) (S : Set ℝ)
    (hS : S ⊆ Set.Ioi 0) (hG : ContinuousOn G (Set.Ioi 0)) (a : ℝ) (ha : 0 < a) (u : ℕ → ℝ)
    (hu : ∀ n, u n ∈ S) (hua : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => G (u n)) atTop (𝓝 (G a)) :=
  (hG a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hua, Eventually.of_forall fun n => hS (hu n)⟩)

/-- IV.08.T01 (3), the invariants pass to the extension: let `G` be a family of integrable
functions (classes in the complete space of integrable functions), continuous on the positive
scales, and `S` a dense set of sample scales. If on the samples the family is non-negative and
non-decreasing in the scale, `G(λ)/λ` is non-increasing, and `∫ G(λ) ≤ λ h`, then the same holds at
all positive scales. -/
theorem invariants_pass_to_extension (μ : Measure Ω) (G : ℝ → Lp ℝ 1 μ) (S : Set ℝ) (h : ℝ)
    (hS : S ⊆ Set.Ioi 0) (hdense : Set.Ioi (0 : ℝ) ⊆ closure S)
    (hG : ContinuousOn G (Set.Ioi 0))
    (h0 : ∀ a ∈ S, 0 ≤ G a)
    (h1 : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → G a ≤ G b)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b⁻¹ • G b ≤ a⁻¹ • G a)
    (h3 : ∀ a ∈ S, ∫ ω, G a ω ∂μ ≤ a * h) :
    (∀ a : ℝ, 0 < a → 0 ≤ G a)
      ∧ (∀ a b : ℝ, 0 < a → a ≤ b → G a ≤ G b)
      ∧ (∀ a b : ℝ, 0 < a → a ≤ b → b⁻¹ • G b ≤ a⁻¹ • G a)
      ∧ (∀ a : ℝ, 0 < a → ∫ ω, G a ω ∂μ ≤ a * h) := by
  have hseq : ∀ a : ℝ, 0 < a → ∃ u : ℕ → ℝ, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 a) :=
    fun a ha => mem_closure_iff_seq_limit.1 (hdense (Set.mem_Ioi.2 ha))
  refine ⟨fun a ha => ?_, fun a b ha hab => ?_, fun a b ha hab => ?_, fun a ha => ?_⟩
  · obtain ⟨u, hu, hua⟩ := hseq a ha
    exact ge_of_tendsto' (tendsto_along_samples G S hS hG a ha u hu hua) fun n => h0 _ (hu n)
  · rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨u, v, hu, hv, huv, hua, hvb⟩ := ordered_sample_sequences S hdense a b ha hlt
    exact le_of_tendsto_of_tendsto' (tendsto_along_samples G S hS hG a ha u hu hua)
      (tendsto_along_samples G S hS hG b (ha.trans hlt) v hv hvb)
      fun n => h1 _ (hu n) _ (hv n) (huv n)
  · rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hb : 0 < b := ha.trans hlt
    obtain ⟨u, v, hu, hv, huv, hua, hvb⟩ := ordered_sample_sequences S hdense a b ha hlt
    have t1 : Tendsto (fun n => (v n)⁻¹ • G (v n)) atTop (𝓝 (b⁻¹ • G b)) :=
      (hvb.inv₀ hb.ne').smul (tendsto_along_samples G S hS hG b hb v hv hvb)
    have t2 : Tendsto (fun n => (u n)⁻¹ • G (u n)) atTop (𝓝 (a⁻¹ • G a)) :=
      (hua.inv₀ ha.ne').smul (tendsto_along_samples G S hS hG a ha u hu hua)
    exact le_of_tendsto_of_tendsto' t1 t2 fun n => h2 _ (hu n) _ (hv n) (huv n)
  · obtain ⟨u, hu, hua⟩ := hseq a ha
    have t1 : Tendsto (fun n => ∫ ω, G (u n) ω ∂μ) atTop (𝓝 (∫ ω, G a ω ∂μ)) :=
      (continuous_integral.tendsto (G a)).comp (tendsto_along_samples G S hS hG a ha u hu hua)
    exact le_of_tendsto_of_tendsto' t1 (hua.mul_const h) fun n => h3 _ (hu n)

end Losses

/-! ### From waves near two points to the two points -/

section Bumps

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- IV.02.T06, map 5 (Appendix M.3), the limit of the bumps: for a continuous force `F` and a
distribution `ρ` of total weight one carried by a ball (the squared modulus of the bump), the mean
force over the copy of width `h` placed at `x`, `∫ F(x + h u) dρ(u)`, tends to `F(x)` as `h → 0`. -/
theorem bump_mean_force_tendsto (ρ : Measure E) [IsProbabilityMeasure ρ] (R : ℝ)
    (hsupp : ∀ᵐ u ∂ρ, ‖u‖ ≤ R) (F : E → G) (hF : Continuous F) (x : E) :
    Tendsto (fun h : ℝ => ∫ u, F (x + h • u) ∂ρ) (𝓝[>] 0) (𝓝 (F x)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x |R|).exists_bound_of_continuousOn hF.continuousOn
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (l := 𝓝[>] (0 : ℝ))
    (F := fun (h : ℝ) (u : E) => F (x + h • u)) (f := fun _ => F x) (fun _ => C)
    (Eventually.of_forall fun h => by
      have : Continuous fun u : E => F (x + h • u) := by fun_prop
      exact this.aestronglyMeasurable)
    (by
      have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
      filter_upwards [hev] with h hh
      filter_upwards [hsupp] with u hu
      apply hC
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hh.1]
      calc h * ‖u‖ ≤ 1 * R := mul_le_mul hh.2 hu (norm_nonneg u) zero_le_one
        _ ≤ |R| := by rw [one_mul]; exact le_abs_self R)
    (integrable_const C)
    (Eventually.of_forall fun u => by
      have hc : Continuous fun h : ℝ => F (x + h • u) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this)
  simpa using hlim

/-- IV.02.T06, map 5 (Appendix M.3), "the passage from waves near two points to the two points": let
`F` be a continuous force and `ρ` the squared modulus of a real bump of unit norm, carried by a
ball. For the copies of width `h`, the wave with copies at `x` and `y` of weights `1 - λ` and `λ`
has the mean force `(1 - λ) ∫ F(x + h u) dρ + λ ∫ F(y + h u) dρ`, and the wave with one copy at
`z = (1 - λ) x + λ y` the mean force `∫ F(z + h u) dρ`; both have the mean place `z` when the mean of
`ρ` is zero, and the mean momentum zero. If these mean forces agree for all small widths (as they do
when the mean place and momentum determine the rate of the mean momentum; for small `h` the two
copies are disjoint), then `(1 - λ) F(x) + λ F(y) = F(z)`. With
`first_degree_of_two_point_means` the force is then of first degree. -/
theorem two_point_means_of_bumps (ρ : Measure E) [IsProbabilityMeasure ρ] (R : ℝ)
    (hsupp : ∀ᵐ u ∂ρ, ‖u‖ ≤ R) (F : E → G) (hF : Continuous F) (x y : E) (l : ℝ)
    (hred : ∀ᶠ h : ℝ in 𝓝[>] 0, (1 - l) • ∫ u, F (x + h • u) ∂ρ + l • ∫ u, F (y + h • u) ∂ρ
      = ∫ u, F (((1 - l) • x + l • y) + h • u) ∂ρ) :
    (1 - l) • F x + l • F y = F ((1 - l) • x + l • y) := by
  have t1 := ((bump_mean_force_tendsto ρ R hsupp F hF x).const_smul (1 - l)).add
    ((bump_mean_force_tendsto ρ R hsupp F hF y).const_smul l)
  have t2 := bump_mean_force_tendsto ρ R hsupp F hF ((1 - l) • x + l • y)
  exact tendsto_nhds_unique (t1.congr' hred) t2

/-- IV.02.T06, map 5, "for continuous forces, only for these": a continuous force for which, for
every pair of places and every weight, the mean forces of the two waves built from one bump agree
for all small widths, is of first degree, `F(x) = c x + F(0)` with `c` linear. -/
theorem first_degree_of_bump_means (ρ : Measure E) [IsProbabilityMeasure ρ] (R : ℝ)
    (hsupp : ∀ᵐ u ∂ρ, ‖u‖ ≤ R) (F : E → G) (hF : Continuous F)
    (hred : ∀ (x y : E) (l : ℝ), 0 ≤ l → l ≤ 1 →
      ∀ᶠ h : ℝ in 𝓝[>] 0, (1 - l) • ∫ u, F (x + h • u) ∂ρ + l • ∫ u, F (y + h • u) ∂ρ
        = ∫ u, F (((1 - l) • x + l • y) + h • u) ∂ρ) :
    ∃ c : E →ₗ[ℝ] G, ∀ x, F x = c x + F 0 :=
  CoverageCorrespondencesCompletion.first_degree_of_two_point_means F fun x y l h0 h1 =>
    two_point_means_of_bumps ρ R hsupp F hF x y l (hred x y l h0 h1)

end Bumps

/-! ### The connected four-point function as the sum over partitions -/

section Partitions

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory

/-- The mean in the state without quanta of a product of operators of the two modes: the component
without quanta of the image of that state. -/
noncomputable def vacuumMean (X : Occ → Occ) : ℂ := X (basis 0 0) 0 0

/-- IV.04.C01, "the sum over the partitions of the four insertions reduces to the one product
subtracted": for the four insertions `A₁ = a₁(θ)`, `A₂ = a₂(θ)`, `A₃ = a₂†`, `A₄ = a₁†` in this
order, in the state without quanta, the connected four-point function, which is the sum over all
fifteen partitions of the four insertions of the products of the means of the blocks with the
coefficients `1, -1, -1, 2, -6` of the partitions into one, two (one and three; two and two), three
and four blocks, is `e^{-iθ(ε₁+ε₂)} (e^{-igθ} - 1)`: the means of the single insertions vanish, and
of the three pairings only `⟨A₁A₄⟩⟨A₂A₃⟩` is not zero. -/
theorem connected_four_point_partition_sum (ε₁ ε₂ g θ : ℝ) :
    let A₁ : Occ → Occ := heis ε₁ ε₂ g θ lower₁
    let A₂ : Occ → Occ := heis ε₁ ε₂ g θ lower₂
    let A₃ : Occ → Occ := raise₂
    let A₄ : Occ → Occ := raise₁
    vacuumMean (A₁ ∘ A₂ ∘ A₃ ∘ A₄)
        - (vacuumMean A₁ * vacuumMean (A₂ ∘ A₃ ∘ A₄) + vacuumMean A₂ * vacuumMean (A₁ ∘ A₃ ∘ A₄)
          + vacuumMean A₃ * vacuumMean (A₁ ∘ A₂ ∘ A₄) + vacuumMean A₄ * vacuumMean (A₁ ∘ A₂ ∘ A₃))
        - (vacuumMean (A₁ ∘ A₂) * vacuumMean (A₃ ∘ A₄) + vacuumMean (A₁ ∘ A₃) * vacuumMean (A₂ ∘ A₄)
          + vacuumMean (A₁ ∘ A₄) * vacuumMean (A₂ ∘ A₃))
        + 2 * (vacuumMean A₁ * vacuumMean A₂ * vacuumMean (A₃ ∘ A₄)
          + vacuumMean A₁ * vacuumMean A₃ * vacuumMean (A₂ ∘ A₄)
          + vacuumMean A₁ * vacuumMean A₄ * vacuumMean (A₂ ∘ A₃)
          + vacuumMean A₂ * vacuumMean A₃ * vacuumMean (A₁ ∘ A₄)
          + vacuumMean A₂ * vacuumMean A₄ * vacuumMean (A₁ ∘ A₃)
          + vacuumMean A₃ * vacuumMean A₄ * vacuumMean (A₁ ∘ A₂))
        - 6 * (vacuumMean A₁ * vacuumMean A₂ * vacuumMean A₃ * vacuumMean A₄)
      = ph (θ * (ε₁ + ε₂)) * (ph (g * θ) - 1) := by
  intro A₁ A₂ A₃ A₄
  have m1 : vacuumMean A₁ = 0 := one_point_vanish ε₁ ε₂ g θ
  have m2 : vacuumMean A₂ = 0 := by
    show heis ε₁ ε₂ g θ lower₂ (basis 0 0) 0 0 = 0
    rw [lower₂_evolved]; simp [lower₂, basis]
  have m3 : vacuumMean A₃ = 0 := by simp [vacuumMean, A₃, raise₂]
  have m4 : vacuumMean A₄ = 0 := by simp [vacuumMean, A₄, raise₁]
  have m13 : vacuumMean (A₁ ∘ A₃) = 0 := cross_pairing_vanish ε₁ ε₂ g θ
  have m34 : vacuumMean (A₃ ∘ A₄) = 0 := by simp [vacuumMean, A₃, A₄, raise₂]
  have m14 : vacuumMean (A₁ ∘ A₄) = ph (θ * ε₁) := two_point_value ε₁ ε₂ g θ
  have m23 : vacuumMean (A₂ ∘ A₃) = ph (θ * ε₂) := PhaseOne.two_point_value₂ ε₁ ε₂ g θ
  have m1234 : vacuumMean (A₁ ∘ A₂ ∘ A₃ ∘ A₄) = ph (θ * (ε₁ + ε₂ + g)) :=
    four_point_value ε₁ ε₂ g θ
  rw [m1, m2, m3, m4, m13, m34, m14, m23, m1234]
  have := PhaseOne.connected_value ε₁ ε₂ g θ
  linear_combination this

end Partitions

/-! ### The rate of a mean from a commutator -/

section MeanRate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- IV.03.T02 and IV.03.C02, the step from a commutator to the rate of a mean: let the vector `ψ`
move in a space with an inner product (a common invariant domain of the operators, which need not be
complete, so that the operators need not be bounded) by `ψ' = -(i/a) H ψ` with `H` symmetric, and let
`A ψ` have the derivative `A ψ'` at the time considered. Then the mean `⟨ψ, A ψ⟩` has the rate
`(i/a) ⟨ψ, (H A - A H) ψ⟩`. -/
theorem mean_rate_from_commutator (act : ℝ) (H A : V →ₗ[ℂ] V)
    (hH : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y)) (ψ : ℝ → V) (t : ℝ)
    (hψ : HasDerivAt ψ ((-(Complex.I / act)) • H (ψ t)) t)
    (hA : HasDerivAt (fun s => A (ψ s)) (A ((-(Complex.I / act)) • H (ψ t))) t) :
    HasDerivAt (fun s => inner ℂ (ψ s) (A (ψ s)))
      ((Complex.I / act) * inner ℂ (ψ t) (H (A (ψ t)) - A (H (ψ t)))) t := by
  have h := HasDerivAt.inner ℂ hψ hA
  refine h.congr_deriv ?_
  rw [map_smul, inner_smul_right, inner_smul_left, hH, inner_sub_right]
  simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- IV.03.C02 for one mode, "the mean amplitude obeys the equation of `α` in IV.03.T03": for the
energy `H = a ω a†a - g (a + a†)` of a mode, with `a` the action constant (here `act`), the raising
operator the adjoint of the lowering operator and `[a, a†] = 1` on a common invariant domain, and a
unit vector moving by `ψ' = -(i/act) H ψ` such that `a ψ` has the derivative `a ψ'`: the mean
amplitude `α = ⟨ψ, a ψ⟩` has a rate with `i α' = ω α - g/act`. With
`g = γ c √(act / (2 ρ_s ω))` this is `i α' = ω α - γ c / √(2 ρ_s ω act)`. -/
theorem mean_amplitude_equation (act ω g : ℝ) (hact : act ≠ 0) (a ad : V →ₗ[ℂ] V)
    (h : a * ad - ad * a = 1) (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y))
    (ψ : ℝ → V) (t : ℝ) (hnorm : ‖ψ t‖ = 1)
    (hψ : HasDerivAt ψ ((-(Complex.I / act)) •
      (((act * ω : ℝ) : ℂ) • ad (a (ψ t)) - (g : ℂ) • (a (ψ t) + ad (ψ t)))) t)
    (ha : HasDerivAt (fun s => a (ψ s)) (a ((-(Complex.I / act)) •
      (((act * ω : ℝ) : ℂ) • ad (a (ψ t)) - (g : ℂ) • (a (ψ t) + ad (ψ t))))) t) :
    ∃ α' : ℂ, HasDerivAt (fun s => inner ℂ (ψ s) (a (ψ s))) α' t
      ∧ Complex.I * α' = ω * inner ℂ (ψ t) (a (ψ t)) - g / act := by
  have hc : ∀ x, a (ad x) = ad (a x) + x := by
    intro x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  have hadj' : ∀ x y, inner ℂ (a x) y = inner ℂ x (ad y) := by
    intro x y
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  let H : V →ₗ[ℂ] V := ((act * ω : ℝ) : ℂ) • (ad * a) - (g : ℂ) • (a + ad)
  have hHapp : ∀ x, H x = ((act * ω : ℝ) : ℂ) • ad (a x) - (g : ℂ) • (a x + ad x) := fun x => rfl
  have hH : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y) := by
    intro x y
    rw [hHapp, hHapp]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, Complex.conj_ofReal, hadj, hadj']
    ring
  have hrate := mean_rate_from_commutator act H a hH ψ t (by rw [hHapp]; exact hψ)
    (by rw [hHapp]; exact ha)
  refine ⟨_, hrate, ?_⟩
  have hcomm : H (a (ψ t)) - a (H (ψ t)) = -(((act * ω : ℝ) : ℂ) • a (ψ t)) + (g : ℂ) • ψ t := by
    rw [hHapp, hHapp]
    simp only [map_sub, map_smul, map_add, hc]
    module
  rw [hcomm, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hnorm]
  have hact' : (act : ℂ) ≠ 0 := by exact_mod_cast hact
  push_cast
  field_simp
  linear_combination (-(act : ℂ) * ω * inner ℂ (ψ t) (a (ψ t)) + g) * Complex.I_sq

end MeanRate

section MomentumRate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- IV.03.T02, "`d⟨p⟩/dt = ⟨F(x)⟩`" from the commutator: on a common invariant domain (a space with
an inner product, not necessarily complete), let `ψ' = -(i/a) H ψ` with `H` symmetric, let `P ψ`
have the derivative `P ψ'`, and let the commutator act on `ψ` as `(H P - P H) ψ = i a (∂V) ψ` with
`∂V` the operator of the gradient of the potential (the force is `F = -∂V`). Then the mean
`⟨ψ, P ψ⟩` has the rate `-⟨ψ, (∂V) ψ⟩ = ⟨F(x)⟩`. -/
theorem mean_momentum_rate (act : ℝ) (hact : act ≠ 0) (H P dV : V →ₗ[ℂ] V)
    (hH : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y)) (ψ : ℝ → V) (t : ℝ)
    (hψ : HasDerivAt ψ ((-(Complex.I / act)) • H (ψ t)) t)
    (hP : HasDerivAt (fun s => P (ψ s)) (P ((-(Complex.I / act)) • H (ψ t))) t)
    (hcomm : H (P (ψ t)) - P (H (ψ t)) = (Complex.I * act) • dV (ψ t)) :
    HasDerivAt (fun s => inner ℂ (ψ s) (P (ψ s))) (-inner ℂ (ψ t) (dV (ψ t))) t := by
  have h := mean_rate_from_commutator act H P hH ψ t hψ hP
  refine h.congr_deriv ?_
  rw [hcomm, inner_smul_right]
  have hact' : (act : ℂ) ≠ 0 := by exact_mod_cast hact
  field_simp
  linear_combination (inner ℂ (ψ t) (dV (ψ t))) * Complex.I_sq

end MomentumRate

end PhaseOne.CoverageCorrespondencesRemainder
