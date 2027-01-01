import Mathlib
import PhaseOne.CoverageClassical
import PhaseOne.CoverageClassicalFurther
import PhaseOne.CoverageClassicalCompletion

/-!
# Remaining formal statements of Paper II (classical physics)

Statements with complete proofs for steps of "Abstract Physics II: Classical Physics" that the
modules `PhaseOne.CoverageClassical`, `PhaseOne.CoverageClassicalFurther` and
`PhaseOne.CoverageClassicalCompletion` left to the text. The theorems, by statement:

* II.02.C05: `pd_comp_mulVec`, `pd_pd_comp_mulVec`, `operator_under_reciprocal_block`,
  `operator_preserved_iff_no_squared_term`, `mixed_term_is_wave_operator` (with the definition
  `secondOrderOperator`).
* II.05.T04 (1), (2): `bracket_is_rate_along_solution`, `conserved_iff_coordinate_bracket_zero`,
  `bracket_and_product_conserved_along_solutions` (with the definition `IsCanonicalSolution`).
* II.05.T05, II.08.T02 and the first clause of II.10.X01: `density_carried_by_flow`,
  `integral_of_density_constant` (the invariance of volume is a hypothesis).
* II.04.T02 for a Lagrangian of class `C¹`: `first_variation_by_parts_class_one`,
  `stationary_iff_euler_lagrange_class_one`.
* II.04.T03: `newtonian_stationary_iff_class_one`.
* II.04.T04: `pair_action_first_variation`, `pair_action_stationary_iff_class_one`.
* II.04.T05: `hamilton_jacobi_chain_rule_several`, `hamilton_jacobi_gradient_several`,
  `graph_rate_under_flow` (with the definitions `graphMomentum`, `hamiltonJacobiExpression`).
* II.04.X01: `no_hamiltonian_for_vanishing_momentum`.
* II.06.T03: `functional_change_on_box`, `functional_change_on_box_vanishing_boundary`.
* II.06.C02: `phasedWave_zero_sine`, `pd_phasedWave`, `phased_wave_equations_iff_amplitudes`,
  `phased_wave_exists_iff` (with the definition `phasedWave`).
* II.07.T04 (1): `point_charges_continuity_weak`.
* II.07.C02: `field_energy_density_rate`, `coefficient_rates_through_states`,
  `scalar_stress_product_rule`, `scalar_energy_rates`.
* II.08.C04: `chain_dirichlet_bound`, `chain_deviation_decays`,
  `mean_derivative_is_sum_of_rates`, `mean_square_place_derivative`,
  `mean_square_place_rate_three_directions`.
* II.08.C05: `mean_place_derivative`, `link_current_uniform_occupation`.
* II.08.C07: `reversal_process_moment_rates`.
* II.09.T03: `entropic_force_of_levels` (with the definition `gibbsVariance`).
* II.10.X01: `uniform_step_is_mean_of_cyclic`, `step_is_mixture_of_permutations`,
  `weights_after_flow`.
-/

namespace PhaseOne.CoverageClassicalRemainder

open Matrix Filter Topology
open PhaseOne.CoverageClassical
open PhaseOne.CoverageClassicalFurther
open PhaseOne.CoverageClassicalCompletion
open AbstractPhysics.SpacetimePhysics.Kinematics
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics
open AbstractPhysics.ClassicalPhysics.Thermodynamics
open AbstractPhysics.Unification.FurtherStatements

/-! ## II.02.C05: the second-order operator under the reciprocal block -/

section ReciprocalBlockOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- II.02.C05, the chain rule for a linear change of the variables: for a matrix `A` and `f`
differentiable, `∂_μ [f(A z)] = ∑_ν A_{νμ} (∂_ν f)(A z)`. -/
theorem pd_comp_mulVec (A : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (hf : Differentiable ℝ f) (μ : ι)
    (z : ι → ℝ) :
    pd μ (fun w => f (A *ᵥ w)) z = ∑ ν, A ν μ * pd ν f (A *ᵥ z) := by
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hLz : ∀ w, L w = A *ᵥ w := fun w => rfl
  have h : HasFDerivAt (fun w => f (L w)) ((fderiv ℝ f (L z)).comp L) z :=
    (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h' : fderiv ℝ (fun w => f (A *ᵥ w)) z = (fderiv ℝ f (L z)).comp L := h.fderiv
  simp only [pd, h', ContinuousLinearMap.comp_apply, hLz]
  have hcol : A *ᵥ (Pi.single μ (1 : ℝ) : ι → ℝ)
      = ∑ ν, A ν μ • (Pi.single ν (1 : ℝ) : ι → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  rw [hcol, map_sum]
  simp

/-- II.02.C05, the second derivatives under a linear change of the variables: for a matrix `A`
and `f` of class `C²`, `∂_μ' ∂_μ [f(A z)] = ∑_ν ∑_λ A_{νμ} A_{λμ'} (∂_λ ∂_ν f)(A z)`. -/
theorem pd_pd_comp_mulVec (A : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (μ μ' : ι) (z : ι → ℝ) :
    pd μ' (pd μ (fun w => f (A *ᵥ w))) z
      = ∑ ν, ∑ lam, A ν μ * A lam μ' * pd lam (pd ν f) (A *ᵥ z) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfun : pd μ (fun w => f (A *ᵥ w)) = fun z => ∑ ν, A ν μ * pd ν f (A *ᵥ z) :=
    funext fun z => pd_comp_mulVec A f hfd μ z
  rw [hfun]
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hterm : ∀ ν, HasFDerivAt (fun w => A ν μ * pd ν f (A *ᵥ w))
      (A ν μ • (fderiv ℝ (pd ν f) (A *ᵥ z)).comp L) z := by
    intro ν
    have h1 : HasFDerivAt (fun w => pd ν f (L w)) ((fderiv ℝ (pd ν f) (L z)).comp L) z :=
      ((pd_differentiable ν hf) (L z)).hasFDerivAt.comp z L.hasFDerivAt
    exact h1.const_mul (A ν μ)
  have hsum : HasFDerivAt (fun w => ∑ ν, A ν μ * pd ν f (A *ᵥ w))
      (∑ ν, A ν μ • (fderiv ℝ (pd ν f) (A *ᵥ z)).comp L) z :=
    HasFDerivAt.fun_sum fun ν _ => hterm ν
  show fderiv ℝ (fun w => ∑ ν, A ν μ * pd ν f (A *ᵥ w)) z (Pi.single μ' 1) = _
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hcol : L (Pi.single μ' (1 : ℝ) : ι → ℝ)
      = ∑ lam, A lam μ' • (Pi.single lam (1 : ℝ) : ι → ℝ) := by
    funext i
    simp [hL, Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  rw [hcol, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [map_smul, smul_eq_mul]
  show _ = A ν μ * A lam μ' * fderiv ℝ (pd ν f) (A *ᵥ z) (Pi.single lam 1)
  ring

end ReciprocalBlockOperator

section ReciprocalBlockPrincipalPart

/-- II.02.C05: the scalar second-order operator `α ∂_u² + β ∂_u ∂_v + γ ∂_v²` with constant
coefficients, on functions of the two variables `u` (index `0`) and `v` (index `1`). -/
noncomputable def secondOrderOperator (α β γ : ℝ) (f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun z => α * pd 0 (pd 0 f) z + β * pd 0 (pd 1 f) z + γ * pd 1 (pd 1 f) z

/-- II.02.C05, the operator under the block: for `f` of class `C²` and the reciprocal block
`(u, v) ↦ (e^σ u, e^{-σ} v)`, the operator `α ∂_u² + β ∂_u ∂_v + γ ∂_v²` applied to `f` composed
with the block is `α e^{2σ} ∂_u² f + β ∂_u ∂_v f + γ e^{-2σ} ∂_v² f` at the image point: the two
squared terms are scaled and the mixed term is kept. -/
theorem operator_under_reciprocal_block (α β γ σ : ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin 2 → ℝ) :
    secondOrderOperator α β γ
        (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
      = α * Real.exp (2 * σ)
          * pd 0 (pd 0 f) ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)
        + β * pd 0 (pd 1 f) ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)
        + γ * Real.exp (-(2 * σ))
          * pd 1 (pd 1 f)
              ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) := by
  have e1 : Real.exp (2 * σ) = Real.exp σ * Real.exp σ := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(2 * σ)) = Real.exp (-σ) * Real.exp (-σ) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
  simp only [secondOrderOperator, pd_pd_comp_mulVec _ f hf, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [e1, e2]
  linear_combination (β * pd 0 (pd 1 f)
    ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)) * e3

/-- II.02.C05: the partial derivatives of half the square of a coordinate. -/
private theorem pd_coordinate_sq (ν μ : Fin 2) :
    pd μ (fun w : Fin 2 → ℝ => w ν ^ 2 / 2) = fun w => if μ = ν then w ν else 0 := by
  funext w
  have h : HasFDerivAt (fun w : Fin 2 → ℝ => w ν ^ 2 / 2)
      (w ν • (ContinuousLinearMap.proj ν : (Fin 2 → ℝ) →L[ℝ] ℝ)) w := by
    have h1 : HasFDerivAt (fun w : Fin 2 → ℝ => w ν)
        (ContinuousLinearMap.proj ν : (Fin 2 → ℝ) →L[ℝ] ℝ) w := hasFDerivAt_apply ν w
    have h2 := (h1.mul h1).const_mul ((1 : ℝ) / 2)
    convert h2 using 1
    · funext w; simp only [Pi.mul_apply]; ring
    · ext v; simp; ring
  show fderiv ℝ (fun w : Fin 2 → ℝ => w ν ^ 2 / 2) w (Pi.single μ 1) = _
  rw [h.fderiv]
  by_cases hμ : μ = ν
  · subst hμ; simp
  · simp [hμ, Ne.symm hμ]

/-- II.02.C05: the partial derivatives of a coordinate or of zero. -/
private theorem pd_coordinate_or_zero (ν μ μ' : Fin 2) (w : Fin 2 → ℝ) :
    pd μ' (fun w : Fin 2 → ℝ => if μ = ν then w ν else 0) w
      = if μ = ν ∧ μ' = ν then 1 else 0 := by
  by_cases hμ : μ = ν
  · simp only [hμ, ite_true, true_and]
    have h : fderiv ℝ (fun w : Fin 2 → ℝ => w ν) w = ContinuousLinearMap.proj ν :=
      (hasFDerivAt_apply ν w).fderiv
    simp only [pd, h]
    by_cases h2 : μ' = ν
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp only [hμ, ite_false, false_and]
    have := congrFun (pd_const μ' (0 : ℝ) (ι := Fin 2)) w
    simpa using this

/-- II.02.C05, from the operator to its coefficients: for `σ ≠ 0`, the operator
`α ∂_u² + β ∂_u ∂_v + γ ∂_v²` with constant coefficients is preserved by the reciprocal block
`(u, v) ↦ (e^σ u, e^{-σ} v)` (it commutes with the composition with the block, on every function
of class `C²`) exactly when `α = 0` and `γ = 0`: it has no squared term in either direction. -/
theorem operator_preserved_iff_no_squared_term (α β γ σ : ℝ) (hσ : σ ≠ 0) :
    (∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 f → ∀ z,
        secondOrderOperator α β γ
          (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
        = secondOrderOperator α β γ f
          ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z))
      ↔ α = 0 ∧ γ = 0 := by
  constructor
  · intro h
    have hsq : ∀ ν : Fin 2, ContDiff ℝ 2 (fun w : Fin 2 → ℝ => w ν ^ 2 / 2) := fun ν =>
      by fun_prop
    have hval : ∀ ν μ μ' : Fin 2, ∀ w : Fin 2 → ℝ,
        pd μ' (pd μ (fun w : Fin 2 → ℝ => w ν ^ 2 / 2)) w = if μ = ν ∧ μ' = ν then 1 else 0 := by
      intro ν μ μ' w
      rw [pd_coordinate_sq, pd_coordinate_or_zero]
    have h0 := h _ (hsq 0) 0
    have h1 := h _ (hsq 1) 0
    rw [operator_under_reciprocal_block α β γ σ _ (hsq 0)] at h0
    rw [operator_under_reciprocal_block α β γ σ _ (hsq 1)] at h1
    simp only [secondOrderOperator, hval] at h0 h1
    norm_num at h0 h1
    have ha : α * Real.exp (-(2 * -σ)) = α := by rw [neg_mul_eq_mul_neg, neg_neg] at *; simpa using h0
    exact principal_part_reciprocal α γ (-σ) (neg_ne_zero.mpr hσ) ha (by simpa using h1)
  · rintro ⟨ha, hg⟩ f hf z
    rw [operator_under_reciprocal_block α β γ σ f hf]
    simp [secondOrderOperator, ha, hg]

/-- II.02.C05, the form of the remaining term: with `u = T + x` and `v = T - x`, for `f` of class
`C²` in `(u, v)` and `g(T, x) = f(T + x, T - x)`, `∂_u ∂_v f = ¼ (∂_T² - ∂_x²) g`; so the
remaining term `β ∂_u ∂_v` is `(β/4)(∂_T² - ∂_x²)`, a multiple of `∂_T² - ∂_x²`. -/
theorem mixed_term_is_wave_operator (β : ℝ) (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (z : Fin 2 → ℝ) :
    secondOrderOperator 0 β 0 f ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)
      = β / 4 * (pd 0 (pd 0 (fun w => f ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w))) z
        - pd 1 (pd 1 (fun w => f ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w))) z) := by
  have hsymm := congrFun (pd_comm (0 : Fin 2) 1 hf) ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)
  simp only [secondOrderOperator, pd_pd_comp_mulVec _ f hf, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (β / 2) * hsymm

end ReciprocalBlockPrincipalPart

/-! ## II.04.X01: no Hamiltonian for the vanishing momentum -/

section VanishingMomentum

/-- II.04.X01, the last clause: for `L = v₁²/2 - V(q₁, q₂)`, with `W₁`, `W₂` the two partial
derivatives of `V`, the momenta are `L_v = (v₁, 0)` and `L_q = (-W₁, -W₂)`. No pair of functions
`Hp`, `Hq` of the pairs `(q, p)` (in particular not the partial derivatives of any function
`H(q, p)` on all pairs) reproduces the equations as in II.04.T01 (2): it is not the case that for
all configurations, rates, momenta and rates of the momenta the pair `p = L_v(q, q̇)`,
`ṗ = L_q(q, q̇)` holds exactly when `q̇ = Hp(q, p)`, `ṗ = -Hq(q, p)`. -/
theorem no_hamiltonian_for_vanishing_momentum (W₁ W₂ : ℝ × ℝ → ℝ) :
    ¬ ∃ Hp Hq : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ, ∀ q v p r : ℝ × ℝ,
      (p = (v.1, (0 : ℝ)) ∧ r = (-W₁ q, -W₂ q)) ↔ (v = Hp q p ∧ r = -Hq q p) := by
  rintro ⟨Hp, Hq, h⟩
  have h0 := (h (0, 0) (0, 0) (0, 0) (-W₁ (0, 0), -W₂ (0, 0))).mp ⟨rfl, rfl⟩
  have h1 := (h (0, 0) (0, 1) (0, 0) (-W₁ (0, 0), -W₂ (0, 0))).mp ⟨rfl, rfl⟩
  have h2 : ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := h0.1.trans h1.1.symm
  have h3 := congrArg Prod.snd h2
  norm_num at h3

end VanishingMomentum

/-! ## II.05.T04 (1) and (2): the bracket in coordinates and constancy along the solutions -/

section BracketAlongSolutions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- II.05.T04: a solution of the canonical equations of `H` on a set `s` of times, in the
coordinates of `n` degrees of freedom: `q̇ᵢ = ∂H/∂pᵢ` and `ṗᵢ = -∂H/∂qᵢ` at every time of `s`. -/
def IsCanonicalSolution (H : (n ⊕ n → ℝ) → ℝ) (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ) : Prop :=
  ∀ t ∈ s, (∀ i, HasDerivAt (fun τ => z τ (Sum.inl i)) (pd (Sum.inr i) H (z t)) t) ∧
    (∀ i, HasDerivAt (fun τ => z τ (Sum.inr i)) (-pd (Sum.inl i) H (z t)) t)

/-- II.05.T04 (1), the rate along a solution, in coordinates: along a solution of the canonical
equations a differentiable observable `F(q, p)` has the rate `{F, H}`, the bracket in coordinates
`∑ᵢ (∂F/∂qᵢ ∂H/∂pᵢ - ∂F/∂pᵢ ∂H/∂qᵢ)`. -/
theorem bracket_is_rate_along_solution (F H : (n ⊕ n → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ) (hz : IsCanonicalSolution H s z) (t : ℝ) (ht : t ∈ s) :
    HasDerivAt (fun τ => F (z τ)) (canonicalBracket F H (z t)) t := by
  set w : n ⊕ n → ℝ := Sum.elim (fun i => pd (Sum.inr i) H (z t))
    (fun i => -pd (Sum.inl i) H (z t)) with hw
  have hzd : HasDerivAt z w t := by
    refine hasDerivAt_pi.mpr fun μ => ?_
    rcases μ with i | i
    · exact (hz t ht).1 i
    · exact (hz t ht).2 i
  have h : HasDerivAt (F ∘ z) (fderiv ℝ F (z t) w) t :=
    ((hF (z t)).hasFDerivAt).comp_hasDerivAt t hzd
  have hsum : fderiv ℝ F (z t) w = canonicalBracket F H (z t) := by
    have hwsum : w = ∑ μ, w μ • (Pi.single μ (1 : ℝ) : n ⊕ n → ℝ) := by
      funext ν
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hwsum, map_sum]
    simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type, canonicalBracket, pd, hw,
      Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hsum]
  exact h

/-- II.05.T04 (1), in coordinates: when a solution of the canonical equations passes through
every point (on some open set of times that contains `0`), a differentiable observable `F(q, p)`
has one value along every solution on every open interval exactly when the bracket in
coordinates `{F, H}` vanishes everywhere. -/
theorem conserved_iff_coordinate_bracket_zero (F H : (n ⊕ n → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (hsol : ∀ x : n ⊕ n → ℝ, ∃ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s ∧ (0 : ℝ) ∈ s ∧
      z 0 = x ∧ IsCanonicalSolution H s z) :
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s, F (z t) = F (z u)) ↔
      ∀ x, canonicalBracket F H x = 0 := by
  constructor
  · intro h x
    obtain ⟨s, z, hs, h0, hzx, hz⟩ := hsol x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs 0 h0
    have hzb : IsCanonicalSolution H (Metric.ball 0 ε) z := fun t ht => hz t (hball ht)
    have hconst := h (Metric.ball 0 ε) z Metric.isOpen_ball
      (convex_ball (0 : ℝ) ε).isPreconnected hzb
    have hd := bracket_is_rate_along_solution F H hF _ z hzb 0 (Metric.mem_ball_self hε)
    have hev : (fun τ => F (z τ)) =ᶠ[𝓝 0] fun _ => F (z 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with τ hτ
      exact hconst τ hτ 0 (Metric.mem_ball_self hε)
    have hd0 : HasDerivAt (fun τ => F (z τ)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (F (z 0))).congr_of_eventuallyEq hev
    rw [← hzx]
    exact hd.unique hd0
  · intro h s z hs hsc hz t ht u hu
    have hd : ∀ τ ∈ s, HasDerivAt (fun τ => F (z τ)) 0 τ := by
      intro τ hτ
      have := bracket_is_rate_along_solution F H hF s z hz τ hτ
      rwa [h (z τ)] at this
    exact hs.is_const_of_deriv_eq_zero hsc
      (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hd τ hτ).deriv) ht hu

/-- II.05.T04 (2), as worded: for observables `F`, `G` and `H` of class `C²` in the coordinates of
`n` degrees of freedom, with a solution of the canonical equations through every point, if `F`
and `G` are constant along every solution, then the bracket `{F, G}` (of class `C¹`, so that
statement 1 applies to it) and the product `F G` are constant along every solution. -/
theorem bracket_and_product_conserved_along_solutions (F G H : (n ⊕ n → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    (hsol : ∀ x : n ⊕ n → ℝ, ∃ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s ∧ (0 : ℝ) ∈ s ∧
      z 0 = x ∧ IsCanonicalSolution H s z)
    (hFc : ∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s, F (z t) = F (z u))
    (hGc : ∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s, G (z t) = G (z u)) :
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsCanonicalSolution H s z →
        ∀ t ∈ s, ∀ u ∈ s, canonicalBracket F G (z t) = canonicalBracket F G (z u)) ∧
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s, F (z t) * G (z t) = F (z u) * G (z u)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have h1 := (conserved_iff_coordinate_bracket_zero F H hFd hsol).mp hFc
  have h2 := (conserved_iff_coordinate_bracket_zero G H hGd hsol).mp hGc
  have hBd : Differentiable ℝ (canonicalBracket F G) := by
    unfold canonicalBracket
    refine Differentiable.fun_sum fun i _ => ?_
    exact ((pd_differentiable _ hF).mul (pd_differentiable _ hG)).sub
      ((pd_differentiable _ hF).mul (pd_differentiable _ hG))
  refine ⟨(conserved_iff_coordinate_bracket_zero (canonicalBracket F G) H hBd hsol).mpr
    (conserved_bracket_class_two F G H hF hG hH h1 h2), ?_⟩
  intro s z hs hsc hz t ht u hu
  rw [hFc s z hs hsc hz t ht u hu, hGc s z hs hsc hz t ht u hu]

end BracketAlongSolutions

/-! ## II.04.T02, II.04.T03 and II.04.T04: stationarity for a Lagrangian of class `C¹` -/

section EulerLagrangeClassOne

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T02 (as used in II.04.T03 and II.04.T04), the formula with the boundary term for `L`
of class `C¹` only: for `L` and the history of class `C¹` such that the momentum `L_v` along the
history is of class `C¹` in the time, and a variation of class `C¹`,
`∫ (L_q η + L_v η̇) dt = ∫ (L_q - d/dt L_v) η dt + [L_v η]` between `t₀` and `t₁`. -/
theorem first_variation_by_parts_class_one (L : E × E × ℝ → ℝ) (hL : ContDiff ℝ 1 L)
    (q η : ℝ → E) (hq : ContDiff ℝ 1 q) (hP : ContDiff ℝ 1 (momentumAlong L q))
    (hη : ContDiff ℝ 1 η) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, fderiv ℝ L (q t, deriv q t, t) (η t, deriv η t, 0)
      = (∫ t in t₀..t₁, (forceAlong L q t - deriv (momentumAlong L q) t) (η t))
        + (momentumAlong L q t₁ (η t₁) - momentumAlong L q t₀ (η t₀)) := by
  have hγ : Continuous (fun t : ℝ => (q t, deriv q t, t)) :=
    hq.continuous.prodMk ((hq.continuous_deriv le_rfl).prodMk continuous_id)
  have hdL : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hQ : Continuous (forceAlong L q) := (hdL.comp hγ).clm_comp continuous_const
  have hP' : Continuous (deriv (momentumAlong L q)) := hP.continuous_deriv le_rfl
  have hηc : Continuous η := hη.continuous
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hder : ∀ t, HasDerivAt (fun s => momentumAlong L q s (η s))
      (deriv (momentumAlong L q) t (η t) + momentumAlong L q t (deriv η t)) t := fun t =>
    ((hP.differentiable one_ne_zero t).hasDerivAt).clm_apply
      ((hη.differentiable one_ne_zero t).hasDerivAt)
  have hc1 : Continuous (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) (η t)) :=
    (hQ.sub hP').clm_apply hηc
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

/-- II.04.T02 (as used in II.04.T03 and II.04.T04), stationarity for `L` of class `C¹` only:
let `L` and the history be of class `C¹` and let the momentum `L_v` along the history be of class
`C¹` in the time. For every order `k ≥ 1`, the first variation vanishes for every variation of
class `Cᵏ` with `η(t₀) = η(t₁) = 0` exactly when the Euler–Lagrange equation `d/dt L_v = L_q`
holds on `[t₀, t₁]`. -/
theorem stationary_iff_euler_lagrange_class_one (L : E × E × ℝ → ℝ) (hL : ContDiff ℝ 1 L)
    (q : ℝ → E) (hq : ContDiff ℝ 1 q) (hP : ContDiff ℝ 1 (momentumAlong L q))
    (k : ℕ) (hk : 1 ≤ k) (t₀ t₁ : ℝ) (h01 : t₀ < t₁) :
    (∀ η : ℝ → E, ContDiff ℝ k η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁, deriv (momentumAlong L q) t = forceAlong L q t := by
  have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hγ : Continuous (fun t : ℝ => (q t, deriv q t, t)) :=
    hq.continuous.prodMk ((hq.continuous_deriv le_rfl).prodMk continuous_id)
  have hdL : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hQ : Continuous (forceAlong L q) := (hdL.comp hγ).clm_comp continuous_const
  have hP' : Continuous (deriv (momentumAlong L q)) := hP.continuous_deriv le_rfl
  have hvar : ∀ η : ℝ → E, ContDiff ℝ k η → η t₀ = 0 → η t₁ = 0 →
      HasDerivAt (fun ε : ℝ => actionOn L t₀ t₁ (fun t => q t + ε • η t))
        (∫ t in t₀..t₁, (forceAlong L q t - deriv (momentumAlong L q) t) (η t)) 0 := by
    intro η hη h0 h1
    have h := action_first_variation L hL q η hq (hη.of_le hk1) t₀ t₁
    rw [first_variation_by_parts_class_one L hL q η hq hP (hη.of_le hk1) t₀ t₁, h0, h1] at h
    simpa using h
  constructor
  · intro hstat t ht
    have hcomp : ∀ e : E, Set.EqOn
        (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) e) (fun _ => (0 : ℝ))
        (Set.Icc t₀ t₁) := by
      intro e
      have hfc : Continuous (fun t => (forceAlong L q t - deriv (momentumAlong L q) t) e) :=
        (hQ.sub hP').clm_apply continuous_const
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo t₀ t₁ →
          (forceAlong L q x - deriv (momentumAlong L q) x) e = 0 := by
        refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hfc.locallyIntegrable.locallyIntegrableOn _) ?_
        intro g hg _ hsupp
        have hg0 : ∀ x, x ∉ Set.Ioo t₀ t₁ → g x = 0 := fun x hx =>
          image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
        have hgk : ContDiff ℝ k g := by exact_mod_cast contDiff_infty.mp hg k
        have hη : ContDiff ℝ k (fun t => g t • e) := hgk.smul contDiff_const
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

end EulerLagrangeClassOne

section NewtonianClassOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.04.T03, as worded, for `V` of class `C¹`: for `L = m |v|²/2 - V(q)` and a history of
class `C²` on `[t₀, t₁]`, `t₀ < t₁`, the action is stationary under the variations of class `C²`
that vanish at the two ends exactly when `m q̈ = -∇V(q)` on `[t₀, t₁]`, written
`m ⟨q̈, e⟩ = -dV(q)[e]` for every vector `e`. (The momentum `m q̇` along the history is of class
`C¹` and `L_q = -∇V(q)` is continuous, which is all the proof of II.04.T02 uses.) -/
theorem newtonian_stationary_iff_class_one (m : ℝ) (V : E → ℝ) (hV : ContDiff ℝ 1 V) (q : ℝ → E)
    (hq : ContDiff ℝ 2 q) (t₀ t₁ : ℝ) (h01 : t₀ < t₁) :
    (∀ η : ℝ → E, ContDiff ℝ 2 η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => actionOn (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1)
          t₀ t₁ (fun t => q t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁, ∀ e : E,
        m * inner ℝ (deriv (deriv q) t) e = -fderiv ℝ V (q t) e := by
  have hLc : ContDiff ℝ 1 (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) := by
    have h1 : ContDiff ℝ 1 (fun z : E × E × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ 1 (fun z : E × E × ℝ => z.1) := contDiff_fst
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
      ((hV.differentiable one_ne_zero) z.1).hasFDerivAt.comp z hasFDerivAt_fst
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
  have hq1 : ContDiff ℝ 1 (deriv q) := ContDiff.deriv' (n := 1) hq
  have hfun : momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q
      = fun t => m • innerSL ℝ (deriv q t) := funext hmom
  have hP : ContDiff ℝ 1 (momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q) := by
    rw [hfun]
    have h1 : ContDiff ℝ 1 (fun t => innerSL ℝ (deriv q t)) :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.comp hq1
    exact h1.const_smul m
  have hq2 : Differentiable ℝ (deriv q) := hq1.differentiable one_ne_zero
  have hmomd : ∀ t, deriv (momentumAlong (fun z : E × E × ℝ => m / 2 * ‖z.2.1‖ ^ 2 - V z.1) q) t
      = m • innerSL ℝ (deriv (deriv q) t) := by
    intro t
    rw [hfun]
    have h1 : HasDerivAt (fun t => innerSL ℝ (deriv q t)) (innerSL ℝ (deriv (deriv q) t)) t :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hq2 t).hasDerivAt
    exact (h1.const_smul m).deriv
  have key := stationary_iff_euler_lagrange_class_one _ hLc q (hq.of_le (by norm_num)) hP 2
    (by norm_num) t₀ t₁ h01
  rw [show ((2 : ℕ) : WithTop ℕ∞) = 2 from rfl] at key
  rw [key]
  constructor
  · intro h t ht e
    have := congrArg (fun f : E →L[ℝ] ℝ => f e) (h t ht)
    simp only [hmomd, hforce] at this
    simpa using this
  · intro h t ht
    rw [hmomd, hforce]
    refine ContinuousLinearMap.ext fun e => ?_
    simpa using h t ht e

end NewtonianClassOne

section PairActionClassOne

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T04: for `H` and the pair history of class `C¹`, the integrand `p q̇ - H` is of class `C¹`, its momentum along the history is `p` on the rates of the position, its force is `δp q̇ - dH(δq, δp, 0)`, and the momentum along the history is of class `C¹` with the rate `ṗ`. -/
private theorem pair_parts (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (z : ℝ → E × (E →L[ℝ] ℝ)) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (pairLagrangian H) ∧
    (∀ t, momentumAlong (pairLagrangian H) z t
      = (z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))) ∧
    (∀ t (η : E × (E →L[ℝ] ℝ)), forceAlong (pairLagrangian H) z t η
      = η.2 (deriv z t).1 - fderiv ℝ H ((z t).1, (z t).2, t) (η.1, η.2, 0)) ∧
    ContDiff ℝ 1 (momentumAlong (pairLagrangian H) z) ∧
    (∀ t, deriv (momentumAlong (pairLagrangian H) z) t
      = (deriv z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))) := by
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
  have hL : ContDiff ℝ 1 (pairLagrangian H) := by
    rw [hLeq]
    exact (c.contDiff.clm_apply u.contDiff).sub (hH.comp g.contDiff)
  have hfd : ∀ w, HasFDerivAt (pairLagrangian H)
      ((c w).comp u + c.flip (u w) - (fderiv ℝ H (g w)).comp g) w := by
    intro w
    rw [hLeq]
    exact (c.hasFDerivAt.clm_apply u.hasFDerivAt).sub
      (((hH.differentiable one_ne_zero) (g w)).hasFDerivAt.comp w g.hasFDerivAt)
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
  have hzd : Differentiable ℝ z := hz.differentiable one_ne_zero
  have hfun : momentumAlong (pairLagrangian H) z
      = fun t => (z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := funext hmom
  have hP : ContDiff ℝ 1 (momentumAlong (pairLagrangian H) z) := by
    rw [hfun]
    exact (contDiff_snd.comp hz).clm_comp contDiff_const
  have hmomd : ∀ t, deriv (momentumAlong (pairLagrangian H) z) t
      = (deriv z t).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := by
    intro t
    rw [hfun]
    have h1 : HasDerivAt (fun t => (z t).2) (deriv z t).2 t := (hzd t).hasDerivAt.snd
    have h2 := h1.clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)))
    rw [h2.deriv]
    simp
  exact ⟨hL, hmom, hforce, hP, hmomd⟩

/-- II.04.T04, the displayed formula: for `H` of class `C¹`, a pair history `z = (q, p)` of class
`C¹` and a variation `(δq, δp)` of class `C¹` (no condition at the end points), the action
functional of pairs along `z + ε (δq, δp)` is differentiable in `ε` at zero, with derivative
`∫ [δp (q̇ - ∂_p H) - δq (ṗ + ∂_q H)] dt + [p δq]` between `t₀` and `t₁`; here
`δp ∂_p H = dH(0, δp, 0)` and `δq ∂_q H = dH(δq, 0, 0)`. -/
theorem pair_action_first_variation (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (z η : ℝ → E × (E →L[ℝ] ℝ)) (hz : ContDiff ℝ 1 z) (hη : ContDiff ℝ 1 η) (t₀ t₁ : ℝ) :
    HasDerivAt (fun ε : ℝ => actionOn (pairLagrangian H) t₀ t₁ (fun t => z t + ε • η t))
      ((∫ t in t₀..t₁, (((η t).2 (deriv z t).1 - fderiv ℝ H ((z t).1, (z t).2, t) (0, (η t).2, 0))
          - ((deriv z t).2 (η t).1 + fderiv ℝ H ((z t).1, (z t).2, t) ((η t).1, 0, 0))))
        + ((z t₁).2 (η t₁).1 - (z t₀).2 (η t₀).1)) 0 := by
  obtain ⟨hL, hmom, hforce, hP, hmomd⟩ := pair_parts H hH z hz
  have h := action_first_variation (pairLagrangian H) hL z η hz hη t₀ t₁
  rw [first_variation_by_parts_class_one (pairLagrangian H) hL z η hz hP hη t₀ t₁] at h
  convert h using 2
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_apply, hforce, hmomd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst']
    have hsplit : fderiv ℝ H ((z t).1, (z t).2, t) ((η t).1, (η t).2, 0)
        = fderiv ℝ H ((z t).1, (z t).2, t) ((η t).1, 0, 0)
          + fderiv ℝ H ((z t).1, (z t).2, t) (0, (η t).2, 0) := by
      rw [← map_add]
      simp
    rw [hsplit]; ring
  · simp [hmom]

/-- II.04.T04, stationarity for `H` of class `C¹`: for `H` of class `C¹` and a pair history
`z = (q, p)` of class `C¹` on `[t₀, t₁]`, `t₀ < t₁`, the first variation of `∫ (p q̇ - H) dt`
vanishes for all variations `(δq, δp)` of class `C¹` with `δq = 0` at the two end points (`δp`
free) exactly when the canonical equations hold on `[t₀, t₁]`: `q̇ = ∂_p H` (tested on every
functional `π`: `π(q̇) = dH(0, π, 0)`) and `ṗ = -∂_q H`. No Legendre map is used. -/
theorem pair_action_stationary_iff_class_one (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ)
    (hH : ContDiff ℝ 1 H) (z : ℝ → E × (E →L[ℝ] ℝ)) (hz : ContDiff ℝ 1 z) (t₀ t₁ : ℝ)
    (h01 : t₀ < t₁) :
    (∀ η : ℝ → E × (E →L[ℝ] ℝ), ContDiff ℝ 1 η → (η t₀).1 = 0 → (η t₁).1 = 0 →
        HasDerivAt (fun ε : ℝ => actionOn (pairLagrangian H) t₀ t₁ (fun t => z t + ε • η t)) 0 0)
      ↔ ∀ t ∈ Set.Icc t₀ t₁,
        (∀ π : E →L[ℝ] ℝ, π (deriv z t).1 = fderiv ℝ H ((z t).1, (z t).2, t) (0, π, 0)) ∧
        (∀ e : E, (deriv z t).2 e = -fderiv ℝ H ((z t).1, (z t).2, t) (e, 0, 0)) := by
  obtain ⟨hL, hmom, hforce, hP, hmomd⟩ := pair_parts H hH z hz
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
    have key := stationary_iff_euler_lagrange_class_one (pairLagrangian H) hL z hz hP 1 le_rfl
      t₀ t₁ h01
    refine key.mp ?_ t ht
    intro η hη h0 h1
    exact hstat η (by exact_mod_cast hη) (by rw [h0]; rfl) (by rw [h1]; rfl)
  · intro hcan η hη h0 h1
    have h := action_first_variation (pairLagrangian H) hL z η hz hη t₀ t₁
    rw [first_variation_by_parts_class_one (pairLagrangian H) hL z η hz hP hη t₀ t₁] at h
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

end PairActionClassOne

/-! ## II.04.T05: the chain rule for several degrees of freedom and the flow on the graph -/

section HamiltonJacobiSeveral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- II.04.T05: the momentum `p = ∂_q s(q, t)` of the graph of a function `s` of the configuration
and the time, as a functional on rates. -/
noncomputable def graphMomentum (s : E × ℝ → ℝ) (q : E) (t : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ s (q, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- II.04.T05: the Hamilton–Jacobi expression `∂_t s + H(q, ∂_q s, t)`. -/
noncomputable def hamiltonJacobiExpression (s : E × ℝ → ℝ) (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ)
    (q : E) (t : ℝ) : ℝ :=
  fderiv ℝ s (q, t) (0, 1) + H (q, graphMomentum s q t, t)

/-- II.04.T05: the derivatives of the momentum `∂_q s` of the graph in the configuration, in the time and jointly, the derivative of `∂_t s` in the configuration, and the symmetry of the second derivative of `s`. -/
private theorem graph_parts (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s) (q : E) (t : ℝ) :
    HasFDerivAt (fun x => graphMomentum s x t)
      ((((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).comp
        (fderiv ℝ (fderiv ℝ s) (q, t))).comp (ContinuousLinearMap.inl ℝ E ℝ)) q ∧
    HasDerivAt (fun τ => graphMomentum s q τ)
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ))
        (fderiv ℝ (fderiv ℝ s) (q, t) (0, 1))) t ∧
    HasFDerivAt (fun z : E × ℝ => graphMomentum s z.1 z.2)
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).comp
        (fderiv ℝ (fderiv ℝ s) (q, t))) (q, t) ∧
    HasFDerivAt (fun x => fderiv ℝ s (x, t) (0, 1))
      (((fderiv ℝ (fderiv ℝ s) (q, t)).flip (0, 1)).comp (ContinuousLinearMap.inl ℝ E ℝ)) q ∧
    ∀ a b : E × ℝ, fderiv ℝ (fderiv ℝ s) (q, t) a b = fderiv ℝ (fderiv ℝ s) (q, t) b a := by
  set K : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ) with hK
  have hSd : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) (q, t)) (q, t) :=
    (((hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (q, t)).hasFDerivAt
  have hjoint : HasFDerivAt (fun z : E × ℝ => K (fderiv ℝ s z))
      (K.comp (fderiv ℝ (fderiv ℝ s) (q, t))) (q, t) := K.hasFDerivAt.comp (q, t) hSd
  have hinl : HasFDerivAt (fun x : E => ((x, t) : E × ℝ)) (ContinuousLinearMap.inl ℝ E ℝ) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const t q)
  have hinr : HasDerivAt (fun τ : ℝ => ((q, τ) : E × ℝ)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
  refine ⟨?_, ?_, hjoint, ?_, ?_⟩
  · exact hjoint.comp q hinl
  · exact hjoint.comp_hasDerivAt t hinr
  · have h1 : HasFDerivAt (fun x : E => fderiv ℝ s (x, t))
        ((fderiv ℝ (fderiv ℝ s) (q, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) q :=
      hSd.comp q hinl
    have h2 := h1.clm_apply (hasFDerivAt_const ((0, 1) : E × ℝ) q)
    convert h2 using 1
    ext e
    simp
  · exact fun a b => (hs.contDiffAt.isSymmSndFDerivAt (by simp)) a b

/-- II.04.T05, the chain rule for several degrees of freedom: for `s` of class `C²` and `H`
differentiable at the point `(q, ∂_q s, t)`, the function `q ↦ H(q, ∂_q s(q, t), t)` has the
derivative `H_q + H_p ∂_q² s`: on a vector `e`, `dH(e, 0, 0) + dH(0, ∂_q(∂_q s)[e], 0)`. -/
theorem hamilton_jacobi_chain_rule_several (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (q : E) (t : ℝ)
    (hH : DifferentiableAt ℝ H (q, graphMomentum s q t, t)) :
    DifferentiableAt ℝ (fun x => H (x, graphMomentum s x t, t)) q ∧
    ∀ e : E, fderiv ℝ (fun x => H (x, graphMomentum s x t, t)) q e
      = fderiv ℝ H (q, graphMomentum s q t, t) (e, 0, 0)
        + fderiv ℝ H (q, graphMomentum s q t, t)
            (0, fderiv ℝ (fun x => graphMomentum s x t) q e, 0) := by
  obtain ⟨hp, -, -, -, -⟩ := graph_parts s hs q t
  have hg : HasFDerivAt (fun x : E => ((x, graphMomentum s x t, t) : E × (E →L[ℝ] ℝ) × ℝ))
      ((ContinuousLinearMap.id ℝ E).prod
        ((fderiv ℝ (fun x => graphMomentum s x t) q).prod (0 : E →L[ℝ] ℝ))) q := by
    rw [hp.fderiv]
    exact (hasFDerivAt_id q).prodMk (hp.prodMk (hasFDerivAt_const t q))
  have h := hH.hasFDerivAt.comp q hg
  refine ⟨h.differentiableAt, fun e => ?_⟩
  have h' : fderiv ℝ (fun x => H (x, graphMomentum s x t, t)) q = _ := h.fderiv
  rw [h', ← map_add]
  simp

/-- II.04.T05, the gradient of the Hamilton–Jacobi expression, for several degrees of freedom:
for `s` of class `C²` and `H` differentiable at `(q, ∂_q s, t)`, the derivative in `q` of
`∂_t s + H(q, ∂_q s, t)` is `∂_t ∂_q s + H_q + H_p ∂_q² s`: on a vector `e`,
`∂_t(∂_q s)[e] + dH(e, 0, 0) + dH(0, ∂_q(∂_q s)[e], 0)`. The interchange of the derivatives in
the time and in the configuration is part of the proof. -/
theorem hamilton_jacobi_gradient_several (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (q : E) (t : ℝ)
    (hH : DifferentiableAt ℝ H (q, graphMomentum s q t, t)) (e : E) :
    fderiv ℝ (fun x => hamiltonJacobiExpression s H x t) q e
      = deriv (fun τ => graphMomentum s q τ) t e
        + fderiv ℝ H (q, graphMomentum s q t, t) (e, 0, 0)
        + fderiv ℝ H (q, graphMomentum s q t, t)
            (0, fderiv ℝ (fun x => graphMomentum s x t) q e, 0) := by
  obtain ⟨-, hpt, -, hst, hsymm⟩ := graph_parts s hs q t
  obtain ⟨hd, hchain⟩ := hamilton_jacobi_chain_rule_several s hs H q t hH
  have hsum : HasFDerivAt (fun x => hamiltonJacobiExpression s H x t)
      (((fderiv ℝ (fderiv ℝ s) (q, t)).flip (0, 1)).comp (ContinuousLinearMap.inl ℝ E ℝ)
        + fderiv ℝ (fun x => H (x, graphMomentum s x t, t)) q) q := hst.add hd.hasFDerivAt
  rw [hsum.fderiv, hpt.deriv, add_apply, hchain e]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.compL_apply]
  rw [hsymm (e, 0) (0, 1)]
  ring

/-- II.04.T05, the flow on the graph: let `s` be of class `C²`, `H` differentiable at the point
considered, and let `(q, P)` satisfy the canonical equations at the time `t` (`q̇ = ∂_p H`, tested
on every functional `π`: `π(q̇) = dH(0, π, 0)`; `Ṗ = -∂_q H`), at a point of the graph,
`P(t) = ∂_q s(q(t), t)`. Then the distance `P - ∂_q s(q, ·)` of the solution from the graph has
at `t` the rate `-∂_q [∂_t s + H(q, ∂_q s, t)]`. Hence at a point of the graph the flow is
tangent to the graph (the identity `Ṗ = ∂_t ∂_q s + ∂_q² s q̇` of the proof holds) exactly when
the Hamilton–Jacobi expression has no gradient there. -/
theorem graph_rate_under_flow (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (q : ℝ → E) (P : ℝ → E →L[ℝ] ℝ) (t : ℝ) (v : E)
    (r : E →L[ℝ] ℝ) (hq : HasDerivAt q v t) (hP : HasDerivAt P r t)
    (hgraph : P t = graphMomentum s (q t) t)
    (hH : DifferentiableAt ℝ H (q t, P t, t))
    (hcan₁ : ∀ π : E →L[ℝ] ℝ, π v = fderiv ℝ H (q t, P t, t) (0, π, 0))
    (hcan₂ : ∀ e : E, r e = -fderiv ℝ H (q t, P t, t) (e, 0, 0)) :
    (∃ D : E →L[ℝ] ℝ, HasDerivAt (fun τ => P τ - graphMomentum s (q τ) τ) D t ∧
      ∀ e : E, D e = -fderiv ℝ (fun x => hamiltonJacobiExpression s H x t) (q t) e) ∧
    (HasDerivAt (fun τ => P τ - graphMomentum s (q τ) τ) 0 t ↔
      fderiv ℝ (fun x => hamiltonJacobiExpression s H x t) (q t) = 0) := by
  obtain ⟨hpx, hpt, hjoint, -, hsymm⟩ := graph_parts s hs (q t) t
  have hcurve : HasDerivAt (fun τ : ℝ => ((q τ, τ) : E × ℝ)) (v, (1 : ℝ)) t :=
    hq.prodMk (hasDerivAt_id t)
  have hpath : HasDerivAt (fun τ => graphMomentum s (q τ) τ)
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ))
        (fderiv ℝ (fderiv ℝ s) (q t, t) (v, 1))) t := by
    have hj : HasFDerivAt (fun z : E × ℝ => graphMomentum s z.1 z.2)
        (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).comp
          (fderiv ℝ (fderiv ℝ s) (q t, t))) ((fun τ : ℝ => ((q τ, τ) : E × ℝ)) t) := hjoint
    exact HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => ((q τ, τ) : E × ℝ)) t hj hcurve
  have hdiff := hP.sub hpath
  have hH' : DifferentiableAt ℝ H (q t, graphMomentum s (q t) t, t) := by rw [← hgraph]; exact hH
  have hval : ∀ e : E, (r - ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)) (fderiv ℝ (fderiv ℝ s) (q t, t) (v, 1))) e
      = -fderiv ℝ (fun x => hamiltonJacobiExpression s H x t) (q t) e := by
    intro e
    rw [hamilton_jacobi_gradient_several s hs H (q t) t hH' e, hpt.deriv, hpx.fderiv, ← hgraph]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.compL_apply]
    rw [hcan₂ e, ← hcan₁, hsymm (v, 1) (e, 0)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hsplit : ((v, (1 : ℝ)) : E × ℝ) = (v, 0) + (0, 1) := by simp
    rw [hsplit, map_add, hsymm (e, 0) (0, 1)]
    ring
  refine ⟨⟨_, hdiff, hval⟩, ?_⟩
  constructor
  · intro h0
    have heq := hdiff.unique h0
    refine ContinuousLinearMap.ext fun e => ?_
    have := hval e
    rw [heq] at this
    simpa using this.symm
  · intro h0
    have heq : (r - ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)) (fderiv ℝ (fderiv ℝ s) (q t, t) (v, 1))) = 0 := by
      refine ContinuousLinearMap.ext fun e => ?_
      rw [hval e, h0]; simp
    rw [heq] at hdiff
    exact hdiff

end HamiltonJacobiSeveral

/-! ## II.06.T03: the change of the functional on a box of time and space -/

section RepresentationChangeOnBox

open MeasureTheory

/-- II.06.T03, the boundary term, for a box: let the region be a box `[lo, hi]` of time and
space, `ρ` and `C` of class `C¹` and `χ` of class `C²`, with no condition on the support of `χ`.
Under `a → a + ∇χ`, `ψ → ψ - ∂ₜχ` the functional over the box changes by
`-γ ∫ χ (∂ₜρ + ∇·C)` plus `γ` times a boundary term: the sum over the four directions of the
integral of `χ J_μ` over the upper face minus that over the lower face, with `J = (ρ, C)`. (The
case of a box of the divergence theorem on a region of time and space.) -/
theorem functional_change_on_box (ρs H γ : ℝ) (ρ : SpaceTime → ℝ)
    (C M a : Fin 3 → SpaceTime → ℝ) (ψ χ : SpaceTime → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (hψ : Differentiable ℝ ψ) (hρ : ContDiff ℝ 1 ρ) (hC : ∀ i, ContDiff ℝ 1 (C i))
    (hχ : ContDiff ℝ 2 χ) (lo hi : SpaceTime) (hle : lo ≤ hi) :
    ∫ x in Set.Icc lo hi, (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
          (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x)
      = -γ * (∫ x in Set.Icc lo hi, χ x * (dTime ρ x + fieldDiv C x))
        + γ * ∑ μ : Fin 4,
          ((∫ y in Set.Icc (lo ∘ μ.succAbove) (hi ∘ μ.succAbove),
              χ (μ.insertNth (hi μ) y) * (Fin.cons ρ C : Fin 4 → SpaceTime → ℝ) μ
                (μ.insertNth (hi μ) y))
            - ∫ y in Set.Icc (lo ∘ μ.succAbove) (hi ∘ μ.succAbove),
              χ (μ.insertNth (lo μ) y) * (Fin.cons ρ C : Fin 4 → SpaceTime → ℝ) μ
                (μ.insertNth (lo μ) y)) := by
  set J : Fin 4 → SpaceTime → ℝ := Fin.cons ρ C with hJ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hJc : ∀ μ, ContDiff ℝ 1 (J μ) := by
    intro μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact hρ
    · exact hC i
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (a := lo) (b := hi) hle
    (fun μ x => χ x * J μ x)
    (fun μ x => χ x • fderiv ℝ (J μ) x + J μ x • fderiv ℝ χ x) ∅ Set.countable_empty
    (fun μ => (hχ1.continuous.mul (hJc μ).continuous).continuousOn)
    (fun x _ μ => ((hχ1.differentiable one_ne_zero x).hasFDerivAt).mul
      (((hJc μ).differentiable one_ne_zero x).hasFDerivAt))
    (by
      refine Continuous.integrableOn_Icc ?_
      refine continuous_finsetSum _ fun μ _ => ?_
      have h1 : Continuous fun x => fderiv ℝ (J μ) x (Pi.single μ 1) := pd_continuous μ (hJc μ)
      have h2 : Continuous fun x => fderiv ℝ χ x (Pi.single μ 1) := pd_continuous μ hχ1
      have : Continuous fun x => χ x * fderiv ℝ (J μ) x (Pi.single μ 1)
          + J μ x * fderiv ℝ χ x (Pi.single μ 1) :=
        (hχ1.continuous.mul h1).add ((hJc μ).continuous.mul h2)
      convert this using 1)
  have hcont : Continuous (fun x => χ x * (dTime ρ x + fieldDiv C x)) := by
    have c1 : Continuous (dTime ρ) := pd_continuous _ hρ
    have c2 : Continuous (fieldDiv C) := by
      rw [fieldDiv_def]
      exact ((pd_continuous _ (hC 0)).add (pd_continuous _ (hC 1))).add (pd_continuous _ (hC 2))
    exact hχ1.continuous.mul (c1.add c2)
  have hpoint : ∀ x, fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
        (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x
      = -γ * (χ x * (dTime ρ x + fieldDiv C x))
        + γ * ∑ μ : Fin 4, (χ x • fderiv ℝ (J μ) x + J μ x • fderiv ℝ χ x) (Pi.single μ 1) := by
    intro x
    rw [lagrangian_change_under_representation ρs H γ ρ C M a ψ χ ha hψ hχ x]
    have ed : fieldDiv C x = pd (Fin.succ 0) (C 0) x + pd (Fin.succ 1) (C 1) x
        + pd (Fin.succ 2) (C 2) x := rfl
    have et : dTime ρ x = pd 0 ρ x := rfl
    have e0 : dTime χ x = pd 0 χ x := rfl
    have es : ∀ i : Fin 3, dSpace i χ x = pd i.succ χ x := fun i => rfl
    rw [ed, et, e0, es 0, es 1, es 2, Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [hJ, Fin.cons_zero, Fin.cons_succ, add_apply, smul_apply, smul_eq_mul, pd]
    ring
  simp only [hpoint]
  have hsumc : Continuous fun x =>
      ∑ μ : Fin 4, (χ x • fderiv ℝ (J μ) x + J μ x • fderiv ℝ χ x) (Pi.single μ 1) := by
    refine continuous_finsetSum _ fun μ _ => ?_
    have h1 : Continuous fun x => fderiv ℝ (J μ) x (Pi.single μ 1) := pd_continuous μ (hJc μ)
    have h2 : Continuous fun x => fderiv ℝ χ x (Pi.single μ 1) := pd_continuous μ hχ1
    have : Continuous fun x => χ x * fderiv ℝ (J μ) x (Pi.single μ 1)
        + J μ x * fderiv ℝ χ x (Pi.single μ 1) :=
      (hχ1.continuous.mul h1).add ((hJc μ).continuous.mul h2)
    convert this using 1
  rw [integral_add ((hcont.const_mul (-γ)).integrableOn_Icc)
    ((hsumc.const_mul γ).integrableOn_Icc), integral_const_mul, integral_const_mul, hdiv]

/-- II.06.T03, a function `χ` that vanishes on the boundary of the box: under the conditions of
`functional_change_on_box`, if `χ` vanishes on the faces of the box, the boundary term is zero
and the functional over the box changes by `-γ ∫ χ (∂ₜρ + ∇·C)`; under continuity it is
unchanged. Compact support of `χ` is not assumed. -/
theorem functional_change_on_box_vanishing_boundary (ρs H γ : ℝ) (ρ : SpaceTime → ℝ)
    (C M a : Fin 3 → SpaceTime → ℝ) (ψ χ : SpaceTime → ℝ) (ha : ∀ i, Differentiable ℝ (a i))
    (hψ : Differentiable ℝ ψ) (hρ : ContDiff ℝ 1 ρ) (hC : ∀ i, ContDiff ℝ 1 (C i))
    (hχ : ContDiff ℝ 2 χ) (lo hi : SpaceTime) (hle : lo ≤ hi)
    (hb : ∀ x ∈ Set.Icc lo hi, (∃ μ, x μ = lo μ ∨ x μ = hi μ) → χ x = 0) :
    (∫ x in Set.Icc lo hi, (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
          (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x)
      = -γ * (∫ x in Set.Icc lo hi, χ x * (dTime ρ x + fieldDiv C x))) ∧
    ((∀ x, dTime ρ x + fieldDiv C x = 0) →
      ∫ x in Set.Icc lo hi, (fieldLagrangian ρs H γ ρ C M (fun j y => a j y + dSpace j χ y)
          (fun y => ψ y - dTime χ y) x - fieldLagrangian ρs H γ ρ C M a ψ x) = 0) := by
  have hface : ∀ (μ : Fin 4) (c : ℝ), (c = lo μ ∨ c = hi μ) →
      ∫ y in Set.Icc (lo ∘ μ.succAbove) (hi ∘ μ.succAbove),
        χ (μ.insertNth c y) * (Fin.cons ρ C : Fin 4 → SpaceTime → ℝ) μ (μ.insertNth c y) = 0 := by
    intro μ c hc
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hmem : (μ.insertNth c y : SpaceTime) ∈ Set.Icc lo hi := by
      constructor
      · intro ν
        refine Fin.succAboveCases μ ?_ (fun j => ?_) ν
        · simp only [Fin.insertNth_apply_same]
          rcases hc with h | h
          · rw [h]
          · rw [h]; exact hle μ
        · simp only [Fin.insertNth_apply_succAbove]; exact hy.1 j
      · intro ν
        refine Fin.succAboveCases μ ?_ (fun j => ?_) ν
        · simp only [Fin.insertNth_apply_same]
          rcases hc with h | h
          · rw [h]; exact hle μ
          · rw [h]
        · simp only [Fin.insertNth_apply_succAbove]; exact hy.2 j
    have hz : χ (μ.insertNth c y) = 0 :=
      hb _ hmem ⟨μ, by simpa only [Fin.insertNth_apply_same] using hc⟩
    rw [hz, zero_mul]
  have hmain := functional_change_on_box ρs H γ ρ C M a ψ χ ha hψ hρ hC hχ lo hi hle
  have hzero : ∑ μ : Fin 4,
      ((∫ y in Set.Icc (lo ∘ μ.succAbove) (hi ∘ μ.succAbove),
          χ (μ.insertNth (hi μ) y) * (Fin.cons ρ C : Fin 4 → SpaceTime → ℝ) μ
            (μ.insertNth (hi μ) y))
        - ∫ y in Set.Icc (lo ∘ μ.succAbove) (hi ∘ μ.succAbove),
          χ (μ.insertNth (lo μ) y) * (Fin.cons ρ C : Fin 4 → SpaceTime → ℝ) μ
            (μ.insertNth (lo μ) y)) = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hface μ (hi μ) (Or.inr rfl), hface μ (lo μ) (Or.inl rfl), sub_zero]
  rw [hzero, mul_zero, add_zero] at hmain
  refine ⟨hmain, fun hcont => ?_⟩
  rw [hmain]
  simp only [hcont, mul_zero, integral_zero]

end RepresentationChangeOnBox

/-! ## II.06.C02: plane waves whose components have different phases -/

section PhasedWaves

/-- II.06.C02: the plane wave with wave vector `k` and frequency `ω` whose components have
arbitrary amplitudes and phases, `Aᵢ cos (k·r - ω t) + Sᵢ sin (k·r - ω t)`, that is the real part
of `(Aᵢ - i Sᵢ) e^{i (k·r - ω t)}` (a complex amplitude). -/
noncomputable def phasedWave (A S k : Fin 3 → ℝ) (ω : ℝ) : Fin 3 → SpaceTime → ℝ :=
  fun i x => A i * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
    + S i * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)

/-- II.06.C02: with a vanishing part in the sine the wave is the plane wave of one phase. -/
theorem phasedWave_zero_sine (A k : Fin 3 → ℝ) (ω : ℝ) :
    phasedWave A 0 k ω = planeWave A k ω := by
  funext i x; simp [phasedWave, planeWave]

/-- II.06.C02: the partial derivatives of a plane wave with phases. -/
theorem pd_phasedWave (A S k : Fin 3 → ℝ) (ω : ℝ) (i : Fin 3) (μ : Fin 4) (x : SpaceTime) :
    pd μ (phasedWave A S k ω i) x
      = (S i * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
          - A i * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0))
        * (k 0 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 1 + k 1 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 2
          + k 2 * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 3 - ω * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) 0) := by
  have hφ : HasFDerivAt (fun y : SpaceTime => k 0 * y 1 + k 1 * y 2 + k 2 * y 3 - ω * y 0)
      (k 0 • (ContinuousLinearMap.proj 1 : SpaceTime →L[ℝ] ℝ)
        + k 1 • (ContinuousLinearMap.proj 2 : SpaceTime →L[ℝ] ℝ)
        + k 2 • (ContinuousLinearMap.proj 3 : SpaceTime →L[ℝ] ℝ)
        - ω • (ContinuousLinearMap.proj 0 : SpaceTime →L[ℝ] ℝ)) x :=
    ((((hasFDerivAt_apply 1 x).const_mul (k 0)).add ((hasFDerivAt_apply 2 x).const_mul (k 1))).add
      ((hasFDerivAt_apply 3 x).const_mul (k 2))).sub ((hasFDerivAt_apply 0 x).const_mul ω)
  have h := ((hφ.cos).const_mul (A i)).add ((hφ.sin).const_mul (S i))
  have hf : fderiv ℝ (phasedWave A S k ω i) x = _ := h.fderiv
  simp only [pd, hf]
  simp
  ring

/-- II.06.C02, plane waves with phases as fields: for the waves
`E = E_c cos θ + E_s sin θ` and `B = B_c cos θ + B_s sin θ`, `θ = k·r - ω t`, whose components
have arbitrary phases, the four source-free equations `∇·E = 0`, `∇·B = 0`, `∇×E = -∂ₜB`,
`∇×B = ε_s κ ∂ₜE` hold at every point of time and space exactly when the part in the cosine and
the part in the sine satisfy the four amplitude equations separately: `k·E = 0`, `k·B = 0`,
`k × E = ω B`, `k × B = -ε_s κ ω E` for `(E_c, B_c)` and for `(E_s, B_s)`. (For `k = 0 = ω` the
wave is the constant field `E_c`, `B_c` and the amplitude equations hold identically.) -/
theorem phased_wave_equations_iff_amplitudes (εκ ω : ℝ) (k Ec Es Bc Bs : Fin 3 → ℝ) :
    ((∀ x, fieldDiv (phasedWave Ec Es k ω) x = 0) ∧ (∀ x, fieldDiv (phasedWave Bc Bs k ω) x = 0) ∧
      (∀ i x, fieldCurl (phasedWave Ec Es k ω) i x = -dTime (phasedWave Bc Bs k ω i) x) ∧
      (∀ i x, fieldCurl (phasedWave Bc Bs k ω) i x = εκ * dTime (phasedWave Ec Es k ω i) x))
      ↔ ((k ⬝ᵥ Ec = 0 ∧ k ⬝ᵥ Bc = 0 ∧ k ⨯₃ Ec = ω • Bc ∧ k ⨯₃ Bc = -(εκ * ω) • Ec) ∧
        (k ⬝ᵥ Es = 0 ∧ k ⬝ᵥ Bs = 0 ∧ k ⨯₃ Es = ω • Bs ∧ k ⨯₃ Bs = -(εκ * ω) • Es)) := by
  have hdot : ∀ u w : Fin 3 → ℝ, u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := fun u w => by
    simp [dotProduct, Fin.sum_univ_three]
  have hT : ∀ (A S : Fin 3 → ℝ) (i : Fin 3) (x : SpaceTime), dTime (phasedWave A S k ω i) x
      = -(ω * (S i * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
          - A i * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0))) := by
    intro A S i x
    simp only [dTime, pd_phasedWave]
    simp
    ring
  have hS : ∀ (A S : Fin 3 → ℝ) (i j : Fin 3) (x : SpaceTime), dSpace j (phasedWave A S k ω i) x
      = k j * (S i * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
          - A i * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)) := by
    intro A S i j x
    simp only [dSpace, pd_phasedWave]
    fin_cases j <;> simp <;> ring
  have hdiv : ∀ (A S : Fin 3 → ℝ) (x : SpaceTime), fieldDiv (phasedWave A S k ω) x
      = (k 0 * S 0 + k 1 * S 1 + k 2 * S 2)
          * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
        - (k 0 * A 0 + k 1 * A 1 + k 2 * A 2)
          * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
    intro A S x
    rw [fieldDiv_def]; simp only [hS]; ring
  have hcurl0 : ∀ (A S : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (phasedWave A S k ω) 0 x
      = (k 1 * S 2 - k 2 * S 1) * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
        - (k 1 * A 2 - k 2 * A 1) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
    intro A S x
    rw [fieldCurl_zero]; simp only [hS]; ring
  have hcurl1 : ∀ (A S : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (phasedWave A S k ω) 1 x
      = (k 2 * S 0 - k 0 * S 2) * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
        - (k 2 * A 0 - k 0 * A 2) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
    intro A S x
    rw [fieldCurl_one]; simp only [hS]; ring
  have hcurl2 : ∀ (A S : Fin 3 → ℝ) (x : SpaceTime), fieldCurl (phasedWave A S k ω) 2 x
      = (k 0 * S 1 - k 1 * S 0) * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0)
        - (k 0 * A 1 - k 1 * A 0) * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
    intro A S x
    rw [fieldCurl_two]; simp only [hS]; ring
  have hcomp : ∀ (A B : Fin 3 → ℝ),
      (k ⬝ᵥ A = 0 ∧ k ⬝ᵥ B = 0 ∧ k ⨯₃ A = ω • B ∧ k ⨯₃ B = -(εκ * ω) • A) ↔
      ((k 0 * A 0 + k 1 * A 1 + k 2 * A 2 = 0)
        ∧ (k 0 * B 0 + k 1 * B 1 + k 2 * B 2 = 0)
        ∧ (k 1 * A 2 - k 2 * A 1 = ω * B 0 ∧ k 2 * A 0 - k 0 * A 2 = ω * B 1
          ∧ k 0 * A 1 - k 1 * A 0 = ω * B 2)
        ∧ (k 1 * B 2 - k 2 * B 1 = -(εκ * ω) * A 0 ∧ k 2 * B 0 - k 0 * B 2 = -(εκ * ω) * A 1
          ∧ k 0 * B 1 - k 1 * B 0 = -(εκ * ω) * A 2)) := by
    intro A B
    rw [hdot, hdot, cross_eq_iff_components, cross_eq_iff_components]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hcomp, hcomp]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hz : k = 0 ∧ ω = 0
    · obtain ⟨hk, hω⟩ := hz
      have hk0 : k 0 = 0 := by rw [hk]; rfl
      have hk1 : k 1 = 0 := by rw [hk]; rfl
      have hk2 : k 2 = 0 := by rw [hk]; rfl
      rw [hk0, hk1, hk2, hω]
      simp
    · obtain ⟨x, hx0⟩ := exists_phase_pi_div_two k ω hz
      have hs : Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) = 1 := by
        rw [hx0]; exact Real.sin_pi_div_two
      have hc : Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) = 0 := by
        rw [hx0]; exact Real.cos_pi_div_two
      have hs0 : Real.sin (k 0 * (0 : SpaceTime) 1 + k 1 * (0 : SpaceTime) 2
          + k 2 * (0 : SpaceTime) 3 - ω * (0 : SpaceTime) 0) = 0 := by simp
      have hc0 : Real.cos (k 0 * (0 : SpaceTime) 1 + k 1 * (0 : SpaceTime) 2
          + k 2 * (0 : SpaceTime) 3 - ω * (0 : SpaceTime) 0) = 1 := by simp
      have a1 := h1 x
      have a2 := h2 x
      have b0 := h3 0 x
      have b1 := h3 1 x
      have b2 := h3 2 x
      have c0 := h4 0 x
      have c1 := h4 1 x
      have c2 := h4 2 x
      rw [hdiv, hs, hc] at a1 a2
      rw [hcurl0, hT, hs, hc] at b0 c0
      rw [hcurl1, hT, hs, hc] at b1 c1
      rw [hcurl2, hT, hs, hc] at b2 c2
      have a1' := h1 0
      have a2' := h2 0
      have b0' := h3 0 0
      have b1' := h3 1 0
      have b2' := h3 2 0
      have c0' := h4 0 0
      have c1' := h4 1 0
      have c2' := h4 2 0
      rw [hdiv, hs0, hc0] at a1' a2'
      rw [hcurl0, hT, hs0, hc0] at b0' c0'
      rw [hcurl1, hT, hs0, hc0] at b1' c1'
      rw [hcurl2, hT, hs0, hc0] at b2' c2'
      refine ⟨⟨by linarith, by linarith, ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith, ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩⟩
  · rintro ⟨⟨a1, a2, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩⟩, ⟨a1', a2', ⟨b0', b1', b2'⟩, ⟨c0', c1', c2'⟩⟩⟩
    refine ⟨fun x => ?_, fun x => ?_, fun i x => ?_, fun i x => ?_⟩
    · rw [hdiv, a1, a1']; ring
    · rw [hdiv, a2, a2']; ring
    · fin_cases i
      · show fieldCurl (phasedWave Ec Es k ω) 0 x = -dTime (phasedWave Bc Bs k ω 0) x
        rw [hcurl0, hT, b0, b0']; ring
      · show fieldCurl (phasedWave Ec Es k ω) 1 x = -dTime (phasedWave Bc Bs k ω 1) x
        rw [hcurl1, hT, b1, b1']; ring
      · show fieldCurl (phasedWave Ec Es k ω) 2 x = -dTime (phasedWave Bc Bs k ω 2) x
        rw [hcurl2, hT, b2, b2']; ring
    · fin_cases i
      · show fieldCurl (phasedWave Bc Bs k ω) 0 x = εκ * dTime (phasedWave Ec Es k ω 0) x
        rw [hcurl0, hT, c0, c0']; ring
      · show fieldCurl (phasedWave Bc Bs k ω) 1 x = εκ * dTime (phasedWave Ec Es k ω 1) x
        rw [hcurl1, hT, c1, c1']; ring
      · show fieldCurl (phasedWave Bc Bs k ω) 2 x = εκ * dTime (phasedWave Ec Es k ω 2) x
        rw [hcurl2, hT, c2, c2']; ring

/-- II.06.C02, existence of a plane wave with phases: for `ε_s κ > 0`, a plane wave with wave
vector `k` and frequency `ω` whose components have arbitrary phases, with amplitudes not all
zero, that satisfies the four source-free equations at every point of time and space exists
exactly when `ε_s κ ω² = |k|²`, that is `ω² = c_EM² |k|²`. -/
theorem phased_wave_exists_iff (εκ ω : ℝ) (k : Fin 3 → ℝ) (hεκ : 0 < εκ) :
    (∃ Ec Es Bc Bs : Fin 3 → ℝ, (Ec ≠ 0 ∨ Es ≠ 0 ∨ Bc ≠ 0 ∨ Bs ≠ 0) ∧
      (∀ x, fieldDiv (phasedWave Ec Es k ω) x = 0) ∧ (∀ x, fieldDiv (phasedWave Bc Bs k ω) x = 0) ∧
      (∀ i x, fieldCurl (phasedWave Ec Es k ω) i x = -dTime (phasedWave Bc Bs k ω i) x) ∧
      (∀ i x, fieldCurl (phasedWave Bc Bs k ω) i x = εκ * dTime (phasedWave Ec Es k ω i) x))
      ↔ εκ * ω ^ 2 = k ⬝ᵥ k := by
  constructor
  · rintro ⟨Ec, Es, Bc, Bs, hne, h⟩
    rw [phased_wave_equations_iff_amplitudes] at h
    obtain ⟨hc, hs⟩ := h
    by_cases hcz : Ec ≠ 0 ∨ Bc ≠ 0
    · exact (plane_wave_exists_iff εκ ω k hεκ).mp ⟨Ec, Bc, hcz, hc⟩
    · have hsz : Es ≠ 0 ∨ Bs ≠ 0 := by
        rcases hne with h | h | h | h
        · exact absurd (Or.inl h) hcz
        · exact Or.inl h
        · exact absurd (Or.inr h) hcz
        · exact Or.inr h
      exact (plane_wave_exists_iff εκ ω k hεκ).mp ⟨Es, Bs, hsz, hs⟩
  · intro h
    obtain ⟨E₀, B₀, hne, hrel⟩ := (plane_wave_exists_iff εκ ω k hεκ).mpr h
    refine ⟨E₀, 0, B₀, 0, ?_, ?_⟩
    · rcases hne with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [phased_wave_equations_iff_amplitudes]
      refine ⟨hrel, ?_⟩
      simp

end PhasedWaves

/-! ## II.07.T04 (1): the continuity of point charges, against test functions -/

section PointCharges

open MeasureTheory

/-- II.07.T04 (1), point charges: for finitely many point charges `q_a` at places `r_a(t)` of
class `C¹`, the source data are `ρ = ∑ q_a δ(x - r_a)` and `C = ∑ q_a ṙ_a δ(x - r_a)`, whose
pairings with a function `φ` at the time `t` are `∑ q_a φ(r_a(t), t)` and
`∑ q_a ṙ_a φ(r_a(t), t)`. Continuity `∂ₜρ + ∇·C = 0` holds in the sense of distributions: for
every test function `φ` of class `C¹` with compact support on time and space,
`∫ (⟨ρ, ∂ₜφ⟩ + ⟨C, ∇φ⟩) dt = 0`. -/
theorem point_charges_continuity_weak {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (r : ι → ℝ → Fin 3 → ℝ) (hr : ∀ a, ContDiff ℝ 1 (r a)) (φ : SpaceTime → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∫ t : ℝ, ∑ a, q a * (dTime φ (historyPoint (r a) t)
      + ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t)) = 0 := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hpc : ∀ a, Continuous (historyPoint (r a)) := by
    intro a
    unfold historyPoint
    refine continuous_pi fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [Fin.cons_zero]; exact continuous_id
    · simp only [Fin.cons_succ]; exact (continuous_apply i).comp (hr a).continuous
  have hder : ∀ t, HasDerivAt (fun s => ∑ a, q a * φ (historyPoint (r a) s))
      (∑ a, q a * (dTime φ (historyPoint (r a) t)
        + ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t))) t := by
    intro t
    refine HasDerivAt.fun_sum fun a _ => ?_
    exact (rate_along_history φ (r a) (deriv (r a) t) t (hφd _)
      (((hr a).differentiable one_ne_zero) t).hasDerivAt).const_mul (q a)
  have hcont : Continuous fun t => ∑ a, q a * (dTime φ (historyPoint (r a) t)
      + ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t)) := by
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have h1 : Continuous fun t => dTime φ (historyPoint (r a) t) :=
      (pd_continuous 0 hφ).comp (hpc a)
    have h2 : Continuous fun t => ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t) := by
      refine continuous_finsetSum _ fun j _ => ?_
      have h3 : Continuous fun t => deriv (r a) t j :=
        (continuous_apply j).comp ((hr a).continuous_deriv le_rfl)
      have h4 : Continuous fun t => dSpace j φ (historyPoint (r a) t) :=
        (pd_continuous j.succ hφ).comp (hpc a)
      exact h3.mul h4
    exact h1.add h2
  -- outside the times of the support of `φ` everything vanishes
  have hK : IsCompact ((fun x : SpaceTime => x 0) '' tsupport φ) :=
    hφs.isCompact.image (continuous_apply 0)
  have hzero : ∀ t, t ∉ (fun x : SpaceTime => x 0) '' tsupport φ → ∀ a,
      historyPoint (r a) t ∉ tsupport φ := by
    intro t ht a hmem
    exact ht ⟨historyPoint (r a) t, hmem, by simp [historyPoint]⟩
  have hG0 : ∀ t, t ∉ (fun x : SpaceTime => x 0) '' tsupport φ →
      (∑ a, q a * φ (historyPoint (r a) t)) = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [image_eq_zero_of_notMem_tsupport (hzero t ht a), mul_zero]
  have hG'0 : ∀ t, t ∉ (fun x : SpaceTime => x 0) '' tsupport φ →
      (∑ a, q a * (dTime φ (historyPoint (r a) t)
        + ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t))) = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∀ μ : Fin 4, pd μ φ (historyPoint (r a) t) = 0 := fun μ =>
      pd_eq_zero_of_notMem_tsupport μ φ _ (hzero t ht a)
    simp only [dTime, dSpace, h0, mul_zero, Finset.sum_const_zero, add_zero]
  have hGs : HasCompactSupport fun t => ∑ a, q a * φ (historyPoint (r a) t) :=
    HasCompactSupport.intro hK hG0
  have hG's : HasCompactSupport fun t => ∑ a, q a * (dTime φ (historyPoint (r a) t)
      + ∑ j, deriv (r a) t j * dSpace j φ (historyPoint (r a) t)) :=
    HasCompactSupport.intro hK hG'0
  have hGc : Continuous fun t => ∑ a, q a * φ (historyPoint (r a) t) :=
    continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  exact integral_eq_zero_of_hasDerivAt_of_integrable hder
    (hcont.integrable_of_hasCompactSupport hG's) (hGc.integrable_of_hasCompactSupport hGs)

end PointCharges

/-! ## II.07.C02: the rates of the densities and the chain rule through the states -/

section BackgroundBalances

open AbstractPhysics.ClassicalPhysics.Electromagnetism

/-- II.07.C02, the time derivative of the density of energy: for coefficients `ρ_s`, `H` and
field values `X`, `Y` at a point that are differentiable in the time, the density
`u = ½ ρ_s |X|² + ½ H |Y|²` has the rate
`½ ρ̇_s |X|² + ρ_s X·Ẋ + ½ Ḣ |Y|² + H Y·Ẏ`, the left side of `energy_balance_with_sources`. -/
theorem field_energy_density_rate (ρ H : ℝ → ℝ) (X Y : ℝ → Fin 3 → ℝ) (t ρt Ht : ℝ)
    (Xt Yt : Fin 3 → ℝ) (hρ : HasDerivAt ρ ρt t) (hH : HasDerivAt H Ht t)
    (hX : ∀ i, HasDerivAt (fun s => X s i) (Xt i) t)
    (hY : ∀ i, HasDerivAt (fun s => Y s i) (Yt i) t) :
    HasDerivAt (fun s => ρ s / 2 * (X s ⬝ᵥ X s) + H s / 2 * (Y s ⬝ᵥ Y s))
      (ρt / 2 * (X t ⬝ᵥ X t) + ρ t * (X t ⬝ᵥ Xt) + Ht / 2 * (Y t ⬝ᵥ Y t) + H t * (Y t ⬝ᵥ Yt))
      t := by
  have hsq : ∀ (Z : ℝ → Fin 3 → ℝ) (Zt : Fin 3 → ℝ), (∀ i, HasDerivAt (fun s => Z s i) (Zt i) t) →
      HasDerivAt (fun s => Z s ⬝ᵥ Z s) (2 * (Z t ⬝ᵥ Zt)) t := by
    intro Z Zt hZ
    have h := (((hZ 0).mul (hZ 0)).add ((hZ 1).mul (hZ 1))).add ((hZ 2).mul (hZ 2))
    have e1 : (fun s => Z s ⬝ᵥ Z s) = fun s => Z s 0 * Z s 0 + Z s 1 * Z s 1 + Z s 2 * Z s 2 := by
      funext s; simp [dotProduct, Fin.sum_univ_three]
    rw [e1]
    convert h using 1
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have h := ((hρ.div_const 2).mul (hsq X Xt hX)).add ((hH.div_const 2).mul (hsq Y Yt hY))
  convert h using 1
  ring

/-- II.07.C02, the chain rule through the states: let a coefficient depend on time and place
only through finitely many states, `ρ_s = r(ξ)` and `H = h(ξ)` with `r`, `h` differentiable, and
let the states along a line (the line of the time at a place, or a line of space at a time) have
the rates `ξ'`. Then the coefficients have the rates `∑_ξ ∂_ξ r ξ'` and `∑_ξ ∂_ξ h ξ'` (for one
state `σ`, `∂ₜ ρ_s = ρ_s'(σ) ∂ₜσ`), and the terms of the balances with the rates of the
coefficients are `½ ρ_s' |X|² - ½ H' |Y|² = ∑_ξ R_ξ ξ'` with
`R_ξ = ½ (∂_ξ ρ_s) |X|² - ½ (∂_ξ H) |Y|²`. -/
theorem coefficient_rates_through_states {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r h : (ι → ℝ) → ℝ) (ξ : ℝ → ι → ℝ) (ξ' : ι → ℝ) (t : ℝ)
    (hr : DifferentiableAt ℝ r (ξ t)) (hh : DifferentiableAt ℝ h (ξ t))
    (hξ : ∀ a, HasDerivAt (fun s => ξ s a) (ξ' a) t) (X Y : Fin 3 → ℝ) :
    HasDerivAt (fun s => r (ξ s)) (∑ a, pd a r (ξ t) * ξ' a) t ∧
    HasDerivAt (fun s => h (ξ s)) (∑ a, pd a h (ξ t) * ξ' a) t ∧
    (∑ a, pd a r (ξ t) * ξ' a) / 2 * (X ⬝ᵥ X) - (∑ a, pd a h (ξ t) * ξ' a) / 2 * (Y ⬝ᵥ Y)
      = ∑ a, (pd a r (ξ t) / 2 * (X ⬝ᵥ X) - pd a h (ξ t) / 2 * (Y ⬝ᵥ Y)) * ξ' a := by
  have hξd : HasDerivAt ξ ξ' t := hasDerivAt_pi.mpr hξ
  have hchain : ∀ f : (ι → ℝ) → ℝ, DifferentiableAt ℝ f (ξ t) →
      HasDerivAt (fun s => f (ξ s)) (∑ a, pd a f (ξ t) * ξ' a) t := by
    intro f hf
    have h1 : HasDerivAt (f ∘ ξ) (fderiv ℝ f (ξ t) ξ') t := hf.hasFDerivAt.comp_hasDerivAt t hξd
    have h2 : fderiv ℝ f (ξ t) ξ' = ∑ a, pd a f (ξ t) * ξ' a := by
      have hsum : ξ' = ∑ a, ξ' a • (Pi.single a (1 : ℝ) : ι → ℝ) := by
        funext b
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [map_smul, smul_eq_mul, pd]
      ring
    rw [← h2]
    exact h1
  refine ⟨hchain r hr, hchain h hh, ?_⟩
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- II.07.C02, the product rule for the stress of the scalar: for the gradient `g = ∇σ` of the
scalar as a function of the place, with the second derivatives `Hs i j = ∂_j ∂_i σ` at the point,
each component `S_ij = K_s (∂_iσ ∂_jσ - ½ δ_ij |∇σ|²)` has a derivative along the direction `j`,
and the sum over `j` of these derivatives is the expression whose value
`scalar_stress_divergence` gives as `K_s ∂_iσ ∇²σ`. -/
theorem scalar_stress_product_rule (K : ℝ) (g : E3 → Fin 3 → ℝ) (x : E3)
    (Hs : Fin 3 → Fin 3 → ℝ)
    (hg : ∀ i j, HasLineDerivAt ℝ (fun y => g y i) (Hs i j) x (e j)) (i : Fin 3) :
    ∃ d : Fin 3 → ℝ,
      (∀ j, HasLineDerivAt ℝ (fun y => K * (g y i * g y j
          - (if i = j then (g y 0 * g y 0 + g y 1 * g y 1 + g y 2 * g y 2) / 2 else 0)))
        (d j) x (e j)) ∧
      ∑ j, d j = (∑ j, K * (Hs i j * g x j + g x i * Hs j j)) - K * ∑ k, g x k * Hs k i := by
  refine ⟨fun j => K * (Hs i j * g x j + g x i * Hs j j
      - (if i = j then (g x 0 * Hs 0 j + g x 1 * Hs 1 j + g x 2 * Hs 2 j) else 0)), ?_, ?_⟩
  · intro j
    have c := fun k => hg k j
    unfold HasLineDerivAt at c ⊢
    by_cases hij : i = j
    · have := (((c i).mul (c j)).sub ((((c 0).mul (c 0)).add ((c 1).mul (c 1))).add
        ((c 2).mul (c 2)) |>.div_const 2)).const_mul K
      simp only [hij, ite_true]
      subst hij
      convert this using 1
      simp only [zero_smul, add_zero]; ring
    · have := ((c i).mul (c j)).const_mul K
      simp only [hij, ite_false, sub_zero]
      convert this using 1
      simp only [zero_smul, add_zero]
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- II.07.C02, the rates of the energy of the scalar: with `g = ∇σ` at a point as a function of
the time, with rate `∂ₜ∇σ`, the density `u_σ = ½ K_s |∇σ|²` has the rate `K_s ∇σ·∂ₜ∇σ`; and with
`∂ₜσ` and `∇σ` as functions of the place, each component of `P_σ = -K_s ∂ₜσ ∇σ` has a derivative
along its direction, the sum of which is `-K_s (∇∂ₜσ·∇σ + ∂ₜσ ∇²σ)`. These are the two terms
added in `joint_balance_light_scalar`. -/
theorem scalar_energy_rates (K : ℝ) (gtime : ℝ → Fin 3 → ℝ) (t : ℝ) (gt : Fin 3 → ℝ)
    (hgt : ∀ i, HasDerivAt (fun s => gtime s i) (gt i) t)
    (σt : E3 → ℝ) (g : E3 → Fin 3 → ℝ) (x : E3) (gst : Fin 3 → ℝ) (Hs : Fin 3 → Fin 3 → ℝ)
    (hσt : ∀ j, HasLineDerivAt ℝ σt (gst j) x (e j))
    (hg : ∀ i j, HasLineDerivAt ℝ (fun y => g y i) (Hs i j) x (e j)) :
    HasDerivAt (fun s => K / 2 * (gtime s ⬝ᵥ gtime s)) (K * (gtime t ⬝ᵥ gt)) t ∧
    ∃ d : Fin 3 → ℝ, (∀ j, HasLineDerivAt ℝ (fun y => -K * σt y * g y j) (d j) x (e j)) ∧
      ∑ j, d j = -K * (gst ⬝ᵥ g x + σt x * (Hs 0 0 + Hs 1 1 + Hs 2 2)) := by
  constructor
  · have h := ((((hgt 0).mul (hgt 0)).add ((hgt 1).mul (hgt 1))).add
      ((hgt 2).mul (hgt 2))).const_mul (K / 2)
    have e1 : (fun s => K / 2 * (gtime s ⬝ᵥ gtime s)) = fun s => K / 2
        * (gtime s 0 * gtime s 0 + gtime s 1 * gtime s 1 + gtime s 2 * gtime s 2) := by
      funext s; simp [dotProduct, Fin.sum_univ_three]
    rw [e1]
    convert h using 1
    simp [dotProduct, Fin.sum_univ_three]
    ring
  · refine ⟨fun j => -K * (gst j * g x j + σt x * Hs j j), ?_, ?_⟩
    · intro j
      have a := hσt j
      have c := hg j j
      unfold HasLineDerivAt at a c ⊢
      have := (a.mul c).const_mul (-K)
      convert this using 1
      · funext s; simp only [Pi.mul_apply]; ring
      · simp
    · simp [dotProduct, Fin.sum_univ_three]; ring

end BackgroundBalances

/-! ## II.08.C04 and II.08.C05: relaxation along the chain, the spreading, the current -/

section ChainAndSpreading

open Finset

/-- II.08.C04 (1), the lower bound of the Dirichlet form of the chain: on the chain of the
sites `0, …, N + 1` with the rate `k ≥ 0` between neighbours, every profile `f` that vanishes at
the site `0` satisfies `μ ∑ f² ≤ ½ ∑∑ c (f x - f y)²` with `μ = k / ((N + 1)(N + 2))`, from
`chain_bound` by summation over the sites. This is the hypothesis of `deviation_decays`. -/
theorem chain_dirichlet_bound (N : ℕ) (k : ℝ) (hk : 0 ≤ k) (f : Fin (N + 2) → ℝ)
    (h0 : f 0 = 0) :
    k / ((N + 1) * (N + 2)) * ∑ x, f x ^ 2
      ≤ 1 / 2 * ∑ x : Fin (N + 2), ∑ y : Fin (N + 2),
          (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (f x - f y) ^ 2 := by
  set F : ℕ → ℝ := fun m => if h : m < N + 2 then f ⟨m, h⟩ else 0 with hF
  have hFf : ∀ x : Fin (N + 2), f x = F x := by
    intro x; simp [hF]
  have hF0 : F 0 = 0 := by simp [hF, h0]
  set S : ℝ := ∑ i ∈ range (N + 1), (F (i + 1) - F i) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the left side
  have hleft : ∑ x : Fin (N + 2), f x ^ 2 ≤ (N + 2) * ((N + 1) * S) := by
    have h1 : ∀ x : Fin (N + 2), f x ^ 2 ≤ (N + 1) * S := by
      intro x
      rw [hFf x]
      exact chain_bound N F hF0 x (Nat.lt_succ_iff.mp x.2)
    calc ∑ x : Fin (N + 2), f x ^ 2 ≤ ∑ _x : Fin (N + 2), ((N : ℝ) + 1) * S :=
          Finset.sum_le_sum fun x _ => h1 x
      _ = (N + 2) * ((N + 1) * S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          push_cast; ring
  -- the right side
  have hright : ∑ x : Fin (N + 2), ∑ y : Fin (N + 2),
      (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (f x - f y) ^ 2 = 2 * (k * S) := by
    have e1 : ∑ x : Fin (N + 2), ∑ y : Fin (N + 2),
        (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (f x - f y) ^ 2
        = ∑ a ∈ range (N + 2), ∑ b ∈ range (N + 2),
          (if a + 1 = b ∨ b + 1 = a then k else 0) * (F a - F b) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun a => ∑ b ∈ range (N + 2), (if a + 1 = b ∨ b + 1 = a then k else 0) * (F a - F b) ^ 2)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fin.sum_univ_eq_sum_range
        (fun b => (if (x : ℕ) + 1 = b ∨ b + 1 = x then k else 0) * (F x - F b) ^ 2)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hFf x, hFf y]
    have e2 : ∀ a b : ℕ, (if a + 1 = b ∨ b + 1 = a then k else 0) * (F a - F b) ^ 2
        = (if a + 1 = b then k * (F (a + 1) - F a) ^ 2 else 0)
          + (if b + 1 = a then k * (F (b + 1) - F b) ^ 2 else 0) := by
      intro a b
      by_cases h1 : a + 1 = b
      · have h2 : ¬ b + 1 = a := by omega
        subst h1
        simp only [h2, true_or, ite_true, ite_false, add_zero]
        ring
      · by_cases h2 : b + 1 = a
        · subst h2
          simp only [h1, or_true, ite_true, ite_false, zero_add]
        · simp [h1, h2]
    have e3 : ∑ a ∈ range (N + 2), ∑ b ∈ range (N + 2),
        (if a + 1 = b then k * (F (a + 1) - F a) ^ 2 else 0) = k * S := by
      have : ∀ a ∈ range (N + 2), ∑ b ∈ range (N + 2),
          (if a + 1 = b then k * (F (a + 1) - F a) ^ 2 else 0)
          = if a + 1 ∈ range (N + 2) then k * (F (a + 1) - F a) ^ 2 else 0 := by
        intro a _
        rw [Finset.sum_ite_eq]
      rw [Finset.sum_congr rfl this, Finset.sum_range_succ]
      have hlast : ¬ (N + 1 + 1 ∈ range (N + 2)) := by simp
      simp only [hlast, ite_false, add_zero]
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : a + 1 ∈ range (N + 2) := by
        rw [Finset.mem_range] at ha ⊢; omega
      simp only [this, ite_true]
    have e4 : ∑ a ∈ range (N + 2), ∑ b ∈ range (N + 2),
        (if b + 1 = a then k * (F (b + 1) - F b) ^ 2 else 0) = k * S := by
      rw [Finset.sum_comm]
      exact e3
    rw [e1]
    simp_rw [e2, Finset.sum_add_distrib]
    rw [e3, e4]; ring
  rw [hright]
  have hpos : (0 : ℝ) < (N + 1) * (N + 2) := by positivity
  have h3 : k / ((N + 1) * (N + 2)) * ∑ x, f x ^ 2
      ≤ k / ((N + 1) * (N + 2)) * ((N + 2) * ((N + 1) * S)) :=
    mul_le_mul_of_nonneg_left hleft (div_nonneg hk hpos.le)
  have h4 : k / (((N : ℝ) + 1) * (N + 2)) * ((N + 2) * ((N + 1) * S)) = k * S := by
    field_simp
  linarith

/-- II.08.C04 (1), every initial profile relaxes to the stationary one: on the chain of the
sites `0, …, N + 1` with the rate `k ≥ 0`, a deviation `δ` from the stationary profile that
vanishes at the two ends and obeys `δ̇_x = k ∑_{y ∼ x} (δ_y - δ_x)` at the inner sites satisfies
`∑ δ_x(t)² ≤ ∑ δ_x(0)² exp (-2 μ t)` for `t ≥ 0`, with `μ = k / ((N + 1)(N + 2))`, which is
positive for `k > 0`. -/
theorem chain_deviation_decays (N : ℕ) (k : ℝ) (hk : 0 ≤ k) (d : Fin (N + 2) → ℝ → ℝ)
    (hends : ∀ t, d 0 t = 0 ∧ d (Fin.last (N + 1)) t = 0)
    (hd : ∀ x : Fin (N + 2), x ≠ 0 → x ≠ Fin.last (N + 1) → ∀ t,
      HasDerivAt (d x) (∑ y : Fin (N + 2),
        (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (d y t - d x t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, d x t ^ 2 ≤ (∑ x, d x 0 ^ 2) * Real.exp (-2 * (k / ((N + 1) * (N + 2))) * t) := by
  have hsymm : ∀ x y : Fin (N + 2),
      (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0)
        = (if (y : ℕ) + 1 = x ∨ (x : ℕ) + 1 = y then k else 0) := by
    intro x y
    simp only [or_comm]
  have hR : ∀ r ∈ ({0, Fin.last (N + 1)} : Set (Fin (N + 2))), ∀ t, d r t = 0 := by
    intro r hr t
    rcases hr with h | h
    · rw [h]; exact (hends t).1
    · rw [Set.mem_singleton_iff.mp h]; exact (hends t).2
  have hμ : ∀ f : Fin (N + 2) → ℝ, (∀ r ∈ ({0, Fin.last (N + 1)} : Set (Fin (N + 2))), f r = 0) →
      k / (((N : ℝ) + 1) * (N + 2)) * ∑ x, f x ^ 2
        ≤ 1 / 2 * ∑ x : Fin (N + 2), ∑ y : Fin (N + 2),
          (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (f x - f y) ^ 2 :=
    fun f hf => chain_dirichlet_bound N k hk f (hf 0 (Set.mem_insert _ _))
  have hd' : ∀ x ∉ ({0, Fin.last (N + 1)} : Set (Fin (N + 2))), ∀ t,
      HasDerivAt (d x) (∑ y : Fin (N + 2),
        (if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0) * (d y t - d x t)) t := by
    intro x hx t
    have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Set.mem_insert _ _)
    have hx1 : x ≠ Fin.last (N + 1) := fun h => hx (by rw [h]; exact Set.mem_insert_of_mem _ rfl)
    exact hd x hx0 hx1 t
  exact deviation_decays
    (fun x y : Fin (N + 2) => if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then k else 0)
    hsymm ({0, Fin.last (N + 1)} : Set (Fin (N + 2))) (k / (((N : ℝ) + 1) * (N + 2)))
    hμ d hR hd' ht

/-- II.08.C04 (3) and II.08.C05, the derivative of a mean is the sum of the reading times the
rates: let the weights `p j` of countably many sites be differentiable in the time on an open
interval `I`, with rates `r j`, and let `g` be a reading of the sites. If the mean `∑ g j p j`
converges at one time of `I` and the terms `g j r j(t)` are bounded on `I` by the terms of a
convergent series that does not depend on the time, then at every time of `I` the mean has the
derivative `∑ g j r j`. (The bound is the condition under which the derivative and the infinite
sum may be interchanged.) -/
theorem mean_derivative_is_sum_of_rates {ι : Type*} (g : ι → ℝ) (p r : ι → ℝ → ℝ) (u : ι → ℝ)
    (a b : ℝ) (hu : Summable u)
    (hp : ∀ j, ∀ t ∈ Set.Ioo a b, HasDerivAt (p j) (r j t) t)
    (hbound : ∀ j, ∀ t ∈ Set.Ioo a b, |g j * r j t| ≤ u j)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo a b) (hsum : Summable fun j => g j * p j t₀)
    (t : ℝ) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun τ => ∑' j, g j * p j τ) (∑' j, g j * r j t) t := by
  exact hasDerivAt_tsum_of_isPreconnected (g := fun j τ => g j * p j τ) (g' := fun j τ => g j * r j τ)
    (t := Set.Ioo a b) (y₀ := t₀) hu isOpen_Ioo isPreconnected_Ioo
    (fun j y hy => (hp j y hy).const_mul (g j))
    (fun j y hy => by rw [Real.norm_eq_abs]; exact hbound j y hy) ht₀ hsum ht

/-- II.08.C04 (3), the spreading along one direction, as a derivative: for one carrier that hops
on the sites `j s` of a line at the rate `k` in each direction, the weights obey
`ṗ_j = k p_{j-1} + k p_{j+1} - 2 k p_j` on an open interval of times. At a time of the interval
at which the weights have sum one and finite first and second moments, the mean square place
`∑ (j s)² p_j` has the derivative `2 k s² = 2 D`, when the terms `(j s)² ṗ_j` are bounded on the
interval by the terms of a convergent series (the condition for the interchange of the
derivative with the sum). -/
theorem mean_square_place_derivative (k s : ℝ) (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (a b : ℝ)
    (hu : Summable u)
    (hp : ∀ j : ℤ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (p j) (k * p (j - 1) t + k * p (j + 1) t - 2 * k * p j t) t)
    (hbound : ∀ j : ℤ, ∀ t ∈ Set.Ioo a b,
      |(s * (j : ℝ)) ^ 2 * (k * p (j - 1) t + k * p (j + 1) t - 2 * k * p j t)| ≤ u j)
    (t : ℝ) (ht : t ∈ Set.Ioo a b) (hp0 : Summable fun j => p j t)
    (hjp : Summable fun j : ℤ => (j : ℝ) * p j t)
    (hjjp : Summable fun j : ℤ => (j : ℝ) ^ 2 * p j t) (hsum : ∑' j, p j t = 1) :
    HasDerivAt (fun τ => ∑' j : ℤ, (s * (j : ℝ)) ^ 2 * p j τ) (2 * k * s ^ 2) t := by
  have hs : Summable fun j : ℤ => (s * (j : ℝ)) ^ 2 * p j t := by
    have := hjjp.mul_left (s ^ 2)
    refine this.congr fun j => ?_
    ring
  have h := mean_derivative_is_sum_of_rates (fun j : ℤ => (s * (j : ℝ)) ^ 2) p
    (fun j t => k * p (j - 1) t + k * p (j + 1) t - 2 * k * p j t) u a b hu hp hbound t ht hs t ht
  rw [mean_square_place_rate k s (fun j => p j t) hp0 hjp hjjp hsum] at h
  exact h

/-- II.08.C05, the rate of the mean place, as a derivative: carriers hop on the sites `j s` of a
line, to the right at the rate `k_r` and to the left at the rate `k_l`, so that
`ṗ_j = k_r p_{j-1} + k_l p_{j+1} - (k_r + k_l) p_j` on an open interval of times. At a time of
the interval at which the weights have sum one and a mean place, the mean place `∑ j s p_j` has
the derivative `s (k_r - k_l)`, when the terms `j s ṗ_j` are bounded on the interval by the terms
of a convergent series (the condition for the interchange of the derivative with the sum). -/
theorem mean_place_derivative (kr kl s : ℝ) (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (a b : ℝ)
    (hu : Summable u)
    (hp : ∀ j : ℤ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (p j) (kr * p (j - 1) t + kl * p (j + 1) t - (kr + kl) * p j t) t)
    (hbound : ∀ j : ℤ, ∀ t ∈ Set.Ioo a b,
      |s * (j : ℝ) * (kr * p (j - 1) t + kl * p (j + 1) t - (kr + kl) * p j t)| ≤ u j)
    (t : ℝ) (ht : t ∈ Set.Ioo a b) (hp0 : Summable fun j => p j t)
    (hjp : Summable fun j : ℤ => (j : ℝ) * p j t) (hsum : ∑' j, p j t = 1) :
    HasDerivAt (fun τ => ∑' j : ℤ, s * (j : ℝ) * p j τ) (s * (kr - kl)) t := by
  have hs : Summable fun j : ℤ => s * (j : ℝ) * p j t := by
    have := hjp.mul_left s
    refine this.congr fun j => ?_
    ring
  have h := mean_derivative_is_sum_of_rates (fun j : ℤ => s * (j : ℝ)) p
    (fun j t => kr * p (j - 1) t + kl * p (j + 1) t - (kr + kl) * p j t) u a b hu hp hbound
    t ht hs t ht
  rw [mean_place_rate_summable kr kl s (fun j => p j t) hp0 hjp hsum] at h
  exact h

/-- II.08.C05, the current at uniform occupation: with occupations `n j` of the sites of a line
and rates `k_r` to the right and `k_l` to the left, the net number of hops per unit time across
the link from `j` to `j + 1` is `J j = k_r n_j - k_l n_{j+1}`; the rate of the occupation of a
site is the current into it minus the current out of it; and at uniform occupation `n` the
current across every link is `(k_r - k_l) n`. -/
theorem link_current_uniform_occupation (kr kl : ℝ) :
    (∀ (n : ℤ → ℝ) (j : ℤ), kr * n (j - 1) + kl * n (j + 1) - (kr + kl) * n j
      = (kr * n (j - 1) - kl * n (j - 1 + 1)) - (kr * n j - kl * n (j + 1))) ∧
    ∀ (n₀ : ℝ) (j : ℤ), kr * (fun _ : ℤ => n₀) j - kl * (fun _ : ℤ => n₀) (j + 1)
      = (kr - kl) * n₀ := by
  refine ⟨fun n j => ?_, fun n₀ j => by ring⟩
  rw [sub_add_cancel]; ring

end ChainAndSpreading

/-! ## II.08.C04 (3): the spreading in three dimensions -/

section SpreadingThreeDirections

/-- II.08.C04 (3), the spreading in three dimensions: one carrier hops on the sites `s j`,
`j ∈ ℤ³`, of the cubic lattice at the rate `k` to each of the six neighbours, without
reservoirs, so that the weights change at the rates
`k ∑ᵢ (p (j - eᵢ) + p (j + eᵢ) - 2 p j)`. For weights with sum one and finite first and second
moments in each direction, the mean square place `∑ s² |j|² p_j` changes at the rate
`6 k s² = 6 D`. -/
theorem mean_square_place_rate_three_directions (k s : ℝ) (p : (Fin 3 → ℤ) → ℝ)
    (hp : Summable p)
    (hjp : ∀ l : Fin 3, Summable fun j : Fin 3 → ℤ => (j l : ℝ) * p j)
    (hjjp : ∀ l : Fin 3, Summable fun j : Fin 3 → ℤ => (j l : ℝ) ^ 2 * p j)
    (hsum : ∑' j, p j = 1) :
    ∑' j : Fin 3 → ℤ, (s ^ 2 * ∑ l : Fin 3, (j l : ℝ) ^ 2)
        * (k * ∑ i : Fin 3, (p (j - Pi.single i 1) + p (j + Pi.single i 1) - 2 * p j))
      = 6 * k * s ^ 2 := by
  have h1 : HasSum p 1 := by rw [← hsum]; exact hp.hasSum
  have h0 : ∀ l, HasSum (fun j : Fin 3 → ℤ => (j l : ℝ) * p j) (∑' j, (j l : ℝ) * p j) :=
    fun l => (hjp l).hasSum
  have h2 : ∀ l, HasSum (fun j : Fin 3 → ℤ => (j l : ℝ) ^ 2 * p j) (∑' j, (j l : ℝ) ^ 2 * p j) :=
    fun l => (hjjp l).hasSum
  have hplus : ∀ l i : Fin 3, HasSum (fun j : Fin 3 → ℤ => (j l : ℝ) ^ 2 * p (j - Pi.single i 1))
      ((∑' j, (j l : ℝ) ^ 2 * p j) + 2 * (if l = i then (1 : ℝ) else 0) * (∑' j, (j l : ℝ) * p j)
        + (if l = i then (1 : ℝ) else 0)) := by
    intro l i
    have h : HasSum (fun m : Fin 3 → ℤ => ((m l : ℝ) + (if l = i then (1 : ℝ) else 0)) ^ 2 * p m)
        ((∑' j, (j l : ℝ) ^ 2 * p j) + 2 * (if l = i then (1 : ℝ) else 0) * (∑' j, (j l : ℝ) * p j)
          + (if l = i then (1 : ℝ) else 0)) := by
      have := ((h2 l).add ((h0 l).mul_left (2 * (if l = i then (1 : ℝ) else 0)))).add
        (h1.mul_left (if l = i then (1 : ℝ) else 0))
      convert this using 1
      · funext m
        by_cases hli : l = i
        · simp only [hli, ite_true]; ring
        · simp only [hli, ite_false]; ring
      · ring
    have h' := (Equiv.hasSum_iff (Equiv.subRight (Pi.single i 1 : Fin 3 → ℤ))).mpr h
    convert h' using 1
    funext j
    by_cases hli : l = i <;> simp [hli, Equiv.subRight]
  have hminus : ∀ l i : Fin 3, HasSum (fun j : Fin 3 → ℤ => (j l : ℝ) ^ 2 * p (j + Pi.single i 1))
      ((∑' j, (j l : ℝ) ^ 2 * p j) - 2 * (if l = i then (1 : ℝ) else 0) * (∑' j, (j l : ℝ) * p j)
        + (if l = i then (1 : ℝ) else 0)) := by
    intro l i
    have h : HasSum (fun m : Fin 3 → ℤ => ((m l : ℝ) - (if l = i then (1 : ℝ) else 0)) ^ 2 * p m)
        ((∑' j, (j l : ℝ) ^ 2 * p j) - 2 * (if l = i then (1 : ℝ) else 0) * (∑' j, (j l : ℝ) * p j)
          + (if l = i then (1 : ℝ) else 0)) := by
      have := ((h2 l).sub ((h0 l).mul_left (2 * (if l = i then (1 : ℝ) else 0)))).add
        (h1.mul_left (if l = i then (1 : ℝ) else 0))
      convert this using 1
      · funext m
        by_cases hli : l = i
        · simp only [hli, ite_true]; ring
        · simp only [hli, ite_false]; ring
      · ring
    have h' := (Equiv.hasSum_iff (Equiv.addRight (Pi.single i 1 : Fin 3 → ℤ))).mpr h
    convert h' using 1
    funext j
    by_cases hli : l = i <;> simp [hli, Equiv.addRight]
  have hterm : ∀ l i : Fin 3, HasSum (fun j : Fin 3 → ℤ =>
      s ^ 2 * k * ((j l : ℝ) ^ 2 * p (j - Pi.single i 1))
        + s ^ 2 * k * ((j l : ℝ) ^ 2 * p (j + Pi.single i 1))
        - s ^ 2 * (2 * k) * ((j l : ℝ) ^ 2 * p j))
      (s ^ 2 * k * (2 * (if l = i then (1 : ℝ) else 0))) := by
    intro l i
    have := (((hplus l i).mul_left (s ^ 2 * k)).add ((hminus l i).mul_left (s ^ 2 * k))).sub
      ((h2 l).mul_left (s ^ 2 * (2 * k)))
    convert this using 1
    ring
  have hall := hasSum_sum (s := Finset.univ) fun l (_ : l ∈ (Finset.univ : Finset (Fin 3))) =>
    hasSum_sum (s := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm l i
  have hfun : (fun j : Fin 3 → ℤ => (s ^ 2 * ∑ l : Fin 3, (j l : ℝ) ^ 2)
        * (k * ∑ i : Fin 3, (p (j - Pi.single i 1) + p (j + Pi.single i 1) - 2 * p j)))
      = fun j : Fin 3 → ℤ => ∑ l : Fin 3, ∑ i : Fin 3,
        (s ^ 2 * k * ((j l : ℝ) ^ 2 * p (j - Pi.single i 1))
          + s ^ 2 * k * ((j l : ℝ) ^ 2 * p (j + Pi.single i 1))
          - s ^ 2 * (2 * k) * ((j l : ℝ) ^ 2 * p j)) := by
    funext j
    simp only [Fin.sum_univ_three]
    ring
  rw [hfun, hall.tsum_eq]
  simp
  ring

end SpreadingThreeDirections

/-! ## II.08.C07: the equations of the moments of the process on the line -/

section ReversalProcess

/-- II.08.C07, the means of the process obey the two equations of the moments: a carrier on the
sites `j s` of a line with label `σ = ±1` has the two transitions `(x, σ) → (x + s σ, σ)` at
the rate `k` and `(x, σ) → (x, -σ)` at the rate `ν`, so that the weights `p₊ j`, `p₋ j` of the
two labels change at the rates `k p₊(j-1) - k p₊ j + ν p₋ j - ν p₊ j` and
`k p₋(j+1) - k p₋ j + ν p₊ j - ν p₋ j`. For weights with total one and finite first and second
moments, the sum of `x²` times the rates is `k s² + 2 k s ⟨xσ⟩` and the sum of `xσ` times the
rates is `k s - 2 ν ⟨xσ⟩`, with `⟨xσ⟩ = ∑ j s (p₊ j - p₋ j)`: the right sides of the two
equations solved in `reversal_moments`. (The state space is infinite; the weights need not have
finite support.) -/
theorem reversal_process_moment_rates (k ν s : ℝ) (pp pm : ℤ → ℝ)
    (hpp : Summable pp) (hpm : Summable pm)
    (hjp : Summable fun j : ℤ => (j : ℝ) * pp j) (hjm : Summable fun j : ℤ => (j : ℝ) * pm j)
    (hjjp : Summable fun j : ℤ => (j : ℝ) ^ 2 * pp j)
    (hjjm : Summable fun j : ℤ => (j : ℝ) ^ 2 * pm j)
    (hsum : ∑' j, pp j + ∑' j, pm j = 1) :
    (∑' j : ℤ, (s * (j : ℝ)) ^ 2 * ((k * pp (j - 1) - k * pp j + ν * pm j - ν * pp j)
        + (k * pm (j + 1) - k * pm j + ν * pp j - ν * pm j))
      = k * s ^ 2 + 2 * k * s * ∑' j : ℤ, s * (j : ℝ) * (pp j - pm j)) ∧
    (∑' j : ℤ, s * (j : ℝ) * ((k * pp (j - 1) - k * pp j + ν * pm j - ν * pp j)
        - (k * pm (j + 1) - k * pm j + ν * pp j - ν * pm j))
      = k * s - 2 * ν * ∑' j : ℤ, s * (j : ℝ) * (pp j - pm j)) := by
  set np : ℝ := ∑' j, pp j with hnp
  set nm : ℝ := ∑' j, pm j with hnm
  set ap : ℝ := ∑' j : ℤ, (j : ℝ) * pp j with hap
  set am : ℝ := ∑' j : ℤ, (j : ℝ) * pm j with ham
  set bp : ℝ := ∑' j : ℤ, (j : ℝ) ^ 2 * pp j with hbp
  set bm : ℝ := ∑' j : ℤ, (j : ℝ) ^ 2 * pm j with hbm
  have h0p : HasSum pp np := hpp.hasSum
  have h0m : HasSum pm nm := hpm.hasSum
  have h1p : HasSum (fun j : ℤ => (j : ℝ) * pp j) ap := hjp.hasSum
  have h1m : HasSum (fun j : ℤ => (j : ℝ) * pm j) am := hjm.hasSum
  have h2p : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * pp j) bp := hjjp.hasSum
  have h2m : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * pm j) bm := hjjm.hasSum
  -- the shifted sums
  have s1p : HasSum (fun j : ℤ => (j : ℝ) * pp (j - 1)) (ap + np) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) + 1) * pp i) (ap + np) := by
      have := h1p.add h0p
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.subRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.subRight]
  have s1m : HasSum (fun j : ℤ => (j : ℝ) * pm (j + 1)) (am - nm) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) - 1) * pm i) (am - nm) := by
      have := h1m.sub h0m
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.addRight]
  have s2p : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * pp (j - 1)) (bp + 2 * ap + np) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) + 1) ^ 2 * pp i) (bp + 2 * ap + np) := by
      have := (h2p.add (h1p.mul_left 2)).add h0p
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.subRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.subRight]
  have s2m : HasSum (fun j : ℤ => (j : ℝ) ^ 2 * pm (j + 1)) (bm - 2 * am + nm) := by
    have h : HasSum (fun i : ℤ => ((i : ℝ) - 1) ^ 2 * pm i) (bm - 2 * am + nm) := by
      have := (h2m.sub (h1m.mul_left 2)).add h0m
      convert this using 1
      funext i; ring
    have h' := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr h
    convert h' using 1
    funext j
    simp [Equiv.addRight]
  have hmean : HasSum (fun j : ℤ => s * (j : ℝ) * (pp j - pm j)) (s * (ap - am)) := by
    have := (h1p.sub h1m).mul_left s
    convert this using 1
    funext j; ring
  rw [hmean.tsum_eq]
  constructor
  · have hall := (((s2p.mul_left (s ^ 2 * k)).sub (h2p.mul_left (s ^ 2 * k))).add
      ((s2m.mul_left (s ^ 2 * k)).sub (h2m.mul_left (s ^ 2 * k))))
    have hfun : (fun j : ℤ => (s * (j : ℝ)) ^ 2
          * ((k * pp (j - 1) - k * pp j + ν * pm j - ν * pp j)
            + (k * pm (j + 1) - k * pm j + ν * pp j - ν * pm j)))
        = fun j : ℤ => (s ^ 2 * k * ((j : ℝ) ^ 2 * pp (j - 1)) - s ^ 2 * k * ((j : ℝ) ^ 2 * pp j))
          + (s ^ 2 * k * ((j : ℝ) ^ 2 * pm (j + 1)) - s ^ 2 * k * ((j : ℝ) ^ 2 * pm j)) := by
      funext j; ring
    rw [hfun, hall.tsum_eq]
    linear_combination (s ^ 2 * k) * hsum
  · have hall := ((((s1p.mul_left (s * k)).sub (h1p.mul_left (s * k))).sub
      ((s1m.mul_left (s * k)).sub (h1m.mul_left (s * k)))).add
      ((h1m.mul_left (2 * s * ν)).sub (h1p.mul_left (2 * s * ν))))
    have hfun : (fun j : ℤ => s * (j : ℝ)
          * ((k * pp (j - 1) - k * pp j + ν * pm j - ν * pp j)
            - (k * pm (j + 1) - k * pm j + ν * pp j - ν * pm j)))
        = fun j : ℤ => ((s * k * ((j : ℝ) * pp (j - 1)) - s * k * ((j : ℝ) * pp j))
            - (s * k * ((j : ℝ) * pm (j + 1)) - s * k * ((j : ℝ) * pm j)))
          + (2 * s * ν * ((j : ℝ) * pm j) - 2 * s * ν * ((j : ℝ) * pp j)) := by
      funext j; ring
    rw [hfun, hall.tsum_eq]
    linear_combination (s * k) * hsum

end ReversalProcess

/-! ## II.09.T03: the entropic part of the force for levels that depend on a parameter -/

section EntropicForceLevels

open Finset

variable {ι : Type*} [Fintype ι]

/-- II.09.T03: the variance `M₂/Z - (M₁/Z)²` of the energy in the Gibbs weights of the levels `E`
at the parameter `β`. -/
noncomputable def gibbsVariance (E : ι → ℝ) (β : ℝ) : ℝ :=
  levelMoment Finset.univ E 2 β / levelMoment Finset.univ E 0 β
    - (levelMoment Finset.univ E 1 β / levelMoment Finset.univ E 0 β) ^ 2

/-- II.09.T03: the moments of the levels are of class `C²` in the parameter and the levels jointly. -/
private theorem moment_contDiff (k : ℕ) :
    ContDiff ℝ 2 fun p : ℝ × (ι → ℝ) => levelMoment Finset.univ p.2 k p.1 := by
  unfold levelMoment
  refine ContDiff.sum fun i _ => ?_
  have hi : ContDiff ℝ 2 fun p : ℝ × (ι → ℝ) => p.2 i := by
    fun_prop
  exact (hi.pow k).mul (Real.contDiff_exp.comp (contDiff_fst.neg.mul hi))

/-- II.09.T03: the moment of order nought is positive. -/
private theorem moment_zero_pos [Nonempty ι] (p : ℝ × (ι → ℝ)) :
    0 < levelMoment Finset.univ p.2 0 p.1 :=
  (finite_levels_assembled Finset.univ Finset.univ_nonempty p.2 p.1).1

/-- II.09.T03: the entropy of the Gibbs weights is `β U + ln Z`, as a function of the pair of the parameter and the levels. -/
private theorem gibbsEntropy_eq_pair [Nonempty ι] (p : ℝ × (ι → ℝ)) :
    gibbsEntropy p.2 p.1
      = p.1 * (levelMoment Finset.univ p.2 1 p.1 / levelMoment Finset.univ p.2 0 p.1)
        + Real.log (levelMoment Finset.univ p.2 0 p.1) := by
  rw [gibbsEntropy_eq_moment]
  have h := gibbs_entropy_eq Finset.univ Finset.univ_nonempty p.2 p.1
  rw [← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog]; ring

/-- II.09.T03: the entropy of the Gibbs weights is of class `C²` in the parameter and the levels jointly. -/
private theorem gibbsEntropy_contDiff [Nonempty ι] :
    ContDiff ℝ 2 fun p : ℝ × (ι → ℝ) => gibbsEntropy p.2 p.1 := by
  have h : (fun p : ℝ × (ι → ℝ) => gibbsEntropy p.2 p.1)
      = fun p => p.1 * (levelMoment Finset.univ p.2 1 p.1 / levelMoment Finset.univ p.2 0 p.1)
        + Real.log (levelMoment Finset.univ p.2 0 p.1) := funext gibbsEntropy_eq_pair
  rw [h]
  exact (contDiff_fst.mul ((moment_contDiff 1).div (moment_contDiff 0)
    fun p => (moment_zero_pos p).ne')).add
    ((moment_contDiff 0).log fun p => (moment_zero_pos p).ne')

/-- II.09.T03: the variance of the energy is of class `C²` in the parameter and the levels jointly. -/
private theorem gibbsVariance_contDiff [Nonempty ι] :
    ContDiff ℝ 2 fun p : ℝ × (ι → ℝ) => gibbsVariance p.2 p.1 := by
  unfold gibbsVariance
  exact ((moment_contDiff 2).div (moment_contDiff 0) fun p => (moment_zero_pos p).ne').sub
    (((moment_contDiff 1).div (moment_contDiff 0) fun p => (moment_zero_pos p).ne').pow 2)

/-- II.09.T03, the entropic part of the force for levels that depend on `y`: let finitely many
levels `E i` be functions of an external parameter, differentiable at `y`. With `S(β, y)` the
entropy of the Gibbs weights and `f_S = T ∂_y S`, so that `β f_S = ∂_y S`, the entropy and the
variance of the energy are differentiable in `y`, and `∂_β (β f_S) = -β ∂_y Var(E)`. The
interchange of the derivatives in `β` and in `y` is part of the proof. -/
theorem entropic_force_of_levels [Nonempty ι] (E : ι → ℝ → ℝ) (y : ℝ)
    (hE : ∀ i, DifferentiableAt ℝ (E i) y) (β : ℝ) :
    (∀ b, DifferentiableAt ℝ (fun y' => gibbsEntropy (fun i => E i y') b) y) ∧
    DifferentiableAt ℝ (fun y' => gibbsVariance (fun i => E i y') β) y ∧
    HasDerivAt (fun b => deriv (fun y' => gibbsEntropy (fun i => E i y') b) y)
      (-(β * deriv (fun y' => gibbsVariance (fun i => E i y') β) y)) β := by
  set F : ℝ × (ι → ℝ) → ℝ := fun p => gibbsEntropy p.2 p.1 with hFdef
  set V : ℝ × (ι → ℝ) → ℝ := fun p => gibbsVariance p.2 p.1 with hVdef
  have hF : ContDiff ℝ 2 F := gibbsEntropy_contDiff
  have hV : ContDiff ℝ 2 V := gibbsVariance_contDiff
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  set e' : ι → ℝ := fun i => deriv (E i) y with he'
  -- the curve of the levels
  have hcurve : ∀ b : ℝ, HasDerivAt (fun y' => ((b, fun i => E i y') : ℝ × (ι → ℝ)))
      ((0, e') : ℝ × (ι → ℝ)) y := by
    intro b
    exact (hasDerivAt_const y b).prodMk (hasDerivAt_pi.mpr fun i => (hE i).hasDerivAt)
  have hSy : ∀ b, HasDerivAt (fun y' => gibbsEntropy (fun i => E i y') b)
      (fderiv ℝ F (b, fun i => E i y) (0, e')) y := by
    intro b
    have h : HasDerivAt (F ∘ fun y' => ((b, fun i => E i y') : ℝ × (ι → ℝ)))
        (fderiv ℝ F (b, fun i => E i y) (0, e')) y :=
      ((hFd (b, fun i => E i y)).hasFDerivAt).comp_hasDerivAt y (hcurve b)
    exact h
  have hVy : HasDerivAt (fun y' => gibbsVariance (fun i => E i y') β)
      (fderiv ℝ V (β, fun i => E i y) (0, e')) y := by
    have h : HasDerivAt (V ∘ fun y' => ((β, fun i => E i y') : ℝ × (ι → ℝ)))
        (fderiv ℝ V (β, fun i => E i y) (0, e')) y :=
      ((hVd (β, fun i => E i y)).hasFDerivAt).comp_hasDerivAt y (hcurve β)
    exact h
  refine ⟨fun b => (hSy b).differentiableAt, hVy.differentiableAt, ?_⟩
  have hfun : (fun b => deriv (fun y' => gibbsEntropy (fun i => E i y') b) y)
      = fun b => fderiv ℝ F (b, fun i => E i y) (0, e') := funext fun b => (hSy b).deriv
  rw [hfun, hVy.deriv]
  set e₀ : ι → ℝ := fun i => E i y with he₀
  -- the derivative of the entropy in the parameter, as a function of the pair
  have hb : ∀ p : ℝ × (ι → ℝ), fderiv ℝ F p (1, 0) = -(p.1 * V p) := by
    intro p
    have h1 : HasDerivAt (fun b : ℝ => F (b, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
      have hc : HasDerivAt (fun b : ℝ => ((b, p.2) : ℝ × (ι → ℝ))) ((1, 0) : ℝ × (ι → ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hFd p).hasFDerivAt).comp_hasDerivAt p.1 hc
    exact h1.unique (gibbsEntropy_hasDerivAt p.2 p.1)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (β, e₀) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
  have hsymm : fderiv ℝ (fderiv ℝ F) (β, e₀) (1, 0) (0, e')
      = fderiv ℝ (fderiv ℝ F) (β, e₀) (0, e') (1, 0) :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  -- the derivative in the parameter of the derivative along the levels
  have h2 : HasDerivAt (fun b : ℝ => fderiv ℝ F (b, e₀) (0, e'))
      (fderiv ℝ (fderiv ℝ F) (β, e₀) (1, 0) (0, e')) β := by
    have hc : HasDerivAt (fun b : ℝ => ((b, e₀) : ℝ × (ι → ℝ))) ((1, 0) : ℝ × (ι → ℝ)) β :=
      (hasDerivAt_id β).prodMk (hasDerivAt_const β e₀)
    have h3 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => fderiv ℝ F p (0, e'))
        ((fderiv ℝ (fderiv ℝ F) (β, e₀)).flip (0, e')) (β, e₀) := by
      have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, e') : ℝ × (ι → ℝ)) (β, e₀))
      simpa using this
    exact h3.comp_hasDerivAt β hc
  -- the derivative along the levels of the derivative in the parameter
  have h4 : fderiv ℝ (fderiv ℝ F) (β, e₀) (0, e') (1, 0) = -(β * fderiv ℝ V (β, e₀) (0, e')) := by
    have h5 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => fderiv ℝ F p (1, 0))
        ((fderiv ℝ (fderiv ℝ F) (β, e₀)).flip (1, 0)) (β, e₀) := by
      have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × (ι → ℝ)) (β, e₀))
      simpa using this
    have h6 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => -(p.1 * V p))
        (-(β • fderiv ℝ V (β, e₀)
          + V (β, e₀) • ContinuousLinearMap.fst ℝ ℝ (ι → ℝ))) (β, e₀) := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((β, e₀) : ℝ × (ι → ℝ)))).mul
        (hVd (β, e₀)).hasFDerivAt
      exact this.neg
    have h8 : (fun p : ℝ × (ι → ℝ) => fderiv ℝ F p (1, 0)) = fun p => -(p.1 * V p) := funext hb
    rw [h8] at h5
    have h9 := congrArg (fun L : ℝ × (ι → ℝ) →L[ℝ] ℝ => L (0, e')) (h5.unique h6)
    simp at h9
    rw [h9]
  rw [← h4, ← hsymm]
  exact h2

end EntropicForceLevels

/-! ## II.10.X01, II.08.T02 and II.05.T05: steps on cells and integrals of a density -/

section Steps

open MeasureTheory Finset

/-- II.10.X01, the step with all entries `1/n` is a mixture of permutations: on `n` cells
numbered by `Fin n`, the kernel with all entries `1/n` is the mean, with the `n` equal weights
`1/n`, of the `n` cyclic permutations `j ↦ j + k`, `k = 0, …, n - 1`, in the form
`A i j = ∑ k, lam k [σ k j = i]` of `mixture_of_permutations_is_step`. -/
theorem uniform_step_is_mean_of_cyclic (n : ℕ) [NeZero n] (i j : Fin n) :
    ∑ k : Fin n, (if Equiv.addLeft k j = i then (1 : ℝ) / n else 0) = (1 : ℝ) / n := by
  rw [Finset.sum_eq_single (i - j)]
  · simp
  · intro k _ hk
    simp only [ite_eq_right_iff]
    intro h
    exfalso
    apply hk
    simp only [Equiv.coe_addLeft] at h
    rw [← h]; abel
  · intro h; exact absurd (Finset.mem_univ _) h

/-- II.10.X01, every step is a mixture of permutations (Birkhoff's theorem): a kernel on
finitely many cells with entries not negative and all row sums and all column sums one is
`A i j = ∑ σ, lam σ [σ j = i]` with weights `lam σ ≥ 0` of sum one on the permutations of the
cells, the form of `mixture_of_permutations_is_step`. In particular the step induced by a flow
on cells of equal volume (`flow_induces_step`) is a mixture of permutations. -/
theorem step_is_mixture_of_permutations {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) :
    ∃ lam : Equiv.Perm α → ℝ, (∀ σ, 0 ≤ lam σ) ∧ ∑ σ, lam σ = 1 ∧
      ∀ i j, A i j = ∑ σ, if σ j = i then lam σ else 0 := by
  have hM : (Matrix.of fun i j => A j i) ∈ doublyStochastic ℝ α := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j => h0 j i, fun i => hcol i, fun j => hrow j⟩
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw0, hw1, fun i j => ?_⟩
  have h := congrFun (congrFun hw j) i
  simp only [Matrix.of_apply] at h
  rw [← h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Matrix.smul_apply, PEquiv.toMatrix_apply]

/-- II.10.X01, the weights after the flow: let finitely many measurable cells, pairwise
disjoint, have one finite positive volume `v`, and let the density be uniform inside each cell,
`f = ∑ j, (p j / v) 1_{C j}` with weights `p j ≥ 0`. Then the weight of the cell `j` is `p j`,
and after a measurable bijection `φ` of the space of states the weight of the cell `i` is
`∑ j, A i j p j` with the fractions `A i j = μ (C j ∩ φ⁻¹ C i) / v` of `flow_induces_step`. -/
theorem weights_after_flow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}
    [Fintype ι] (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (v : ENNReal) (hv0 : v ≠ 0) (hvtop : v ≠ ⊤) (hvol : ∀ i, μ (C i) = v)
    (φ : Ω ≃ᵐ Ω) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∀ j, ((μ.withDensity fun x => ∑ l, ENNReal.ofReal (p l / v.toReal) * (C l).indicator 1 x)
        (C j)).toReal = p j) ∧
    ∀ i, (((μ.withDensity fun x => ∑ l, ENNReal.ofReal (p l / v.toReal)
        * (C l).indicator 1 x).map φ) (C i)).toReal
      = ∑ j, (μ (C j ∩ φ ⁻¹' C i)).toReal / v.toReal * p j := by
  classical
  have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
  have key : ∀ S : Set Ω, MeasurableSet S →
      ((μ.withDensity fun x => ∑ l, ENNReal.ofReal (p l / v.toReal) * (C l).indicator 1 x) S).toReal
        = ∑ l, (μ (C l ∩ S)).toReal / v.toReal * p l := by
    intro S hS
    rw [withDensity_apply _ hS, lintegral_finsetSum]
    · have hterm : ∀ l, ∫⁻ x in S, ENNReal.ofReal (p l / v.toReal) * (C l).indicator 1 x ∂μ
          = ENNReal.ofReal (p l / v.toReal) * μ (C l ∩ S) := by
        intro l
        rw [lintegral_const_mul _ (f := (C l).indicator 1) (measurable_one.indicator (hC l)),
          lintegral_indicator_one (hC l), Measure.restrict_apply (hC l)]
      simp_rw [hterm]
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hp l) hvpos.le)]
        ring
      · intro l _
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        exact ne_top_of_le_ne_top (by rw [hvol l]; exact hvtop)
          (measure_mono Set.inter_subset_left)
    · intro l _
      exact (Measurable.indicator (f := (1 : Ω → ENNReal)) measurable_one (hC l)).const_mul _
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [key _ (hC j), Finset.sum_eq_single j]
    · rw [Set.inter_self, hvol j]; field_simp
    · intro l _ hl
      have : C l ∩ C j = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hdisj hl)
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Measure.map_apply φ.measurable (hC i), key _ (φ.measurable (hC i))]

/-- II.08.T02 and II.05.T05, a density is carried by a flow that keeps the volume: for a
measurable bijection `φ` of the space of states that keeps the measure `μ` (for the flow of the
canonical equations this is the cited theorem of Liouville, a hypothesis here), the measure with
the density `f` is carried to the measure with the density `f ∘ φ⁻¹`: the density is constant
along the flow. -/
theorem density_carried_by_flow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω ≃ᵐ Ω) (hφ : MeasurePreserving φ μ μ) (f : Ω → ENNReal) :
    (μ.withDensity f).map φ = μ.withDensity (f ∘ φ.symm) := by
  ext S hS
  rw [Measure.map_apply φ.measurable hS, withDensity_apply _ (φ.measurable hS),
    withDensity_apply _ hS]
  have h := (hφ.symm φ).setLIntegral_comp_preimage_emb φ.symm.measurableEmbedding f (φ ⁻¹' S)
  have hset : φ.symm ⁻¹' (φ ⁻¹' S) = S := by
    ext x; simp
  rw [hset] at h
  exact h.symm

/-- II.05.T05, II.08.T02 and the first clause of II.10.X01, the constant integrals: under a
measurable bijection `φ` of the space of states that keeps the measure `μ` (Liouville's theorem
for the flow of the canonical equations, a hypothesis here), every integral `∫ Φ(f)` of a
function of the density has the same value for the transported density `f ∘ φ⁻¹` as for `f`; in
particular `-∫ f ln f` is constant. No condition on `Φ` or on convergence is needed for the
equality (both sides are the same number, zero when the integrals do not converge). -/
theorem integral_of_density_constant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω ≃ᵐ Ω) (hφ : MeasurePreserving φ μ μ) (f : Ω → ℝ) (Φ : ℝ → ℝ) :
    (∫ x, Φ (f (φ.symm x)) ∂μ = ∫ x, Φ (f x) ∂μ) ∧
    (∫ x, Real.negMulLog (f (φ.symm x)) ∂μ = ∫ x, Real.negMulLog (f x) ∂μ) :=
  ⟨(hφ.symm φ).integral_comp' (fun y => Φ (f y)),
    (hφ.symm φ).integral_comp' (fun y => Real.negMulLog (f y))⟩

end Steps

end PhaseOne.CoverageClassicalRemainder
