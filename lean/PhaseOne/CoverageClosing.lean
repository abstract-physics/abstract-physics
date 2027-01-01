import Mathlib
import PhaseOne.CoverageFoundationsRemainder
import PhaseOne.CoverageClassicalRemainder
import PhaseOne.CoverageQuantumRemainder
import PhaseOne.CoverageCorrespondencesRemainder
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields

/-!
# Formal statements for steps of derivations in the four papers that were proved in the text

Each theorem states one clause of a numbered statement, or one step of its proof, that the other
modules of the package left to a written proof. The docstring of each theorem names the statement
and the clause.

## Theorems by statement

### Foundations

* I.05.X04 — `one_constant_from_directional_derivatives`, `one_constant_for_each_winding_class`
  (the one constant for each class, from derivatives along straight lines only);
  `circleHistoryClass`, `circle_history_class_contractible` (the class of histories on the circle
  with fixed ends and winding is a contractible space).
* I.14.T05 — `multiplicationPMap`, `multiplication_domain_dense`,
  `multiplication_isFormalAdjoint`, `multiplication_isSelfAdjoint`,
  `coordinate_and_min_zero_multiplications_selfAdjoint` (the multiplications by real functions on
  their maximal domains are self-adjoint).
* I.14.X03 — `invariantBlock`, `mixedPart`, `mem_invariantBlock_three_quarters`,
  `symmetric_block_dimension`, `mixed_block_dimension`, `mixed_part_plus_dimension`,
  `mixed_part_minus_dimension` (the dimensions four, four, two and two); `exchangeDifference`,
  `exchange_difference_commutes_with_action`, `copies_carry_same_action` (an invertible map of
  one copy onto the other that intertwines the action); `total_spin_commutators`,
  `total_spin_smul`, `no_line_kept_in_mixed_block` (the action on a copy keeps no line).
* I.09.P02 (2) — `rotation_has_axis`, `rotation_has_axis_and_angle`,
  `every_rotation_is_conjugation` (every rotation of three coordinates has an axis and an angle).

### Classical physics

* II.02.C05 — `fullSecondOrderOperator`, `full_operator_under_reciprocal_block`,
  `full_operator_preserved_iff`, `principal_part_of_preserved_operator` (the operator with terms
  of lower order).
* II.05.T04 (2) — `timeBracket`, `totalRate`, `pd_timeBracket`, `timeBracket_differentiable`,
  `conserved_bracket_time_dependent`, `conserved_product_time_dependent`,
  `IsTimeCanonicalSolution`, `total_rate_along_solution`, `conserved_iff_total_rate_zero`,
  `bracket_and_product_conserved_time_dependent` (observables and Hamiltonian that depend
  explicitly on the time).
* II.04.T05 — `integral_curves_eqOn_interval`, `graph_curve_satisfies_canonical_equations`,
  `graph_carried_into_itself` (the graph is carried into itself, by the uniqueness of the
  solutions).
* II.07.C02 — `scalar_mixed_derivatives` (`∂ₜ∇σ = ∇∂ₜσ`), `scalar_balances_of_function` (the
  balances of the scalar, joined, for a function of time and place),
  `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions` (the addition of
  the balances of field and scalar); `field_energy_balance_of_functions`,
  `field_momentum_balance_of_functions` (the two balances of the field, joined, with the
  equations of the field as hypotheses).

### Quantum physics

* III.01.T04 (1) — `selfadjoint_heavy_levels_card`, `selfadjoint_weighted_levels_countable` (the
  two counts for levels of any multiplicity).
* III.06.C02 — `smoothFields`, `mem_smoothFields`, `gammaOperator`, `boxOperator`,
  `gamma_operator_squared`, `factorization_on_smooth_fields`,
  `smooth_first_order_solution_second_order` (the factorization and the step for a solution, for
  `Γ = γ^ν ∂_ν` on smooth functions).

### Correspondences

* IV.03.T02 — `wavePartial`, `waveMomentum`, `waveEnergy`, `wave_energy_momentum_commutator`
  (the commutator of the energy operator with the momentum on smooth functions).
* IV.03.C02 — `mean_amplitude_equation_several_modes` (several modes together, vector states).
* IV.05.T03 — `energy_variance_two_forms`, `canonical_energy_variance` (the two forms of the
  variance of the energy).
* IV.06.T03 — `length_factor_hamiltonian_gradients`, `acceleration_at_rest_with_length_factor`,
  `acceleration_at_rest_pair_of_factors` (the acceleration at rest with the factor of lengths).
* IV.08.X02 — `sqrt_two_family_continuous_multiplicative` (the family `r ↦ r^√2` is continuous
  and multiplicative on the positive ratios).
-/

open MeasureTheory Filter Topology

namespace PhaseOne.CoverageClosing

/-! ## I.14.T05: the multiplications by real functions are self-adjoint -/

section MultiplicationSelfAdjoint

open PhaseOne.CoverageFoundationsRemainder LinearPMap
open scoped ComplexConjugate

/-- I.14.T05: the multiplication by a real function `g` on the square-integrable functions of the
line, as an operator with its maximal domain, the functions that it keeps square-integrable
(`multiplicationDomain`, `multiplicationOperator`). -/
noncomputable def multiplicationPMap (g : ℝ → ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ⟨multiplicationDomain g, multiplicationOperator g⟩

/-- The set on which `|g| ≤ n`. -/
private def levelSet (g : ℝ → ℝ) (n : ℕ) : Set ℝ := {x : ℝ | |g x| ≤ (n : ℝ)}

/-- I.14.T05: the set on which `|g| ≤ n` is measurable for measurable `g`. -/
private theorem levelSet_measurable (g : ℝ → ℝ) (hg : Measurable g) (n : ℕ) :
    MeasurableSet (levelSet g n) :=
  measurableSet_le hg.abs measurable_const

/-- I.14.T05: on the set on which `|g| ≤ n`, `g` is bounded by `n`. -/
private theorem levelSet_bound (g : ℝ → ℝ) (n : ℕ) : ∀ x ∈ levelSet g n, |g x| ≤ (n : ℝ) :=
  fun _ hx => hx

/-- I.14.T05: membership in the domain of the multiplication by `g`. -/
private theorem mem_multiplicationDomain_iff (g : ℝ → ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ψ ∈ multiplicationDomain g ↔ MemLp (fun x => ((g x : ℝ) : ℂ) * ψ x) 2 volume := Iff.rfl

/-- A square-integrable function cut off to a set on which `g` is bounded lies in the domain of
the multiplication by `g`. -/
private theorem truncation_mem_domain (g : ℝ → ℝ) (hg : Measurable g) (S : Set ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, |g x| ≤ c) (h : ℝ → ℂ) (hh : MemLp (S.indicator h) 2 volume) :
    hh.toLp _ ∈ multiplicationDomain g := by
  rw [mem_multiplicationDomain_iff]
  have hgm : AEStronglyMeasurable (fun x => ((g x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp hg).aestronglyMeasurable
  refine MemLp.of_le_mul (c := c) (Lp.memLp (hh.toLp _))
    (hgm.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hxs : x ∈ S
  · exact mul_le_mul_of_nonneg_right (hc x hxs) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hxs, norm_zero, mul_zero, mul_zero]

/-- I.14.T05: a function that vanishes almost everywhere on each set `|g| ≤ n` vanishes almost
everywhere. -/
private theorem ae_zero_of_levels (g : ℝ → ℝ) (h : ℝ → ℂ)
    (H : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ levelSet g n → h x = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = 0 := by
  rw [← ae_all_iff] at H
  filter_upwards [H] with x hx
  exact hx ⌈|g x|⌉₊ (show |g x| ≤ ((⌈|g x|⌉₊ : ℕ) : ℝ) from Nat.le_ceil _)

/-- I.14.T05: a function whose cut-off to a set has square integral zero vanishes almost everywhere
on the set. -/
private theorem ae_zero_on_set (S : Set ℝ) (h : ℝ → ℂ) (hh : MemLp (S.indicator h) 2 volume)
    (hint : ∫ x, (((‖S.indicator h x‖ ^ 2 : ℝ)) : ℂ) = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S → h x = 0 := by
  have hi : Integrable (fun x => ‖S.indicator h x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have h0 : ∫ x, ‖S.indicator h x‖ ^ 2 = 0 := by
    rw [integral_complex_ofReal] at hint
    exact_mod_cast hint
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => by positivity) hi).mp h0
  filter_upwards [hz] with x hx hxs
  have hx' : ‖S.indicator h x‖ ^ 2 = 0 := hx
  rw [Set.indicator_of_mem hxs] at hx'
  exact norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp hx')

/-- **I.14.T05**: the maximal domain of the multiplication by a real measurable function on the
square-integrable functions of the line is dense. -/
theorem multiplication_domain_dense (g : ℝ → ℝ) (hg : Measurable g) :
    Dense (multiplicationDomain g : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_orthogonal] at hφ
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_zero_of_levels g φ fun n => ?_
  have hh : MemLp ((levelSet g n).indicator φ) 2 volume :=
    (Lp.memLp φ).indicator (levelSet_measurable g hg n).nullMeasurableSet
  refine ae_zero_on_set (levelSet g n) φ hh ?_
  have h0 := hφ (hh.toLp _) (truncation_mem_domain g hg _ _ (levelSet_bound g n) φ hh)
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx]
  by_cases hxs : x ∈ levelSet g n
  · rw [Set.indicator_of_mem hxs, inner_self_eq_norm_sq_to_K]
    norm_cast
  · rw [Set.indicator_of_notMem hxs]; simp

/-- **I.14.T05**: the multiplication by a real function is symmetric on its domain. -/
theorem multiplication_isFormalAdjoint (g : ℝ → ℝ) :
    (multiplicationPMap g).IsFormalAdjoint (multiplicationPMap g) := by
  intro x y
  show inner ℂ (multiplicationOperator g x) (y : Lp ℂ 2 (volume : Measure ℝ))
    = inner ℂ (x : Lp ℂ 2 (volume : Measure ℝ)) (multiplicationOperator g y)
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multiplicationOperator_ae g x, multiplicationOperator_ae g y] with a ha hb
  rw [ha, hb, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- The domain of the adjoint of a multiplication lies in the domain of the multiplication. -/
private theorem adjoint_domain_le (g : ℝ → ℝ) (hg : Measurable g)
    (φ w : Lp ℂ 2 (volume : Measure ℝ))
    (hadj : ∀ ψ : multiplicationDomain g,
      inner ℂ w (ψ : Lp ℂ 2 (volume : Measure ℝ)) = inner ℂ φ (multiplicationOperator g ψ)) :
    φ ∈ multiplicationDomain g := by
  have hgm : AEStronglyMeasurable (fun x => ((g x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp hg).aestronglyMeasurable
  obtain ⟨h, hh0⟩ : ∃ h : ℝ → ℂ, h = fun x => w x - ((g x : ℝ) : ℂ) * φ x := ⟨_, rfl⟩
  have hval : ∀ x, h x = w x - ((g x : ℝ) : ℂ) * φ x := fun x => by rw [hh0]
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), h x = 0 := by
    refine ae_zero_of_levels g h fun n => ?_
    obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = levelSet g n := ⟨_, rfl⟩
    have hS : MeasurableSet S := hSdef ▸ levelSet_measurable g hg n
    have hSb : ∀ x ∈ S, |g x| ≤ (n : ℝ) := hSdef ▸ levelSet_bound g n
    rw [← hSdef]
    have h1 : MemLp (S.indicator (fun x => (w x : ℂ))) 2 volume :=
      (Lp.memLp w).indicator hS.nullMeasurableSet
    have h2 : MemLp (S.indicator (fun x => ((g x : ℝ) : ℂ) * φ x)) 2 volume := by
      refine MemLp.of_le_mul (c := (n : ℝ)) (Lp.memLp φ)
        ((hgm.mul (Lp.aestronglyMeasurable φ)).indicator hS) (Eventually.of_forall fun x => ?_)
      by_cases hxs : x ∈ S
      · rw [Set.indicator_of_mem hxs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hSb x hxs) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hxs, norm_zero]; positivity
    have hh : MemLp (S.indicator h) 2 volume := by
      have e : S.indicator h = fun x => S.indicator (fun x => (w x : ℂ)) x
          - S.indicator (fun x => ((g x : ℝ) : ℂ) * φ x) x := by
        funext x
        by_cases hxs : x ∈ S
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hval]
        · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
            Set.indicator_of_notMem hxs, sub_zero]
      rw [e]
      exact h1.sub h2
    refine ae_zero_on_set S h hh ?_
    have hmem := truncation_mem_domain g hg S n hSb h hh
    obtain ⟨ψ, hψ⟩ : ∃ ψ : multiplicationDomain g,
        (ψ : Lp ℂ 2 (volume : Measure ℝ)) = hh.toLp _ := ⟨⟨_, hmem⟩, rfl⟩
    have hψae : (ψ : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] S.indicator h := by
      rw [hψ]; exact hh.coeFn_toLp
    have e1 : inner ℂ w (ψ : Lp ℂ 2 (volume : Measure ℝ))
        = ∫ x, inner ℂ (w x) ((ψ : Lp ℂ 2 (volume : Measure ℝ)) x) := L2.inner_def _ _
    have e2 : inner ℂ φ (multiplicationOperator g ψ)
        = ∫ x, inner ℂ (φ x) ((multiplicationOperator g ψ) x) := L2.inner_def _ _
    have e3 := integral_sub (L2.integrable_inner (𝕜 := ℂ) w (ψ : Lp ℂ 2 (volume : Measure ℝ)))
      (L2.integrable_inner (𝕜 := ℂ) φ (multiplicationOperator g ψ))
    have e : ∫ x, (inner ℂ (w x) ((ψ : Lp ℂ 2 (volume : Measure ℝ)) x)
        - inner ℂ (φ x) ((multiplicationOperator g ψ) x)) = 0 := by
      rw [e3, ← e1, ← e2, hadj ψ, sub_self]
    rw [← e]
    refine integral_congr_ae ?_
    filter_upwards [hψae, multiplicationOperator_ae g ψ] with x hx1 hx2
    rw [hx2, hx1]
    by_cases hxs : x ∈ S
    · rw [Set.indicator_of_mem hxs]
      have e1 : inner ℂ (φ x) (((g x : ℝ) : ℂ) * h x)
          = inner ℂ (((g x : ℝ) : ℂ) * φ x) (h x) := by
        rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
      rw [e1, ← inner_sub_left, ← hval x, inner_self_eq_norm_sq_to_K]
      norm_cast
    · rw [Set.indicator_of_notMem hxs]; simp
  rw [mem_multiplicationDomain_iff]
  refine (Lp.memLp w).ae_eq ?_
  filter_upwards [hzero] with x hx
  rw [hval] at hx
  exact sub_eq_zero.mp hx

/-- **I.14.T05**, "the multiplications by real functions on their maximal domains are
self-adjoint": for a real measurable function `g` (in particular a continuous one), the
multiplication by `g` on the square-integrable functions of the line, with the domain of the
functions that it keeps square-integrable, is self-adjoint: its adjoint has the same domain and
is the same operator. -/
theorem multiplication_isSelfAdjoint (g : ℝ → ℝ) (hg : Measurable g) :
    IsSelfAdjoint (multiplicationPMap g) := by
  have hT : Dense ((multiplicationPMap g).domain : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
    multiplication_domain_dense g hg
  have hle : multiplicationPMap g ≤ (multiplicationPMap g)† :=
    (multiplication_isFormalAdjoint g).le_adjoint hT
  have hdom : ((multiplicationPMap g)†).domain ≤ (multiplicationPMap g).domain := by
    intro φ hφ
    exact adjoint_domain_le g hg φ ((multiplicationPMap g)† ⟨φ, hφ⟩)
      (fun ψ => adjoint_isFormalAdjoint hT ⟨φ, hφ⟩ ψ)
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- **I.14.T05**, "all three are self-adjoint": the three energies of the last statement are
self-adjoint, each as a multiplication on its maximal domain in the square-integrable functions
of the line: the multiplication by zero (the zero operator, defined on the whole space, of pure
point type), the multiplication by `x` (of continuous type,
`multiplication_by_coordinate_continuous_type`) and the multiplication by `min(x, 0)` (of mixed
type, `multiplication_by_min_zero_mixed_type`). -/
theorem coordinate_and_min_zero_multiplications_selfAdjoint :
    IsSelfAdjoint (multiplicationPMap fun _ => 0) ∧
      IsSelfAdjoint (multiplicationPMap fun x => x) ∧
      IsSelfAdjoint (multiplicationPMap fun x => min x 0) :=
  ⟨multiplication_isSelfAdjoint _ measurable_const, multiplication_isSelfAdjoint _ measurable_id,
    multiplication_isSelfAdjoint _ (measurable_id.min measurable_const)⟩

end MultiplicationSelfAdjoint

/-! ## I.05.X04: one constant for each class; the class is contractible -/

section WindingClassConstant

/-- **I.05.X04**, "the response fixes the action up to one constant for each class", for actions
that have only a derivative along each straight line of histories: let the histories form a real
vector space `H` (no norm is used), with the two linear readings `e₀`, `e₁` of the ends, and let a
class be given by the values `a` and `c` of the ends (for the class of winding number `w`,
`c = b + 2π w`). If at every history `q` of the class and for every variation `v` that vanishes at
both ends the two functionals `S`, `S'` have the same derivative `α q v` of `s ↦ S(q + s v)` at
`s = 0` (the same response), then they differ on the class by one constant: two histories of the
class differ by such a variation, and along the straight line between them the difference of the
two actions has derivative zero. -/
theorem one_constant_from_directional_derivatives {H : Type*} [AddCommGroup H] [Module ℝ H]
    (e₀ e₁ : H →ₗ[ℝ] ℝ) (a c : ℝ) (S S' : H → ℝ) (α : H → H → ℝ)
    (hS : ∀ q v, e₀ q = a → e₁ q = c → e₀ v = 0 → e₁ v = 0 →
      HasDerivAt (fun s : ℝ => S (q + s • v)) (α q v) 0)
    (hS' : ∀ q v, e₀ q = a → e₁ q = c → e₀ v = 0 → e₁ v = 0 →
      HasDerivAt (fun s : ℝ => S' (q + s • v)) (α q v) 0) :
    ∃ k : ℝ, ∀ q, e₀ q = a → e₁ q = c → S q = S' q + k := by
  have key : ∀ q₀ q₁, e₀ q₀ = a → e₁ q₀ = c → e₀ q₁ = a → e₁ q₁ = c →
      S q₁ - S' q₁ = S q₀ - S' q₀ := by
    intro q₀ q₁ h00 h01 h10 h11
    set v := q₁ - q₀ with hv
    have hv0 : e₀ v = 0 := by rw [hv, map_sub, h00, h10, sub_self]
    have hv1 : e₁ v = 0 := by rw [hv, map_sub, h01, h11, sub_self]
    -- the derivative along the line at every parameter
    have line : ∀ (T : H → ℝ), (∀ q v, e₀ q = a → e₁ q = c → e₀ v = 0 → e₁ v = 0 →
        HasDerivAt (fun s : ℝ => T (q + s • v)) (α q v) 0) →
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => T (q₀ + r • v)) (α (q₀ + s • v) v) s := by
      intro T hT s
      have hq0 : e₀ (q₀ + s • v) = a := by rw [map_add, map_smul, hv0, h00]; simp
      have hq1 : e₁ (q₀ + s • v) = c := by rw [map_add, map_smul, hv1, h01]; simp
      have h := hT (q₀ + s • v) v hq0 hq1 hv0 hv1
      have hshift : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
      have h' : HasDerivAt (fun u : ℝ => T (q₀ + s • v + u • v)) (α (q₀ + s • v) v)
          ((fun r : ℝ => r - s) s) := by
        simp only [sub_self]; exact h
      have hcomp := HasDerivAt.comp (h := fun r : ℝ => r - s) s h' hshift
      have e : (fun r : ℝ => T (q₀ + r • v))
          = (fun u : ℝ => T (q₀ + s • v + u • v)) ∘ fun r : ℝ => r - s := by
        funext r
        simp only [Function.comp_apply]
        congr 1
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      rw [e]
      simpa using hcomp
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => S (q₀ + r • v) - S' (q₀ + r • v)) 0 s := by
      intro s
      have := (line S hS s).fun_sub (line S' hS' s)
      rw [sub_self] at this
      exact this
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) 1 0
    have e1 : q₀ + (1 : ℝ) • v = q₁ := by rw [one_smul, hv]; abel
    have e0 : q₀ + (0 : ℝ) • v = q₀ := by rw [zero_smul, add_zero]
    simp only [e1, e0] at hconst
    exact hconst
  by_cases hne : ∃ q₀, e₀ q₀ = a ∧ e₁ q₀ = c
  · obtain ⟨q₀, h00, h01⟩ := hne
    refine ⟨S q₀ - S' q₀, fun q h0 h1 => ?_⟩
    have := key q₀ q h00 h01 h0 h1
    linarith
  · exact ⟨0, fun q h0 h1 => absurd ⟨q, h0, h1⟩ hne⟩

/-- **I.05.X04**, the one constant for each class, for histories on the circle written through
their functions on the line: a history from `a` to `b` of winding number `w` is a function `q` with
`q 0 = a` and `q 1 = b + 2π w`. If two functionals `S`, `S'` of these functions have, at every
such history and for every variation `v` that vanishes at both ends, the same derivative along
the straight line `s ↦ q + s v`, then there is one constant `k w` for each class with
`S = S' + k w` on the class `w`. -/
theorem one_constant_for_each_winding_class (a b : ℝ) (S S' : (ℝ → ℝ) → ℝ)
    (α : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (hS : ∀ (w : ℤ) (q v : ℝ → ℝ), q 0 = a → q 1 = b + 2 * Real.pi * w → v 0 = 0 → v 1 = 0 →
      HasDerivAt (fun s : ℝ => S (q + s • v)) (α q v) 0)
    (hS' : ∀ (w : ℤ) (q v : ℝ → ℝ), q 0 = a → q 1 = b + 2 * Real.pi * w → v 0 = 0 → v 1 = 0 →
      HasDerivAt (fun s : ℝ => S' (q + s • v)) (α q v) 0) :
    ∃ k : ℤ → ℝ, ∀ (w : ℤ) (q : ℝ → ℝ), q 0 = a → q 1 = b + 2 * Real.pi * w →
      S q = S' q + k w := by
  have h : ∀ w : ℤ, ∃ k : ℝ, ∀ q : ℝ → ℝ, q 0 = a → q 1 = b + 2 * Real.pi * w →
      S q = S' q + k := fun w =>
    one_constant_from_directional_derivatives
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) 0)
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) 1) a (b + 2 * Real.pi * w) S S' α
      (fun q v h0 h1 hv0 hv1 => hS w q v h0 h1 hv0 hv1)
      (fun q v h0 h1 hv0 hv1 => hS' w q v h0 h1 hv0 hv1)
  choose k hk using h
  exact ⟨k, hk⟩

end WindingClassConstant

section WindingClassContractible

open unitInterval

/-- I.05.X04: the class of the continuous histories on the circle that are given by a continuous
function on the line with the ends `a` and `c`. For `c = b + 2π w` it is the class of the
histories from `a` to `b` with winding number `w` (`circle_history_has_lift`). It carries the
topology of uniform convergence. -/
def circleHistoryClass (a c : ℝ) : Set C(I, AddCircle (2 * Real.pi)) :=
  {γ | ∃ q : C(I, ℝ), q 0 = a ∧ q 1 = c ∧ ∀ t, ((q t : ℝ) : AddCircle (2 * Real.pi)) = γ t}

/-- I.05.X04: a continuous function on the interval that starts at zero and whose class on the
circle stays within a distance `ε ≤ π` of zero stays within `ε` of zero. -/
private theorem small_on_circle_small_on_line (d : C(I, ℝ)) (h0 : d 0 = 0) (ε : ℝ)
    (hε : ε ≤ Real.pi) (h : ∀ t, ‖((d t : ℝ) : AddCircle (2 * Real.pi))‖ < ε) :
    ∀ t, |d t| < ε := by
  by_contra hcon
  rw [not_forall] at hcon
  obtain ⟨t₁, ht₁⟩ := hcon
  rw [not_lt] at ht₁
  have hε0 : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have hf : Continuous fun t : I => |d t| := (map_continuous d).abs
  have hmem : ε ∈ Set.Icc ((fun t : I => |d t|) 0) ((fun t : I => |d t|) t₁) := by
    simp only [Set.mem_Icc, h0, abs_zero]
    exact ⟨hε0.le, ht₁⟩
  obtain ⟨t₂, ht₂⟩ := intermediate_value_univ (0 : I) t₁ hf hmem
  simp only at ht₂
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hle : |d t₂| ≤ |2 * Real.pi| / 2 := by
    rw [ht₂, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith
  have := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp).mpr hle
  have h2 := h t₂
  rw [this, ht₂] at h2
  exact lt_irrefl _ h2

/-- **I.05.X04**, "each class is contractible", for the class as a space of histories on the
circle: the continuous histories on the circle that are given by a function on the line with the
ends `a` and `c` (for `c = b + 2π w`: the histories from `a` to `b` with winding number `w`),
with the topology of uniform convergence, form a contractible space. The function on the line and
the history on the circle depend continuously on each other, and the functions on the line with
fixed ends form a convex set, contracted along straight lines. -/
theorem circle_history_class_contractible (a c : ℝ) :
    ContractibleSpace (circleHistoryClass a c) := by
  set s : Set C(I, ℝ) := {q | q 0 = a ∧ q 1 = c} with hs
  have hconv : Convex ℝ s := by
    intro q hq q' hq' u v _ _ huv
    refine ⟨?_, ?_⟩
    · show u * q 0 + v * q' 0 = a
      rw [hq.1, hq'.1, ← add_mul, huv, one_mul]
    · show u * q 1 + v * q' 1 = c
      rw [hq.2, hq'.2, ← add_mul, huv, one_mul]
  have hne : s.Nonempty :=
    ⟨⟨fun t : I => a + (t : ℝ) * (c - a), by fun_prop⟩, by simp, by simp⟩
  have : ContractibleSpace s := hconv.contractibleSpace hne
  let π : C(ℝ, AddCircle (2 * Real.pi)) := ⟨fun x => (x : AddCircle (2 * Real.pi)),
    AddCircle.continuous_mk' _⟩
  -- equal classes on the circle and equal starts give equal functions
  have huniq : ∀ q q' : C(I, ℝ), q 0 = q' 0 →
      (∀ t, ((q t : ℝ) : AddCircle (2 * Real.pi)) = ((q' t : ℝ) : AddCircle (2 * Real.pi))) →
      q = q' := by
    intro q q' h0 hqq
    ext t
    by_contra hne'
    have hpos : 0 < |q' t - q t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne'))
    set ε := min (|q' t - q t|) Real.pi with hεdef
    have hε0 : 0 < ε := lt_min hpos Real.pi_pos
    have hsmall := small_on_circle_small_on_line (q' - q) (by simp [h0]) ε (min_le_right _ _)
      (fun u => by
        have : (((q' - q) u : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
          simp only [ContinuousMap.sub_apply, AddCircle.coe_sub, hqq u, sub_self]
        rw [this, norm_zero]; exact hε0) t
    simp only [ContinuousMap.sub_apply] at hsmall
    exact absurd hsmall (not_lt.mpr (min_le_left _ _))
  let toFun : s → circleHistoryClass a c := fun q =>
    ⟨π.comp q.1, ⟨q.1, q.2.1, q.2.2, fun _ => rfl⟩⟩
  have hinj : Function.Injective toFun := by
    intro q q' h
    have h' : π.comp q.1 = π.comp q'.1 := congrArg Subtype.val h
    apply Subtype.ext
    refine huniq q.1 q'.1 (by rw [q.2.1, q'.2.1]) fun t => ?_
    exact congrArg (fun g : C(I, AddCircle (2 * Real.pi)) => g t) h'
  have hsurj : Function.Surjective toFun := by
    rintro ⟨γ, q, h0, h1, hq⟩
    refine ⟨⟨q, h0, h1⟩, Subtype.ext ?_⟩
    ext t
    exact hq t
  let e : s ≃ circleHistoryClass a c := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  have hcont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_postcomp π).comp continuous_subtypeVal
  have hdist : ∀ (q q' : s) (ε : ℝ), ε ≤ Real.pi → dist (e q) (e q') < ε → dist q q' < ε := by
    intro q q' ε hε hd
    have hε0 : 0 < ε := lt_of_le_of_lt dist_nonneg hd
    have hd' : dist (π.comp q.1) (π.comp q'.1) < ε := hd
    rw [ContinuousMap.dist_lt_iff hε0] at hd'
    have hsmall := small_on_circle_small_on_line (q.1 - q'.1)
      (by simp [q.2.1, q'.2.1]) ε hε (fun u => by
        have := hd' u
        rw [dist_eq_norm] at this
        rw [ContinuousMap.sub_apply, AddCircle.coe_sub]
        exact this)
    show dist q.1 q'.1 < ε
    rw [ContinuousMap.dist_lt_iff hε0]
    intro u
    rw [Real.dist_eq]
    exact hsmall u
  have hcontinv : Continuous e.symm := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, fun x hx => ?_⟩
    have := hdist (e.symm x) (e.symm y) (min ε Real.pi) (min_le_right _ _) (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hx)
    exact lt_of_lt_of_le this (min_le_left _ _)
  let E : s ≃ₜ circleHistoryClass a c :=
    { toEquiv := e, continuous_toFun := hcont, continuous_invFun := hcontinv }
  exact E.symm.contractibleSpace

end WindingClassContractible

/-! ## I.14.X03: the dimensions of the blocks and of the two copies; the intertwiner -/

section BlockDimensions

open AbstractPhysics.Unification.FurtherStatements AbstractPhysics.AbstractStructure.Action
open PhaseOne.CoverageFoundationsRemainder Module

/-- I.14.X03: a configuration of three labels is the triple of its values. -/
private theorem point_eta (x : Fin 3 → Fin 2) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

/-- I.14.X03: the exchange of the first two systems on a triple of labels. -/
private theorem swap01_point (p q r : Fin 2) : ![p, q, r] ∘ Equiv.swap (0 : Fin 3) 1 = ![q, p, r] := by
  funext i; fin_cases i <;> rfl

/-- I.14.X03: the exchange of the first and third systems on a triple of labels. -/
private theorem swap02_point (p q r : Fin 2) : ![p, q, r] ∘ Equiv.swap (0 : Fin 3) 2 = ![r, q, p] := by
  funext i; fin_cases i <;> rfl

/-- I.14.X03: the exchange of the last two systems on a triple of labels. -/
private theorem swap12_point (p q r : Fin 2) : ![p, q, r] ∘ Equiv.swap (1 : Fin 3) 2 = ![p, r, q] := by
  funext i; fin_cases i <;> rfl

/-- I.14.X03: a property of all triples of labels holds for all configurations. -/
private theorem all_points {P : (Fin 3 → Fin 2) → Prop} (h : ∀ p q r, P ![p, q, r]) : ∀ x, P x := by
  intro x; rw [point_eta x]; exact h _ _ _

/-- I.14.X03: the block of the functions of three two-valued labels on which the quadratic
invariant `¾ + P₀₁ + P₀₂ + P₁₂` (`quadInv`) has the value `c`. -/
def invariantBlock (c : ℂ) : Submodule ℂ ((Fin 3 → Fin 2) → ℂ) where
  carrier := {f | ∀ x, quadInv f x = c * f x}
  zero_mem' := by intro x; simp [quadInv]
  add_mem' := by
    intro f g hf hg x
    have h1 := hf x
    have h2 := hg x
    simp only [quadInv, Pi.add_apply] at h1 h2 ⊢
    linear_combination h1 + h2
  smul_mem' := by
    intro k f hf x
    have h1 := hf x
    simp only [quadInv, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination k * h1

/-- I.14.X03: the part of the block with the value `¾` (the functions whose three exchanges sum to
zero) on which the exchange of the first two systems has the value `ε`. -/
def mixedPart (ε : ℂ) : Submodule ℂ ((Fin 3 → Fin 2) → ℂ) where
  carrier := {f | (∀ x, f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2) = 0)
    ∧ ∀ x, f (x ∘ Equiv.swap 0 1) = ε * f x}
  zero_mem' := by constructor <;> intro x <;> simp
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    constructor
    · intro x
      simp only [Pi.add_apply]
      linear_combination hf1 x + hg1 x
    · intro x
      simp only [Pi.add_apply]
      linear_combination hf2 x + hg2 x
  smul_mem' := by
    rintro k f ⟨hf1, hf2⟩
    constructor
    · intro x
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination k * hf1 x
    · intro x
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination k * hf2 x

/-- I.14.X03: the block with the value `¾` is the space of the functions whose three exchanges sum
to zero, the block of `quadInv_mixed` and `mixed_block_is_two_copies`. -/
theorem mem_invariantBlock_three_quarters (f : (Fin 3 → Fin 2) → ℂ) :
    f ∈ invariantBlock (3 / 4) ↔
      ∀ x, f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2) = 0 := by
  constructor
  · intro h x
    have := h x
    simp only [quadInv] at this
    linear_combination this
  · intro h x
    exact quadInv_mixed f h x

/-- I.14.X03: the condition of a block on the triples of labels. -/
private theorem block_equations (c : ℂ) (f : (Fin 3 → Fin 2) → ℂ) (h : f ∈ invariantBlock c)
    (p q r : Fin 2) :
    (3 / 4 : ℂ) * f ![p, q, r] + f ![q, p, r] + f ![r, q, p] + f ![p, r, q] = c * f ![p, q, r] := by
  have := h ![p, q, r]
  simpa only [quadInv, swap01_point, swap02_point, swap12_point] using this

/-- I.14.X03: a function that meets the condition on all triples of labels lies in the block. -/
private theorem block_of_equations (c : ℂ) (f : (Fin 3 → Fin 2) → ℂ)
    (h : ∀ p q r : Fin 2, (3 / 4 : ℂ) * f ![p, q, r] + f ![q, p, r] + f ![r, q, p] + f ![p, r, q]
      = c * f ![p, q, r]) : f ∈ invariantBlock c := by
  refine all_points fun p q r => ?_
  simpa only [quadInv, swap01_point, swap02_point, swap12_point] using h p q r

/-- I.14.X03: the two conditions of a part of the block on the triples of labels. -/
private theorem part_equations (ε : ℂ) (f : (Fin 3 → Fin 2) → ℂ) (h : f ∈ mixedPart ε)
    (p q r : Fin 2) :
    f ![q, p, r] + f ![r, q, p] + f ![p, r, q] = 0 ∧ f ![q, p, r] = ε * f ![p, q, r] := by
  have h1 := h.1 ![p, q, r]
  have h2 := h.2 ![p, q, r]
  simp only [swap01_point, swap02_point, swap12_point] at h1 h2
  exact ⟨h1, h2⟩

/-- I.14.X03: a function that meets the two conditions on all triples of labels lies in the part. -/
private theorem part_of_equations (ε : ℂ) (f : (Fin 3 → Fin 2) → ℂ)
    (h : ∀ p q r : Fin 2,
      f ![q, p, r] + f ![r, q, p] + f ![p, r, q] = 0 ∧ f ![q, p, r] = ε * f ![p, q, r]) :
    f ∈ mixedPart ε := by
  constructor
  · refine all_points fun p q r => ?_
    simpa only [swap01_point, swap02_point, swap12_point] using (h p q r).1
  · refine all_points fun p q r => ?_
    simpa only [swap01_point, swap02_point, swap12_point] using (h p q r).2

/-- A function of the three labels from its eight values. -/
private def ofValues (c : Fin 2 → Fin 2 → Fin 2 → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun x => c (x 0) (x 1) (x 2)

/-- I.14.X03: the value at a triple of labels of the function given by its eight values. -/
private theorem ofValues_point (c : Fin 2 → Fin 2 → Fin 2 → ℂ) (p q r : Fin 2) :
    ofValues c ![p, q, r] = c p q r := rfl

/-- **I.14.X03**, the dimension of the block with the value `15/4`: the functions of three
two-valued labels on which the quadratic invariant has the value `15/4` form a space of dimension
four (the symmetric functions, by `quadInv_symmetric`). -/
theorem symmetric_block_dimension : finrank ℂ (invariantBlock (15 / 4)) = 4 := by
  let e : invariantBlock (15 / 4) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun f => ![f.1 ![0, 0, 0], f.1 ![1, 0, 0], f.1 ![1, 1, 0], f.1 ![1, 1, 1]]
      map_add' := by intro f g; ext i; fin_cases i <;> rfl
      map_smul' := by intro k f; ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨ofValues ![![![v 0, v 1], ![v 1, v 2]], ![![v 1, v 2], ![v 2, v 3]]], by
        refine block_of_equations _ _ fun p q r => ?_
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp <;> ring⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have E := block_equations _ f hf
        have a1 := E 1 0 0
        have a2 := E 0 1 0
        have a3 := E 0 0 1
        have b1 := E 1 1 0
        have b2 := E 1 0 1
        have b3 := E 0 1 1
        have c1 : f ![0, 1, 0] = f ![1, 0, 0] := by linear_combination (1 / 3 : ℂ) * (a1 - a2)
        have c2 : f ![0, 0, 1] = f ![1, 0, 0] := by linear_combination (1 / 3 : ℂ) * (a1 - a3)
        have c3 : f ![1, 0, 1] = f ![1, 1, 0] := by linear_combination (1 / 3 : ℂ) * (b1 - b2)
        have c4 : f ![0, 1, 1] = f ![1, 1, 0] := by linear_combination (1 / 3 : ℂ) * (b1 - b3)
        apply Subtype.ext
        refine funext (all_points fun p q r => ?_)
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [c1, c2, c3, c4]
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [ofValues_point] }
  rw [e.finrank_eq, finrank_fin_fun]

/-- **I.14.X03**, the dimension of the block with the value `¾`: the functions on which the
quadratic invariant has the value `¾` (those whose three exchanges sum to zero) form a space of
dimension four. -/
theorem mixed_block_dimension : finrank ℂ (invariantBlock (3 / 4)) = 4 := by
  let e : invariantBlock (3 / 4) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun f => ![f.1 ![1, 0, 0], f.1 ![0, 1, 0], f.1 ![1, 1, 0], f.1 ![1, 0, 1]]
      map_add' := by intro f g; ext i; fin_cases i <;> rfl
      map_smul' := by intro k f; ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨ofValues
          ![![![0, -v 0 - v 1], ![v 1, -v 2 - v 3]], ![![v 0, v 3], ![v 2, 0]]], by
        refine block_of_equations _ _ fun p q r => ?_
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp <;> ring⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have E := block_equations _ f hf
        have c1 : f ![0, 0, 0] = 0 := by linear_combination (1 / 3 : ℂ) * E 0 0 0
        have c2 : f ![1, 1, 1] = 0 := by linear_combination (1 / 3 : ℂ) * E 1 1 1
        have c3 : f ![0, 0, 1] = -f ![1, 0, 0] - f ![0, 1, 0] := by linear_combination E 1 0 0
        have c4 : f ![0, 1, 1] = -f ![1, 1, 0] - f ![1, 0, 1] := by linear_combination E 1 1 0
        apply Subtype.ext
        refine funext (all_points fun p q r => ?_)
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [c1, c2, c3, c4]
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [ofValues_point] }
  rw [e.finrank_eq, finrank_fin_fun]

/-- **I.14.X03**, the dimension of the first copy: the part of the block with the value `¾` on
which the exchange of the first two systems has the value `1` has dimension two. -/
theorem mixed_part_plus_dimension : finrank ℂ (mixedPart 1) = 2 := by
  let e : mixedPart 1 ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f => ![f.1 ![1, 0, 0], f.1 ![1, 0, 1]]
      map_add' := by intro f g; ext i; fin_cases i <;> rfl
      map_smul' := by intro k f; ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨ofValues
          ![![![0, -2 * v 0], ![v 0, v 1]], ![![v 0, v 1], ![-2 * v 1, 0]]], by
        refine part_of_equations _ _ fun p q r => ?_
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp <;> ring⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have E := part_equations _ f hf
        have c1 : f ![0, 0, 0] = 0 := by linear_combination (1 / 3 : ℂ) * (E 0 0 0).1
        have c2 : f ![1, 1, 1] = 0 := by linear_combination (1 / 3 : ℂ) * (E 1 1 1).1
        have c3 : f ![0, 1, 0] = f ![1, 0, 0] := by linear_combination (E 1 0 0).2
        have c4 : f ![0, 1, 1] = f ![1, 0, 1] := by linear_combination (E 1 0 1).2
        have c5 : f ![0, 0, 1] = -2 * f ![1, 0, 0] := by
          linear_combination (E 1 0 0).1 - c3
        have c6 : f ![1, 1, 0] = -2 * f ![1, 0, 1] := by
          linear_combination (E 1 1 0).1 - c4
        apply Subtype.ext
        refine funext (all_points fun p q r => ?_)
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [c1, c2, c3, c4, c5, c6]
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [ofValues_point] }
  rw [e.finrank_eq, finrank_fin_fun]

/-- **I.14.X03**, the dimension of the second copy: the part of the block with the value `¾` on
which the exchange of the first two systems has the value `-1` has dimension two. -/
theorem mixed_part_minus_dimension : finrank ℂ (mixedPart (-1)) = 2 := by
  let e : mixedPart (-1) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f => ![f.1 ![1, 0, 0], f.1 ![1, 0, 1]]
      map_add' := by intro f g; ext i; fin_cases i <;> rfl
      map_smul' := by intro k f; ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨ofValues
          ![![![0, 0], ![-v 0, -v 1]], ![![v 0, v 1], ![0, 0]]], by
        refine part_of_equations _ _ fun p q r => ?_
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp⟩
      left_inv := by
        rintro ⟨f, hf⟩
        have E := part_equations _ f hf
        have c1 : f ![0, 0, 0] = 0 := by linear_combination (1 / 2 : ℂ) * (E 0 0 0).2
        have c2 : f ![1, 1, 1] = 0 := by linear_combination (1 / 2 : ℂ) * (E 1 1 1).2
        have c3 : f ![0, 1, 0] = -f ![1, 0, 0] := by linear_combination (E 1 0 0).2
        have c4 : f ![0, 1, 1] = -f ![1, 0, 1] := by linear_combination (E 1 0 1).2
        have c5 : f ![0, 0, 1] = 0 := by linear_combination (1 / 2 : ℂ) * (E 0 0 1).2
        have c6 : f ![1, 1, 0] = 0 := by linear_combination (1 / 2 : ℂ) * (E 1 1 0).2
        apply Subtype.ext
        refine funext (all_points fun p q r => ?_)
        simp only [ofValues_point]
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [c1, c2, c3, c4, c5, c6]
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [ofValues_point] }
  rw [e.finrank_eq, finrank_fin_fun]

/-- I.14.X03: the operator `P₀₂ - P₁₂`, the difference of two exchanges, on the functions of
three two-valued labels. It commutes with the whole action and carries the first copy onto the
second. -/
def exchangeDifference (f : (Fin 3 → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun x => f (x ∘ Equiv.swap 0 2) - f (x ∘ Equiv.swap 1 2)

/-- I.14.X03: the operator `P₀₂ - P₁₂` on a triple of labels. -/
private theorem exchangeDifference_point (f : (Fin 3 → Fin 2) → ℂ) (p q r : Fin 2) :
    exchangeDifference f ![p, q, r] = f ![r, q, p] - f ![p, r, q] := by
  simp only [exchangeDifference, swap02_point, swap12_point]

/-- **I.14.X03**, the operator `P₀₂ - P₁₂` commutes with the whole action: for each component
`S_a`, `S_a (P₀₂ - P₁₂) f = (P₀₂ - P₁₂) S_a f`. -/
theorem exchange_difference_commutes_with_action (a : Fin 3) (f : (Fin 3 → Fin 2) → ℂ) :
    totalSpin a (exchangeDifference f) = exchangeDifference (totalSpin a f) := by
  funext x
  have hlin : totalSpin a (exchangeDifference f) x
      = totalSpin a (fun y => f (y ∘ Equiv.swap 0 2)) x
        - totalSpin a (fun y => f (y ∘ Equiv.swap 1 2)) x := by
    simp only [totalSpin, siteSpin, exchangeDifference, mul_sub, Finset.sum_sub_distrib]
  rw [hlin, total_spin_commutes_with_permutations, total_spin_commutes_with_permutations]
  rfl

/-- **I.14.X03**, the two copies carry the same action: the operator `T = P₀₂ - P₁₂` restricts to
an invertible linear map of the first copy (exchange of the first two systems `1`) onto the second
(exchange `-1`), and it intertwines the action: each component `S_a` keeps the first copy, and
`T (S_a f) = S_a (T f)` for every `f` of the first copy. -/
theorem copies_carry_same_action :
    ∃ T : mixedPart 1 ≃ₗ[ℂ] mixedPart (-1),
      (∀ f : mixedPart 1, (T f : (Fin 3 → Fin 2) → ℂ) = exchangeDifference f.1) ∧
      ∀ (a : Fin 3) (f : mixedPart 1), ∃ h : totalSpin a f.1 ∈ mixedPart 1,
        (T ⟨totalSpin a f.1, h⟩ : (Fin 3 → Fin 2) → ℂ) = totalSpin a (T f : (Fin 3 → Fin 2) → ℂ) := by
  have hmap : ∀ (ε : ℂ) (f : (Fin 3 → Fin 2) → ℂ), ε * ε = 1 → f ∈ mixedPart ε →
      exchangeDifference f ∈ mixedPart (-ε) := by
    intro ε f hε hf
    have E := part_equations _ f hf
    refine part_of_equations _ _ fun p q r => ?_
    simp only [exchangeDifference_point]
    refine ⟨by ring, ?_⟩
    linear_combination (E p r q).2 - (E r q p).2
  have hsq : ∀ (ε : ℂ) (f : (Fin 3 → Fin 2) → ℂ), ε * ε = 1 → f ∈ mixedPart ε →
      exchangeDifference (exchangeDifference f) = (3 : ℂ) • f := by
    intro ε f hε hf
    have E := part_equations _ f hf
    refine funext (all_points fun p q r => ?_)
    simp only [exchangeDifference_point, Pi.smul_apply, smul_eq_mul]
    linear_combination -(E p r q).2 - (E r q p).2 - ε * (E p q r).1 + ε * (E p q r).2
      + f ![p, q, r] * hε
  have hadd : ∀ f g : (Fin 3 → Fin 2) → ℂ,
      exchangeDifference (f + g) = exchangeDifference f + exchangeDifference g := by
    intro f g; funext x; simp only [exchangeDifference, Pi.add_apply]; ring
  have hsmul : ∀ (k : ℂ) (f : (Fin 3 → Fin 2) → ℂ),
      exchangeDifference (k • f) = k • exchangeDifference f := by
    intro k f; funext x; simp only [exchangeDifference, Pi.smul_apply, smul_eq_mul]; ring
  have hpp : (1 : ℂ) * 1 = 1 := by norm_num
  have hmm : (-1 : ℂ) * (-1) = 1 := by norm_num
  let T : mixedPart 1 ≃ₗ[ℂ] mixedPart (-1) :=
    { toFun := fun f => ⟨exchangeDifference f.1, hmap 1 f.1 hpp f.2⟩
      map_add' := by intro f g; exact Subtype.ext (hadd f.1 g.1)
      map_smul' := by intro k f; exact Subtype.ext (hsmul k f.1)
      invFun := fun g => ⟨(1 / 3 : ℂ) • exchangeDifference g.1, by
        have := hmap (-1) g.1 hmm g.2
        rw [neg_neg] at this
        exact (mixedPart 1).smul_mem _ this⟩
      left_inv := by
        intro f
        apply Subtype.ext
        show (1 / 3 : ℂ) • exchangeDifference (exchangeDifference f.1) = f.1
        rw [hsq 1 f.1 hpp f.2, smul_smul]
        norm_num
      right_inv := by
        intro g
        apply Subtype.ext
        show exchangeDifference ((1 / 3 : ℂ) • exchangeDifference g.1) = g.1
        rw [hsmul, hsq (-1) g.1 hmm g.2, smul_smul]
        norm_num }
  refine ⟨T, fun f => rfl, fun a f => ?_⟩
  have hkeep : totalSpin a f.1 ∈ mixedPart 1 :=
    ⟨mixed_block_is_two_copies.1 a f.1 f.2.1, mixed_block_is_two_copies.2.1 a f.1 1 f.2.2⟩
  refine ⟨hkeep, ?_⟩
  show exchangeDifference (totalSpin a f.1) = totalSpin a (exchangeDifference f.1)
  exact (exchange_difference_commutes_with_action a f.1).symm

/-- **I.14.X03**, the relations of the action of three two-component systems: the components
`S_a = Σᵢ s_a⁽ⁱ⁾` satisfy `S₀S₁ - S₁S₀ = i S₂`, `S₁S₂ - S₂S₁ = i S₀`, `S₂S₀ - S₀S₂ = i S₁`. -/
theorem total_spin_commutators (f : (Fin 3 → Fin 2) → ℂ) (x : Fin 3 → Fin 2) :
    totalSpin 0 (totalSpin 1 f) x - totalSpin 1 (totalSpin 0 f) x = Complex.I * totalSpin 2 f x ∧
    totalSpin 1 (totalSpin 2 f) x - totalSpin 2 (totalSpin 1 f) x = Complex.I * totalSpin 0 f x ∧
    totalSpin 2 (totalSpin 0 f) x - totalSpin 0 (totalSpin 2 f) x = Complex.I * totalSpin 1 f x := by
  obtain ⟨F, hF⟩ : ∃ F : Fin 2 → Fin 2 → Fin 2 → ℂ, ∀ g, f g = F (g 0) (g 1) (g 2) :=
    ⟨fun p q r => f ![p, q, r], fun g => by
      congr 1; funext i; fin_cases i <;> rfl⟩
  simp only [totalSpin, siteSpin, hF, Fin.sum_univ_three, Fin.sum_univ_two, Function.update_apply]
  generalize hp : x 0 = p
  generalize hq : x 1 = q
  generalize hr : x 2 = r
  refine ⟨?_, ?_, ?_⟩ <;>
  fin_cases p <;> fin_cases q <;> fin_cases r <;>
    simp [dirMatrix] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- I.14.X03: each component of the action is linear in the function. -/
theorem total_spin_smul (a : Fin 3) (k : ℂ) (f : (Fin 3 → Fin 2) → ℂ) :
    totalSpin a (k • f) = k • totalSpin a f := by
  funext x
  simp only [totalSpin, siteSpin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **I.14.X03**, the action on each copy is irreducible: a function `f ≠ 0` on which the
quadratic invariant has the value `¾` is not a common eigenvector of the three components `S_a`.
A part of dimension two therefore has no line kept by the action, and so no subspace kept by it
other than zero and the whole part. -/
theorem no_line_kept_in_mixed_block (f : (Fin 3 → Fin 2) → ℂ) (hf : f ≠ 0)
    (hq : ∀ x, quadInv f x = (3 / 4 : ℂ) * f x) :
    ¬ ∃ l : Fin 3 → ℂ, ∀ a, totalSpin a f = l a • f := by
  rintro ⟨l, hl⟩
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    exact hf (funext fun y => by
      by_contra hy
      exact h ⟨y, hy⟩)
  have hprod : ∀ a b, totalSpin a (totalSpin b f) x = l b * l a * f x := by
    intro a b
    rw [hl b, total_spin_smul, hl a]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c2, c0, c1⟩ := total_spin_commutators f x
  rw [hprod, hprod, hl 2] at c2
  rw [hprod, hprod, hl 0] at c0
  rw [hprod, hprod, hl 1] at c1
  simp only [Pi.smul_apply, smul_eq_mul] at c2 c0 c1
  have z : ∀ k : ℂ, l 1 * l 0 * f x - l 0 * l 1 * f x = Complex.I * (k * f x) → k = 0 := by
    intro k h
    have h2 : Complex.I * k * f x = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 Complex.I_ne_zero
      · exact h4
    · exact absurd h3 hx
  have l2 : l 2 = 0 := z _ c2
  have l0 : l 0 = 0 := z _ (by linear_combination c0)
  have l1 : l 1 = 0 := z _ (by linear_combination c1)
  have hsum := congrFun (total_spin_square_is_quadInv f) x
  simp only [Fin.sum_univ_three, hprod, l0, l1, l2] at hsum
  rw [hq x] at hsum
  apply hx
  linear_combination (-4 / 3 : ℂ) * hsum

end BlockDimensions

/-! ## I.09.P02 (2): every rotation has an axis and an angle -/

section AxisAndAngle

open Matrix AbstractPhysics.AbstractStructure.Action

/-- I.09.P02 (2): the scalar product of two vectors of three coordinates. -/
private theorem dot_three (v w : Fin 3 → ℝ) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- **I.09.P02 (2)**, the axis: a rotation of three coordinates (an orthogonal matrix of
determinant one) fixes a unit vector. -/
theorem rotation_has_axis (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧ R *ᵥ n = n := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have h1 : R - 1 = -(R * (R - 1)ᵀ) := by
    rw [transpose_sub, transpose_one, mul_sub, hR', mul_one]; abel
  have hd : (R - 1).det = 0 := by
    have h2 := congrArg Matrix.det h1
    rw [det_neg, det_mul, det_transpose, hdet] at h2
    simp only [Fintype.card_fin] at h2
    linarith
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
  have hRv : R *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv
  have hpos : 0 < v ⬝ᵥ v := by
    rw [dot_three]
    have hne : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := by
      rintro ⟨a, b, c⟩
      exact hv0 (by funext i; fin_cases i <;> simp [a, b, c])
    by_contra hle
    rw [not_lt] at hle
    apply hne
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  refine ⟨(1 / Real.sqrt (v ⬝ᵥ v)) • v, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, one_div,
      ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [mulVec_smul, hRv]

/-- I.09.P02 (2): a vector of three coordinates has a unit vector orthogonal to it. -/
private theorem exists_unit_orthogonal (n : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ n ⬝ᵥ u = 0 := by
  by_cases h : n 0 * n 0 + n 1 * n 1 = 0
  · refine ⟨![1, 0, 0], by rw [dot_three]; simp, ?_⟩
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    rw [dot_three]
    simp [h0]
  · have hpos : 0 < n 0 * n 0 + n 1 * n 1 := by
      rcases lt_or_eq_of_le (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)] :
        0 ≤ n 0 * n 0 + n 1 * n 1) with h1 | h1
      · exact h1
      · exact absurd h1.symm h
    set s := Real.sqrt (n 0 * n 0 + n 1 * n 1) with hs
    have hs2 : s * s = n 0 * n 0 + n 1 * n 1 := Real.mul_self_sqrt hpos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨![n 1 / s, -(n 0) / s, 0], ?_, ?_⟩
    · simp only [dot_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      field_simp
      linarith
    · simp only [dot_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      field_simp
      ring

/-- **I.09.P02 (2)**, "every rotation of the three coordinates is a rotation by an angle about an
axis": for an orthogonal matrix `R` of determinant one there are a unit vector `n` and an angle
`θ` with `R v = cos θ v + sin θ n × v + (1 - cos θ)(n · v) n` for every `v`. -/
theorem rotation_has_axis_and_angle (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (hdet : R.det = 1) :
    ∃ (n : Fin 3 → ℝ) (θ : ℝ), n ⬝ᵥ n = 1 ∧ ∀ v : Fin 3 → ℝ,
      R *ᵥ v = Real.cos θ • v + Real.sin θ • (crossProduct n) v
        + ((1 - Real.cos θ) * n ⬝ᵥ v) • n := by
  obtain ⟨n, hnn, hRn⟩ := rotation_has_axis R hR hdet
  obtain ⟨u, huu, hnu⟩ := exists_unit_orthogonal n
  have hnn' := hnn
  have huu' := huu
  have hnu' := hnu
  rw [dot_three] at hnn' huu' hnu'
  -- the frame of the axis, a unit vector orthogonal to it, and their cross product
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q =
    !![n 0, u 0, n 1 * u 2 - n 2 * u 1;
       n 1, u 1, n 2 * u 0 - n 0 * u 2;
       n 2, u 2, n 0 * u 1 - n 1 * u 0] := ⟨_, rfl⟩
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hQdef, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination hnn'
        | linear_combination hnu'
        | linear_combination huu'
        | ring1
        | linear_combination (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * hnn' + huu'
            - (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) * hnu'
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQe : Q *ᵥ ![1, 0, 0] = n := by
    funext i
    fin_cases i <;> simp [hQdef, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨R', hR'def⟩ : ∃ R' : Matrix (Fin 3) (Fin 3) ℝ, R' = Qᵀ * R * Q := ⟨_, rfl⟩
  have hR'orth : R'ᵀ * R' = 1 := by
    have ht : (Qᵀ * R * Q)ᵀ = Qᵀ * Rᵀ * Q := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hR'def, ht]
    calc Qᵀ * Rᵀ * Q * (Qᵀ * R * Q) = Qᵀ * Rᵀ * (Q * Qᵀ) * R * Q := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ', Matrix.mul_one, Matrix.mul_assoc Qᵀ, hR, Matrix.mul_one, hQ]
  have hR'det : R'.det = 1 := by
    rw [hR'def, det_mul, det_mul, hdet, mul_one, ← det_mul, hQ, det_one]
  have hR'e : R' *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    rw [hR'def, ← mulVec_mulVec, ← mulVec_mulVec, hQe, hRn, ← hQe, mulVec_mulVec, hQ,
      one_mulVec]
  have c00 : R' 0 0 = 1 := by
    have := congrFun hR'e 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have c10 : R' 1 0 = 0 := by
    have := congrFun hR'e 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have c20 : R' 2 0 = 0 := by
    have := congrFun hR'e 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have ent : ∀ i j : Fin 3, R' 0 i * R' 0 j + R' 1 i * R' 1 j + R' 2 i * R' 2 j
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have := congrFun (congrFun hR'orth i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have c01 : R' 0 1 = 0 := by
    have := ent 0 1
    simpa [c00, c10, c20] using this
  have c02 : R' 0 2 = 0 := by
    have := ent 0 2
    simpa [c00, c10, c20] using this
  have hac : R' 1 1 * R' 1 1 + R' 2 1 * R' 2 1 = 1 := by
    have := ent 1 1
    simpa [c01] using this
  have hab : R' 1 1 * R' 1 2 + R' 2 1 * R' 2 2 = 0 := by
    have := ent 1 2
    simpa [c01, c02] using this
  have hdet' : R' 1 1 * R' 2 2 - R' 1 2 * R' 2 1 = 1 := by
    have := hR'det
    rw [Matrix.det_fin_three, c00, c10, c20, c01, c02] at this
    linarith
  have hd : R' 2 2 = R' 1 1 := by
    linear_combination (R' 2 1) * hab + (R' 1 1) * hdet' - (R' 2 2) * hac
  have hb : R' 1 2 = -R' 2 1 := by
    linear_combination (R' 1 1) * hab - (R' 1 2) * hac - (R' 2 1) * hdet'
  -- the angle
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ : ℝ, Real.cos θ = R' 1 1 ∧ Real.sin θ = R' 2 1 := by
    set z : ℂ := ⟨R' 1 1, R' 2 1⟩ with hz
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [hz]
      rw [show R' 1 1 ^ 2 + R' 2 1 ^ 2 = 1 by linarith [hac], Real.sqrt_one]
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact zero_ne_one hnorm
    refine ⟨z.arg, ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hnorm, div_one]
    · rw [Complex.sin_arg, hnorm, div_one]
  refine ⟨n, θ, hnn, ?_⟩
  set a := R' 1 1 with ha
  set c := R' 2 1 with hc
  have hR'form : R' = !![1, 0, 0; 0, a, -c; 0, c, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c00, c10, c20, c01, c02, hd, hb, ha, hc]
  have hRQ : R = Q * R' * Qᵀ := by
    rw [hR'def]
    calc R = (Q * Qᵀ) * R * (Q * Qᵀ) := by rw [hQ', Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * R * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
  obtain ⟨Rod, hRod⟩ : ∃ Rod : Matrix (Fin 3) (Fin 3) ℝ, Rod =
    !![a + (1 - a) * (n 0 * n 0), -(c * n 2) + (1 - a) * (n 0 * n 1),
        c * n 1 + (1 - a) * (n 0 * n 2);
       c * n 2 + (1 - a) * (n 1 * n 0), a + (1 - a) * (n 1 * n 1),
        -(c * n 0) + (1 - a) * (n 1 * n 2);
       -(c * n 1) + (1 - a) * (n 2 * n 0), c * n 0 + (1 - a) * (n 2 * n 1),
        a + (1 - a) * (n 2 * n 2)] := ⟨_, rfl⟩
  have hRodQ : Rod * Q = Q * R' := by
    rw [hR'form]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hRod, hQdef, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination (1 - a) * n 0 * hnn'
        | linear_combination (1 - a) * n 1 * hnn'
        | linear_combination (1 - a) * n 2 * hnn'
        | linear_combination (1 - a) * n 0 * hnu'
        | linear_combination (1 - a) * n 1 * hnu'
        | linear_combination (1 - a) * n 2 * hnu'
        | linear_combination c * n 0 * hnu' - c * u 0 * hnn'
        | linear_combination c * n 1 * hnu' - c * u 1 * hnn'
        | linear_combination c * n 2 * hnu' - c * u 2 * hnn'
  have hRRod : R = Rod := by
    rw [hRQ, ← hRodQ, Matrix.mul_assoc, hQ', Matrix.mul_one]
  intro v
  rw [hRRod, hcos, hsin]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, hRod, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- **I.09.P02 (2)**, the conjugation `axis_angle_conjugation_is_rotation` covers every rotation:
for every rotation `R` of the three coordinates there is a unitary matrix `U` of determinant one
with `U (v · σ) U† = (R v) · σ` for every `v`. -/
theorem every_rotation_is_conjugation (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (hdet : R.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      ∀ v : Fin 3 → ℝ, U * dirMatrix v * U.conjTranspose = dirMatrix (R *ᵥ v) := by
  obtain ⟨n, θ, hn, hv⟩ := rotation_has_axis_and_angle R hR hdet
  obtain ⟨h1, h2, h3⟩ :=
    PhaseOne.CoverageFoundationsRemainder.axis_angle_conjugation_is_rotation n hn θ
  exact ⟨_, h1, h2, fun v => by rw [h3 v, hv v]⟩

end AxisAndAngle

/-! ## II.02.C05: the operator with terms of lower order -/

section LowerOrderTerms

open Matrix PhaseOne.CoverageClassical PhaseOne.CoverageClassicalRemainder

/-- II.02.C05: the scalar operator of second order with constant coefficients and terms of
every order, `α ∂_u² + β ∂_u ∂_v + γ ∂_v² + a ∂_u + b ∂_v + c`, on functions of the two variables
`u` (index `0`) and `v` (index `1`). Its second-order part is `secondOrderOperator α β γ`. -/
noncomputable def fullSecondOrderOperator (α β γ a b c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    (Fin 2 → ℝ) → ℝ :=
  fun z => secondOrderOperator α β γ f z + a * pd 0 f z + b * pd 1 f z + c * f z

/-- II.02.C05: the partial derivatives of a coordinate. -/
private theorem pd_coordinate_fn (ν μ : Fin 2) :
    pd μ (fun w : Fin 2 → ℝ => w ν) = fun _ => if μ = ν then 1 else 0 := by
  funext w
  have h : fderiv ℝ (fun w : Fin 2 → ℝ => w ν) w = ContinuousLinearMap.proj ν :=
    (hasFDerivAt_apply ν w).fderiv
  simp only [pd, h]
  by_cases h2 : μ = ν
  · subst h2; simp
  · simp [h2, Ne.symm h2]

/-- II.02.C05: the partial derivatives of half the square of a coordinate. -/
private theorem pd_half_square_fn (ν μ : Fin 2) :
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

/-- II.02.C05: the second partial derivatives of half the square of a coordinate. -/
private theorem pd_pd_half_square_fn (ν μ μ' : Fin 2) (w : Fin 2 → ℝ) :
    pd μ' (pd μ (fun w : Fin 2 → ℝ => w ν ^ 2 / 2)) w = if μ = ν ∧ μ' = ν then 1 else 0 := by
  rw [pd_half_square_fn]
  by_cases hμ : μ = ν
  · simp only [hμ, ite_true, true_and]
    exact congrFun (pd_coordinate_fn ν μ') w
  · simp only [hμ, ite_false, false_and]
    have := congrFun (pd_const μ' (0 : ℝ) (ι := Fin 2)) w
    simpa using this

/-- **II.02.C05**, the operator with terms of lower order under the block: for `f` of class `C²`
and the reciprocal block `(u, v) ↦ (e^σ u, e^{-σ} v)`, the operator
`α ∂_u² + β ∂_u ∂_v + γ ∂_v² + a ∂_u + b ∂_v + c` applied to `f` composed with the block is, at the
image point, the operator with the coefficients `α e^{2σ}`, `β`, `γ e^{-2σ}`, `a e^σ`, `b e^{-σ}`,
`c`: the block keeps the order of each term. -/
theorem full_operator_under_reciprocal_block (α β γ a b c σ : ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin 2 → ℝ) :
    fullSecondOrderOperator α β γ a b c
        (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
      = fullSecondOrderOperator (α * Real.exp (2 * σ)) β (γ * Real.exp (-(2 * σ)))
          (a * Real.exp σ) (b * Real.exp (-σ)) c f
          ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  unfold fullSecondOrderOperator
  rw [operator_under_reciprocal_block α β γ σ f hf z]
  simp only [pd_comp_mulVec _ f hfd, Fin.sum_univ_two, secondOrderOperator]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- **II.02.C05**, for a scalar second-order operator with constant coefficients that also has
terms of lower order: for `σ ≠ 0`, the operator `α ∂_u² + β ∂_u ∂_v + γ ∂_v² + a ∂_u + b ∂_v + c`
is preserved by the reciprocal block `(u, v) ↦ (e^σ u, e^{-σ} v)` (it commutes with the
composition with the block, on every function of class `C²`) exactly when
`α = γ = 0` and `a = b = 0`. In particular an operator that is preserved has no squared term in
either direction, and its second-order part is `β ∂_u ∂_v`, which is preserved by itself. -/
theorem full_operator_preserved_iff (α β γ a b c σ : ℝ) (hσ : σ ≠ 0) :
    (∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 f → ∀ z,
        fullSecondOrderOperator α β γ a b c
          (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
        = fullSecondOrderOperator α β γ a b c f
          ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z))
      ↔ (α = 0 ∧ γ = 0) ∧ a = 0 ∧ b = 0 := by
  have hexp : ∀ s : ℝ, s ≠ 0 → ∀ k : ℝ, k * Real.exp s = k → k = 0 := by
    intro s hs k hk
    have h1 : Real.exp s ≠ 1 := by
      intro h; exact hs (by simpa using (Real.exp_eq_one_iff s).mp h)
    have h2 : k * (Real.exp s - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd (by linarith) h1
  constructor
  · intro h
    have hsq : ∀ ν : Fin 2, ContDiff ℝ 2 (fun w : Fin 2 → ℝ => w ν ^ 2 / 2) := fun ν =>
      by fun_prop
    have hco : ∀ ν : Fin 2, ContDiff ℝ 2 (fun w : Fin 2 → ℝ => w ν) := fun ν => by fun_prop
    have hpc : ∀ ν μ μ' : Fin 2, ∀ w : Fin 2 → ℝ,
        pd μ' (pd μ (fun w : Fin 2 → ℝ => w ν)) w = 0 := by
      intro ν μ μ' w
      rw [pd_coordinate_fn]
      exact congrFun (pd_const μ' _ (ι := Fin 2)) w
    have h0 := h _ (hsq 0) 0
    have h1 := h _ (hsq 1) 0
    have h2 := h _ (hco 0) 0
    have h3 := h _ (hco 1) 0
    rw [full_operator_under_reciprocal_block α β γ a b c σ _ (hsq 0)] at h0
    rw [full_operator_under_reciprocal_block α β γ a b c σ _ (hsq 1)] at h1
    rw [full_operator_under_reciprocal_block α β γ a b c σ _ (hco 0)] at h2
    rw [full_operator_under_reciprocal_block α β γ a b c σ _ (hco 1)] at h3
    simp only [fullSecondOrderOperator, secondOrderOperator, pd_pd_half_square_fn, hpc]
      at h0 h1 h2 h3
    simp only [pd_half_square_fn, pd_coordinate_fn, Matrix.mulVec_zero] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨⟨hexp (2 * σ) (by simpa using hσ) α h0, hexp (-(2 * σ)) (by simpa using hσ) γ h1⟩,
      hexp σ hσ a h2, hexp (-σ) (by simpa using hσ) b h3⟩
  · rintro ⟨⟨ha, hg⟩, ha', hb'⟩ f hf z
    rw [full_operator_under_reciprocal_block α β γ a b c σ f hf]
    simp [fullSecondOrderOperator, secondOrderOperator, ha, hg, ha', hb']

/-- **II.02.C05**, the conclusion for an operator with terms of lower order: if for one `σ ≠ 0`
the operator `α ∂_u² + β ∂_u ∂_v + γ ∂_v² + a ∂_u + b ∂_v + c` is preserved by the reciprocal
block, then it has no squared term in either direction (`α = γ = 0`), and its second-order part is
preserved by itself. With `mixed_term_is_wave_operator` the principal part is the multiple
`(β/4)(∂_T² - ∂_x²)`. -/
theorem principal_part_of_preserved_operator (α β γ a b c σ : ℝ) (hσ : σ ≠ 0)
    (h : ∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 f → ∀ z,
        fullSecondOrderOperator α β γ a b c
          (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
        = fullSecondOrderOperator α β γ a b c f
          ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z)) :
    (α = 0 ∧ γ = 0) ∧
      ∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 f → ∀ z,
        secondOrderOperator α β γ
          (fun w => f ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)) z
        = secondOrderOperator α β γ f
          ((!![Real.exp σ, 0; 0, Real.exp (-σ)] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) := by
  have h1 := ((full_operator_preserved_iff α β γ a b c σ hσ).mp h).1
  exact ⟨h1, (operator_preserved_iff_no_squared_term α β γ σ hσ).mpr h1⟩

end LowerOrderTerms

/-! ## II.05.T04 (2): observables and Hamiltonian that depend on time -/

section TimeDependentObservables

open PhaseOne.CoverageClassical PhaseOne.CoverageClassicalCompletion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- II.05.T04: the bracket `{F, G} = ∑ᵢ (∂F/∂qᵢ ∂G/∂pᵢ - ∂F/∂pᵢ ∂G/∂qᵢ)` of two functions of the
coordinates, the momenta and the time. A point is a function on the index type `(n ⊕ n) ⊕ Unit`:
`inl (inl i)` is the coordinate `qᵢ`, `inl (inr i)` the momentum `pᵢ`, and `inr ()` the time. -/
noncomputable def timeBracket (F G : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ :=
  fun x => ∑ i, (pd (Sum.inl (Sum.inl i)) F x * pd (Sum.inl (Sum.inr i)) G x
    - pd (Sum.inl (Sum.inr i)) F x * pd (Sum.inl (Sum.inl i)) G x)

/-- II.05.T04: the rate `∂ₜF + {F, H}` of an observable `F(q, p, t)` under a Hamiltonian
`H(q, p, t)`; both may depend explicitly on the time. -/
noncomputable def totalRate (F H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ :=
  fun x => pd (Sum.inr ()) F x + timeBracket F H x

/-- II.05.T04 (2): a partial derivative of the bracket of two functions of class `C²` of the
coordinates, the momenta and the time. -/
theorem pd_timeBracket (μ : (n ⊕ n) ⊕ Unit) (F G : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : (n ⊕ n) ⊕ Unit → ℝ) :
    pd μ (timeBracket F G) x
      = ∑ i, (pd μ (pd (Sum.inl (Sum.inl i)) F) x * pd (Sum.inl (Sum.inr i)) G x
          + pd (Sum.inl (Sum.inl i)) F x * pd μ (pd (Sum.inl (Sum.inr i)) G) x
          - (pd μ (pd (Sum.inl (Sum.inr i)) F) x * pd (Sum.inl (Sum.inl i)) G x
            + pd (Sum.inl (Sum.inr i)) F x * pd μ (pd (Sum.inl (Sum.inl i)) G) x)) := by
  have hd : ∀ (ν : (n ⊕ n) ⊕ Unit) (K : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ), ContDiff ℝ 2 K →
      HasFDerivAt (pd ν K) (fderiv ℝ (pd ν K) x) x := fun ν K hK =>
    (pd_differentiable ν hK x).hasFDerivAt
  have h : HasFDerivAt (fun y => ∑ i, (pd (Sum.inl (Sum.inl i)) F y * pd (Sum.inl (Sum.inr i)) G y
        - pd (Sum.inl (Sum.inr i)) F y * pd (Sum.inl (Sum.inl i)) G y))
      (∑ i, ((pd (Sum.inl (Sum.inl i)) F x • fderiv ℝ (pd (Sum.inl (Sum.inr i)) G) x
          + pd (Sum.inl (Sum.inr i)) G x • fderiv ℝ (pd (Sum.inl (Sum.inl i)) F) x)
        - (pd (Sum.inl (Sum.inr i)) F x • fderiv ℝ (pd (Sum.inl (Sum.inl i)) G) x
          + pd (Sum.inl (Sum.inl i)) G x • fderiv ℝ (pd (Sum.inl (Sum.inr i)) F) x))) x :=
    HasFDerivAt.fun_sum fun i _ =>
      ((hd _ F hF).mul (hd _ G hG)).sub ((hd _ F hF).mul (hd _ G hG))
  have e : pd μ (timeBracket F G) x
      = fderiv ℝ (fun y => ∑ i, (pd (Sum.inl (Sum.inl i)) F y * pd (Sum.inl (Sum.inr i)) G y
        - pd (Sum.inl (Sum.inr i)) F y * pd (Sum.inl (Sum.inl i)) G y)) x (Pi.single μ 1) := rfl
  rw [e, h.fderiv]
  simp only [_root_.sum_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pd]
  ring

/-- II.05.T04 (2): the bracket of two functions of class `C²` is differentiable. -/
theorem timeBracket_differentiable (F G : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) : Differentiable ℝ (timeBracket F G) := by
  unfold timeBracket
  refine Differentiable.fun_sum fun i _ => ?_
  exact ((pd_differentiable _ hF).mul (pd_differentiable _ hG)).sub
    ((pd_differentiable _ hF).mul (pd_differentiable _ hG))

/-- **II.05.T04 (2)**, the bracket, for observables and a Hamiltonian that depend explicitly on
the time: for `F`, `G`, `H` of class `C²` in the coordinates, the momenta and the time, if
`∂ₜF + {F, H} = 0` and `∂ₜG + {G, H} = 0` everywhere, then the bracket `{F, G}`, which is of class
`C¹`, satisfies `∂ₜ{F, G} + {{F, G}, H} = 0` everywhere: `∂ₜ + {·, H}` takes the place of
`{·, H}`. -/
theorem conserved_bracket_time_dependent (F G H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    (h1 : ∀ x, totalRate F H x = 0) (h2 : ∀ x, totalRate G H x = 0)
    (x : (n ⊕ n) ⊕ Unit → ℝ) : totalRate (timeBracket F G) H x = 0 := by
  -- the derivatives of the vanishing rate vanish
  have hB : ∀ (K : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ), ContDiff ℝ 2 K → (∀ y, totalRate K H y = 0) →
      ∀ μ : (n ⊕ n) ⊕ Unit, pd μ (pd (Sum.inr ()) K) x
        + ∑ j, (pd μ (pd (Sum.inl (Sum.inl j)) K) x * pd (Sum.inl (Sum.inr j)) H x
          + pd (Sum.inl (Sum.inl j)) K x * pd μ (pd (Sum.inl (Sum.inr j)) H) x
          - (pd μ (pd (Sum.inl (Sum.inr j)) K) x * pd (Sum.inl (Sum.inl j)) H x
            + pd (Sum.inl (Sum.inr j)) K x * pd μ (pd (Sum.inl (Sum.inl j)) H) x)) = 0 := by
    intro K hK hz μ
    have e0 : totalRate K H = fun _ => (0 : ℝ) := funext hz
    have e1 : pd μ (totalRate K H) x = 0 := by rw [e0, pd_const]
    have e2 : pd μ (totalRate K H) x
        = pd μ (pd (Sum.inr ()) K) x + pd μ (timeBracket K H) x := by
      have := congrFun (pd_add μ (pd_differentiable (Sum.inr ()) hK)
        (timeBracket_differentiable K H hK hH)) x
      exact this
    rw [e2, pd_timeBracket μ K H hK hH] at e1
    exact e1
  have sym : ∀ (K : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ), ContDiff ℝ 2 K → ∀ μ ν : (n ⊕ n) ⊕ Unit,
      pd μ (pd ν K) x = pd ν (pd μ K) x := fun K hK μ ν => congrFun (pd_comm μ ν hK) x
  -- the time as one more coordinate, with the conjugate momentum absent from `F`, `G` and
  -- entering `H` with the coefficient one
  let Q : n ⊕ Unit → (n ⊕ n) ⊕ Unit := Sum.elim (fun i => Sum.inl (Sum.inl i)) fun _ => Sum.inr ()
  let P : n → (n ⊕ n) ⊕ Unit := fun i => Sum.inl (Sum.inr i)
  let Kq : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → n ⊕ Unit → ℝ := fun K a => pd (Q a) K x
  let Kp : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → ℝ → n ⊕ Unit → ℝ := fun K c =>
    Sum.elim (fun i => pd (P i) K x) fun _ => c
  let Kqq : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → n ⊕ Unit → n ⊕ Unit → ℝ := fun K a b =>
    pd (Q a) (pd (Q b) K) x
  let Kqp : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → n ⊕ Unit → n ⊕ Unit → ℝ := fun K a =>
    Sum.elim (fun j => pd (Q a) (pd (P j) K) x) fun _ => 0
  let Kpq : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → n ⊕ Unit → n ⊕ Unit → ℝ := fun K a b =>
    Sum.elim (fun i => pd (P i) (pd (Q b) K) x) (fun _ => 0) a
  let Kpp : (((n ⊕ n) ⊕ Unit → ℝ) → ℝ) → n ⊕ Unit → n ⊕ Unit → ℝ := fun K a b =>
    Sum.elim (fun i => Sum.elim (fun j => pd (P i) (pd (P j) K) x) (fun _ => 0) b) (fun _ => 0) a
  have sqq : ∀ K, ContDiff ℝ 2 K → ∀ a b, Kqq K a b = Kqq K b a := fun K hK a b => sym K hK _ _
  have spp : ∀ K, ContDiff ℝ 2 K → ∀ a b, Kpp K a b = Kpp K b a := by
    intro K hK a b
    rcases a with i | u <;> rcases b with j | u'
    · exact sym K hK _ _
    · rfl
    · rfl
    · rfl
  have spq : ∀ K, ContDiff ℝ 2 K → ∀ a b, Kpq K a b = Kqp K b a := by
    intro K hK a b
    rcases a with i | u
    · exact sym K hK _ _
    · rfl
  have Bq : ∀ K, ContDiff ℝ 2 K → (∀ y, totalRate K H y = 0) → ∀ a,
      ∑ b, (Kqq K a b * Kp H 1 b + Kq K b * Kqp H a b
        - (Kqp K a b * Kq H b + Kp K 0 b * Kqq H a b)) = 0 := by
    intro K hK hz a
    have := hB K hK hz (Q a)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Kqq, Kp, Kq, Kqp,
      Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, zero_mul, add_zero, sub_zero, Q, P]
    linarith
  have Bp : ∀ K, ContDiff ℝ 2 K → (∀ y, totalRate K H y = 0) → ∀ a,
      ∑ b, (Kpq K a b * Kp H 1 b + Kq K b * Kpp H a b
        - (Kpp K a b * Kq H b + Kp K 0 b * Kpq H a b)) = 0 := by
    intro K hK hz a
    rcases a with i | u
    · have := hB K hK hz (P i)
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Kpq, Kp, Kq,
        Kpp, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, zero_mul, add_zero, sub_zero, Q, P]
      simp only [P] at this
      linarith
    · simp [Kpq, Kpp]
  have J := jacobi_algebra (Kq F) (Kp F 0) (Kq G) (Kp G 0) (Kq H) (Kp H 1)
    (Kqq F) (Kqp F) (Kpq F) (Kpp F) (Kqq G) (Kqp G) (Kpq G) (Kpp G)
    (Kqq H) (Kqp H) (Kpq H) (Kpp H)
    (sqq F hF) (spp F hF) (spq F hF) (sqq G hG) (spp G hG) (spq G hG)
    (sqq H hH) (spp H hH) (spq H hH)
    (Bq F hF h1) (Bp F hF h1) (Bq G hG h2) (Bp G hG h2)
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Kqq, Kp, Kq, Kqp,
    Kpq, Kpp, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, zero_mul, add_zero, sub_zero, Q, P,
    Finset.sum_const_zero] at J
  have hgoal : totalRate (timeBracket F G) H x
      = pd (Sum.inr ()) (timeBracket F G) x
        + ∑ j, (pd (Sum.inl (Sum.inl j)) (timeBracket F G) x * pd (Sum.inl (Sum.inr j)) H x
          - pd (Sum.inl (Sum.inr j)) (timeBracket F G) x * pd (Sum.inl (Sum.inl j)) H x) := rfl
  rw [hgoal]
  simp only [pd_timeBracket _ F G hF hG]
  linarith

/-- **II.05.T04 (2)**, the product, for observables and a Hamiltonian that depend explicitly on
the time: for differentiable `F`, `G`, the rate of the product is
`∂ₜ(FG) + {FG, H} = F (∂ₜG + {G, H}) + G (∂ₜF + {F, H})`; it vanishes where the two rates do. -/
theorem conserved_product_time_dependent (F G H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (x : (n ⊕ n) ⊕ Unit → ℝ) :
    totalRate (fun y => F y * G y) H x = F x * totalRate G H x + G x * totalRate F H x ∧
      (totalRate F H x = 0 → totalRate G H x = 0 → totalRate (fun y => F y * G y) H x = 0) := by
  have e : totalRate (fun y => F y * G y) H x
      = F x * totalRate G H x + G x * totalRate F H x := by
    simp only [totalRate, timeBracket, pd_mul _ hF hG]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have : ∀ a b c d : ℝ, a + b + (c + d) = a + c + (b + d) := fun a b c d => by ring
    rw [this, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨e, fun h1 h2 => ?_⟩
  rw [e, h1, h2]; ring

/-- II.05.T04: a solution of the canonical equations of a Hamiltonian `H(q, p, t)` that may depend
on the time, on a set `s` of times: `q̇ᵢ = ∂H/∂pᵢ` and `ṗᵢ = -∂H/∂qᵢ`, taken at the point
`(q(t), p(t), t)`, at every time `t` of `s`. -/
def IsTimeCanonicalSolution (H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ) :
    Prop :=
  ∀ t ∈ s,
    (∀ i, HasDerivAt (fun τ => z τ (Sum.inl i))
      (pd (Sum.inl (Sum.inr i)) H (Sum.elim (z t) fun _ => t)) t) ∧
    (∀ i, HasDerivAt (fun τ => z τ (Sum.inr i))
      (-pd (Sum.inl (Sum.inl i)) H (Sum.elim (z t) fun _ => t)) t)

/-- II.05.T04 (1), the rate along a solution, with explicit dependence on the time: along a
solution of the canonical equations a differentiable observable `F(q, p, t)` has the rate
`∂ₜF + {F, H}`. -/
theorem total_rate_along_solution (F H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ) (hz : IsTimeCanonicalSolution H s z) (t : ℝ) (ht : t ∈ s) :
    HasDerivAt (fun τ => F (Sum.elim (z τ) fun _ => τ))
      (totalRate F H (Sum.elim (z t) fun _ => t)) t := by
  set X : (n ⊕ n) ⊕ Unit → ℝ := Sum.elim (z t) fun _ => t with hX
  set w : (n ⊕ n) ⊕ Unit → ℝ := Sum.elim (Sum.elim (fun i => pd (Sum.inl (Sum.inr i)) H X)
    (fun i => -pd (Sum.inl (Sum.inl i)) H X)) (fun _ => 1) with hw
  have hzd : HasDerivAt (fun τ => (Sum.elim (z τ) fun _ => τ : (n ⊕ n) ⊕ Unit → ℝ)) w t := by
    refine hasDerivAt_pi.mpr fun μ => ?_
    rcases μ with (i | i) | u
    · exact (hz t ht).1 i
    · exact (hz t ht).2 i
    · exact hasDerivAt_id t
  have h : HasDerivAt (F ∘ fun τ => (Sum.elim (z τ) fun _ => τ : (n ⊕ n) ⊕ Unit → ℝ))
      (fderiv ℝ F X w) t := ((hF X).hasFDerivAt).comp_hasDerivAt t hzd
  have hsum : fderiv ℝ F X w = totalRate F H X := by
    have hwsum : w = ∑ μ, w μ • (Pi.single μ (1 : ℝ) : (n ⊕ n) ⊕ Unit → ℝ) := by
      funext ν
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hwsum, map_sum]
    simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type, totalRate, timeBracket, pd, hw,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hsum]
  exact h

/-- II.05.T04 (1), in coordinates and with explicit dependence on the time: when a solution of the
canonical equations passes through every point at every time (on some open set of times), a
differentiable observable `F(q, p, t)` has one value along every solution on every open interval
exactly when `∂ₜF + {F, H} = 0` everywhere. -/
theorem conserved_iff_total_rate_zero (F H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (hsol : ∀ (x : n ⊕ n → ℝ) (t₀ : ℝ), ∃ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s ∧ t₀ ∈ s ∧
      z t₀ = x ∧ IsTimeCanonicalSolution H s z) :
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsTimeCanonicalSolution H s z →
        ∀ t ∈ s, ∀ u ∈ s, F (Sum.elim (z t) fun _ => t) = F (Sum.elim (z u) fun _ => u)) ↔
      ∀ x, totalRate F H x = 0 := by
  constructor
  · intro h x
    obtain ⟨s, z, hs, h0, hzx, hz⟩ := hsol (fun k => x (Sum.inl k)) (x (Sum.inr ()))
    set t₀ := x (Sum.inr ()) with ht₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs t₀ h0
    have hzb : IsTimeCanonicalSolution H (Metric.ball t₀ ε) z := fun t ht => hz t (hball ht)
    have hconst := h (Metric.ball t₀ ε) z Metric.isOpen_ball
      (convex_ball t₀ ε).isPreconnected hzb
    have hd := total_rate_along_solution F H hF _ z hzb t₀ (Metric.mem_ball_self hε)
    have hev : (fun τ => F (Sum.elim (z τ) fun _ => τ))
        =ᶠ[𝓝 t₀] fun _ => F (Sum.elim (z t₀) fun _ => t₀) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hε] with τ hτ
      exact hconst τ hτ t₀ (Metric.mem_ball_self hε)
    have hd0 : HasDerivAt (fun τ => F (Sum.elim (z τ) fun _ => τ)) 0 t₀ :=
      (hasDerivAt_const t₀ (F (Sum.elim (z t₀) fun _ => t₀))).congr_of_eventuallyEq hev
    have hx : (Sum.elim (z t₀) fun _ => t₀ : (n ⊕ n) ⊕ Unit → ℝ) = x := by
      funext k
      rcases k with k | u
      · simp [hzx]
      · simp [ht₀]
    rw [← hx]
    exact hd.unique hd0
  · intro h s z hs hsc hz t ht u hu
    have hd : ∀ τ ∈ s, HasDerivAt (fun τ => F (Sum.elim (z τ) fun _ => τ)) 0 τ := by
      intro τ hτ
      have := total_rate_along_solution F H hF s z hz τ hτ
      rwa [h _] at this
    exact hs.is_const_of_deriv_eq_zero hsc
      (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hd τ hτ).deriv) ht hu

/-- **II.05.T04 (2)**, as worded, for observables and a Hamiltonian that may depend explicitly on
the time: for `F`, `G` and `H` of class `C²` in the coordinates, the momenta and the time, with a
solution of the canonical equations through every point at every time, if `F` and `G` are constant
along every solution, then the bracket `{F, G}` (of class `C¹`, so that statement 1 applies to
it) and the product `F G` are constant along every solution. -/
theorem bracket_and_product_conserved_time_dependent (F G H : ((n ⊕ n) ⊕ Unit → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    (hsol : ∀ (x : n ⊕ n → ℝ) (t₀ : ℝ), ∃ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s ∧ t₀ ∈ s ∧
      z t₀ = x ∧ IsTimeCanonicalSolution H s z)
    (hFc : ∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsTimeCanonicalSolution H s z →
        ∀ t ∈ s, ∀ u ∈ s, F (Sum.elim (z t) fun _ => t) = F (Sum.elim (z u) fun _ => u))
    (hGc : ∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsTimeCanonicalSolution H s z →
        ∀ t ∈ s, ∀ u ∈ s, G (Sum.elim (z t) fun _ => t) = G (Sum.elim (z u) fun _ => u)) :
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsTimeCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s,
          timeBracket F G (Sum.elim (z t) fun _ => t)
            = timeBracket F G (Sum.elim (z u) fun _ => u)) ∧
    (∀ (s : Set ℝ) (z : ℝ → n ⊕ n → ℝ), IsOpen s → IsPreconnected s →
        IsTimeCanonicalSolution H s z → ∀ t ∈ s, ∀ u ∈ s,
          F (Sum.elim (z t) fun _ => t) * G (Sum.elim (z t) fun _ => t)
            = F (Sum.elim (z u) fun _ => u) * G (Sum.elim (z u) fun _ => u)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have h1 := (conserved_iff_total_rate_zero F H hFd hsol).mp hFc
  have h2 := (conserved_iff_total_rate_zero G H hGd hsol).mp hGc
  refine ⟨(conserved_iff_total_rate_zero (timeBracket F G) H
    (timeBracket_differentiable F G hF hG) hsol).mpr
    (conserved_bracket_time_dependent F G H hF hG hH h1 h2), ?_⟩
  intro s z hs hsc hz t ht u hu
  rw [hFc s z hs hsc hz t ht u hu, hGc s z hs hsc hz t ht u hu]

end TimeDependentObservables

/-! ## II.04.T05: the graph is carried into itself -/

section GraphCarried

open PhaseOne.CoverageClassicalRemainder Set

/-- Used for II.04.T05, the uniqueness of the solutions: two solutions on an open interval of the
equation `γ' = X(γ)` with `X` of class `C¹`, equal at one time of the interval, are equal on the
interval. -/
theorem integral_curves_eqOn_interval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : F → F) (hX : ContDiff ℝ 1 X) (γ γ' : ℝ → F) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (X (γ t)) t)
    (hγ' : ∀ t ∈ Ioo a b, HasDerivAt γ' (X (γ' t)) t) (h : γ t₀ = γ' t₀) :
    EqOn γ γ' (Ioo a b) := by
  set u : Set ℝ := {t | t ∈ Ioo a b ∧ γ t = γ' t} with hu
  have hopen : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro t₁ ⟨ht₁, heq⟩
    obtain ⟨K, N, hN, hK⟩ := (hX.contDiffAt (x := γ t₁)).exists_lipschitzOnWith
    have hmem : Ioo a b ∈ 𝓝 t₁ := Ioo_mem_nhds ht₁.1 ht₁.2
    have hc : ContinuousAt γ t₁ := (hγ t₁ ht₁).continuousAt
    have hc' : ContinuousAt γ' t₁ := (hγ' t₁ ht₁).continuousAt
    have hN' : N ∈ 𝓝 (γ' t₁) := heq ▸ hN
    have e1 : ∀ᶠ t in 𝓝 t₁, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ N :=
      (eventually_of_mem hmem fun t ht => hγ t ht).and (hc.eventually hN)
    have e2 : ∀ᶠ t in 𝓝 t₁, HasDerivAt γ' (X (γ' t)) t ∧ γ' t ∈ N :=
      (eventually_of_mem hmem fun t ht => hγ' t ht).and (hc'.eventually hN')
    have := ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => N) (K := K)
      (Eventually.of_forall fun _ => hK) e1 e2 heq
    filter_upwards [this, hmem] with t ht htm using ⟨htm, ht⟩
  have hsub : Ioo a b ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ⟨t₀, ht₀, ht₀, h⟩ ?_
    rintro t ⟨htc, ht⟩
    refine ⟨ht, ?_⟩
    by_contra hne
    have hc : ContinuousAt (fun τ => γ τ - γ' τ) t :=
      (hγ t ht).continuousAt.sub (hγ' t ht).continuousAt
    have hev : ∀ᶠ τ in 𝓝 t, γ τ - γ' τ ≠ 0 := hc.eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨τ, hτ1, hτ2⟩ := mem_closure_iff_nhds.mp htc _ hev
    exact hτ1 (sub_eq_zero.mpr hτ2.2)
  exact fun t ht => (hsub ht).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **II.04.T05**, the converse step of the proof, the first part: let `s` be of class `C²`, let
the Hamilton–Jacobi expression `∂_t s + H(q, ∂_q s, t)` have no gradient at the configuration
`q(t)`, and let `q` solve `q̇ = ∂_p H(q, ∂_q s(q, t), t)` at the time `t` (tested on every
functional `π`: `π(q̇) = dH(0, π, 0)`). Then the momentum of the graph along `q`,
`p(τ) = ∂_q s(q(τ), τ)`, has at `t` the rate `-∂_q H`: the pair `(q, p)` satisfies the canonical
equations. -/
theorem graph_curve_satisfies_canonical_equations (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (q : ℝ → E) (t : ℝ) (v : E) (hq : HasDerivAt q v t)
    (hH : DifferentiableAt ℝ H (q t, graphMomentum s (q t) t, t))
    (hcan₁ : ∀ π : E →L[ℝ] ℝ,
      π v = fderiv ℝ H (q t, graphMomentum s (q t) t, t) (0, π, 0))
    (hHJ : fderiv ℝ (fun x => hamiltonJacobiExpression s H x t) (q t) = 0) :
    HasDerivAt (fun τ => graphMomentum s (q τ) τ)
      (-(fderiv ℝ H (q t, graphMomentum s (q t) t, t)).comp
        (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ))) t := by
  set r : E →L[ℝ] ℝ := -(fderiv ℝ H (q t, graphMomentum s (q t) t, t)).comp
    (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ)) with hr
  -- the straight line through the point of the graph with the canonical rate
  set P : ℝ → E →L[ℝ] ℝ := fun τ => graphMomentum s (q t) t + (τ - t) • r with hP
  have hPt : P t = graphMomentum s (q t) t := by simp [hP]
  have hPd : HasDerivAt P r t := by
    have h1 : HasDerivAt (fun τ : ℝ => τ - t) 1 t := (hasDerivAt_id t).sub_const t
    have h2 := (h1.smul_const r).const_add (graphMomentum s (q t) t)
    simpa [hP] using h2
  have hflow := graph_rate_under_flow s hs H q P t v r hq hPd hPt (by rw [hPt]; exact hH)
    (fun π => by rw [hPt]; exact hcan₁ π)
    (fun e => by
      rw [hPt, hr]
      rfl)
  have hzero : HasDerivAt (fun τ => P τ - graphMomentum s (q τ) τ) 0 t := hflow.2.mpr hHJ
  have := hPd.sub hzero
  rw [sub_zero] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  simp

/-- **II.04.T05**, "the graph is carried into itself", the converse step of the proof with the
uniqueness of the solutions: let `s` and `H` be of class `C²`, with the derivative of `H` in the
momentum given by a function `∂_p H` of class `C¹` with values in the configurations
(`π(∂_p H) = dH(0, π, 0)` for every functional `π`; in finite dimension this is no condition), and
let the Hamilton–Jacobi expression `∂_t s + H(q, ∂_q s, t)` have no gradient at any configuration
and time. Let `(q, P)` solve the canonical equations on an open interval of times and lie on the
graph at one time `t₀` of it, `P(t₀) = ∂_q s(q(t₀), t₀)`, and let `q̃` solve
`q̃' = ∂_p H(q̃, ∂_q s(q̃, t), t)` on the interval with `q̃(t₀) = q(t₀)`. Then, by the uniqueness
of the solutions of the canonical equations, `q = q̃` and the solution stays on the graph:
`P(t) = ∂_q s(q(t), t)` at every time of the interval. The existence of `q̃` on the interval is
a hypothesis, as in the proof ("let `q` solve"). -/
theorem graph_carried_into_itself (s : E × ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    (Hp : E × (E →L[ℝ] ℝ) × ℝ → E) (hHp : ContDiff ℝ 1 Hp)
    (hHp' : ∀ (z : E × (E →L[ℝ] ℝ) × ℝ) (π : E →L[ℝ] ℝ), π (Hp z) = fderiv ℝ H z (0, π, 0))
    (hHJ : ∀ (x : E) (t : ℝ), fderiv ℝ (fun y => hamiltonJacobiExpression s H y t) x = 0)
    (a b t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b) (q : ℝ → E) (P : ℝ → E →L[ℝ] ℝ)
    (hq : ∀ t ∈ Ioo a b, HasDerivAt q (Hp (q t, P t, t)) t)
    (hP : ∀ t ∈ Ioo a b, HasDerivAt P (-(fderiv ℝ H (q t, P t, t)).comp
      (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ))) t)
    (hstart : P t₀ = graphMomentum s (q t₀) t₀)
    (q' : ℝ → E)
    (hq' : ∀ t ∈ Ioo a b, HasDerivAt q' (Hp (q' t, graphMomentum s (q' t) t, t)) t)
    (hq'0 : q' t₀ = q t₀) :
    ∀ t ∈ Ioo a b, q t = q' t ∧ P t = graphMomentum s (q t) t := by
  have hHd : Differentiable ℝ H := hH.differentiable (by norm_num)
  -- the canonical equations as one equation for the curve `(q, P, t)`
  set X : E × (E →L[ℝ] ℝ) × ℝ → E × (E →L[ℝ] ℝ) × ℝ := fun z =>
    (Hp z, -(fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ)), (1 : ℝ))
    with hXdef
  have hX : ContDiff ℝ 1 X := by
    refine hHp.prodMk (ContDiff.prodMk ?_ contDiff_const)
    have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
    have h2 : ContDiff ℝ 1 fun z => ((ContinuousLinearMap.compL ℝ E
        (E × (E →L[ℝ] ℝ) × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ)))
        (fderiv ℝ H z) :=
      (ContinuousLinearMap.contDiff _).comp h1
    exact h2.neg
  set γ : ℝ → E × (E →L[ℝ] ℝ) × ℝ := fun τ => (q τ, P τ, τ) with hγdef
  set γ' : ℝ → E × (E →L[ℝ] ℝ) × ℝ := fun τ => (q' τ, graphMomentum s (q' τ) τ, τ) with hγ'def
  have hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (X (γ t)) t := fun t ht =>
    (hq t ht).prodMk ((hP t ht).prodMk (hasDerivAt_id t))
  have hγ' : ∀ t ∈ Ioo a b, HasDerivAt γ' (X (γ' t)) t := by
    intro t ht
    have hA := graph_curve_satisfies_canonical_equations s hs H q' t _ (hq' t ht) (hHd _)
      (fun π => hHp' _ π) (hHJ (q' t) t)
    exact (hq' t ht).prodMk (hA.prodMk (hasDerivAt_id t))
  have h0 : γ t₀ = γ' t₀ := by
    simp only [hγdef, hγ'def, hq'0, hstart]
  have heq := integral_curves_eqOn_interval X hX γ γ' a b t₀ ht₀ hγ hγ' h0
  intro t ht
  have h := heq ht
  simp only [hγdef, hγ'def, Prod.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2.1, h.1]

end GraphCarried

/-! ## II.07.C02: the scalar as a function of time and place; the addition of the balances -/

section ScalarBalances

open Matrix AbstractPhysics.ClassicalPhysics.Electromagnetism PhaseOne.CoverageClassicalRemainder

/-- **II.07.C02**, the equality `∂ₜ∇σ = ∇∂ₜσ` and the second derivatives in the place: for a scalar
`σ(t, x)` of class `C²`, with `D` its second derivative at `(t, x)`: each component `∂_iσ` of the
gradient, as a function of the time at the place `x`, has the rate `D(∂ₜ, ∂_i)`; the rate `∂ₜσ`,
as a function of the place at the time `t`, has along the direction `i` the derivative
`D(∂_i, ∂ₜ)`; the two are equal; and `∂_iσ` has along the direction `j` the derivative
`D(∂_j, ∂_i)`, which is symmetric in `i` and `j`. -/
theorem scalar_mixed_derivatives (σ : ℝ × E3 → ℝ) (hσ : ContDiff ℝ 2 σ) (t : ℝ) (x : E3) :
    (∀ i, HasDerivAt (fun s => fderiv ℝ σ (s, x) (0, e i))
      (fderiv ℝ (fderiv ℝ σ) (t, x) (1, 0) (0, e i)) t) ∧
    (∀ i, HasLineDerivAt ℝ (fun y => fderiv ℝ σ (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ σ) (t, x) (0, e i) (1, 0)) x (e i)) ∧
    (∀ i, fderiv ℝ (fderiv ℝ σ) (t, x) (1, 0) (0, e i)
      = fderiv ℝ (fderiv ℝ σ) (t, x) (0, e i) (1, 0)) ∧
    (∀ i j, HasLineDerivAt ℝ (fun y => fderiv ℝ σ (t, y) (0, e i))
      (fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (0, e i)) x (e j)) ∧
    (∀ i j, fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (0, e i)
      = fderiv ℝ (fderiv ℝ σ) (t, x) (0, e i) (0, e j)) := by
  have hSd : HasFDerivAt (fderiv ℝ σ) (fderiv ℝ (fderiv ℝ σ) (t, x)) (t, x) :=
    (((hσ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (t, x)).hasFDerivAt
  have happ : ∀ w : ℝ × E3, HasFDerivAt (fun z => fderiv ℝ σ z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ σ) (t, x))) (t, x) := fun w =>
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (t, x) hSd
  have htime : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E3)) ((1 : ℝ), (0 : E3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hplace : ∀ j : Fin 3, HasDerivAt (fun τ : ℝ => ((t, x + τ • e j) : ℝ × E3))
      ((0 : ℝ), e j) 0 := by
    intro j
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • e j) (e j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
      simpa using this
    exact (hasDerivAt_const (0 : ℝ) t).prodMk h1
  have hsymm : ∀ a b : ℝ × E3, fderiv ℝ (fderiv ℝ σ) (t, x) a b
      = fderiv ℝ (fderiv ℝ σ) (t, x) b a :=
    fun a b => (hσ.contDiffAt.isSymmSndFDerivAt (by simp)) a b
  refine ⟨fun i => ?_, fun i => ?_, fun i => hsymm _ _, fun i j => ?_, fun i j => hsymm _ _⟩
  · exact (happ (0, e i)).comp_hasDerivAt t htime
  · have hp : HasFDerivAt (fun z => fderiv ℝ σ z (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E3))).comp
          (fderiv ℝ (fderiv ℝ σ) (t, x))) ((t, x + (0 : ℝ) • e i) : ℝ × E3) := by
      simpa using happ (1, 0)
    exact hp.comp_hasDerivAt (0 : ℝ) (hplace i)
  · have hp : HasFDerivAt (fun z => fderiv ℝ σ z (0, e i))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e i)).comp
          (fderiv ℝ (fderiv ℝ σ) (t, x))) ((t, x + (0 : ℝ) • e j) : ℝ × E3) := by
      simpa using happ (0, e i)
    exact hp.comp_hasDerivAt (0 : ℝ) (hplace j)

/-- **II.07.C02**, the balances of the scalar, joined, for a scalar that is a function of time and
place: let `σ(t, x)` be of class `C²` and obey at `(t, x)` the equation
`-K_s ∇²σ = g_m ρ_m + R_σ`. Then the density `u_σ = ½ K_s |∇σ|²` is differentiable in the time,
each component of `P_σ = -K_s ∂ₜσ ∇σ` is differentiable along its direction, and
`∂ₜu_σ + ∇·P_σ = (g_m ρ_m + R_σ) ∂ₜσ`; and each component of the stress
`S_ij = K_s (∂_iσ ∂_jσ - ½ δ_ij |∇σ|²)` is differentiable along the direction `j`, with
`∂_j S_ij = -(g_m ρ_m + R_σ) ∂_iσ`. The equality `∂ₜ∇σ = ∇∂ₜσ` is part of the proof. -/
theorem scalar_balances_of_function (K g ρm R : ℝ) (σ : ℝ × E3 → ℝ) (hσ : ContDiff ℝ 2 σ)
    (t : ℝ) (x : E3)
    (heq : -K * (∑ j, fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (0, e j)) = g * ρm + R) :
    (∃ (ut : ℝ) (d : Fin 3 → ℝ),
      HasDerivAt (fun s => K / 2 * ((fun i => fderiv ℝ σ (s, x) (0, e i))
        ⬝ᵥ fun i => fderiv ℝ σ (s, x) (0, e i))) ut t ∧
      (∀ j, HasLineDerivAt ℝ (fun y => -K * fderiv ℝ σ (t, y) (1, 0) * fderiv ℝ σ (t, y) (0, e j))
        (d j) x (e j)) ∧
      ut + ∑ j, d j = (g * ρm + R) * fderiv ℝ σ (t, x) (1, 0)) ∧
    ∀ i : Fin 3, ∃ d : Fin 3 → ℝ,
      (∀ j, HasLineDerivAt ℝ (fun y => K * (fderiv ℝ σ (t, y) (0, e i) * fderiv ℝ σ (t, y) (0, e j)
          - (if i = j then (fderiv ℝ σ (t, y) (0, e 0) * fderiv ℝ σ (t, y) (0, e 0)
            + fderiv ℝ σ (t, y) (0, e 1) * fderiv ℝ σ (t, y) (0, e 1)
            + fderiv ℝ σ (t, y) (0, e 2) * fderiv ℝ σ (t, y) (0, e 2)) / 2 else 0)))
        (d j) x (e j)) ∧
      ∑ j, d j = -(g * ρm + R) * fderiv ℝ σ (t, x) (0, e i) := by
  obtain ⟨hT, hSt, hcomm, hG, hGs⟩ := scalar_mixed_derivatives σ hσ t x
  set Hs : Fin 3 → Fin 3 → ℝ := fun i j => fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (0, e i)
    with hHs
  have hlap : -K * (Hs 0 0 + Hs 1 1 + Hs 2 2) = g * ρm + R := by
    rw [← heq, Fin.sum_univ_three]
  constructor
  · obtain ⟨h1, d, hd, hsum⟩ := scalar_energy_rates K (fun s i => fderiv ℝ σ (s, x) (0, e i)) t
      (fun i => fderiv ℝ (fderiv ℝ σ) (t, x) (1, 0) (0, e i)) hT
      (fun y => fderiv ℝ σ (t, y) (1, 0)) (fun y i => fderiv ℝ σ (t, y) (0, e i)) x
      (fun j => fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (1, 0)) Hs hSt hG
    refine ⟨_, d, h1, hd, ?_⟩
    rw [hsum]
    have e1 : (fun i => fderiv ℝ (fderiv ℝ σ) (t, x) (1, 0) (0, e i))
        = fun j => fderiv ℝ (fderiv ℝ σ) (t, x) (0, e j) (1, 0) := funext hcomm
    rw [e1, dotProduct_comm]
    linear_combination (fderiv ℝ σ (t, x) (1, 0)) * hlap
  · intro i
    obtain ⟨d, hd, hsum⟩ := scalar_stress_product_rule K
      (fun y i => fderiv ℝ σ (t, y) (0, e i)) x Hs hG i
    refine ⟨d, hd, ?_⟩
    rw [hsum, scalar_stress_divergence K _ Hs (fun i j => hGs i j) i]
    linear_combination (-(fderiv ℝ σ (t, x) (0, e i))) * hlap

/-- **II.07.C02**, the addition of the balances of field and scalar: let the density of energy of
the field at a place have the rate `ut` in the time and the components of its flux the
derivatives `d j` along their directions, with the balance of the statement
`∂ₜu + ∇·P = -R_σ ∂ₜσ - C·E`; and let the scalar have the rates `ut'`, `d' j` with
`∂ₜu_σ + ∇·P_σ = (g_m ρ_m + R_σ) ∂ₜσ`. Then the sums `u + u_σ` and `P + P_σ` have the
corresponding derivatives, and `∂ₜ(u + u_σ) + ∇·(P + P_σ) = -C·E + g_m ρ_m ∂ₜσ`: the terms with
`R_σ` cancel. -/
theorem joint_energy_balance_of_functions (u us : ℝ → ℝ) (P Ps : E3 → Fin 3 → ℝ) (t : ℝ) (x : E3)
    (ut ut' : ℝ) (d d' : Fin 3 → ℝ) (R σt CE g ρm : ℝ)
    (hu : HasDerivAt u ut t) (hus : HasDerivAt us ut' t)
    (hP : ∀ j, HasLineDerivAt ℝ (fun y => P y j) (d j) x (e j))
    (hPs : ∀ j, HasLineDerivAt ℝ (fun y => Ps y j) (d' j) x (e j))
    (hfield : ut + ∑ j, d j = -(R * σt) - CE)
    (hscalar : ut' + ∑ j, d' j = (g * ρm + R) * σt) :
    HasDerivAt (fun s => u s + us s) (ut + ut') t ∧
    (∀ j, HasLineDerivAt ℝ (fun y => P y j + Ps y j) (d j + d' j) x (e j)) ∧
    (ut + ut') + ∑ j, (d j + d' j) = -CE + g * ρm * σt := by
  refine ⟨hu.add hus, fun j => ?_, ?_⟩
  · have a := hP j
    have b := hPs j
    unfold HasLineDerivAt at a b ⊢
    exact a.add b
  · rw [Finset.sum_add_distrib]
    linear_combination hfield + hscalar

/-- **II.07.C02**, the addition of the balances of momentum of field and scalar: let the density
of momentum of the field have the rate `gt` and the components `T_ij` of its stress the
derivatives `d j` along the directions `j`, with the balance of the statement
`∂ₜg_i - ∂_jT_ij = R_σ ∂_iσ - (ρE + C×B)_i`; and let the stress of the scalar have the derivatives
`d' j` with `∂_jS_ij = -(g_m ρ_m + R_σ) ∂_iσ`. Then the components `T_ij - S_ij` have the
corresponding derivatives, and
`∂ₜg_i - ∂_j(T_ij - S_ij) = -(ρE + C×B)_i - g_m ρ_m ∂_iσ`: the terms with `R_σ` cancel. -/
theorem joint_momentum_balance_of_functions (T S : E3 → Fin 3 → ℝ) (x : E3) (gt : ℝ)
    (d d' : Fin 3 → ℝ) (R σi L g ρm : ℝ)
    (hT : ∀ j, HasLineDerivAt ℝ (fun y => T y j) (d j) x (e j))
    (hS : ∀ j, HasLineDerivAt ℝ (fun y => S y j) (d' j) x (e j))
    (hfield : gt - ∑ j, d j = R * σi - L)
    (hscalar : ∑ j, d' j = -(g * ρm + R) * σi) :
    (∀ j, HasLineDerivAt ℝ (fun y => T y j - S y j) (d j - d' j) x (e j)) ∧
    gt - ∑ j, (d j - d' j) = -L - g * ρm * σi := by
  refine ⟨fun j => ?_, ?_⟩
  · have a := hT j
    have b := hS j
    unfold HasLineDerivAt at a b ⊢
    exact a.sub b
  · rw [Finset.sum_sub_distrib]
    linear_combination hfield + hscalar

end ScalarBalances

section FieldBalances

open Matrix AbstractPhysics.ClassicalPhysics.Electromagnetism PhaseOne.CoverageClassicalRemainder

/-- **II.07.C02**, the balance of energy of the field, joined, for fields and coefficients that
are functions of time and place: at a point, let the coefficients `ρ_s`, `H` and the fields `X`,
`Y` be differentiable in the time and, at that time, along the three directions of the place, and
let the equations of the field with coefficients that vary hold there as hypotheses,
`∂ₜY = ∇×X` and `∂ₜ(ρ_s X) + ∇×(H Y) = γ C`. Then the density `u = ½ ρ_s |X|² + ½ H |Y|²` is
differentiable in the time, each component of the flux `P = K×X = -H X×Y` is differentiable along
its direction, and `∂ₜu + ∇·P = -(½ ∂ₜρ_s |X|² - ½ ∂ₜH |Y|²) + γ C·X`. With
`coefficient_rates_through_states` the first term is `-∑_ξ R_ξ ∂ₜξ`. -/
theorem field_energy_balance_of_functions (ρ H : ℝ → ℝ) (X Y : ℝ → Fin 3 → ℝ) (t ρt Ht : ℝ)
    (Xt Yt : Fin 3 → ℝ) (hρ : HasDerivAt ρ ρt t) (hH : HasDerivAt H Ht t)
    (hX : ∀ i, HasDerivAt (fun s => X s i) (Xt i) t)
    (hY : ∀ i, HasDerivAt (fun s => Y s i) (Yt i) t)
    (Hx : E3 → ℝ) (Xx Yx : E3 → Fin 3 → ℝ) (x gH : E3) (JX JY : Fin 3 → Fin 3 → ℝ)
    (hHx : ∀ j, HasLineDerivAt ℝ Hx (gH j) x (e j))
    (hXx : ∀ i j, HasLineDerivAt ℝ (fun y => Xx y i) (JX i j) x (e j))
    (hYx : ∀ i j, HasLineDerivAt ℝ (fun y => Yx y i) (JY i j) x (e j))
    (hH0 : Hx x = H t) (hX0 : Xx x = X t) (hY0 : Yx x = Y t) (γ : ℝ) (C : Fin 3 → ℝ)
    (hfar : Yt = curlJ JX)
    (hamp : ρ t • Xt = -ρt • X t - (H t • curlJ JY + gH ⨯₃ Y t) + γ • C) :
    ∃ (ut : ℝ) (d : Fin 3 → ℝ),
      HasDerivAt (fun s => ρ s / 2 * (X s ⬝ᵥ X s) + H s / 2 * (Y s ⬝ᵥ Y s)) ut t ∧
      (∀ j, HasLineDerivAt ℝ (fun y => -(Hx y * (Xx y ⨯₃ Yx y) j)) (d j) x (e j)) ∧
      ut + ∑ j, d j = -(ρt / 2 * (X t ⬝ᵥ X t) - Ht / 2 * (Y t ⬝ᵥ Y t)) + γ * (C ⬝ᵥ X t) := by
  have hu := field_energy_density_rate ρ H X Y t ρt Ht Xt Yt hρ hH hX hY
  have hbal := energy_balance_with_sources (ρ t) (H t) ρt Ht γ (X t) (Y t) Xt Yt (curlJ JX)
    (H t • curlJ JY + gH ⨯₃ Y t) C hfar hamp
  have hflux := energy_flux_divergence (H t) (X t) (Y t) gH JX JY
  have a01 : (0 : Fin 3) + 1 = 1 := rfl
  have a02 : (0 : Fin 3) + 2 = 2 := rfl
  have a11 : (1 : Fin 3) + 1 = 2 := rfl
  have a12 : (1 : Fin 3) + 2 = 0 := rfl
  have a21 : (2 : Fin 3) + 1 = 0 := rfl
  have a22 : (2 : Fin 3) + 2 = 1 := rfl
  have crj : ∀ (j : Fin 3) (p q : Fin 3 → ℝ),
      (p ⨯₃ q) j = p (j + 1) * q (j + 2) - p (j + 2) * q (j + 1) := by
    intro j p q
    fin_cases j <;> simp [cross_apply]
  refine ⟨_, fun j => -(gH j * (X t (j + 1) * Y t (j + 2) - X t (j + 2) * Y t (j + 1))
      + H t * (JX (j + 1) j * Y t (j + 2) + X t (j + 1) * JY (j + 2) j
        - JX (j + 2) j * Y t (j + 1) - X t (j + 2) * JY (j + 1) j)), hu, ?_, ?_⟩
  · intro j
    have a := hHx j
    have b := fun m => hXx m j
    have c := fun m => hYx m j
    unfold HasLineDerivAt at a b c ⊢
    have h := (a.mul (((b (j + 1)).mul (c (j + 2))).sub ((b (j + 2)).mul (c (j + 1))))).neg
    simp only [crj]
    convert h using 1
    simp only [Pi.mul_apply, Pi.sub_apply, zero_smul, add_zero, hH0, hX0, hY0]
    ring
  · rw [hbal, hflux]
    simp only [Fin.sum_univ_three, a01, a02, a11, a12, a21, a22, dotProduct, crj]
    ring

/-- **II.07.C02**, the balance of momentum of the field, joined, for fields and coefficients that
are functions of time and place: at a point, let `ρ_s X` and `Y` be differentiable in the time
and, at that time, the coefficients and the fields along the three directions of the place, and
let the equations of the field with coefficients that vary hold there as hypotheses,
`∂ₜY = ∇×X`, `∂ₜ(ρ_s X) + ∇×(H Y) = γ C`, `∇·Y = 0` and `∇·(ρ_s X) = -γ ρ`. Then each component
of the density of momentum `g = -ρ_s X×Y` is differentiable in the time, each component `T_ij` of
the stress along the direction `j`, and
`∂ₜg_i - ∂_jT_ij = (½ ∂_iρ_s |X|² - ½ ∂_iH |Y|²) + γ ρ X_i - γ (C×Y)_i`. With
`coefficient_rates_through_states` the first term is `∑_ξ R_ξ ∂_iξ`. -/
theorem field_momentum_balance_of_functions (ρ : ℝ → ℝ) (X Y : ℝ → Fin 3 → ℝ) (t : ℝ)
    (ρXt Yt : Fin 3 → ℝ) (h1 : ∀ i, HasDerivAt (fun s => ρ s * X s i) (ρXt i) t)
    (h2 : ∀ i, HasDerivAt (fun s => Y s i) (Yt i) t)
    (ρx Hx : E3 → ℝ) (Xx Yx : E3 → Fin 3 → ℝ) (x gρ gH : E3) (JX JY : Fin 3 → Fin 3 → ℝ)
    (hρx : ∀ j, HasLineDerivAt ℝ ρx (gρ j) x (e j))
    (hHx : ∀ j, HasLineDerivAt ℝ Hx (gH j) x (e j))
    (hXx : ∀ i j, HasLineDerivAt ℝ (fun y => Xx y i) (JX i j) x (e j))
    (hYx : ∀ i j, HasLineDerivAt ℝ (fun y => Yx y i) (JY i j) x (e j))
    (hρ0 : ρx x = ρ t) (hX0 : Xx x = X t) (hY0 : Yx x = Y t) (γ ρc : ℝ) (C : Fin 3 → ℝ)
    (hfar : Yt = curlJ JX)
    (hamp : ρXt = -(Hx x • curlJ JY + gH ⨯₃ Y t) + γ • C)
    (hdivY : JY 0 0 + JY 1 1 + JY 2 2 = 0)
    (hdivX : ρ t * (JX 0 0 + JX 1 1 + JX 2 2) + gρ ⬝ᵥ X t = -(γ * ρc)) (i : Fin 3) :
    ∃ (gt : ℝ) (d : Fin 3 → ℝ),
      HasDerivAt (fun s => -(ρ s * (X s ⨯₃ Y s) i)) gt t ∧
      (∀ j, HasLineDerivAt ℝ (fun y => stressT (ρx y) (Hx y) (Xx y) (Yx y) i j) (d j) x (e j)) ∧
      gt - ∑ j, d j = ((X t ⬝ᵥ X t) / 2 * gρ i - (Y t ⬝ᵥ Y t) / 2 * gH i)
        + γ * ρc * X t i - γ * (C ⨯₃ Y t) i := by
  have hg := momentum_density_rate ρ X Y t ρXt Yt h1 h2 i
  obtain ⟨d, hd, hsum⟩ := stress_divergence ρx Hx Xx Yx x gρ gH JX JY hρx hHx hXx hYx i
  have hbal := momentum_balance_background (ρ t) (Hx x) γ ρc (X t) (Y t) gρ gH C ρXt JX JY
    hamp hdivY hdivX i
  refine ⟨_, d, hg, hd, ?_⟩
  rw [hsum, hρ0, hX0, hY0, hfar, hbal]
  ring

end FieldBalances

/-! ## III.01.T04: the two counts for levels of any multiplicity -/

section LevelCounts

open PhaseOne.CoverageQuantumRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **III.01.T04 (1)**, the first count for levels of any multiplicity: for a self-adjoint operator
and a unit vector `ψ`, with the weight `‖P_a ψ‖²` of the level `a` (`P_a` the projection on the
whole level), the levels with a weight of at least `1/n` are finitely many, and at most `n`. -/
theorem selfadjoint_heavy_levels_card (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    [∀ a, (levelSpace A a).HasOrthogonalProjection] (ψ : E) (hψ : ‖ψ‖ = 1) (n : ℕ)
    (hn : 0 < n) :
    {a : ℝ | 1 / (n : ℝ) ≤ ‖(levelSpace A a).starProjection ψ‖ ^ 2}.Finite ∧
      {a : ℝ | 1 / (n : ℝ) ≤ ‖(levelSpace A a).starProjection ψ‖ ^ 2}.ncard ≤ n := by
  have hfin : ∀ s : Finset ℝ, (↑s ⊆ {a : ℝ | 1 / (n : ℝ) ≤ ‖(levelSpace A a).starProjection ψ‖ ^ 2})
      → s.card ≤ n := by
    intro s hs
    have h := selfadjoint_level_weights_le A hA s ψ
    rw [hψ, one_pow] at h
    have hc := AbstractPhysics.AbstractStructure.QuantumTheory.heavy_levels_card s
      (fun a => ‖(levelSpace A a).starProjection ψ‖ ^ 2) (fun a _ => by positivity) h n hn
    have hfs : s.filter (fun a => 1 / (n : ℝ) ≤ ‖(levelSpace A a).starProjection ψ‖ ^ 2) = s :=
      Finset.filter_true_of_mem fun a ha => hs ha
    rwa [hfs] at hc
  have hF : {a : ℝ | 1 / (n : ℝ) ≤ ‖(levelSpace A a).starProjection ψ‖ ^ 2}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (n + 1)
    have := hfin s hs
    omega
  refine ⟨hF, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hF]
  exact hfin _ (by simp)

/-- **III.01.T04 (1)**, the second count for levels of any multiplicity: for a self-adjoint operator
and any vector `ψ`, only countably many levels carry a weight `‖P_a ψ‖²` that is not zero. -/
theorem selfadjoint_weighted_levels_countable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    [∀ a, (levelSpace A a).HasOrthogonalProjection] (ψ : E) :
    {a : ℝ | ‖(levelSpace A a).starProjection ψ‖ ^ 2 ≠ 0}.Countable :=
  (selfadjoint_level_weights_hasSum A hA ψ).summable.countable_support

end LevelCounts

/-! ## III.06.C02: the factorization on smooth functions -/

section FactorizationOnSmoothFunctions

open Matrix PhaseOne.CoverageQuantumRemainder
open scoped ContDiff

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- III.06.C02: the space of the smooth functions of `n` real coordinates with several complex
components, a complex vector space. -/
def smoothFields (n : ℕ) (κ : Type*) [Fintype κ] : Submodule ℂ ((Fin n → ℝ) → κ → ℂ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ}
  zero_mem' := by
    show ContDiff ℝ ∞ (fun _ => 0 : (Fin n → ℝ) → κ → ℂ)
    exact contDiff_const
  add_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) =>
    show ContDiff ℝ ∞ (a + b) from ha.add hb
  smul_mem' := fun c ψ (ha : ContDiff ℝ ∞ ψ) => show ContDiff ℝ ∞ (c • ψ) from ha.const_smul c

/-- III.06.C02: a function belongs to the space of smooth functions exactly when it is smooth. -/
theorem mem_smoothFields {n : ℕ} {κ : Type*} [Fintype κ] (ψ : (Fin n → ℝ) → κ → ℂ) :
    ψ ∈ smoothFields n κ ↔ ContDiff ℝ ∞ ψ := by
  show ψ ∈ {ψ | ContDiff ℝ ∞ ψ} ↔ _
  rfl

omit [DecidableEq κ] in
/-- III.06.C02: `Γψ` is smooth when `ψ` is. -/
private theorem gammaDerivative_smooth (γ : Fin n → Matrix κ κ ℂ) (ψ : (Fin n → ℝ) → κ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (gammaDerivative γ ψ) := by
  let L : Fin n → (κ → ℂ) →L[ℝ] (κ → ℂ) := fun ν =>
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin (γ ν)).restrictScalars ℝ)
  have e : gammaDerivative γ ψ = fun y => ∑ ν, L ν (fderiv ℝ ψ y (Pi.single ν 1)) := by
    funext y; rfl
  rw [e]
  refine ContDiff.sum fun ν _ => ?_
  exact (L ν).contDiff.comp ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

omit [DecidableEq κ] in
/-- III.06.C02: a partial derivative of a smooth function is smooth. -/
private theorem partial_smooth (ψ : (Fin n → ℝ) → κ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (v : Fin n → ℝ) : ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- III.06.C02: the operator `Γ = γ^ν ∂_ν` (`gammaDerivative`) as a linear map of the space of
smooth functions with several components into itself. -/
noncomputable def gammaOperator (γ : Fin n → Matrix κ κ ℂ) :
    smoothFields n κ →ₗ[ℂ] smoothFields n κ where
  toFun ψ := ⟨gammaDerivative γ ψ.1,
    (mem_smoothFields _).mpr (gammaDerivative_smooth γ ψ.1 ((mem_smoothFields _).mp ψ.2))⟩
  map_add' := by
    intro a b
    ext y : 2
    have ha : DifferentiableAt ℝ a.1 y := (((mem_smoothFields _).mp a.2).differentiable (by simp)) y
    have hb : DifferentiableAt ℝ b.1 y := (((mem_smoothFields _).mp b.2).differentiable (by simp)) y
    show gammaDerivative γ (a.1 + b.1) y = gammaDerivative γ a.1 y + gammaDerivative γ b.1 y
    simp only [gammaDerivative]
    rw [fderiv_add ha hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [_root_.add_apply, Matrix.mulVec_add]
  map_smul' := by
    intro c a
    ext y : 2
    have ha : DifferentiableAt ℝ a.1 y := (((mem_smoothFields _).mp a.2).differentiable (by simp)) y
    show gammaDerivative γ (c • a.1) y = c • gammaDerivative γ a.1 y
    simp only [gammaDerivative]
    rw [fderiv_const_smul ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [_root_.smul_apply, Matrix.mulVec_smul]

/-- III.06.C02: the operator `□ = η^{μν} ∂_μ ∂_ν` as a linear map of the space of smooth functions
with several components into itself. -/
noncomputable def boxOperator (η : Fin n → Fin n → ℂ) :
    smoothFields n κ →ₗ[ℂ] smoothFields n κ where
  toFun ψ := ⟨fun x => ∑ μ, ∑ ν, η μ ν •
      fderiv ℝ (fun y => fderiv ℝ ψ.1 y (Pi.single ν 1)) x (Pi.single μ 1), by
    rw [mem_smoothFields]
    refine ContDiff.sum fun μ _ => ContDiff.sum fun ν _ => ?_
    have h := partial_smooth _ (partial_smooth ψ.1 ((mem_smoothFields _).mp ψ.2)
      (Pi.single ν 1)) (Pi.single μ 1)
    exact h.const_smul (η μ ν)⟩
  map_add' := by
    intro a b
    ext x : 2
    have ha : ∀ ν, DifferentiableAt ℝ (fun y => fderiv ℝ a.1 y (Pi.single ν 1)) x := fun ν =>
      ((partial_smooth a.1 ((mem_smoothFields _).mp a.2) _).differentiable (by simp)) x
    have hb : ∀ ν, DifferentiableAt ℝ (fun y => fderiv ℝ b.1 y (Pi.single ν 1)) x := fun ν =>
      ((partial_smooth b.1 ((mem_smoothFields _).mp b.2) _).differentiable (by simp)) x
    have e : ∀ ν, (fun y => fderiv ℝ (a.1 + b.1) y (Pi.single ν 1))
        = (fun y => fderiv ℝ a.1 y (Pi.single ν 1)) + fun y => fderiv ℝ b.1 y (Pi.single ν 1) := by
      intro ν
      funext y
      rw [fderiv_add ((((mem_smoothFields _).mp a.2).differentiable (by simp)) y) ((((mem_smoothFields _).mp b.2).differentiable (by simp)) y)]
      rfl
    show (∑ μ, ∑ ν, η μ ν •
        fderiv ℝ (fun y => fderiv ℝ (a.1 + b.1) y (Pi.single ν 1)) x (Pi.single μ 1))
      = (∑ μ, ∑ ν, η μ ν • fderiv ℝ (fun y => fderiv ℝ a.1 y (Pi.single ν 1)) x (Pi.single μ 1))
        + ∑ μ, ∑ ν, η μ ν • fderiv ℝ (fun y => fderiv ℝ b.1 y (Pi.single ν 1)) x (Pi.single μ 1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [e ν, fderiv_add (ha ν) (hb ν), _root_.add_apply, smul_add]
  map_smul' := by
    intro c a
    ext x : 2
    have ha : ∀ ν, DifferentiableAt ℝ (fun y => fderiv ℝ a.1 y (Pi.single ν 1)) x := fun ν =>
      ((partial_smooth a.1 ((mem_smoothFields _).mp a.2) _).differentiable (by simp)) x
    have e : ∀ ν, (fun y => fderiv ℝ (c • a.1) y (Pi.single ν 1))
        = c • fun y => fderiv ℝ a.1 y (Pi.single ν 1) := by
      intro ν
      funext y
      rw [fderiv_const_smul ((((mem_smoothFields _).mp a.2).differentiable (by simp)) y)]
      rfl
    show (∑ μ, ∑ ν, η μ ν •
        fderiv ℝ (fun y => fderiv ℝ (c • a.1) y (Pi.single ν 1)) x (Pi.single μ 1))
      = c • ∑ μ, ∑ ν, η μ ν • fderiv ℝ (fun y => fderiv ℝ a.1 y (Pi.single ν 1)) x (Pi.single μ 1)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [e ν, fderiv_const_smul (ha ν), _root_.smul_apply, smul_comm]

/-- **III.06.C02**, `Γ² = □` as operators on the smooth functions: for constant matrices with
`γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν}`, the linear map `Γ = γ^ν ∂_ν` of the space of smooth functions with
several components satisfies `Γ ∘ Γ = □`. -/
theorem gamma_operator_squared (γ : Fin n → Matrix κ κ ℂ) (η : Fin n → Fin n → ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix κ κ ℂ)) :
    gammaOperator γ ∘ₗ gammaOperator γ = (boxOperator η : smoothFields n κ →ₗ[ℂ] _) := by
  ext ψ x : 3
  exact gamma_derivative_squared γ η hγ ψ.1 x (((mem_smoothFields _).mp ψ.2).contDiffAt.of_le (by simp))

/-- **III.06.C02**, the factorization applied to `Γ = γ^ν ∂_ν` on the smooth functions with
several components: as linear maps of that space,
`(iΓ + μ)(iΓ - μ) = -(□ + μ²)`, for a constant scalar `μ`. -/
theorem factorization_on_smooth_fields (γ : Fin n → Matrix κ κ ℂ) (η : Fin n → Fin n → ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix κ κ ℂ)) (m : ℂ) :
    (Complex.I • gammaOperator γ + m • (1 : Module.End ℂ (smoothFields n κ)))
        * (Complex.I • gammaOperator γ - m • (1 : Module.End ℂ (smoothFields n κ)))
      = -(boxOperator η + (m ^ 2) • (1 : Module.End ℂ (smoothFields n κ))) :=
  AbstractPhysics.QuantumPhysics.QuantumFieldTheory.first_order_factorization
    (A := Module.End ℂ (smoothFields n κ)) (gammaOperator γ) (boxOperator η) m
    (gamma_operator_squared γ η hγ)

/-- **III.06.C02**, the consequence for a solution, for `Γ = γ^ν ∂_ν` on the smooth functions with
several components: a smooth `ψ` with `(iΓ - μ)ψ = 0` at every point satisfies
`(□ + μ²)ψ = 0` at every point, `□ψ = η^{μν} ∂_μ ∂_ν ψ`. -/
theorem smooth_first_order_solution_second_order (γ : Fin n → Matrix κ κ ℂ)
    (η : Fin n → Fin n → ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix κ κ ℂ)) (m : ℂ)
    (ψ : (Fin n → ℝ) → κ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsol : ∀ x, Complex.I • gammaDerivative γ ψ x - m • ψ x = 0) (x : Fin n → ℝ) :
    (∑ μ, ∑ ν, η μ ν • fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single ν 1)) x (Pi.single μ 1))
      + m ^ 2 • ψ x = 0 := by
  have h0 : Complex.I • gammaOperator γ (⟨ψ, (mem_smoothFields ψ).mpr hψ⟩ : smoothFields n κ)
      - m • (⟨ψ, (mem_smoothFields ψ).mpr hψ⟩ : smoothFields n κ) = 0 := by
    ext y : 2
    exact hsol y
  have h := PhaseOne.CoverageQuantumCompletion.first_order_solution_second_order
    (gammaOperator γ) (boxOperator η) (gamma_operator_squared γ η hγ) m ⟨ψ, (mem_smoothFields ψ).mpr hψ⟩ h0
  have h2 := congrFun (congrArg Subtype.val h) x
  exact h2

end FactorizationOnSmoothFunctions

/-! ## IV.03.T02: the commutator of the energy operator with the momentum on smooth functions -/

section WaveCommutator

open scoped ContDiff

variable {n : ℕ}

/-- IV.03.T02: the partial derivative in the coordinate `j` of a complex function of `n` real
coordinates. -/
noncomputable def wavePartial (j : Fin n) (ψ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x => fderiv ℝ ψ x (Pi.single j 1)

/-- IV.03.T02: the momentum `p̂_j = -i a ∂_j` of the wave realization, `a` the action constant
(here `act`). -/
noncomputable def waveMomentum (act : ℝ) (j : Fin n) (ψ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x => (-(Complex.I * act)) * wavePartial j ψ x

/-- IV.03.T02: the energy operator of the wave, `H = c ∑_k p̂_k² + V(x)` (for a body of mass `m`,
`c = 1/2m`): `Hψ = -c a² ∑_k ∂_k ∂_k ψ + V ψ`. -/
noncomputable def waveEnergy (act c : ℝ) (V : (Fin n → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    (Fin n → ℝ) → ℂ :=
  fun x => (-(c * act ^ 2 : ℝ) : ℂ) * ∑ k, wavePartial k (wavePartial k ψ) x + (V x : ℂ) * ψ x

/-- IV.03.T02: a partial derivative of a smooth wave is smooth. -/
private theorem wavePartial_smooth (j : Fin n) (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (wavePartial j ψ) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- IV.03.T02: the partial derivatives of a smooth wave commute. -/
private theorem wavePartial_comm (j k : Fin n) (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) :
    wavePartial j (wavePartial k ψ) = wavePartial k (wavePartial j ψ) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hsymm : IsSymmSndFDerivAt ℝ ψ x :=
    (hψ.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have key : ∀ a b : Fin n, wavePartial a (wavePartial b ψ) x
      = fderiv ℝ (fderiv ℝ ψ) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hsymm.eq _ _

/-- **IV.03.T02**, the commutator of the energy operator of the wave with the momentum, on smooth
functions, in any dimension: for `H = c ∑_k p̂_k² + V` with `V` of class `C¹` and
`p̂_j = -i a ∂_j`, and a smooth wave `ψ`, at every point
`(H p̂_j ψ - p̂_j H ψ)(x) = i a (∂_j V)(x) ψ(x)`. This is the hypothesis on the commutator of
`mean_momentum_rate`, with `∂V` the multiplication by the gradient of the potential. -/
theorem wave_energy_momentum_commutator (act c : ℝ) (V : (Fin n → ℝ) → ℝ) (hV : ContDiff ℝ 1 V)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) (j : Fin n) (x : Fin n → ℝ) :
    waveEnergy act c V (waveMomentum act j ψ) x - waveMomentum act j (waveEnergy act c V ψ) x
      = (Complex.I * act) * ((fderiv ℝ V x (Pi.single j 1) : ℝ) : ℂ) * ψ x := by
  have hd : ∀ φ : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ φ → ∀ y, DifferentiableAt ℝ φ y := fun φ hφ y =>
    (hφ.differentiable (by simp)) y
  have hpj : ContDiff ℝ ∞ (wavePartial j ψ) := wavePartial_smooth j ψ hψ
  -- the derivatives of the momentum
  have hmom : ∀ φ : (Fin n → ℝ) → ℂ, ContDiff ℝ ∞ φ → ∀ k : Fin n,
      wavePartial k (waveMomentum act j φ)
        = fun y => (-(Complex.I * act)) * wavePartial k (wavePartial j φ) y := by
    intro φ hφ k
    funext y
    have h := (hd _ (wavePartial_smooth j φ hφ) y).hasFDerivAt.const_mul (-(Complex.I * act))
    show fderiv ℝ (fun z => (-(Complex.I * act)) * wavePartial j φ z) y (Pi.single k 1) = _
    rw [h.fderiv]
    rfl
  have hmom2 : ∀ k : Fin n, wavePartial k (wavePartial k (waveMomentum act j ψ)) x
      = (-(Complex.I * act)) * wavePartial k (wavePartial k (wavePartial j ψ)) x := by
    intro k
    rw [hmom ψ hψ k]
    have h := (hd _ (wavePartial_smooth k _ hpj) x).hasFDerivAt.const_mul (-(Complex.I * act))
    show fderiv ℝ (fun z => (-(Complex.I * act)) * wavePartial k (wavePartial j ψ) z) x
      (Pi.single k 1) = _
    rw [h.fderiv]
    rfl
  -- the derivative of the energy operator applied to the wave
  have hVc : HasFDerivAt (fun y => ((V y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ V x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hV.differentiable (by norm_num)) x).hasFDerivAt
  have hkin : ∀ k : Fin n, HasFDerivAt (wavePartial k (wavePartial k ψ))
      (fderiv ℝ (wavePartial k (wavePartial k ψ)) x) x := fun k =>
    (hd _ (wavePartial_smooth k _ (wavePartial_smooth k ψ hψ)) x).hasFDerivAt
  have hsum : HasFDerivAt (fun y => ∑ k, wavePartial k (wavePartial k ψ) y)
      (∑ k, fderiv ℝ (wavePartial k (wavePartial k ψ)) x) x :=
    HasFDerivAt.fun_sum fun k _ => hkin k
  have hH : HasFDerivAt (waveEnergy act c V ψ)
      ((-(c * act ^ 2 : ℝ) : ℂ) • ∑ k, fderiv ℝ (wavePartial k (wavePartial k ψ)) x
        + ((V x : ℂ) • fderiv ℝ ψ x + ψ x • Complex.ofRealCLM.comp (fderiv ℝ V x))) x :=
    (hsum.const_mul _).add (hVc.mul (hd ψ hψ x).hasFDerivAt)
  have hpH : waveMomentum act j (waveEnergy act c V ψ) x
      = (-(Complex.I * act)) * ((-(c * act ^ 2 : ℝ) : ℂ)
          * ∑ k, wavePartial j (wavePartial k (wavePartial k ψ)) x
        + ((V x : ℂ) * wavePartial j ψ x
          + ψ x * ((fderiv ℝ V x (Pi.single j 1) : ℝ) : ℂ))) := by
    show (-(Complex.I * act)) * fderiv ℝ (waveEnergy act c V ψ) x (Pi.single j 1) = _
    rw [hH.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rfl
  have hswap : ∀ k : Fin n, wavePartial j (wavePartial k (wavePartial k ψ)) x
      = wavePartial k (wavePartial k (wavePartial j ψ)) x := by
    intro k
    rw [wavePartial_comm j k _ (wavePartial_smooth k ψ hψ), wavePartial_comm j k ψ hψ]
  rw [hpH]
  simp only [waveEnergy, hmom2, hswap]
  simp only [waveMomentum]
  rw [← Finset.mul_sum]
  ring

end WaveCommutator

/-! ## IV.03.C02: several modes together -/

section SeveralModes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open PhaseOne.CoverageCorrespondencesRemainder

/-- **IV.03.C02** for several modes together and a vector state, "the mean amplitude obeys the
equation of `α` in IV.03.T03": for finitely many modes with lowering operators `a_j` and raising
operators `a_j†` (the adjoints) on a common invariant domain, with `[a_j, a_k†] = δ_{jk}` and
`[a_j, a_k] = 0`, the energy `H = ∑_j (a ω_j a_j†a_j - g_j (a_j + a_j†))` (`a` the action constant,
here `act`), and a unit vector moving by `ψ' = -(i/act) H ψ` such that `a_k ψ` has the derivative
`a_k ψ'`: the mean amplitude `α_k = ⟨ψ, a_k ψ⟩` of each mode has a rate with
`i α_k' = ω_k α_k - g_k/act`, the equation of that mode alone. With
`g_k = γ c_k √(act / (2 ρ_s ω_k))` this is `i α_k' = ω_k α_k - γ c_k / √(2 ρ_s ω_k act)`. -/
theorem mean_amplitude_equation_several_modes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (act : ℝ) (ω g : ι → ℝ) (hact : act ≠ 0) (a ad : ι → V →ₗ[ℂ] V)
    (hcomm : ∀ j k, a j * ad k - ad k * a j = if j = k then 1 else 0)
    (haa : ∀ j k, a j * a k = a k * a j)
    (hadj : ∀ j x y, inner ℂ (ad j x) y = inner ℂ x (a j y))
    (ψ : ℝ → V) (t : ℝ) (hnorm : ‖ψ t‖ = 1)
    (hψ : HasDerivAt ψ ((-(Complex.I / act)) •
      ∑ j, (((act * ω j : ℝ) : ℂ) • ad j (a j (ψ t)) - (g j : ℂ) • (a j (ψ t) + ad j (ψ t)))) t)
    (k : ι)
    (ha : HasDerivAt (fun s => a k (ψ s)) (a k ((-(Complex.I / act)) •
      ∑ j, (((act * ω j : ℝ) : ℂ) • ad j (a j (ψ t)) - (g j : ℂ) • (a j (ψ t) + ad j (ψ t))))) t) :
    ∃ α' : ℂ, HasDerivAt (fun s => inner ℂ (ψ s) (a k (ψ s))) α' t
      ∧ Complex.I * α' = ω k * inner ℂ (ψ t) (a k (ψ t)) - g k / act := by
  have hc : ∀ j l x, a j (ad l x) = ad l (a j x) + if j = l then x else 0 := by
    intro j l x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) (hcomm j l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
    by_cases hjl : j = l <;> simp [hjl]
  have haa' : ∀ j l x, a j (a l x) = a l (a j x) := by
    intro j l x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) (haa j l)
    simpa only [mul_apply_eq_comp] using this
  have hadj' : ∀ j x y, inner ℂ (a j x) y = inner ℂ x (ad j y) := by
    intro j x y
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  let H : V →ₗ[ℂ] V := ∑ j, (((act * ω j : ℝ) : ℂ) • (ad j * a j) - (g j : ℂ) • (a j + ad j))
  have hHapp : ∀ x, H x
      = ∑ j, (((act * ω j : ℝ) : ℂ) • ad j (a j x) - (g j : ℂ) • (a j x + ad j x)) := by
    intro x
    simp only [H, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, LinearMap.add_apply]
  have hH : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y) := by
    intro x y
    rw [hHapp, hHapp, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, Complex.conj_ofReal, hadj, hadj']
    ring
  have hrate := mean_rate_from_commutator act H (a k) hH ψ t (by rw [hHapp]; exact hψ)
    (by rw [hHapp]; exact ha)
  refine ⟨_, hrate, ?_⟩
  have hcommH : H (a k (ψ t)) - a k (H (ψ t))
      = -(((act * ω k : ℝ) : ℂ) • a k (ψ t)) + (g k : ℂ) • ψ t := by
    rw [hHapp, hHapp, map_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ j, (((act * ω j : ℝ) : ℂ) • ad j (a j (a k (ψ t)))
          - (g j : ℂ) • (a j (a k (ψ t)) + ad j (a k (ψ t))))
        - a k (((act * ω j : ℝ) : ℂ) • ad j (a j (ψ t)) - (g j : ℂ) • (a j (ψ t) + ad j (ψ t)))
        = if k = j then -(((act * ω k : ℝ) : ℂ) • a k (ψ t)) + (g k : ℂ) • ψ t else 0 := by
      intro j
      simp only [map_sub, map_smul, map_add, hc, haa' k j]
      by_cases hkj : k = j
      · subst hkj
        simp only [ite_true]
        module
      · simp only [hkj, ite_false, add_zero]
        module
    simp only [hterm]
    rw [Finset.sum_ite_eq]
    simp
  rw [hcommH, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hnorm]
  have hact' : (act : ℂ) ≠ 0 := by exact_mod_cast hact
  push_cast
  field_simp
  linear_combination (-(act : ℂ) * ω k * inner ℂ (ψ t) (a k (ψ t)) + g k) * Complex.I_sq

end SeveralModes

/-! ## IV.05.T03: the two forms of the variance of the energy -/

section EnergyVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **IV.05.T03**, the variance of the energy in its two forms: for a probability measure `P` of
the momentum states for which `ε` and `ε²` are integrable, the mean square deviation of the energy
from its mean is the mean square minus the square of the mean,
`∫ (ε - ⟨ε⟩)² dP = ∫ ε² dP - (∫ ε dP)²`. The left side is the variance of
`force_variance_measure`, the right side that of `beam_differs_first_order_measure`. -/
theorem energy_variance_two_forms (P : Measure Ω) [IsProbabilityMeasure P] (ε : Ω → ℝ)
    (h1 : Integrable ε P) (h2 : Integrable (fun p => ε p ^ 2) P) :
    ∫ p, (ε p - ∫ q, ε q ∂P) ^ 2 ∂P = (∫ p, ε p ^ 2 ∂P) - (∫ p, ε p ∂P) ^ 2 := by
  set m := ∫ q, ε q ∂P with hm
  have e : (fun p => (ε p - m) ^ 2) = fun p => ε p ^ 2 - 2 * m * ε p + m ^ 2 := by
    funext p; ring
  have i1 : Integrable (fun p => 2 * m * ε p) P := h1.const_mul (2 * m)
  have i2 : Integrable (fun p => ε p ^ 2 - 2 * m * ε p) P := h2.sub i1
  rw [e, integral_add i2 (integrable_const _), integral_sub h2 i1, integral_const_mul,
    integral_const]
  simp only [probReal_univ, smul_eq_mul]
  rw [← hm]; ring

/-- **IV.05.T03**, the canonical preparation as a probability measure: for a measure `μ` of the
momentum states and the weights `e^{-βNε}` with `z = ∫ e^{-βNε} dμ ≠ 0` and `ε² e^{-βNε}`
integrable, the measure `P` with the density `e^{-βNε}/z` is a probability measure, and the mean
square deviation of the energy in it is the expression of `beam_differs_first_order_measure`:
`∫ (ε - ⟨ε⟩)² dP = M₂/z - (M₁/z)²` with `M_k = ∫ ε^k e^{-βNε} dμ`. With
`force_variance_measure` the variance of the force `-ε∇N` in the canonical preparation is
therefore `(M₂/z - (M₁/z)²) |∇N|²`. -/
theorem canonical_energy_variance {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) (ε : Ω → ℝ) (hε : AEMeasurable ε μ) (β N : ℝ)
    (hz : (∫ p, Real.exp (-(β * N * ε p)) ∂μ) ≠ 0)
    (h2 : Integrable (fun p => ε p ^ 2 * Real.exp (-(β * N * ε p))) μ) (v : V) :
    IsProbabilityMeasure (μ.withDensity fun p =>
        ENNReal.ofReal (Real.exp (-(β * N * ε p)) / ∫ q, Real.exp (-(β * N * ε q)) ∂μ)) ∧
      ∫ p, (ε p - ∫ q, ε q ∂(μ.withDensity fun p =>
          ENNReal.ofReal (Real.exp (-(β * N * ε p)) / ∫ q, Real.exp (-(β * N * ε q)) ∂μ))) ^ 2
          ∂(μ.withDensity fun p =>
            ENNReal.ofReal (Real.exp (-(β * N * ε p)) / ∫ q, Real.exp (-(β * N * ε q)) ∂μ))
        = (∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
          - ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)) ^ 2 ∧
      ∫ p, ‖(-ε p) • v - (-∫ q, ε q ∂(μ.withDensity fun p =>
          ENNReal.ofReal (Real.exp (-(β * N * ε p)) / ∫ q, Real.exp (-(β * N * ε q)) ∂μ))) • v‖ ^ 2
          ∂(μ.withDensity fun p =>
            ENNReal.ofReal (Real.exp (-(β * N * ε p)) / ∫ q, Real.exp (-(β * N * ε q)) ∂μ))
        = ((∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
          - ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)) ^ 2) * ‖v‖ ^ 2 := by
  set z := ∫ q, Real.exp (-(β * N * ε q)) ∂μ with hzdef
  have hint0 : Integrable (fun p => Real.exp (-(β * N * ε p))) μ := by
    by_contra hni
    exact hz (integral_undef hni)
  have hzpos : 0 < z :=
    lt_of_le_of_ne (integral_nonneg fun p => (Real.exp_pos _).le) (Ne.symm hz)
  have hwm : AEMeasurable (fun p => Real.exp (-(β * N * ε p))) μ :=
    (Real.measurable_exp.comp_aemeasurable ((hε.const_mul (β * N)).neg))
  have hdm : AEMeasurable (fun p =>
      ENNReal.ofReal (Real.exp (-(β * N * ε p)) / z)) μ :=
    (hwm.div_const z).ennreal_ofReal
  set P := μ.withDensity fun p => ENNReal.ofReal (Real.exp (-(β * N * ε p)) / z) with hP
  have hint1 : Integrable (fun p => ε p * Real.exp (-(β * N * ε p))) μ := by
    refine Integrable.mono' (h2.add hint0) (hε.mul hwm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [Pi.add_apply]
    have e1 : ε p ^ 2 = |ε p| ^ 2 := (sq_abs _).symm
    rw [e1]
    nlinarith [sq_nonneg (|ε p| - 1), Real.exp_pos (-(β * N * ε p)),
      mul_nonneg (sq_nonneg (|ε p| - 1)) (Real.exp_pos (-(β * N * ε p))).le]
  have key : ∀ f : Ω → ℝ, ∫ p, f p ∂P = (∫ p, f p * Real.exp (-(β * N * ε p)) ∂μ) / z := by
    intro f
    rw [hP, integral_withDensity_eq_integral_toReal_smul₀ hdm
      (Eventually.of_forall fun p => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hzpos.le)]
    ring
  have keyI : ∀ f : Ω → ℝ, Integrable (fun p => f p * Real.exp (-(β * N * ε p))) μ →
      Integrable f P := by
    intro f hf
    rw [hP, integrable_withDensity_iff_integrable_smul₀' hdm
      (Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
    refine (hf.div_const z).congr (Eventually.of_forall fun p => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hzpos.le)]
    ring
  have hprob : IsProbabilityMeasure P := by
    constructor
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint0.div_const z)
        (Eventually.of_forall fun p => div_nonneg (Real.exp_pos _).le hzpos.le),
      integral_div, div_self hz, ENNReal.ofReal_one]
  have hvar : ∫ p, (ε p - ∫ q, ε q ∂P) ^ 2 ∂P
      = (∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) / z
        - ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) / z) ^ 2 := by
    rw [energy_variance_two_forms P ε (keyI _ hint1) (keyI _ h2), key, key]
  refine ⟨hprob, hvar, ?_⟩
  rw [PhaseOne.CoverageCorrespondencesRemainder.force_variance_measure, hvar]

end EnergyVariance

/-! ## IV.06.T03: the acceleration at rest with the factor of lengths -/

section FactorOfLengths

open PhaseOne.CoverageClassical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **IV.06.T03**, the canonical equations with the factor of lengths (Appendix M.5): for the
energy relation `ε² = E₀² + c² |p|²/A²` and the energy `H = N ε`, the gradient of `H` in the
momentum is `N c² p / (A² ε)`, and at `p = 0`, for `E₀ > 0`, its gradient in the place is
`E₀ ∇N`: the canonical equations are `ẋ = N c² p / (A² ε)` and, at rest, `ṗ = -E₀ ∇N`. -/
theorem length_factor_hamiltonian_gradients (N A : E → ℝ) (g : E) (c e0 : ℝ) (x p : E)
    (he0 : 0 < e0) (hN : HasGradientAt N g x) :
    HasGradientAt (fun p' : E => N x * branchEnergy (c ^ 2 / A x ^ 2) e0 p')
        ((N x * (c ^ 2 / A x ^ 2) / branchEnergy (c ^ 2 / A x ^ 2) e0 p) • p) p ∧
      HasGradientAt (fun x' : E => N x' * branchEnergy (c ^ 2 / A x' ^ 2) e0 (0 : E))
        (e0 • g) x := by
  have hpos : 0 < c ^ 2 / A x ^ 2 * ‖p‖ ^ 2 + e0 ^ 2 := by positivity
  refine ⟨(PhaseOne.CoverageClassicalFurther.free_fall_hamiltonian_gradients N g
    (c ^ 2 / A x ^ 2) e0 x p hN hpos).1, ?_⟩
  have e : (fun x' : E => N x' * branchEnergy (c ^ 2 / A x' ^ 2) e0 (0 : E))
      = fun x' => N x' * e0 := by
    funext x'
    simp [branchEnergy, Real.sqrt_sq he0.le]
  rw [e, hasGradientAt_iff_hasFDerivAt]
  have h := hN.hasFDerivAt.mul_const e0
  refine h.congr_fderiv ?_
  ext w
  simp

omit [CompleteSpace E] in
/-- **IV.06.T03**, the acceleration at rest with the factor of lengths (Appendix M.5): along a
motion that obeys `ẋ = N c² p / (A² ε)` near the time `t`, with `ε² = E₀² + c² |p|²/A²`, and that
is at rest at `t` (`p(t) = 0`) with `ṗ(t) = -E₀ ∇N`, the rate of place has at `t` the derivative
`-c² N ∇N / A²`. -/
theorem acceleration_at_rest_with_length_factor (N A : E → ℝ) (g : E) (c e0 : ℝ)
    (x p : ℝ → E) (t : ℝ) (he0 : 0 < e0) (hA : A (x t) ≠ 0)
    (hNc : ContinuousAt N (x t)) (hAc : ContinuousAt A (x t))
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x
      ((N (x s) * (c ^ 2 / A (x s) ^ 2) / branchEnergy (c ^ 2 / A (x s) ^ 2) e0 (p s)) • p s) s)
    (hrest : p t = 0) (hp : HasDerivAt p (-(e0 • g)) t) :
    HasDerivAt (deriv x) (-((c ^ 2 * N (x t) / A (x t) ^ 2) • g)) t := by
  have hxt := hx.self_of_nhds
  have hxc : ContinuousAt x t := hxt.continuousAt
  have hpc : ContinuousAt p t := hp.continuousAt
  set φ : ℝ → ℝ := fun s =>
    N (x s) * (c ^ 2 / A (x s) ^ 2) / branchEnergy (c ^ 2 / A (x s) ^ 2) e0 (p s) with hφ
  have hv : deriv x =ᶠ[𝓝 t] fun s => φ s • p s := hx.mono fun s h => h.deriv
  have hbr : branchEnergy (c ^ 2 / A (x t) ^ 2) e0 (p t) = e0 := by
    simp [branchEnergy, hrest, Real.sqrt_sq he0.le]
  have hφc : ContinuousAt φ t := by
    have hNx : ContinuousAt (fun s => N (x s)) t := ContinuousAt.comp (g := N) hNc hxc
    have hAx : ContinuousAt (fun s => A (x s)) t := ContinuousAt.comp (g := A) hAc hxc
    have hc2 : ContinuousAt (fun s => c ^ 2 / A (x s) ^ 2) t :=
      continuousAt_const.div (hAx.pow 2) (pow_ne_zero 2 hA)
    have hbe : ContinuousAt (fun s => branchEnergy (c ^ 2 / A (x s) ^ 2) e0 (p s)) t := by
      unfold branchEnergy
      exact ((hc2.mul (hpc.norm.pow 2)).add continuousAt_const).sqrt
    refine (hNx.mul hc2).div hbe ?_
    rw [hbr]; exact he0.ne'
  have hφt : φ t = N (x t) * (c ^ 2 / A (x t) ^ 2) / e0 := by
    simp only [hφ]; rw [hbr]
  -- the product of a function continuous at `t` with one that vanishes and is differentiable there
  have hprod : HasDerivAt (fun s => φ s • p s) (φ t • (-(e0 • g))) t := by
    rw [hasDerivAt_iff_tendsto_slope] at hp ⊢
    have hsl : slope (fun s => φ s • p s) t = fun s => φ s • slope p t s := by
      funext s
      simp only [slope, vsub_eq_sub, hrest, smul_zero, sub_zero]
      rw [smul_comm]
    rw [hsl]
    exact (hφc.tendsto.mono_left nhdsWithin_le_nhds).smul hp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hv
  convert hprod using 1
  rw [hφt, smul_neg, smul_smul]
  congr 2
  field_simp

/-- **IV.06.T03**, the acceleration at rest for the pair of factors of the statement (Appendix
M.5): with `N = e^{-κσ/c²}` and `A = e^{(λ-κ/c²)σ}`, the coefficient of `∇σ` in the acceleration at
rest `-c² N ∇N / A²`, where `∇N = -(κ/c²) N ∇σ`, is `κ N²/A² = κ e^{-2λσ}`; it is `κ` at `σ = 0`
and differs from `κ` by at most `|κ| · 2 |2λσ|` where `|2λσ| ≤ 1`. So the acceleration is `κ ∇σ` to
first order in `σ`, and the factor of lengths enters at second order only. -/
theorem acceleration_at_rest_pair_of_factors (lam κ c σ : ℝ) (hc : c ≠ 0) :
    -(c ^ 2 * Real.exp (-(κ / c ^ 2) * σ) / Real.exp ((lam - κ / c ^ 2) * σ) ^ 2)
          * (-(κ / c ^ 2) * Real.exp (-(κ / c ^ 2) * σ))
        = κ * (Real.exp (-(κ / c ^ 2) * σ) ^ 2 / Real.exp ((lam - κ / c ^ 2) * σ) ^ 2)
      ∧ κ * (Real.exp (-(κ / c ^ 2) * σ) ^ 2 / Real.exp ((lam - κ / c ^ 2) * σ) ^ 2)
        = κ * Real.exp (-(2 * lam * σ))
      ∧ κ * Real.exp (-(2 * lam * (0 : ℝ))) = κ
      ∧ (|2 * lam * σ| ≤ 1 → |κ * Real.exp (-(2 * lam * σ)) - κ| ≤ |κ| * (2 * |2 * lam * σ|)) := by
  have hq : Real.exp (-(κ / c ^ 2) * σ) ^ 2 / Real.exp ((lam - κ / c ^ 2) * σ) ^ 2
      = Real.exp (-(2 * lam * σ)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  refine ⟨?_, by rw [hq], by simp, ?_⟩
  · have hne : Real.exp ((lam - κ / c ^ 2) * σ) ^ 2 ≠ 0 := by positivity
    field_simp
  · intro hsmall
    have e : κ * Real.exp (-(2 * lam * σ)) - κ = κ * (Real.exp (-(2 * lam * σ)) - 1) := by ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hx : |-(2 * lam * σ)| ≤ 1 := by rwa [abs_neg]
    have := Real.abs_exp_sub_one_le hx
    rwa [abs_neg] at this

end FactorOfLengths

/-! ## IV.08.X02: the family `r ↦ r^√2` -/

section SqrtTwoFamily

/-- **IV.08.X02**, the example as the statement words it: the family `F(r) = r^{√2}` on the positive
reals is continuous, satisfies `F(r t) = F(r) F(t)` for all positive `r`, `t`, and is not
`r ↦ r^n` for any whole `n`: its exponent is not an integer. -/
theorem sqrt_two_family_continuous_multiplicative :
    Continuous (fun r : {r : ℝ // 0 < r} => (r : ℝ) ^ Real.sqrt 2) ∧
      (∀ r t : {r : ℝ // 0 < r},
        ((r : ℝ) * (t : ℝ)) ^ Real.sqrt 2 = (r : ℝ) ^ Real.sqrt 2 * (t : ℝ) ^ Real.sqrt 2) ∧
      ¬ ∃ n : ℤ, ∀ r : {r : ℝ // 0 < r}, (r : ℝ) ^ Real.sqrt 2 = (r : ℝ) ^ n := by
  refine ⟨?_, fun r t => Real.mul_rpow r.2.le t.2.le, ?_⟩
  · exact Continuous.rpow_const continuous_subtypeVal fun r => Or.inl r.2.ne'
  · rintro ⟨n, h⟩
    have h2 := h ⟨2, by norm_num⟩
    have h3 := congrArg Real.log h2
    simp only [] at h3
    rw [Real.log_rpow (by norm_num), Real.log_zpow] at h3
    have hlog : Real.log 2 ≠ 0 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
    have h4 : Real.sqrt 2 = (n : ℝ) := mul_right_cancel₀ hlog h3
    exact irrational_sqrt_two.ne_int n h4

end SqrtTwoFamily


end PhaseOne.CoverageClosing
