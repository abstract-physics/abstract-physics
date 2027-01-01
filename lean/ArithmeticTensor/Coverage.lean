import Mathlib
import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses
import ArithmeticTensor.Evaluations
import ArithmeticTensor.LightLabels
import ArithmeticTensor.CoherentLabels
import ArithmeticTensor.Completions
import ArithmeticTensor.Electromagnetism
import ArithmeticTensor.LightSenses
import ArithmeticTensor.Observation
import ArithmeticTensor.Formation
import ArithmeticTensor.LevelCurve
import ArithmeticTensor.Supplements

/-!
# Further steps of the topical paper on arithmetic tensor geometry

Steps of derivations of the paper that the other modules of `ArithmeticTensor` do not contain, by
statement.

* ATG.01.T01 — `bridge_converse`, `bridge_converse_not_equal`: the converse clause, and that it gives
  no more.
* ATG.11.T04 — `no_invariant_character`: the model of pairs has no invariant character.
* ATG.12.T05 — `sharedLabel`, `sharedLabel_eq`, `sharedLabel_product`, `sharedLabel_projection`: shared
  labels satisfy the two hypotheses of the theorem.
* ATG.13.D01 — `dirWidth`, `BoundedFn`, `dirWidth_bounded`, `dirWidth_image`,
  `candidate_weight_consequences`: the three consequences stated with the definition.
* ATG.02.X02 — `dyadic_not_generated_by_finite`: the common denominator of a finite list.
* ATG.02.T04 — `least_denominator_size`: the least size is attained at the largest coefficient.
* ATG.14.T03 — `block_sum_law_under_scale`: the rule of the scale keeps the law of block sums.
* ATG.15.C02 — `additive_on_powers`: the value of a power.
* ATG.17.X03 — `rotation_family_exponents`: the exponents of the invariant factors at five.
* ATG.03.T01 — `distribution_returns`: part (4).
* ATG.03.T03 — `level_at_D_eq_zero_iff`: the case of equality in (1).
* ATG.03.C05 — `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat`: the Gibbs weights,
  and the sum as a rate.
* ATG.04.T04, ATG.04.T05 — `phases_acting_trivially_int`, `phases_not_told_apart`: the counts of phases.
* ATG.04.T06 — `denominator_of_form_dvd`: part (4).
* ATG.04.C08 — `charge_rational_along_chain`, `largest_unit`: part (2), and the largest unit of (3).
* ATG.05.T01 — `residual_phases_iff_of_dense`: the passage to limits in (1).
* ATG.05.T05, ATG.05.C01 — `HasLabel`, `labelPart`, `labelPart_integrand_continuous`,
  `labelPart_hasLabel`, `labelPart_of_hasLabel`, `labelPart_sub`, `labelPart_norm_le`, `labelPart_mem`,
  `label_limit_of_local`, `coherent_label_has_local`, `label_mean_zero_of_local`, `star_hasLabel`,
  `coherent_in_first_iff_dvd`: the projection onto a label and what the two proofs take from it.
* ATG.06.T03 — `full_place_attained`, `single_carriers_lowest`: attainment and the last sentence of (3).
* ATG.07.T02 — `parts_of_distinct_labels_independent`, `sum_unchanged_iff_each_part`: a sum of parts is
  unchanged exactly when each part is.
* ATG.07.T04 — `orders_are_least`, `finite_order_orders`: the orders in (3).
* ATG.08.T02 — `occurring_triples_index_two`: the index two.
* ATG.08.C02 — `least_size_of_parts`: the bound from the parts and the case of equality.
* ATG.09.C01 — `links_quadratic_form`, `open_connected_links_positive`,
  `closed_links_kernel_constant`: the matrix of connected open links is positive; on closed links only
  the constant mode is without stiffness.
* ATG.09.C04 — `parts_parity_of_net_number`: the parity of the number of parts.
* ATG.10.C01 — `three_fold_orders`: the orders `6r + 2` and `6r + 4` of (3).
* ATG.10.T05 — `composite_differences_example`: the example of (1).
-/

namespace ArithmeticTensor.Coverage

open Filter Topology Matrix

/-! ## ATG.01.T01: the converse -/

section Converse

variable {A Mod : Type*} [Ring A] [AddCommGroup Mod] [Module A Mod]

/-- ATG.01.T01, the converse clause: from the first-order relation `∇G = XG` and `∇²G = KG` one obtains
`(D(X) + X² - K) G = 0`. -/
theorem bridge_converse (D : A → A) (nabla : Mod →+ Mod)
    (hN : ∀ (a : A) (G : Mod), nabla (a • G) = D a • G + a • nabla G)
    (B K : A) (G : Mod) (h : nabla G = B • G) (h2 : nabla (nabla G) = K • G) :
    (D B + B * B - K) • G = 0 := by
  rw [sub_smul, ← AbstractPhysics.AbstractStructure.CoreForms.bridge D nabla hN B G h, h2, sub_self]

end Converse

/-- ATG.01.T01, the last clause: the converse gives no more. There are a derivation, a map `∇` with the
rule of the product and `G` with `∇G = XG` and `∇²G = KG` for which `D(X) + X² ≠ K`; equality of the
coefficients needs a cancellation of `G`. -/
theorem bridge_converse_not_equal :
    ∃ (D : ℤ → ℤ) (nabla : ℤ →+ ℤ) (B K G : ℤ),
      (∀ a b : ℤ, D (a * b) = D a * b + a * D b) ∧
      (∀ a G : ℤ, nabla (a • G) = D a • G + a • nabla G) ∧
      nabla G = B • G ∧ nabla (nabla G) = K • G ∧ D B + B * B ≠ K :=
  ⟨fun _ => 0, 0, 0, 1, 0, by simp, by simp, by simp, by simp, by simp⟩

/-! ## ATG.11.T04 (1): no invariant character -/

/-- ATG.11.T04 (1), the stronger form: on pairs of non-negative reals with the operations by
components, an additive normalized evaluation that the swap leaves unchanged gives both complementary
idempotents the value `1/2`, a multiplicative one gives an idempotent only `0` or `1`; so there is no
invariant character. -/
theorem no_invariant_character :
    (∀ φ : NNReal × NNReal → ℝ, (∀ a b, φ (a + b) = φ a + φ b) → φ (1, 1) = 1 →
        (∀ z, φ (z.2, z.1) = φ z) → φ (1, 0) = 1 / 2 ∧ φ (0, 1) = 1 / 2) ∧
      (∀ φ : NNReal × NNReal → ℝ, (∀ a b, φ (a * b) = φ a * φ b) → φ (1, 0) = 0 ∨ φ (1, 0) = 1) ∧
      ¬ ∃ φ : NNReal × NNReal → ℝ, (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
        φ (1, 1) = 1 ∧ ∀ z, φ (z.2, z.1) = φ z := by
  have h1 : ∀ φ : NNReal × NNReal → ℝ, (∀ a b, φ (a + b) = φ a + φ b) → φ (1, 1) = 1 →
      (∀ z, φ (z.2, z.1) = φ z) → φ (1, 0) = 1 / 2 ∧ φ (0, 1) = 1 / 2 := by
    intro φ hadd hone hswap
    have e := hadd (1, 0) (0, 1)
    have e2 := hswap (1, 0)
    simp only [Prod.mk_add_mk, add_zero, zero_add, hone] at e
    dsimp only at e2
    constructor <;> linarith
  have h2 : ∀ φ : NNReal × NNReal → ℝ, (∀ a b, φ (a * b) = φ a * φ b) →
      φ (1, 0) = 0 ∨ φ (1, 0) = 1 := by
    intro φ hmul
    have e := hmul (1, 0) (1, 0)
    simp only [Prod.mk_mul_mk, mul_one, mul_zero] at e
    have : φ (1, 0) * (φ (1, 0) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  refine ⟨h1, h2, ?_⟩
  rintro ⟨φ, hadd, hmul, hone, hswap⟩
  have := (h1 φ hadd hone hswap).1
  rcases h2 φ hmul with h | h <;> rw [h] at this <;> norm_num at this

/-! ## ATG.13.D01: the consequences stated with the definition of the candidate weight -/

section Width

variable {Ω X : Type*}

/-- The width `b_S` of the finite set `S` of sites in the direction `ω`, for the readings `ℓ`: the
largest reading minus the least. -/
def dirWidth (ℓ : Ω → X → ℝ) (S : Finset X) (hS : S.Nonempty) (ω : Ω) : ℝ :=
  S.sup' hS (ℓ ω) - S.inf' hS (ℓ ω)

/-- A function of the directions is bounded. -/
def BoundedFn (f : Ω → ℝ) : Prop := ∃ C : ℝ, ∀ ω, |f ω| ≤ C

/-- ATG.13.D01: for readings that are bounded in the direction the width of a finite set is a bounded
function of the direction. -/
theorem dirWidth_bounded (ℓ : Ω → X → ℝ) (hb : ∀ x, BoundedFn fun ω => ℓ ω x) (S : Finset X)
    (hS : S.Nonempty) : BoundedFn (dirWidth ℓ S hS) := by
  choose C hC using hb
  refine ⟨2 * ∑ x ∈ S, |C x|, fun ω => ?_⟩
  have hx : ∀ x ∈ S, |ℓ ω x| ≤ ∑ y ∈ S, |C y| := fun x hx =>
    ((hC x ω).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun y => |C y|) (fun y _ => abs_nonneg _) hx)
  have h1 : S.sup' hS (ℓ ω) ≤ ∑ y ∈ S, |C y| :=
    Finset.sup'_le hS _ fun x hx' => (le_abs_self _).trans (hx x hx')
  have h2 : -(∑ y ∈ S, |C y|) ≤ S.inf' hS (ℓ ω) :=
    Finset.le_inf' hS _ fun x hx' => (neg_le_neg (hx x hx')).trans (neg_abs_le _)
  have h3 : S.inf' hS (ℓ ω) ≤ S.sup' hS (ℓ ω) := by
    obtain ⟨x, hx0⟩ := hS
    exact (Finset.inf'_le _ hx0).trans (Finset.le_sup' _ hx0)
  unfold dirWidth
  rw [abs_le]
  constructor <;> linarith

/-- ATG.13.D01, `b_{RS}(Rω) = b_S(ω)`: if the action carries the readings along, the width of the moved
set in the moved direction is the width of the set. -/
theorem dirWidth_image [DecidableEq X] (ℓ : Ω → X → ℝ) (R : X → X) (ρ : Ω → Ω)
    (h : ∀ ω x, ℓ (ρ ω) (R x) = ℓ ω x) (S : Finset X) (hS : S.Nonempty) (ω : Ω) :
    dirWidth ℓ (S.image R) (hS.image R) (ρ ω) = dirWidth ℓ S hS ω := by
  unfold dirWidth
  rw [Finset.sup'_image, Finset.inf'_image]
  have e : ℓ (ρ ω) ∘ R = ℓ ω := funext fun x => h ω x
  simp only [e]

/-- ATG.13.D01: the weight `W_c(S) = c M(b_S)`, for a mean `M` on the bounded functions of the
directions that keeps the order, vanishes on zero and is unchanged by the action, satisfies
`W_c(RS) = W_c(S)`; a single site has the weight zero; the weight does not decrease under
inclusion. -/
theorem candidate_weight_consequences [DecidableEq X] (ℓ : Ω → X → ℝ)
    (hb : ∀ x, BoundedFn fun ω => ℓ ω x) (M : (Ω → ℝ) → ℝ)
    (hmono : ∀ f g, BoundedFn f → BoundedFn g → (∀ ω, f ω ≤ g ω) → M f ≤ M g) (hzero : M 0 = 0)
    (R : X → X) (ρ : Ω → Ω) (hinv : ∀ f, BoundedFn f → M (fun ω => f (ρ ω)) = M f)
    (h : ∀ ω x, ℓ (ρ ω) (R x) = ℓ ω x) (c : ℝ) (hc : 0 < c) :
    (∀ (S : Finset X) (hS : S.Nonempty),
        c * M (dirWidth ℓ (S.image R) (hS.image R)) = c * M (dirWidth ℓ S hS)) ∧
      (∀ x : X, c * M (dirWidth ℓ {x} (Finset.singleton_nonempty x)) = 0) ∧
      ∀ (S T : Finset X) (hS : S.Nonempty) (hST : S ⊆ T),
        c * M (dirWidth ℓ S hS) ≤ c * M (dirWidth ℓ T (hS.mono hST)) := by
  refine ⟨fun S hS => ?_, fun x => ?_, fun S T hS hST => ?_⟩
  · rw [← hinv _ (dirWidth_bounded ℓ hb _ _)]
    congr 2
    funext ω
    exact dirWidth_image ℓ R ρ h S hS ω
  · have e : dirWidth ℓ {x} (Finset.singleton_nonempty x) = 0 := by
      funext ω
      simp [dirWidth]
    rw [e, hzero, mul_zero]
  · refine mul_le_mul_of_nonneg_left
      (hmono _ _ (dirWidth_bounded ℓ hb _ _) (dirWidth_bounded ℓ hb _ _) fun ω => ?_) hc.le
    unfold dirWidth
    have h1 : S.sup' hS (ℓ ω) ≤ T.sup' (hS.mono hST) (ℓ ω) := Finset.sup'_mono _ hST hS
    have h2 : T.inf' (hS.mono hST) (ℓ ω) ≤ S.inf' hS (ℓ ω) := Finset.inf'_mono _ hST hS
    linarith

end Width

/-! ## ATG.03.T03 (1): the case of equality -/

/-- ATG.03.T03 (1), the case of equality: at `u = D` the level function vanishes exactly at the two
ends `v = D` and `v = -D` of the range. -/
theorem level_at_D_eq_zero_iff (D v : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D) :
    levelFn D D v = 0 ↔ v = D ∨ v = -D := by
  have hDD : D + D ≠ 0 := by linarith
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : -D < v := lt_of_le_of_ne hv1 (Ne.symm hcon.2)
    have h2 : v < D := lt_of_le_of_ne hv2 hcon.1
    exact (level_at_D_neg D v hD h1 h2).ne h
  · rintro (rfl | rfl)
    · unfold levelFn
      rw [div_self hDD, sub_self, zero_div, show 2 * v / (v + v) = 1 by field_simp; ring,
        Real.rpow_one, Real.rpow_zero]
      ring
    · unfold levelFn
      rw [show D + -D = 0 by ring, zero_div, show (D - -D) / (D + D) = 1 by field_simp; ring,
        show 2 * D / (D + D) = 1 by field_simp; ring, Real.rpow_one, Real.rpow_zero]
      ring

/-! ## ATG.12.T05: shared labels satisfy the hypotheses -/

section SharedLabels

open Classical in
/-- The coefficients of the shared label `D_I(d) = ∑_{j ≤ d} ⊗_{x ∈ I} e_j` of `d` values on the sites
`I`: the coefficient at the word `x` is the number of `j` with `x i = j` at every site. -/
noncomputable def sharedLabel (I : Type*) (d : ℕ) (x : I → Fin d) : ℤ :=
  ∑ j : Fin d, if ∀ i, x i = j then 1 else 0

open Classical in
/-- On at least one site the coefficient is one on the words with one value at all sites and zero on
the others. -/
theorem sharedLabel_eq (I : Type*) [Nonempty I] (d : ℕ) (x : I → Fin d) :
    sharedLabel I d x = if ∀ i j, x i = x j then 1 else 0 := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  unfold sharedLabel
  rw [Finset.sum_eq_single (x i0)]
  · refine if_congr ⟨fun h i j => (h i).trans (h j).symm, fun h i => h i i0⟩ rfl rfl
  · intro j _ hj
    exact if_neg fun h => hj (h i0).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- ATG.12.T05, the first property of shared labels used after the theorem,
`D_S(d) ⊗ D_S(e) ≅ D_S(de)`: the coefficients of the product are those of the shared label of `de`
values, the pair of values at a site being read as one value. -/
theorem sharedLabel_product (I : Type*) [Nonempty I] (d e : ℕ) (x : I → Fin d) (y : I → Fin e) :
    sharedLabel I d x * sharedLabel I e y = sharedLabel I (d * e) fun i => finProdFinEquiv (x i, y i) := by
  rw [sharedLabel_eq, sharedLabel_eq, sharedLabel_eq]
  have h : (∀ i j, finProdFinEquiv (x i, y i) = finProdFinEquiv (x j, y j)) ↔
      (∀ i j, x i = x j) ∧ ∀ i j, y i = y j := by
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, fun h i j => ⟨h.1 i j, h.2 i j⟩⟩
  by_cases h1 : ∀ i j, x i = x j
  · by_cases h2 : ∀ i j, y i = y j
    · rw [if_pos h1, if_pos h2, if_pos (h.mpr ⟨h1, h2⟩), mul_one]
    · rw [if_neg h2, if_neg fun hh => h2 (h.mp hh).2, mul_zero]
  · rw [if_neg h1, if_neg fun hh => h1 (h.mp hh).1, zero_mul]

open Classical in
/-- ATG.12.T05, the second property: a label projects onto a smaller alphabet. The restriction of
`D_S(e)` by the projection onto the first `d ≤ e` values at every site has the coefficients of
`D_S(d)`. -/
theorem sharedLabel_projection (I : Type*) [Nonempty I] {d e : ℕ} (h : d ≤ e) (x : I → Fin d) :
    sharedLabel I e (fun i => Fin.castLE h (x i)) = sharedLabel I d x := by
  rw [sharedLabel_eq, sharedLabel_eq]
  have h' : (∀ i j, Fin.castLE h (x i) = Fin.castLE h (x j)) ↔ ∀ i j, x i = x j := by
    simp only [Fin.castLE_inj]
  exact if_congr h' rfl rfl

end SharedLabels

/-! ## ATG.14.T03: the rule of the scale keeps the law of block sums -/

/-- ATG.14.T03, the full rule. Let `P₁` satisfy the law of block sums with the width `W` at every
argument, let `s` be the division of the arguments by `l` and `W (s x) = W x / l`. Then
`P_l (T; x) = l P₁ (T; s x)` satisfies the law of block sums with the width `W x`. -/
theorem block_sum_law_under_scale {𝒯 X ι : Type*} [Fintype ι] (P1 : 𝒯 → X → ℝ) (W : X → ℝ)
    (blockSum : (ι → 𝒯) → 𝒯) (T : ι → 𝒯) (l : ℝ) (hl : l ≠ 0) (s : X → X)
    (hW : ∀ x, W (s x) = W x / l)
    (hlaw : ∀ y, P1 (blockSum T) y = soft (W y) fun j => P1 (T j) y) (x : X) :
    l * P1 (blockSum T) (s x) = soft (W x) fun j => l * P1 (T j) (s x) := by
  rw [hlaw, hW, soft_scale _ _ hl]

/-! ## ATG.03.C05: the production of entropy -/

section Production

open AbstractPhysics.ClassicalPhysics.StatisticalMechanics

/-- ATG.03.C05 (2), the step from vanishing production to the Gibbs weights: with positive rates and
detailed balance the production of entropy of a distribution vanishes exactly at the Gibbs weights. -/
theorem zero_production_iff_gibbs {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) :
    ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0
      ↔ ∀ i, p i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j) := by
  rw [entropy_production_eq_zero_iff W E p β hW hp hdb]
  have hZ : 0 < ∑ j, Real.exp (-β * E j) := by
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hsum
    exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hWr : ∀ i j, W i j = W j i * Real.exp (β * (E j - E i)) := fun i j => by
    rw [← hdb i j, Real.exp_sub, Real.exp_log (hW i j), Real.exp_log (hW j i)]
    field_simp [(hW j i).ne']
  constructor
  · intro hc i
    have hr : ∀ j, Real.exp (-β * E j) = p j * (Real.exp (-β * E i) / p i) := fun j => by
      have h1 := gibbs_ratio W E p β hW hp hdb hc j i
      have h2 : p j = p i * Real.exp (β * (E i - E j)) := by
        rw [← h1, Real.exp_sub, Real.exp_log (hp j), Real.exp_log (hp i)]
        field_simp [(hp i).ne']
      rw [h2, mul_comm (p i), mul_assoc, mul_div_cancel₀ _ (hp i).ne', ← Real.exp_add]
      congr 1; ring
    have hs : ∑ j, Real.exp (-β * E j) = Real.exp (-β * E i) / p i := by
      rw [Finset.sum_congr rfl fun j _ => hr j, ← Finset.sum_mul, hsum, one_mul]
    rw [hs, div_div_cancel₀ (Real.exp_pos _).ne']
  · intro hg i j
    have e : β * (E j - E i) + -β * E j = -β * E i := by ring
    rw [hg i, hg j, hWr i j, mul_assoc, mul_div_assoc', ← Real.exp_add, mul_div_assoc', e,
      mul_div_assoc]

/-- ATG.03.C05 (2), the identification of the sum: for a distribution that follows the equation of the
rates, the sum whose sign is the production of entropy is the rate of the entropy `-∑ p log p` minus
`β` times the rate of the heat `∑ E p`. -/
theorem production_is_entropy_rate_minus_heat {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E : ι → ℝ)
    (β : ℝ) (p : ℝ → ι → ℝ) (t : ℝ) (hp : ∀ i, 0 < p t i)
    (hrate : ∀ i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t) :
    HasDerivAt (fun s => (-∑ i, p s i * Real.log (p s i)) - β * ∑ i, E i * p s i)
      (∑ i, ∑ j, (W i j * p t j - W j i * p t i) * (-Real.log (p t i) - β * E i)) t := by
  set r : ι → ℝ := fun i => ∑ j, (W i j * p t j - W j i * p t i) with hr
  have hr0 : ∑ i, r i = 0 := by
    simp only [hr, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
  have h1 : ∀ i, HasDerivAt (fun s => p s i * Real.log (p s i))
      (r i * Real.log (p t i) + p t i * (r i / p t i)) t := fun i =>
    (hrate i).mul ((hrate i).log (hp i).ne')
  have h2 : HasDerivAt (fun s => ∑ i, p s i * Real.log (p s i))
      (∑ i, (r i * Real.log (p t i) + p t i * (r i / p t i))) t :=
    HasDerivAt.fun_sum fun i _ => h1 i
  have h3 : HasDerivAt (fun s => ∑ i, E i * p s i) (∑ i, E i * r i) t :=
    HasDerivAt.fun_sum fun i _ => (hrate i).const_mul (E i)
  have h4 := h2.neg.sub (h3.const_mul β)
  convert h4 using 1
  have h5 : ∀ i, r i * Real.log (p t i) + p t i * (r i / p t i) = r i * Real.log (p t i) + r i :=
    fun i => by rw [mul_div_cancel₀ _ (hp i).ne']
  simp only [h5, Finset.sum_add_distrib, hr0, add_zero, ← Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Production

/-! ## ATG.04.C08: every charge is a rational multiple of one -/

/-- ATG.04.C08 (2): along a chain of comparisons, `a j` copies of one kind against `b j` copies of the
next with `a j q_j = b j q_{j+1}` and non-zero integers `a j`, `b j`, the last charge is a rational
multiple of the first, and the multiple is not zero. -/
theorem charge_rational_along_chain (N : ℕ) (q : ℕ → ℝ) (a b : ℕ → ℤ)
    (ha : ∀ j < N, a j ≠ 0) (hb : ∀ j < N, b j ≠ 0)
    (h : ∀ j < N, (a j : ℝ) * q j = b j * q (j + 1)) :
    ∃ r : ℚ, r ≠ 0 ∧ q N = r * q 0 := by
  induction N with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ N ih =>
    obtain ⟨r, hr, hq⟩ := ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
      (fun j hj => h j (by omega))
    have hbN : (b N : ℝ) ≠ 0 := by exact_mod_cast hb N (by omega)
    refine ⟨a N / b N * r, mul_ne_zero (div_ne_zero (by exact_mod_cast ha N (by omega))
      (by exact_mod_cast hb N (by omega))) hr, ?_⟩
    have h1 := h N (by omega)
    push_cast
    rw [mul_assoc, ← hq, div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hbN]

/-! ## ATG.05.T05, ATG.05.C01: the projection onto a label -/

section Projection

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The quantity `a` has the label `n` under the turnings `α`: `α z a = zⁿ a` for every `z` of the
circle. -/
def HasLabel (α : Circle → A →L[ℂ] A) (n : ℤ) (a : A) : Prop :=
  ∀ z : Circle, α z a = ((z ^ n : Circle) : ℂ) • a

/-- The mean of `α z a` over all turnings `z`, weighted with `z⁻ⁿ`; the circle is run through by the
angle. -/
noncomputable def labelPart (α : Circle → A →L[ℂ] A) (n : ℤ) (a : A) : A :=
  (2 * Real.pi)⁻¹ •
    ∫ θ in (0 : ℝ)..2 * Real.pi, (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a

/-- The function of the angle whose mean is `labelPart` is continuous, when `z ↦ α z a` is. -/
theorem labelPart_integrand_continuous (α : Circle → A →L[ℂ] A)
    (hcont : ∀ a, Continuous fun z => α z a) (n : ℤ) (a : A) :
    Continuous fun θ : ℝ => (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a :=
  (continuous_subtypeVal.comp (Circle.exp.continuous.zpow (-n))).smul
    ((hcont a).comp Circle.exp.continuous)

variable [CompleteSpace A]

/-- ATG.05.T05, the projection of the proof: the weighted mean over all turnings has the label `n`. The
turnings compose, `α (z w) = α z ∘ α w`, and `z ↦ α z a` is continuous for every `a`. -/
theorem labelPart_hasLabel (α : Circle → A →L[ℂ] A) (hmul : ∀ z w a, α (z * w) a = α z (α w a))
    (hcont : ∀ a, Continuous fun z => α z a) (n : ℤ) (a : A) : HasLabel α n (labelPart α n a) := by
  intro w
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  set F : ℝ → A := fun θ => (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a with hF
  have hFc : Continuous F := labelPart_integrand_continuous α hcont n a
  have hper : Function.Periodic F (2 * Real.pi) := fun θ => by
    simp only [hF, Circle.exp_add_two_pi]
  have hshift : ∀ θ, α (Circle.exp φ) (F θ) = (((Circle.exp φ) ^ n : Circle) : ℂ) • F (θ + φ) := by
    intro θ
    simp only [hF]
    rw [map_smul, ← hmul, smul_smul, ← Circle.coe_mul, add_comm θ φ, Circle.exp_add, mul_zpow,
      ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  unfold labelPart
  rw [ContinuousLinearMap.map_smul_of_tower,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hFc.intervalIntegrable _ _)]
  simp only [hshift]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right (f := F),
    zero_add, add_comm (2 * Real.pi) φ, hper.intervalIntegral_add_eq φ 0, zero_add, smul_comm]

/-- ATG.05.T05, the projection of the proof: the weighted mean fixes every quantity of the label
`n`. -/
theorem labelPart_of_hasLabel (α : Circle → A →L[ℂ] A) (n : ℤ) (a : A) (ha : HasLabel α n a) :
    labelPart α n a = a := by
  unfold labelPart
  have h : ∀ θ : ℝ, (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a = a := fun θ => by
    rw [ha, smul_smul, ← Circle.coe_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_smul]
  simp only [h]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

omit [CompleteSpace A] in
/-- The weighted mean of a difference is the difference of the weighted means. -/
theorem labelPart_sub (α : Circle → A →L[ℂ] A) (hcont : ∀ a, Continuous fun z => α z a) (n : ℤ)
    (a b : A) : labelPart α n (a - b) = labelPart α n a - labelPart α n b := by
  unfold labelPart
  rw [← smul_sub, ← intervalIntegral.integral_sub
    ((labelPart_integrand_continuous α hcont n a).intervalIntegrable _ _)
    ((labelPart_integrand_continuous α hcont n b).intervalIntegrable _ _)]
  simp only [map_sub, smul_sub]

omit [CompleteSpace A] in
/-- ATG.05.T05, the projection of the proof: if no turning increases the norm, as for the
automorphisms of a C*-algebra, the weighted mean does not increase the norm; it is continuous. -/
theorem labelPart_norm_le (α : Circle → A →L[ℂ] A) (hnorm : ∀ z a, ‖α z a‖ ≤ ‖a‖) (n : ℤ) (a : A) :
    ‖labelPart α n a‖ ≤ ‖a‖ := by
  unfold labelPart
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (C := ‖a‖) (f := fun θ : ℝ => (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a)
    fun θ _ => by
      rw [norm_smul, Circle.norm_coe, one_mul]; exact hnorm _ _
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpi.le]
  rw [sub_zero, abs_of_pos hpi] at h
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (‖a‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpi.le)
    _ = ‖a‖ := by field_simp

/-- ATG.05.T05, the projection of the proof: the weighted mean of a local quantity is local. A closed
subspace that every turning maps into itself, such as the quantities of a finite region, contains the
weighted mean of each of its elements. -/
theorem labelPart_mem (α : Circle → A →L[ℂ] A) (hcont : ∀ a, Continuous fun z => α z a)
    (K : Submodule ℂ A) (hK : IsClosed (K : Set A)) (hinv : ∀ z, ∀ x ∈ K, α z x ∈ K) (n : ℤ) (a : A)
    (ha : a ∈ K) : labelPart α n a ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  set F : ℝ → K := fun θ =>
    ⟨(((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a, K.smul_mem _ (hinv _ a ha)⟩ with hF
  have hFc : Continuous F := (labelPart_integrand_continuous α hcont n a).subtype_mk _
  have h := ContinuousLinearMap.intervalIntegral_comp_comm (a := (0 : ℝ)) (b := 2 * Real.pi)
    (μ := MeasureTheory.volume) K.subtypeL (hFc.intervalIntegrable _ _)
  unfold labelPart
  have h2 : (fun θ : ℝ => (((Circle.exp θ) ^ (-n) : Circle) : ℂ) • α (Circle.exp θ) a)
      = fun θ => K.subtypeL (F θ) := rfl
  rw [h2, h]
  exact K.smul_of_tower_mem _ (Submodule.coe_mem _)

/-- ATG.05.T05 and ATG.05.C01, the step from local quantities to all: every quantity of the label `n`
that is a limit of local quantities is a limit of local quantities of the label `n`. The local
quantities `Loc` are a union of closed subspaces that the turnings map into themselves. -/
theorem label_limit_of_local (α : Circle → A →L[ℂ] A) (hmul : ∀ z w a, α (z * w) a = α z (α w a))
    (hcont : ∀ a, Continuous fun z => α z a) (hnorm : ∀ z a, ‖α z a‖ ≤ ‖a‖) (Loc : Set A)
    (hLoc : ∀ a ∈ Loc, ∃ K : Submodule ℂ A, IsClosed (K : Set A) ∧ a ∈ K ∧ (K : Set A) ⊆ Loc ∧
      ∀ z, ∀ x ∈ K, α z x ∈ K)
    (n : ℤ) (b : A) (hb : HasLabel α n b) (hbL : b ∈ closure Loc) :
    ∃ u : ℕ → A, (∀ k, u k ∈ Loc ∧ HasLabel α n (u k)) ∧ Tendsto u atTop (𝓝 b) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hbL
  refine ⟨fun k => labelPart α n (x k), fun k => ⟨?_, labelPart_hasLabel α hmul hcont n _⟩, ?_⟩
  · obtain ⟨K, hK, hxK, hKL, hinv⟩ := hLoc (x k) (hx k)
    exact hKL (labelPart_mem α hcont K hK hinv n _ hxK)
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
    have h1 : labelPart α n (x k) - b = labelPart α n (x k - b) := by
      rw [labelPart_sub α hcont, labelPart_of_hasLabel α n b hb]
    rw [h1]
    exact labelPart_norm_le α hnorm n _

/-- ATG.05.T05, first sentence of the proof: a coherent label has a local quantity that shows it. If
the continuous mean `ω` does not vanish on a quantity of the label `n`, it does not vanish on a local
quantity of the label `n`. -/
theorem coherent_label_has_local (α : Circle → A →L[ℂ] A) (hmul : ∀ z w a, α (z * w) a = α z (α w a))
    (hcont : ∀ a, Continuous fun z => α z a) (hnorm : ∀ z a, ‖α z a‖ ≤ ‖a‖) (Loc : Set A)
    (hLoc : ∀ a ∈ Loc, ∃ K : Submodule ℂ A, IsClosed (K : Set A) ∧ a ∈ K ∧ (K : Set A) ⊆ Loc ∧
      ∀ z, ∀ x ∈ K, α z x ∈ K)
    (ω : A →L[ℂ] ℂ) (n : ℤ) (b : A) (hb : HasLabel α n b) (hbL : b ∈ closure Loc) (hω : ω b ≠ 0) :
    ∃ a ∈ Loc, HasLabel α n a ∧ ω a ≠ 0 := by
  obtain ⟨u, hu, hlim⟩ := label_limit_of_local α hmul hcont hnorm Loc hLoc n b hb hbL
  by_contra hcon
  push Not at hcon
  have h1 : Tendsto (fun k => ω (u k)) atTop (𝓝 (ω b)) := (ω.continuous.tendsto b).comp hlim
  have h2 : (fun k => ω (u k)) = fun _ => 0 := funext fun k => hcon _ (hu k).1 (hu k).2
  rw [h2] at h1
  exact hω (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- ATG.05.C01, last sentence of the proof: if the mean of every local quantity of the label `n`
vanishes, the mean of every quantity of the label `n` that is a limit of local ones vanishes. -/
theorem label_mean_zero_of_local (α : Circle → A →L[ℂ] A)
    (hmul : ∀ z w a, α (z * w) a = α z (α w a))
    (hcont : ∀ a, Continuous fun z => α z a) (hnorm : ∀ z a, ‖α z a‖ ≤ ‖a‖) (Loc : Set A)
    (hLoc : ∀ a ∈ Loc, ∃ K : Submodule ℂ A, IsClosed (K : Set A) ∧ a ∈ K ∧ (K : Set A) ⊆ Loc ∧
      ∀ z, ∀ x ∈ K, α z x ∈ K)
    (ω : A →L[ℂ] ℂ) (n : ℤ) (hloc : ∀ a ∈ Loc, HasLabel α n a → ω a = 0) (b : A)
    (hb : HasLabel α n b) (hbL : b ∈ closure Loc) : ω b = 0 := by
  by_contra h
  obtain ⟨a, haL, han, ha⟩ := coherent_label_has_local α hmul hcont hnorm Loc hLoc ω n b hb hbL h
  exact ha (hloc a haL han)

end Projection

/-- ATG.05.T01 (1), the passage to limits: if the finite sums of quantities with a label are dense,
and the mean and the turning by `z` are continuous, this turning (a continuous linear map that
multiplies every quantity of the label `n` by `zⁿ`) leaves the mean of every quantity
unchanged exactly when `zⁿ = 1` for every coherent label `n`. -/
theorem residual_phases_iff_of_dense {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (L : ℤ → Submodule ℂ A) (hL : Dense ((⨆ n, L n : Submodule ℂ A) : Set A)) (z : ℂˣ)
    (αz : A →L[ℂ] A) (hα : ∀ n, ∀ a ∈ L n, αz a = ((z ^ n : ℂˣ) : ℂ) • a) (ω : A →L[ℂ] ℂ) :
    (∀ a, ω (αz a) = ω a) ↔ ∀ n, (∃ a ∈ L n, ω a ≠ 0) → z ^ n = 1 := by
  constructor
  · rintro h n ⟨a, ha, h0⟩
    have h1 := h a
    rw [hα n a ha, map_smul, smul_eq_mul] at h1
    have h2 : ((z ^ n : ℂˣ) : ℂ) = 1 := mul_right_cancel₀ h0 (by rw [h1, one_mul])
    exact Units.ext (by simpa using h2)
  · intro h
    have hon : Set.EqOn (fun a => ω (αz a)) (fun a => ω a) ((⨆ n, L n : Submodule ℂ A) : Set A) := by
      intro a ha
      induction ha using Submodule.iSup_induction' with
      | mem n x hx =>
        simp only
        rw [hα n x hx, map_smul, smul_eq_mul]
        by_cases h0 : ω x = 0
        · rw [h0, mul_zero]
        · rw [h n ⟨x, hx, h0⟩]; simp
      | zero => simp
      | add x y _ _ hx hy =>
        simp only at hx hy ⊢
        rw [map_add, map_add, hx, hy, map_add]
    have := Continuous.ext_on hL (ω.continuous.comp αz.continuous) ω.continuous hon
    exact fun a => congrFun this a

/-- ATG.05.T05, the adjoint: if every turning commutes with the adjoint, the adjoint of a quantity of
the label `n` has the label `-n`. -/
theorem star_hasLabel {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [StarAddMonoid A]
    [StarModule ℂ A] (α : Circle → A →L[ℂ] A) (hstar : ∀ z a, α z (star a) = star (α z a)) (n : ℤ)
    (a : A) (ha : HasLabel α n a) : HasLabel α (-n) (star a) := by
  intro z
  rw [hstar, ha, star_smul]
  congr 1
  rw [_root_.zpow_neg, Circle.coe_inv_eq_conj]
  rfl

/-- ATG.05.T05, second sentence: every label coherent in a second state, with the common label `g₂`,
is coherent in a first, with the common label `g₁`, exactly when `g₁` divides `g₂`. -/
theorem coherent_in_first_iff_dvd (g1 g2 : ℕ) :
    (∀ n : ℤ, (g2 : ℤ) ∣ n → (g1 : ℤ) ∣ n) ↔ g1 ∣ g2 := by
  constructor
  · intro h; exact Int.natCast_dvd_natCast.mp (h g2 dvd_rfl)
  · intro h n hn; exact (Int.natCast_dvd_natCast.mpr h).trans hn

/-! ## ATG.08.T02: the sublattice has the index two -/

section IndexTwo

open ArithmeticTensor.LightLabels

/-- ATG.08.T02: the triples of labels that occur in one of the two senses generate a sublattice of the
index two of all triples of integers. -/
theorem occurring_triples_index_two :
    (AddSubgroup.closure {v : ℤ × ℤ × ℤ | OccursPlus v.1 v.2.1 v.2.2 ∨ OccursMinus v.1 v.2.1 v.2.2}).index
      = 2 := by
  set φ : ℤ × ℤ × ℤ →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp
      ((AddMonoidHom.fst ℤ (ℤ × ℤ)) + (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))
        + (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) with hφ
  have hφv : ∀ v : ℤ × ℤ × ℤ, φ v = ((v.1 + v.2.1 + v.2.2 : ℤ) : ZMod 2) := fun v => rfl
  have hker : ∀ v : ℤ × ℤ × ℤ, v ∈ φ.ker ↔ (v.1 + v.2.1 + v.2.2) % 2 = 0 := fun v => by
    rw [AddMonoidHom.mem_ker, hφv, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_iff_emod_eq_zero
  have hcl : AddSubgroup.closure
      {v : ℤ × ℤ × ℤ | OccursPlus v.1 v.2.1 v.2.2 ∨ OccursMinus v.1 v.2.1 v.2.2} = φ.ker := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro v hv
      exact (hker v).mpr ((triples_iff _ _ _).mp hv).2.1
    · rintro ⟨n, a, b⟩ hv
      obtain ⟨h1, h2, h3, h4, x, y, u, w, hn, ha, hb⟩ := lattice_index_two ((hker _).mp hv)
      dsimp only at hn ha hb
      have e : ((n, a, b) : ℤ × ℤ × ℤ) = x • (2, 0, 0) + y • (3, 1, 0) + u • (2, 1, 1) + w • (2, 1, -1) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
      rw [e]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine AddSubgroup.zsmul_mem _ ?_ _ <;>
        apply AddSubgroup.subset_closure
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inl h3
      · exact Or.inr h4
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨((c.val : ℤ), 0, 0), ?_⟩
    rw [hφv]; simp
  rw [hcl, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_zmod]

end IndexTwo

/-! ## ATG.08.C02: the bound from the parts and the case of equality -/

/-- ATG.08.C02 (2): a body is a sum of parts with the labels `n k ≥ 2` and the amounts `N k ≥ 0` at the
size `R = √(K / E)`, where the reading `(R E + K / R) / 2` of the turn is the sum of the labels times
the amounts. Then `E K ≥ 4 N²` for the total amount `N`, with equality exactly when every part that is
present has `n = 2`. -/
theorem least_size_of_parts {ι : Type*} [Fintype ι] {E K : ℝ} (hE : 0 < E) (hK : 0 < K) (n N : ι → ℝ)
    (hn : ∀ k, 2 ≤ n k) (hN : ∀ k, 0 ≤ N k)
    (hread : (√(K / E) * E + K / √(K / E)) / 2 = ∑ k, n k * N k) :
    4 * (∑ k, N k) ^ 2 ≤ E * K ∧ (E * K = 4 * (∑ k, N k) ^ 2 ↔ ∀ k, N k ≠ 0 → n k = 2) := by
  have hq : 0 < √(K / E) := Real.sqrt_pos.mpr (by positivity)
  have h2 : √(K / E) ^ 2 = K / E := Real.sq_sqrt (by positivity)
  have h3 : K / √(K / E) = √(K / E) * E := by
    rw [div_eq_iff hq.ne']
    have : K = K / E * E := by field_simp
    nlinarith
  rw [h3] at hread
  have hEK : E * K = (∑ k, n k * N k) ^ 2 := by
    rw [← hread, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero), mul_pow, h2]
    field_simp
  have hd : ∑ k, n k * N k - 2 * ∑ k, N k = ∑ k, (n k - 2) * N k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k ∈ Finset.univ, 0 ≤ (n k - 2) * N k := fun k _ =>
    mul_nonneg (by linarith [hn k]) (hN k)
  have hd0 : 0 ≤ ∑ k, (n k - 2) * N k := Finset.sum_nonneg hterm
  have hNs : 0 ≤ ∑ k, N k := Finset.sum_nonneg fun k _ => hN k
  refine ⟨by rw [hEK]; nlinarith, ?_⟩
  rw [hEK]
  constructor
  · intro heq k hk
    have hz : ∑ k, (n k - 2) * N k = 0 := by nlinarith
    have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hz k (Finset.mem_univ k)
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hk
  · intro hall
    have hz : ∑ k, (n k - 2) * N k = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hk : N k = 0
      · rw [hk, mul_zero]
      · rw [hall k hk, sub_self, zero_mul]
    have : ∑ k, n k * N k = 2 * ∑ k, N k := by linarith
    rw [this]; ring

/-! ## ATG.09.C01: connected and open links give a positive matrix -/

section OpenLinks

variable {ι : Type*} [Fintype ι]

/-- ATG.09.C01, the form of the energy of the links: for a symmetric matrix `K` the quadratic form is the
sum of the row sums times the squares and of the squares of the differences along the links. -/
theorem links_quadratic_form (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (v : ι → ℝ) :
    v ⬝ᵥ K *ᵥ v = ∑ i, (∑ j, K i j) * v i ^ 2 + ∑ i, ∑ j, (-K i j) * (v i - v j) ^ 2 / 2 := by
  have hsym : ∀ i j, K j i = K i j := fun i j => by
    have := congrFun (congrFun hK i) j; simpa using this
  have e1 : v ⬝ᵥ K *ᵥ v = ∑ i, ∑ j, K i j * v i * v j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, K i j * v j ^ 2 = ∑ i, ∑ j, K i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  have e3 : ∀ i j, (-K i j) * (v i - v j) ^ 2 / 2
      = K i j * v i * v j - K i j * v i ^ 2 / 2 - K i j * v j ^ 2 / 2 := fun i j => by ring
  simp only [e3, Finset.sum_sub_distrib, ← Finset.sum_div, e2, Finset.sum_mul, e1]
  ring

/-- ATG.09.C01 (2): the matrix of a set of links that is connected and open is positive. `K` is
symmetric with no positive entry off the diagonal; the sum of a row is the weight of the links that
lead out of the set at that point, which is nowhere negative and positive at some point; any two points
are joined by a chain of links. -/
theorem open_connected_links_positive (K : Matrix ι ι ℝ) (hK : Kᵀ = K)
    (hoff : ∀ i j, i ≠ j → K i j ≤ 0) (hout : ∀ i, 0 ≤ ∑ j, K i j) (hopen : ∃ i, 0 < ∑ j, K i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => K j i < 0) i j) :
    ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ K *ᵥ v := by
  intro v hv
  have hform := links_quadratic_form K hK v
  have hA : ∀ i ∈ Finset.univ, 0 ≤ (∑ j, K i j) * v i ^ 2 := fun i _ =>
    mul_nonneg (hout i) (sq_nonneg _)
  have hBij : ∀ i, ∀ j ∈ Finset.univ, 0 ≤ (-K i j) * (v i - v j) ^ 2 / 2 := fun i j _ => by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · exact div_nonneg (mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (sq_nonneg _)) (by norm_num)
  have hB : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (-K i j) * (v i - v j) ^ 2 / 2 := fun i _ =>
    Finset.sum_nonneg (hBij i)
  have hnn : 0 ≤ v ⬝ᵥ K *ᵥ v := by
    rw [hform]; exact add_nonneg (Finset.sum_nonneg hA) (Finset.sum_nonneg hB)
  refine lt_of_le_of_ne hnn fun h0 => hv ?_
  rw [hform] at h0
  have hA0 : ∑ i, (∑ j, K i j) * v i ^ 2 = 0 := by
    linarith [Finset.sum_nonneg hA, Finset.sum_nonneg hB]
  have hB0 : ∑ i, ∑ j, (-K i j) * (v i - v j) ^ 2 / 2 = 0 := by
    linarith [Finset.sum_nonneg hA, Finset.sum_nonneg hB]
  have hlink : ∀ i j, K j i < 0 → v i = v j := fun i j hij => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hB).mp hB0 j (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hBij j)).mp h1 i (Finset.mem_univ i)
    have h3 : (v j - v i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (div_eq_zero_iff.mp h2 |>.resolve_right (by norm_num)) with h | h
      · linarith
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    linarith
  obtain ⟨i0, hi0⟩ := hopen
  have hv0 : v i0 = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hA).mp hA0 i0 (Finset.mem_univ i0)
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  funext i
  have hchain : ∀ j, Relation.ReflTransGen (fun i j => K j i < 0) i0 j → v j = 0 := by
    intro j hj
    induction hj with
    | refl => exact hv0
    | tail _ hbc ih => rw [← hlink _ _ hbc]; exact ih
  exact hchain i (hconn i0 i)

/-- ATG.09.C01 (3): on a connected closed set of links, where no link leads out and every row of `K`
has the sum zero, exactly the constant mode is without stiffness: `K v = 0` holds for the constant
functions and for no other. -/
theorem closed_links_kernel_constant (K : Matrix ι ι ℝ) (hK : Kᵀ = K)
    (hoff : ∀ i j, i ≠ j → K i j ≤ 0) (hclosed : ∀ i, ∑ j, K i j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => K j i < 0) i j) (v : ι → ℝ) :
    K *ᵥ v = 0 ↔ ∀ i j, v i = v j := by
  constructor
  · intro h0
    have hform := links_quadratic_form K hK v
    rw [h0, dotProduct_zero] at hform
    simp only [hclosed, zero_mul, Finset.sum_const_zero, zero_add] at hform
    have hBij : ∀ i, ∀ j ∈ Finset.univ, 0 ≤ (-K i j) * (v i - v j) ^ 2 / 2 := fun i j _ => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · exact div_nonneg (mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (sq_nonneg _)) (by norm_num)
    have hB : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (-K i j) * (v i - v j) ^ 2 / 2 := fun i _ =>
      Finset.sum_nonneg (hBij i)
    have hlink : ∀ i j, K j i < 0 → v i = v j := fun i j hij => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hB).mp hform.symm j (Finset.mem_univ j)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hBij j)).mp h1 i (Finset.mem_univ i)
      have h3 : (v j - v i) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (div_eq_zero_iff.mp h2 |>.resolve_right (by norm_num)) with h | h
        · linarith
        · exact h
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      linarith
    intro i j
    have hij := hconn i j
    induction hij with
    | refl => rfl
    | tail _ hbc ih => rw [ih]; exact hlink _ _ hbc
  · intro h
    funext i
    have e : ∀ j, K i j * v j = K i j * v i := fun j => by rw [h j i]
    simp only [mulVec, dotProduct, e, ← Finset.sum_mul, hclosed, zero_mul, Pi.zero_apply]

end OpenLinks

/-! ## ATG.10.T05: the example -/

/-- ATG.10.T05 (1), the example: a body with the labels `2` and `4` has composites of two parts with
exactly the labels `4`, `6`, `8`, and the differences of these generate `2ℤ`. -/
theorem composite_differences_example :
    {c : ℤ | ∃ a ∈ ({2, 4} : Set ℤ), ∃ b ∈ ({2, 4} : Set ℤ), c = a + b} = {4, 6, 8} ∧
    AddSubgroup.closure {c : ℤ | ∃ x ∈ ({4, 6, 8} : Set ℤ), ∃ y ∈ ({4, 6, 8} : Set ℤ), c = x - y}
      = AddSubgroup.zmultiples 2 := by
  constructor
  · ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, Or.inl rfl, 2, Or.inl rfl, by norm_num⟩
      · exact ⟨2, Or.inl rfl, 4, Or.inr rfl, by norm_num⟩
      · exact ⟨4, Or.inr rfl, 4, Or.inr rfl, by norm_num⟩
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro c ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨6, by simp, 4, by simp, by norm_num⟩

/-! ## ATG.02.X02: a finite list of dyadic numbers has a common denominator -/

/-- ATG.02.X02 (2): a finite list of numbers of `ℤ[1/2]` has a common denominator `2^m` and does not
generate `2^{-(m+1)}`; so the additive group of `ℤ[1/2]` is not finitely generated. -/
theorem dyadic_not_generated_by_finite (S : Finset ℚ)
    (hS : ∀ s ∈ S, ∃ k : ℕ, ∃ z : ℤ, (2 : ℚ) ^ k * s = z) :
    ∃ m : ℕ, (∀ s ∈ S, ∃ z : ℤ, (2 : ℚ) ^ m * s = z) ∧
      (1 / (2 : ℚ) ^ (m + 1)) ∉ AddSubgroup.closure (S : Set ℚ) := by
  classical
  have hm : ∃ m : ℕ, ∀ s ∈ S, ∃ z : ℤ, (2 : ℚ) ^ m * s = z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun s hs => by simp at hs⟩
    | insert a S _ ih =>
      obtain ⟨m, hm⟩ := ih fun s hs => hS s (Finset.mem_insert_of_mem hs)
      obtain ⟨k, z, hz⟩ := hS a (Finset.mem_insert_self a S)
      refine ⟨k + m, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨2 ^ m * z, by push_cast; rw [← hz]; ring⟩
      · obtain ⟨w, hw⟩ := hm s hs
        exact ⟨2 ^ k * w, by push_cast; rw [← hw]; ring⟩
  obtain ⟨m, hm⟩ := hm
  exact ⟨m, hm, dyadic_not_finitely_generated m (S : Set ℚ) fun s hs => hm s (Finset.mem_coe.mp hs)⟩

/-! ## ATG.02.T04: the least size is attained -/

/-- ATG.02.T04, first sentence: at a place with the valuation `v`, for coefficients that are not all
zero, the least size of a non-zero scalar `b` with every `a j / b` in the local ring is attained and is
the largest size of a coefficient. -/
theorem least_denominator_size {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {ι : Type*} [Finite ι] (a : ι → K) (ha : ∃ i, a i ≠ 0) :
    ∃ i, a i ≠ 0 ∧ (∀ j, v (a j) ≤ v (a i)) ∧ (∀ j, v (a j / a i) ≤ 1) ∧
      ∀ b : K, b ≠ 0 → (∀ j, v (a j / b) ≤ 1) → v (a i) ≤ v b := by
  obtain ⟨i1, hi1⟩ := ha
  have : Nonempty ι := ⟨i1⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
  have hpos : 0 < v (a i) := lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hi1)) (hi i1)
  have hne : a i ≠ 0 := (Valuation.ne_zero_iff v).mp hpos.ne'
  refine ⟨i, hne, hi, fun j => ?_, fun b hb h => ?_⟩
  · rw [map_div₀, div_le_one₀ hpos]; exact hi j
  · have h1 := h i
    rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hb))] at h1

/-! ## ATG.15.C02: a value that adds on products, on powers -/

/-- ATG.15.C02, first line of the proof: a value that adds on products takes on the `n`-th power `n`
times the value; this is used for `log₂ D` and for `𝒫`. -/
theorem additive_on_powers {M : Type*} [Monoid M] (P : M → ℝ) (hP : ∀ a b, P (a * b) = P a + P b)
    (Y : M) (n : ℕ) : P (Y ^ n) = n * P Y := by
  have h1 : P 1 = 0 := by
    have := hP 1 1
    rw [mul_one] at this
    linarith
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hP, ih]; push_cast; ring

/-! ## ATG.03.T01 (4): the return of a distribution -/

/-- ATG.03.T01 (4): if a distribution returns after `N` steps, the whole later sequence of
distributions repeats. -/
theorem distribution_returns {X : Type*} [MeasurableSpace X] (Φ : X → X) (hΦ : Measurable Φ)
    (μ : MeasureTheory.Measure X) (N : ℕ) (h : μ.map (Φ^[N]) = μ) (j : ℕ) :
    μ.map (Φ^[N + j]) = μ.map (Φ^[j]) := by
  rw [add_comm, Function.iterate_add, ← MeasureTheory.Measure.map_map (hΦ.iterate j) (hΦ.iterate N), h]

/-! ## ATG.04.T04, ATG.04.T05: the number of phases -/

/-- ATG.04.T04, the count for a label of either sign: the number of phases that act as the identity on
the label `n ≠ 0` is `|n|`. -/
theorem phases_acting_trivially_int (n : ℤ) (hn : n ≠ 0) :
    Nat.card {z : ℂˣ // z ^ n = 1} = n.natAbs := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  rw [← Complex.card_rootsOfUnity n.natAbs]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
  rw [mem_rootsOfUnity]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp
  · simp

/-- ATG.04.T05 (3): for finitely many labels, not all zero, the number of phases that act as the
identity on all of them is their greatest common divisor. -/
theorem phases_not_told_apart {ι : Type*} (s : Finset ι) (n : ι → ℤ) (h : ∃ i ∈ s, n i ≠ 0) :
    Nat.card {z : ℂˣ // ∀ i ∈ s, z ^ n i = 1} = (s.gcd n).natAbs := by
  have hg : s.gcd n ≠ 0 := by
    obtain ⟨i, hi, hni⟩ := h
    intro h0
    exact hni (Finset.gcd_eq_zero_iff.mp h0 i hi)
  rw [← phases_acting_trivially_int _ hg]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    ArithmeticTensor.Electromagnetism.trivial_on_all_iff s n z)

/-! ## ATG.04.T06 (4): the denominator of the quadratic form -/

/-- ATG.04.T06 (4): if the counts are integers at `m` periods, `K N = m t`, the denominator of
`tᵀ K⁻¹ t` in lowest terms divides `m`. -/
theorem denominator_of_form_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ)
    (hK : K.det ≠ 0) (t : ι → ℤ) (m : ℕ) (hm : 0 < m) (N : ι → ℤ) (hN : K *ᵥ N = (m : ℤ) • t) :
    (((fun i => (t i : ℚ)) ⬝ᵥ ((Int.castRingHom ℚ).mapMatrix K)⁻¹ *ᵥ fun i => (t i : ℚ)).den : ℤ) ∣ m := by
  set Kq : Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix K with hKq
  have hdet : IsUnit Kq.det := by
    rw [isUnit_iff_ne_zero, hKq, ← RingHom.map_det]
    simpa using hK
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : Kq *ᵥ (fun i => (N i : ℚ)) = (m : ℚ) • fun i => (t i : ℚ) := by
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun hN i)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast] at this
    simpa [hKq, mulVec, dotProduct] using this
  have h2 : Kq⁻¹ *ᵥ (fun i => (t i : ℚ)) = (m : ℚ)⁻¹ • fun i => (N i : ℚ) := by
    have h3 : Kq⁻¹ *ᵥ (Kq *ᵥ fun i => (N i : ℚ)) = fun i => (N i : ℚ) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
    rw [h1, mulVec_smul] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ hmq, one_smul]
  have h4 : ((fun i => (t i : ℚ)) ⬝ᵥ Kq⁻¹ *ᵥ fun i => (t i : ℚ)) = Rat.divInt (t ⬝ᵥ N) m := by
    rw [h2, dotProduct_smul, Rat.divInt_eq_div, smul_eq_mul]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [h4]
  exact Rat.den_dvd _ _

/-! ## ATG.04.C08 (3): the largest unit -/

/-- ATG.04.C08 (3): let the charges be `r i q₀` with rational `r i`, one of them `q₀` itself, and let
`D` be the least common multiple of the denominators. Then `q₀ / D` is a common unit, and it is an
integer multiple of every common unit: it is the largest. -/
theorem largest_unit {ι : Type*} (r : ι → ℚ) (i0 : ι) (h0 : r i0 = 1) (D : ℕ) (hD0 : 0 < D)
    (hD : ∀ i, (r i).den ∣ D) (hDmin : ∀ m : ℕ, (∀ i, (r i).den ∣ m) → D ∣ m) (q0 : ℝ) :
    (∀ i, ∃ n : ℤ, (r i : ℝ) * q0 = n * (q0 / D)) ∧
      ∀ u : ℝ, u ≠ 0 → (∀ i, ∃ n : ℤ, (r i : ℝ) * q0 = n * u) → ∃ k : ℤ, q0 / D = k * u := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
  constructor
  · intro i
    obtain ⟨c, hc⟩ := hD i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    refine ⟨(r i).num * c, ?_⟩
    have hcr : (D : ℝ) = (r i).den * c := by exact_mod_cast hc
    have hc0 : (c : ℝ) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hcr
      exact hDr hcr
    rw [Rat.cast_def, hcr]
    push_cast
    field_simp
  · intro u hu h
    obtain ⟨n0, hn0⟩ := h i0
    rw [h0, Rat.cast_one, one_mul] at hn0
    by_cases hq : q0 = 0
    · exact ⟨0, by simp [hq]⟩
    have hn00 : n0 ≠ 0 := by
      rintro rfl
      exact hq (by simpa using hn0)
    have hdiv : ∀ i, (r i).den ∣ n0.natAbs := by
      intro i
      obtain ⟨n, hn⟩ := h i
      have h1 : (r i : ℝ) * n0 = n := by
        rw [hn0, ← mul_assoc] at hn
        exact mul_right_cancel₀ hu hn
      have h2 : r i = Rat.divInt n n0 := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hn00)]
        exact_mod_cast h1
      have h3 := Rat.den_dvd n n0
      rw [← h2] at h3
      exact Int.natCast_dvd.mp h3
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (hDmin _ hdiv)
    refine ⟨k, ?_⟩
    have hk' : (n0 : ℝ) = D * k := by exact_mod_cast hk
    rw [hn0, hk']
    field_simp

/-! ## ATG.07.T02: a sum of parts is unchanged exactly when each part is -/

section Parts

variable {G V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- ATG.07.T02 (1), first sentence of the proof: parts with different labels are linearly independent.
The turns `α g` act on the part `a i` by the factor `χ i g`, and different parts have different
factors on some turn. -/
theorem parts_of_distinct_labels_independent (α : G → V →ₗ[ℂ] V) (χ : ι → G → ℂ)
    (hχ : Function.Injective χ) (a : ι → V) (ha : ∀ i, a i ≠ 0)
    (hα : ∀ g i, α g (a i) = χ i g • a i) : LinearIndependent ℂ a := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro c _ i hi; simp at hi
  | insert j s hj ih =>
    intro c hc
    have hs : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hne : χ i ≠ χ j := fun h => hj (hχ h ▸ hi)
      obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
      have key : ∑ k ∈ insert j s, (c k * (χ k g - χ j g)) • a k = 0 := by
        have e : ∀ k, (c k * (χ k g - χ j g)) • a k = α g (c k • a k) - χ j g • (c k • a k) := by
          intro k
          rw [map_smul, hα, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        simp only [e, Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, hc, map_zero, smul_zero,
          sub_zero]
      rw [Finset.sum_insert hj, sub_self, mul_zero, zero_smul, zero_add] at key
      exact (mul_eq_zero.mp (ih _ key i hi)).resolve_right (sub_ne_zero.mpr hg)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hs k hk, zero_smul],
        add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (ha i)
    · exact hs i hi

/-- ATG.07.T02 (1): a body that is a sum of parts with different labels is left unchanged by a turn
exactly when each part is. -/
theorem sum_unchanged_iff_each_part [Fintype ι] (α : G → V →ₗ[ℂ] V) (χ : ι → G → ℂ)
    (hχ : Function.Injective χ) (a : ι → V) (ha : ∀ i, a i ≠ 0)
    (hα : ∀ g i, α g (a i) = χ i g • a i) (g : G) :
    α g (∑ i, a i) = ∑ i, a i ↔ ∀ i, α g (a i) = a i := by
  constructor
  · intro h i
    have hli := parts_of_distinct_labels_independent α χ hχ a ha hα
    have h1 : ∑ i, (χ i g - 1) • a i = 0 := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib, ← hα]
      rw [← map_sum, h, sub_self]
    have h2 := linearIndependent_iff'.mp hli Finset.univ _ h1 i (Finset.mem_univ i)
    rw [hα, sub_eq_zero.mp h2, one_smul]
  · intro h
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => h i

end Parts

/-! ## ATG.07.T04 (3): the orders are the least -/

/-- ATG.07.T04 (3): the three integer changes of description of determinant one with the traces `-1`,
`0`, `1` have exactly the orders `3`, `4` and `6`. -/
theorem orders_are_least :
    orderOf (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) = 3 ∧
      orderOf (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = 4 ∧
      orderOf (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨ArithmeticTensor.LightSenses.orders_of_traces.1, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨ArithmeticTensor.LightSenses.orders_of_traces.2.1, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨ArithmeticTensor.LightSenses.orders_of_traces.2.2.1, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide

/-- ATG.07.T04 (3), last clause: an integer change of description of two cycles, of determinant one
and of finite order, has one of the orders `1`, `2`, `3`, `4`, `6`. -/
theorem finite_order_orders (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) (n : ℕ) (hn : 1 ≤ n)
    (hA : A ^ n = 1) :
    orderOf A = 1 ∨ orderOf A = 2 ∨ orderOf A = 3 ∨ orderOf A = 4 ∨ orderOf A = 6 := by
  set t : ℤ := A 0 0 + A 1 1 with ht
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← hdet, Matrix.det_fin_two]
  have hCH : A * A = t • A - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ht, -zsmul_eq_mul] <;> linarith [hdet']
  have htr1 : A = 1 → t = 2 := by
    intro h; rw [ht, h]; simp
  by_cases h2 : 2 ≤ |t|
  · -- the powers are `p A - q` with `|q| < |p|`
    have key : ∀ k : ℕ, 1 ≤ k →
        ∃ p q : ℤ, A ^ k = p • A - q • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ |q| < |p| := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact ⟨1, 0, by simp, by simp⟩
      | succ k hk ih =>
        obtain ⟨p, q, hpq, hlt⟩ := ih
        refine ⟨t * p - q, p, ?_, ?_⟩
        · rw [pow_succ, hpq, sub_mul, smul_mul_assoc, hCH, smul_mul_assoc, one_mul, smul_sub,
            smul_smul, sub_smul, mul_comm]
          abel
        · have h3 : |t * p| - |q| ≤ |t * p - q| := abs_sub_abs_le_abs_sub _ _
          have h4 : 2 * |p| ≤ |t| * |p| := mul_le_mul_of_nonneg_right h2 (abs_nonneg p)
          rw [abs_mul] at h3
          linarith
    obtain ⟨p, q, hpq, hlt⟩ := key n hn
    rw [hA] at hpq
    have hp : p ≠ 0 := by
      rintro rfl
      simp only [abs_zero] at hlt
      linarith [abs_nonneg q]
    have e01 := congrFun (congrFun hpq 0) 1
    have e10 := congrFun (congrFun hpq 1) 0
    have e00 := congrFun (congrFun hpq 0) 0
    have e11 := congrFun (congrFun hpq 1) 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, mul_one, sub_zero]
      at e01 e10 e00 e11
    have a01 : A 0 1 = 0 := (mul_eq_zero.mp e01.symm).resolve_left hp
    have a10 : A 1 0 = 0 := (mul_eq_zero.mp e10.symm).resolve_left hp
    have a00 : A 0 0 = A 1 1 := by
      have : p * A 0 0 = p * A 1 1 := by linarith
      exact mul_left_cancel₀ hp this
    rw [a01, a00] at hdet'
    have hc : A 1 1 = 1 ∨ A 1 1 = -1 := by
      have : (A 1 1 - 1) * (A 1 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hc with hc | hc
    · left
      have : A = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a01, a10, a00, hc]
      rw [this, orderOf_one]
    · right; left
      have : A = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a01, a10, a00, hc]
      rw [this]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by simp) (by decide)
  · have ht3 : t = -1 ∨ t = 0 ∨ t = 1 := by
      have := abs_lt.mp (not_le.mp h2)
      omega
    rcases ht3 with htv | htv | htv
    · -- trace `-1`: the order three
      right; right; left
      have hsq : A * A = -A - 1 := by rw [hCH, htv]; simp
      have h3 : A ^ 3 = 1 := by
        calc A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
          _ = (-A - 1) * A := by rw [hsq]
          _ = -(A * A) - A := by noncomm_ring
          _ = 1 := by rw [hsq]; abel
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime h3 fun h => by have := htr1 h; omega
    · -- trace `0`: the order four
      right; right; right; left
      have hsq : A * A = -1 := by rw [hCH, htv]; simp
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h1 : ¬ A ^ 2 ^ 1 = 1 := by
        rw [pow_one, pow_two, hsq]; decide
      have h4 : A ^ 2 ^ (1 + 1) = 1 := by
        rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, pow_two A, hsq]; simp
      have := orderOf_eq_prime_pow h1 h4
      simpa using this
    · -- trace `1`: the order six
      right; right; right; right
      have hsq : A * A = A - 1 := by rw [hCH, htv]; simp
      have h3 : A ^ 3 = -1 := by
        calc A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
          _ = (A - 1) * A := by rw [hsq]
          _ = A * A - A := by noncomm_ring
          _ = -1 := by rw [hsq]; abel
      have h6 : A ^ 6 = 1 := by
        rw [show 6 = 3 * 2 by norm_num, pow_mul, h3]; simp
      have hd := orderOf_dvd_of_pow_eq_one h6
      have hle := Nat.le_of_dvd (by norm_num) hd
      have hpow := pow_orderOf_eq_one A
      have hpos : 0 < orderOf A :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, h6⟩)
      generalize orderOf A = o at hd hle hpow hpos ⊢
      interval_cases o
      · rw [pow_one] at hpow
        have := htr1 hpow; omega
      · rw [pow_two, hsq] at hpow
        have e00 := congrFun (congrFun hpow 0) 0
        have e11 := congrFun (congrFun hpow 1) 1
        simp at e00 e11
        omega
      · rw [h3] at hpow
        exact absurd hpow (by decide)
      · omega
      · omega
      · rfl

/-! ## ATG.17.X03: the exponents of the invariant factors at five -/

/-- ATG.17.X03: for `n = 5k + 2` the two invariant factors `d₁`, `d₂` of `M_n`, the first the greatest
common divisor of the entries and their product the determinant, have at five the exponents `0` and
`2 r_n`, with `r_n` the exponent of five in `n² + 1`; the determinant is `(n² + 1)²`. -/
theorem rotation_family_exponents (k d1 d2 : ℤ)
    (h1 : d1 = Int.gcd ((5 * k + 2) ^ 2 - 1) (2 * (5 * k + 2)))
    (h2 : d1 * d2 = (!![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1]
      : Matrix (Fin 2) (Fin 2) ℤ).det) :
    (!![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1]
      : Matrix (Fin 2) (Fin 2) ℤ).det = ((5 * k + 2) ^ 2 + 1) ^ 2 ∧
    padicValInt 5 d1 = 0 ∧ padicValInt 5 d2 = 2 * padicValInt 5 ((5 * k + 2) ^ 2 + 1) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hdet : (!![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1]
      : Matrix (Fin 2) (Fin 2) ℤ).det = ((5 * k + 2) ^ 2 + 1) ^ 2 := by
    rw [Matrix.det_fin_two_of]; ring
  have hnd : ¬ ((5 : ℕ) : ℤ) ∣ d1 := by
    intro h
    have h3 : d1 ∣ 2 * (5 * k + 2) := by rw [h1]; exact Int.gcd_dvd_right _ _
    exact ArithmeticTensor.rotation_family_five_not k (h.trans h3)
  have hv1 : padicValInt 5 d1 = 0 := padicValInt.eq_zero_of_not_dvd hnd
  have hs : (5 * k + 2) ^ 2 + 1 ≠ 0 := by positivity
  rw [hdet] at h2
  have hd1 : d1 ≠ 0 := by rintro rfl; rw [zero_mul] at h2; exact pow_ne_zero 2 hs h2.symm
  have hd2 : d2 ≠ 0 := by rintro rfl; rw [mul_zero] at h2; exact pow_ne_zero 2 hs h2.symm
  refine ⟨hdet, hv1, ?_⟩
  have h4 := congrArg (padicValInt 5) h2
  rw [padicValInt.mul hd1 hd2, hv1, zero_add, pow_two, padicValInt.mul hs hs] at h4
  rw [h4]; ring

/-! ## ATG.06.T03 (3): attainment, and the case of a negative binding -/

/-- ATG.06.T03 (3), attainment: when every occupied place is full, with `C` carriers, the energy is
the number of carriers times the energy for each carrier in a full place. -/
theorem full_place_attained {ι : Type*} (s : Finset ι) (n : ι → ℕ) {C : ℕ}
    (hn : ∀ i ∈ s, n i = C ∨ n i = 0) (w e : ℝ) :
    ∑ i ∈ s, (e * n i - w * ((n i : ℝ) * (n i - 1) / 2))
      = (∑ i ∈ s, (n i : ℝ)) * (e - w * ((C : ℝ) - 1) / 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases hn i hi with h | h
  · rw [h]; ring
  · rw [h]; simp

/-- ATG.06.T03 (3), last sentence: if `w < 0`, no distribution of a given number of carriers has an
energy below that of single carriers, and places with at most one carrier attain it. -/
theorem single_carriers_lowest {ι : Type*} (s : Finset ι) (n : ι → ℕ) {w : ℝ} (hw : w < 0) (e : ℝ) :
    (∑ i ∈ s, (n i : ℝ)) * e ≤ ∑ i ∈ s, (e * n i - w * ((n i : ℝ) * (n i - 1) / 2)) ∧
      ((∀ i ∈ s, n i ≤ 1) →
        ∑ i ∈ s, (e * n i - w * ((n i : ℝ) * (n i - 1) / 2)) = (∑ i ∈ s, (n i : ℝ)) * e) := by
  rw [Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h : (0 : ℝ) ≤ (n i : ℝ) * (n i - 1) := by
      rcases Nat.eq_zero_or_pos (n i) with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ n i := by exact_mod_cast h0
        exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro h
    refine Finset.sum_congr rfl fun i hi => ?_
    have := h i hi
    interval_cases n i <;> simp

/-! ## ATG.09.C04: the parity of the number of parts -/

/-- ATG.09.C04, the step read off in the proof: with `x` parts of a kind and `y` of the opposite kind,
the number of parts `x + y` has the parity of the net number `x - y`. -/
theorem parts_parity_of_net_number (x y : ℕ) : ((x : ℤ) + y) % 2 = ((x : ℤ) - y) % 2 := by
  omega

/-! ## ATG.10.C01 (3): the orders in a three-fold material -/

/-- ATG.10.C01 (3): for light of pairs (`g = 2`) in a three-fold material (`k = 3`) a part with the
turn label `+1` is permitted exactly at the orders `6r + 4`, and one with the turn label `-1` exactly
at the orders `6r + 2`: the senses alternate. -/
theorem three_fold_orders (h : ℤ) :
    (((2 : ℤ) ∣ h ∧ (3 : ℤ) ∣ h - 1) ↔ h % 6 = 4) ∧ (((2 : ℤ) ∣ h ∧ (3 : ℤ) ∣ h + 1) ↔ h % 6 = 2) := by
  constructor <;> omega

end ArithmeticTensor.Coverage
