import Mathlib
import ArithmeticTensor.Coverage
import ArithmeticTensor.ManyLabels
import ArithmeticTensor.CoherentLabels
import ArithmeticTensor.Electromagnetism
import ArithmeticTensor.Conversion
import ArithmeticTensor.FurtherDerivations
import ArithmeticTensor.LightMaterialsProblems
import ArithmeticTensor.LightSenses
import ArithmeticTensor.PlanarRealization
import ArithmeticTensor.LightLabels

/-!
# Completions of statements of the topical paper on arithmetic tensor geometry

Clauses and steps of derivations of the paper that the other modules of `ArithmeticTensor` do not
contain, in the generality of the paper, by statement.

* ATG.11.T04 — `average_of_characters_multiplicative_iff`: an average of characters keeps products
  exactly when the characters agree on the support.
* ATG.13.T02 — `planar_gram_iff`, `planar_realization_iff`: part (3), the criterion of a realization
  in the plane.
* ATG.02.X01 — `squared_absolute_value_at_two`: the changed absolute value is multiplicative and
  non-archimedean and has the same local ring.
* ATG.02.X02 — `dyadic_rank_one`: the rank one in (2).
* ATG.02.T04 — `unitary_invariant_size`: the second sentence, the infinite place.
* ATG.03.T01 — `cyclic_permutation_keeps_uniform`: the example of (4).
* ATG.03.C05 — `rate_zero_of_periodic`, `periodic_distribution_is_gibbs`: the integration over a
  period in (2).
* ATG.04.T05 — `exponent_of_gcd_of_labels`, `log_nat_eq_sum_exponents`, `log_gcd_of_labels`: the
  formula of (3).
* ATG.04.T06 — `returns_after_abs_det`, `counts_integers_at_abs_det`: part (1) at the absolute value
  of the determinant.
* ATG.04.C08 — `exponent_of_denominator`, `log_of_common_denominator`: the formula of (3).
* ATG.05.T01 — `state_unchanged_iff`, `state_unchanged_iff_common_label`: parts (1) and (2) for the
  quantities of premise S1.
* ATG.05.T05, ATG.05.C01 — `labelled_sums_union_closed_invariant`, `mul_hasLabel`, `one_hasLabel`,
  `coherent_labels_multiples_of_common`, `no_odd_label_coherent`: the two statements for the quantities
  of premise S1.
* ATG.05.C03 — `vortex_energy_entropy`: the turn of a vortex, its energy and its entropy.
* ATG.05.C03, ATG.06.C01, ATG.06.C02 — `film_relation_log_form`, `layer_ceiling_log_form`,
  `composite_temperature_log_form`: the logarithmic forms.
* ATG.05.C05 — `lines_divisible_gcd`: the general divisor.
* ATG.07.T01 — `piece_connected`: a piece is one closed curve.
* ATG.07.T02 — `turnFactor`, `turnFactor_eq_one_iff`, `turnFactor_ne_zero`, `turnFactor_sub`,
  `norm_turnFactor`, `exists_turnFactor_ne`, `body_unchanged_iff_lattice`,
  `body_unchanged_up_to_phase_iff`, `parts_of_distinct_labels_orthogonal`,
  `coefficients_zero_of_hasSum_zero`, `body_unchanged_iff_lattice_hasSum`,
  `body_unchanged_up_to_phase_iff_hasSum`: parts (1) and (2) for a body, from the factors of its parts,
  also for infinitely many parts.
* ATG.07.T04 — `three_changes_det_one`, `labels_complete_residues`, `labels_incongruent_mod_three`:
  the determinants in (3) and the residues in (4).
* ATG.08.T03 — `displacement_limit`: the limit of large size.
* ATG.08.C02 — `least_size_of_parts_tsum`: part (2) for a body of any number of parts.
* ATG.09.C01 — `linksMatrix`, `links_matrix_row_sums`, `links_matrix_positive`,
  `closed_scale_constant_mode`: the sums of the rows, and the mode without stiffness on a closed scale
  direction of a length.
* ATG.09.C04 — `conversion_of_light_counts`, `least_conversion_into_charge`: the sum over the kinds
  in (2) and the least conversion in (1).
* ATG.10.C01 — `positive_order_exists_iff`, `pump_material_lattice_index`, `least_order_permitted`:
  positive orders and the index in (2), the least order in (4).
* ATG.10.T07 — `networkRows`, `network_class_every_m`: part (1) for every number of lines.
* ATG.10.T08 — `pulse_phase_displacement`: the statement, with the action of the phase as a turn.
-/

namespace ArithmeticTensor.CoverageFurther

open Filter Topology Matrix
open ArithmeticTensor.Coverage

/-! ## ATG.11.T04 (3): an average of characters -/

/-- ATG.11.T04 (3), the consequence for an average of characters: an average of finitely many
multiplicative functions, with weights that are not negative and of total one, keeps products exactly
when, for each argument, the functions with a weight other than zero take one value. -/
theorem average_of_characters_multiplicative_iff {M ι : Type*} [Mul M] [Fintype ι] (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (χ : ι → M → ℝ)
    (hχ : ∀ k a b, χ k (a * b) = χ k a * χ k b) :
    (∀ a b, ∑ k, w k * χ k (a * b) = (∑ k, w k * χ k a) * ∑ k, w k * χ k b) ↔
      ∀ a k l, w k ≠ 0 → w l ≠ 0 → χ k a = χ l a := by
  constructor
  · intro h a
    set μ := ∑ k, w k * χ k a with hμ
    have hvar : ∑ k, w k * (χ k a - μ) ^ 2 = 0 := by
      have e : ∀ k, w k * (χ k a - μ) ^ 2
          = w k * χ k (a * a) - 2 * μ * (w k * χ k a) + μ ^ 2 * w k := fun k => by
        rw [hχ]; ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, h a a,
        ← hμ]
      ring
    have hk : ∀ k, w k ≠ 0 → χ k a = μ := by
      intro k hk
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)).mp hvar k
        (Finset.mem_univ k)
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hk
      · exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h1)
    intro k l hk' hl'
    rw [hk k hk', hk l hl']
  · intro h a b
    obtain ⟨k0, hk0⟩ : ∃ k, w k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hsum
    have hval : ∀ x, ∑ k, w k * χ k x = χ k0 x := by
      intro x
      have : ∀ k, w k * χ k x = w k * χ k0 x := fun k => by
        by_cases hk : w k = 0
        · rw [hk, zero_mul, zero_mul]
        · rw [h x k k0 hk hk0]
      simp only [this, ← Finset.sum_mul, hsum, one_mul]
    rw [hval, hval, hval, hχ]

/-! ## ATG.13.T02 (3): the criterion of a realization in the plane -/

open scoped MatrixOrder ComplexOrder in
/-- ATG.13.T02 (3), the factorization: a real symmetric array is the array of the inner products of
points of the plane exactly when it is positive semidefinite of rank at most two. -/
theorem planar_gram_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (∃ y : ι → EuclideanSpace ℝ (Fin 2), ∀ i j, inner ℝ (y i) (y j) = B i j) ↔
      B.PosSemidef ∧ B.rank ≤ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    set Y : Matrix (Fin 2) ι ℝ := Matrix.of fun k i => y i k with hY
    have hB : B = Yᴴ * Y := by
      ext i j
      rw [← hy i j]
      simp [Matrix.mul_apply, hY, PiLp.inner_apply, mul_comm]
    rw [hB]
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self Y, (Matrix.rank_mul_le_right _ _).trans ?_⟩
    exact (Matrix.rank_le_card_height Y).trans (by simp)
  · rintro ⟨hpsd, hrank⟩
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
    rw [star_eq_conjTranspose] at hC
    have hrC : C.rank ≤ 2 := by
      rw [← Matrix.rank_conjTranspose_mul_self C, ← hC]; exact hrank
    set bas := (EuclideanSpace.basisFun ι ℝ).toBasis with hbas
    set Tm : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toLin bas bas C with hT
    set W := LinearMap.range Tm with hW
    have hdim : Module.finrank ℝ W ≤ 2 := by
      rw [hW, hT, ← Matrix.rank_eq_finrank_range_toLin C bas bas]; exact hrC
    set b := stdOrthonormalBasis ℝ W with hb
    set f : Fin (Module.finrank ℝ W) → Fin 2 := Fin.castLE hdim with hf
    set g : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      b.toBasis.constr ℝ fun k => EuclideanSpace.basisFun (Fin 2) ℝ (f k) with hg
    have hgo : Orthonormal ℝ (g ∘ b.toBasis) := by
      have : g ∘ b.toBasis = fun k => EuclideanSpace.basisFun (Fin 2) ℝ (f k) := by
        funext k
        simp [hg]
      rw [this]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.comp f (Fin.castLE_injective hdim)
    set G := g.isometryOfOrthonormal (v := b.toBasis) (by simp) hgo with hG
    refine ⟨fun i => G ⟨Tm (bas i), LinearMap.mem_range_self _ _⟩, fun i j => ?_⟩
    rw [G.inner_map_map, Submodule.coe_inner]
    simp only [hT, Matrix.toLin_self, hC]
    rw [sum_inner, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · simp [hbas, inner_smul_left, inner_smul_right, mul_comm]
    · intro r' _ hr'
      simp [hbas, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, hr']
    · intro h; exact absurd (Finset.mem_univ r) h

/-- ATG.13.T02 (3): for symmetric distances `d ≥ 0` with zero diagonal on the sites `0, …, m`, an
exact realization in the plane exists exactly when the array
`B i j = (d(i,0)² + d(j,0)² - d(i,j)²) / 2` on the sites `1, …, m` is positive semidefinite of rank at
most two. -/
theorem planar_realization_iff {m : ℕ} (d : Fin (m + 1) → Fin (m + 1) → ℝ) (hd : ∀ i j, 0 ≤ d i j)
    (hsymm : ∀ i j, d i j = d j i) (hdiag : ∀ i, d i i = 0) :
    (∃ x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2), ∀ i j, dist (x i) (x j) = d i j) ↔
      (Matrix.of fun i j : Fin m =>
          (d i.succ 0 ^ 2 + d j.succ 0 ^ 2 - d i.succ j.succ ^ 2) / 2).PosSemidef ∧
        (Matrix.of fun i j : Fin m =>
          (d i.succ 0 ^ 2 + d j.succ 0 ^ 2 - d i.succ j.succ ^ 2) / 2).rank ≤ 2 := by
  rw [← planar_gram_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i.succ - x 0, fun i j => ?_⟩
    rw [Matrix.of_apply, ← hx, ← hx, ← hx]
    exact (ArithmeticTensor.gram_of_points (x 0) (x i.succ) (x j.succ)).symm
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := ArithmeticTensor.distances_of_gram y (fun i j => d i.succ j.succ)
      (fun i => d i.succ 0) (fun i j => hd _ _) (fun i => hd _ _) (fun i => hdiag _)
      (fun i j => by rw [hy i j, Matrix.of_apply])
    refine ⟨Fin.cons 0 y, fun i j => ?_⟩
    rw [dist_eq_norm]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [hdiag]
      | succ j => simp only [Fin.cons_zero, Fin.cons_succ, zero_sub, norm_neg, h1 j, hsymm 0]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ, sub_zero, h1 i]
      | succ j => simp only [Fin.cons_succ, h2 i j]

/-! ## ATG.02.X01, ATG.02.X02, ATG.02.T04: the changed absolute value, the rank one, the infinite place -/

/-- ATG.02.X01: the square of the absolute value at two is still multiplicative and non-archimedean,
and its local ring, the scalars of size at most one, is unchanged. -/
theorem squared_absolute_value_at_two (x y : ℚ) :
    padicNorm 2 (x * y) ^ 2 = padicNorm 2 x ^ 2 * padicNorm 2 y ^ 2 ∧
      padicNorm 2 (x + y) ^ 2 ≤ max (padicNorm 2 x ^ 2) (padicNorm 2 y ^ 2) ∧
      (padicNorm 2 x ^ 2 ≤ 1 ↔ padicNorm 2 x ≤ 1) := by
  have hx := padicNorm.nonneg (p := 2) x
  have hy := padicNorm.nonneg (p := 2) y
  refine ⟨by rw [padicNorm.mul, mul_pow], ?_, ?_⟩
  · have h := padicNorm.nonarchimedean (p := 2) (q := x) (r := y)
    rcases le_max_iff.mp h with h1 | h1
    · exact le_max_of_le_left (pow_le_pow_left₀ (padicNorm.nonneg _) h1 2)
    · exact le_max_of_le_right (pow_le_pow_left₀ (padicNorm.nonneg _) h1 2)
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- ATG.02.X02 (2), the rank one: any two numbers of `ℤ[1/2]`, as any two rational numbers, satisfy a
relation with integer coefficients that are not both zero. -/
theorem dyadic_rank_one (x y : ℚ) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℚ) * x + b * y = 0 := by
  by_cases hx : x = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx]⟩
  · refine ⟨y.num * x.den, -(x.num * y.den), Or.inr ?_, ?_⟩
    · simp [Rat.num_ne_zero.mpr hx]
    · have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
      push_cast
      nth_rewrite 2 [← Rat.num_div_den x]
      nth_rewrite 3 [← Rat.num_div_den y]
      field_simp
      ring

/-- ATG.02.T04, second sentence: at an infinite place, real or complex, a size on the coordinates that
is homogeneous, has the value one on a basis vector and is unchanged by every unitary map is
`√(∑ |a i|²)`. -/
theorem unitary_invariant_size {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (N : EuclideanSpace 𝕜 ι → ℝ) (hhom : ∀ (c : 𝕜) a, N (c • a) = ‖c‖ * N a) (i0 : ι)
    (hone : N (EuclideanSpace.single i0 1) = 1)
    (hinv : ∀ (U : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) a, N (U a) = N a)
    (a : EuclideanSpace 𝕜 ι) : N a = √(∑ i, ‖a i‖ ^ 2) := by
  rw [← EuclideanSpace.norm_eq]
  by_cases ha : a = 0
  · have := hhom 0 a
    rw [zero_smul, norm_zero, zero_mul] at this
    rw [ha, this, norm_zero]
  · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    set u : EuclideanSpace 𝕜 ι := ((‖a‖ : 𝕜))⁻¹ • a with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hna]
    have horth : Orthonormal 𝕜 (({i0} : Set ι).domRestrict fun _ => u) :=
      orthonormal_subsingleton_iff.mpr fun _ => hun
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card ι)
    have hb0 : b i0 = u := hb i0 rfl
    set U := (EuclideanSpace.basisFun ι 𝕜).equiv b (Equiv.refl ι) with hU
    have hUe : U (EuclideanSpace.single i0 1) = u := by
      rw [← EuclideanSpace.basisFun_apply, hU, OrthonormalBasis.equiv_apply_basis]
      simpa using hb0
    have h1 : N u = 1 := by rw [← hUe, hinv, hone]
    have h2 : a = (‖a‖ : 𝕜) • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hna), one_smul]
    rw [h2, hhom, h1, mul_one, RCLike.norm_ofReal, abs_norm, ← h2]

/-! ## ATG.03.T01 (4): the cyclic permutation -/

/-- ATG.03.T01 (4), the example: the cyclic permutation of `n + 2` points keeps the uniform law, which
has the total one, and no point returns after one step. -/
theorem cyclic_permutation_keeps_uniform (n : ℕ) :
    (((n + 2 : ℕ) : ENNReal)⁻¹ • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin (n + 2)))).map
        (finRotate (n + 2))
      = ((n + 2 : ℕ) : ENNReal)⁻¹ • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin (n + 2))) ∧
    (((n + 2 : ℕ) : ENNReal)⁻¹ • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin (n + 2))))
        Set.univ = 1 ∧
    ∀ x : Fin (n + 2), finRotate (n + 2) x ≠ x := by
  have hmeas : Measurable (finRotate (n + 2)) := measurable_of_finite _
  refine ⟨?_, ?_, fun x => ?_⟩
  · ext s hs
    rw [MeasureTheory.Measure.map_apply hmeas hs, smul_apply,
      smul_apply, MeasureTheory.Measure.count_apply hs,
      MeasureTheory.Measure.count_apply (hmeas hs)]
    congr 2
    rw [← Equiv.image_symm_eq_preimage]
    exact (finRotate (n + 2)).symm.injective.encard_image s
  · rw [smul_apply, MeasureTheory.Measure.count_apply MeasurableSet.univ,
      Set.encard_univ, smul_eq_mul]
    simp only [Fintype.card_fin, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · rw [finRotate_apply]
    intro h
    have := add_eq_left.mp h
    exact absurd this (by simp)

/-! ## ATG.03.C05 (2): a periodic distribution is the equilibrium -/

/-- ATG.03.C05 (2), the integration over a period: a quantity whose rate is nowhere negative and
which returns after a period `T > 0` has the rate zero at every time. -/
theorem rate_zero_of_periodic (F σ : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (σ t) t) (hσ : ∀ t, 0 ≤ σ t)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic F T) : ∀ t, σ t = 0 := by
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun t => (hF t).differentiableAt)
    fun t => by rw [(hF t).deriv]; exact hσ t
  have hle : ∀ x y, F y ≤ F x := by
    intro x y
    obtain ⟨k, hk⟩ := exists_nat_ge ((y - x) / T)
    have h1 : y ≤ x + k * T := by
      have := (div_le_iff₀ hT).mp hk
      linarith
    calc F y ≤ F (x + k * T) := hmono h1
      _ = F x := (hper.nat_mul k) x
  have hconst : F = fun _ => F 0 := funext fun x => le_antisymm (hle 0 x) (hle x 0)
  intro t
  have h2 : HasDerivAt F 0 t := by rw [hconst]; exact hasDerivAt_const t (F 0)
  exact (hF t).unique h2

open AbstractPhysics.ClassicalPhysics.StatisticalMechanics in
/-- ATG.03.C05 (2): with fixed levels, positive rates and detailed balance, a distribution with
positive weights that follows the equation of the rates and is exactly periodic is the equilibrium, the
Gibbs weights, at every time. -/
theorem periodic_distribution_is_gibbs {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) (p : ℝ → ι → ℝ)
    (hp : ∀ t i, 0 < p t i) (hsum : ∀ t, ∑ i, p t i = 1)
    (hrate : ∀ t i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, p (t + T) = p t) :
    ∀ t i, p t i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j) := by
  have h0 := rate_zero_of_periodic
    (fun s => (-∑ i, p s i * Real.log (p s i)) - β * ∑ i, E i * p s i)
    (fun t => ∑ i, ∑ j, (W i j * p t j - W j i * p t i) * (-Real.log (p t i) - β * E i))
    (fun t => production_is_entropy_rate_minus_heat W E β p t (hp t) (hrate t))
    (fun t => entropy_production_nonneg W E (p t) β hW (hp t) hdb) hT
    (fun t => by simp only [hper])
  intro t
  exact (zero_production_iff_gibbs W E (p t) β hW (hp t) (hsum t) hdb).mp (h0 t)

/-! ## ATG.04.T05 (3): the logarithm of the greatest common divisor -/

open Classical in
/-- ATG.04.T05 (3), `v_p(g) = min_i v_p(n_i)`: at every prime the exponent of the greatest common
divisor of finitely many labels, not all zero, is the least exponent of the labels other than zero. -/
theorem exponent_of_gcd_of_labels {ι : Type*} (s : Finset ι) (n : ι → ℤ) (h : ∃ i ∈ s, n i ≠ 0)
    (p : ℕ) (hp : p.Prime) :
    padicValInt p (s.gcd n)
      = (s.filter fun i => n i ≠ 0).inf' (Finset.filter_nonempty_iff.mpr h) fun i => padicValInt p (n i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : s.gcd n ≠ 0 := by
    obtain ⟨i, hi, hni⟩ := h
    intro h0
    exact hni (Finset.gcd_eq_zero_iff.mp h0 i hi)
  refine eq_of_forall_le_iff fun k => ?_
  rw [Finset.le_inf'_iff]
  have h1 : k ≤ padicValInt p (s.gcd n) ↔ ((p : ℤ) ^ k ∣ s.gcd n) := by
    rw [padicValInt_dvd_iff]; simp [hg]
  rw [h1, Finset.dvd_gcd_iff]
  constructor
  · intro hd i hi
    obtain ⟨his, hni⟩ := Finset.mem_filter.mp hi
    exact ((padicValInt_dvd_iff k (n i)).mp (hd i his)).resolve_left hni
  · intro hd i hi
    rw [padicValInt_dvd_iff]
    by_cases hni : n i = 0
    · exact Or.inl hni
    · exact Or.inr (hd i (Finset.mem_filter.mpr ⟨hi, hni⟩))

/-- The logarithm of a natural number is the sum over its primes of the exponent times the logarithm
of the prime; used for ATG.04.T05 (3), ATG.04.C08 (3), ATG.05.C03, ATG.06.C01 and ATG.06.C02. -/
theorem log_nat_eq_sum_exponents (m : ℕ) :
    Real.log m = ∑ p ∈ m.primeFactors, (multiplicity p m : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp)]

open Classical in
/-- ATG.04.T05 (3), the formula: `log g = ∑_p min_i v_p(n_i) log p`, the sum over the primes of `g`
and the minimum over the labels other than zero. -/
theorem log_gcd_of_labels {ι : Type*} (s : Finset ι) (n : ι → ℤ) (h : ∃ i ∈ s, n i ≠ 0) :
    Real.log (s.gcd n).natAbs = ∑ p ∈ (s.gcd n).natAbs.primeFactors,
      (((s.filter fun i => n i ≠ 0).inf' (Finset.filter_nonempty_iff.mpr h)
        fun i => padicValInt p (n i) : ℕ) : ℝ) * Real.log p := by
  rw [log_nat_eq_sum_exponents]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← exponent_of_gcd_of_labels s n h p (Nat.prime_of_mem_primeFactors hp)]
  rfl

/-! ## ATG.04.T06 (1): the counts at the absolute value of the determinant -/

section Returns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ATG.04.T06 (1): at `|det K|` periods there are integer counts `N` with `K N = |det K| t`. -/
theorem returns_after_abs_det (K : Matrix ι ι ℤ) (t : ι → ℤ) :
    ∃ N : ι → ℤ, K *ᵥ N = |K.det| • t := by
  obtain ⟨N, hN⟩ := ArithmeticTensor.Electromagnetism.returns_after_det K t
  rcases abs_choice K.det with h | h
  · exact ⟨N, by rw [h, hN]⟩
  · exact ⟨-N, by rw [h, Matrix.mulVec_neg, hN, neg_smul]⟩

/-- ATG.04.T06 (1), as worded: for `det K ≠ 0` the solution `N` of `K N = |det K| t` over the rational
numbers has integer entries. -/
theorem counts_integers_at_abs_det (K : Matrix ι ι ℤ) (hK : K.det ≠ 0) (t : ι → ℤ) (N : ι → ℚ)
    (hN : (Int.castRingHom ℚ).mapMatrix K *ᵥ N = ((|K.det| : ℤ) : ℚ) • fun i => (t i : ℚ)) :
    ∃ M : ι → ℤ, N = fun i => (M i : ℚ) := by
  obtain ⟨M, hM⟩ := returns_after_abs_det K t
  refine ⟨M, ?_⟩
  set Kq : Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix K with hKq
  have hdet : IsUnit Kq.det := by
    rw [isUnit_iff_ne_zero, hKq, ← RingHom.map_det]
    simpa using hK
  have h1 : Kq *ᵥ (fun i => (M i : ℚ)) = ((|K.det| : ℤ) : ℚ) • fun i => (t i : ℚ) := by
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun hM i)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at this
    simpa [hKq, mulVec, dotProduct] using this
  have h2 : Kq⁻¹ *ᵥ (Kq *ᵥ N) = Kq⁻¹ *ᵥ (Kq *ᵥ fun i => (M i : ℚ)) := by rw [hN, h1]
  rwa [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, one_mulVec] at h2

end Returns

/-! ## ATG.04.C08 (3): the logarithm of the common denominator -/

/-- ATG.04.C08 (3): at a prime `p` the exponent of the denominator of a rational number `r` is
`max (0, -v_p(r))`. -/
theorem exponent_of_denominator (p : ℕ) (hp : p.Prime) (r : ℚ) :
    max 0 (-(padicValRat p r)) = (multiplicity p r.den : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold padicValRat
  by_cases hd : p ∣ r.den
  · have hnum : ¬ (p : ℤ) ∣ r.num := by
      intro h
      have h1 : p ∣ r.num.natAbs := Int.natCast_dvd.mp h
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 r.reduced) hd
      exact hp.one_lt.ne' this
    rw [padicValInt.eq_zero_of_not_dvd hnum]
    simp
  · rw [multiplicity_eq_zero_of_not_dvd hd]
    simp

/-- ATG.04.C08 (3), the formula for `log D`: for the least common multiple `D` of the denominators of
the ratios `r i`, the exponent of `D` at every prime `p` is the largest of the numbers
`max (0, -v_p(r i))`, and `log D` is the sum over the primes of `D` of this exponent times `log p`. -/
theorem log_of_common_denominator {ι : Type*} [Nonempty ι] (r : ι → ℚ) (D : ℕ) (hD0 : 0 < D)
    (hD : ∀ i, (r i).den ∣ D) (hDmin : ∀ m : ℕ, (∀ i, (r i).den ∣ m) → D ∣ m) :
    (∀ p : ℕ, p.Prime →
        IsGreatest (Set.range fun i => max 0 (-(padicValRat p (r i)))) (multiplicity p D : ℤ)) ∧
      Real.log D = ∑ p ∈ D.primeFactors, (multiplicity p D : ℝ) * Real.log p := by
  refine ⟨fun p hp => ?_, log_nat_eq_sum_exponents D⟩
  have : Fact p.Prime := ⟨hp⟩
  have hle : ∀ i, multiplicity p (r i).den ≤ multiplicity p D := fun i =>
    (multiplicity_dvd_iff_le hD0.ne').mp ((pow_multiplicity_dvd _ _).trans (hD i))
  constructor
  · by_contra hcon
    have hlt : ∀ i, multiplicity p (r i).den < multiplicity p D := by
      intro i
      refine lt_of_le_of_ne (hle i) fun heq => hcon ⟨i, ?_⟩
      simp only [exponent_of_denominator p hp, heq]
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hpD : p ∣ D := by
      have h1 : 1 ≤ multiplicity p D := by have := hlt i0; omega
      exact (pow_one p ▸ (multiplicity_dvd_iff_le hD0.ne').mpr h1)
    obtain ⟨D', hD'⟩ := hpD
    have hD'0 : D' ≠ 0 := by rintro rfl; rw [mul_zero] at hD'; exact hD0.ne' hD'
    have hv : multiplicity p D = multiplicity p D' + 1 := by
      rw [hD', Nat.multiplicity_mul hp.ne_zero hD'0, Nat.multiplicity_self hp.one_lt]; ring
    have hall : ∀ i, (r i).den ∣ D' := by
      intro i
      obtain ⟨e, u, hu, hden⟩ := Nat.exists_eq_pow_mul_and_not_dvd (r i).den_ne_zero p hp.ne_one
      have hev : multiplicity p (r i).den = e := by
        have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
        rw [hden, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hu0, Nat.multiplicity_prime_pow,
          multiplicity_eq_zero_of_not_dvd hu, add_zero]
      have he : e ≤ multiplicity p D' := by have := hlt i; omega
      have h1 : p ^ e ∣ D' := (multiplicity_dvd_iff_le hD'0).mpr he
      have hcop : Nat.Coprime u p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hu |>.symm
      have h2 : u ∣ D' := by
        have h3 : u ∣ p * D' := by
          rw [← hD']; exact (Dvd.intro_left _ hden.symm).trans (hD i)
        exact hcop.dvd_of_dvd_mul_left h3
      rw [hden]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left e hcop.symm) h1 h2
    have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hD'0) (hDmin D' hall)
    have h5 : D' < D := by rw [hD']; nlinarith [hp.two_le, Nat.pos_of_ne_zero hD'0]
    omega
  · rintro _ ⟨i, rfl⟩
    simp only [exponent_of_denominator p hp]
    exact_mod_cast hle i

/-! ## ATG.05.T01, ATG.05.T05, ATG.05.C01: the quantities of premise S1 -/

section S1

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- ATG.05.T05 and ATG.05.C01, the form of the quantities of premise S1 that the step to local
quantities uses: the finite sums of quantities with a label, taken from any set `G` of such quantities,
are a union of closed subspaces that every turning maps into itself. -/
theorem labelled_sums_union_closed_invariant (α : Circle → A →L[ℂ] A) (G : Set A)
    (hG : ∀ a ∈ G, ∃ n, HasLabel α n a) :
    ∀ a ∈ (Submodule.span ℂ G : Set A), ∃ K : Submodule ℂ A, IsClosed (K : Set A) ∧ a ∈ K ∧
      (K : Set A) ⊆ (Submodule.span ℂ G : Set A) ∧ ∀ z, ∀ x ∈ K, α z x ∈ K := by
  intro a ha
  obtain ⟨T, hT, haT⟩ := Submodule.mem_span_finite_of_mem_span ha
  refine ⟨Submodule.span ℂ (T : Set A), ?_, haT, Submodule.span_mono hT, fun z x hx => ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (T : Set A)) := FiniteDimensional.span_finset ℂ T
    exact Submodule.isClosed_of_finiteDimensional _
  · induction hx using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hn⟩ := hG g (hT hg)
      rw [hn z]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hg)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- ATG.05.T01 (1) under premise S1: the quantities are the finite sums of the quantities `G` with a
label and the limits of such sums, the turnings are indexed by the circle, and the state and the
turning by `z` are continuous. Then the turning by `z` leaves the state unchanged exactly when
`zⁿ = 1` for every coherent label `n`, a label being coherent when some quantity of this label has a
mean other than zero. -/
theorem state_unchanged_iff (α : Circle → A →L[ℂ] A) (G : Set A)
    (hG : ∀ a ∈ G, ∃ n, HasLabel α n a) (hdense : Dense (Submodule.span ℂ G : Set A))
    (ω : A →L[ℂ] ℂ) (z : Circle) :
    (∀ a, ω (α z a) = ω a) ↔ ∀ n : ℤ, (∃ a, HasLabel α n a ∧ ω a ≠ 0) → z ^ n = 1 := by
  constructor
  · rintro h n ⟨a, ha, h0⟩
    have h1 := h a
    rw [ha z, map_smul, smul_eq_mul] at h1
    have h2 : ((z ^ n : Circle) : ℂ) = 1 := mul_right_cancel₀ h0 (by rw [h1, one_mul])
    exact Circle.ext (by simpa using h2)
  · intro h
    have hon : Set.EqOn (fun a => ω (α z a)) (fun a => ω a) (Submodule.span ℂ G : Set A) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, hn⟩ := hG x hx
        simp only
        rw [hn z, map_smul, smul_eq_mul]
        by_cases h0 : ω x = 0
        · rw [h0, mul_zero]
        · rw [h n ⟨x, hn, h0⟩]; simp
      | zero => simp
      | add x y _ _ hx hy =>
        simp only at hx hy ⊢
        rw [map_add, map_add, hx, hy, map_add]
      | smul c x _ hx =>
        simp only at hx ⊢
        rw [map_smul, map_smul, hx, map_smul]
    have := Continuous.ext_on hdense (ω.continuous.comp (α z).continuous) ω.continuous hon
    exact fun a => congrFun this a

/-- ATG.05.T01 (2) under premise S1: with the common label `g` of the state, the generator of the group
generated by the coherent labels, the turning by `z` leaves the state unchanged exactly when `z^g = 1`. -/
theorem state_unchanged_iff_common_label (α : Circle → A →L[ℂ] A) (G : Set A)
    (hG : ∀ a ∈ G, ∃ n, HasLabel α n a) (hdense : Dense (Submodule.span ℂ G : Set A))
    (ω : A →L[ℂ] ℂ) (g : ℕ)
    (hg : ∀ Q : AddSubgroup ℤ, {n : ℤ | ∃ a, HasLabel α n a ∧ ω a ≠ 0} ⊆ Q ↔ (g : ℤ) ∈ Q)
    (z : Circle) : (∀ a, ω (α z a) = ω a) ↔ z ^ g = 1 := by
  rw [state_unchanged_iff α G hG hdense ω z]
  let Q : AddSubgroup ℤ :=
    { carrier := {n | z ^ n = 1}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [_root_.zpow_add, ha, hb, one_mul]
      neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [_root_.zpow_neg, ha, inv_one] }
  have h := hg Q
  have e : ((g : ℤ) ∈ Q) ↔ z ^ g = 1 := by
    change z ^ (g : ℤ) = 1 ↔ _
    rw [zpow_natCast]
  rw [← e, ← h]
  exact ⟨fun h n hn => h n hn, fun h n hn => h hn⟩

end S1

section S2

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- ATG.05.T05, the label of a product: if the turnings respect products, a product of quantities of
the labels `n` and `m` has the label `n + m`. -/
theorem mul_hasLabel (α : Circle → A →L[ℂ] A) (hprod : ∀ z a b, α z (a * b) = α z a * α z b)
    {n m : ℤ} {a b : A} (ha : HasLabel α n a) (hb : HasLabel α m b) : HasLabel α (n + m) (a * b) := by
  intro z
  rw [hprod, ha z, hb z, smul_mul_smul_comm, _root_.zpow_add, Circle.coe_mul]

omit [CompleteSpace A] in
/-- ATG.05.T05: the unit has the label zero. -/
theorem one_hasLabel (α : Circle → A →L[ℂ] A) (hone : ∀ z, α z 1 = 1) : HasLabel α 0 (1 : A) := by
  intro z
  rw [hone, zpow_zero, Circle.coe_one, one_smul]

/-- ATG.05.C01 under S1, S2 and X: the quantities are the finite sums of the quantities `G` with a
label and their limits; the turnings compose, keep the norm and depend continuously on `z`; every
finite sum with an odd label has distant copies with the same mean, with which it anticommutes and from
which it is independent in the mean in either order. Then no odd label is coherent, and the common
label is even. -/
theorem no_odd_label_coherent (α : Circle → A →L[ℂ] A)
    (hmul : ∀ z w a, α (z * w) a = α z (α w a)) (hcont : ∀ a, Continuous fun z => α z a)
    (hnorm : ∀ z a, ‖α z a‖ = ‖a‖) (G : Set A) (hG : ∀ a ∈ G, ∃ n, HasLabel α n a)
    (hdense : Dense (Submodule.span ℂ G : Set A)) (ω : A →L[ℂ] ℂ)
    (hX : ∀ a ∈ Submodule.span ℂ G, ∀ n : ℤ, Odd n → HasLabel α n a → ∃ c : ℕ → A,
      (∀ j, a * c j = -(c j * a)) ∧ (∀ j, ω (c j) = ω a) ∧
      Tendsto (fun j => ω (a * c j) - ω a * ω (c j)) atTop (𝓝 0) ∧
      Tendsto (fun j => ω (c j * a) - ω (c j) * ω a) atTop (𝓝 0)) :
    (∀ n : ℤ, Odd n → ∀ b, HasLabel α n b → ω b = 0) ∧
      ∀ g : ℕ, (∀ Q : AddSubgroup ℤ, {n : ℤ | ∃ a, HasLabel α n a ∧ ω a ≠ 0} ⊆ Q ↔ (g : ℤ) ∈ Q) →
        2 ∣ g := by
  have h1 : ∀ n : ℤ, Odd n → ∀ b, HasLabel α n b → ω b = 0 := by
    intro n hn b hb
    refine label_mean_zero_of_local α hmul hcont (fun z a => (hnorm z a).le) _
      (labelled_sums_union_closed_invariant α G hG) ω n (fun a haL han => ?_) b hb (hdense b)
    obtain ⟨c, hodd, hmean, ht1, ht2⟩ := hX a haL n hn han
    exact ArithmeticTensor.CoherentLabels.exchange_odd_not_coherent (ω : A →ₗ[ℂ] ℂ) a c hodd hmean
      ht1 ht2
  refine ⟨h1, fun g hg => ?_⟩
  refine ArithmeticTensor.CoherentLabels.common_label_even hg fun n hn => ?_
  obtain ⟨a, ha, h0⟩ := hn
  by_contra hodd
  exact h0 (h1 n (Int.not_even_iff_odd.mp hodd) a ha)

/-- ATG.05.T05, first sentence, under S1 and S2: the quantities are the finite sums of the quantities
`G` with a label and their limits; the turnings compose, respect products, the unit and adjoints, keep
the norm and depend continuously on `z`; the state is continuous with `ω(A*)` the conjugate of `ω(A)`
and `ω(1) = 1`; every finite sum with a label has distant copies of the same label and the same mean
that are independent in the mean of any other finite sum. Then the coherent labels are exactly the
multiples of one integer `g ≥ 0`; in particular `g` itself is coherent. -/
theorem coherent_labels_multiples_of_common [StarRing A] [StarModule ℂ A]
    (α : Circle → A →L[ℂ] A)
    (hmul : ∀ z w a, α (z * w) a = α z (α w a)) (hprod : ∀ z a b, α z (a * b) = α z a * α z b)
    (hone : ∀ z, α z 1 = 1) (hstar : ∀ z a, α z (star a) = star (α z a))
    (hcont : ∀ a, Continuous fun z => α z a) (hnorm : ∀ z a, ‖α z a‖ = ‖a‖) (G : Set A)
    (hG : ∀ a ∈ G, ∃ n, HasLabel α n a) (hdense : Dense (Submodule.span ℂ G : Set A))
    (ω : A →L[ℂ] ℂ) (hωstar : ∀ a, ω (star a) = (starRingEnd ℂ) (ω a)) (hω1 : ω 1 = 1)
    (hS2 : ∀ a ∈ Submodule.span ℂ G, ∀ b ∈ Submodule.span ℂ G, ∀ m : ℤ, HasLabel α m b →
      ∃ c : ℕ → A, (∀ j, HasLabel α m (c j)) ∧ (∀ j, ω (c j) = ω b) ∧
        Tendsto (fun j => ω (a * c j) - ω a * ω (c j)) atTop (𝓝 0)) :
    ∃ g : ℕ, ∀ n : ℤ, (∃ a, HasLabel α n a ∧ ω a ≠ 0) ↔ (g : ℤ) ∣ n := by
  have hloc := labelled_sums_union_closed_invariant α G hG
  have hnl : ∀ z a, ‖α z a‖ ≤ ‖a‖ := fun z a => (hnorm z a).le
  refine ArithmeticTensor.CoherentLabels.coherent_labels_all_multiples
    {n : ℤ | ∃ a, HasLabel α n a ∧ ω a ≠ 0} ⟨1, one_hasLabel α hone, by rw [hω1]; exact one_ne_zero⟩
    ?_ ?_
  · rintro n ⟨a, ha, ha0⟩ m ⟨b, hb, hb0⟩
    obtain ⟨a', haL, han, ha0'⟩ :=
      coherent_label_has_local α hmul hcont hnl _ hloc ω n a ha (hdense a) ha0
    obtain ⟨b', hbL, hbm, hb0'⟩ :=
      coherent_label_has_local α hmul hcont hnl _ hloc ω m b hb (hdense b) hb0
    obtain ⟨c, hcl, hcm, ht⟩ := hS2 a' haL b' hbL m hbm
    obtain ⟨j, hj⟩ := ArithmeticTensor.CoherentLabels.product_coherent (ω : A →ₗ[ℂ] ℂ) a' c (ω b')
      ha0' hb0' hcm ht
    exact ⟨a' * c j, mul_hasLabel α hprod han (hcl j), hj⟩
  · rintro n ⟨a, ha, ha0⟩
    refine ⟨star a, star_hasLabel α hstar n a ha, ?_⟩
    rw [hωstar]
    exact (map_ne_zero _).mpr ha0

end S2

/-! ## ATG.05.C03, ATG.06.C01, ATG.06.C02: the logarithmic forms -/

/-- ATG.05.C03, the vortex of the proof: where `g ϑ` is single-valued, `ϑ` grows about a vortex by a
multiple of `2π/g`; the energy `(J/2) ∫ (g r)⁻² d²r` of the least vortex between the core `ξ` and the
size `L` is `(π J / g²) log (L/ξ)`; and the logarithm of the number `(L/ξ)²` of its places is
`2 log (L/ξ)`. -/
theorem vortex_energy_entropy {J g ξ L : ℝ} (hg : g ≠ 0) (hξ : 0 < ξ) (hL : ξ ≤ L) :
    (∀ Δ : ℝ, (∃ w : ℤ, g * Δ = w * (2 * Real.pi)) → ∃ w : ℤ, Δ = w * (2 * Real.pi / g)) ∧
      ∫ r in ξ..L, J / 2 * (1 / (g * r)) ^ 2 * (2 * Real.pi * r) = Real.pi * J / g ^ 2 * Real.log (L / ξ) ∧
      Real.log ((L / ξ) ^ 2) = 2 * Real.log (L / ξ) := by
  have hLpos : 0 < L := lt_of_lt_of_le hξ hL
  refine ⟨?_, ?_, by rw [Real.log_pow]; norm_num⟩
  · rintro Δ ⟨w, hw⟩
    exact ⟨w, by field_simp; linarith⟩
  · have hcongr : ∀ r ∈ Set.uIcc ξ L, J / 2 * (1 / (g * r)) ^ 2 * (2 * Real.pi * r)
        = Real.pi * J / g ^ 2 * r⁻¹ := by
      intro r hr
      rw [Set.uIcc_of_le hL] at hr
      have hr0 : r ≠ 0 := (lt_of_lt_of_le hξ hr.1).ne'
      field_simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hξ hLpos]

/-- ATG.05.C03, the logarithmic form: from `k_B T_c = (π/2) J_c / g²` follows
`log (π J_c / 2 k_B T_c) = 2 ∑_p v_p(g) log p`. -/
theorem film_relation_log_form {J T : ℝ} {g : ℕ} (hg : 0 < g) (hT : 0 < T)
    (h : T = Real.pi / 2 * J / (g : ℝ) ^ 2) :
    Real.log (Real.pi * J / (2 * T)) = 2 * ∑ p ∈ g.primeFactors, (multiplicity p g : ℝ) * Real.log p := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h1 : Real.pi * J / (2 * T) = (g : ℝ) ^ 2 := by
    rw [div_eq_iff (by positivity)]
    rw [h]; field_simp
  rw [h1, Real.log_pow, log_nat_eq_sum_exponents]
  norm_num

/-- ATG.06.C01, the logarithmic form: from `k_B T_c ≤ E_F / 2g²` follows
`log (E_F / 2 k_B T_c) ≥ 2 ∑_p v_p(g) log p`. -/
theorem layer_ceiling_log_form {EF T : ℝ} {g : ℕ} (hg : 0 < g) (hT : 0 < T)
    (h : T ≤ EF / (2 * (g : ℝ) ^ 2)) :
    2 * ∑ p ∈ g.primeFactors, (multiplicity p g : ℝ) * Real.log p ≤ Real.log (EF / (2 * T)) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h1 : (g : ℝ) ^ 2 ≤ EF / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity)).mp h
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, log_nat_eq_sum_exponents] at h2
  exact_mod_cast h2

/-- ATG.06.C02, the logarithmic form: from `T_g = T₁ g^{-(1 + 2/d)}` follows
`log (T₁ / T_g) = (1 + 2/d) ∑_p v_p(g) log p`. -/
theorem composite_temperature_log_form {T1 Tg d : ℝ} {g : ℕ} (hg : 0 < g) (hT1 : 0 < T1)
    (h : Tg = T1 * (g : ℝ) ^ (-(1 + 2 / d))) :
    Real.log (T1 / Tg) = (1 + 2 / d) * ∑ p ∈ g.primeFactors, (multiplicity p g : ℝ) * Real.log p := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hpow : (0 : ℝ) < (g : ℝ) ^ (-(1 + 2 / d)) := Real.rpow_pos_of_pos hg' _
  have h1 : T1 / Tg = (g : ℝ) ^ (1 + 2 / d) := by
    rw [h, Real.rpow_neg hg'.le]
    field_simp
  rw [h1, Real.log_rpow hg', log_nat_eq_sum_exponents]

/-! ## ATG.05.C05: the general divisor -/

/-- ATG.05.C05, the general divisor: if the response of every junction is unchanged by a turning of
the state by `1/g` of a turn, the common label `g` divides the greatest common divisor of the indices
of any lines seen in these junctions. -/
theorem lines_divisible_gcd {κ : Type*} (s : Finset κ) (F : κ → AddCircle (1 : ℝ) → ℂ) {g : ℕ}
    (hg : 0 < g) (h : ∀ k ∈ s, ∀ t, F k (t + ((1 / g : ℝ) : AddCircle (1 : ℝ))) = F k t)
    (m : κ → ℤ) (hm : ∀ k ∈ s, fourierCoeff (F k) (m k) ≠ 0) : (g : ℤ) ∣ s.gcd m :=
  Finset.dvd_gcd fun k hk => ArithmeticTensor.FurtherDerivations.line_divisible hg (h k hk) (hm k hk)

/-! ## ATG.07.T01 (3): a piece is one curve -/

/-- ATG.07.T01 (3), a piece is one curve: for `p'`, `q'` without common divisor, two turns on which
`p' θ₁ + q' θ₂` differs by an integer differ, modulo whole circles, by a displacement along the
direction `(q', -p')`. -/
theorem piece_connected (p' q' : ℤ) (hcop : IsCoprime p' q') (θ₁ θ₂ θ₁' θ₂' : ℝ)
    (h : ∃ n : ℤ, (p' : ℝ) * θ₁' + q' * θ₂' - ((p' : ℝ) * θ₁ + q' * θ₂) = n) :
    ∃ (s : ℝ) (a b : ℤ), θ₁' = θ₁ + s * q' + a ∧ θ₂' = θ₂ - s * p' + b := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : ℝ) * p' + v * q' = 1 := by exact_mod_cast huv
  have h0 : (p' : ℝ) * (θ₁' - θ₁ - (n * u : ℤ)) + q' * (θ₂' - θ₂ - (n * v : ℤ)) = 0 := by
    push_cast
    linear_combination hn - (n : ℝ) * huv'
  by_cases hq : q' = 0
  · have hp : (p' : ℝ) ≠ 0 := by
      rintro hp
      rw [hq, hp] at huv'
      simp at huv'
    have hx : θ₁' - θ₁ - (n * u : ℤ) = 0 := by
      rw [hq] at h0
      simpa [hp] using h0
    refine ⟨-(θ₂' - θ₂ - (n * v : ℤ)) / p', n * u, n * v, ?_, ?_⟩
    · rw [hq]; push_cast at hx ⊢; linarith
    · field_simp; ring
  · have hq' : (q' : ℝ) ≠ 0 := by exact_mod_cast hq
    refine ⟨(θ₁' - θ₁ - (n * u : ℤ)) / q', n * u, n * v, ?_, ?_⟩
    · field_simp; ring
    · have : (θ₁' - θ₁ - (n * u : ℤ)) / q' * p' = -(θ₂' - θ₂ - (n * v : ℤ)) := by
        rw [div_mul_eq_mul_div, div_eq_iff hq']
        linarith
      linarith

/-! ## ATG.07.T02: a body and the factors of its parts -/

section Body

open ArithmeticTensor.ManyLabels

variable {ι : Type*} [Fintype ι]

/-- ATG.07.D01: the factor `e^{2πi⟨n,θ⟩}` by which the turn `θ`, in full circles, multiplies a part of
the label `n`. -/
noncomputable def turnFactor (n : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ))

/-- ATG.07.T02 (1), from factors to labels: the turn has the factor one on a part exactly when it
leaves the label of the part unchanged, that is, when `⟨n,θ⟩` is an integer. -/
theorem turnFactor_eq_one_iff (n : ι → ℤ) (θ : ι → ℝ) : turnFactor n θ = 1 ↔ Fixes θ n := by
  unfold turnFactor Fixes
  rw [Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : ((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; push_cast; ring⟩

/-- The factor of a turn is not zero. -/
theorem turnFactor_ne_zero (n : ι → ℤ) (θ : ι → ℝ) : turnFactor n θ ≠ 0 := Complex.exp_ne_zero _

/-- The factor of a difference of labels is the quotient of the factors. -/
theorem turnFactor_sub (n m : ι → ℤ) (θ : ι → ℝ) :
    turnFactor (n - m) θ = turnFactor n θ / turnFactor m θ := by
  unfold turnFactor
  rw [← Complex.exp_sub]
  congr 1
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  push_cast; ring

/-- The factor of a turn is a phase. -/
theorem norm_turnFactor (n : ι → ℤ) (θ : ι → ℝ) : ‖turnFactor n θ‖ = 1 := by
  unfold turnFactor
  rw [show (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ))
    = ((2 * Real.pi * ∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- ATG.07.T02 (1), from factors to labels: different labels have different factors on some turn. -/
theorem exists_turnFactor_ne [DecidableEq ι] {n m : ι → ℤ} (h : n ≠ m) :
    ∃ θ : ι → ℝ, turnFactor n θ ≠ turnFactor m θ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hd : ((n i - m i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hi
  refine ⟨Pi.single i (1 / (2 * ((n i - m i : ℤ) : ℝ))), fun heq => ?_⟩
  have h1 : turnFactor (n - m) (Pi.single i (1 / (2 * ((n i - m i : ℤ) : ℝ)))) = 1 := by
    rw [turnFactor_sub, heq, div_self (turnFactor_ne_zero _ _)]
  obtain ⟨k, hk⟩ := (turnFactor_eq_one_iff _ _).mp h1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun hh => absurd (Finset.mem_univ i) hh)] at hk
  simp only [Pi.sub_apply, Pi.single_eq_same] at hk
  have h2 : (1 : ℝ) = 2 * k := by
    rw [← hk]; field_simp
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- ATG.07.T02 (1): a body that is a sum of finitely many parts with different labels, on each of
which the turns act by the factor of its label, is left unchanged by a turn exactly when the turn leaves
unchanged every label of the lattice of the body. -/
theorem body_unchanged_iff_lattice [DecidableEq ι] {κ V : Type*} [Fintype κ] [AddCommGroup V]
    [Module ℂ V] (α : (ι → ℝ) → V →ₗ[ℂ] V) (n : κ → ι → ℤ) (hn : Function.Injective n) (a : κ → V)
    (ha : ∀ k, a k ≠ 0) (hα : ∀ θ k, α θ (a k) = turnFactor (n k) θ • a k) (θ : ι → ℝ) :
    α θ (∑ k, a k) = ∑ k, a k ↔ ∀ m ∈ AddSubgroup.closure (Set.range n), Fixes θ m := by
  have hχ : Function.Injective fun k => turnFactor (n k) := by
    intro k l hkl
    by_contra hne
    obtain ⟨θ', hθ'⟩ := exists_turnFactor_ne (hn.ne hne)
    exact hθ' (congrFun hkl θ')
  rw [sum_unchanged_iff_each_part α (fun k => turnFactor (n k)) hχ a ha hα θ,
    ← unchanged_iff_lattice]
  constructor
  · rintro h m ⟨k, rfl⟩
    rw [← turnFactor_eq_one_iff]
    have h1 := h k
    rw [hα] at h1
    have h2 : (turnFactor (n k) θ - 1) • a k = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (ha k))
  · intro h k
    rw [hα, (turnFactor_eq_one_iff _ _).mpr (h _ ⟨k, rfl⟩), one_smul]

/-- ATG.07.T02 (2): a body of finitely many parts with different labels is left unchanged up to a
common phase by a turn exactly when the turn leaves unchanged the differences of the labels. -/
theorem body_unchanged_up_to_phase_iff [DecidableEq ι] {κ V : Type*} [Fintype κ] [AddCommGroup V]
    [Module ℂ V] (α : (ι → ℝ) → V →ₗ[ℂ] V) (n : κ → ι → ℤ) (hn : Function.Injective n) (a : κ → V)
    (ha : ∀ k, a k ≠ 0) (hα : ∀ θ k, α θ (a k) = turnFactor (n k) θ • a k) (θ : ι → ℝ) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ α θ (∑ k, a k) = c • ∑ k, a k) ↔ ∀ k l, Fixes θ (n k - n l) := by
  have hχ : Function.Injective fun k => turnFactor (n k) := by
    intro k l hkl
    by_contra hne
    obtain ⟨θ', hθ'⟩ := exists_turnFactor_ne (hn.ne hne)
    exact hθ' (congrFun hkl θ')
  have hli := parts_of_distinct_labels_independent α (fun k => turnFactor (n k)) hχ a ha hα
  constructor
  · rintro ⟨c, -, hc⟩ k l
    have h1 : ∑ k, (turnFactor (n k) θ - c) • a k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hα, ← Finset.smul_sum]
      rw [← map_sum, hc, sub_self]
    have h2 : ∀ k, turnFactor (n k) θ = c := fun k =>
      sub_eq_zero.mp (linearIndependent_iff'.mp hli Finset.univ _ h1 k (Finset.mem_univ k))
    rw [← turnFactor_eq_one_iff, turnFactor_sub, h2 k, h2 l, div_self]
    rw [← h2 l]; exact turnFactor_ne_zero _ _
  · intro h
    rcases isEmpty_or_nonempty κ with he | ⟨⟨k0⟩⟩
    · exact ⟨1, by simp, by simp⟩
    · refine ⟨turnFactor (n k0) θ, norm_turnFactor _ _, ?_⟩
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := (turnFactor_eq_one_iff _ _).mpr (h k k0)
      rw [turnFactor_sub, div_eq_one_iff_eq (turnFactor_ne_zero _ _)] at h1
      rw [hα, h1]

section Hilbert

variable {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- ATG.07.T02 (1), first sentence of the proof, for turns that keep an inner product: parts with
different labels are orthogonal. -/
theorem parts_of_distinct_labels_orthogonal [DecidableEq ι] (α : (ι → ℝ) → V →ₗᵢ[ℂ] V)
    (n : κ → ι → ℤ) (hn : Function.Injective n) (a : κ → V)
    (hα : ∀ θ k, α θ (a k) = turnFactor (n k) θ • a k) {k l : κ} (hkl : k ≠ l) :
    inner ℂ (a k) (a l) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_turnFactor_ne (hn.ne hkl)
  have h1 := (α θ).inner_map_map (a k) (a l)
  rw [hα, hα, inner_smul_left, inner_smul_right] at h1
  have hc : (starRingEnd ℂ) (turnFactor (n k) θ) = (turnFactor (n k) θ)⁻¹ := by
    rw [← Complex.inv_eq_conj (norm_turnFactor _ _)]
  rw [hc] at h1
  have h2 : ((turnFactor (n k) θ)⁻¹ * turnFactor (n l) θ - 1) * inner ℂ (a k) (a l) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc]; exact h1
  rcases mul_eq_zero.mp h2 with h | h
  · exfalso
    apply hθ
    have h3 := sub_eq_zero.mp h
    rw [inv_mul_eq_one₀ (turnFactor_ne_zero _ _)] at h3
    exact h3
  · exact h

/-- A convergent sum of multiples of parts that are orthogonal and not zero vanishes only if every
coefficient is zero: the independence used in ATG.07.T02 for a body of infinitely many parts. -/
theorem coefficients_zero_of_hasSum_zero (a : κ → V) (ha : ∀ k, a k ≠ 0)
    (horth : ∀ k l, k ≠ l → inner ℂ (a k) (a l) = 0) (c : κ → ℂ)
    (h : HasSum (fun k => c k • a k) 0) (j : κ) : c j = 0 := by
  have h1 := (innerSL ℂ (a j)).hasSum h
  simp only [innerSL_apply_apply, inner_zero_right, inner_smul_right] at h1
  have h2 : HasSum (fun k => c k * inner ℂ (a j) (a k)) (c j * inner ℂ (a j) (a j)) :=
    hasSum_single j fun k hk => by rw [horth j k (Ne.symm hk), mul_zero]
  have h3 := h2.unique h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd (inner_self_eq_zero.mp h) (ha j)

/-- ATG.07.T02 (1) for a body of any number of parts: in a space with an inner product that the turns
keep, a body that is a convergent sum of parts with different labels is left unchanged by a turn
exactly when the turn leaves unchanged every label of the lattice of the body. -/
theorem body_unchanged_iff_lattice_hasSum [DecidableEq ι] (α : (ι → ℝ) → V →ₗᵢ[ℂ] V)
    (n : κ → ι → ℤ) (hn : Function.Injective n) (a : κ → V) (ha : ∀ k, a k ≠ 0)
    (hα : ∀ θ k, α θ (a k) = turnFactor (n k) θ • a k) (body : V) (hbody : HasSum a body)
    (θ : ι → ℝ) :
    α θ body = body ↔ ∀ m ∈ AddSubgroup.closure (Set.range n), Fixes θ m := by
  have horth : ∀ k l, k ≠ l → inner ℂ (a k) (a l) = 0 := fun k l hkl =>
    parts_of_distinct_labels_orthogonal α n hn a hα hkl
  have hmap : HasSum (fun k => turnFactor (n k) θ • a k) (α θ body) := by
    have := (α θ).toContinuousLinearMap.hasSum hbody
    simpa [hα] using this
  rw [← unchanged_iff_lattice]
  constructor
  · rintro h m ⟨k, rfl⟩
    rw [← turnFactor_eq_one_iff]
    rw [h] at hmap
    have h1 : HasSum (fun k => (turnFactor (n k) θ - 1) • a k) 0 := by
      have := hmap.sub hbody
      simpa [sub_smul] using this
    exact sub_eq_zero.mp (coefficients_zero_of_hasSum_zero a ha horth _ h1 k)
  · intro h
    have h1 : (fun k => turnFactor (n k) θ • a k) = a := funext fun k => by
      rw [(turnFactor_eq_one_iff _ _).mpr (h _ ⟨k, rfl⟩), one_smul]
    rw [h1] at hmap
    exact hmap.unique hbody

/-- ATG.07.T02 (2) for a body of any number of parts: such a body is left unchanged up to a common
phase exactly when the turn leaves unchanged the differences of the labels. -/
theorem body_unchanged_up_to_phase_iff_hasSum [DecidableEq ι] (α : (ι → ℝ) → V →ₗᵢ[ℂ] V)
    (n : κ → ι → ℤ) (hn : Function.Injective n) (a : κ → V) (ha : ∀ k, a k ≠ 0)
    (hα : ∀ θ k, α θ (a k) = turnFactor (n k) θ • a k) (body : V) (hbody : HasSum a body)
    (θ : ι → ℝ) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ α θ body = c • body) ↔ ∀ k l, Fixes θ (n k - n l) := by
  have horth : ∀ k l, k ≠ l → inner ℂ (a k) (a l) = 0 := fun k l hkl =>
    parts_of_distinct_labels_orthogonal α n hn a hα hkl
  have hmap : HasSum (fun k => turnFactor (n k) θ • a k) (α θ body) := by
    have := (α θ).toContinuousLinearMap.hasSum hbody
    simpa [hα] using this
  constructor
  · rintro ⟨c, -, hc⟩ k l
    rw [hc] at hmap
    have h1 : HasSum (fun k => (turnFactor (n k) θ - c) • a k) 0 := by
      have := hmap.sub (hbody.const_smul c)
      simpa [sub_smul] using this
    have h2 : ∀ k, turnFactor (n k) θ = c := fun k =>
      sub_eq_zero.mp (coefficients_zero_of_hasSum_zero a ha horth _ h1 k)
    rw [← turnFactor_eq_one_iff, turnFactor_sub, h2 k, h2 l, div_self]
    rw [← h2 l]; exact turnFactor_ne_zero _ _
  · intro h
    rcases isEmpty_or_nonempty κ with he | ⟨⟨k0⟩⟩
    · have h0 : body = 0 := hbody.unique hasSum_empty
      exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨turnFactor (n k0) θ, norm_turnFactor _ _, ?_⟩
      have h1 : (fun k => turnFactor (n k) θ • a k) = fun k => turnFactor (n k0) θ • a k :=
        funext fun k => by
          have h1 := (turnFactor_eq_one_iff _ _).mpr (h k k0)
          rw [turnFactor_sub, div_eq_one_iff_eq (turnFactor_ne_zero _ _)] at h1
          rw [h1]
      rw [h1] at hmap
      exact hmap.unique (hbody.const_smul _)

end Hilbert

end Body

/-! ## ATG.07.T04: the determinants and the residues -/

/-- ATG.07.T04 (3): the three integer changes of description with the traces `-1`, `0`, `1` have the
determinant one. -/
theorem three_changes_det_one :
    (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two_of]

/-- ATG.07.T04 (4): the labels `-1`, `0`, `1` are a complete set of residues modulo three; every
integer is congruent to exactly one of them. -/
theorem labels_complete_residues (n : ℤ) :
    ∃! r : ℤ, (r = -1 ∨ r = 0 ∨ r = 1) ∧ (3 : ℤ) ∣ n - r := by
  obtain ⟨r, hr, hd⟩ := ArithmeticTensor.LightSenses.labels_residues n
  refine ⟨r, ⟨hr, hd⟩, ?_⟩
  rintro s ⟨hs, hsd⟩
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

/-- ATG.07.T04 (4): the labels `-1`, `0`, `1` lie in different classes modulo three. -/
theorem labels_incongruent_mod_three :
    ¬ (3 : ℤ) ∣ (-1) - 0 ∧ ¬ (3 : ℤ) ∣ 0 - 1 ∧ ¬ (3 : ℤ) ∣ (-1) - 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## ATG.08.T03, ATG.08.C02 (2): the limit of large size, and a body of any number of parts -/

open ArithmeticTensor.LightLabels in
/-- ATG.08.T03, the limit: as the size `R` grows, the field `(2/R) T_R` goes over into the
displacement in time; its component in time tends to one and its component along a place coordinate
to zero, at every time and place. -/
theorem displacement_limit (t r2 x : ℝ) :
    Tendsto (fun R : ℝ => 2 / R * Ht R t r2) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ => 2 / R * Hx R t x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  constructor
  · have h1 : Tendsto (fun R : ℝ => 1 + (t ^ 2 + r2) / R ^ 2) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Ht]; field_simp
  · have h1 : Tendsto (fun R : ℝ => 2 * (t * x) / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Hx]; field_simp

/-- ATG.08.C02 (2) for a body of any number of parts: a body is a sum, finite or not, of parts with
the labels `n k ≥ 2` and the amounts `N k ≥ 0` at the size `R = √(K / E)`, where the reading
`(R E + K / R) / 2` of the turn is the sum of the labels times the amounts. Then `E K ≥ 4 N²` for the
total amount `N`, with equality exactly when every part that is present has `n = 2`. -/
theorem least_size_of_parts_tsum {ι : Type*} {E K : ℝ} (hE : 0 < E) (hK : 0 < K) (n N : ι → ℝ)
    (hn : ∀ k, 2 ≤ n k) (hN : ∀ k, 0 ≤ N k) (hs : Summable fun k => n k * N k)
    (hread : (√(K / E) * E + K / √(K / E)) / 2 = ∑' k, n k * N k) :
    4 * (∑' k, N k) ^ 2 ≤ E * K ∧ (E * K = 4 * (∑' k, N k) ^ 2 ↔ ∀ k, N k ≠ 0 → n k = 2) := by
  have hsN : Summable N := Summable.of_nonneg_of_le hN (fun k => by nlinarith [hn k, hN k]) hs
  have hq : 0 < √(K / E) := Real.sqrt_pos.mpr (by positivity)
  have h2 : √(K / E) ^ 2 = K / E := Real.sq_sqrt (by positivity)
  have h3 : K / √(K / E) = √(K / E) * E := by
    rw [div_eq_iff hq.ne']
    have : K = K / E * E := by field_simp
    nlinarith
  rw [h3] at hread
  have hEK : E * K = (∑' k, n k * N k) ^ 2 := by
    rw [← hread, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero), mul_pow, h2]
    field_simp
  have hsd : Summable fun k => (n k - 2) * N k := by
    have := hs.sub (hsN.mul_left 2)
    refine this.congr fun k => by ring
  have hd : ∑' k, n k * N k - 2 * ∑' k, N k = ∑' k, (n k - 2) * N k := by
    rw [← tsum_mul_left, ← hs.tsum_sub (hsN.mul_left 2)]
    exact tsum_congr fun k => by ring
  have hterm : ∀ k, 0 ≤ (n k - 2) * N k := fun k => mul_nonneg (by linarith [hn k]) (hN k)
  have hd0 : 0 ≤ ∑' k, (n k - 2) * N k := tsum_nonneg hterm
  have hNs : 0 ≤ ∑' k, N k := tsum_nonneg hN
  refine ⟨by rw [hEK]; nlinarith, ?_⟩
  rw [hEK]
  constructor
  · intro heq k hk
    have hz : ∑' k, (n k - 2) * N k = 0 := by nlinarith
    have hz' : HasSum (fun k => (n k - 2) * N k) 0 := hz ▸ hsd.hasSum
    have := congrFun ((hasSum_zero_iff_of_nonneg hterm).mp hz') k
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hk
  · intro hall
    have hz : ∑' k, (n k - 2) * N k = 0 := by
      have : (fun k => (n k - 2) * N k) = fun _ => 0 := funext fun k => by
        by_cases hk : N k = 0
        · rw [hk, mul_zero]
        · rw [hall k hk, sub_self, zero_mul]
      rw [this, tsum_zero]
    have : ∑' k, n k * N k = 2 * ∑' k, N k := by linarith
    rw [this]; ring

/-! ## ATG.09.C01: the matrix of the links, and a closed scale direction of a length -/

section Links

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ATG.09.C01: the matrix of a set of links with the weights `c i j` between its points and the
weights `out i` of the links that lead out of it. -/
noncomputable def linksMatrix (c : ι → ι → ℝ) (out : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then out i + ∑ k, (if k = i then 0 else c i k) else -c i j

/-- ATG.09.C01 (2): the sum of a row of the matrix of the links is the weight of the links that lead
out at that point. -/
theorem links_matrix_row_sums (c : ι → ι → ℝ) (out : ι → ℝ) (i : ι) :
    ∑ j, linksMatrix c out i j = out i := by
  have h1 : ∀ j, linksMatrix c out i j
      = (if j = i then out i + ∑ k, (if k = i then 0 else c i k) else 0)
        - (if j = i then 0 else c i j) := by
    intro j
    unfold linksMatrix
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- ATG.09.C01 (2): the matrix of a set of links that is connected and open, with symmetric weights
that are not negative, is positive. -/
theorem links_matrix_positive (c : ι → ι → ℝ) (out : ι → ℝ) (hc : ∀ i j, c i j = c j i)
    (hc0 : ∀ i j, 0 ≤ c i j) (hout : ∀ i, 0 ≤ out i) (hopen : ∃ i, 0 < out i)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < c i j) i j) :
    ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ linksMatrix c out *ᵥ v := by
  have hoffv : ∀ i j, i ≠ j → linksMatrix c out i j = -c i j := fun i j h => by
    simp [linksMatrix, h]
  refine open_connected_links_positive (linksMatrix c out) ?_ ?_ ?_ ?_ ?_
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [hoffv i j h, hoffv j i (Ne.symm h), hc]
  · intro i j h
    rw [hoffv i j h]
    exact neg_nonpos.mpr (hc0 i j)
  · intro i
    rw [links_matrix_row_sums]; exact hout i
  · obtain ⟨i, hi⟩ := hopen
    exact ⟨i, by rw [links_matrix_row_sums]; exact hi⟩
  · intro i j
    have h := hconn i j
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b d _ hbc ih =>
      by_cases hbd : b = d
      · subst hbd; exact ih
      · refine ih.tail ?_
        rw [hoffv d b (Ne.symm hbd), hc]
        exact neg_neg_of_pos hbc

end Links

/-- ATG.09.C01 (3) for a closed scale direction of the length `L`: with positive weights `e` of the
links along the scale, a mode `f` of the period `L` is without stiffness, `(e f')' = 0`, exactly when it
is constant along the scale. -/
theorem closed_scale_constant_mode {L : ℝ} (hL : 0 < L) (e : ℝ → ℝ) (he : ∀ σ, 0 < e σ)
    (f f' : ℝ → ℝ) (hf : ∀ σ, HasDerivAt f (f' σ) σ) (hper : Function.Periodic f L) :
    (∀ σ, HasDerivAt (fun τ => e τ * f' τ) 0 σ) ↔ ∀ σ τ, f σ = f τ := by
  have hderiv : ∀ σ, deriv f σ = f' σ := fun σ => (hf σ).deriv
  have hdiff : Differentiable ℝ f := fun σ => (hf σ).differentiableAt
  constructor
  · intro h
    have hc : ∀ σ, e σ * f' σ = e 0 * f' 0 :=
      fun σ => is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) σ 0
    have hf' : ∀ σ, f' σ = e 0 * f' 0 / e σ := fun σ => by
      rw [← hc σ, mul_div_cancel_left₀ _ (he σ).ne']
    have h0 : e 0 * f' 0 = 0 := by
      rcases lt_trichotomy (e 0 * f' 0) 0 with hneg | hz | hpos
      · exfalso
        have hanti : StrictAnti f := strictAnti_of_deriv_neg fun σ => by
          rw [hderiv, hf']; exact div_neg_of_neg_of_pos hneg (he σ)
        have := hanti hL
        rw [← zero_add L, hper 0] at this
        exact lt_irrefl _ this
      · exact hz
      · exfalso
        have hmono : StrictMono f := strictMono_of_deriv_pos fun σ => by
          rw [hderiv, hf']; exact div_pos hpos (he σ)
        have := hmono hL
        rw [← zero_add L, hper 0] at this
        exact lt_irrefl _ this
    exact is_const_of_deriv_eq_zero hdiff fun σ => by rw [hderiv, hf', h0, zero_div]
  · intro h σ
    have hz : ∀ τ, f' τ = 0 := fun τ => by
      have h1 : f = fun _ => f 0 := funext fun x => h x 0
      have h2 : HasDerivAt f 0 τ := by rw [h1]; exact hasDerivAt_const τ (f 0)
      exact (hf τ).unique h2
    have : (fun τ => e τ * f' τ) = fun _ => (0 : ℝ) := funext fun τ => by rw [hz, mul_zero]
    rw [this]
    exact hasDerivAt_const σ 0

/-! ## ATG.09.C04: the sum over the kinds, and the least conversion -/

/-- ATG.09.C04 (2), with the sum over the kinds: let there be `x i` carriers and `y i` carriers of the
opposite charge of the three kinds with the charges `2/3`, `-1/3`, `-1`, and `m` neutral parts of the
odd kind. If the number of all parts of the odd kind is even and the total charge is zero, the net
numbers `a`, `b`, `c` satisfy `a + b ≡ 3 (c + m)` modulo six and `a ≡ m` modulo two. -/
theorem conversion_of_light_counts (x y : Fin 3 → ℕ) (m : ℕ)
    (hparts : Even (∑ i, (x i + y i) + m))
    (hcharge : (2 / 3 : ℚ) * ((x 0 : ℚ) - y 0) + (-1 / 3 : ℚ) * ((x 1 : ℚ) - y 1)
      + (-1 : ℚ) * ((x 2 : ℚ) - y 2) = 0) :
    (6 : ℤ) ∣ ((x 0 : ℤ) - y 0) + ((x 1 : ℤ) - y 1) - 3 * (((x 2 : ℤ) - y 2) + m) ∧
      (2 : ℤ) ∣ ((x 0 : ℤ) - y 0) - m := by
  have hQ : 2 * ((x 0 : ℤ) - y 0) - ((x 1 : ℤ) - y 1) - 3 * ((x 2 : ℤ) - y 2) = 0 := by
    have : (2 * ((x 0 : ℚ) - y 0) - ((x 1 : ℚ) - y 1) - 3 * ((x 2 : ℚ) - y 2)) = 0 := by
      linear_combination 3 * hcharge
    exact_mod_cast this
  have hp : Even (((x 0 : ℤ) - y 0) + ((x 1 : ℤ) - y 1) + ((x 2 : ℤ) - y 2) + m) := by
    rw [Fin.sum_univ_three] at hparts
    obtain ⟨k, hk⟩ := hparts
    exact ⟨(k : ℤ) - y 0 - y 1 - y 2, by omega⟩
  exact ArithmeticTensor.Conversion.net_number_general hQ hp

/-- ATG.09.C04 (1), the least conversion: a conversion of light into at least one carrier of charge
and no neutral part of the odd kind, with an even number of parts and the total charge zero, has at
least two carriers; two carriers have opposite charges; and two carriers of opposite charge satisfy
the conditions. -/
theorem least_conversion_into_charge :
    (∀ (k : ℕ) (q : Fin k → ℚ), 0 < k → (∀ i, q i ≠ 0) → ∑ i, q i = 0 → Even k → 2 ≤ k) ∧
      (∀ q : Fin 2 → ℚ, ∑ i, q i = 0 → q 1 = -q 0) ∧
      ∀ e : ℚ, e ≠ 0 → ∃ q : Fin 2 → ℚ, (∀ i, q i ≠ 0) ∧ ∑ i, q i = 0 ∧ q 1 = -q 0 := by
  refine ⟨fun k q hk _ _ he => ?_, fun q h => ?_, fun e he => ⟨![e, -e], ?_, ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := he; omega
  · rw [Fin.sum_univ_two] at h; linarith
  · intro i; fin_cases i <;> simp [he]
  · simp
  · simp

/-! ## ATG.10.C01: positive orders, the index and the least order -/

/-- ATG.10.C01 (2): a positive order `h` with `g ∣ h` and `h ≡ 1` modulo `k`, and likewise one with
`h ≡ -1`, exists exactly when `g` and `k` have no common factor. -/
theorem positive_order_exists_iff (g k : ℕ) (hg : 0 < g) (hk : 0 < k) :
    ((∃ h : ℤ, 0 < h ∧ (g : ℤ) ∣ h ∧ (k : ℤ) ∣ h - 1) ↔ Nat.Coprime g k) ∧
      ((∃ h : ℤ, 0 < h ∧ (g : ℤ) ∣ h ∧ (k : ℤ) ∣ h + 1) ↔ Nat.Coprime g k) := by
  have hgk : (0 : ℤ) < (g : ℤ) * k := by positivity
  have shift : ∀ m : ℤ, 0 < m + (g : ℤ) * k * (|m| + 1) := by
    intro m
    have h1 : (|m| + 1) ≤ (g : ℤ) * k * (|m| + 1) := by
      have : (1 : ℤ) ≤ (g : ℤ) * k := hgk
      nlinarith [abs_nonneg m]
    have := neg_abs_le m
    linarith
  constructor
  · rw [← Nat.isCoprime_iff_coprime, ← ArithmeticTensor.LightMaterialsProblems.mean_field_iff]
    constructor
    · rintro ⟨h, -, h1, h2⟩; exact ⟨h, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      refine ⟨m + (g : ℤ) * k * (|m| + 1), shift m, ?_, ?_⟩
      · exact dvd_add h1 ⟨k * (|m| + 1), by ring⟩
      · have : m + (g : ℤ) * k * (|m| + 1) - 1 = (m - 1) + (k : ℤ) * (g * (|m| + 1)) := by ring
        rw [this]; exact dvd_add h2 ⟨_, rfl⟩
  · rw [← Nat.isCoprime_iff_coprime, ← ArithmeticTensor.LightMaterialsProblems.mean_field_other_sense]
    constructor
    · rintro ⟨h, -, h1, h2⟩; exact ⟨h, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      refine ⟨m + (g : ℤ) * k * (|m| + 1), shift m, ?_, ?_⟩
      · exact dvd_add h1 ⟨k * (|m| + 1), by ring⟩
      · have : m + (g : ℤ) * k * (|m| + 1) + 1 = (m + 1) + (k : ℤ) * (g * (|m| + 1)) := by ring
        rw [this]; exact dvd_add h2 ⟨_, rfl⟩

/-- ATG.10.C01 (2), the index: the sum of the lattice `ℤ (g, g)` of the pump and the lattice
`{0} × kℤ` of the material has the index `g k` in `ℤ²`. -/
theorem pump_material_lattice_index (g k : ℕ) [NeZero g] [NeZero k] :
    (AddSubgroup.zmultiples (((g : ℤ), (g : ℤ)) : ℤ × ℤ)
      ⊔ AddSubgroup.zmultiples (((0 : ℤ), (k : ℤ)) : ℤ × ℤ)).index = g * k := by
  set φ : ℤ × ℤ →+ ZMod g × ZMod k :=
    ((Int.castAddHom (ZMod g)).comp (AddMonoidHom.fst ℤ ℤ)).prod
      ((Int.castAddHom (ZMod k)).comp (AddMonoidHom.snd ℤ ℤ - AddMonoidHom.fst ℤ ℤ)) with hφ
  have hφv : ∀ v : ℤ × ℤ, φ v = ((v.1 : ZMod g), ((v.2 - v.1 : ℤ) : ZMod k)) := fun v => rfl
  have hker : ∀ v : ℤ × ℤ, v ∈ φ.ker ↔ (g : ℤ) ∣ v.1 ∧ (k : ℤ) ∣ v.2 - v.1 := fun v => by
    rw [AddMonoidHom.mem_ker, hφv, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcl : AddSubgroup.zmultiples (((g : ℤ), (g : ℤ)) : ℤ × ℤ)
      ⊔ AddSubgroup.zmultiples (((0 : ℤ), (k : ℤ)) : ℤ × ℤ) = φ.ker := by
    apply le_antisymm
    · rw [sup_le_iff, AddSubgroup.zmultiples_le, AddSubgroup.zmultiples_le, hker, hker]
      exact ⟨⟨dvd_rfl, by simp⟩, ⟨dvd_zero _, by simp⟩⟩
    · rintro ⟨h, s⟩ hv
      obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (hker _).mp hv
      dsimp only at ha hc
      rw [AddSubgroup.mem_sup]
      refine ⟨a • ((g : ℤ), (g : ℤ)), AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _,
        c • ((0 : ℤ), (k : ℤ)), AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _, ?_⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor
      · rw [ha]; ring
      · linear_combination (-1 : ℤ) * hc - ha
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨((a.val : ℤ), (a.val : ℤ) + b.val), ?_⟩
    rw [hφv]; simp
  rw [hcl, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- ATG.10.C01 (4): for `k` one of `2, 3, 4, 6` and `g` prime to `k`, the order `g` is permitted,
`g ≡ 1` or `g ≡ -1` modulo `k`, and no positive order divisible by `g` is smaller. -/
theorem least_order_permitted (g k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6)
    (hgk : Nat.Coprime g k) :
    ((k : ℤ) ∣ (g : ℤ) - 1 ∨ (k : ℤ) ∣ (g : ℤ) + 1) ∧
      ∀ h : ℤ, 0 < h → (g : ℤ) ∣ h → (g : ℤ) ≤ h := by
  refine ⟨?_, fun h hh hd => Int.le_of_dvd hh hd⟩
  have h2 : 2 ∣ k → ¬ 2 ∣ g := fun h2k h2g => by
    have := Nat.dvd_gcd h2g h2k
    rw [Nat.Coprime.gcd_eq_one hgk] at this
    omega
  have h3 : 3 ∣ k → ¬ 3 ∣ g := fun h3k h3g => by
    have := Nat.dvd_gcd h3g h3k
    rw [Nat.Coprime.gcd_eq_one hgk] at this
    omega
  rcases hk with rfl | rfl | rfl | rfl
  · have := h2 (by norm_num); omega
  · have := h3 (by norm_num); omega
  · have := h2 (by norm_num); omega
  · have a2 : g % 2 = 1 := by have := h2 (by norm_num); omega
    have a3 : g % 3 ≠ 0 := by have := h3 (by norm_num); omega
    have a6 : g % 6 = 1 ∨ g % 6 = 5 := by omega
    rcases a6 with a6 | a6
    · left; omega
    · right; omega

/-! ## ATG.10.T07 (1), ATG.10.T08: a network of conversions, and the phase of a pulse -/

/-- ATG.10.T07: the rows of the matrix `C` of the conversions for `m + 1` lines, numbered from zero:
the conversions `1 + j → j + 1`, and the conversion of the pump into one part of the first line and two
of the last. -/
def networkRows (m : ℕ) : Set (Fin (m + 1) → ℤ) :=
  {r | (∃ i : Fin m, r = -Pi.single 0 1 - Pi.single i.castSucc 1 + Pi.single i.succ 1) ∨
    r = Pi.single 0 1 + 2 • Pi.single (Fin.last m) 1}

/-- ATG.10.T07 (1) for every number `m + 1 ≥ 1` of lines: the class `∑_j j x_j` modulo
`2 (m + 1) + 1`, the lines being counted from one, is a homomorphism onto the integers modulo
`2 (m + 1) + 1` whose kernel is the lattice of the rows; the amounts modulo this lattice form a cyclic
group of this order. -/
theorem network_class_every_m (m : ℕ) :
    ∃ φ : (Fin (m + 1) → ℤ) →+ ZMod (2 * m + 3),
      (∀ x, φ x = ((∑ i : Fin (m + 1), (((i : ℕ) : ℤ) + 1) * x i : ℤ) : ZMod (2 * m + 3))) ∧
      Function.Surjective φ ∧ φ.ker = AddSubgroup.closure (networkRows m) ∧
      (AddSubgroup.closure (networkRows m)).index = 2 * m + 3 := by
  set ψ : (Fin (m + 1) → ℤ) →+ ℤ :=
    ∑ i : Fin (m + 1), (((i : ℕ) : ℤ) + 1) • Pi.evalAddMonoidHom (fun _ => ℤ) i with hψ
  have hψv : ∀ x, ψ x = ∑ i : Fin (m + 1), (((i : ℕ) : ℤ) + 1) * x i := fun x => by
    simp [hψ, AddMonoidHom.finsetSum_apply]
  have hψs : ∀ j : Fin (m + 1), ψ (Pi.single j 1) = ((j : ℕ) : ℤ) + 1 := fun j => by
    rw [hψv, Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  set φ : (Fin (m + 1) → ℤ) →+ ZMod (2 * m + 3) := (Int.castAddHom _).comp ψ with hφ
  have hφv : ∀ x, φ x = ((∑ i : Fin (m + 1), (((i : ℕ) : ℤ) + 1) * x i : ℤ) : ZMod (2 * m + 3)) := fun x => by
    rw [← hψv]; rfl
  have hker : ∀ x, x ∈ φ.ker ↔ ((2 * m + 3 : ℕ) : ℤ) ∣ ψ x := fun x => by
    rw [AddMonoidHom.mem_ker]
    change ((ψ x : ℤ) : ZMod (2 * m + 3)) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  set L := AddSubgroup.closure (networkRows m) with hL
  have hstep : ∀ i : Fin m,
      (-Pi.single 0 1 - Pi.single i.castSucc 1 + Pi.single i.succ 1 : Fin (m + 1) → ℤ) ∈ L :=
    fun i => AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have hlast : (Pi.single 0 1 + 2 • Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ) ∈ L :=
    AddSubgroup.subset_closure (Or.inr rfl)
  have hbase : ∀ i : Fin (m + 1),
      (Pi.single i 1 - (((i : ℕ) : ℤ) + 1) • Pi.single 0 1 : Fin (m + 1) → ℤ) ∈ L := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := L.add_mem (hstep i) ih
      convert this using 1
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      module
  have hmod : ((2 * m + 3 : ℕ) : ℤ) • (Pi.single 0 1 : Fin (m + 1) → ℤ) ∈ L := by
    have := L.sub_mem hlast (L.zsmul_mem (hbase (Fin.last m)) 2)
    convert this using 1
    simp only [Fin.val_last]
    push_cast
    module
  have hle : φ.ker = L := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t, ht⟩ := (hker x).mp hx
      have hx' : x = ∑ i : Fin (m + 1), x i • (Pi.single i 1 - (((i : ℕ) : ℤ) + 1) • Pi.single 0 1 : Fin (m + 1) → ℤ)
          + t • (((2 * m + 3 : ℕ) : ℤ) • (Pi.single 0 1 : Fin (m + 1) → ℤ)) := by
        have e1 : ∑ i, x i • (Pi.single i 1 : Fin (m + 1) → ℤ) = x := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        have e2 : ∑ i : Fin (m + 1), x i • ((((i : ℕ) : ℤ) + 1) • (Pi.single 0 1 : Fin (m + 1) → ℤ))
            = ψ x • (Pi.single 0 1 : Fin (m + 1) → ℤ) := by
          rw [hψv, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [e1, e2, ht, smul_smul, mul_comm t]; abel
      rw [hx']
      exact L.add_mem (sum_mem fun i _ => L.zsmul_mem (hbase i) _) (L.zsmul_mem hmod _)
    · rw [hL, AddSubgroup.closure_le]
      rintro r (⟨i, rfl⟩ | rfl)
      · rw [SetLike.mem_coe, hker]
        simp only [map_add, map_sub, map_neg, hψs]
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
        exact ⟨0, by push_cast; ring⟩
      · rw [SetLike.mem_coe, hker]
        simp only [map_add, map_nsmul, hψs]
        simp only [Fin.val_last, Fin.val_zero]
        push_cast
        exact ⟨1, by ring⟩
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c.val : ℤ) • Pi.single 0 1, ?_⟩
    rw [hφ, AddMonoidHom.comp_apply, map_zsmul, hψs]
    simp
  refine ⟨φ, hφv, hsurj, hle, ?_⟩
  rw [← hle, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_zmod]

/-- ATG.10.T08: a turn about the axis by `θ` multiplies a pulse of the turn label `j` by
`e^{2πi jθ}`, so that a displacement of the phase acts as a turn. If a reading is unchanged by the
returns of a material of the order `k`, the turns by the multiples of `1/k`, it is unchanged when the
phase of the pulse is displaced by a multiple of `gcd(j,k)/k` of a turn. -/
theorem pulse_phase_displacement {V X : Type*} [AddCommGroup V] [Module ℂ V] (j k : ℤ) (hk : k ≠ 0)
    (α : ℝ → V → V) (ψ : V)
    (hα : ∀ θ : ℝ, α θ ψ = Complex.exp (2 * Real.pi * Complex.I * ((j * θ : ℝ) : ℂ)) • ψ)
    (R : V → X) (hR : ∀ n : ℤ, R (α (n / k) ψ) = R ψ) (t : ℤ) :
    R (Complex.exp (2 * Real.pi * Complex.I * ((t * (Int.gcd j k : ℤ) / k : ℝ) : ℂ)) • ψ) = R ψ := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hb : ((Int.gcd j k : ℤ) : ℝ) = j * Int.gcdA j k + k * Int.gcdB j k := by
    exact_mod_cast Int.gcd_eq_gcd_ab j k
  rw [← hR (t * Int.gcdA j k), hα]
  congr 2
  have e : ((t * (Int.gcd j k : ℤ) / k : ℝ) : ℂ)
      = ((j * ((t * Int.gcdA j k : ℤ) / k) : ℝ) : ℂ) + ((t * Int.gcdB j k : ℤ) : ℂ) := by
    rw [hb]
    push_cast
    field_simp
  rw [e, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((t * Int.gcdB j k : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨t * Int.gcdB j k, by ring⟩
  rw [h1, mul_one]

end ArithmeticTensor.CoverageFurther
