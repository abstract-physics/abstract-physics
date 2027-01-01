import Mathlib

/-!
# Confinement and occupation counts

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

/-- The cost of one reciprocal block against the reference: `‖diag (e^s, e^{−s}) − I‖²` is at least
`(e^{|s|} − 1)²`. -/
theorem deformation_cost_lower (s : ℝ) :
    (Real.exp |s| - 1) ^ 2 ≤ (Real.exp s - 1) ^ 2 + (Real.exp (-s) - 1) ^ 2 := by
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; nlinarith [sq_nonneg (Real.exp (-s) - 1)]
  · rw [h]; nlinarith [sq_nonneg (Real.exp s - 1)]

/-- In any dimension `D ≥ 1` some coordinate is at least the norm over `√D`. -/
theorem max_coordinate_lower (D : ℕ) (hD : 0 < D) (s : EuclideanSpace ℝ (Fin D)) :
    ∃ i, ‖s‖ / Real.sqrt D ≤ |s i| := by
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |s j|) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : ‖s‖ ^ 2 ≤ D * |s i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖s j‖ ^ 2 ≤ ∑ _j : Fin D, |s i| ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
      _ = D * |s i| ^ 2 := by simp
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hD')]
  have h2 : ‖s‖ ^ 2 ≤ (|s i| * Real.sqrt D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD'.le]; linarith
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- The lower bound of the cost of deformation generated from scale: with coefficients `c_i ≥ c ≥ 0`,
`Σ c_i ‖F_i − I‖² ≥ c (e^{|s| / √D} − 1)²`, a bound that depends on `|s|` alone (for `c > 0` it tends to
infinity with `|s|`, uniformly in the direction; for `c = 0` the statement is empty). The squares are
written out; the matrix and its norm do not appear. -/
theorem deformation_potential_lower (D : ℕ) (hD : 0 < D) (c : Fin D → ℝ) (cmin : ℝ) (hc0 : 0 ≤ cmin)
    (hc : ∀ i, cmin ≤ c i) (s : EuclideanSpace ℝ (Fin D)) :
    cmin * (Real.exp (‖s‖ / Real.sqrt D) - 1) ^ 2
      ≤ ∑ i, c i * ((Real.exp (s i) - 1) ^ 2 + (Real.exp (-(s i)) - 1) ^ 2) := by
  obtain ⟨i, hi⟩ := max_coordinate_lower D hD s
  have hterm : ∀ j, 0 ≤ c j * ((Real.exp (s j) - 1) ^ 2 + (Real.exp (-(s j)) - 1) ^ 2) := fun j =>
    mul_nonneg (le_trans hc0 (hc j)) (by positivity)
  have h1 : c i * ((Real.exp (s i) - 1) ^ 2 + (Real.exp (-(s i)) - 1) ^ 2)
      ≤ ∑ j, c j * ((Real.exp (s j) - 1) ^ 2 + (Real.exp (-(s j)) - 1) ^ 2) :=
    Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  have h2 : (Real.exp (‖s‖ / Real.sqrt D) - 1) ^ 2 ≤ (Real.exp |s i| - 1) ^ 2 := by
    have ha : 0 ≤ Real.exp (‖s‖ / Real.sqrt D) - 1 := by
      have : (1 : ℝ) ≤ Real.exp (‖s‖ / Real.sqrt D) := Real.one_le_exp (by positivity)
      linarith
    have hb : Real.exp (‖s‖ / Real.sqrt D) - 1 ≤ Real.exp |s i| - 1 := by
      have := Real.exp_le_exp.mpr hi
      linarith
    exact pow_le_pow_left₀ ha hb 2
  calc cmin * (Real.exp (‖s‖ / Real.sqrt D) - 1) ^ 2
      ≤ c i * (Real.exp |s i| - 1) ^ 2 :=
        mul_le_mul (hc i) h2 (sq_nonneg _) (le_trans hc0 (hc i))
    _ ≤ c i * ((Real.exp (s i) - 1) ^ 2 + (Real.exp (-(s i)) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (deformation_cost_lower (s i)) (le_trans hc0 (hc i))
    _ ≤ _ := h1

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α]

/-- The uniform tail estimate: where the potential is at least `b > 0` on a set, the mass there is at
most the potential energy over `b`. -/
theorem tail_mass_le (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (V f : α → ℝ) (b : ℝ)
    (hb : 0 < b) (hV : ∀ x ∈ S, b ≤ V x) (hV0 : ∀ x, 0 ≤ V x) (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x => V x * f x) μ) (hfS : IntegrableOn f S μ) :
    ∫ x in S, f x ∂μ ≤ (∫ x, V x * f x ∂μ) / b := by
  rw [le_div_iff₀ hb]
  calc (∫ x in S, f x ∂μ) * b = ∫ x in S, b * f x ∂μ := by
        rw [integral_const_mul, mul_comm]
    _ ≤ ∫ x in S, V x * f x ∂μ := by
        apply setIntegral_mono_on (hfS.const_mul b) hint.integrableOn hS
        intro x hx
        exact mul_le_mul_of_nonneg_right (hV x hx) (hf x)
    _ ≤ ∫ x, V x * f x ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall (fun x => mul_nonneg (hV0 x) (hf x)))

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

/-- The counting bound for independent modes: with positive costs `ε_j` on finitely many modes, the
occupations of total cost at most `E` number at most `∏ (1 + ⌊E / ε_j⌋)`. -/
theorem occupation_count_bound {J : Type*} [Fintype J] [DecidableEq J] (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (E : ℝ) :
    Set.ncard {n : J → ℕ | ∑ j, ε j * n j ≤ E} ≤ ∏ j, (1 + ⌊E / ε j⌋₊) := by
  have hsub : {n : J → ℕ | ∑ j, ε j * n j ≤ E}
      ⊆ ((Fintype.piFinset fun j => Finset.range (1 + ⌊E / ε j⌋₊) : Finset (J → ℕ)) : Set (J → ℕ)) := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro j
    have h1 : ε j * n j ≤ ∑ i, ε i * n i :=
      Finset.single_le_sum (f := fun i => ε i * (n i : ℝ))
        (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
    have h2 : (n j : ℝ) ≤ E / ε j := by
      rw [le_div_iff₀ (hε j)]; linarith
    have := Nat.le_floor h2
    omega
  calc Set.ncard {n : J → ℕ | ∑ j, ε j * n j ≤ E}
      ≤ Set.ncard ((Fintype.piFinset fun j => Finset.range (1 + ⌊E / ε j⌋₊) : Finset (J → ℕ)) : Set (J → ℕ)) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ∏ j, (1 + ⌊E / ε j⌋₊) := by
        rw [Set.ncard_coe_finset, Fintype.card_piFinset]
        simp

/-- The set of occupations of total cost at most `E` is finite (so that the count above is a count). -/
theorem occupation_count_finite {J : Type*} [Fintype J] [DecidableEq J] (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (E : ℝ) : {n : J → ℕ | ∑ j, ε j * n j ≤ E}.Finite := by
  apply (Finset.finite_toSet (Fintype.piFinset fun j => Finset.range (1 + ⌊E / ε j⌋₊))).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  intro j
  have h1 : ε j * n j ≤ ∑ i, ε i * n i :=
    Finset.single_le_sum (f := fun i => ε i * (n i : ℝ))
      (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
  have h2 : (n j : ℝ) ≤ E / ε j := by
    rw [le_div_iff₀ (hε j)]; linarith
  have := Nat.le_floor h2
  omega

/-- The converse: if infinitely many modes cost at most `E`, infinitely many occupations (the single
excitations) have total cost at most `E`. -/
theorem single_excitations_infinite {ι : Type*} (ε : ι → ℝ) (E : ℝ) (h : {j | ε j ≤ E}.Infinite) :
    {n : ι →₀ ℕ | (n.sum fun j k => ε j * k) ≤ E}.Infinite := by
  have hinj : Function.Injective (fun j : ι => Finsupp.single j 1) := Finsupp.single_left_injective one_ne_zero
  apply (h.image hinj.injOn).mono
  rintro _ ⟨j, hj, rfl⟩
  simp only [Set.mem_ofPred_eq] at hj ⊢
  rw [Finsupp.sum_single_index (by simp)]
  simpa using hj

/-- Infinitely many modes: if only finitely many modes cost at most `E`, the finitely supported
occupations of total cost at most `E` are finitely many (the theory's statement of local
finiteness). -/
theorem occupation_finite_of_finite_window {ι : Type*} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j) (E : ℝ)
    (hJ : {j | ε j ≤ E}.Finite) :
    {n : ι →₀ ℕ | (n.sum fun j k => ε j * k) ≤ E}.Finite := by
  classical
  set J : Finset ι := hJ.toFinset with hJdef
  -- every such occupation has support in `J` and values at most `⌊E / ε j⌋`
  have key : ∀ n ∈ {n : ι →₀ ℕ | (n.sum fun j k => ε j * k) ≤ E},
      n.support ⊆ J ∧ ∀ j, n j ≤ ⌊E / ε j⌋₊ := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    have hterm : ∀ j, ε j * n j ≤ E := by
      intro j
      by_cases hj : j ∈ n.support
      · have : ε j * n j ≤ n.sum fun j k => ε j * (k : ℝ) :=
          Finset.single_le_sum (f := fun i => ε i * (n i : ℝ))
            (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)) hj
        linarith
      · have h0 : n j = 0 := Finsupp.notMem_support_iff.mp hj
        have hE : 0 ≤ E := by
          have : (0 : ℝ) ≤ n.sum fun j k => ε j * (k : ℝ) :=
            Finset.sum_nonneg (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _))
          linarith
        simp [h0, hE]
    constructor
    · intro j hj
      have hpos : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have h1 : ε j * 1 ≤ ε j * n j := by
        apply mul_le_mul_of_nonneg_left _ (hε j).le
        exact_mod_cast hpos
      rw [hJdef, Set.Finite.mem_toFinset]
      simp only [Set.mem_ofPred_eq]
      linarith [hterm j]
    · intro j
      apply Nat.le_floor
      rw [le_div_iff₀ (hε j)]
      linarith [hterm j, mul_comm (ε j) (n j : ℝ)]
  -- the occupations with support in `J` and bounded values are finitely many
  have hfin : {n : ι →₀ ℕ | n.support ⊆ J ∧ ∀ j, n j ≤ ⌊E / ε j⌋₊}.Finite := by
    have hinj : Set.InjOn (fun n : ι →₀ ℕ => fun j : J => n j) {n : ι →₀ ℕ | n.support ⊆ J ∧ ∀ j, n j ≤ ⌊E / ε j⌋₊} := by
      intro n hn m hm hnm
      ext j
      by_cases hj : j ∈ J
      · exact congrFun hnm ⟨j, hj⟩
      · have hn0 : n j = 0 := Finsupp.notMem_support_iff.mp (fun h => hj (hn.1 h))
        have hm0 : m j = 0 := Finsupp.notMem_support_iff.mp (fun h => hj (hm.1 h))
        rw [hn0, hm0]
    refine Set.Finite.of_finite_image ?_ hinj
    apply (Finset.finite_toSet (Fintype.piFinset fun j : J => Finset.range (1 + ⌊E / ε j⌋₊))).subset
    rintro _ ⟨n, hn, rfl⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro j
    have := hn.2 j
    omega
  exact hfin.subset (fun n hn => key n hn)

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Transport of levels under an affine change: if `H_b = c M H_a M⁻¹ + d`, an eigenvector `v` of `H_a`
at `λ` goes to the eigenvector `M v` of `H_b` at `c λ + d`. -/
theorem affine_transport_eigen (Ha M Mi : V →ₗ[K] V) (hM : Mi ∘ₗ M = LinearMap.id) (c d lam : K) (v : V)
    (hv : Ha v = lam • v) :
    ((c • (M ∘ₗ Ha ∘ₗ Mi) + d • LinearMap.id : V →ₗ[K] V)) (M v) = (c * lam + d) • M v := by
  have e : Mi (M v) = v := by
    have := congrArg (fun f : V →ₗ[K] V => f v) hM
    simpa using this
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, e, hv,
    map_smul]
  rw [add_smul, mul_smul]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α]

/-- A sum of measures each absolutely continuous with respect to one measure is absolutely continuous
with respect to it: channels of continuous type add to a continuous type. (A restatement of the
library's lemma, which needs no countability.) -/
theorem sum_absolutelyContinuous {ι : Type*} (μ : ι → Measure α) (ν : Measure α)
    (h : ∀ n, μ n ≪ ν) : Measure.sum μ ≪ ν :=
  Measure.absolutelyContinuous_sum_left h

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

/-- The kernel of the time average tends to nought off the diagonal. -/
theorem sinc_kernel_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun T : ℝ => Real.sinc (T * x)) atTop (𝓝 0) := by
  have hb : ∀ T : ℝ, 0 < T → |Real.sinc (T * x)| ≤ |x|⁻¹ * T⁻¹ := by
    intro T hT
    have hTx : T * x ≠ 0 := mul_ne_zero hT.ne' hx
    rw [Real.sinc_of_ne_zero hTx, abs_div]
    calc |Real.sin (T * x)| / |T * x| ≤ 1 / |T * x| := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = |x|⁻¹ * T⁻¹ := by
          rw [abs_mul, abs_of_pos hT]; field_simp
  have hlim : Tendsto (fun T : ℝ => |x|⁻¹ * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (|x|⁻¹))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun T => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact hb T hT

/-- The limit of the time average for a finite measure on pairs of energies: the integral of the kernel
`sinc (T (E − E'))` tends to the mass of the diagonal `E = E'` (for the product of the measure of a state
with itself: the sum of the squared atomic weights). -/
theorem time_average_limit (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Tendsto (fun T : ℝ => ∫ p, Real.sinc (T * (p.1 - p.2)) ∂μ) atTop
      (𝓝 (∫ p, (if p.1 = p.2 then (1 : ℝ) else 0) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun T =>
      (Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable
  · exact Eventually.of_forall fun T => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one _
  · exact integrable_const 1
  · refine Eventually.of_forall fun p => ?_
    by_cases h : p.1 = p.2
    · simp [h]
    · have hx : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr h
      simpa [h] using sinc_kernel_tendsto (p.1 - p.2) hx

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open MeasureTheory Filter Topology

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared distance of a state from its image under conjugation by a unitary:
`Tr [(S − U S U†)† (S − U S U†)] = 2 Tr S² − 2 Tr (S · U S U†)`. For a projector of rank one this is
`2 − 2 |⟨ψ, U ψ⟩|²`; it does not depend on a phase of `U` (unlike the distance `S − U S`). -/
theorem projector_distance (S U : Matrix n n ℂ) (hS : Sᴴ = S) (hU : Uᴴ * U = 1) :
    ((S - U * S * Uᴴ)ᴴ * (S - U * S * Uᴴ)).trace
      = 2 * (S * S).trace - 2 * (S * (U * S * Uᴴ)).trace := by
  have hc : (U * S * Uᴴ)ᴴ = U * S * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
  have e1 : ((U * S * Uᴴ) * (U * S * Uᴴ)).trace = (S * S).trace := by
    calc ((U * S * Uᴴ) * (U * S * Uᴴ)).trace = (U * (S * (Uᴴ * U) * S) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (S * S).trace := by
          rw [hU, Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have e2 : ((U * S * Uᴴ) * S).trace = (S * (U * S * Uᴴ)).trace := Matrix.trace_mul_comm _ _
  rw [Matrix.conjTranspose_sub, hS, hc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, e1, e2]
  ring

end

end AbstractPhysics.AbstractStructure.QuantumTheory
