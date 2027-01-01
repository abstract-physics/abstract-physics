import ArithmeticTensor.CommonLaws

/-!
# Completions: common laws, regrouping of powers, and four further statements

* `common_laws_iff` — the criterion for common probability laws at the level of the vectors of expected
  values: for compact convex sets `C v` of such vectors, a choice of one vector at each place meets all
  targets exactly when, in every non-negative direction, some choice meets the weighted target.
* `tensorPow`, `tensorPow_succ` — the coefficients of the `n`-th power of a tensor at finitely many sites,
  and the step from `n` to `n + 1`.
* `regroup`, `regroup_power` — the regrouping of the indices of a power by site, and the power in the
  regrouped indices.
* `restrict`, `restrict_power` — a local restriction applied to each copy is the restriction, at each
  site, by the same local map on every copy: restriction commutes with repetition.
* `no_invariant_probability_on_integers`, `no_translation_invariant_probability` — no countably additive
  probability on the integers gives all points the same mass; none is unchanged by the translation.
* `dyadic_not_finitely_generated` — fractions with denominators up to `2^m` do not generate `1 / 2^(m+1)`.
* `segment_width_integral` — the integral of `|cos θ|` over a turn is `4`: the weight of a segment is its length.
* `entropy_ratio_deriv`, `entropy_ratio_deriv_nonneg` — the derivative of the entropy of three classes
  over the main fraction, in one error fraction, and its sign.
* `rank_restriction_le`, `rank_identity_block`, `rank_identity`, `rank_normal_form` — the rank of matrices:
  it does not increase under restriction, a diagonal matrix has the number of its non-zero entries as
  rank, and a square matrix has the normal form of an identity block of the size of its rank.
-/

set_option linter.unusedSectionVars false

namespace ArithmeticTensor

open Finset Real

section CommonLaws

theorem common_laws_iff {ι : Type*} [Fintype ι] {n : ℕ} (nv : ι → ℝ)
    (C : ι → Set (Fin n → ℝ)) (hC : ∀ v, IsCompact (C v)) (hconv : ∀ v, Convex ℝ (C v))
    (b : Fin n → ℝ) :
    (∃ y : ι → Fin n → ℝ, (∀ v, y v ∈ C v) ∧ ∀ i, b i ≤ ∑ v, nv v * y v i) ↔
      ∀ m : Fin n → ℝ, (∀ i, 0 ≤ m i) →
        ∃ y : ι → Fin n → ℝ, (∀ v, y v ∈ C v) ∧ ∑ i, m i * b i ≤ ∑ i, m i * ∑ v, nv v * y v i := by
  constructor
  · rintro ⟨y, hy, hb⟩ m hm
    exact ⟨y, hy, Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm i)⟩
  · intro h
    let Φ : (ι → Fin n → ℝ) → (Fin n → ℝ) := fun y i => ∑ v, nv v * y v i - b i
    have hΦ : Continuous Φ := by
      apply continuous_pi
      intro i
      show Continuous fun y : ι → Fin n → ℝ => ∑ v, nv v * y v i - b i
      fun_prop
    let K : Set (Fin n → ℝ) := Φ '' Set.pi Set.univ C
    have hK : IsCompact K := (isCompact_univ_pi hC).image hΦ
    have hKc : Convex ℝ K := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ s t hs ht hst
      refine ⟨s • y + t • z, ?_, ?_⟩
      · intro v _
        exact hconv v (hy v (Set.mem_univ v)) (hz v (Set.mem_univ v)) hs ht hst
      · funext i
        simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have e : ∑ v, nv v * (s * y v i + t * z v i)
            = s * ∑ v, nv v * y v i + t * ∑ v, nv v * z v i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [e]
        have : t = 1 - s := by linarith
        subst this
        ring
    obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := common_point_of_support K hKc hK (by
      intro m hm
      obtain ⟨y, hy, hle⟩ := h m hm
      refine ⟨Φ y, ⟨y, fun v _ => hy v, rfl⟩, ?_⟩
      have : ∑ i, m i * Φ y i = ∑ i, m i * ∑ v, nv v * y v i - ∑ i, m i * b i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Φ]; ring
      rw [this]
      linarith)
    refine ⟨y, fun v => hy v (Set.mem_univ v), fun i => ?_⟩
    have := hx i
    simp only [Φ] at this
    linarith

end CommonLaws

section Regrouping

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : σ → Type*} [∀ x, Fintype (ι x)] {k : Type*}
  [CommSemiring k]

/-- The coefficients of the `n`-th power of a tensor with coefficients `T`: one multi-index per copy. -/
def tensorPow (T : (∀ x, ι x) → k) (n : ℕ) : (Fin n → ∀ x, ι x) → k := fun j => ∏ c, T (j c)

theorem tensorPow_zero (T : (∀ x, ι x) → k) (j : Fin 0 → ∀ x, ι x) : tensorPow T 0 j = 1 := by
  simp [tensorPow]

theorem tensorPow_succ (T : (∀ x, ι x) → k) (n : ℕ) (j : Fin (n + 1) → ∀ x, ι x) :
    tensorPow T (n + 1) j = T (j 0) * tensorPow T n (fun c => j c.succ) := by
  simp [tensorPow, Fin.prod_univ_succ]

/-- The regrouping of the indices of a power: from one multi-index per copy to one word per site. -/
def regroup (n : ℕ) : (Fin n → ∀ x, ι x) ≃ (∀ x, Fin n → ι x) where
  toFun j x c := j c x
  invFun w c x := w x c
  left_inv _ := rfl
  right_inv _ := rfl

theorem regroup_power (T : (∀ x, ι x) → k) (n : ℕ) (w : ∀ x, Fin n → ι x) :
    tensorPow T n ((regroup n).symm w) = ∏ c, T (fun x => w x c) := rfl

/-- The restriction of a tensor by local maps, given by their matrices. -/
def restrict (f : ∀ x, κ x → ι x → k) (T : (∀ x, ι x) → k) :
    (∀ x, κ x) → k := fun i' => ∑ i : ∀ x, ι x, (∏ x, f x (i' x) (i x)) * T i

theorem restrict_power (f : ∀ x, κ x → ι x → k) (T : (∀ x, ι x) → k) (n : ℕ)
    (j' : Fin n → ∀ x, κ x) :
    tensorPow (restrict f T) n j'
      = ∑ j : Fin n → ∀ x, ι x, (∏ x, ∏ c, f x (j' c x) (j c x)) * tensorPow T n j := by
  unfold tensorPow restrict
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

end Regrouping

section Integers

open MeasureTheory

theorem no_invariant_probability_on_integers (μ : Measure ℤ) (h1 : μ Set.univ = 1)
    (hinv : ∀ n : ℤ, μ {n} = μ {0}) : False := by
  by_cases hc : μ {(0 : ℤ)} = 0
  · have : μ Set.univ = 0 := by
      have hu : (Set.univ : Set ℤ) = ⋃ n : ℤ, {n} := by
        ext x; simp
      rw [hu]
      refine le_antisymm ?_ bot_le
      calc μ (⋃ n : ℤ, {n}) ≤ ∑' n : ℤ, μ {n} := measure_iUnion_le _
        _ = 0 := by simp [hinv, hc]
    rw [this] at h1
    exact zero_ne_one h1
  · -- the points 0, …, N - 1 have total mass N c ≤ 1 for every N
    have hfin : ∀ N : ℕ, (N : ENNReal) * μ {(0 : ℤ)} ≤ 1 := by
      intro N
      let s : Finset ℤ := (Finset.range N).image (fun i : ℕ => (i : ℤ))
      have hcard : s.card = N := by
        rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h), Finset.card_range]
      have hs : μ (s : Set ℤ) = ∑ i ∈ s, μ {i} := (sum_measure_singleton (μ := μ) (s := s)).symm
      have : μ (s : Set ℤ) = (N : ENNReal) * μ {(0 : ℤ)} := by
        rw [hs]
        simp [hinv, hcard]
      rw [← this, ← h1]
      exact measure_mono (Set.subset_univ _)
    have hpos : 0 < μ {(0 : ℤ)} := pos_iff_ne_zero.mpr hc
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc (by simp : (1 : ENNReal) ≠ ⊤)
    exact absurd (hfin N) (not_le.mpr hN)

theorem no_translation_invariant_probability (μ : Measure ℤ) (h1 : μ Set.univ = 1)
    (hinv : ∀ s : Set ℤ, μ ((fun n : ℤ => n + 1) ⁻¹' s) = μ s) : False := by
  have step : ∀ n : ℤ, μ {n} = μ {n + 1} := by
    intro n
    have h := hinv {n + 1}
    have e : (fun m : ℤ => m + 1) ⁻¹' {n + 1} = {n} := by
      ext m
      simp
    rw [e] at h
    exact h
  have hall : ∀ n : ℤ, μ {n} = μ {0} := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [← step, ih]
    | pred k ih =>
      have := step (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
      rw [this, ih]
  exact no_invariant_probability_on_integers μ h1 hall

end Integers

theorem dyadic_not_finitely_generated (m : ℕ) (S : Set ℚ)
    (hS : ∀ s ∈ S, ∃ z : ℤ, (2 : ℚ) ^ m * s = z) :
    (1 / (2 : ℚ) ^ (m + 1)) ∉ AddSubgroup.closure S := by
  have key : ∀ x ∈ AddSubgroup.closure S, ∃ z : ℤ, (2 : ℚ) ^ m * x = z := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem s hs => exact hS s hs
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨z1, h1⟩ := ha
      obtain ⟨z2, h2⟩ := hb
      exact ⟨z1 + z2, by push_cast; rw [mul_add, h1, h2]⟩
    | neg a _ ha =>
      obtain ⟨z, h⟩ := ha
      exact ⟨-z, by push_cast; rw [mul_neg, h]⟩
  intro hmem
  obtain ⟨z, hz⟩ := key _ hmem
  have h2 : (2 : ℚ) ^ m * (1 / (2 : ℚ) ^ (m + 1)) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  rw [h2] at hz
  have : (2 : ℚ) * z = 1 := by linarith
  have h3 : (2 : ℤ) * z = 1 := by exact_mod_cast this
  omega

theorem segment_width_integral : ∫ θ in (0 : ℝ)..(2 * π), |Real.cos θ| = 4 := by
  have hpi := Real.pi_pos
  have i1 : ∫ θ in (0 : ℝ)..(π / 2), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos)]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2)
  have i2 : ∫ θ in (π / 2)..(π + π / 2), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun θ => -Real.cos θ)]
    · rw [intervalIntegral.integral_neg, integral_cos, Real.sin_add, Real.sin_pi, Real.cos_pi]
      simp
      norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2)
  have i3 : ∫ θ in (π + π / 2)..(2 * π), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos)]
    · rw [integral_cos, Real.sin_two_pi, Real.sin_add, Real.sin_pi, Real.cos_pi]
      simp
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have : Real.cos x = Real.cos (x - 2 * π) := by rw [Real.cos_sub_two_pi]
      show |Real.cos x| = Real.cos x
      rw [this]
      exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) (by linarith [hx.2]))
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.cos θ|) MeasureTheory.volume a b :=
    fun a b => (Real.continuous_cos.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (π / 2) (π + π / 2)) (hint (π + π / 2) (2 * π)),
    i1, i2, i3]
  norm_num

theorem entropy_ratio_deriv (pL pG : ℝ) (hL : 0 < pL) (hZ : 0 < 1 - pL - pG) :
    HasDerivAt (fun x => (Real.negMulLog x + Real.negMulLog pG + Real.negMulLog (1 - x - pG)) / (1 - x - pG))
      ((-(1 - pG) * Real.log pL + Real.negMulLog pG) / (1 - pL - pG) ^ 2) pL := by
  have d1 : HasDerivAt Real.negMulLog (-Real.log pL - 1) pL := Real.hasDerivAt_negMulLog (ne_of_gt hL)
  have dz : HasDerivAt (fun x : ℝ => 1 - x - pG) (-1) pL := by
    simpa using ((hasDerivAt_id pL).const_sub 1).sub_const pG
  have d3 : HasDerivAt (Real.negMulLog ∘ fun x : ℝ => 1 - x - pG)
      ((-Real.log (1 - pL - pG) - 1) * (-1)) pL :=
    (Real.hasDerivAt_negMulLog (ne_of_gt hZ)).comp pL dz
  have dnum := (d1.add_const (Real.negMulLog pG)).add d3
  have h := dnum.div dz (ne_of_gt hZ)
  have hval : ((-Real.log pL - 1 + (-Real.log (1 - pL - pG) - 1) * (-1)) * (1 - pL - pG)
      - (Real.negMulLog pL + Real.negMulLog pG + Real.negMulLog (1 - pL - pG)) * (-1)) / (1 - pL - pG) ^ 2
      = (-(1 - pG) * Real.log pL + Real.negMulLog pG) / (1 - pL - pG) ^ 2 := by
    congr 1
    unfold Real.negMulLog
    ring
  rw [← hval]
  exact h

theorem entropy_ratio_deriv_nonneg (pL pG : ℝ) (hL : 0 < pL) (hG : 0 ≤ pG) (hZ : 0 < 1 - pL - pG) :
    0 ≤ (-(1 - pG) * Real.log pL + Real.negMulLog pG) / (1 - pL - pG) ^ 2 := by
  have h1 : Real.log pL ≤ 0 := Real.log_nonpos hL.le (by linarith)
  have h2 : 0 ≤ Real.negMulLog pG := Real.negMulLog_nonneg hG (by linarith)
  have h3 : 0 ≤ 1 - pG := by linarith
  apply div_nonneg _ (sq_nonneg _)
  nlinarith

section Rank

/-- A restriction of a matrix, by a matrix on each side, does not have a larger rank. -/
theorem rank_restriction_le {m n m' n' : ℕ} (L : Matrix (Fin m') (Fin m) ℚ) (A : Matrix (Fin m) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin n') ℚ) : (L * A * R).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A diagonal matrix has as its rank the number of its non-zero entries. -/
theorem rank_identity_block {n : ℕ} (w : Fin n → ℚ) :
    (Matrix.diagonal w).rank = Fintype.card {i // w i ≠ 0} :=
  Matrix.rank_diagonal w

/-- The identity of size `r` has rank `r`: a block sum of `r` units. -/
theorem rank_identity (r : ℕ) : (1 : Matrix (Fin r) (Fin r) ℚ).rank = r := by
  simp [Matrix.rank_one]

/-- Every square matrix is brought by invertible matrices on the two sides to an identity block of the
size of its rank, padded by zeros (the normal form of the library). -/
theorem rank_normal_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (V U : Matrix (Fin n) (Fin n) ℚ) (e : Fin n ≃ Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank)),
      IsUnit V ∧ IsUnit U ∧
        V * M * U = (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) ℚ) 0 0 0).submatrix e e :=
  Matrix.exists_rank_normal_form M

end Rank

end ArithmeticTensor
