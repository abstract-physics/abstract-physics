import Mathlib

/-!
# Scale weights

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

open Finset Polynomial

/-- A finite Laurent sum over a field that vanishes on an infinite set of non-zero points has all its
coefficients nought. -/
theorem laurent_coefficients_zero_on {K : Type*} [Field K] (S : Set K) (hS : S.Infinite)
    (hS0 : ∀ x ∈ S, x ≠ 0) (s : Finset ℤ) (c : ℤ → K)
    (h : ∀ x ∈ S, ∑ k ∈ s, c k * x ^ k = 0) : ∀ k ∈ s, c k = 0 := by
  classical
  -- a shift that makes every exponent non-negative
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ k ∈ s, 0 ≤ k + N := by
    refine ⟨∑ k ∈ s, |k|, fun k hk => ?_⟩
    have h1 : |k| ≤ ∑ j ∈ s, |j| := Finset.single_le_sum (fun j _ => abs_nonneg j) hk
    have h2 := neg_abs_le k
    linarith
  set p : K[X] := ∑ k ∈ s, C (c k) * X ^ (k + N).toNat with hp
  have hroot : ∀ x ∈ S, p.eval x = 0 := by
    intro x hxS
    have hx := hS0 x hxS
    have e : p.eval x = x ^ N * ∑ k ∈ s, c k * x ^ k := by
      rw [hp, Polynomial.eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hk' : ((k + N).toNat : ℤ) = k + N := Int.toNat_of_nonneg (hN k hk)
      have : x ^ (k + N).toNat = x ^ (k + N) := by
        rw [← zpow_natCast, hk']
      rw [this, zpow_add₀ hx]
      ring
    rw [e, h x hxS, mul_zero]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact Set.Infinite.mono (fun x hx => hroot x hx) hS
  intro k0 hk0
  have hc := congrArg (fun q : K[X] => q.coeff (k0 + N).toNat) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single k0] at hc
  · simpa using hc
  · intro k hk hne
    have : (k0 + N).toNat ≠ (k + N).toNat := by
      intro heq
      have h1 := Int.toNat_of_nonneg (hN k hk)
      have h2 := Int.toNat_of_nonneg (hN k0 hk0)
      apply hne
      have : (k + N : ℤ) = k0 + N := by rw [← h1, ← h2, heq]
      linarith
    simp [this]
  · intro h'
    exact absurd hk0 h'

/-- The non-zero points of an infinite field are infinitely many. -/
theorem nonzero_infinite (K : Type*) [Field K] [Infinite K] : {x : K | x ≠ 0}.Infinite := by
  have : {x : K | x ≠ 0} = ({0} : Set K)ᶜ := by ext x; simp
  rw [this]
  exact (Set.finite_singleton 0).infinite_compl

/-- The positive real numbers are infinitely many. -/
theorem positive_reals_infinite : {x : ℝ | 0 < x}.Infinite := (Set.Ioi_infinite (0 : ℝ))

/-- A finite Laurent sum over an infinite field that vanishes at every non-zero point has all its
coefficients nought. -/
theorem laurent_coefficients_zero {K : Type*} [Field K] [Infinite K] (s : Finset ℤ) (c : ℤ → K)
    (h : ∀ x : K, x ≠ 0 → ∑ k ∈ s, c k * x ^ k = 0) : ∀ k ∈ s, c k = 0 :=
  laurent_coefficients_zero_on {x : K | x ≠ 0} (nonzero_infinite K) (fun _ hx => hx) s c h

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

open Finset Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The same for matrix coefficients, on an infinite set of non-zero points. -/
theorem laurent_matrix_coefficients_zero_on (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s : Finset ℤ) (C : ℤ → Matrix n n K)
    (h : ∀ x ∈ S, ∑ k ∈ s, x ^ k • C k = 0) : ∀ k ∈ s, C k = 0 := by
  intro k hk
  ext a b
  exact laurent_coefficients_zero_on S hS hS0 s (fun k => C k a b) (fun x hx => by
    have := congrFun (congrFun (h x hx) a) b
    simpa [Matrix.sum_apply, mul_comm] using this) k hk

/-- The same for matrix coefficients, at every non-zero point of an infinite field. -/
theorem laurent_matrix_coefficients_zero [Infinite K] (s : Finset ℤ) (C : ℤ → Matrix n n K)
    (h : ∀ x : K, x ≠ 0 → ∑ k ∈ s, x ^ k • C k = 0) : ∀ k ∈ s, C k = 0 :=
  laurent_matrix_coefficients_zero_on {x : K | x ≠ 0} (nonzero_infinite K) (fun _ hx => hx) s C h

/-- The family `F r = Σ r^k P_k` over a finite set of integer weights. -/
def scaleFamily (s : Finset ℤ) (P : ℤ → Matrix n n K) (r : K) : Matrix n n K :=
  ∑ k ∈ s, r ^ k • P k

/-- Condition A gives projections: if the family composes, `F (r t) = F r F t` for all `r`, `t` of an
infinite set of non-zero ratios, then the coefficients annihilate one another and each is idempotent. -/
theorem projections_of_composition_on (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hcomp : ∀ r ∈ S, ∀ t ∈ S,
      scaleFamily s P (r * t) = scaleFamily s P r * scaleFamily s P t) :
    ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 := by
  classical
  -- first comparison, in `r`
  have step1 : ∀ t ∈ S, ∀ i ∈ s, t ^ i • P i - ∑ j ∈ s, t ^ j • (P i * P j) = 0 := by
    intro t ht
    apply laurent_matrix_coefficients_zero_on S hS hS0 s
    intro r hr
    have h := hcomp r hr t ht
    unfold scaleFamily at h
    have e1 : ∑ k ∈ s, (r * t) ^ k • P k = ∑ k ∈ s, r ^ k • (t ^ k • P k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_zpow, smul_smul]
    have e2 : (∑ k ∈ s, r ^ k • P k) * (∑ j ∈ s, t ^ j • P j)
        = ∑ k ∈ s, r ^ k • ∑ j ∈ s, t ^ j • (P k * P j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.smul_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul]
    rw [e1, e2] at h
    have : ∑ k ∈ s, r ^ k • (t ^ k • P k - ∑ j ∈ s, t ^ j • (P k * P j))
        = ∑ k ∈ s, r ^ k • (t ^ k • P k) - ∑ k ∈ s, r ^ k • ∑ j ∈ s, t ^ j • (P k * P j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_sub]
    rw [this, h, sub_self]
  -- second comparison, in `t`
  intro i hi
  have step2 : ∀ j ∈ s, (if i = j then P i else 0) - P i * P j = 0 := by
    apply laurent_matrix_coefficients_zero_on S hS hS0 s
    intro t ht
    have h := step1 t ht i hi
    have e : ∑ j ∈ s, t ^ j • ((if i = j then P i else 0) - P i * P j)
        = t ^ i • P i - ∑ j ∈ s, t ^ j • (P i * P j) := by
      have : ∑ j ∈ s, t ^ j • (if i = j then P i else 0) = t ^ i • P i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          simp [Ne.symm hne]
        · intro h'
          exact absurd hi h'
      rw [← this, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_sub]
    rw [e, h]
  intro j hj
  have := step2 j hj
  rw [sub_eq_zero] at this
  exact this.symm

/-- The form for all non-zero ratios of an infinite field. -/
theorem projections_of_composition [Infinite K] (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hcomp : ∀ r t : K, r ≠ 0 → t ≠ 0 →
      scaleFamily s P (r * t) = scaleFamily s P r * scaleFamily s P t) :
    ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 :=
  projections_of_composition_on {x : K | x ≠ 0} (nonzero_infinite K) (fun _ hx => hx) s P
    (fun r hr t ht => hcomp r t hr ht)

/-- With `F 1 = 1` the coefficients add to the identity. -/
theorem sum_projections_of_unit (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (h1 : scaleFamily s P 1 = 1) : ∑ k ∈ s, P k = 1 := by
  simpa [scaleFamily] using h1

/-- The converse: complementary projections that annihilate one another give a family that composes. -/
theorem composition_of_projections (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (r t : K) :
    scaleFamily s P (r * t) = scaleFamily s P r * scaleFamily s P t := by
  classical
  unfold scaleFamily
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.smul_mul, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, hP k hk k hk, smul_smul, mul_zpow]; simp
  · intro j hj hne
    rw [Matrix.mul_smul, hP k hk j hj]; simp [Ne.symm hne]
  · intro h'
    exact absurd hk h'

/-- The form of the geometric realization: over the real numbers composition for positive ratios
suffices. -/
theorem projections_of_composition_positive {n : Type*} [Fintype n] [DecidableEq n] (s : Finset ℤ)
    (P : ℤ → Matrix n n ℝ)
    (hcomp : ∀ r t : ℝ, 0 < r → 0 < t →
      scaleFamily s P (r * t) = scaleFamily s P r * scaleFamily s P t) :
    ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 :=
  projections_of_composition_on {x : ℝ | 0 < x} positive_reals_infinite (fun _ hx => ne_of_gt hx) s P
    (fun r hr t ht => hcomp r t hr ht)

/-- The generator `X = Σ k P_k` of the family. -/
def scaleGenerator (s : Finset ℤ) (P : ℤ → Matrix n n K) : Matrix n n K :=
  ∑ k ∈ s, (k : K) • P k

/-- A polynomial of the generator acts on each weight space by its value at the weight. -/
theorem aeval_scaleGenerator (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (q : Polynomial K) :
    Polynomial.aeval (scaleGenerator s P) q = ∑ k ∈ s, q.eval (k : K) • P k := by
  classical
  have hmul : ∀ m ∈ s, scaleGenerator s P * P m = (m : K) • P m := by
    intro m hm
    unfold scaleGenerator
    rw [Finset.sum_mul, Finset.sum_eq_single m]
    · rw [Matrix.smul_mul, hP m hm m hm]; simp
    · intro j hj hne
      rw [Matrix.smul_mul, hP j hj m hm]; simp [hne]
    · intro h'; exact absurd hm h'
  have hpow : ∀ d : ℕ, scaleGenerator s P ^ d = ∑ k ∈ s, (k : K) ^ d • P k := by
    intro d
    induction d with
    | zero => simp [h1]
    | succ d ih =>
      rw [pow_succ', ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_smul, hmul k hk, smul_smul]
      congr 1
      ring
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_add, add_smul]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, hpow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]

/-- The second principle on this family: `X² = Σ k² P_k` (the term `D X` vanishes for a constant
generator). Opposite weights give the same square. -/
theorem scaleGenerator_sq (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) :
    scaleGenerator s P * scaleGenerator s P = ∑ k ∈ s, ((k : K) ^ 2) • P k := by
  classical
  unfold scaleGenerator
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi i hi, if_pos rfl, smul_smul, pow_two]
  · intro j hj hne
    rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi j hj, if_neg (Ne.symm hne)]
    simp
  · intro h'
    exact absurd hi h'

/-- Minus the generator has the same square (true of any matrix): with `scaleGenerator_reversed`, the
second form does not see the sign of the weights. -/
theorem scaleGenerator_sq_reversed (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) :
    (-scaleGenerator s P) * (-scaleGenerator s P) = scaleGenerator s P * scaleGenerator s P := by
  rw [neg_mul_neg]

/-- The action with all weights reversed — weights `−k` with projections `P'_{−k} = P_k`, that is
`P' k = P (−k)` over the reversed set of weights — has the opposite generator. -/
theorem scaleGenerator_reversed (s : Finset ℤ) (P : ℤ → Matrix n n K) :
    scaleGenerator (s.image Neg.neg) (fun k => P (-k)) = -scaleGenerator s P := by
  unfold scaleGenerator
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- The generator acts on the family through the weights: `X F(r) = Σ k r^k P_k`. -/
theorem scaleGenerator_mul_family (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (r : K) :
    scaleGenerator s P * scaleFamily s P r = ∑ k ∈ s, ((k : K) * r ^ k) • P k := by
  classical
  unfold scaleGenerator scaleFamily
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi i hi, if_pos rfl, smul_smul]
  · intro j hj hne
    rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi j hj, if_neg (Ne.symm hne)]
    simp
  · intro h'
    exact absurd hi h'

/-- Inversion: over a field of characteristic nought each projection is the Lagrange polynomial of the
generator at its weight. -/
theorem projection_from_generator [CharZero K] (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (k : ℤ) (hk : k ∈ s) :
    Polynomial.aeval (scaleGenerator s P) (Lagrange.basis s (fun j : ℤ => (j : K)) k) = P k := by
  classical
  have hinj : Set.InjOn (fun j : ℤ => (j : K)) s := fun a _ b _ h => by simpa using h
  rw [aeval_scaleGenerator s P hP h1, Finset.sum_eq_single k]
  · rw [Lagrange.eval_basis_self hinj hk, one_smul]
  · intro j hj hne
    rw [Lagrange.eval_basis_of_ne (Ne.symm hne) hj, zero_smul]
  · intro h'; exact absurd hk h'

/-- The inverse of the family is the family at the inverse ratio. -/
theorem scaleFamily_inv (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (r : K) (hr : r ≠ 0) : scaleFamily s P r * scaleFamily s P r⁻¹ = 1 := by
  rw [← composition_of_projections s P hP, mul_inv_cancel₀ hr]
  simpa [scaleFamily] using h1

/-- The exponential form of the geometric realization, as an equation of evolution: every entry of
`σ ↦ F(e^σ)` has the derivative of the same entry of `X F(e^σ)`; with `F(1) = 1` this is the equation
that defines `e^{σ X}`. -/
theorem scaleFamily_exp_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n] (s : Finset ℤ)
    (P : ℤ → Matrix n n ℝ) (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0)
    (σ : ℝ) (a b : n) :
    HasDerivAt (fun τ : ℝ => scaleFamily s P (Real.exp τ) a b)
      ((scaleGenerator s P * scaleFamily s P (Real.exp σ)) a b) σ := by
  rw [scaleGenerator_mul_family s P hP]
  have e : (fun τ : ℝ => scaleFamily s P (Real.exp τ) a b)
      = fun τ : ℝ => ∑ k ∈ s, Real.exp ((k : ℝ) * τ) * P k a b := by
    funext τ
    unfold scaleFamily
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm (k : ℝ) τ, Real.exp_mul, Real.rpow_intCast]
  rw [e, Matrix.sum_apply]
  apply HasDerivAt.fun_sum
  intro k _
  have h := ((hasDerivAt_id σ).const_mul (k : ℝ)).exp.mul_const (P k a b)
  have e2 : (((k : ℝ) * Real.exp σ ^ k) • P k) a b
      = Real.exp ((k : ℝ) * id σ) * ((k : ℝ) * 1) * P k a b := by
    rw [Matrix.smul_apply, smul_eq_mul, id, mul_comm (k : ℝ) σ, Real.exp_mul, Real.rpow_intCast]
    ring
  rw [e2]
  exact h

/-- The generator is the derivative at ratio one: every entry of `σ ↦ F(e^σ)` has at nought the
derivative of the same entry of `X`, when the projections add to the identity. -/
theorem scaleGenerator_is_derivative {n : Type*} [Fintype n] [DecidableEq n] (s : Finset ℤ)
    (P : ℤ → Matrix n n ℝ) (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0)
    (h1 : ∑ k ∈ s, P k = 1) (a b : n) :
    HasDerivAt (fun τ : ℝ => scaleFamily s P (Real.exp τ) a b) (scaleGenerator s P a b) 0 := by
  have h := scaleFamily_exp_hasDerivAt s P hP 0 a b
  have e : scaleFamily s P (Real.exp 0) = 1 := by
    rw [Real.exp_zero]
    simpa [scaleFamily] using h1
  rwa [e, mul_one] at h

/-- The family determines its coefficients: two families over the same weights that agree at every
non-zero ratio have the same coefficients. -/
theorem scaleFamily_coefficients_unique_on (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s : Finset ℤ) (P P' : ℤ → Matrix n n K)
    (h : ∀ r ∈ S, scaleFamily s P r = scaleFamily s P' r) : ∀ k ∈ s, P k = P' k := by
  have h0 : ∀ k ∈ s, P k - P' k = 0 := by
    apply laurent_matrix_coefficients_zero_on S hS hS0 s
    intro r hr
    have := h r hr
    unfold scaleFamily at this
    simp only [smul_sub, Finset.sum_sub_distrib, this, sub_self]
  intro k hk
  exact sub_eq_zero.mp (h0 k hk)

/-- The family determines its coefficients: two families over the same weights that agree at every
non-zero ratio of an infinite field have the same coefficients. -/
theorem scaleFamily_coefficients_unique [Infinite K] (s : Finset ℤ) (P P' : ℤ → Matrix n n K)
    (h : ∀ r : K, r ≠ 0 → scaleFamily s P r = scaleFamily s P' r) : ∀ k ∈ s, P k = P' k :=
  scaleFamily_coefficients_unique_on {x : K | x ≠ 0} (nonzero_infinite K) (fun _ hx => hx) s P P' h

/-- A change of basis carries one action into another, with the projections conjugated. -/
theorem scaleFamily_conjugate (s : Finset ℤ) (P : ℤ → Matrix n n K) (S Si : Matrix n n K) (r : K) :
    S * scaleFamily s P r * Si = scaleFamily s (fun k => S * P k * Si) r := by
  unfold scaleFamily
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugate actions have the same multiplicities: the trace of each projection (the dimension of its
weight space, in characteristic nought) is unchanged. The multiplicities are the discrete data of the
action; the projections themselves depend on the basis. -/
theorem conjugate_multiplicities (P : ℤ → Matrix n n K) (S Si : Matrix n n K) (hS : Si * S = 1)
    (k : ℤ) : (S * P k * Si).trace = (P k).trace := by
  rw [Matrix.trace_mul_cycle, hS, Matrix.one_mul]

/-- Two actions over the same weights that are conjugate at every ratio of an infinite set have conjugate
projections, and so the same traces of projections. -/
theorem conjugate_actions_multiplicities (S₀ : Set K) (hS : S₀.Infinite) (hS0 : ∀ x ∈ S₀, x ≠ 0)
    (s : Finset ℤ) (P P' : ℤ → Matrix n n K) (S Si : Matrix n n K) (hSi : Si * S = 1)
    (h : ∀ r ∈ S₀, scaleFamily s P' r = S * scaleFamily s P r * Si) :
    ∀ k ∈ s, P' k = S * P k * Si ∧ (P' k).trace = (P k).trace := by
  intro k hk
  have e : P' k = S * P k * Si :=
    scaleFamily_coefficients_unique_on S₀ hS hS0 s P' (fun k => S * P k * Si)
      (fun r hr => by rw [h r hr, scaleFamily_conjugate]) k hk
  exact ⟨e, by rw [e]; exact conjugate_multiplicities P S Si hSi k⟩

/-- The trace of a projection is the dimension of its image: the multiplicity of a weight. -/
theorem trace_projection_eq_rank (Q : Matrix n n K) (hQ : Q * Q = Q) :
    Q.trace = (Module.finrank K (LinearMap.range (Matrix.toLin' Q)) : K) := by
  have hid : IsIdempotentElem (Matrix.toLin' Q) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ]
  have hproj := LinearMap.IsIdempotentElem.isProj_range (Matrix.toLin' Q) hid
  rw [← hproj.trace, Matrix.trace_toLin'_eq]

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

open Finset Polynomial

/-- The first form of the main theorem with the two ratios as independent indeterminates, over any
semiring of coefficients: if the family composes as an identity of formal sums in two variables, the
coefficients annihilate one another and are idempotent. No field and no infinitely many ratios are
used. -/
theorem projections_of_formal_composition {A : Type*} [Semiring A] (s : Finset ℤ) (P : ℤ → A)
    (h : ∑ k ∈ s, Finsupp.single ((k, k) : ℤ × ℤ) (P k)
        = ∑ i ∈ s, ∑ j ∈ s, Finsupp.single ((i, j) : ℤ × ℤ) (P i * P j)) :
    ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 := by
  classical
  intro i hi j hj
  have hc := congrArg (fun f : ℤ × ℤ →₀ A => f (i, j)) h
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq] at hc
  have lhs : (∑ k ∈ s, if k = i ∧ k = j then P k else 0) = if i = j then P i else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h'; exact absurd hi h'
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  have rhs : (∑ a ∈ s, ∑ c ∈ s, if a = i ∧ c = j then P a * P c else 0) = P i * P j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc'; simp [hc']
      · intro h'; exact absurd hj h'
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro c _
      simp [ha]
    · intro h'; exact absurd hi h'
  rw [lhs, rhs] at hc
  exact hc.symm

end

end AbstractPhysics.AbstractStructure.Action
