import AbstractPhysics.AbstractStructure.Statistics.Covariance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Aggregated covariance

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A) {ι : Type*}

theorem cov_add_left (X X' Y : A) : s.cov (X + X') Y = s.cov X Y + s.cov X' Y := by
  simp [cov, map_add, star_add, add_mul]

theorem cov_add_right (X Y Y' : A) : s.cov X (Y + Y') = s.cov X Y + s.cov X Y' := by
  simp [cov, map_add, mul_add]

theorem cov_smul_left (a : ℂ) (X Y : A) : s.cov (a • X) Y = conj a * s.cov X Y := by
  simp [cov, map_smul, star_smul, smul_mul_assoc]

theorem cov_smul_right (a : ℂ) (X Y : A) : s.cov X (a • Y) = a * s.cov X Y := by
  simp [cov, map_smul, mul_smul_comm]

theorem cov_zero_left (Y : A) : s.cov 0 Y = 0 := by simp [cov]

theorem cov_zero_right (X : A) : s.cov X 0 = 0 := by simp [cov]

theorem cov_sum_left (t : Finset ι) (X : ι → A) (Y : A) :
    s.cov (∑ i ∈ t, X i) Y = ∑ i ∈ t, s.cov (X i) Y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cov_zero_left]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, cov_add_left, ih]

theorem cov_sum_right (t : Finset ι) (X : A) (Y : ι → A) :
    s.cov X (∑ j ∈ t, Y j) = ∑ j ∈ t, s.cov X (Y j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cov_zero_right]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, cov_add_right, ih]

/-- M4-T005. Aggregation: `Γ(Σᵢ Xᵢ, Σⱼ Yⱼ) = Σᵢⱼ Γ(Xᵢ, Yⱼ)`. No independence is assumed. -/
theorem cov_sum_sum (t u : Finset ι) (X Y : ι → A) :
    s.cov (∑ i ∈ t, X i) (∑ j ∈ u, Y j) = ∑ i ∈ t, ∑ j ∈ u, s.cov (X i) (Y j) := by
  rw [cov_sum_left]
  exact sum_congr rfl fun i _ => s.cov_sum_right u (X i) Y

/-- M4-T005. Every covariance Gram form is positive semidefinite:
`Σᵢⱼ conj(cᵢ) cⱼ Γ(Xᵢ, Xⱼ) ≥ 0`. -/
theorem gram_nonneg (t : Finset ι) (X : ι → A) (c : ι → ℂ) :
    0 ≤ (∑ i ∈ t, ∑ j ∈ t, conj (c i) * c j * s.cov (X i) (X j)).re := by
  have h := s.cov_self_nonneg (∑ i ∈ t, c i • X i)
  rw [cov_sum_sum] at h
  have e : ∑ i ∈ t, ∑ j ∈ t, s.cov (c i • X i) (c j • X j)
      = ∑ i ∈ t, ∑ j ∈ t, conj (c i) * c j * s.cov (X i) (X j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [cov_smul_left, cov_smul_right]; ring
  rwa [e] at h

/-- M4-T006. Variance of a weighted sum with orthogonal components of equal variance:
if `Γ(Xᵢ, Xⱼ) = σ² δᵢⱼ` then `Γ(Σ wᵢXᵢ, Σ wᵢXᵢ) = σ² Σ |wᵢ|²`. -/
theorem cov_weighted_orthogonal [DecidableEq ι] (t : Finset ι) (X : ι → A) (w : ι → ℂ) (σ2 : ℂ)
    (h : ∀ i ∈ t, ∀ j ∈ t, s.cov (X i) (X j) = if i = j then σ2 else 0) :
    s.cov (∑ i ∈ t, w i • X i) (∑ i ∈ t, w i • X i) = σ2 * ∑ i ∈ t, conj (w i) * w i := by
  rw [cov_sum_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ t, s.cov (w i • X i) (w j • X j) = if i = j then conj (w i) * w i * σ2 else 0 := by
    intro j hj
    rw [cov_smul_left, cov_smul_right, h i hi j hj]
    split_ifs with hij
    · subst hij; ring
    · ring
  rw [sum_congr rfl this, sum_ite_eq t i]
  simp [hi]; ring

/-- M4-T006. The mean of `N` orthogonal copies of variance `σ²` has variance `σ²/N`. -/
theorem cov_mean_orthogonal (N : ℕ) (hN : N ≠ 0) (X : Fin N → A) (σ2 : ℂ)
    (h : ∀ i j, s.cov (X i) (X j) = if i = j then σ2 else 0) :
    s.cov (∑ i, ((N : ℂ)⁻¹) • X i) (∑ i, ((N : ℂ)⁻¹) • X i) = σ2 / N := by
  rw [s.cov_weighted_orthogonal univ X (fun _ => (N : ℂ)⁻¹) σ2 (fun i _ j _ => h i j)]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, map_inv₀, Complex.conj_natCast]
  field_simp

/-- M4-T006. Perfectly correlated copies do not concentrate: the mean of `N` copies of
one and the same element has the variance of that element. -/
theorem cov_mean_identical (N : ℕ) (hN : N ≠ 0) (X : A) :
    s.cov (∑ _i : Fin N, ((N : ℂ)⁻¹) • X) (∑ _i : Fin N, ((N : ℂ)⁻¹) • X) = s.cov X X := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : (∑ _i : Fin N, ((N : ℂ)⁻¹) • X) = X := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ hN', one_smul]
  rw [e]

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable {ι : Type*} [DecidableEq ι]

/-- M4-T007. Weighted aggregates of canonical pairs: if `[Xᵢ, Yⱼ] = δᵢⱼ · iκ · 1` then
`[Σ wᵢXᵢ, Σ vⱼYⱼ] = iκ (Σ wᵢvᵢ) · 1`. -/
theorem collective_commutator (t : Finset ι) (X Y : ι → A) (w v : ι → ℂ) (κ : ℂ)
    (h : ∀ i ∈ t, ∀ j ∈ t, X i * Y j - Y j * X i = if i = j then (Complex.I * κ) • (1 : A) else 0) :
    (∑ i ∈ t, w i • X i) * (∑ j ∈ t, v j • Y j) - (∑ j ∈ t, v j • Y j) * (∑ i ∈ t, w i • X i)
      = (Complex.I * κ * ∑ i ∈ t, w i * v i) • (1 : A) := by
  have e1 : (∑ i ∈ t, w i • X i) * (∑ j ∈ t, v j • Y j)
      = ∑ i ∈ t, ∑ j ∈ t, (w i * v j) • (X i * Y j) := by
    simp_rw [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have e2 : (∑ j ∈ t, v j • Y j) * (∑ i ∈ t, w i • X i)
      = ∑ i ∈ t, ∑ j ∈ t, (w i * v j) • (Y j * X i) := by
    simp_rw [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, ← sum_sub_distrib]
  have e3 : ∀ i ∈ t, (∑ j ∈ t, (w i * v j) • (X i * Y j)) - ∑ j ∈ t, (w i * v j) • (Y j * X i)
      = (w i * v i) • ((Complex.I * κ) • (1 : A)) := by
    intro i hi
    rw [← sum_sub_distrib]
    have : ∀ j ∈ t, (w i * v j) • (X i * Y j) - (w i * v j) • (Y j * X i)
        = if i = j then (w i * v i) • ((Complex.I * κ) • (1 : A)) else 0 := by
      intro j hj
      rw [← smul_sub, h i hi j hj]
      split_ifs with hij
      · subst hij; rfl
      · simp
    rw [sum_congr rfl this, sum_ite_eq t i]
    simp [hi]
  rw [sum_congr rfl e3, ← sum_smul, smul_smul, mul_comm]

/-- M4-T007. The canonical relation survives aggregation: with `A_N = N⁻¹ Σ Xᵢ` and
`B_N = Σ Yᵢ`, `[A_N, B_N] = iκ · 1`. -/
theorem collective_canonical (N : ℕ) (hN : N ≠ 0) (X Y : Fin N → A) (κ : ℂ)
    (h : ∀ i j, X i * Y j - Y j * X i = if i = j then (Complex.I * κ) • (1 : A) else 0) :
    (∑ i, ((N : ℂ)⁻¹) • X i) * (∑ j, Y j) - (∑ j, Y j) * (∑ i, ((N : ℂ)⁻¹) • X i)
      = (Complex.I * κ) • (1 : A) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have := collective_commutator univ X Y (fun _ => (N : ℂ)⁻¹) (fun _ => 1) κ (fun i _ j _ => h i j)
  simp only [one_smul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this, mul_inv_cancel₀ hN', mul_one]

/-- M4-T007. Averaging both variables gives `iκ/N` instead. -/
theorem collective_both_averaged (N : ℕ) (hN : N ≠ 0) (X Y : Fin N → A) (κ : ℂ)
    (h : ∀ i j, X i * Y j - Y j * X i = if i = j then (Complex.I * κ) • (1 : A) else 0) :
    (∑ i, ((N : ℂ)⁻¹) • X i) * (∑ j, ((N : ℂ)⁻¹) • Y j)
        - (∑ j, ((N : ℂ)⁻¹) • Y j) * (∑ i, ((N : ℂ)⁻¹) • X i)
      = (Complex.I * κ / N) • (1 : A) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have := collective_commutator univ X Y (fun _ => (N : ℂ)⁻¹) (fun _ => (N : ℂ)⁻¹) κ
    (fun i _ j _ => h i j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]
  congr 1
  field_simp

/-- M4-T008. Collective uncertainty: for self-adjoint canonical pairs with real `κ`,
`Γ(A_N, A_N) Γ(B_N, B_N) ≥ κ²/4`, whatever the correlations between the copies. -/
theorem collective_uncertainty (s : State A) (N : ℕ) (hN : N ≠ 0) (X Y : Fin N → A) (κ : ℝ)
    (hX : ∀ i, star (X i) = X i) (hY : ∀ i, star (Y i) = Y i)
    (h : ∀ i j, X i * Y j - Y j * X i = if i = j then (Complex.I * (κ : ℂ)) • (1 : A) else 0) :
    κ ^ 2 / 4 ≤ (s.cov (∑ i, ((N : ℂ)⁻¹) • X i) (∑ i, ((N : ℂ)⁻¹) • X i)).re
      * (s.cov (∑ j, Y j) (∑ j, Y j)).re := by
  refine s.canonical_uncertainty _ _ ?_ ?_ κ (collective_canonical N hN X Y κ h)
  · rw [star_sum]; refine sum_congr rfl fun i _ => ?_
    rw [star_smul, hX i]; simp
  · rw [star_sum]; exact sum_congr rfl fun i _ => hY i

/-- M4-T009. If `Xᵢ* Xᵢ = c · 1` and `Xᵢ* Xⱼ + Xⱼ* Xᵢ = 0` for `i ≠ j`, then
`(Σ Xᵢ)* (Σ Xᵢ) = (N c) · 1`, as an identity in the algebra and not only in a state. -/
theorem anticommuting_sum (t : Finset ι) (X : ι → A) (c : ℂ)
    (hd : ∀ i ∈ t, star (X i) * X i = c • (1 : A))
    (ho : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → star (X i) * X j + star (X j) * X i = 0) :
    star (∑ i ∈ t, X i) * (∑ i ∈ t, X i) = ((t.card : ℂ) * c) • (1 : A) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ih' := ih (fun i hi => hd i (mem_insert_of_mem hi))
      (fun i hi j hj hij => ho i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have cross : star (∑ i ∈ t, X i) * X a + star (X a) * (∑ i ∈ t, X i) = 0 := by
      rw [star_sum, sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun i hi => ?_
      exact ho i (mem_insert_of_mem hi) a (mem_insert_self a t) (fun hia => ha (hia ▸ hi))
    rw [sum_insert ha, star_add, add_mul, mul_add, mul_add, hd a (mem_insert_self a t), ih',
      card_insert_of_notMem ha]
    have : c • (1 : A) + star (X a) * ∑ i ∈ t, X i + (star (∑ i ∈ t, X i) * X a
        + ((t.card : ℂ) * c) • (1 : A))
        = c • (1 : A) + ((t.card : ℂ) * c) • (1 : A)
          + (star (∑ i ∈ t, X i) * X a + star (X a) * ∑ i ∈ t, X i) := by abel
    rw [this, cross, add_zero, ← add_smul]
    congr 1
    push_cast; ring

end

end AbstractPhysics.AbstractStructure.Statistics
