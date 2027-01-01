import AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance
import Mathlib.Algebra.Star.StarAlgHom
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Generating kernels

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A) {ι : Type*}

/-- M4-T010. Positive generating kernel: `Σᵢⱼ conj(cᵢ) cⱼ φ(U(aᵢ)* U(aⱼ)) ≥ 0`. -/
theorem kernel_nonneg (t : Finset ι) (U : ι → A) (c : ι → ℂ) :
    0 ≤ (∑ i ∈ t, ∑ j ∈ t, conj (c i) * c j * s.φ (star (U i) * U j)).re := by
  have h := s.nonneg (∑ i ∈ t, c i • U i)
  have e : star (∑ i ∈ t, c i • U i) * (∑ j ∈ t, c j • U j)
      = ∑ i ∈ t, ∑ j ∈ t, (conj (c i) * c j) • (star (U i) * U j) := by
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_smul, smul_mul_smul_comm]
    rfl
  rw [e, map_sum] at h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

/-- The kernel is Hermitian: `conj K(a,b) = K(b,a)`. -/
theorem kernel_conj (X Y : A) : conj (s.φ (star X * Y)) = s.φ (star Y * X) := by
  rw [← s.map_star, star_mul, star_star]

/-- M4-T011. The form of the state vanishes against a null element on the right. -/
theorem form_null_right (X Y : A) (hY : s.φ (star Y * Y) = 0) : s.φ (star X * Y) = 0 := by
  have h := s.cauchy_schwarz X Y
  rw [hY] at h
  simp only [Complex.zero_re, mul_zero] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))

/-- M4-T011. The form of the state vanishes against a null element on the left. -/
theorem form_null_left (X Y : A) (hX : s.φ (star X * X) = 0) : s.φ (star X * Y) = 0 := by
  have h := s.form_null_right Y X hX
  rw [← s.kernel_conj, h, map_zero]

/-- M4-T011. The null space of a state is closed under left multiplication:
`φ(X*X) = 0 ⇒ φ((AX)*(AX)) = 0`. No norm is used. -/
theorem null_mul_left (a X : A) (hX : s.φ (star X * X) = 0) :
    s.φ (star (a * X) * (a * X)) = 0 := by
  have h := s.form_null_right (star a * (a * X)) X hX
  simp only [star_mul, star_star, mul_assoc] at h ⊢
  exact h

/-- M4-T011. The null space of a state is closed under addition. -/
theorem null_add (X Y : A) (hX : s.φ (star X * X) = 0) (hY : s.φ (star Y * Y) = 0) :
    s.φ (star (X + Y) * (X + Y)) = 0 := by
  rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hX, hY,
    s.form_null_right X Y hY, s.form_null_left Y X hY]
  simp

/-- M4-T011. The null space of a state is closed under scalar multiplication. -/
theorem null_smul (c : ℂ) (X : A) (hX : s.φ (star X * X) = 0) :
    s.φ (star (c • X) * (c • X)) = 0 := by
  rw [star_smul, smul_mul_smul_comm, map_smul, hX, smul_zero]

/-- M4-T011. Left multiplication has the involution as formal adjoint for the form of the state:
`⟨X, aY⟩ = ⟨a*X, Y⟩`. -/
theorem form_adjoint (a X Y : A) : s.φ (star X * (a * Y)) = s.φ (star (star a * X) * Y) := by
  rw [star_mul, star_star, mul_assoc]

/-- M4-T011. The unit is a vector reproducing the state: `⟨1, a·1⟩ = φ(a)`. -/
theorem form_cyclic (a : A) : s.φ (star (1 : A) * (a * 1)) = s.φ a := by
  rw [star_one, one_mul, mul_one]

/-- M4-T012. In a stationary state (`φ([H, ·]) = 0`), with `H` self-adjoint, the map
`X ↦ [H, X]` is symmetric for the form of the state: `⟨X, [H,Y]⟩ = ⟨[H,X], Y⟩`. -/
theorem liouville_symmetric (H : A) (hH : star H = H)
    (hstat : ∀ Z : A, s.φ (H * Z - Z * H) = 0) (X Y : A) :
    s.φ (star X * (H * Y - Y * H)) = s.φ (star (H * X - X * H) * Y) := by
  have h := hstat (star X * Y)
  rw [star_sub, star_mul, star_mul, hH]
  have e : star X * (H * Y - Y * H) - (star X * H - H * star X) * Y
      = H * (star X * Y) - star X * Y * H := by noncomm_ring
  rw [← sub_eq_zero, ← map_sub, e]
  exact h

/-- M4-T012. The stationary form of the centred element at zero parameter is the covariance:
immediate from the definition; recorded for the interface. -/
theorem correlation_zero (X : A) : s.φ (star (s.centre X) * s.centre X) = s.cov X X := rfl

/-- M4-T013. For self-adjoint elements `Γ(X,Y) = g(X,Y) + ½ φ([X,Y])`, where
`g(X,Y) = ½ (Γ(X,Y) + Γ(Y,X))` is the symmetrized covariance. -/
theorem cov_eq_symm_add_commutator (X Y : A) (hX : star X = X) (hY : star Y = Y) :
    s.cov X Y = (s.cov X Y + s.cov Y X) / 2 + s.φ (X * Y - Y * X) / 2 := by
  rw [← s.cov_sub_cov_swap X Y hX hY]; ring

/-- M4-T013. The covariance matrix of a canonical family: if the `R j` are self-adjoint and
`[R j, R k] = iκ J_{jk}`, then `Σ + (iκ/2) J` is positive semidefinite, `Σ` being the
symmetrized covariance matrix. -/
theorem canonical_gram_nonneg (t : Finset ι) (R : ι → A) (hR : ∀ j, star (R j) = R j)
    (κ : ℂ) (J : ι → ι → ℂ)
    (hc : ∀ j k, R j * R k - R k * R j = (Complex.I * κ * J j k) • (1 : A)) (c : ι → ℂ) :
    0 ≤ (∑ j ∈ t, ∑ k ∈ t, conj (c j) * c k *
      ((s.cov (R j) (R k) + s.cov (R k) (R j)) / 2 + Complex.I * κ / 2 * J j k)).re := by
  have h := s.gram_nonneg t R c
  have e : ∀ j k, s.cov (R j) (R k)
      = (s.cov (R j) (R k) + s.cov (R k) (R j)) / 2 + Complex.I * κ / 2 * J j k := by
    intro j k
    conv_lhs => rw [s.cov_eq_symm_add_commutator _ _ (hR j) (hR k), hc j k]
    rw [map_smul, s.map_one, smul_eq_mul, mul_one]; ring
  have e2 : ∑ j ∈ t, ∑ k ∈ t, conj (c j) * c k * s.cov (R j) (R k)
      = ∑ j ∈ t, ∑ k ∈ t, conj (c j) * c k *
        ((s.cov (R j) (R k) + s.cov (R k) (R j)) / 2 + Complex.I * κ / 2 * J j k) :=
    sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [← e j k]
  rwa [e2] at h

/-- M4-T014. Reciprocal dilation scales the two variances inversely. -/
theorem cov_dilation (a : ℝ) (X Y : A) :
    s.cov (((a : ℂ)⁻¹) • X) (((a : ℂ)⁻¹) • X) = ((a : ℂ)⁻¹) ^ 2 * s.cov X X ∧
    s.cov ((a : ℂ) • Y) ((a : ℂ) • Y) = (a : ℂ) ^ 2 * s.cov Y Y := by
  constructor
  · rw [cov_smul_left, cov_smul_right, ← Complex.ofReal_inv, Complex.conj_ofReal]; ring
  · rw [cov_smul_left, cov_smul_right, Complex.conj_ofReal]; ring

/-- M4-T014. The product of the variances is unchanged by a reciprocal dilation. -/
theorem cov_dilation_product (a : ℝ) (ha : a ≠ 0) (X Y : A) :
    s.cov (((a : ℂ)⁻¹) • X) (((a : ℂ)⁻¹) • X) * s.cov ((a : ℂ) • Y) ((a : ℂ) • Y)
      = s.cov X X * s.cov Y Y := by
  obtain ⟨h1, h2⟩ := s.cov_dilation a X Y
  rw [h1, h2]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp

/-- M4-T014. The cross covariance is invariant under a reciprocal dilation. -/
theorem cov_dilation_cross (a : ℝ) (ha : a ≠ 0) (X Y : A) :
    s.cov (((a : ℂ)⁻¹) • X) ((a : ℂ) • Y) = s.cov X Y := by
  rw [cov_smul_left, cov_smul_right, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp

/-- M4-T029. Transport of a state by a star-automorphism: `φ ∘ α` is a state. -/
def comap (α : A ≃⋆ₐ[ℂ] A) : State A where
  φ := s.φ.comp α.toAlgEquiv.toLinearMap
  map_one := by
    change s.φ (α 1) = 1
    rw [_root_.map_one, s.map_one]
  nonneg X := by
    change 0 ≤ (s.φ (α (star X * X))).re
    rw [map_mul, StarHomClass.map_star]
    exact s.nonneg _
  real X := by
    change (s.φ (α (star X * X))).im = 0
    rw [map_mul, StarHomClass.map_star]
    exact s.real _

theorem comap_apply (α : A ≃⋆ₐ[ℂ] A) (X : A) : (s.comap α).φ X = s.φ (α X) := rfl

/-- M4-T029. The covariance of the transported state is the covariance of the transported
elements. -/
theorem cov_comap (α : A ≃⋆ₐ[ℂ] A) (X Y : A) : (s.comap α).cov X Y = s.cov (α X) (α Y) := by
  rw [cov_eq, cov_eq, comap_apply, comap_apply, comap_apply, map_mul, StarHomClass.map_star]

/-- M4-T029. Dual dilation by an automorphism: if `α X = a⁻¹ X` and `α Y = a Y` with `a` real
and non-zero, the transported state has `Γ(X,X)` divided by `a²`, `Γ(Y,Y)` multiplied by `a²`
and `Γ(X,Y)` unchanged. -/
theorem cov_comap_dilation (α : A ≃⋆ₐ[ℂ] A) (a : ℝ) (ha : a ≠ 0) (X Y : A)
    (hX : α X = ((a : ℂ)⁻¹) • X) (hY : α Y = (a : ℂ) • Y) :
    (s.comap α).cov X X = ((a : ℂ)⁻¹) ^ 2 * s.cov X X ∧
    (s.comap α).cov Y Y = (a : ℂ) ^ 2 * s.cov Y Y ∧
    (s.comap α).cov X Y = s.cov X Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cov_comap, hX, (s.cov_dilation a X Y).1]
  · rw [cov_comap, hY, (s.cov_dilation a X Y).2]
  · rw [cov_comap, hX, hY, s.cov_dilation_cross a ha]

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
/-- M4-T010. For a projective family `U(a) U(b) = c(a,b) U(a+b)` with `U(0) = 1`, each `U(a)`
an isometry (`U(a)* U(a) = 1`) and `c(a,-a) ≠ 0`:
`U(a)* U(b) = c(a,-a)⁻¹ c(-a,b) U(b-a)`. -/
theorem twisted_star_mul {G : Type*} [AddCommGroup G] (U : G → A) (c : G → G → ℂ)
    (hU : ∀ a b, U a * U b = c a b • U (a + b)) (h0 : U 0 = 1)
    (hiso : ∀ a, star (U a) * U a = 1) (hc : ∀ a, c a (-a) ≠ 0) (a b : G) :
    star (U a) * U b = ((c a (-a))⁻¹ * c (-a) b) • U (b - a) := by
  have h1 : U (-a) = c a (-a) • star (U a) := by
    have := congrArg (fun z => star (U a) * z) (hU a (-a))
    simp only [add_neg_cancel, h0, ← mul_assoc, hiso, one_mul, mul_smul_comm, mul_one] at this
    exact this
  have h2 : star (U a) = (c a (-a))⁻¹ • U (-a) := by
    rw [h1, smul_smul, inv_mul_cancel₀ (hc a), one_smul]
  rw [h2, smul_mul_assoc, hU, smul_smul, neg_add_eq_sub]

/-- M4-T010. In particular the kernel of a projective unitary family is the twisted function
of the difference: `K(a,b) = c(a,-a)⁻¹ c(-a,b) F(b-a)` with `F(a) = φ(U(a))`. -/
theorem State.twisted_kernel {G : Type*} [AddCommGroup G] (s : State A) (U : G → A)
    (c : G → G → ℂ) (hU : ∀ a b, U a * U b = c a b • U (a + b)) (h0 : U 0 = 1)
    (hiso : ∀ a, star (U a) * U a = 1) (hc : ∀ a, c a (-a) ≠ 0) (a b : G) :
    s.φ (star (U a) * U b) = (c a (-a))⁻¹ * c (-a) b * s.φ (U (b - a)) := by
  rw [twisted_star_mul U c hU h0 hiso hc, map_smul, smul_eq_mul]

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable {ι : Type*} [Fintype ι]

omit [StarRing A] [StarModule ℂ A] in
/-- M4-T013. A linear change of a canonical family: if `[R j, R k] = iκ J_{jk}` and
`R' j = Σ_k S_{jk} R k`, then `[R' j, R' l] = iκ (S J Sᵀ)_{jl}`. -/
theorem canonical_family_transform (R : ι → A) (κ : ℂ) (J S : ι → ι → ℂ)
    (hc : ∀ j k, R j * R k - R k * R j = (Complex.I * κ * J j k) • (1 : A)) (j l : ι) :
    (∑ k, S j k • R k) * (∑ m, S l m • R m) - (∑ m, S l m • R m) * (∑ k, S j k • R k)
      = (Complex.I * κ * ∑ k, ∑ m, S j k * J k m * S l m) • (1 : A) := by
  have e1 : (∑ k, S j k • R k) * (∑ m, S l m • R m)
      = ∑ k, ∑ m, (S j k * S l m) • (R k * R m) := by
    rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm]
  have e2 : (∑ m, S l m • R m) * (∑ k, S j k • R k)
      = ∑ k, ∑ m, (S j k * S l m) • (R m * R k) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm, mul_comm]
  rw [e1, e2, ← sum_sub_distrib, mul_sum, sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib, mul_sum, sum_smul]
  refine sum_congr rfl fun m _ => ?_
  rw [← smul_sub, hc, smul_smul]
  congr 1; ring

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarRing A] [StarModule ℂ A] in
/-- M4-T014. Reciprocal dilation preserves the commutator. -/
theorem dilation_commutator (a : ℂ) (ha : a ≠ 0) (X Y : A) :
    (a⁻¹ • X) * (a • Y) - (a • Y) * (a⁻¹ • X) = X * Y - Y * X := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ ha, mul_inv_cancel₀ ha,
    one_smul, one_smul]

end

end AbstractPhysics.AbstractStructure.Statistics
