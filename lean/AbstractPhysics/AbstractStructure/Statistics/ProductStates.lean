import AbstractPhysics.AbstractStructure.Statistics.Covariance
import AbstractPhysics.AbstractStructure.Statistics.MeansOfProducts
import AbstractPhysics.AbstractStructure.Statistics.GeneratingKernels
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Product states

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Matrix ComplexOrder

open scoped TensorProduct Kronecker

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- M4-T034. The Gram matrix of a finite family in a state is positive semidefinite. -/
theorem State.gram_posSemidef (s : State A) {ι : Type*} [Fintype ι] (a : ι → A) :
    (Matrix.of fun i j => s.φ (star (a i) * a j)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, of_apply]
    rw [RCLike.star_def, ← s.map_star, star_mul, star_star]
  · have e : star x ⬝ᵥ ((Matrix.of fun i j => s.φ (star (a i) * a j)) *ᵥ x)
        = s.φ (star (∑ i, x i • a i) * ∑ j, x j • a j) := by
      rw [star_sum, Finset.sum_mul, map_sum]
      simp only [dotProduct, mulVec, of_apply, Pi.star_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, RCLike.star_def]
      ring
    rw [e]
    exact RCLike.nonneg_iff.mpr ⟨s.nonneg _, s.real _⟩

/-- M4-T034. The sum of the entrywise products of two positive semidefinite matrices is
nonnegative. -/
theorem schur_sum_nonneg {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ ∑ i, ∑ j, M i j * N i j := by
  classical
  have h := (hM.kronecker hN).dotProduct_mulVec_nonneg
    (fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)
  have e : star (fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)
        ⬝ᵥ ((M ⊗ₖ N) *ᵥ fun p : ι × ι => if p.1 = p.2 then (1 : ℂ) else 0)
      = ∑ i, ∑ j, M i j * N i j := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, apply_ite]
  rw [e] at h
  exact h

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Matrix ComplexOrder

open scoped TensorProduct Kronecker

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The product functional on the tensor product. -/
noncomputable def tensorφ (s : State A) (t : State B) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map s.φ t.φ

theorem tensorφ_tmul (s : State A) (t : State B) (a : A) (b : B) :
    tensorφ s t (a ⊗ₜ[ℂ] b) = s.φ a * t.φ b := by
  simp [tensorφ]

theorem tensorφ_sq (s : State A) (t : State B) (z : A ⊗[ℂ] B) :
    0 ≤ tensorφ s t (star z * z) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  have e : tensorφ s t (star (∑ i ∈ S, i.1 ⊗ₜ[ℂ] i.2) * ∑ i ∈ S, i.1 ⊗ₜ[ℂ] i.2)
      = ∑ i : S, ∑ j : S, (Matrix.of fun i j : S => s.φ (star (i : A × B).1 * (j : A × B).1)) i j
          * (Matrix.of fun i j : S => t.φ (star (i : A × B).2 * (j : A × B).2)) i j := by
    rw [star_sum, Finset.sum_mul, map_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorφ_tmul]
    rfl
  rw [e]
  exact schur_sum_nonneg _ _ (s.gram_posSemidef _) (t.gram_posSemidef _)

/-- M4-T034. The product of two states, a state on the tensor product of the algebras. -/
noncomputable def tensor (s : State A) (t : State B) : State (A ⊗[ℂ] B) where
  φ := tensorφ s t
  map_one := by
    rw [Algebra.TensorProduct.one_def, tensorφ_tmul, s.map_one, t.map_one, mul_one]
  nonneg z := (RCLike.nonneg_iff.mp (tensorφ_sq s t z)).1
  real z := (RCLike.nonneg_iff.mp (tensorφ_sq s t z)).2

/-- M4-T034. The product state factorizes on elementary tensors. -/
theorem tensor_tmul (s : State A) (t : State B) (a : A) (b : B) :
    (s.tensor t).φ (a ⊗ₜ[ℂ] b) = s.φ a * t.φ b := tensorφ_tmul s t a b

/-- M4-T034. In the product state, elements of the two parts have zero covariance. -/
theorem tensor_cov (s : State A) (t : State B) (a : A) (b : B) :
    (s.tensor t).cov (a ⊗ₜ[ℂ] (1 : B)) ((1 : A) ⊗ₜ[ℂ] b) = 0 := by
  apply State.cov_of_factorizing
  rw [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_one, one_mul, mul_one,
    tensor_tmul, tensor_tmul, tensor_tmul, t.map_one, s.map_one, mul_one, one_mul,
    State.map_star]

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.AbstractStructure.Statistics

section

open scoped TensorProduct

/-- M4-T036. The tensor product is the universal composite of two parts that commute: for any
algebra `C` containing images of `A` and `B` that commute with one another, there is exactly one
homomorphism of `A ⊗ B` into `C` with `a ⊗ b ↦ f(a) g(b)`. -/
theorem composite_universal {A B C : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Ring C] [Algebra ℂ C] (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C)
    (hfg : ∀ x y, Commute (f x) (g y)) :
    ∃ Φ : A ⊗[ℂ] B →ₐ[ℂ] C, (∀ a b, Φ (a ⊗ₜ[ℂ] b) = f a * g b)
      ∧ ∀ Ψ : A ⊗[ℂ] B →ₐ[ℂ] C, (∀ a b, Ψ (a ⊗ₜ[ℂ] b) = f a * g b) → Ψ = Φ := by
  refine ⟨Algebra.TensorProduct.lift f g hfg, fun a b => Algebra.TensorProduct.lift_tmul f g hfg a b,
    fun Ψ hΨ => ?_⟩
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [hΨ, Algebra.TensorProduct.lift_tmul]

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open scoped TensorProduct

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- M4-T037. In a product state the covariance of two elements of the first part is their
covariance in the state of that part. -/
theorem tensor_cov_left (s : State A) (t : State B) (a a' : A) :
    (s.tensor t).cov (a ⊗ₜ[ℂ] (1 : B)) (a' ⊗ₜ[ℂ] (1 : B)) = s.cov a a' := by
  rw [cov_eq, cov_eq, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_one,
    one_mul, tensor_tmul, tensor_tmul, tensor_tmul, t.map_one, mul_one, mul_one, mul_one]

/-- M4-T037. The same for the second part. -/
theorem tensor_cov_right (s : State A) (t : State B) (b b' : B) :
    (s.tensor t).cov ((1 : A) ⊗ₜ[ℂ] b) ((1 : A) ⊗ₜ[ℂ] b') = t.cov b b' := by
  rw [cov_eq, cov_eq, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_one,
    one_mul, tensor_tmul, tensor_tmul, tensor_tmul, s.map_one, one_mul, one_mul, one_mul]

/-- M4-T037. The two regimes coexist in one composite. Let `α`, `β` be automorphisms of the
algebra of one system with `α X = a⁻¹ X`, `α Y = a Y` and `β X = a X`, `β Y = a⁻¹ Y`. In the
product of the two transported states the first part has `Γ(X,X)` divided by `a²` and `Γ(Y,Y)`
multiplied by `a²`, the second part the reverse, and the two parts are uncorrelated. -/
theorem regimes_coexist (s : State A) (α β : A ≃⋆ₐ[ℂ] A) (a : ℝ) (ha : a ≠ 0) (X Y : A)
    (hαX : α X = ((a : ℂ)⁻¹) • X) (hαY : α Y = (a : ℂ) • Y)
    (hβX : β X = ((a⁻¹ : ℝ) : ℂ)⁻¹ • X) (hβY : β Y = ((a⁻¹ : ℝ) : ℂ) • Y) :
    ((s.comap α).tensor (s.comap β)).cov (X ⊗ₜ[ℂ] 1) (X ⊗ₜ[ℂ] 1) = ((a : ℂ)⁻¹) ^ 2 * s.cov X X
      ∧ ((s.comap α).tensor (s.comap β)).cov (Y ⊗ₜ[ℂ] 1) (Y ⊗ₜ[ℂ] 1) = (a : ℂ) ^ 2 * s.cov Y Y
      ∧ ((s.comap α).tensor (s.comap β)).cov (1 ⊗ₜ[ℂ] X) (1 ⊗ₜ[ℂ] X)
          = ((((a⁻¹ : ℝ) : ℂ))⁻¹) ^ 2 * s.cov X X
      ∧ ((s.comap α).tensor (s.comap β)).cov (1 ⊗ₜ[ℂ] Y) (1 ⊗ₜ[ℂ] Y)
          = ((a⁻¹ : ℝ) : ℂ) ^ 2 * s.cov Y Y
      ∧ ((s.comap α).tensor (s.comap β)).cov (X ⊗ₜ[ℂ] 1) (1 ⊗ₜ[ℂ] Y) = 0 := by
  have h1 := s.cov_comap_dilation α a ha X Y hαX hαY
  have h2 := s.cov_comap_dilation β a⁻¹ (inv_ne_zero ha) X Y hβX hβY
  exact ⟨by rw [tensor_cov_left, h1.1], by rw [tensor_cov_left, h1.2.1],
    by rw [tensor_cov_right, h2.1], by rw [tensor_cov_right, h2.2.1], tensor_cov _ _ _ _⟩

end

end AbstractPhysics.AbstractStructure.Statistics.State
