import AbstractPhysics.AbstractStructure.Statistics.Covariance
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import AbstractPhysics.AbstractStructure.Statistics.MeansOfProducts

/-!
# Vector states

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.Statistics

section

open Matrix ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `⟨w, w⟩` is a non-negative real number. -/
theorem star_dotProduct_self (w : n → ℂ) :
    star w ⬝ᵥ w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj]

/-- The state `M ↦ N⁻¹ ⟨v, M v⟩` given by a vector `v` with `⟨v, v⟩ = N > 0`. -/
noncomputable def rayState (v : n → ℂ) (N : ℝ) (hN : 0 < N) (hv : star v ⬝ᵥ v = (N : ℂ)) :
    State (Matrix n n ℂ) where
  φ :=
    { toFun := fun M => ((N : ℂ)⁻¹) * (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun M M' => by rw [add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun c M => by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring }
  map_one := by
    change ((N : ℂ)⁻¹) * (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v) = 1
    rw [one_mulVec, hv, inv_mul_cancel₀]
    exact_mod_cast hN.ne'
  nonneg M := by
    change 0 ≤ (((N : ℂ)⁻¹) * (star v ⬝ᵥ (star M * M) *ᵥ v)).re
    have e : star v ⬝ᵥ (star M * M) *ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose]
    rw [e, star_dotProduct_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  real M := by
    change (((N : ℂ)⁻¹) * (star v ⬝ᵥ (star M * M) *ᵥ v)).im = 0
    have e : star v ⬝ᵥ (star M * M) *ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose]
    rw [e, star_dotProduct_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem rayState_apply (v : n → ℂ) (N : ℝ) (hN : 0 < N) (hv : star v ⬝ᵥ v = (N : ℂ))
    (M : Matrix n n ℂ) : (rayState v N hN hv).φ M = ((N : ℂ)⁻¹) * (star v ⬝ᵥ M *ᵥ v) := rfl

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.Statistics

section

open Matrix ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

open Kronecker

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The product vector `v ⊗ w`. -/
def prodVec (v : n → ℂ) (w : m → ℂ) : n × m → ℂ := fun p => v p.1 * w p.2

/-- The form of a product vector on a Kronecker product factorizes. -/
theorem prodVec_kronecker (v : n → ℂ) (w : m → ℂ) (M : Matrix n n ℂ) (M' : Matrix m m ℂ) :
    star (prodVec v w) ⬝ᵥ (M ⊗ₖ M') *ᵥ prodVec v w
      = (star v ⬝ᵥ M *ᵥ v) * (star w ⬝ᵥ M' *ᵥ w) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Pi.star_apply,
    prodVec, star_mul']
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem prodVec_norm (v : n → ℂ) (w : m → ℂ) (N N' : ℝ) (hv : star v ⬝ᵥ v = (N : ℂ))
    (hw : star w ⬝ᵥ w = (N' : ℂ)) :
    star (prodVec v w) ⬝ᵥ prodVec v w = ((N * N' : ℝ) : ℂ) := by
  have h := prodVec_kronecker v w 1 1
  rw [one_kronecker_one, one_mulVec, one_mulVec, one_mulVec, hv, hw] at h
  rw [h]; push_cast; ring

/-- QU-T010. The product of two vector states is the vector state of the product vector. -/
noncomputable def prodState (v : n → ℂ) (w : m → ℂ) (N N' : ℝ) (hN : 0 < N) (hN' : 0 < N')
    (hv : star v ⬝ᵥ v = (N : ℂ)) (hw : star w ⬝ᵥ w = (N' : ℂ)) :
    State (Matrix (n × m) (n × m) ℂ) :=
  rayState (prodVec v w) (N * N') (mul_pos hN hN') (prodVec_norm v w N N' hv hw)

/-- QU-T010. In a product state the mean of a product of elements of the two parts is the
product of the means. -/
theorem prodState_kronecker (v : n → ℂ) (w : m → ℂ) (N N' : ℝ) (hN : 0 < N) (hN' : 0 < N')
    (hv : star v ⬝ᵥ v = (N : ℂ)) (hw : star w ⬝ᵥ w = (N' : ℂ))
    (M : Matrix n n ℂ) (M' : Matrix m m ℂ) :
    (prodState v w N N' hN hN' hv hw).φ (M ⊗ₖ M')
      = (rayState v N hN hv).φ M * (rayState w N' hN' hw).φ M' := by
  rw [prodState, rayState_apply, rayState_apply, rayState_apply, prodVec_kronecker]
  push_cast
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  field_simp

/-- QU-T010. In a product state, elements of the two parts have zero covariance. -/
theorem prodState_cov (v : n → ℂ) (w : m → ℂ) (N N' : ℝ) (hN : 0 < N) (hN' : 0 < N')
    (hv : star v ⬝ᵥ v = (N : ℂ)) (hw : star w ⬝ᵥ w = (N' : ℂ))
    (M : Matrix n n ℂ) (M' : Matrix m m ℂ) :
    (prodState v w N N' hN hN' hv hw).cov (M ⊗ₖ (1 : Matrix m m ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ M')
      = 0 := by
  apply State.cov_of_factorizing
  have e : star (M ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ M') = (star M) ⊗ₖ M' := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, star_eq_conjTranspose]
  have s1 : (rayState w N' hN' hw).φ 1 = 1 := (rayState w N' hN' hw).map_one
  have s2 : (rayState v N hN hv).φ 1 = 1 := (rayState v N hN hv).map_one
  rw [e, prodState_kronecker, prodState_kronecker, prodState_kronecker, s1, s2, mul_one, one_mul,
    State.map_star]

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
