import AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates
import Mathlib

/-!
# Measurement

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

variable {n m κ : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Fintype κ]

/-- A matrix orthogonal to every positive semidefinite matrix is nought. -/
theorem eq_zero_of_trace_posSemidef (M : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → (M * ρ).trace = 0) : M = 0 := by
  have q : ∀ x : n → ℂ, star x ⬝ᵥ (M *ᵥ x) = 0 := fun x => by
    have := h _ (Matrix.posSemidef_vecMulVec_self_star x)
    rwa [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at this
  have hz : Matrix.toEuclideanLin M = 0 := by
    rw [← inner_map_self_eq_zero]
    intro x
    have := q x.ofLp
    rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (starRingEnd ℂ) (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) = 0
    rw [this, map_zero]
  exact (Matrix.toEuclideanLin (𝕜 := ℂ)).injective (by simpa using hz)

/-- The weights fix the sum `∑ Kᴴ K`. -/
theorem weights_fix_effect (K : κ → Matrix n n ℂ) (P : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → (∑ a, K a * ρ * (K a)ᴴ).trace = (P * ρ).trace) :
    ∑ a, (K a)ᴴ * K a = P := by
  rw [← sub_eq_zero]
  refine eq_zero_of_trace_posSemidef _ fun ρ hρ => ?_
  rw [Matrix.sub_mul, Matrix.trace_sub, ← h ρ hρ, sub_eq_zero, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.trace_mul_cycle (K a) ρ]

/-- The update rule as a theorem: weights `tr(P ρ)` and no change of the states for which the outcome is
certain leave only `ρ ↦ P ρ P`. -/
theorem update_unique (K : κ → Matrix n n ℂ) (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (hw : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → (∑ a, K a * ρ * (K a)ᴴ).trace = (P * ρ).trace)
    (hc : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → P * ρ * P = ρ → ∑ a, K a * ρ * (K a)ᴴ = ρ)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : ∑ a, K a * ρ * (K a)ᴴ = P * ρ * P := by
  have hs := weights_fix_effect K P hw
  have hPc : P * (1 - P) = 0 := by rw [mul_sub, hP2, mul_one, sub_self]
  have hz : ∑ a, (K a * (1 - P))ᴴ * (K a * (1 - P)) = 0 := by
    calc _ = (1 - P)ᴴ * (∑ a, (K a)ᴴ * K a) * (1 - P) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_mul]; noncomm_ring
      _ = 0 := by rw [hs, mul_assoc, hPc, mul_zero]
  have hk : ∀ a, K a * P = K a := fun a => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      (Matrix.posSemidef_conjTranspose_mul_self (K a * (1 - P))).trace_nonneg)).mp
      (by rw [← Matrix.trace_sum, hz, Matrix.trace_zero]) a (Finset.mem_univ a)
    have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hf := hc (P * ρ * P) (projection_update_posSemidef P ρ hP hρ) (projection_update_repeats P ρ hP2)
  rw [← hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk' : P * (K a)ᴴ = (K a)ᴴ := by
    have := congrArg conjTranspose (hk a); rwa [conjTranspose_mul, hP] at this
  calc K a * ρ * (K a)ᴴ = (K a * P) * ρ * (P * (K a)ᴴ) := by rw [hk, hk']
    _ = K a * (P * ρ * P) * (K a)ᴴ := by noncomm_ring

/-- Projections that sum to one exclude each other: `P_b P_a = 0` need not be assumed. -/
theorem complete_projections_orthogonal [DecidableEq κ] (P : κ → Matrix n n ℂ) (hP : ∀ a, (P a)ᴴ = P a)
    (hP2 : ∀ a, P a * P a = P a) (hs : ∑ a, P a = 1) (a b : κ) (hab : b ≠ a) : P b * P a = 0 := by
  have h1 : ∑ c, (P c * P a)ᴴ * (P c * P a) = P a := by
    calc _ = P a * (∑ c, P c) * P a := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [conjTranspose_mul, hP, hP]
          calc P a * P c * (P c * P a) = P a * (P c * P c) * P a := by noncomm_ring
            _ = _ := by rw [hP2]
      _ = P a := by rw [hs, mul_one, hP2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hP2, hP, hP2, add_eq_left] at h1
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      (Matrix.posSemidef_conjTranspose_mul_self (P c * P a)).trace_nonneg)).mp
      (by rw [← Matrix.trace_sum, h1, Matrix.trace_zero]) b (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0

/-- The normalized update is a state. -/
theorem normalized_update_state (P ρ : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) (h : ρ.PosSemidef)
    (hw : (P * ρ).trace ≠ 0) :
    ((P * ρ).trace⁻¹ • (P * ρ * P)).PosSemidef ∧ ((P * ρ).trace⁻¹ • (P * ρ * P)).trace = 1 := by
  have ht : (P * ρ * P).trace = (P * ρ).trace := by rw [Matrix.trace_mul_cycle, hP2]
  have hp := projection_update_posSemidef P ρ hP h
  refine ⟨hp.smul (inv_nonneg.mpr (ht ▸ hp.trace_nonneg)), ?_⟩
  rw [Matrix.trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ hw]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem projection_update_trace (P ρ : Matrix n n ℂ) (hP2 : P * P = P) :
    (P * ρ * P).trace = (P * ρ).trace := by
  rw [Matrix.trace_mul_cycle, hP2]

theorem outcome_weight_nonneg (P ρ : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (h : ρ.PosSemidef) : 0 ≤ (P * ρ).trace := by
  rw [← projection_update_trace P ρ hP2]
  exact (projection_update_posSemidef P ρ hP h).trace_nonneg

theorem nonselective_update_state {ι : Type*} [Fintype ι] (P : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hH : ∀ a, (P a)ᴴ = P a) (hI : ∀ a, P a * P a = P a) (hc : ∑ a, P a = 1)
    (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a, P a * ρ * P a).PosSemidef ∧ (∑ a, P a * ρ * P a).trace = 1 := by
  have e : ∑ a, P a * ρ * P a = ∑ a, P a * ρ * (P a)ᴴ := by simp_rw [hH]
  rw [e]
  refine ⟨kraus_posSemidef P ρ h, ?_⟩
  rw [kraus_trace_preserved P ρ (by simp_rw [hH, hI]; exact hc), ht]

/-- The selected part of a state coupled to a register, for any finite index sets. -/

theorem coupled_selective_update (c : n → m) (ρ : Matrix n n ℂ) (a : m) :
    partialTrace (fun p q : n × m =>
        if p.2 = a ∧ q.2 = a then (if c p.1 = p.2 ∧ c q.1 = q.2 then ρ p.1 q.1 else 0) else 0)
      = Matrix.diagonal (fun i => if c i = a then (1 : ℂ) else 0) * ρ
          * Matrix.diagonal (fun i => if c i = a then (1 : ℂ) else 0) := by
  ext i j
  simp only [partialTrace, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hi : c i = a <;> by_cases hj : c j = a <;> simp [hi, hj]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ a) h

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- III.03.T01. For a state `ρ ≥ 0` and an effect of the form `Bᴴ B` (every positive semidefinite matrix is
of this form), the weight `tr (ρ Bᴴ B)` is non-negative. -/
theorem effect_weight_nonneg (ρ B : Matrix n n ℂ) (h : ρ.PosSemidef) : 0 ≤ (ρ * (Bᴴ * B)).trace := by
  have e : (ρ * (Bᴴ * B)).trace = (B * ρ * Bᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e]
  exact (h.mul_mul_conjTranspose_same B).trace_nonneg

/-- The same for an effect given as a positive semidefinite matrix. -/
theorem effect_weight_nonneg_general (ρ E : Matrix n n ℂ) (h : ρ.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (ρ * E).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [hB, Matrix.star_eq_conjTranspose]
  exact effect_weight_nonneg ρ B h

end

end AbstractPhysics.AbstractStructure.QuantumTheory
