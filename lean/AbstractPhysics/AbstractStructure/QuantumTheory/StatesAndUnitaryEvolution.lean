import Mathlib

/-!
# States and unitary evolution

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

/-- A unitary that commutes with the energy keeps its expectation. -/
theorem energy_kept {n : Type*} [Fintype n] [DecidableEq n] (U H ρ : Matrix n n ℂ) (hU : U * Uᴴ = 1)
    (hc : U * H = H * U) : (H * (U * ρ * Uᴴ)).trace = (H * ρ).trace := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have e : H * (U * ρ * Uᴴ) = U * (H * ρ) * Uᴴ := by
    calc H * (U * ρ * Uᴴ) = (H * U) * ρ * Uᴴ := by noncomm_ring
      _ = (U * H) * ρ * Uᴴ := by rw [hc]
      _ = U * (H * ρ) * Uᴴ := by noncomm_ring
  rw [e, Matrix.trace_mul_cycle, hU', one_mul]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem unitary_conj_state (U ρ : Matrix n n ℂ) (hU : U * Uᴴ = 1) (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 := by
  refine ⟨h.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hU, one_mul, ht]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

omit [DecidableEq n] in
/-- III.08.T01. A positive semidefinite matrix of non-zero trace divided by its trace is positive
semidefinite of trace one. -/
theorem normalized_state (W : Matrix n n ℂ) (hW : W.PosSemidef) (ht : W.trace ≠ 0) :
    (((W.trace.re)⁻¹ : ℝ) • W).PosSemidef ∧ (((W.trace.re)⁻¹ : ℝ) • W).trace = 1 := by
  have hnn := hW.trace_nonneg
  rw [Complex.nonneg_iff] at hnn
  have hre : W.trace = ((W.trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [← hnn.2]
  have hre0 : W.trace.re ≠ 0 := by
    intro h0
    apply ht
    rw [hre, h0]
    simp
  constructor
  · exact hW.smul (inv_nonneg.mpr hnn.1)
  · rw [Matrix.trace_smul]
    conv_lhs => rw [hre]
    rw [Complex.real_smul]
    norm_cast
    exact inv_mul_cancel₀ hre0

end

end AbstractPhysics.AbstractStructure.QuantumTheory
