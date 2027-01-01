import Mathlib

/-!
# Shared basis

Node of the theory: `Unification.QuantumClassicalCorrespondence`.
-/

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- IV.03.T01, the corollary in a shared basis. If a state and a quantity are both diagonal in one
orthonormal basis (the columns of `U`), the trace expectation is the classical sum of weights times
values. -/
theorem shared_basis_expectation (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (p a : n → ℂ) :
    ((U * Matrix.diagonal p * Uᴴ) * (U * Matrix.diagonal a * Uᴴ)).trace = ∑ i, p i * a i := by
  have e : (U * Matrix.diagonal p * Uᴴ) * (U * Matrix.diagonal a * Uᴴ)
      = U * (Matrix.diagonal p * Matrix.diagonal a) * Uᴴ := by
    calc (U * Matrix.diagonal p * Uᴴ) * (U * Matrix.diagonal a * Uᴴ)
        = U * Matrix.diagonal p * (Uᴴ * U) * Matrix.diagonal a * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal p * Matrix.diagonal a) * Uᴴ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]

/-- IV.03.T01, the limitation. For the state `diag (1, 0)` and the quantity `[[0, 1], [1, 0]]`, which do
not commute: the expectation equals the sum of weights times diagonal entries, but for the square of the
quantity it does not (`1` against `0`). -/
theorem noncommuting_expectation_example :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    ρ * A ≠ A * ρ ∧ (ρ * A).trace = ∑ i, ρ i i * A i i ∧ (ρ * (A * A)).trace = 1
      ∧ ∑ i, ρ i i * (A i i) ^ 2 = 0 := by
  intro ρ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [ρ, A, Matrix.mul_apply, Fin.sum_univ_two] at this
  · simp [ρ, A, Matrix.trace_fin_two, Fin.sum_univ_two]
  · simp [ρ, A, Matrix.trace_fin_two]
  · simp [ρ, A, Fin.sum_univ_two]

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence
