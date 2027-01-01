import Mathlib
import AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin

/-!
# State and reading vector

Node of the theory: `Unification.QuantumClassicalCorrespondence`.
-/

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

open AbstractPhysics.AbstractStructure.Action

section

open Matrix Finset

/-- The matrix `½ (1 + r · σ)` of a vector `r`. -/
noncomputable def stateOfVector (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + dirMatrix r)

/-- The vector of the three readings `Tr (ρ σ_k)` of a matrix, real parts. -/
noncomputable def vectorOfState (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(ρ 0 1 + ρ 1 0).re, (Complex.I * (ρ 0 1 - ρ 1 0)).re, (ρ 0 0 - ρ 1 1).re]

/-- The vector of the matrix of a vector is that vector. -/
theorem vector_of_state_of_vector (r : Fin 3 → ℝ) : vectorOfState (stateOfVector r) = r := by
  funext k
  fin_cases k <;> simp [vectorOfState, stateOfVector, dirMatrix] <;> ring

/-- Every Hermitian matrix of trace one is the matrix of its vector: with the previous statement, the
correspondence is one to one between the vectors and the Hermitian matrices of trace one. -/
theorem state_of_vector_of_state (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hH : ρᴴ = ρ) (ht : ρ.trace = 1) :
    stateOfVector (vectorOfState ρ) = ρ := by
  have h00 : star (ρ 0 0) = ρ 0 0 := by
    have := congrFun (congrFun hH 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h11 : star (ρ 1 1) = ρ 1 1 := by
    have := congrFun (congrFun hH 1) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h01 : star (ρ 1 0) = ρ 0 1 := by
    have := congrFun (congrFun hH 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have ht' : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace_fin_two] using ht
  have i00 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp at this
    linarith
  have i11 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im h11
    simp at this
    linarith
  have r01 : (ρ 1 0).re = (ρ 0 1).re := by
    have := congrArg Complex.re h01
    simpa using this
  have i01 : (ρ 1 0).im = -(ρ 0 1).im := by
    have := congrArg Complex.im h01
    simp at this
    linarith
  have tr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re ht'
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [stateOfVector, vectorOfState, dirMatrix, i00, i11, r01, i01] <;>
    linarith

/-- The matrix of a vector has trace one. -/
theorem state_trace (r : Fin 3 → ℝ) : (stateOfVector r).trace = 1 := by
  simp [stateOfVector, dirMatrix, Matrix.trace_fin_two]

/-- The matrix of a vector is Hermitian. -/
theorem state_hermitian (r : Fin 3 → ℝ) : (stateOfVector r)ᴴ = stateOfVector r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stateOfVector, dirMatrix, Matrix.conjTranspose_apply] <;> ring

/-- The determinant: a quarter of one minus the squared length. With trace one, the matrix is positive
semidefinite exactly when this is not negative. -/
theorem state_det (r : Fin 3 → ℝ) :
    (stateOfVector r).det = ((1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) / 4 : ℝ) := by
  simp [stateOfVector, dirMatrix, Matrix.det_fin_two]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The trace of the square: half of one plus the squared length. -/
theorem state_purity (r : Fin 3 → ℝ) :
    (stateOfVector r * stateOfVector r).trace = ((1 + (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) / 2 : ℝ) := by
  simp [stateOfVector, dirMatrix, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- A reading along a direction `m` is the scalar product of the two vectors. -/
theorem state_reading (r m : Fin 3 → ℝ) :
    (stateOfVector r * dirMatrix m).trace = ((r 0 * m 0 + r 1 * m 1 + r 2 * m 2 : ℝ) : ℂ) := by
  simp [stateOfVector, dirMatrix, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

/-- The rate of the state under the generator `½ b · σ` is the matrix part of the vector product
`b × r`: the equation of the state is the precession of its vector. -/
theorem state_rate (b r : Fin 3 → ℝ) :
    (-Complex.I) • (((1 / 2 : ℂ) • dirMatrix b) * stateOfVector r
        - stateOfVector r * ((1 / 2 : ℂ) • dirMatrix b))
      = (1 / 2 : ℂ) • dirMatrix (crossProduct b r) := by
  have key := dirMatrix_bracket b r
  have e : ((1 / 2 : ℂ) • dirMatrix b) * stateOfVector r - stateOfVector r * ((1 / 2 : ℂ) • dirMatrix b)
      = (1 / 4 : ℂ) • (dirMatrix b * dirMatrix r - dirMatrix r * dirMatrix b) := by
    unfold stateOfVector
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul,
      Matrix.mul_one, Matrix.one_mul]
    module
  rw [e, key, smul_smul, smul_smul]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The loss for a pair, first part. Two matrices of a pair of two-level systems (the uniform one and the
antisymmetric one) with the same six local readings, all nought. Index of the pair: `0,1,2,3` for
`(0,0),(0,1),(1,0),(1,1)`. -/
theorem pair_marginals_equal :
    let mixed : Matrix (Fin 4) (Fin 4) ℂ := (1 / 4 : ℂ) • 1
    let anti : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 1 / 2, -1 / 2, 0; 0, -1 / 2, 1 / 2, 0; 0, 0, 0, 0]
    let x1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    let y1 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
    let z1 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
    let x2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
    let y2 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0]
    let z2 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
    mixed.trace = 1 ∧ anti.trace = 1 ∧
    (∀ O ∈ ({x1, y1, z1, x2, y2, z2} : Set (Matrix (Fin 4) (Fin 4) ℂ)),
      (mixed * O).trace = 0 ∧ (anti * O).trace = 0) := by
  intro mixed anti x1 y1 z1 x2 y2 z2
  refine ⟨?_, ?_, ?_⟩
  · simp [mixed, Matrix.trace]
  · simp [anti, Matrix.trace, Fin.sum_univ_four]
    norm_num
  · intro O hO
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hO
    rcases hO with rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;>
      simp [mixed, anti, x1, y1, z1, x2, y2, z2, Matrix.trace, Fin.sum_univ_four]

/-- The loss for a pair, second part. Three matrices with all local readings nought (the uniform one, the
antisymmetric one, and the equal mixture of the two opposite arrangements) are told apart by two readings
of both members together: `(0, −1, −1)` in the product of the third components and `(0, −1, 0)` in the
product of the first. -/
theorem pair_correlation_differs :
    let mixed : Matrix (Fin 4) (Fin 4) ℂ := (1 / 4 : ℂ) • 1
    let anti : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 1 / 2, -1 / 2, 0; 0, -1 / 2, 1 / 2, 0; 0, 0, 0, 0]
    let opp : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 0]
    let zz : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]
    let xx : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    ((mixed * zz).trace = 0 ∧ (anti * zz).trace = -1 ∧ (opp * zz).trace = -1) ∧
    ((mixed * xx).trace = 0 ∧ (anti * xx).trace = -1 ∧ (opp * xx).trace = 0) := by
  intro mixed anti opp zz xx
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [mixed, zz, Matrix.trace, Fin.sum_univ_four]
  · simp [anti, zz, Matrix.trace, Fin.sum_univ_four]
    norm_num
  · simp [opp, zz, Matrix.trace, Fin.sum_univ_four]
    norm_num
  · simp [mixed, xx, Matrix.trace, Fin.sum_univ_four]
  · simp [anti, xx, Matrix.trace, Fin.sum_univ_four]
  · simp [opp, xx, Matrix.trace, Fin.sum_univ_four]

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence
