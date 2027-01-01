import Mathlib

/-!
# Directions and spin

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

open Matrix

/-- The traceless self-adjoint two-by-two matrix of a direction. -/
def dirMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u 2 : ℂ), (u 0 : ℂ) - Complex.I * (u 1 : ℂ); (u 0 : ℂ) + Complex.I * (u 1 : ℂ), -(u 2 : ℂ)]

theorem dirMatrix_mul (u v : Fin 3 → ℝ) :
    dirMatrix u * dirMatrix v = ((u ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • dirMatrix (u ⨯₃ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dirMatrix, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three, cross_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem dirMatrix_bracket (u v : Fin 3 → ℝ) :
    dirMatrix u * dirMatrix v - dirMatrix v * dirMatrix u = (2 * Complex.I) • dirMatrix (u ⨯₃ v) := by
  rw [dirMatrix_mul, dirMatrix_mul, dotProduct_comm v u, ← neg_cross v u]
  have h : dirMatrix (-(v ⨯₃ u)) = -dirMatrix (v ⨯₃ u) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix] <;> ring
  rw [h]; ext i j; simp; ring

theorem dirMatrix_injective : Function.Injective dirMatrix := by
  intro u v h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [dirMatrix] at h00 h10
  have hr := congrArg Complex.re h10
  have hi := congrArg Complex.im h10
  simp at hr hi
  funext i; fin_cases i
  · exact hr
  · exact hi
  · exact_mod_cast h00

theorem dirMatrix_sq (u : Fin 3 → ℝ) :
    dirMatrix u * dirMatrix u = ((u ⬝ᵥ u : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [dirMatrix_mul, cross_self]
  have : dirMatrix 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix]
  rw [this]; simp

theorem direction_state (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    let P := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + dirMatrix u)
    P * P = P ∧ P.trace = 1 ∧ dirMatrix u * P = P := by
  have hsq := dirMatrix_sq u
  rw [hu] at hsq
  simp only [Complex.ofReal_one, one_smul] at hsq
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hsq]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + dirMatrix u + (dirMatrix u + 1) = (2 : ℂ) • (1 + dirMatrix u) by
      rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  · simp [dirMatrix, Matrix.trace, Fin.sum_univ_two]; ring
  · rw [mul_smul_comm, mul_add, mul_one, hsq, add_comm]

theorem opposite_direction_state (u : Fin 3 → ℝ) :
    (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + dirMatrix u) + (1 / 2 : ℂ) • (1 + dirMatrix (-u)) = 1 := by
  have h : dirMatrix (-u) = -dirMatrix u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dirMatrix] <;> ring
  rw [h, ← smul_add]
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + dirMatrix u + (1 + -dirMatrix u) = (2 : ℂ) • 1 by rw [two_smul]; abel]
  rw [smul_smul]; norm_num

/-- The generator of turnings of space about a direction: `w ↦ u × w`. The generators have the bracket of
the cross product; this is the realization by turnings in space of the same bracket. -/
theorem turning_generator_bracket (u v w : Fin 3 → ℝ) :
    u ⨯₃ (v ⨯₃ w) - v ⨯₃ (u ⨯₃ w) = (u ⨯₃ v) ⨯₃ w := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Half the matrix of a direction: `S u = M u / 2`. Its bracket is `[S u, S v] = i S (u × v)`, the form in
which the relation is the same for realizations of every size. -/
theorem halfDirMatrix_bracket (u v : Fin 3 → ℝ) :
    ((1 / 2 : ℂ) • dirMatrix u) * ((1 / 2 : ℂ) • dirMatrix v) - ((1 / 2 : ℂ) • dirMatrix v) * ((1 / 2 : ℂ) • dirMatrix u)
      = Complex.I • ((1 / 2 : ℂ) • dirMatrix (u ⨯₃ v)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, dirMatrix_bracket, smul_smul, smul_smul]
  congr 1; ring

/-- The matrix that turns directions about the third axis, built from the half angle. -/
noncomputable def halfTurn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(θ / 2 : ℂ) * Complex.I), 0; 0, Complex.exp ((θ / 2 : ℂ) * Complex.I)]

/-- The turning of directions about the third axis by the angle `θ`. -/
noncomputable def turnAboutThird (θ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1, u 2]

theorem halfTurn_full : halfTurn (2 * Real.pi) = -1 ∧ ∀ u, turnAboutThird (2 * Real.pi) u = u := by
  have e2 : Complex.exp ((((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) = -1 := by
    push_cast
    rw [show 2 * (Real.pi : ℂ) / 2 * Complex.I = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have e1 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, e2]; norm_num
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [halfTurn, e1, e2]
  · intro u; funext i; fin_cases i <;> simp [turnAboutThird]

end

end AbstractPhysics.AbstractStructure.Action
