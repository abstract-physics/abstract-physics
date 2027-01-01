import Mathlib

/-!
# Rotation algebra

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

open Matrix

/-- The generator of a turning: `v ↦ ω × v`. -/
def crossMat {R : Type*} [CommRing R] (w : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]

theorem crossMat_mulVec {R : Type*} [CommRing R] (w v : Fin 3 → R) :
    crossMat w *ᵥ v = w ⨯₃ v := by
  ext i
  fin_cases i <;> simp [crossMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

theorem crossMat_sq {R : Type*} [CommRing R] (w : Fin 3 → R) :
    crossMat w * crossMat w
      = Matrix.of (fun i j => w i * w j) - (w ⬝ᵥ w) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem crossMat_sq_apply_axis {R : Type*} [CommRing R] (w : Fin 3 → R) :
    (crossMat w * crossMat w) *ᵥ w = 0 := by
  ext i
  fin_cases i <;>
    simp [crossMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem crossMat_sq_trace {R : Type*} [CommRing R] (w : Fin 3 → R) :
    (crossMat w * crossMat w).trace = -2 * (w ⬝ᵥ w) := by
  simp [crossMat, Matrix.trace, dotProduct, Fin.sum_univ_three]
  ring

theorem crossMat_bracket {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    crossMat u * crossMat v - crossMat v * crossMat u = crossMat (u ⨯₃ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMat, cross_apply] <;> ring

/-- A scalar source permits only rest: if the square of the generator of a turning is a multiple of the
identity, the turning is nought. -/
theorem crossMat_sq_scalar (w : Fin 3 → ℝ) (k : ℝ)
    (h : crossMat w * crossMat w = k • (1 : Matrix (Fin 3) (Fin 3) ℝ)) : w = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  simp [crossMat, Matrix.mul_apply, Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
  have a : w 0 * w 0 = w 1 * w 1 := by linarith
  have b : w 1 * w 1 = w 2 * w 2 := by linarith
  have t : w 0 * w 0 = 0 := by
    rcases h01 with h' | h'
    · rw [a, h']; ring
    · rw [h']; ring
  have e0 : w 0 = 0 := mul_self_eq_zero.mp t
  have e1 : w 1 = 0 := mul_self_eq_zero.mp (by rw [← a, t])
  have e2 : w 2 = 0 := mul_self_eq_zero.mp (by rw [← b, ← a, t])
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- Raising on coefficient functions of the monomial lattice: `E b_k = k b_{k-1}`. -/
def ladderE (f : ℤ → ℚ) : ℤ → ℚ := fun k => (k + 1) * f (k + 1)

/-- Lowering: `F b_k = (n - k) b_{k+1}`. -/
def ladderF (n : ℚ) (f : ℤ → ℚ) : ℤ → ℚ := fun k => (n - k + 1) * f (k - 1)

/-- The weight operator: `H b_k = (n - 2k) b_k`. -/
def ladderH (n : ℚ) (f : ℤ → ℚ) : ℤ → ℚ := fun k => (n - 2 * k) * f k

theorem ladder_bracket (n : ℚ) (f : ℤ → ℚ) (k : ℤ) :
    ladderE (ladderF n f) k - ladderF n (ladderE f) k = ladderH n f k := by
  simp [ladderE, ladderF, ladderH]
  ring

theorem ladder_weight_raise (n : ℚ) (f : ℤ → ℚ) (k : ℤ) :
    ladderH n (ladderE f) k - ladderE (ladderH n f) k = 2 * ladderE f k := by
  simp [ladderE, ladderH]
  ring

theorem ladder_weight_lower (n : ℚ) (f : ℤ → ℚ) (k : ℤ) :
    ladderH n (ladderF n f) k - ladderF n (ladderH n f) k = -2 * ladderF n f k := by
  simp [ladderF, ladderH]
  ring

/-- The quadratic invariant: `F E + (H/2)(H/2 + 1) = (n/2)(n/2 + 1)`. -/
theorem ladder_quadratic_invariant (n : ℚ) (f : ℤ → ℚ) (k : ℤ) :
    ladderF n (ladderE f) k + (1 / 2) * ladderH n (fun j => (1 / 2) * ladderH n f j + f j) k
      = (n / 2) * (n / 2 + 1) * f k := by
  simp [ladderE, ladderF, ladderH]
  ring

/-- Termination: the step after the last is nought. -/
theorem ladder_terminates (n : ℕ) (f : ℤ → ℚ) : ladderF (n : ℚ) f ((n : ℤ) + 1) = 0 := by
  simp [ladderF]

/-- The raising operator gives nought below the first step. -/
theorem ladder_raise_start (f : ℤ → ℚ) : ladderE f (-1) = 0 := by
  simp [ladderE]

/-- A sum of squares in closed form, for the sum of the squared weights. -/
theorem sum_sq_shift (a : ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (a - 2 * (k : ℚ)) ^ 2
      = m * a ^ 2 - 2 * a * (m * (m - 1)) + (2 / 3) * (m * (m - 1) * (2 * m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The sum of the squares of the weights `n/2 − k`, `k = 0, …, n`. -/
theorem sum_sq_weights (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((n : ℚ) / 2 - (k : ℚ)) ^ 2
      = ((n : ℚ) + 1) * (((n : ℚ) / 2) * ((n : ℚ) / 2 + 1)) / 3 := by
  have h := sum_sq_shift (n : ℚ) (n + 1)
  have e : ∀ k ∈ Finset.range (n + 1), ((n : ℚ) / 2 - (k : ℚ)) ^ 2 = (1 / 4) * ((n : ℚ) - 2 * (k : ℚ)) ^ 2 := by
    intro k _
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h]
  push_cast
  ring

/-- For a unitary matrix, the squared distance from the identity is `2 d − 2 Re Tr U`. -/
theorem chord_sq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    (((1 - U)ᴴ * (1 - U)).trace).re = 2 * (d : ℝ) - 2 * (U.trace).re := by
  have h1 : (1 - U)ᴴ * (1 - U) = 1 - U - Uᴴ + Uᴴ * U := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  rw [h1, hU]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose,
    Fintype.card_fin, Complex.add_re, Complex.sub_re, Complex.natCast_re]
  simp
  ring

theorem two_sub_two_cos (x : ℝ) : 2 - 2 * Real.cos x = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (x / 2)
  have h2 := Real.cos_two_mul (x / 2)
  have e : 2 * (x / 2) = x := by ring
  rw [e] at h2
  nlinarith [h, h2]

/-- The label from the small-angle limit of the squared chord over the squared angle. -/
theorem label_of_limit (s c : ℝ) (hs : 0 ≤ s) (hc : c = s * (s + 1) / 3) :
    s = (Real.sqrt (1 + 12 * c) - 1) / 2 := by
  have e : 1 + 12 * c = (2 * s + 1) ^ 2 := by rw [hc]; ring
  rw [e, Real.sqrt_sq (by linarith)]
  ring

theorem full_turn_chord (n : ℕ) :
    (2 : ℝ) - 2 * (-1) ^ n = if Even n then 0 else 4 := by
  by_cases h : Even n
  · simp [h, Even.neg_one_pow h]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    simp [h, Odd.neg_one_pow ho]
    norm_num

/-- If `b k = a k + a (k + 2) + a (k + 4) + …` (finitely many non-zero terms), then `a k = b k − b (k + 2)`. -/
theorem multiplicity_difference (a : ℕ → ℤ) (N k : ℕ) (ha : ∀ m, N < m → a m = 0) :
    (∑ j ∈ Finset.range (N + 1), a (k + 2 * j)) - (∑ j ∈ Finset.range (N + 1), a (k + 2 + 2 * j)) = a k := by
  rw [Finset.sum_range_succ' (fun j => a (k + 2 * j)) N, Finset.sum_range_succ (fun j => a (k + 2 + 2 * j)) N]
  have hz : a (k + 2 + 2 * N) = 0 := ha _ (by omega)
  have e : ∀ j ∈ Finset.range N, a (k + 2 * (j + 1)) = a (k + 2 + 2 * j) := by
    intro j _
    congr 1
    ring
  rw [Finset.sum_congr rfl e, hz]
  simp

end

end AbstractPhysics.AbstractStructure.Action
