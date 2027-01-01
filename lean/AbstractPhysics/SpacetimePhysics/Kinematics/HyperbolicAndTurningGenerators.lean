import Mathlib

/-!
# Hyperbolic and turning generators

Node of the theory: `SpacetimePhysics.Kinematics`.
-/

namespace AbstractPhysics.SpacetimePhysics.Kinematics

section

set_option linter.style.header false

open Matrix

/-- The generator of the hyperbolic action along the spatial direction `i` (time has the index nought):
`B_i = E_{0i} + E_{i0}`. -/
def boostGen (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b => if (a = 0 ∧ b = i.succ) ∨ (a = i.succ ∧ b = 0) then 1 else 0

/-- The generator of the turning in the plane of the directions `i`, `j`: `J_{ij} = E_{ij} − E_{ji}`. -/
def turnGen (i j : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b => (if a = i.succ ∧ b = j.succ then 1 else 0) - (if a = j.succ ∧ b = i.succ then 1 else 0)

/-- `[B_i, B_j] = J_{ij}`. -/
theorem bracket_boost_boost : ∀ i j : Fin 3,
    boostGen i * boostGen j - boostGen j * boostGen i = turnGen i j := by decide

/-- `[J_{ij}, B_k] = δ_{jk} B_i − δ_{ik} B_j`. -/
theorem bracket_turn_boost : ∀ i j k : Fin 3,
    turnGen i j * boostGen k - boostGen k * turnGen i j
      = (if j = k then boostGen i else 0) - (if i = k then boostGen j else 0) := by decide

/-- `[J_{ij}, J_{kl}] = δ_{jk} J_{il} − δ_{ik} J_{jl} − δ_{jl} J_{ik} + δ_{il} J_{jk}`. -/
theorem bracket_turn_turn : ∀ i j k l : Fin 3,
    turnGen i j * turnGen k l - turnGen k l * turnGen i j
      = (if j = k then turnGen i l else 0) - (if i = k then turnGen j l else 0)
        - (if j = l then turnGen i k else 0) + (if i = l then turnGen j k else 0) := by decide

/-- Two different directions: the two actions do not commute, so one abelian group of scale cannot
contain them. -/
theorem boosts_do_not_commute : boostGen 0 * boostGen 1 ≠ boostGen 1 * boostGen 0 := by decide

/-- In the basis of sum and difference the reciprocal block is the hyperbolic matrix:
`Cᵀ diag (e^σ, e^{−σ}) C = (cosh σ, sinh σ; sinh σ, cosh σ)` with `C = 2^{−1/2} (1, 1; 1, −1)`. -/
theorem reciprocal_block_in_sum_difference (σ : ℝ) :
    ((Real.sqrt 2)⁻¹ • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * !![Real.exp σ, 0; 0, Real.exp (-σ)]
        * ((Real.sqrt 2)⁻¹ • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ))
      = !![Real.cosh σ, Real.sinh σ; Real.sinh σ, Real.cosh σ] := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_eq, Real.sinh_eq] <;>
    first
      | linear_combination (Real.exp σ + Real.exp (-σ)) * h2
      | linear_combination (Real.exp σ - Real.exp (-σ)) * h2

/-- The principal part: a quadratic symbol `a ξ² + b ξ ζ + d ζ²` in the reciprocal coordinates that is
kept by one action with `e^{2η} ≠ 1` has `a = d = 0`. -/
theorem principal_part_reciprocal (a d η : ℝ) (hη : η ≠ 0)
    (ha : a * Real.exp (-(2 * η)) = a) (hd : d * Real.exp (2 * η) = d) : a = 0 ∧ d = 0 := by
  have h1 : Real.exp (2 * η) ≠ 1 := by
    intro h
    have := Real.exp_eq_one_iff (2 * η) |>.mp h
    exact hη (by linarith)
  have h2 : Real.exp (-(2 * η)) ≠ 1 := by
    intro h
    have := Real.exp_eq_one_iff (-(2 * η)) |>.mp h
    exact hη (by linarith)
  constructor
  · have : a * (Real.exp (-(2 * η)) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linarith) h2
  · have : d * (Real.exp (2 * η) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linarith) h1

/-- The reference form of dimension four, `diag (1, −1, −1, −1)`. -/
def refForm : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b => if a = b then (if a = 0 then 1 else -1) else 0

/-- Each of the six generators keeps the reference form infinitesimally: `Gᵀ η + η G = 0`. -/
theorem generators_keep_form :
    (∀ i : Fin 3, (boostGen i)ᵀ * refForm + refForm * boostGen i = 0) ∧
    (∀ i j : Fin 3, (turnGen i j)ᵀ * refForm + refForm * turnGen i j = 0) := by decide

/-- The principal part from invariance of the symbol: if `a p² + b p q + d q²` is unchanged when `p`
is multiplied by `e^{−η}` and `q` by `e^{η}`, for all `p`, `q` and one `η ≠ 0`, then `a = d = 0`. -/
theorem principal_part_from_invariance (a b d η : ℝ) (hη : η ≠ 0)
    (h : ∀ p q : ℝ, a * (Real.exp (-η) * p) ^ 2 + b * (Real.exp (-η) * p) * (Real.exp η * q)
        + d * (Real.exp η * q) ^ 2 = a * p ^ 2 + b * p * q + d * q ^ 2) : a = 0 ∧ d = 0 := by
  have h1 := h 1 0
  have h2 := h 0 1
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow] at h1 h2
  have e1 : Real.exp (-η) ^ 2 = Real.exp (-(2 * η)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have e2 : Real.exp η ^ 2 = Real.exp (2 * η) := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [e1] at h1
  rw [e2] at h2
  exact principal_part_reciprocal a d η hη h1 h2

end

end AbstractPhysics.SpacetimePhysics.Kinematics
