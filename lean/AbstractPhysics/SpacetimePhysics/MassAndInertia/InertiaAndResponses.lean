import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inertia and responses

Node of the theory: `SpacetimePhysics.MassAndInertia`.
-/

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Finset Matrix

/-- 10.5: "`wᵀMw = ∫χ‖(w·∇)H₀‖²`" and its sign, in finite form: with
`M_ij = Σ_x χ_x Σ_a g_{x,i,a} g_{x,j,a}` and `χ ≥ 0`. -/
theorem inertia_tensor_psd {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ] (χ : X → ℝ)
    (g : X → ι → κ → ℝ) (w : ι → ℝ) (hχ : ∀ x, 0 ≤ χ x) :
    (∑ i, ∑ j, w i * (∑ x, χ x * ∑ a, g x i a * g x j a) * w j
        = ∑ x, χ x * ∑ a, (∑ i, w i * g x i a) ^ 2)
      ∧ 0 ≤ ∑ i, ∑ j, w i * (∑ x, χ x * ∑ a, g x i a * g x j a) * w j := by
  have e : ∑ i, ∑ j, w i * (∑ x, χ x * ∑ a, g x i a * g x j a) * w j
      = ∑ x, χ x * ∑ a, (∑ i, w i * g x i a) ^ 2 := by
    have h1 : ∀ i j, w i * (∑ x, χ x * ∑ a, g x i a * g x j a) * w j
        = ∑ x, ∑ a, χ x * ((w i * g x i a) * (w j * g x j a)) := by
      intro i j
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [h1]
    have h2 : ∀ i, ∑ j, ∑ x, ∑ a, χ x * ((w i * g x i a) * (w j * g x j a))
        = ∑ x, ∑ a, ∑ j, χ x * ((w i * g x i a) * (w j * g x j a)) := by
      intro i
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  refine ⟨e, ?_⟩
  rw [e]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hχ x) (Finset.sum_nonneg fun a _ => sq_nonneg _)

/-- 10.9–10.10: with `C/A = D/B = c_*²`: "`(ω²-c_*²k²)(ω²-c_*²k²-Ω²) = 0`",
`Ω² = κ(1/A+1/B)`: the determinant is `AB` times this product. -/
theorem two_mode_dispersion_factorization (A B c2 κ k2 w2 : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * c2 * k2 + κ - A * w2) * (B * c2 * k2 + κ - B * w2) - κ ^ 2
      = A * B * ((w2 - c2 * k2) * (w2 - c2 * k2 - κ * (1 / A + 1 / B))) := by
  field_simp
  ring

/-- 10.10–10.13: "`1 - v_g²/c_*² = Ω²/ω₊²`" for `ω₊² = c_*²k² + Ω²`, `v_g = c_*²k/ω₊`.
Remark: `v_g = c² k/ω` is taken as given, and the statement stops before the square root. -/
theorem matched_process_factor (c k Ω ω : ℝ) (hc : c ≠ 0) (hω : ω ≠ 0)
    (h : ω ^ 2 = c ^ 2 * k ^ 2 + Ω ^ 2) : 1 - (c ^ 2 * k / ω) ^ 2 / c ^ 2 = Ω ^ 2 / ω ^ 2 := by
  field_simp
  nlinarith [h]

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Finset Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- 10.15: "`ker K = ⋂_α ker C_α`" for `K = Σ w_α C_αᵀC_α`, `w_α > 0`: the quadratic form
`Σ w_α ‖C_αΨ‖²` vanishes exactly when every `C_αΨ` vanishes. -/
theorem common_kernel {α : Type*} [Fintype α] (w : α → ℝ) (C : α → Matrix m n ℝ) (ψ : n → ℝ)
    (hw : ∀ a, 0 < w a) :
    (∑ a, w a * ((C a).mulVec ψ ⬝ᵥ (C a).mulVec ψ) = 0) ↔ ∀ a, (C a).mulVec ψ = 0 := by
  constructor
  · intro h a
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ w b * ((C b).mulVec ψ ⬝ᵥ (C b).mulVec ψ) := fun b _ =>
      mul_nonneg (hw b).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h a (Finset.mem_univ a)
    have h1 : (C a).mulVec ψ ⬝ᵥ (C a).mulVec ψ = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (hw a).ne'
      · exact h2
    exact dotProduct_self_eq_zero.mp h1
  · intro h
    exact Finset.sum_eq_zero fun a _ => by rw [h a]; simp

/-- 10.18: "`λ_{j,±}(K) = κ(N ± s_j)`" for the block `κ (N, -s; -s, N)`. -/
theorem block_spectrum_singular_values (N s : ℝ) :
    (!![N, -s; -s, N] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = (N - s) • ![1, 1]
      ∧ (!![N, -s; -s, N] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, -1] = (N + s) • ![1, -1] := by
  constructor <;>
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- 10.17: for `S = (2,0,1; 0,2,-1; -1,1,1)`, with `μ = (λ-3)²`:
`det(μ - SᵀS) = (μ-4)(μ²-9μ+16)`, and this equals the theory's
"`(λ-1)(λ-5)(λ²-5λ+2)(λ²-7λ+8)`". (`det(λ - K/κ) = det((λ-3)² - SᵀS)` for the block matrix
`K/κ = (3, -S; -Sᵀ, 3)`.)
Remark: the three-by-three matrix `mu − Sᵀ S` is written out by hand and is not tied to the first clause; the polynomial in `mu` of the sentence above is not a clause; the reduction to blocks is not in Lean. -/
theorem quarter_turn_charpoly (lam : ℝ) :
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 2, -1; -1, 1, 1]
    (Sᵀ * S = !![5, -1, 1; -1, 5, -1; 1, -1, 3])
      ∧ ((!![(lam - 3) ^ 2 - 5, 1, -1; 1, (lam - 3) ^ 2 - 5, 1; -1, 1, (lam - 3) ^ 2 - 3] :
            Matrix (Fin 3) (Fin 3) ℝ).det
          = (lam - 1) * (lam - 5) * (lam ^ 2 - 5 * lam + 2) * (lam ^ 2 - 7 * lam + 8)) := by
  intro S
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp
    ring

/-- 10.20: "`‖(I+R(1/n))/2‖ = cos(1/(2n))`": for a plane rotation by `θ`,
`‖((I+R(θ))/2)v‖² = cos²(θ/2)‖v‖²` for every `v = (x, y)`. -/
theorem approximate_zero_mode_example (θ x y : ℝ) :
    (((1 + Real.cos θ) / 2) * x - (Real.sin θ / 2) * y) ^ 2
        + ((Real.sin θ / 2) * x + ((1 + Real.cos θ) / 2) * y) ^ 2
      = Real.cos (θ / 2) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h : Real.cos (θ / 2) ^ 2 = 1 / 2 + Real.cos θ / 2 := by
    rw [Real.cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]
  have h2 := Real.sin_sq_add_cos_sq θ
  rw [h]
  have e : (((1 + Real.cos θ) / 2) * x - (Real.sin θ / 2) * y) ^ 2
        + ((Real.sin θ / 2) * x + ((1 + Real.cos θ) / 2) * y) ^ 2
      = ((1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2) / 4 * (x ^ 2 + y ^ 2) := by ring
  rw [e]
  have e2 : (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 2 + 2 * Real.cos θ := by
    linear_combination h2
  rw [e2]
  ring

/-- 10.20: "`⟨Ψ,KΨ⟩ ≥ g(1-‖ℛ‖)‖Ψ‖²`", the scalar step: for `0 ≤ r`,
`x² + y² - 2rxy ≥ (1-r)(x²+y²)`. -/
theorem multipath_lower_bound (r x y : ℝ) (hr : 0 ≤ r) :
    (1 - r) * (x ^ 2 + y ^ 2) ≤ x ^ 2 + y ^ 2 - 2 * r * x * y := by
  nlinarith [mul_nonneg hr (sq_nonneg (x - y))]

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Finset Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

variable [DecidableEq n]

/-- 11.2: "`M_A a_A = B_A f`, `a_A = M_A⁻¹B_A f`, `M_A⁻¹B_A = C_ext`": bodies with different
`M`, `B` and the same `M⁻¹B` have the same acceleration.
Remark: the statement needs `M⁻¹ B = C` on the whole space, while the theory's criterion is on a subspace. -/
theorem free_fall_criterion (M Mi B C : Matrix n n ℝ) (a f : n → ℝ) (hM : Mi * M = 1)
    (hC : Mi * B = C) (h : M.mulVec a = B.mulVec f) : a = C.mulVec f := by
  have : Mi.mulVec (M.mulVec a) = Mi.mulVec (B.mulVec f) := by rw [h]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, hC, Matrix.one_mulVec] at this
  exact this

/-- 11.1: "`η_AB = 2(a_A-a_B)/(a_A+a_B) = 2(r_A-r_B)/(r_A+r_B)`" for `a = g r`. -/
theorem eotvos_ratio (g rA rB : ℝ) (hg : g ≠ 0) (h : rA + rB ≠ 0) :
    2 * (g * rA - g * rB) / (g * rA + g * rB) = 2 * (rA - rB) / (rA + rB) := by
  have : g * rA + g * rB = g * (rA + rB) := by ring
  rw [this]
  field_simp

/-- 10.7: "`(2,1),(3,1),(1,2),(2,2),(0,R)` give `4,9,2,8,0`" for `m ∝ A²R`. -/
theorem gaussian_profile_ratios (c : ℝ) :
    (c * 2 ^ 2 * 1 = 4 * (c * 1 ^ 2 * 1)) ∧ (c * 3 ^ 2 * 1 = 9 * (c * 1 ^ 2 * 1))
      ∧ (c * 1 ^ 2 * 2 = 2 * (c * 1 ^ 2 * 1)) ∧ (c * 2 ^ 2 * 2 = 8 * (c * 1 ^ 2 * 1))
      ∧ (c * 0 ^ 2 * 2 = 0 * (c * 1 ^ 2 * 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia
