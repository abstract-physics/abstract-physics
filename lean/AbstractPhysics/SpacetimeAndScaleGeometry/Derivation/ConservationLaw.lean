import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Conservation law

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- Equation (20): the dual vector with `P'ᵀ J = Pᵀ` is `J⁻ᵀ P`, and it is the only one that
keeps the phase differential for every displacement. -/
theorem dual_vector_transformation {n : ℕ} (J Ji : Matrix (Fin n) (Fin n) ℝ) (P P' : Fin n → ℝ)
    (h1 : Ji * J = 1) (h2 : J * Ji = 1) :
    (∀ dZ : Fin n → ℝ, P' ⬝ᵥ (J *ᵥ dZ) = P ⬝ᵥ dZ) ↔ P' = Jiᵀ *ᵥ P := by
  constructor
  · intro h
    have hJ : Jᵀ *ᵥ P' = P := by
      funext i
      have := h (Pi.single i 1)
      rw [dotProduct_mulVec, ← mulVec_transpose] at this
      simpa [dotProduct_single] using this
    rw [← hJ, mulVec_mulVec, ← transpose_mul, h2, transpose_one, one_mulVec]
  · rintro rfl dZ
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← transpose_mul, h1,
      transpose_one, one_mulVec]

/-- Equation (20) on a graph `ds = f_t dt + ∇f · dx`:
`ω dt − k·dx − κ ds = (ω − κ f_t) dt − (k + κ ∇f)·dx`. -/
theorem effective_dual_vector_on_graph {n : ℕ} (ω κ ft dt : ℝ) (k p dx : Fin n → ℝ) :
    ω * dt - k ⬝ᵥ dx - κ * (ft * dt + p ⬝ᵥ dx) = (ω - κ * ft) * dt - (k + κ • p) ⬝ᵥ dx := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Equation (21), pointwise: a common value `φ ≠ 0` of the two readings with common rate `dφ`
is compatible with `y' = B y` exactly when both row sums of `B` equal `dφ / φ`. -/
theorem equal_row_sums_iff (B : Matrix (Fin 2) (Fin 2) ℝ) (φ dφ : ℝ) (hφ : φ ≠ 0) :
    B *ᵥ ![φ, φ] = ![dφ, dφ] ↔ (B 0 0 + B 0 1 = dφ / φ ∧ B 1 0 + B 1 1 = dφ / φ) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    constructor
    · field_simp; linarith
    · field_simp; linarith
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      have : (B 0 0 + B 0 1) * φ = dφ := by rw [h0]; field_simp
      linarith
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      have : (B 1 0 + B 1 1) * φ = dφ := by rw [h1]; field_simp
      linarith

/-- Equation (22) from the matrix action, for the comparison along the third axis:
with `L = diag(a, a⁻¹)` (so `a = e^{η/2}`), `L E Lᴴ` is the event matrix of
`c dt' + dz' = a²(c dt + dz)`, `c dt' − dz' = a⁻²(c dt − dz)`, `dx' = dx`, `dy' = dy`. -/
theorem reciprocal_branch_maps (a c dt dx dy dz : ℝ) (ha : a ≠ 0) :
    (!![(a : ℂ), 0; 0, (a : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![((c * dt + dz : ℝ) : ℂ), (dx : ℂ) - dy * Complex.I;
         (dx : ℂ) + dy * Complex.I, ((c * dt - dz : ℝ) : ℂ)] *
      (!![(a : ℂ), 0; 0, (a : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![((a ^ 2 * (c * dt + dz) : ℝ) : ℂ), (dx : ℂ) - dy * Complex.I;
         (dx : ℂ) + dy * Complex.I, (((a⁻¹) ^ 2 * (c * dt - dz) : ℝ) : ℂ)] := by
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h1 : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hne
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    linear_combination ((dx : ℂ) - dy * Complex.I) * h1
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    linear_combination ((dx : ℂ) + dy * Complex.I) * h1
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    ring

/-- The sums and differences of (22): with `C = (a² + a⁻²)/2`, `S = (a² − a⁻²)/2`,
`c dt' = C c dt + S dz` and `dz' = S c dt + C dz`. -/
theorem reciprocal_branch_components (a c dt dz ct' dz' : ℝ)
    (hp : ct' + dz' = a ^ 2 * (c * dt + dz)) (hm : ct' - dz' = (a⁻¹) ^ 2 * (c * dt - dz)) :
    ct' = (a ^ 2 + (a⁻¹) ^ 2) / 2 * (c * dt) + (a ^ 2 - (a⁻¹) ^ 2) / 2 * dz ∧
    dz' = (a ^ 2 - (a⁻¹) ^ 2) / 2 * (c * dt) + (a ^ 2 + (a⁻¹) ^ 2) / 2 * dz := by
  constructor <;> linarith

/-- With `a = e^{η/2}`: `(a² + a⁻²)/2 = cosh η` and `(a² − a⁻²)/2 = sinh η`. -/
theorem reciprocal_branch_hyperbolic (η : ℝ) :
    (Real.exp (η / 2) ^ 2 + (Real.exp (η / 2))⁻¹ ^ 2) / 2 = Real.cosh η ∧
    (Real.exp (η / 2) ^ 2 - (Real.exp (η / 2))⁻¹ ^ 2) / 2 = Real.sinh η := by
  have e1 : Real.exp (η / 2) ^ 2 = Real.exp η := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have e2 : (Real.exp (η / 2))⁻¹ ^ 2 = Real.exp (-η) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
  rw [e1, e2, Real.cosh_eq, Real.sinh_eq]
  exact ⟨rfl, rfl⟩

/-- The matching condition, both ways, in three dimensions: the difference (23) vanishes for
every direction of comparison exactly when `k = ω u / c²`. -/
theorem conservation_iff_matching (η c ω : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hω : ω ≠ 0) :
    (∀ n : Fin 3 → ℝ, Real.sinh η * (n ⬝ᵥ ((c / ω) • k - (1 / c) • u)) = 0) ↔
      k = (ω / c ^ 2) • u := by
  have hs : Real.sinh η ≠ 0 := by
    intro h
    exact hη (Real.sinh_eq_zero.mp h)
  constructor
  · intro h
    have h0 := h ((c / ω) • k - (1 / c) • u)
    have hz : ((c / ω) • k - (1 / c) • u) ⬝ᵥ ((c / ω) • k - (1 / c) • u) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hs
    have hv : (c / ω) • k - (1 / c) • u = 0 := dotProduct_self_eq_zero.mp hz
    funext i
    have hi := congrFun hv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp at hi ⊢
    linarith
  · rintro rfl n
    have : (c / ω) • (ω / c ^ 2) • u - (1 / c) • u = 0 := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
      ring
    rw [this, dotProduct_zero, mul_zero]

/-- The matching condition with the three axes as directions of comparison (unit vectors):
the difference (23) vanishes along each axis exactly when `k = ω u / c²`. -/
theorem conservation_iff_matching_axes (η c ω : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hω : ω ≠ 0) :
    (∀ i : Fin 3, Real.sinh η * ((Pi.single i 1 : Fin 3 → ℝ) ⬝ᵥ ((c / ω) • k - (1 / c) • u)) = 0) ↔
      k = (ω / c ^ 2) • u := by
  have hs : Real.sinh η ≠ 0 := fun h => hη (Real.sinh_eq_zero.mp h)
  constructor
  · intro h
    funext i
    have hi := (mul_eq_zero.mp (h i)).resolve_left hs
    rw [single_dotProduct, one_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp at hi ⊢
    linarith
  · intro h i
    exact (conservation_iff_matching η c ω k u hη hc hω).mpr h _

/-- Packets on a branch of fixed rest frequency: for `ω(q) = √(Ω² + c²q²)` the rate
`dω/dq` is `c²q/ω`, so `u = dω/dq` satisfies the matching condition `q = ω u / c²`.
One real variable `q`: the component of `k` along its own direction. -/
theorem packet_motion_matches (Ω c q : ℝ) (hpos : 0 < Ω ^ 2 + c ^ 2 * q ^ 2) (hc : c ≠ 0) :
    HasDerivAt (fun x => Real.sqrt (Ω ^ 2 + c ^ 2 * x ^ 2))
      (c ^ 2 * q / Real.sqrt (Ω ^ 2 + c ^ 2 * q ^ 2)) q ∧
    q = Real.sqrt (Ω ^ 2 + c ^ 2 * q ^ 2) * (c ^ 2 * q / Real.sqrt (Ω ^ 2 + c ^ 2 * q ^ 2)) / c ^ 2 := by
  have hs : Real.sqrt (Ω ^ 2 + c ^ 2 * q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => Ω ^ 2 + c ^ 2 * x ^ 2) (c ^ 2 * (2 * q)) q := by
      have := ((hasDerivAt_pow 2 q).const_mul (c ^ 2)).const_add (Ω ^ 2)
      simpa using this
    have h2 := h1.sqrt hpos.ne'
    convert h2 using 1
    field_simp
  · generalize Real.sqrt (Ω ^ 2 + c ^ 2 * q ^ 2) = r at hs
    field_simp

/-- The integral form of (24): for a matching `t' = f(t)` with `(1/ω'(f t)) f'(t) = 1/ω(t)`,
`∫_{f a}^{f b} dt'/ω' = ∫_a^b dt/ω`. -/
theorem integral_form_of_conservation (f f' ω ω' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Set.uIcc a b))
    (hg : Continuous fun u => (ω' u)⁻¹)
    (hmatch : ∀ x ∈ Set.uIcc a b, (ω' (f x))⁻¹ * f' x = (ω x)⁻¹) :
    ∫ u in f a..f b, (ω' u)⁻¹ = ∫ x in a..b, (ω x)⁻¹ := by
  have h := intervalIntegral.integral_comp_mul_deriv (g := fun u => (ω' u)⁻¹) hf hf' hg
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x hx
  exact hmatch x hx

/-- The general test (25) for three transformations that mix scale with the clock; the
difference `ω'/ω − dt'/dt` (called the cross-scale correction):
* `t' = t + α s`: `ω' = ω`, `dt'/dt = 1 + α ṡ`;
* `s' = s + β t`: `ω' = ω + β κ`, `dt'/dt = 1`;
* a hyperbolic mixing of `t` and `s` with constant `c_s`: the analogue of (23). -/
theorem cross_scale_corrections (α β ζ cs ω κ sdot : ℝ) (hω : ω ≠ 0) (hcs : cs ≠ 0) :
    ω / ω - (1 + α * sdot) = -(α * sdot) ∧
    (ω + β * κ) / ω - 1 = β * κ / ω ∧
    (Real.cosh ζ * ω + cs * Real.sinh ζ * κ) / ω - (Real.cosh ζ + Real.sinh ζ * sdot / cs)
      = Real.sinh ζ * (cs * κ / ω - sdot / cs) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
