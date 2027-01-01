import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Exact static state and balances

Node of the theory: `SpacetimePhysics.GravitationalPhenomena`.
-/

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section

open Matrix

/-- connection of the form `exp (2 s) δ`: `Γ k i j` with `p = ∂s` -/
def confGamma (p : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (if k = i then p j else 0) + (if k = j then p i else 0) - (if i = j then p k else 0)

/-- rate of the connection in the direction `m`: `∂_m Γ k i j` with `h = ∂∂s` -/
def confGammaRate (h : Fin 3 → Fin 3 → ℝ) (m k i j : Fin 3) : ℝ :=
  (if k = i then h j m else 0) + (if k = j then h i m else 0) - (if i = j then h k m else 0)

/-- Ricci array from the connection: `∂_k Γ k i j − ∂_j Γ k i k + Γ k k l Γ l i j − Γ k j l Γ l i k` -/
def confRicci (p : Fin 3 → ℝ) (h : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, confGammaRate h k k i j - ∑ k, confGammaRate h j k i k
    + ∑ k, ∑ l, confGamma p k k l * confGamma p l i j
    - ∑ k, ∑ l, confGamma p k j l * confGamma p l i k

/-- second covariant rate of `N = exp (−s)` divided by `N`:
`(∂_i ∂_j N − Γ k i j ∂_k N)/N` with `∂_i N = −N p_i`, `∂_i ∂_j N = N (p_i p_j − h_ij)` -/
def confHessOverN (p : Fin 3 → ℝ) (h : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (p i * p j - h i j) + ∑ k, confGamma p k i j * p k

theorem ricci_array_exact_static (p : Fin 3 → ℝ) (h : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, h i j = h j i) (htr : h 0 0 + h 1 1 + h 2 2 = 0) (i j : Fin 3) :
    confRicci p h i j - confHessOverN p h i j = -2 * p i * p j := by
  have h01 := hs 0 1
  have h02 := hs 0 2
  have h12 := hs 1 2
  fin_cases i <;> fin_cases j <;>
    simp [confRicci, confHessOverN, confGamma, confGammaRate, Fin.sum_univ_three] <;>
    linarith

theorem orbit_first_integral (E L u u' x r' : ℝ) (hx : 0 < x) (hL : L ≠ 0)
    (hr : r' = -L * u' / x) (h : E ^ 2 * x - x * r' ^ 2 - L ^ 2 * u ^ 2 / x = 1) :
    u' ^ 2 + u ^ 2 = (E ^ 2 * x ^ 2 - x) / L ^ 2 := by
  subst hr
  have hx' : x ≠ 0 := hx.ne'
  field_simp at h ⊢
  nlinarith [h]

theorem advance_general_eccentricity (F₀ F₁ e ω φ : ℝ) (hF : F₁ < 1) (hω : ω ^ 2 = 1 - F₁) :
    HasDerivAt (fun x : ℝ => F₀ / (1 - F₁) * (1 + e * Real.cos (ω * x)))
        (-(F₀ / (1 - F₁) * e * ω * Real.sin (ω * φ))) φ ∧
    HasDerivAt (fun x : ℝ => -(F₀ / (1 - F₁) * e * ω * Real.sin (ω * x)))
        (-(F₀ / (1 - F₁) * e * ω ^ 2 * Real.cos (ω * φ))) φ ∧
    -(F₀ / (1 - F₁) * e * ω ^ 2 * Real.cos (ω * φ)) + F₀ / (1 - F₁) * (1 + e * Real.cos (ω * φ))
      = F₀ + F₁ * (F₀ / (1 - F₁) * (1 + e * Real.cos (ω * φ))) := by
  have hne : (1 - F₁) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => ω * x) ω φ := by
    simpa using (hasDerivAt_id φ).const_mul ω
  refine ⟨?_, ?_, ?_⟩
  · have := ((hlin.cos).const_mul e).const_add 1 |>.const_mul (F₀ / (1 - F₁))
    convert this using 1
    ring
  · have := ((hlin.sin).const_mul (F₀ / (1 - F₁) * e * ω)).neg
    convert this using 1
    ring
  · rw [hω]
    field_simp
    ring

theorem two_body_scalar_elimination {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A)
    (b₁ b₂ φ₁ φ₂ : n → ℝ) (h₁ : A *ᵥ φ₁ = b₁) (h₂ : A *ᵥ φ₂ = b₂) :
    (-(1 / 2 : ℝ) * ((φ₁ + φ₂) ⬝ᵥ (A *ᵥ (φ₁ + φ₂))) + (b₁ + b₂) ⬝ᵥ (φ₁ + φ₂)
        = 1 / 2 * ((b₁ + b₂) ⬝ᵥ (φ₁ + φ₂))) ∧
    b₁ ⬝ᵥ φ₂ = b₂ ⬝ᵥ φ₁ := by
  have hsym : b₁ ⬝ᵥ φ₂ = b₂ ⬝ᵥ φ₁ := by
    rw [← h₁, ← h₂, dotProduct_comm (A *ᵥ φ₂) φ₁, dotProduct_mulVec, ← mulVec_transpose, hA]
  refine ⟨?_, hsym⟩
  have hsum : A *ᵥ (φ₁ + φ₂) = b₁ + b₂ := by rw [mulVec_add, h₁, h₂]
  rw [hsum, dotProduct_comm (φ₁ + φ₂) (b₁ + b₂)]
  ring

/-- the operator of MS (13) at a wave vector `k` -/
noncomputable def staticOp (K G H η : ℝ) (k : Fin 3 → ℝ) (D : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then K * (D 0 0 + D 1 1 + D 2 2) else 0)
    + 2 * G * ((D i j + D j i) / 2 - (if i = j then (D 0 0 + D 1 1 + D 2 2) / 3 else 0))
    + 2 * H * ((D i j - D j i) / 2)
    + η * ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * D i j - (D i 0 * k 0 + D i 1 * k 1 + D i 2 * k 2) * k j)

theorem nine_disturbances_block_reduction (K G H η q : ℝ) (D : Fin 3 → Fin 3 → ℝ) :
    staticOp K G H η ![0, 0, q] D 0 1 = (G + H + η * q ^ 2) * D 0 1 + (G - H) * D 1 0 ∧
    staticOp K G H η ![0, 0, q] D 1 0 = (G + H + η * q ^ 2) * D 1 0 + (G - H) * D 0 1 ∧
    staticOp K G H η ![0, 0, q] D 0 2 = (G + H) * D 0 2 + (G - H) * D 2 0 ∧
    staticOp K G H η ![0, 0, q] D 2 0 = (G + H + η * q ^ 2) * D 2 0 + (G - H) * D 0 2 ∧
    staticOp K G H η ![0, 0, q] D 1 2 = (G + H) * D 1 2 + (G - H) * D 2 1 ∧
    staticOp K G H η ![0, 0, q] D 2 1 = (G + H + η * q ^ 2) * D 2 1 + (G - H) * D 1 2 ∧
    staticOp K G H η ![0, 0, q] D 0 0
      = K * (D 0 0 + D 1 1 + D 2 2) + 2 * G * (D 0 0 - (D 0 0 + D 1 1 + D 2 2) / 3) + η * q ^ 2 * D 0 0 ∧
    staticOp K G H η ![0, 0, q] D 1 1
      = K * (D 0 0 + D 1 1 + D 2 2) + 2 * G * (D 1 1 - (D 0 0 + D 1 1 + D 2 2) / 3) + η * q ^ 2 * D 1 1 ∧
    staticOp K G H η ![0, 0, q] D 2 2
      = K * (D 0 0 + D 1 1 + D 2 2) + 2 * G * (D 2 2 - (D 0 0 + D 1 1 + D 2 2) / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [staticOp]
  all_goals first | (right; ring) | ring

theorem joint_balance_light_scalar (K g ρ R σt lap : ℝ) (gs gst : Fin 3 → ℝ)
    (heq : -K * lap = g * ρ + R) :
    (K * (gs ⬝ᵥ gst) + (-K * (gst ⬝ᵥ gs + σt * lap)) = -K * σt * lap) ∧
    (K * (gs ⬝ᵥ gst) + (-K * (gst ⬝ᵥ gs + σt * lap))) + (-(R * σt)) = g * ρ * σt := by
  have hc : gs ⬝ᵥ gst = gst ⬝ᵥ gs := dotProduct_comm _ _
  constructor
  · rw [hc]; ring
  · rw [hc]
    have : -K * σt * lap = (g * ρ + R) * σt := by rw [← heq]; ring
    linarith

theorem effective_form_identities (N a v w Nt : ℝ) (hN : N ≠ 0) (ha : a ≠ 0) :
    -- Ricci components of −N² dt² + a² δ (v = ȧ, w = ä, Nt = Ṅ), formed by hand from the connection
    let R00 := -3 * (w / a - v * Nt / (a * N))
    let R11 := (a * w + 2 * v ^ 2 - a * v * Nt / N) / N ^ 2
    let Rs := -R00 / N ^ 2 + 3 * R11 / a ^ 2
    let Kk := 3 * v / (a * N)                 -- K
    let KK := 3 * v ^ 2 / (a ^ 2 * N ^ 2)     -- K_ij K^ij
    (R00 + N ^ 2 * Rs / 2) / N ^ 2 = (Kk ^ 2 - KK) / 2 ∧
    R11 = Kk * (a * v / N) - 2 * (v ^ 2 / N ^ 2) + ((v ^ 2 + a * w) / N - a * v * Nt / N ^ 2) / N := by
  constructor <;> field_simp <;> ring

theorem functional_variation (κ N a v w Nt : ℝ) (hκ : κ ≠ 0) (hN : N ≠ 0) (ha : a ≠ 0) :
    -- the functional of the state uniform in place: L = −(3/κ) a v²/N
    HasDerivAt (fun n : ℝ => -(3 / κ) * a * v ^ 2 / n) (N ^ 2 * a ^ 3 / κ * (3 * v ^ 2 / (a ^ 2 * N ^ 4))) N ∧
    -- Euler–Lagrange expression in a: ∂L/∂a − d/dt ∂L/∂v, with the rates written out
    (-(3 / κ) * v ^ 2 / N) - (-(6 / κ) * (v ^ 2 + a * w) / N + (6 / κ) * a * v * Nt / N ^ 2)
      = -(3 * N / κ) * ((a * w + 2 * v ^ 2 - a * v * Nt / N) / N ^ 2
          - a ^ 2 * ((3 * (w / a - v * Nt / (a * N))) / N ^ 2
              + 3 * ((a * w + 2 * v ^ 2 - a * v * Nt / N) / N ^ 2) / a ^ 2) / 2) := by
  constructor
  · have h := ((hasDerivAt_id N).inv hN).const_mul (-(3 / κ) * a * v ^ 2)
    have e : (fun n : ℝ => -(3 / κ) * a * v ^ 2 / n) = fun n => -(3 / κ) * a * v ^ 2 * (id n)⁻¹ := by
      funext n; simp [div_eq_mul_inv]
    rw [e]
    convert h using 1
    simp only [id]
    field_simp
  · field_simp
    ring

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena
