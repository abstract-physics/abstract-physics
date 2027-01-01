import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SecondOrderFromFirst

/-!
# Deformation rates and variation

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

/-- (29) with the rate: `D (F - 1) = B (1 + (F - 1))`. -/
theorem deformation_rate {A : Type*} [Ring A] (D : A → A)
    (hS : ∀ a b, D (a - b) = D a - D b) (h1 : D 1 = 0) (F B : A) (h : D F = B * F) :
    D (F - 1) = B * (1 + (F - 1)) := by
  rw [hS, h1, sub_zero, h]; noncomm_ring

/-- (32): `D'' = K (I + D)`. -/
theorem deformation_second_rate {A : Type*} [Ring A] (D : A → A)
    (hL : ∀ a b, D (a * b) = D a * b + a * D b) (hS : ∀ a b, D (a - b) = D a - D b)
    (h1 : D 1 = 0) (F B K : A) (h : D F = B * F) (hK : D B + B * B = K) :
    D (D (F - 1)) = K * (1 + (F - 1)) := by
  have e : D (F - 1) = D F := by rw [hS, h1, sub_zero]
  rw [e, m1_common D hL F B K h hK]; noncomm_ring

/-- (30): the decomposition into trace, symmetric trace-free and antisymmetric parts. -/
theorem tensor_decomposition (M : Matrix (Fin 3) (Fin 3) ℝ) :
    let Dv := (M.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let Ds := (1 / 2 : ℝ) • (M + M.transpose) - Dv
    let Da := (1 / 2 : ℝ) • (M - M.transpose)
    M = Dv + Ds + Da ∧ Ds.trace = 0 ∧ Ds.transpose = Ds ∧ Da.transpose = -Da := by
  intro Dv Ds Da
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Dv, Ds, Da, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  · simp only [Ds, Dv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_transpose, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    push_cast; ring
  · ext i j
    simp only [Ds, Dv, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; ring
    · have h' : j ≠ i := fun e => h e.symm
      simp [h, h']; ring
  · ext i j
    simp only [Da, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring

/-- (34), exact form. `p` a symmetric pairing, `L` self-adjoint for it, `T` a trilinear form
symmetric in all three slots (`T u y z` stands for `⟨u, C (y, z)⟩`), `k` the pairing with the
source. Then the increment of `S X = ½ p X (L X) + ⅓ T X X X - k X` is the pairing of the
increment `Y` with the residual, plus terms of higher degree in `Y`. -/
theorem first_variation_quadratic_residual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k : V →ₗ[ℝ] ℝ)
    (hp : ∀ x y, p x y = p y x) (hL : ∀ x y, p x (L y) = p (L x) y)
    (hT1 : ∀ x y z, T x y z = T y x z) (hT2 : ∀ x y z, T x y z = T x z y) (X Y : V) :
    (1 / 2 * p (X + Y) (L (X + Y)) + 1 / 3 * T (X + Y) (X + Y) (X + Y) - k (X + Y))
      - (1 / 2 * p X (L X) + 1 / 3 * T X X X - k X)
      = (p Y (L X) + T Y X X - k Y)
        + (1 / 2 * p Y (L Y) + T X Y Y + 1 / 3 * T Y Y Y) := by
  have e1 : p X (L Y) = p Y (L X) := by rw [hL X Y, hp]
  have a1 : T X Y X = T Y X X := hT1 X Y X
  have a2 : T X X Y = T Y X X := by rw [hT2 X X Y, hT1 X Y X]
  have b1 : T Y X Y = T X Y Y := hT1 Y X Y
  have b2 : T Y Y X = T X Y Y := by rw [hT2 Y Y X, hT1 Y X Y]
  simp only [map_add, LinearMap.add_apply]
  rw [e1, a1, a2, b1, b2]
  ring

/-- Section 10, the step of integration by parts, pointwise: in a real inner-product space, the
rate of `⟪G', δ⟫` is `⟪G'', δ⟫ + ⟪G', δ'⟫`. -/
theorem second_route_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G1 δ : ℝ → E) (G2 δ1 : E) (x : ℝ) (hG : HasDerivAt G1 G2 x) (hδ : HasDerivAt δ δ1 x) :
    HasDerivAt (fun y => inner ℝ (G1 y) (δ y)) (inner ℝ (G1 x) δ1 + inner ℝ G2 (δ x)) x :=
  hG.inner ℝ hδ

/-- Section 10, the integrand of the first variation: with `K` self-adjoint for the inner product,
`⟪G', δ'⟫ + ⟪G, K δ⟫ = (⟪G', δ'⟫ + ⟪G'', δ⟫) + ⟪K G - G'', δ⟫`; the first bracket is the rate of
`⟪G', δ⟫` by `second_route_rate`. Self-adjointness is used: without it `K G` would be replaced by
the adjoint of `K` applied to `G`. -/
theorem second_route_integrand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →ₗ[ℝ] E) (hK : ∀ u v, inner ℝ u (K v) = inner ℝ (K u) v) (G G1 G2 δ δ1 : E) :
    inner ℝ G1 δ1 + inner ℝ G (K δ)
      = (inner ℝ G1 δ1 + inner ℝ G2 δ) + inner ℝ (K G - G2) δ := by
  rw [hK, inner_sub_left]; ring

/-- Section 10, (37), integrated: on an interval `[a, b]`, for a variation `δ` vanishing at both
ends, with `G'` of rate `G''` and `K(ξ)` self-adjoint at every `ξ`,
`∫ (⟪G', δ'⟫ + ⟪G, K δ⟫) = ∫ ⟪K G - G'', δ⟫`. The left side is the first variation of
`S = ½ ∫ (⟪G', G'⟫ + ⟪G, K G⟫)` when `G` has the rate `G'`; the identity itself holds for any `G`.
So the first variation vanishes for all such `δ` when `G'' = K G`. The converse (the fundamental
lemma) is not formalized. -/
theorem second_route_first_variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ → E →ₗ[ℝ] E) (hK : ∀ x u v, inner ℝ u (K x v) = inner ℝ (K x u) v)
    (G G1 G2 δ δ1 : ℝ → E) (a b : ℝ)
    (hG1 : ∀ x, HasDerivAt G1 (G2 x) x) (hδ : ∀ x, HasDerivAt δ (δ1 x) x)
    (ha : δ a = 0) (hb : δ b = 0)
    (hI : IntervalIntegrable (fun x => inner ℝ (G1 x) (δ1 x) + inner ℝ (G2 x) (δ x))
      MeasureTheory.volume a b)
    (hJ : IntervalIntegrable (fun x => inner ℝ (K x (G x) - G2 x) (δ x))
      MeasureTheory.volume a b) :
    ∫ x in a..b, (inner ℝ (G1 x) (δ1 x) + inner ℝ (G x) (K x (δ x)))
      = ∫ x in a..b, inner ℝ (K x (G x) - G2 x) (δ x) := by
  have h0 : ∫ x in a..b, (inner ℝ (G1 x) (δ1 x) + inner ℝ (G2 x) (δ x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => inner ℝ (G1 y) (δ y))
      (fun x _ => second_route_rate G1 δ (G2 x) (δ1 x) x (hG1 x) (hδ x)) hI]
    simp [ha, hb]
  have e : (fun x => inner ℝ (G1 x) (δ1 x) + inner ℝ (G x) (K x (δ x)))
      = fun x => (inner ℝ (G1 x) (δ1 x) + inner ℝ (G2 x) (δ x))
        + inner ℝ (K x (G x) - G2 x) (δ x) :=
    funext fun x => second_route_integrand (K x) (hK x) (G x) (G1 x) (G2 x) (δ x) (δ1 x)
  rw [e, intervalIntegral.integral_add hI hJ, h0, zero_add]

/-- With `G₂ = K G` the integral vanishes for every variation that vanishes at the ends. When `G1` is the rate of `G`
this is the first variation of `S` on a solution of `G'' = K G`; the identity does not need that hypothesis. -/
theorem second_route_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ → E →ₗ[ℝ] E) (hK : ∀ x u v, inner ℝ u (K x v) = inner ℝ (K x u) v)
    (G G1 G2 δ δ1 : ℝ → E) (a b : ℝ)
    (hG1 : ∀ x, HasDerivAt G1 (G2 x) x) (hδ : ∀ x, HasDerivAt δ (δ1 x) x)
    (ha : δ a = 0) (hb : δ b = 0)
    (hI : IntervalIntegrable (fun x => inner ℝ (G1 x) (δ1 x) + inner ℝ (G2 x) (δ x))
      MeasureTheory.volume a b)
    (hsol : ∀ x, G2 x = K x (G x)) :
    ∫ x in a..b, (inner ℝ (G1 x) (δ1 x) + inner ℝ (G x) (K x (δ x))) = 0 := by
  have hz : (fun x => inner ℝ (K x (G x) - G2 x) (δ x)) = fun _ => (0 : ℝ) := by
    funext x; rw [hsol x, sub_self, inner_zero_left]
  rw [second_route_first_variation K hK G G1 G2 δ δ1 a b hG1 hδ ha hb hI
    (by rw [hz]; exact intervalIntegrable_const), hz]
  simp

/-- (38): the square of a sum of three terms, no commutativity assumed. -/
theorem square_expansion {A : Type*} [Ring A] (X₁ X₂ X₃ : A) :
    (X₁ + X₂ + X₃) * (X₁ + X₂ + X₃)
      = X₁ * X₁ + X₂ * X₂ + X₃ * X₃ + (X₁ * X₂ + X₂ * X₁) + (X₁ * X₃ + X₃ * X₁)
        + (X₂ * X₃ + X₃ * X₂) := by
  noncomm_ring

/-- (42)–(43) for one paired component: the interaction `D (c + (J - 1) h)` is linear in `D`
with coefficient `c + (J - 1) h`, so the conjugate quantity is `Q = -(c + (J - 1) h)`. -/
theorem interaction_variation (c h J D δ : ℝ) :
    (D + δ) * (c + (J - 1) * h) - D * (c + (J - 1) * h) = δ * (c + (J - 1) * h) := by ring

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
