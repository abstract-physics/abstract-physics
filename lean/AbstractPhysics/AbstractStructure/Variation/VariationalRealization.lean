import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

/-!
# Variational realization

Node of the theory: `AbstractStructure.Variation`.
-/

namespace AbstractPhysics.AbstractStructure.Variation

open AbstractPhysics.AbstractStructure.CoreForms

section

variable {k A V V' : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- M3-T006. For a pairing that separates the points of `V`:
`F(X) = 0 ↔ ⟨F(X), Y⟩ = 0` for all `Y`. -/
theorem residual_eq_zero_iff_weak (p : V →ₗ[k] V' →ₗ[k] k)
    (hp : ∀ v : V, (∀ y : V', p v y = 0) → v = 0)
    (L R : A →ₗ[k] V) (K : V) (X : A) :
    _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X = 0 ↔ ∀ Y : V', p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) Y = 0 := by
  constructor
  · intro h Y; rw [h]; simp
  · exact hp _

/-- M3-T006, multiplier form. `S[X, Y] = ⟨F(X), Y⟩` is affine in `Y`:
`S[X, Y + εH] = S[X, Y] + ε ⟨F(X), H⟩`. -/
theorem multiplier_variation (p : V →ₗ[k] V' →ₗ[k] k) (L R : A →ₗ[k] V) (K : V) (X : A)
    (Y H : V') (ε : k) :
    p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) (Y + ε • H) = p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) Y + ε * p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) H := by
  simp [map_add, map_smul]

/-- M3-T006. Stationarity in `Y` in every direction is equivalent to `F(X) = 0`. -/
theorem multiplier_stationary_iff (p : V →ₗ[k] V' →ₗ[k] k)
    (hp : ∀ v : V, (∀ y : V', p v y = 0) → v = 0) (L R : A →ₗ[k] V) (K : V) (X : A) :
    (∀ Y H : V', p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) (Y + (1 : k) • H) = p (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) Y)
      ↔ _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X = 0 := by
  rw [residual_eq_zero_iff_weak p hp]
  constructor
  · intro h H
    have := h 0 H
    simpa [multiplier_variation] using this
  · intro h Y H
    rw [multiplier_variation, h H]; simp

end

end AbstractPhysics.AbstractStructure.Variation

namespace AbstractPhysics.AbstractStructure.Variation

open AbstractPhysics.AbstractStructure.CoreForms

section

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The symmetrized cubic form `t(U, V, W) = g(R(UV + VU), W)`; twice the form `T` of the unit. -/
def cubicForm (g : A →ₗ[k] A →ₗ[k] k) (R : A →ₗ[k] A) (U V W : A) : k :=
  g (R (U * V + V * U)) W

/-- M3-T007. The intrinsic action `S₀[X] = ½ g(X, L X) + ⅓ T(X,X,X) − g(K, X)`,
written with `t = 2T`: `⅓ T = ⅙ t`. -/
noncomputable def intrinsicAction (g : A →ₗ[k] A →ₗ[k] k) (L R : A →ₗ[k] A) (K X : A) : k :=
  (1 / 2 : k) * g X (L X) + (1 / 6 : k) * cubicForm g R X X X - g K X

/-- M3-T007. Exact expansion of the intrinsic action. If `g` is symmetric, `L` is
self-adjoint for `g`, and the cubic form is invariant under cyclic permutation
(hence fully symmetric), then
`S₀[X + εY] = S₀[X] + ε g(F(X), Y) + ε² (½ g(Y, L Y) + ½ t(X,Y,Y)) + ε³ ⅙ t(Y,Y,Y)`. -/
theorem intrinsicAction_expansion (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (g : A →ₗ[k] A →ₗ[k] k) (L R : A →ₗ[k] A) (K : A)
    (hg : ∀ U V, g U V = g V U) (hL : ∀ U V, g (L U) V = g U (L V))
    (hT : ∀ U V W, cubicForm g R U V W = cubicForm g R V W U)
    (X Y : A) (ε : k) :
    intrinsicAction g L R K (X + ε • Y)
      = intrinsicAction g L R K X + ε * g (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) Y
        + ε ^ 2 * ((1 / 2 : k) * g Y (L Y) + (1 / 2 : k) * cubicForm g R X Y Y)
        + ε ^ 3 * ((1 / 6 : k) * cubicForm g R Y Y Y) := by
  have h6 : (6 : k) ≠ 0 := by
    have : (6 : k) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have c1 := hT Y X X
  have c3 := hT X Y Y
  have s1 := hg X (L Y)
  have s2 := hL X Y
  have s4 := hg Y (L X)
  have s5 := hL Y X
  simp only [cubicForm, intrinsicAction, _root_.AbstractPhysics.AbstractStructure.CoreForms.residual, map_add, map_sub, map_smul, smul_eq_mul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul] at *
  field_simp
  linear_combination (ε * 4) * c1 - (ε ^ 2 * 2) * c3
    + (3 * ε) * s1 - (3 * ε) * s2 + (9 * ε) * s4 + (3 * ε) * s5

/-- M3-T007. The first variation is `g(F(X), Y)`; if `g` is non-degenerate,
vanishing of the first variation in every direction is equivalent to `F(X) = 0`. -/
theorem intrinsic_stationary_iff (g : A →ₗ[k] A →ₗ[k] k) (L R : A →ₗ[k] A) (K X : A)
    (hnd : ∀ v : A, (∀ y : A, g v y = 0) → v = 0) :
    (∀ Y : A, g (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) Y = 0) ↔ _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X = 0 :=
  (residual_eq_zero_iff_weak g hnd L R K X).symm

end

end AbstractPhysics.AbstractStructure.Variation
