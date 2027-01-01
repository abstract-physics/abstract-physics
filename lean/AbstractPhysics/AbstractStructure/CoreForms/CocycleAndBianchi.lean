import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Cocycle and bianchi

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {A : Type*} [Ring A] {Mod : Type*} [AddCommGroup Mod] [Module A Mod]

/-- **The cocycle identity on the object.** -/
theorem cocycle_on_object {P : Type*} [Add P] (T : P → Mod → Mod) (σ : P → A → A) (b : P → A)
    (G : Mod) (hT : ∀ s t x, T (s + t) x = T s (T t x))
    (hσ : ∀ s a x, T s (a • x) = σ s a • T s x) (hb : ∀ s, T s G = b s • G) (s t : P) :
    b (s + t) • G = (σ s (b t) * b s) • G := by
  rw [← hb, hT, hb t, hσ, hb s, mul_smul]

/-- **The cocycle identity**, for a torsion-free object: `b (s + t) = σ s (b t) · b s`. -/
theorem cocycle {P : Type*} [Add P] (T : P → Mod → Mod) (σ : P → A → A) (b : P → A)
    (G : Mod) (hG : ∀ a : A, a • G = 0 → a = 0) (hT : ∀ s t x, T (s + t) x = T s (T t x))
    (hσ : ∀ s a x, T s (a • x) = σ s a • T s x) (hb : ∀ s, T s G = b s • G) (s t : P) :
    b (s + t) = σ s (b t) * b s := by
  rw [← sub_eq_zero]
  apply hG
  rw [sub_smul, sub_eq_zero]
  exact cocycle_on_object T σ b G hT hσ hb s t

/-- The curvature of two directions. -/
def curv (Di Dj : A →+ A) (Bi Bj : A) : A := Di Bj - Dj Bi - (Bi * Bj - Bj * Bi)

/-- **The Bianchi identity**, with the right side for derivations that need not commute. -/
theorem bianchi_of_cocycle (D1 D2 D3 : A →+ A)
    (h1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b)
    (h2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b)
    (h3 : ∀ a b, D3 (a * b) = D3 a * b + a * D3 b) (B1 B2 B3 : A) :
    (D1 (curv D2 D3 B2 B3) - (B1 * curv D2 D3 B2 B3 - curv D2 D3 B2 B3 * B1))
      + (D2 (curv D3 D1 B3 B1) - (B2 * curv D3 D1 B3 B1 - curv D3 D1 B3 B1 * B2))
      + (D3 (curv D1 D2 B1 B2) - (B3 * curv D1 D2 B1 B2 - curv D1 D2 B1 B2 * B3))
      = (D2 (D3 B1) - D3 (D2 B1)) + (D3 (D1 B2) - D1 (D3 B2)) + (D1 (D2 B3) - D2 (D1 B3)) := by
  simp only [curv, map_sub, h1, h2, h3]
  noncomm_ring

/-- For commuting derivations the cyclic sum vanishes. -/
theorem bianchi_commuting (D1 D2 D3 : A →+ A)
    (h1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b)
    (h2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b)
    (h3 : ∀ a b, D3 (a * b) = D3 a * b + a * D3 b)
    (c12 : ∀ a, D1 (D2 a) = D2 (D1 a)) (c23 : ∀ a, D2 (D3 a) = D3 (D2 a))
    (c31 : ∀ a, D3 (D1 a) = D1 (D3 a)) (B1 B2 B3 : A) :
    (D1 (curv D2 D3 B2 B3) - (B1 * curv D2 D3 B2 B3 - curv D2 D3 B2 B3 * B1))
      + (D2 (curv D3 D1 B3 B1) - (B2 * curv D3 D1 B3 B1 - curv D3 D1 B3 B1 * B2))
      + (D3 (curv D1 D2 B1 B2) - (B3 * curv D1 D2 B1 B2 - curv D1 D2 B1 B2 * B3)) = 0 := by
  rw [AbstractPhysics.AbstractStructure.CoreForms.bianchi_of_cocycle D1 D2 D3 h1 h2 h3, c23, c31, c12]
  abel

/-- **Factorization.** With the rule `∇(a x) = D(a) x + a ∇x` on every object:
`(∇ + B)(∇ − B) x = ∇² x − (D B + B²) x`. So `∇² − K` is divisible on the right by `∇ − B`
exactly when `D B + B² = K`. -/
theorem factorization (D : A → A) (nabla : Mod →+ Mod)
    (hN : ∀ (a : A) (x : Mod), nabla (a • x) = D a • x + a • nabla x) (B : A) (x : Mod) :
    nabla (nabla x - B • x) + B • (nabla x - B • x) = nabla (nabla x) - (D B + B * B) • x := by
  rw [map_sub, hN, smul_sub, add_smul, mul_smul]
  abel

/-- **The partner.** In the other order: `(∇ − B)(∇ + B) x = ∇² x − (−D B + B²) x`. The two
orders of composition give the two sources `D B + B²` and `−D B + B²`. -/
theorem partner_factorization (D : A → A) (nabla : Mod →+ Mod)
    (hN : ∀ (a : A) (x : Mod), nabla (a • x) = D a • x + a • nabla x) (B : A) (x : Mod) :
    nabla (nabla x + B • x) - B • (nabla x + B • x) = nabla (nabla x) - (-D B + B * B) • x := by
  rw [map_add, hN, smul_add, add_smul, mul_smul, neg_smul]
  abel

end

end AbstractPhysics.AbstractStructure.CoreForms
