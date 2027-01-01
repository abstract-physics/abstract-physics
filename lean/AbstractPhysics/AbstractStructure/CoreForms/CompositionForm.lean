import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Composition form

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {M : Type*}

/-- An instance of the first principle on one object: two distinct actions, the same outcome. -/
def Instance {N : Type*} (a b : M → N) (G : M) : Prop := a ≠ b ∧ a G = b G

/-- The first principle on a class of objects: two distinct actions (or compositions) with the same
outcome on every object of the class. -/
def InstanceOnClass {N : Type*} (a b : M → N) (C : Set M) : Prop := a ≠ b ∧ ∀ G ∈ C, a G = b G

/-- An instance on a class is an instance on each of its objects. -/
theorem InstanceOnClass.instance {N : Type*} {a b : M → N} {C : Set M}
    (h : InstanceOnClass a b C) {G : M} (hG : G ∈ C) : Instance a b G := ⟨h.1, h.2 G hG⟩

/-- **The second-order relation from composition alone.** If `T G = b G` and the rule of
exchange `T ∘ b = b' ∘ T` holds, then `T (T G) = b' (b G)`. -/
theorem second_order_from_composition (T b b' : M → M) (G : M)
    (hc : ∀ x, T (b x) = b' (T x)) (h : T G = b G) : T (T G) = b' (b G) := by
  rw [h, hc, h]

/-- If the action commutes with the coefficient (`b' = b`), the second-order coefficient is
the coefficient applied twice, and nothing else. (In the additive case with an untwisted rule
the failure to commute gives the linear term `D B`; in general it gives a twisted square
`σ(B) B`, see `CoreForm.second_order_twisted`.) -/
theorem second_order_commuting (T b : M → M) (G : M)
    (hc : ∀ x, T (b x) = b (T x)) (h : T G = b G) : T (T G) = b (b G) :=
  second_order_from_composition T b b G hc h

/-- The chain `b_{k+n−1} ∘ … ∘ b_k`. -/
def chainFrom (b : ℕ → M → M) (k : ℕ) : ℕ → M → M
  | 0, G => G
  | n + 1, G => b (k + n) (chainFrom b k n G)

theorem chainFrom_shift (b : ℕ → M → M) (k n : ℕ) (G : M) :
    chainFrom b k (n + 1) G = chainFrom b (k + 1) n (b k G) := by
  induction n with
  | zero => simp [chainFrom]
  | succ n ih =>
    have e : k + 1 + n = k + (n + 1) := by omega
    show b (k + (n + 1)) (chainFrom b k (n + 1) G) = b (k + 1 + n) (chainFrom b (k + 1) n (b k G))
    rw [ih, e]

theorem action_through_chain (T : M → M) (b : ℕ → M → M)
    (hc : ∀ n x, T (b n x) = b (n + 1) (T x)) (k n : ℕ) (G : M) :
    T (chainFrom b k n G) = chainFrom b (k + 1) n (T G) := by
  induction n with
  | zero => simp [chainFrom]
  | succ n ih =>
    have e : k + 1 + n = k + n + 1 := by omega
    show T (b (k + n) (chainFrom b k n G)) = b (k + 1 + n) (chainFrom b (k + 1) n (T G))
    rw [hc, ih, e]

/-- **Every order from composition alone.** With `T G = b₀ G` and the rules of exchange
`T ∘ bₙ = bₙ₊₁ ∘ T`: the `n`-fold action on `G` is the chain `bₙ₋₁ ∘ … ∘ b₀` on `G`. -/
theorem every_order_from_composition (T : M → M) (b : ℕ → M → M)
    (hc : ∀ n x, T (b n x) = b (n + 1) (T x)) (G : M) (h : T G = b 0 G) (n : ℕ) :
    T^[n] G = chainFrom b 0 n G := by
  induction n with
  | zero => simp [chainFrom]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, action_through_chain T b hc, h, ← chainFrom_shift]

end

end AbstractPhysics.AbstractStructure.CoreForms
