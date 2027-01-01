import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import AbstractPhysics.AbstractStructure.Equality.RetainedAction

/-!
# Stationarity

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

/-- §8.2. Let `S` depend only on the class (`r x y → S x = S y`) and let the curve `G` stay in
the class of `G 0`. Then `S (G s) = S (G 0)` for every `s`, and the variation of `S` along the
curve vanishes. No decomposition of `S` and no differentiability of `G` is used. -/
theorem class_invariant_stationary {α : Type} (r : α → α → Prop) (S : α → ℝ)
    (hS : ∀ x y, r x y → S x = S y) (G : ℝ → α) (hG : ∀ s, r (G s) (G 0)) :
    (∀ s, S (G s) = S (G 0)) ∧ HasDerivAt (fun s => S (G s)) 0 0 := by
  have h : ∀ s, S (G s) = S (G 0) := fun s => hS _ _ (hG s)
  refine ⟨h, ?_⟩
  have : (fun s => S (G s)) = fun _ => S (G 0) := funext h
  rw [this]
  exact hasDerivAt_const _ _

/-- §8.2: in the example of §1.4, `S(a, b) = a²` is invariant under every vertical translation,
its derivative along the vertical direction is zero and along the horizontal direction it is
`2a`: "At `a ≠ 0` it fails full stationarity." -/
theorem class_invariance_counterexample (a b : ℝ) :
    (∀ s, (vshift s (a, b)).1 ^ 2 = a ^ 2) ∧
    HasDerivAt (fun s : ℝ => (vshift s (a, b)).1 ^ 2) 0 0 ∧
    HasDerivAt (fun t : ℝ => (a + t) ^ 2) (2 * a) 0 ∧
    (a ≠ 0 → (2 * a ≠ 0)) := by
  refine ⟨fun _ => rfl, ?_, ?_, fun h => mul_ne_zero two_ne_zero h⟩
  · simpa [vshift] using hasDerivAt_const (0 : ℝ) (a ^ 2)
  · have h : HasDerivAt (fun t : ℝ => (a + t) * (a + t)) (1 * (a + 0) + (a + 0) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add a).mul ((hasDerivAt_id (0 : ℝ)).const_add a)
    have e : (fun t : ℝ => (a + t) ^ 2) = fun t : ℝ => (a + t) * (a + t) := by
      funext t; ring
    rw [e]
    convert h using 1
    ring

/-- First-order equivalence of two curves at the reference point `0`, for curves
differentiable there: equal values and equal first derivatives. -/
def FirstOrderEq (f h : ℝ → ℝ) : Prop := f 0 = h 0 ∧ deriv f 0 = deriv h 0

/-- §8.2: first-order equivalence is reflexive, symmetric and transitive, and, on curves
differentiable at the reference point, compatible with addition and multiplication
("The sum and product rules ensure compatibility"). -/
theorem first_order_equiv_congruence :
    (∀ f, FirstOrderEq f f) ∧ (∀ f h, FirstOrderEq f h → FirstOrderEq h f) ∧
    (∀ f g h, FirstOrderEq f g → FirstOrderEq g h → FirstOrderEq f h) ∧
    (∀ f f' h h' : ℝ → ℝ, DifferentiableAt ℝ f 0 → DifferentiableAt ℝ f' 0 →
      DifferentiableAt ℝ h 0 → DifferentiableAt ℝ h' 0 → FirstOrderEq f f' → FirstOrderEq h h' →
      FirstOrderEq (f + h) (f' + h') ∧ FirstOrderEq (f * h) (f' * h')) := by
  refine ⟨fun f => ⟨rfl, rfl⟩, fun f h ⟨a, b⟩ => ⟨a.symm, b.symm⟩,
    fun f g h ⟨a, b⟩ ⟨c, d⟩ => ⟨a.trans c, b.trans d⟩, ?_⟩
  intro f f' h h' df df' dh dh' ⟨a, b⟩ ⟨c, d⟩
  refine ⟨⟨by simp [a, c], ?_⟩, ⟨by simp [a, c], ?_⟩⟩
  · rw [deriv_add df dh, deriv_add df' dh', b, d]
  · rw [deriv_mul df dh, deriv_mul df' dh', a, b, c, d]

/-- §8.2: for a curve `f` differentiable at `0` and the constant curve with the value `f 0`:
`f ≐ const ⟺ f'(0) = 0`. With `f(ε) = S(G_ε)` this is `δS[G; Ġ₀] = 0`. -/
theorem first_order_equiv_iff_stationary (f : ℝ → ℝ) :
    FirstOrderEq f (fun _ => f 0) ↔ deriv f 0 = 0 := by
  simp [FirstOrderEq]

end

end AbstractPhysics.AbstractStructure.Equality
