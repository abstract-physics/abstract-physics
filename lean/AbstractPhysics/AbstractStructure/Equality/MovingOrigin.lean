import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Moving origin

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

/-- Addition transported to the origin `z`: `x +_z y = x + y - z`. -/
def addAt (z x y : ℝ) : ℝ := x + y - z

/-- Subtraction transported to the origin `z`: `x -_z y = x - y + z`. -/
def subAt (z x y : ℝ) : ℝ := x - y + z

/-- The opposite of `x` for the origin `z` (`2z - x`: the case `z -_z x` of the
subtraction). -/
def negAt (z x : ℝ) : ℝ := 2 * z - x

/-- §2.3: for every origin `z` the transported addition is a commutative group law with
neutral element `z`; the transported subtraction is addition of the opposite; and
`x = y ⟺ x -_z y = 0_z`. In particular `x +_z 0_z = x` and `x -_z x = 0_z`. -/
theorem moving_origin_is_group (z : ℝ) :
    (∀ x y w, addAt z (addAt z x y) w = addAt z x (addAt z y w)) ∧
    (∀ x y, addAt z x y = addAt z y x) ∧
    (∀ x, addAt z x z = x) ∧
    (∀ x, addAt z x (negAt z x) = z) ∧
    (∀ x y, subAt z x y = addAt z x (negAt z y)) ∧
    (∀ x, subAt z x x = z) ∧
    (∀ x y, x = y ↔ subAt z x y = z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [addAt, subAt, negAt]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · constructor <;> intro h <;> linarith

/-- §2.3: for a differentiable origin `z_s` and fixed coordinates `x`, `y`:
`d 0_s/ds = ż`, `d(x +_s y)/ds = -ż`, `d(x -_s y)/ds = ż`, and the total derivative of
`x +_s 0_s` vanishes: "The origin and the addition rule compensate each other." -/
theorem moving_origin_derivatives (z : ℝ → ℝ) (z' s x y : ℝ) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun s => addAt (z s) x y) (-z') s ∧
    HasDerivAt (fun s => subAt (z s) x y) z' s ∧
    HasDerivAt (fun s => addAt (z s) x (z s)) 0 s := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [addAt, sub_eq_add_neg] using hz.neg.const_add (x + y)
  · simpa [subAt] using hz.const_add (x - y)
  · have h : (fun s => addAt (z s) x (z s)) = fun _ => x := by
      funext t; simp [addAt]
    rw [h]
    exact hasDerivAt_const s x

end

end AbstractPhysics.AbstractStructure.Equality
