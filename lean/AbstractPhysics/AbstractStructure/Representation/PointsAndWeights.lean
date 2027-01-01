import Mathlib
import AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy
import AbstractPhysics.AbstractStructure.Representation.CompatibleMaps

/-!
# Points and weights

Node of the theory: `AbstractStructure.Representation`.
-/

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.Statistics

section

open Matrix Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The weights of a point. -/
def pointWeights (x : X) : X → ℝ := fun y => if x = y then 1 else 0

/-- The map of a point to its weights intertwines the step with the carrying forward (`AbstractPhysics.AbstractStructure.Statistics.push`,
the earlier definition). -/
theorem push_point (f : X → X) (x : X) : AbstractPhysics.AbstractStructure.Statistics.push f (pointWeights x) = pointWeights (f x) := by
  funext y
  simp only [AbstractPhysics.AbstractStructure.Statistics.push, pointWeights, Finset.sum_filter]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    have hxz : ¬ x = z := fun e => hz e.symm
    simp [hxz]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The mean of a reading after the step is the mean before the step of the reading composed with the
step; for any step, one to one or not. -/
theorem push_reading (f : X → X) (w g : X → ℝ) :
    ∑ y, AbstractPhysics.AbstractStructure.Statistics.push f w y * g y = ∑ x, w x * g (f x) := by
  simp only [AbstractPhysics.AbstractStructure.Statistics.push, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul, Finset.sum_ite_eq]

/-- The reading of a point is kept: the mean of `g` in the weights of `x` is `g x`. -/
theorem point_reading (x : X) (g : X → ℝ) : ∑ y, pointWeights x y * g y = g x := by
  simp [pointWeights]

/-- The theory's criterion for this map, for any number of steps: the reading of the point after `n`
steps is the mean of the reading in the weights carried forward `n` times. -/
theorem point_criterion (f : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    g (f^[n] x) = ∑ y, (AbstractPhysics.AbstractStructure.Statistics.push f)^[n] (pointWeights x) y * g y :=
  readings_agree_iterate (pointWeights : X → X → ℝ) f (AbstractPhysics.AbstractStructure.Statistics.push f) g
    (fun w => ∑ y, w y * g y) (fun x => (push_point f x).symm) (fun x => (point_reading x g).symm) n x

omit [Fintype X] in
/-- The map of points to weights is one to one. -/
theorem point_injective : Function.Injective (pointWeights : X → X → ℝ) := by
  intro x y h
  by_contra hne
  have := congrFun h x
  simp [pointWeights] at this
  exact hne this.symm

omit [Fintype X] in
/-- It is not onto the normalized weights: an equal mixture of two different points is no point. -/
theorem mixture_not_point (a b : X) (hab : a ≠ b) (x : X) :
    (fun y => (pointWeights a y + pointWeights b y) / 2) ≠ pointWeights x := by
  intro h
  have ha := congrFun h a
  by_cases hxa : x = a
  · subst hxa
    simp [pointWeights, hab.symm] at ha
  · simp [pointWeights, hab.symm, hxa] at ha

end

end AbstractPhysics.AbstractStructure.Representation
