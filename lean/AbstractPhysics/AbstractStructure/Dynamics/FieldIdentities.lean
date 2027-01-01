import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Field identities

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

section

variable {A : Type*} [AddCommGroup A] {ι : Type*}

/-- EM-T002. The source of an antisymmetric field strength is conserved identically. Let `Dᵢ`
be commuting additive maps and `F` antisymmetric, `F j i = −F i j`. With the source
`J j = Σᵢ Dᵢ (F i j)`: `Σⱼ Dⱼ (J j) = 0`, in a group without 2-torsion. -/
theorem source_conserved (s : Finset ι) (D : ι → A →+ A)
    (hc : ∀ i j a, D i (D j a) = D j (D i a)) (F : ι → ι → A) (hF : ∀ i j, F j i = -F i j)
    (h2 : ∀ a : A, a + a = 0 → a = 0) :
    ∑ j ∈ s, D j (∑ i ∈ s, D i (F i j)) = 0 := by
  apply h2
  have e1 : ∑ j ∈ s, D j (∑ i ∈ s, D i (F i j)) = ∑ j ∈ s, ∑ i ∈ s, D j (D i (F i j)) :=
    Finset.sum_congr rfl fun j _ => map_sum _ _ _
  have e2 : ∑ j ∈ s, ∑ i ∈ s, D j (D i (F i j)) = -∑ j ∈ s, ∑ i ∈ s, D j (D i (F i j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF i j, map_neg, map_neg, hc]
  rw [e1]
  nth_rewrite 1 [e2]
  exact neg_add_cancel _

/-- EM-T002. The field strength of a potential satisfies the homogeneous equations
identically: for commuting `Dᵢ` and `F i j = Dᵢ Pⱼ − Dⱼ Pᵢ`,
`Dᵢ F j k + Dⱼ F k i + Dₖ F i j = 0`. -/
theorem potential_closed (D : ι → A →+ A) (hc : ∀ i j a, D i (D j a) = D j (D i a))
    (P : ι → A) (i j k : ι) :
    D i (D j (P k) - D k (P j)) + D j (D k (P i) - D i (P k)) + D k (D i (P j) - D j (P i))
      = 0 := by
  rw [map_sub, map_sub, map_sub, hc j i (P k), hc k i (P j), hc k j (P i)]
  abel

end

end AbstractPhysics.AbstractStructure.Dynamics
