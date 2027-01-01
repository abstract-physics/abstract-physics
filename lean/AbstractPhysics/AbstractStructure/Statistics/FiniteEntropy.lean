import Mathlib

/-!
# Finite entropy

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

set_option linter.style.header false

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Shannon entropy of a weight function on a finite type, in natural units. -/
noncomputable def shannon (p : α → ℝ) : ℝ := ∑ a, Real.negMulLog (p a)

/-- The law of a deterministic readout `f` under `p`. -/
noncomputable def push (f : α → β) (p : α → ℝ) (b : β) : ℝ := ∑ a with f a = b, p a

/-- Conditional entropy of the state given its readout: `Σ_a p(a) log(q(f a) / p(a))`. -/
noncomputable def condEntropy (f : α → β) (p : α → ℝ) : ℝ :=
  ∑ a, p a * (Real.log (push f p (f a)) - Real.log (p a))

/-- A point mass has entropy zero. -/
theorem shannon_point_mass [DecidableEq α] (a₀ : α) :
    shannon (fun a => if a = a₀ then (1 : ℝ) else 0) = 0 := by
  unfold shannon
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a = a₀ <;> simp [h]

/-- The weights of the readout add up to the total weight. -/
theorem push_sum (f : α → β) (p : α → ℝ) : ∑ b, push f p b = ∑ a, p a := by
  unfold push
  exact Finset.sum_fiberwise univ f p

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics

section

set_option linter.style.header false

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A readout that keeps the whole state leaves nothing undetermined: the conditional entropy of
the state given itself is zero. -/
theorem condEntropy_id (p : α → ℝ) : condEntropy (fun a : α => a) p = 0 := by
  unfold condEntropy push
  apply Finset.sum_eq_zero
  intro a _
  have : (∑ a' with a' = a, p a') = p a := by
    rw [Finset.filter_eq' univ a]
    simp
  rw [this, sub_self, mul_zero]

omit [DecidableEq α] in
/-- For a readout with one value the conditional entropy is the entropy itself, for weights
that add up to one. -/
theorem condEntropy_const (p : α → ℝ) (hp : ∑ a, p a = 1) :
    condEntropy (fun _ : α => ()) p = shannon p := by
  unfold condEntropy push shannon
  apply Finset.sum_congr rfl
  intro a _
  have : (∑ a' with (() : Unit) = (), p a') = 1 := by simpa using hp
  rw [this, Real.log_one, zero_sub, Real.negMulLog]
  ring

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics

section

set_option linter.style.header false

open Finset

/-- E2 §10: a permutation of the states keeps the full entropy. -/
theorem entropy_permutation_invariant {α : Type*} [Fintype α] (σ : α ≃ α) (p : α → ℝ) :
    shannon (p ∘ σ) = shannon p := by
  unfold shannon
  exact Equiv.sum_comp σ (fun a => Real.negMulLog (p a))

/-- E2 §10: a doubly stochastic mixing step does not lower the entropy: if `A` has non-negative
entries with all row sums and all column sums one, and `p` is a law, then the law
`q i = Σ_j A i j p j` has `H(q) ≥ H(p)`. -/
theorem doubly_stochastic_entropy {α : Type*} [Fintype α] (A : α → α → ℝ) (p : α → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    (hp : ∀ j, 0 ≤ p j) :
    shannon p ≤ shannon (fun i => ∑ j, A i j * p j) := by
  unfold shannon
  have jensen : ∀ i, ∑ j, A i j * Real.negMulLog (p j) ≤ Real.negMulLog (∑ j, A i j * p j) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun j => A i j) (p := p)
      (fun j _ => hA i j) (hrow i) (fun j _ => hp j)
    simpa [smul_eq_mul] using this
  calc ∑ j, Real.negMulLog (p j) = ∑ j, (∑ i, A i j) * Real.negMulLog (p j) := by
        apply Finset.sum_congr rfl; intro j _; rw [hcol j, one_mul]
    _ = ∑ i, ∑ j, A i j * Real.negMulLog (p j) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
    _ ≤ ∑ i, Real.negMulLog (∑ j, A i j * p j) := Finset.sum_le_sum fun i _ => jensen i

end

end AbstractPhysics.AbstractStructure.Statistics
