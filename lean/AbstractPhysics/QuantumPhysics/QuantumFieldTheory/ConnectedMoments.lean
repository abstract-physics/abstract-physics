import Mathlib

/-!
# Connected moments

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

/-- connected moments given by the recursion over partitions are fixed by the moments -/
theorem connected_unique {ι : Type*} [DecidableEq ι] (C k k' : Finset ι → ℂ)
    (h : ∀ J, k J = C J - ∑ π ∈ (Finset.univ : Finset (Finpartition J)).filter (fun π => 2 ≤ π.parts.card), ∏ b ∈ π.parts, k b)
    (h' : ∀ J, k' J = C J - ∑ π ∈ (Finset.univ : Finset (Finpartition J)).filter (fun π => 2 ≤ π.parts.card), ∏ b ∈ π.parts, k' b)
    (J : Finset ι) : k J = k' J := by
  induction J using Finset.strongInduction with
  | H J ih =>
    rw [h, h']
    congr 1
    apply Finset.sum_congr rfl
    intro π hπ
    apply Finset.prod_congr rfl
    intro b hb
    apply ih
    refine lt_of_le_of_ne (π.le hb) ?_
    rintro rfl
    have h2 := (Finset.mem_filter.mp hπ).2
    obtain ⟨c, hc, hne⟩ := Finset.exists_mem_ne (by omega : 1 < π.parts.card) b
    have hd := π.disjoint hc hb hne
    have hle : c ≤ b := π.le hc
    exact π.ne_bot hc (disjoint_self.mp (hd.mono_right hle))

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
