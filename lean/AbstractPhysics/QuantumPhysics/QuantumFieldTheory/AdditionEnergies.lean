import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Addition energies

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

theorem endpoint_energy_gives_closure (E r₁ r₂ : ℕ → ℕ → ℝ)
    (h1 : ∀ n m, r₁ n m = E (n + 1) m - E n m) (h2 : ∀ n m, r₂ n m = E n (m + 1) - E n m) (n m : ℕ) :
    r₁ n m + r₂ (n + 1) m = r₂ n m + r₁ n (m + 1) := by
  rw [h1, h2, h2, h1]; ring

/-- The energy summed along the first mode at `m = 0` and then along the second mode. -/
def pathEnergy (r₁ r₂ : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ range n, r₁ i 0 + ∑ j ∈ range m, r₂ n j

theorem closure_gives_endpoint_energy (r₁ r₂ : ℕ → ℕ → ℝ)
    (hc : ∀ n m, r₁ n m + r₂ (n + 1) m = r₂ n m + r₁ n (m + 1)) (n m : ℕ) :
    pathEnergy r₁ r₂ (n + 1) m - pathEnergy r₁ r₂ n m = r₁ n m
    ∧ pathEnergy r₁ r₂ n (m + 1) - pathEnergy r₁ r₂ n m = r₂ n m := by
  constructor
  · induction m with
    | zero => simp [pathEnergy, Finset.sum_range_succ]
    | succ k ih =>
      simp only [pathEnergy, Finset.sum_range_succ] at ih ⊢
      have := hc n k
      linarith
  · simp [pathEnergy, Finset.sum_range_succ]

theorem energy_unique_from_increments (E E' r₁ r₂ : ℕ → ℕ → ℝ)
    (h1 : ∀ n m, E (n + 1) m - E n m = r₁ n m) (h2 : ∀ n m, E n (m + 1) - E n m = r₂ n m)
    (h1' : ∀ n m, E' (n + 1) m - E' n m = r₁ n m) (h2' : ∀ n m, E' n (m + 1) - E' n m = r₂ n m)
    (h0 : E 0 0 = E' 0 0) (n m : ℕ) : E n m = E' n m := by
  have hrow : ∀ n, E n 0 = E' n 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => have := h1 k 0; have := h1' k 0; linarith
  induction m with
  | zero => exact hrow n
  | succ k ih => have := h2 n k; have := h2' n k; linarith

theorem closure_allows_zero_coupling (ε₁ ε₂ : ℝ) (n m : ℕ) :
    (ε₁ + 0 * (m : ℝ)) + (ε₂ + 0 * ((n : ℝ) + 1)) = (ε₂ + 0 * (n : ℝ)) + (ε₁ + 0 * ((m : ℝ) + 1)) := by
  ring

theorem energy_bounded_below (ε₁ ε₂ g : ℝ) (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (hg : 0 ≤ g) (n m : ℕ) :
    0 ≤ ε₁ * n + ε₂ * m + g * n * m := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_nonneg (mul_nonneg hg hn) hm
  have := mul_nonneg h1 hn
  have := mul_nonneg h2 hm
  linarith

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

/-- Closure of the addition energies as an equivalence: it holds exactly when the two couplings are equal. -/
theorem closure_iff_reciprocity (ε₁ ε₂ g₁₂ g₂₁ : ℝ) :
    (∀ n m : ℕ, (ε₁ + g₁₂ * m) + (ε₂ + g₂₁ * ((n : ℝ) + 1)) = (ε₂ + g₂₁ * n) + (ε₁ + g₁₂ * ((m : ℝ) + 1)))
      ↔ g₁₂ = g₂₁ := by
  constructor
  · intro h; have := h 0 0; simp at this; linarith
  · intro h n m; rw [h]; ring

/-- sum of the increments along a monotone path from (n,m): `true` = first mode -/
def along (r₁ r₂ : ℕ → ℕ → ℝ) : ℕ → ℕ → List Bool → ℝ
  | _, _, [] => 0
  | n, m, true :: l => r₁ n m + along r₁ r₂ (n + 1) m l
  | n, m, false :: l => r₂ n m + along r₁ r₂ n (m + 1) l

theorem along_eq (r₁ r₂ : ℕ → ℕ → ℝ)
    (hc : ∀ n m, r₁ n m + r₂ (n + 1) m = r₂ n m + r₁ n (m + 1)) (l : List Bool) :
    ∀ n m, along r₁ r₂ n m l
      = pathEnergy r₁ r₂ (n + l.count true) (m + l.count false) - pathEnergy r₁ r₂ n m := by
  induction l with
  | nil => intro n m; simp [along]
  | cons b l ih =>
    intro n m
    have h := closure_gives_endpoint_energy r₁ r₂ hc n m
    cases b with
    | true =>
      simp only [along, ih, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      rw [show n + 1 + l.count true = n + (l.count true + 1) by ring]; linarith [h.1]
    | false =>
      simp only [along, ih, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      rw [show m + 1 + l.count false = m + (l.count false + 1) by ring]; linarith [h.2]

/-- any two monotone paths from the origin with the same endpoint have the same sum -/
theorem path_independent (r₁ r₂ : ℕ → ℕ → ℝ)
    (hc : ∀ n m, r₁ n m + r₂ (n + 1) m = r₂ n m + r₁ n (m + 1)) (l l' : List Bool)
    (h1 : l.count true = l'.count true) (h2 : l.count false = l'.count false) :
    along r₁ r₂ 0 0 l = along r₁ r₂ 0 0 l' := by
  rw [along_eq r₁ r₂ hc, along_eq r₁ r₂ hc, h1, h2]

/-- order-k differences isolate the k-body term (one mode) -/
theorem isolates (c : ℕ → ℝ) (p k : ℕ) (hk : k ≤ p) :
    (fwdDiff (1:ℕ))^[k] (fun n : ℕ => ∑ j ∈ range (p + 1), c j * (n.choose j : ℝ)) 0 = c k := by
  have h := fwdDiff_iter_finsetSum (h := (1:ℕ)) (range (p + 1)) (fun j (n : ℕ) => c j • ((n.choose j : ℕ) : ℝ)) k
  have e : (fun n : ℕ => ∑ j ∈ range (p + 1), c j * (n.choose j : ℝ))
      = ∑ j ∈ range (p + 1), fun n : ℕ => c j • ((n.choose j : ℕ) : ℝ) := by
    funext n; simp
  rw [e, h, Finset.sum_apply, Finset.sum_eq_single k]
  · have := fwdDiff_iter_const_smul (h := (1:ℕ)) (c k) (fun n : ℕ => ((n.choose k : ℕ) : ℝ)) k
    have t := congrFun this 0
    have z := fwdDiff_iter_choose_zero (R := ℝ) k k
    simp only [Pi.smul_def] at t
    rw [t, z]; simp
  · intro j _ hj
    have := fwdDiff_iter_const_smul (h := (1:ℕ)) (c j) (fun n : ℕ => ((n.choose j : ℕ) : ℝ)) k
    have t := congrFun this 0
    have z := fwdDiff_iter_choose_zero (R := ℝ) j k
    simp only [Pi.smul_def] at t
    rw [t, z, if_neg (Ne.symm hj), smul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem difference_closure_iff_energy (r₁ r₂ : ℕ → ℕ → ℝ) :
    (∀ n m, r₁ n m + r₂ (n + 1) m = r₂ n m + r₁ n (m + 1))
      ↔ ∃ E : ℕ → ℕ → ℝ, (∀ n m, E (n + 1) m - E n m = r₁ n m) ∧ (∀ n m, E n (m + 1) - E n m = r₂ n m) := by
  constructor
  · intro hc
    exact ⟨pathEnergy r₁ r₂, fun n m => (closure_gives_endpoint_energy r₁ r₂ hc n m).1,
      fun n m => (closure_gives_endpoint_energy r₁ r₂ hc n m).2⟩
  · rintro ⟨E, h1, h2⟩ n m
    have a := h1 n m
    have b := h2 (n + 1) m
    have c := h2 n m
    have d := h1 n (m + 1)
    linarith

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

/-- closure on every unit square for finitely many modes gives an energy -/
theorem energy_exists {ι : Type*} [DecidableEq ι] (r : ι → (ι → ℕ) → ℝ)
    (hc : ∀ i j n, i ≠ j → r j (Function.update n i (n i + 1)) - r j n = r i (Function.update n j (n j + 1)) - r i n)
    (s : Finset ι) : ∃ E : (ι → ℕ) → ℝ, ∀ i ∈ s, ∀ n, E (Function.update n i (n i + 1)) - E n = r i n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨fun n => E (Function.update n a 0) + ∑ k ∈ range (n a), r a (Function.update n a k), ?_⟩
    intro i hi n
    by_cases hia : i = a
    · subst hia
      simp [Finset.sum_range_succ]
    · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
      have hai : a ≠ i := fun h => hia h.symm
      have e0 : ∀ k, Function.update (Function.update n i (n i + 1)) a k
          = Function.update (Function.update n a k) i ((Function.update n a k) i + 1) := by
        intro k; rw [Function.update_of_ne hia, Function.update_comm hai]
      have h1 := hE i his (Function.update n a 0)
      have h2 : ∀ m, ∑ k ∈ range m, r a (Function.update (Function.update n i (n i + 1)) a k)
          - ∑ k ∈ range m, r a (Function.update n a k) = r i (Function.update n a m) - r i (Function.update n a 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m im =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h := hc i a (Function.update n a m) hia
          rw [← e0 m] at h
          simp only [Function.update_self, Function.update_idem] at h
          linarith
      have h3 := h2 (n a)
      rw [Function.update_eq_self] at h3
      simp only [Function.update_of_ne hai, e0 0]
      linarith

theorem closure_iff_energy {ι : Type*} [DecidableEq ι] [Fintype ι] (r : ι → (ι → ℕ) → ℝ) :
    (∀ i j n, i ≠ j → r j (Function.update n i (n i + 1)) - r j n = r i (Function.update n j (n j + 1)) - r i n)
    ↔ ∃ E : (ι → ℕ) → ℝ, ∀ i n, E (Function.update n i (n i + 1)) - E n = r i n := by
  constructor
  · intro h; obtain ⟨E, hE⟩ := energy_exists r h Finset.univ; exact ⟨E, fun i n => hE i (mem_univ i) n⟩
  · rintro ⟨E, hE⟩ i j n hij
    have hc : Function.update (Function.update n i (n i + 1)) j ((Function.update n i (n i + 1)) j + 1)
        = Function.update (Function.update n j (n j + 1)) i ((Function.update n j (n j + 1)) i + 1) := by
      rw [Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_comm hij]
    rw [← hE j, ← hE j, ← hE i, ← hE i, hc]; ring

theorem energy_unique {ι : Type*} [DecidableEq ι] [Fintype ι] (E E' : (ι → ℕ) → ℝ)
    (h : ∀ i n, E (Function.update n i (n i + 1)) - E n = E' (Function.update n i (n i + 1)) - E' n) (n : ι → ℕ) :
    E n - E' n = E 0 - E' 0 := by
  have key : ∀ N, ∀ n : ι → ℕ, ∑ i, n i = N → E n - E' n = E 0 - E' 0 := by
    intro N
    induction N with
    | zero => intro n hn; have : n = 0 := by funext i; exact (Finset.sum_eq_zero_iff.mp hn) i (mem_univ i)
              rw [this]
    | succ N ih =>
      intro n hn
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        by_contra hh; push_neg at hh; simp [hh] at hn
      have e : Function.update (Function.update n i (n i - 1)) i ((Function.update n i (n i - 1)) i + 1) = n := by
        rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Function.update_eq_self]
      have hs : ∑ k, Function.update n i (n i - 1) k = N := by
        have h1 := Finset.sum_update_of_mem (mem_univ i) n (n i - 1)
        have h2 := Finset.add_sum_erase univ n (mem_univ i)
        rw [h1]; rw [← Finset.erase_eq]; omega
      have a := ih _ hs
      have b := h i (Function.update n i (n i - 1))
      rw [e] at b; linarith
  exact key _ n rfl

theorem check_energy : en 2 3 1 1 1 = 6 := by
  simp only [en]; norm_num

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 8.6 in two modes: the multi-index expansion follows from the one-mode one -/
theorem forward_difference_expansion_two_modes (E : ℕ → ℕ → ℝ) (n m : ℕ) :
    E n m = ∑ k ∈ range (n+1), ∑ l ∈ range (m+1), (n.choose k : ℝ) * (m.choose l) *
      ((fwdDiff (1:ℕ))^[l] (fun b => ((fwdDiff (1:ℕ))^[k] (fun a => E a b)) 0)) 0 := by
  have one : ∀ (g : ℕ → ℝ) (n : ℕ), g n = ∑ k ∈ range (n+1), (n.choose k : ℝ) * ((fwdDiff (1:ℕ))^[k] g) 0 := by
    intro g n
    have h := shift_eq_sum_fwdDiff_iter (h := (1:ℕ)) g n 0
    simpa [nsmul_eq_mul] using h
  rw [one (fun a => E a m) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one (fun b => ((fwdDiff (1:ℕ))^[k] (fun a => E a b)) 0) m, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
