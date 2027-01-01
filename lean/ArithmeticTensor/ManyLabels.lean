import Mathlib

/-!
# A body with many labels of several commuting turns

`S` is the set of the labels of a body, whole vectors with one entry for each turn; `θ` gives the turns
in full circles. A part of label `n` is unchanged when `n · θ` is a whole number.

* `unchanged_iff_lattice` — a body is unchanged exactly when every label of the lattice spanned by `S`
  is unchanged: only the lattice counts. For one turn this is the common label of ATG.05.T01
  (`one_turn_common_label`).
* `up_to_phase_iff` — unchanged up to a common phase: only the differences of the labels count.
* `named_return` — a named turn alone returns after `1 / d` of a circle when `d` divides its entries.
* `label_is_count` — the label of a body for the turn of the phase is the count of its parts.
-/

namespace ArithmeticTensor.ManyLabels

variable {ι : Type*} [Fintype ι]

/-- `n · θ` is a whole number. -/
def Fixes (θ : ι → ℝ) (n : ι → ℤ) : Prop := ∃ m : ℤ, ∑ i, (n i : ℝ) * θ i = m

/-- The labels left unchanged by `θ` form a group. -/
def fixed (θ : ι → ℝ) : AddSubgroup (ι → ℤ) where
  carrier := {n | Fixes θ n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨k, hk⟩
    refine ⟨m + k, ?_⟩
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hm, hk]
  neg_mem' := by
    rintro a ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hm]

theorem unchanged_iff_lattice (θ : ι → ℝ) (S : Set (ι → ℤ)) :
    (∀ n ∈ S, Fixes θ n) ↔ ∀ n ∈ AddSubgroup.closure S, Fixes θ n := by
  constructor
  · intro h
    exact (AddSubgroup.closure_le (fixed θ)).mpr h
  · intro h n hn
    exact h n (AddSubgroup.subset_closure hn)

/-- Two bodies whose labels span the same lattice are left unchanged by the same turns. -/
theorem same_lattice (θ : ι → ℝ) {S T : Set (ι → ℤ)}
    (h : AddSubgroup.closure S = AddSubgroup.closure T) :
    (∀ n ∈ S, Fixes θ n) ↔ ∀ n ∈ T, Fixes θ n := by
  rw [unchanged_iff_lattice, h, ← unchanged_iff_lattice]

/-- Unchanged up to a common phase `c`: the differences from one label are unchanged. -/
theorem up_to_phase_iff (θ : ι → ℝ) (S : Set (ι → ℤ)) {n₀ : ι → ℤ} (h₀ : n₀ ∈ S) :
    (∃ c : ℝ, ∀ n ∈ S, ∃ m : ℤ, ∑ i, (n i : ℝ) * θ i = c + m) ↔ ∀ n ∈ S, Fixes θ (n - n₀) := by
  have e : ∀ n : ι → ℤ, ∑ i, ((n - n₀) i : ℝ) * θ i
      = ∑ i, (n i : ℝ) * θ i - ∑ i, (n₀ i : ℝ) * θ i := fun n => by
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨c, h⟩ n hn
    obtain ⟨m, hm⟩ := h n hn
    obtain ⟨m₀, hm₀⟩ := h n₀ h₀
    exact ⟨m - m₀, by rw [e, hm, hm₀]; push_cast; ring⟩
  · intro h
    refine ⟨∑ i, (n₀ i : ℝ) * θ i, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := h n hn
    exact ⟨m, by rw [e] at hm; linarith⟩

/-- One turn: the labels span the multiples of their common label `g`. -/
theorem one_turn_common_label (a b : ℤ) (x : ℝ) :
    ((∃ m : ℤ, (a : ℝ) * x = m) ∧ ∃ m : ℤ, (b : ℝ) * x = m) ↔
      ∃ m : ℤ, ((Int.gcd a b : ℤ) : ℝ) * x = m := by
  constructor
  · rintro ⟨⟨m, hm⟩, k, hk⟩
    refine ⟨m * Int.gcdA a b + k * Int.gcdB a b, ?_⟩
    rw [Int.gcd_eq_gcd_ab a b]; push_cast
    linear_combination (Int.gcdA a b : ℝ) * hm + (Int.gcdB a b : ℝ) * hk
  · rintro ⟨m, hm⟩
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left a b
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right a b
    have hu' : (a : ℝ) = ((Int.gcd a b : ℤ) : ℝ) * u := by exact_mod_cast hu
    have hv' : (b : ℝ) = ((Int.gcd a b : ℤ) : ℝ) * v := by exact_mod_cast hv
    exact ⟨⟨m * u, by rw [hu']; push_cast; linear_combination (u : ℝ) * hm⟩,
      ⟨m * v, by rw [hv']; push_cast; linear_combination (v : ℝ) * hm⟩⟩

/-- The turn `i₀` alone, by `1 / d` of a circle, leaves the body unchanged if `d` divides the entry `i₀`
of every label. -/
theorem named_return [DecidableEq ι] (S : Set (ι → ℤ)) (i₀ : ι) {d : ℤ} (hd : d ≠ 0) :
    (∀ n ∈ S, Fixes (fun i => if i = i₀ then 1 / (d : ℝ) else 0) n) ↔ ∀ n ∈ S, d ∣ n i₀ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have e : ∀ n : ι → ℤ, ∑ i, (n i : ℝ) * (if i = i₀ then 1 / (d : ℝ) else 0) = n i₀ / d := fun n => by
    simp [mul_ite, Finset.sum_ite_eq', div_eq_mul_inv]
  refine forall₂_congr fun n _ => ?_
  constructor
  · rintro ⟨m, hm⟩
    rw [e, div_eq_iff hd'] at hm
    exact ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [e, hm]; push_cast; field_simp

/-- A body made of parts with the labels `n i` is multiplied by `z ^ (∑ n i)` under the turn of the phase
by `z`: its label is the sum over its parts, that is, the count of the charge in it. -/
theorem label_is_count {κ : Type*} (s : Finset κ) (n : κ → ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∏ i ∈ s, z ^ n i = z ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

end ArithmeticTensor.ManyLabels
