import Mathlib

/-!
# Ordered binary model

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

/-- The rank of a finite binary word among the words of its length, in the order of branches
(DC (6)): `k([]) = 0`, `k(w b) = 2 k(w) + b`. -/
def rank : List Bool → ℕ := List.foldl (fun k b => 2 * k + b.toNat) 0

theorem rank_nil : rank [] = 0 := rfl

/-- DC (6). -/
theorem rank_recursion (w : List Bool) (b : Bool) : rank (w ++ [b]) = 2 * rank w + b.toNat := by
  simp [rank, List.foldl_append]

theorem foldl_shift (v : List Bool) (k : ℕ) :
    List.foldl (fun k b => 2 * k + b.toNat) k v = 2 ^ v.length * k + rank v := by
  induction v generalizing k with
  | nil => simp [rank]
  | cons b v ih =>
    have h1 := ih (2 * k + b.toNat)
    have h2 := ih (2 * 0 + b.toNat)
    simp only [List.foldl_cons, List.length_cons, rank] at h1 h2 ⊢
    rw [h1, h2, pow_succ]
    ring

/-- The rank of a concatenation: `k(w v) = 2^{|v|} k(w) + k(v)`. -/
theorem rank_append (w v : List Bool) : rank (w ++ v) = 2 ^ v.length * rank w + rank v := by
  rw [rank, List.foldl_append, foldl_shift]
  rfl

theorem rank_lt (v : List Bool) : rank v < 2 ^ v.length := by
  induction v using List.reverseRecOn with
  | nil => simp [rank]
  | append_singleton v b ih =>
    rw [rank_recursion, List.length_append, List.length_singleton, pow_succ]
    have : b.toNat ≤ 1 := by cases b <;> simp
    omega

/-- DC (7) in whole numbers: for an extension `w v` of `w`,
`2^{|v|} k(w) ≤ k(w v) ≤ 2^{|v|} k(w) + 2^{|v|} − 1`: the cells are nested. -/
theorem reading_nested (w v : List Bool) :
    2 ^ v.length * rank w ≤ rank (w ++ v) ∧ rank (w ++ v) < 2 ^ v.length * (rank w + 1) := by
  rw [rank_append]
  have := rank_lt v
  constructor
  · omega
  · rw [Nat.mul_add, Nat.mul_one]; omega

theorem rank_replicate_true (j : ℕ) : rank (List.replicate j true) + 1 = 2 ^ j := by
  induction j with
  | zero => simp [rank]
  | succ j ih =>
    rw [List.replicate_succ', rank_recursion, pow_succ]
    simp only [Bool.toNat_true]
    omega

theorem rank_replicate_false (j : ℕ) : rank (List.replicate j false) = 0 := by
  induction j with
  | zero => simp [rank]
  | succ j ih =>
    rw [List.replicate_succ', rank_recursion, ih]
    simp

/-- DC (10), one direction, at every level: the words `w 0 1…1` and `w 1 0…0` are neighbours:
their ranks differ by exactly one. -/
theorem boundary_pair_adjacent (w : List Bool) (j : ℕ) :
    rank (w ++ false :: List.replicate j true) + 1 = rank (w ++ true :: List.replicate j false) := by
  have e1 : w ++ false :: List.replicate j true = (w ++ [false]) ++ List.replicate j true := by simp
  have e2 : w ++ true :: List.replicate j false = (w ++ [true]) ++ List.replicate j false := by simp
  rw [e1, e2, rank_append (w ++ [false]), rank_append (w ++ [true]), rank_recursion,
    rank_recursion, rank_replicate_false]
  have h := rank_replicate_true j
  simp only [List.length_replicate, Bool.toNat_false, Bool.toNat_true, add_zero]
  have h2 : 2 ^ j * (2 * rank w + 1) = 2 ^ j * (2 * rank w) + 2 ^ j := by ring
  rw [h2]
  omega

/-- For two words of one length that first differ at a given place, the first with `0` there:
`k(w 1 v') + k(v) = k(w 0 v) + 2^{|v|} + k(v')`. -/
theorem separation_at_first_difference (w v v' : List Bool) (h : v.length = v'.length) :
    rank (w ++ true :: v') + rank v = rank (w ++ false :: v) + 2 ^ v.length + rank v' := by
  have e1 : w ++ true :: v' = (w ++ [true]) ++ v' := by simp
  have e2 : w ++ false :: v = (w ++ [false]) ++ v := by simp
  rw [e1, e2, rank_append (w ++ [true]), rank_append (w ++ [false]), rank_recursion,
    rank_recursion, ← h]
  simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
  ring

/-- Such words are neighbours exactly when `v` has the last rank of its level and `v'` the first
(in ranks; `neighbours_iff_boundary` has the form in symbols). -/
theorem separation_one_iff (w v v' : List Bool) (h : v.length = v'.length) :
    rank (w ++ true :: v') = rank (w ++ false :: v) + 1 ↔
      rank v + 1 = 2 ^ v.length ∧ rank v' = 0 := by
  have key := separation_at_first_difference w v v' h
  have hv := rank_lt v
  constructor
  · intro h1
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    omega

/-- The rank of a word that begins with the symbol `b`. -/
theorem rank_cons (b : Bool) (v : List Bool) : rank (b :: v) = 2 ^ v.length * b.toNat + rank v := by
  have := rank_append [b] v
  simpa [rank] using this

/-- From ranks to symbols: a word has rank zero exactly when all its symbols are zero. -/
theorem rank_zero_iff_all_false (v : List Bool) :
    rank v = 0 ↔ v = List.replicate v.length false := by
  induction v with
  | nil => simp [rank]
  | cons b v ih =>
    rw [rank_cons]
    cases b
    · simp [List.replicate_succ, ih]
    · have : 0 < 2 ^ v.length := by positivity
      simp [List.replicate_succ]

/-- From ranks to symbols: a word has the last rank of its level exactly when all its symbols
are one. -/
theorem rank_max_iff_all_true (v : List Bool) :
    rank v + 1 = 2 ^ v.length ↔ v = List.replicate v.length true := by
  induction v with
  | nil => simp [rank]
  | cons b v ih =>
    rw [rank_cons]
    have hlt := rank_lt v
    cases b
    · simp [List.replicate_succ, pow_succ]; omega
    · simp only [Bool.toNat_true, List.length_cons, List.replicate_succ, List.cons.injEq, true_and,
        pow_succ, mul_one]
      rw [← ih]; omega

/-- DC (10) at every level, in symbols and in both directions: the words `w 0 v` and `w 1 v'`
of one length are neighbours exactly when `v` is all ones and `v'` all zeros. -/
theorem neighbours_iff_boundary (w v v' : List Bool) (h : v.length = v'.length) :
    rank (w ++ true :: v') = rank (w ++ false :: v) + 1 ↔
      v = List.replicate v.length true ∧ v' = List.replicate v'.length false := by
  rw [separation_one_iff w v v' h, rank_max_iff_all_true, rank_zero_iff_all_false]

/-- DC III.1: no list of binary strings contains all of them: the string that differs from the
`j`-th string at place `j` is not in the list. -/
theorem cantor_diagonal (f : ℕ → ℕ → Bool) : ∃ x : ℕ → Bool, ∀ j, x ≠ f j :=
  ⟨fun j => !f j j, fun j h => by
    have := congrFun h j
    simp at this⟩

/-- DC III.2: the two extensions of a word by one symbol occupy consecutive positions of the next
level. -/
theorem children_distinct (w : List Bool) : rank (w ++ [false]) + 1 = rank (w ++ [true]) := by
  rw [rank_recursion, rank_recursion]
  simp

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
