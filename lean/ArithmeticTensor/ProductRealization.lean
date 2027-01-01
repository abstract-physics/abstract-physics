import Mathlib

/-!
# Product realizations of the two principles: a shift and a left multiplication

The topical paper on arithmetic tensor geometry, chapter 1. On sequences in a monoid `B` the shift `(A G) n = G (n + 1)` and the left
multiplication `(B_X G) n = X * G n` are two actions. Their equality on a sequence that starts at one
is the first principle; it fixes the sequence as the powers of `X`, and the second-order relation follows.

* `shift_ne_leftMul` — the two actions are different maps (in a monoid with zero and `1 ≠ 0`).
* `powers_of_agreement` — agreement of the two actions on `G` with `G 0 = 1` gives `G n = X ^ n`.
* `agreement_iff_powers` — and conversely: the sequence of powers is the only common solution.
* `two_step` — on a common solution `G (n + 2) = X ^ 2 * G n`.
* `two_step_even_odd` — the even and odd terms, written with the source `K = X ^ 2`.
* `two_step_converse` — the two-step relation with the two initial values `1`, `X` returns the powers.
* `two_step_needs_second_value` — without the second initial value the odd terms are not fixed.
* `idempotent_solutions` — the example with `A g = g`, `B g = g ^ 2` over the reals: the common
  solutions are `0` and `1`.
* `additive_evaluation_vanishes` — a real evaluation that adds on products vanishes on an idempotent.
* `stepwise_test`, `stepwise_test_iff` — a reading starts at one and advances by a fixed factor exactly
  when it is the sequence of powers.
-/

namespace ArithmeticTensor

/-- The shift of a sequence. -/
def shift {B : Type*} (G : ℕ → B) : ℕ → B := fun n => G (n + 1)

/-- Left multiplication of every term by a fixed element. -/
def leftMul {B : Type*} [Mul B] (X : B) (G : ℕ → B) : ℕ → B := fun n => X * G n

theorem shift_ne_leftMul {B : Type*} [MonoidWithZero B] [Nontrivial B] (X : B) :
    (shift : (ℕ → B) → ℕ → B) ≠ leftMul X := by
  intro h
  have h0 := congrFun (congrFun h (fun n => if n = 1 then (1 : B) else 0)) 0
  simp [shift, leftMul] at h0

theorem powers_of_agreement {B : Type*} [Monoid B] (X : B) (G : ℕ → B) (h0 : G 0 = 1)
    (h : shift G = leftMul X G) (n : ℕ) : G n = X ^ n := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have hk := congrFun h k
    simp only [shift, leftMul] at hk
    rw [hk, ih, pow_succ']

theorem agreement_iff_powers {B : Type*} [Monoid B] (X : B) (G : ℕ → B) :
    (G 0 = 1 ∧ shift G = leftMul X G) ↔ G = fun n => X ^ n := by
  constructor
  · rintro ⟨h0, h⟩
    funext n
    exact powers_of_agreement X G h0 h n
  · rintro rfl
    refine ⟨by simp, ?_⟩
    funext n
    simp [shift, leftMul, pow_succ']

theorem two_step {B : Type*} [Monoid B] (X : B) (G : ℕ → B) (h : shift G = leftMul X G) (n : ℕ) :
    G (n + 2) = X ^ 2 * G n := by
  have h1 := congrFun h (n + 1)
  have h2 := congrFun h n
  simp only [shift, leftMul] at h1 h2
  rw [show n + 2 = n + 1 + 1 from rfl, h1, h2, ← mul_assoc, sq]

theorem two_step_even_odd {B : Type*} [Monoid B] (X K : B) (hK : K = X ^ 2) (G : ℕ → B)
    (h0 : G 0 = 1) (h : shift G = leftMul X G) (j : ℕ) :
    G (2 * j) = K ^ j ∧ G (2 * j + 1) = K ^ j * X := by
  subst hK
  refine ⟨?_, ?_⟩
  · rw [powers_of_agreement X G h0 h, pow_mul]
  · rw [powers_of_agreement X G h0 h, pow_succ, pow_mul]

theorem two_step_converse {B : Type*} [Monoid B] (X : B) (G : ℕ → B) (h0 : G 0 = 1) (h1 : G 1 = X)
    (h : ∀ n, G (n + 2) = X ^ 2 * G n) (n : ℕ) : G n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | k + 2 => rw [h k, ih k (by omega), ← pow_add, add_comm]

theorem two_step_needs_second_value :
    ∃ G G' : ℕ → ℝ, G 0 = 1 ∧ G' 0 = 1 ∧ (∀ n, G (n + 2) = (1 : ℝ) ^ 2 * G n) ∧
      (∀ n, G' (n + 2) = (1 : ℝ) ^ 2 * G' n) ∧ G 1 ≠ G' 1 := by
  refine ⟨fun _ => 1, fun n => if n % 2 = 0 then 1 else 5, rfl, rfl, fun n => by simp, fun n => ?_, by norm_num⟩
  have : (n + 2) % 2 = n % 2 := by omega
  simp [this]

theorem idempotent_solutions (g : ℝ) : g = g ^ 2 ↔ g = 0 ∨ g = 1 := by
  constructor
  · intro h
    have : g * (g - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem additive_evaluation_vanishes {M : Type*} [Mul M] (P : M → ℝ)
    (hP : ∀ x y, P (x * y) = P x + P y) (x : M) (hx : x * x = x) : P x = 0 := by
  have := hP x x
  rw [hx] at this
  linarith

theorem stepwise_test {V : Type*} [Monoid V] (T : V) (r : ℕ → V) (h0 : r 0 = 1)
    (h : ∀ n, r (n + 1) = T * r n) (n : ℕ) : r n = T ^ n :=
  powers_of_agreement T r h0 (by funext k; exact h k) n

theorem stepwise_test_iff {V : Type*} [Monoid V] (T : V) (r : ℕ → V) :
    (r 0 = 1 ∧ ∀ n, r (n + 1) = T * r n) ↔ ∀ n, r n = T ^ n := by
  constructor
  · rintro ⟨h0, h⟩ n
    exact stepwise_test T r h0 h n
  · intro h
    exact ⟨by simpa using h 0, fun n => by rw [h (n + 1), h n, pow_succ']⟩

end ArithmeticTensor
