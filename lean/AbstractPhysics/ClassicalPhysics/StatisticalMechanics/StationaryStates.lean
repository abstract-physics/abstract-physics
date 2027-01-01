import Mathlib

/-!
# Stationary states

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

/-- Finite chain, both ends fixed: only the N inner equations are used. -/
theorem stationary_unique_ends (N : ℕ) (n : ℕ → ℝ) (nL nR : ℝ) (h0 : n 0 = nL) (h1 : n (N + 1) = nR)
    (h : ∀ j < N, n j - 2 * n (j + 1) + n (j + 2) = 0) :
    ∀ j ≤ N + 1, n j = nL + (nR - nL) * ((j : ℝ) / (N + 1)) := by
  have key : ∀ j ≤ N + 1, n j = n 0 + (n 1 - n 0) * j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j with
      | 0 => intro _; simp
      | 1 => intro _; simp
      | (m + 2) =>
        intro hj
        have a := ih m (by omega) (by omega)
        have b := ih (m + 1) (by omega) (by omega)
        have c := h m (by omega)
        push_cast at b ⊢
        linarith
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have e := key (N + 1) le_rfl
  push_cast at e
  have s : n 1 - n 0 = (nR - nL) / (N + 1) := by
    rw [eq_div_iff hN]; rw [← h1, ← h0]; linarith
  intro j hj
  rw [key j hj, s, h0]; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

variable {V : Type*} [Fintype V]

/-- Summation by parts for symmetric rates. -/
theorem dirichlet (c : V → V → ℝ) (hs : ∀ x y, c x y = c y x) (d : V → ℝ) :
    ∑ x, d x * ∑ y, c x y * (d y - d x) = -(1 / 2) * ∑ x, ∑ y, c x y * (d x - d y) ^ 2 := by
  have e1 : ∑ x, d x * ∑ y, c x y * (d y - d x) = ∑ x, ∑ y, c x y * (d x * (d y - d x)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ∑ y, c x y * (d x * (d y - d x)) = ∑ x, ∑ y, c x y * (d y * (d x - d y)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs y x]
  have e3 : ∑ x, ∑ y, c x y * (d x * (d y - d x)) + ∑ x, ∑ y, c x y * (d y * (d x - d y))
      = -∑ x, ∑ y, c x y * (d x - d y) ^ 2 := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e1]; linarith

/-- Any finite set of sites (the lattice in three dimensions included), symmetric nonnegative rates,
every site joined to a reservoir site: two stationary profiles with the same reservoir values are equal.
No uniformity across is assumed. -/
theorem stationary_unique_graph (c : V → V → ℝ) (hs : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (R : Set V) (hconn : ∀ x, ∃ r ∈ R, Relation.ReflTransGen (fun a b => 0 < c a b) x r)
    (n m : V → ℝ) (hR : ∀ r ∈ R, n r = m r)
    (hn : ∀ x ∉ R, ∑ y, c x y * (n y - n x) = 0) (hm : ∀ x ∉ R, ∑ y, c x y * (m y - m x) = 0) :
    n = m := by
  set d : V → ℝ := fun x => n x - m x with hd
  have hz : ∑ x, d x * ∑ y, c x y * (d y - d x) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ R
    · simp [hd, hR x hx]
    · have : ∑ y, c x y * (d y - d x) = ∑ y, c x y * (n y - n x) - ∑ y, c x y * (m y - m x) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by simp only [hd]; ring
      rw [this, hn x hx, hm x hx]; ring
  rw [dirichlet c hs d] at hz
  have hz' : ∑ x, ∑ y, c x y * (d x - d y) ^ 2 = 0 := by linarith
  have nn : ∀ x y, 0 ≤ c x y * (d x - d y) ^ 2 := fun x y => mul_nonneg (hc x y) (sq_nonneg _)
  have edge : ∀ x y, 0 < c x y → d x = d y := by
    intro x y hxy
    have a := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => nn x y)).1 hz' x (mem_univ x)
    have b := (sum_eq_zero_iff_of_nonneg (fun y _ => nn x y)).1 a y (mem_univ y)
    rcases mul_eq_zero.1 b with h | h
    · exact absurd h hxy.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  funext x
  obtain ⟨r, hr, hp⟩ := hconn x
  have : d x = d r := by
    have g : ∀ z, Relation.ReflTransGen (fun a b => 0 < c a b) x z → d x = d z := by
      intro z hz1
      induction hz1 with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (edge _ _ hbc)
    exact g r hp
  have h0 : d r = 0 := by simp [hd, hR r hr]
  have : n x - m x = 0 := by rw [← h0, ← this]
  linarith

/-- Deviations decay: with `μ` a lower bound of the Dirichlet form (`chain_bound` gives one for a chain),
the squared deviation falls at least as `exp (-2 μ t)`. -/
theorem deviation_decays (c : V → V → ℝ) (hs : ∀ x y, c x y = c y x) (R : Set V) (μ : ℝ)
    (hμ : ∀ f : V → ℝ, (∀ r ∈ R, f r = 0) → μ * ∑ x, f x ^ 2 ≤ 1 / 2 * ∑ x, ∑ y, c x y * (f x - f y) ^ 2)
    (d : V → ℝ → ℝ) (hR : ∀ r ∈ R, ∀ t, d r t = 0)
    (hd : ∀ x ∉ R, ∀ t, HasDerivAt (d x) (∑ y, c x y * (d y t - d x t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, d x t ^ 2 ≤ (∑ x, d x 0 ^ 2) * Real.exp (-2 * μ * t) := by
  classical
  have hE : ∀ t, HasDerivAt (fun t => ∑ x, d x t ^ 2)
      (-∑ x, ∑ y, c x y * (d x t - d y t) ^ 2) t := by
    intro t
    have h1 : ∀ x ∈ (univ : Finset V), HasDerivAt (fun t => d x t ^ 2)
        (2 * (d x t * ∑ y, c x y * (d y t - d x t))) t := by
      intro x _
      by_cases hx : x ∈ R
      · have e : (fun t => d x t ^ 2) = fun _ => (0 : ℝ) := by funext s; simp [hR x hx s]
        rw [e, hR x hx t]; simpa using hasDerivAt_const t (0 : ℝ)
      · have := (hd x hx t).pow 2
        convert this using 1; simp; ring
    have h2 := HasDerivAt.fun_sum h1
    convert h2 using 1
    rw [← mul_sum, dirichlet c hs (fun x => d x t)]; ring
  have hF : ∀ t, HasDerivAt (fun t => (∑ x, d x t ^ 2) * Real.exp (2 * μ * t))
      ((-∑ x, ∑ y, c x y * (d x t - d y t) ^ 2) * Real.exp (2 * μ * t)
        + (∑ x, d x t ^ 2) * (Real.exp (2 * μ * t) * (2 * μ))) t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (2 * μ * t)) (Real.exp (2 * μ * t) * (2 * μ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * μ)).exp
    exact (hE t).mul he
  have hanti : Antitone (fun t => (∑ x, d x t ^ 2) * Real.exp (2 * μ * t)) := by
    refine antitone_of_deriv_nonpos (fun t => (hF t).differentiableAt) fun t => ?_
    rw [(hF t).deriv]
    have b := hμ (fun x => d x t) (fun r hr => hR r hr t)
    have p := Real.exp_pos (2 * μ * t)
    nlinarith
  have h := hanti ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have p := Real.exp_pos (2 * μ * t)
  have e : Real.exp (-2 * μ * t) = (Real.exp (2 * μ * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [e, ← div_eq_mul_inv, le_div_iff₀ p]; exact h

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

/-- On a chain with a fixed end every deviation is bounded by the sum of the squared steps, so a
positive `μ` exists (`1/((N+1)(N+1))` after summing over the inner sites). -/
theorem chain_bound (N : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (j : ℕ) (hj : j ≤ N + 1) :
    f j ^ 2 ≤ (N + 1) * ∑ i ∈ range (N + 1), (f (i + 1) - f i) ^ 2 := by
  have e : f j = ∑ i ∈ range j, (f (i + 1) - f i) := by rw [sum_range_sub, h0, sub_zero]
  have cs := sq_sum_le_card_mul_sum_sq (s := range j) (f := fun i => f (i + 1) - f i)
  rw [card_range] at cs
  have m : ∑ i ∈ range j, (f (i + 1) - f i) ^ 2 ≤ ∑ i ∈ range (N + 1), (f (i + 1) - f i) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => sq_nonneg _
  have p : 0 ≤ ∑ i ∈ range j, (f (i + 1) - f i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have q : (j : ℝ) ≤ N + 1 := by exact_mod_cast hj
  rw [e]
  calc _ ≤ (j : ℝ) * ∑ i ∈ range j, (f (i + 1) - f i) ^ 2 := cs
    _ ≤ _ := mul_le_mul q m p (by positivity)

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
