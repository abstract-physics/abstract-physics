import Mathlib

/-!
# The arithmetic of scalars

The topical paper on arithmetic tensor geometry, chapter 5.

* `scalar_balance` — over the positive integers the losses `l v_p(m) log p` at the primes add to
  `l log m`.
* `changed_normalization` — `2 log 2 ≠ log 2`: the two sides of the balance of `m = 2` when the
  coefficient at the prime two is doubled.
* `scalar_characterization` — coefficients at the primes whose weighted exponents add to `l log m`
  for every positive integer are `l log p`.
* `finitely_generated_iff_integral` — the ring generated over the integers by finitely many elements
  is finitely generated as a module exactly when each of them is integral.
* `number_field_product_formula` — the product formula of a number field (Mathlib).
* `mean_log_le_log_mean` — for positive numbers the mean of the logarithms is at most the logarithm
  of the mean.
* `local_loss_bound` — at one prime: `log r - log Σ_j p^(-l v_j) ≤ (l / r) Σ_j v_j log p`.
* `matrix_comparison_diagonal` — the comparison inequality for the invariant factors `d_j` of an
  integer matrix of rank `r`: the losses at the primes add to at most `(l / r) log Π d_j`.
-/

namespace ArithmeticTensor

open Real Finset

theorem scalar_balance (m : ℕ) (l : ℝ) :
    (m.factorization.sum fun p t => l * (t * Real.log p)) = l * Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.mul_sum]

theorem changed_normalization : (2 : ℝ) * Real.log 2 ≠ Real.log 2 := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro h
  linarith

theorem scalar_characterization (c : ℕ → ℝ) (l : ℝ)
    (h : ∀ m : ℕ, 0 < m → (m.factorization.sum fun p t => (t : ℝ) * c p) = l * Real.log m)
    (p : ℕ) (hp : p.Prime) : c p = l * Real.log p := by
  have := h p hp.pos
  rw [hp.factorization, Finsupp.sum_single_index (by simp)] at this
  simpa using this

theorem finitely_generated_iff_integral {A : Type*} [CommRing A] (s : Finset A) :
    (Algebra.adjoin ℤ (s : Set A)).toSubmodule.FG ↔ ∀ a ∈ s, IsIntegral ℤ a := by
  constructor
  · intro hfg a ha
    exact IsIntegral.of_mem_of_fg _ hfg a (Algebra.subset_adjoin (by exact_mod_cast ha))
  · intro h
    exact fg_adjoin_of_finite s.finite_toSet fun a ha => h a (by exact_mod_cast ha)

theorem number_field_product_formula {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    (∏ w : NumberField.InfinitePlace K, w x ^ w.mult) * ∏ᶠ w : NumberField.FinitePlace K, w x = 1 :=
  NumberField.prod_abs_eq_one hx

theorem mean_log_le_log_mean {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (hx : ∀ j, 0 < x j) :
    (∑ j, Real.log (x j)) / r ≤ Real.log ((∑ j, x j) / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hw : ∑ _j : Fin r, (1 / (r : ℝ)) = 1 := by
    simp
    field_simp
  have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin r => 1 / (r : ℝ)) x
    (fun _ _ => by positivity) hw (fun j _ => (hx j).le)
  have hpos : 0 < ∏ j, x j ^ (1 / (r : ℝ)) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _
  have h1 := Real.log_le_log hpos hmean
  rw [Real.log_prod (fun j _ => ne_of_gt (Real.rpow_pos_of_pos (hx j) _))] at h1
  have e1 : ∑ j, Real.log (x j ^ (1 / (r : ℝ))) = (∑ j, Real.log (x j)) / r := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_rpow (hx j)]
    ring
  have e2 : ∑ j, 1 / (r : ℝ) * x j = (∑ j, x j) / r := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, e2] at h1
  exact h1

theorem local_loss_bound {r : ℕ} (hr : 0 < r) (p : ℕ) (hp : 1 < p) (l : ℝ) (v : Fin r → ℕ) :
    Real.log r - Real.log (∑ j, (p : ℝ) ^ (-(l * v j)))
      ≤ l / r * ∑ j, (v j : ℝ) * Real.log p := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hp' : (0 : ℝ) < p := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hx : ∀ j, 0 < (p : ℝ) ^ (-(l * v j)) := fun j => Real.rpow_pos_of_pos hp' _
  have h := mean_log_le_log_mean hr (fun j => (p : ℝ) ^ (-(l * v j))) hx
  have hsum : 0 < ∑ j, (p : ℝ) ^ (-(l * v j)) :=
    Finset.sum_pos (fun j _ => hx j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [Real.log_div (ne_of_gt hsum) (ne_of_gt hr')] at h
  have e : ∑ j, Real.log ((p : ℝ) ^ (-(l * v j))) = -(l * ∑ j, (v j : ℝ) * Real.log p) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_rpow hp']
    ring
  rw [e] at h
  have : l / r * ∑ j, (v j : ℝ) * Real.log p = -(-(l * ∑ j, (v j : ℝ) * Real.log p) / r) := by
    ring
  rw [this]
  linarith

theorem matrix_comparison_diagonal {r : ℕ} (hr : 0 < r) (d : Fin r → ℕ) (hd : ∀ j, 0 < d j) (l : ℝ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ j, (d j).factorization.support ⊆ S) :
    ∑ p ∈ S, (Real.log r - Real.log (∑ j, (p : ℝ) ^ (-(l * (d j).factorization p))))
      ≤ l / r * Real.log (∏ j, (d j : ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ∑ p ∈ S, (Real.log r - Real.log (∑ j, (p : ℝ) ^ (-(l * (d j).factorization p))))
      ≤ ∑ p ∈ S, l / r * ∑ j, ((d j).factorization p : ℝ) * Real.log p :=
    Finset.sum_le_sum fun p hp =>
      local_loss_bound hr p (hS p hp).one_lt l fun j => (d j).factorization p
  have h2 : ∑ p ∈ S, l / r * ∑ j, ((d j).factorization p : ℝ) * Real.log p
      = l / r * ∑ j, Real.log (d j) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_nat_eq_sum_factorization]
    rw [Finsupp.sum_of_support_subset _ (hsupp j) _ (by simp)]
  rw [h2] at h1
  rw [Real.log_prod (fun j _ => by exact_mod_cast (ne_of_gt (hd j)))]
  exact h1

/-- The slopes in the scale of the losses of a positive integer at the primes determine it. -/
theorem slopes_determine (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime →
      (m.factorization p : ℝ) * Real.log p = (n.factorization p : ℝ) * Real.log p) : m = n := by
  apply Nat.eq_of_factorization_eq hm hn
  intro p
  by_cases hp : p.Prime
  · have hlog : Real.log p ≠ 0 := by
      have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      exact (Real.log_pos h1).ne'
    have h2 := mul_right_cancel₀ hlog (h p hp)
    exact_mod_cast h2
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-- The loss of every positive integer at every prime tends to zero as the scale tends to zero. -/
theorem losses_common_zero (m p : ℕ) :
    Filter.Tendsto (fun l : ℝ => l * ((m.factorization p : ℝ) * Real.log p)) (nhds 0) (nhds 0) := by
  have h : Continuous fun l : ℝ => l * ((m.factorization p : ℝ) * Real.log p) := by fun_prop
  simpa using h.tendsto 0

/-- Twelve and eighteen, written by their prime powers: the exponents at two and at three are
`2, 1` and `1, 2`. -/
theorem same_zero_different_slopes :
    (2 ^ 2 * 3 ^ 1 : ℕ) = 12 ∧ (2 ^ 1 * 3 ^ 2 : ℕ) = 18 ∧
      (2 ^ 2 * 3 ^ 1 : ℕ).factorization 2 = 2 ∧ (2 ^ 2 * 3 ^ 1 : ℕ).factorization 3 = 1 ∧
      (2 ^ 1 * 3 ^ 2 : ℕ).factorization 2 = 1 ∧ (2 ^ 1 * 3 ^ 2 : ℕ).factorization 3 = 2 := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have e : ∀ a b : ℕ, (2 ^ a * 3 ^ b : ℕ).factorization =
      Finsupp.single 2 a + Finsupp.single 3 b := by
    intro a b
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      p2.factorization_pow, p3.factorization_pow]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> simp

end ArithmeticTensor
