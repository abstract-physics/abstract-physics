import Mathlib

/-!
# Integral lattices

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

open Finset

/-- R1: from the value `(ℓ + u/2) log q` at an infinite place and `ℓ log q` at a finite place. -/
theorem shared_label_count (q ℓ u : ℝ) (hq : 0 < q) (hu : u ≠ 0) :
    Real.exp (2 * ((ℓ + u / 2) * Real.log q - ℓ * Real.log q) / u) = q := by
  have e : 2 * ((ℓ + u / 2) * Real.log q - ℓ * Real.log q) / u = Real.log q := by
    field_simp
    ring
  rw [e, Real.exp_log hq]

theorem sum_exp_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (lam : ℝ) :
    0 < ∑ k, Real.exp (-lam * a k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty

/-- Every loss is non-negative. -/
theorem loss_nonneg {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) (lam : ℝ) (hl : 0 ≤ lam) :
    0 ≤ Real.log n - Real.log (∑ k, Real.exp (-lam * a k)) := by
  have hpos := sum_exp_pos hn a lam
  have hle : ∑ k, Real.exp (-lam * a k) ≤ (n : ℝ) := by
    calc ∑ k, Real.exp (-lam * a k) ≤ ∑ _k : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [Real.exp_le_one_iff]
          nlinarith [ha k]
      _ = n := by simp
  linarith [Real.log_le_log hpos hle]

/-- A loss is at most the scale times the mean of the levels. -/
theorem loss_le_mean {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (lam : ℝ) :
    Real.log n - Real.log (∑ k, Real.exp (-lam * a k)) ≤ lam * ((∑ k, a k) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := sum_exp_pos hn a lam
  have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin n))) (w := fun _ => (1 : ℝ) / n)
    (p := fun k => -lam * a k) (fun _ _ => by positivity)
    (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hj
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp, Real.log_mul (by positivity) hpos.ne', one_div, Real.log_inv] at hlog
  have e : (↑n)⁻¹ * (-lam * ∑ i, a i) = -(lam * ((∑ k, a k) / n)) := by
    field_simp
  rw [e] at hlog
  linarith

/-- The two inequalities for arbitrary non-negative levels `a p k` over a finite set of primes. -/
theorem comparison_loss_bounds {ι : Type*} (P : Finset ι) {n : ℕ} (hn : 0 < n) (a : ι → Fin n → ℝ)
    (ha : ∀ p k, 0 ≤ a p k) (lam : ℝ) (hl : 0 ≤ lam) :
    0 ≤ ∑ p ∈ P, (Real.log n - Real.log (∑ k, Real.exp (-lam * a p k)))
      ∧ ∑ p ∈ P, (Real.log n - Real.log (∑ k, Real.exp (-lam * a p k)))
          ≤ lam * ((∑ p ∈ P, ∑ k, a p k) / n) := by
  constructor
  · exact Finset.sum_nonneg (fun p _ => loss_nonneg hn (a p) (ha p) lam hl)
  · calc ∑ p ∈ P, (Real.log n - Real.log (∑ k, Real.exp (-lam * a p k)))
        ≤ ∑ p ∈ P, lam * ((∑ k, a p k) / n) := Finset.sum_le_sum (fun p _ => loss_le_mean hn (a p) lam)
      _ = lam * ((∑ p ∈ P, ∑ k, a p k) / n) := by
          rw [← Finset.mul_sum, Finset.sum_div]

/-- The levels of one entry add up to its logarithm. -/
theorem sum_valuations_log (k : ℕ) (P : Finset ℕ) (h : k.factorization.support ⊆ P) :
    ∑ p ∈ P, (k.factorization p : ℝ) * Real.log p = Real.log k := by
  rw [Real.log_nat_eq_sum_factorization k]
  exact (Finsupp.sum_of_support_subset k.factorization h (fun p t => (t : ℝ) * Real.log p)
    (fun p _ => by simp)).symm

theorem sum_sq_succ (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The initial slope is at most half the logarithm of the mean of the squares of the entries. -/
theorem slope_le_half_log_mean_sq (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n
      ≤ (1 / 2) * Real.log ((∑ k ∈ range n, ((k : ℝ) + 1) ^ 2) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj := ConcaveOn.le_map_sum (strictConcaveOn_log_Ioi.concaveOn) (t := range n) (w := fun _ => (1 : ℝ) / n)
    (p := fun k => ((k : ℝ) + 1) ^ 2) (fun _ _ => by positivity)
    (by simp; field_simp) (fun k _ => by simp only [Set.mem_Ioi]; positivity)
  simp only [smul_eq_mul] at hj
  have e1 : ∑ k ∈ range n, 1 / (n : ℝ) * Real.log (((k : ℝ) + 1) ^ 2)
      = 2 * ((∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.log_pow]
    push_cast
    ring
  have e2 : (∑ k ∈ range n, 1 / (n : ℝ) * ((k : ℝ) + 1) ^ 2 : ℝ)
      = (∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e1, e2] at hj
  linarith

/-- The initial slope increases strictly with the number of entries. -/
theorem slope_strict_mono (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n
      < (∑ k ∈ range (n + 1), Real.log ((k : ℝ) + 1)) / ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : ∑ k ∈ range n, Real.log ((k : ℝ) + 1) ≤ n * Real.log n := by
    have := Finset.sum_le_card_nsmul (range n) (fun k => Real.log ((k : ℝ) + 1)) (Real.log n) (by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.mp hk
        exact_mod_cast this
      exact Real.log_le_log (by positivity) hk')
    simpa using this
  have hL : Real.log n < Real.log ((n : ℝ) + 1) := Real.log_lt_log hn' (by linarith)
  rw [Finset.sum_range_succ, div_lt_div_iff₀ hn' (by linarith)]
  nlinarith

/-- Theorem 6 assembled for the matrix `diag(1, …, n)`: with the levels `v_p(k+1) · log p` over the primes up
to `n`, the total loss `D` satisfies `0 ≤ D ≤ λ (∑ log (k+1))/n ≤ (λ/2) log (n (n+1) (2n+1) / 6)`.
(`∑_{k<n} log (k+1)` is `log (n!)`.) -/
theorem theorem_six (n : ℕ) (hn : 0 < n) (lam : ℝ) (hl : 0 ≤ lam) :
    let P := (Finset.range (n + 1)).filter Nat.Prime
    let a : ℕ → Fin n → ℝ := fun p k => ((k.val + 1).factorization p : ℝ) * Real.log p
    let D := ∑ p ∈ P, (Real.log n - Real.log (∑ k, Real.exp (-lam * a p k)))
    0 ≤ D ∧ D ≤ lam * ((∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n)
      ∧ lam * ((∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n)
          ≤ lam / 2 * Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6) := by
  intro P a D
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ∀ p k, 0 ≤ a p k := fun p k =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hb := comparison_loss_bounds P hn a ha lam hl
  have hsum : ∑ p ∈ P, ∑ k, a p k = ∑ k ∈ range n, Real.log ((k : ℝ) + 1) := by
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => Real.log ((k : ℝ) + 1)) n]
    apply Finset.sum_congr rfl
    intro k _
    have hsub : (k.val + 1).factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_mem_primeFactors hp
      simp only [P, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp⟩
    have := sum_valuations_log (k.val + 1) P hsub
    simpa [a] using this
  refine ⟨hb.1, ?_, ?_⟩
  · have := hb.2
    rw [hsum] at this
    exact this
  · have h1 := slope_le_half_log_mean_sq n hn
    rw [sum_sq_succ] at h1
    have hmono : Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6 / n)
        ≤ Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hn']
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (mul_nonneg hn'.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
        (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
    calc lam * ((∑ k ∈ range n, Real.log ((k : ℝ) + 1)) / n)
        ≤ lam * (1 / 2 * Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6 / n)) :=
          mul_le_mul_of_nonneg_left h1 hl
      _ ≤ lam * (1 / 2 * Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6)) := by
          apply mul_le_mul_of_nonneg_left _ hl
          linarith
      _ = lam / 2 * Real.log ((n : ℝ) * (n + 1) * (2 * n + 1) / 6) := by ring

/-- The identity of logarithms behind the case of two entries (it is not derived here from the general sum). -/
theorem loss_two (lam : ℝ) :
    Real.log 2 - Real.log (1 + (2 : ℝ) ^ (-lam)) = Real.log (2 / (1 + (2 : ℝ) ^ (-lam))) := by
  have h : (0 : ℝ) < 1 + (2 : ℝ) ^ (-lam) := by positivity
  rw [Real.log_div (by norm_num) h.ne']

/-- R6: among `1, …, n` the number of entries of valuation `r` at the prime `p`. -/
theorem valuation_counts (n p r : ℕ) (hp : p.Prime) :
    #{e ∈ range n | (e + 1).factorization p = r} = n / p ^ r - n / p ^ (r + 1) := by
  have h1 := Nat.card_multiples n (p ^ r)
  have h2 := Nat.card_multiples n (p ^ (r + 1))
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := {e ∈ range n | p ^ r ∣ e + 1}) (fun e => p ^ (r + 1) ∣ e + 1)
  have ea : ({e ∈ {e ∈ range n | p ^ r ∣ e + 1} | p ^ (r + 1) ∣ e + 1} : Finset ℕ)
      = {e ∈ range n | p ^ (r + 1) ∣ e + 1} := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h'⟩, h'⟩
  have eb : ({e ∈ {e ∈ range n | p ^ r ∣ e + 1} | ¬ p ^ (r + 1) ∣ e + 1} : Finset ℕ)
      = {e ∈ range n | (e + 1).factorization p = r} := by
    ext e
    simp only [Finset.mem_filter]
    have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
    rw [hp.pow_dvd_iff_le_factorization hne, hp.pow_dvd_iff_le_factorization hne]
    constructor
    · rintro ⟨⟨h, h1'⟩, h2'⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, by omega⟩, by omega⟩
  rw [ea, eb, h1, h2] at hsplit
  omega

/-- R6: the counts are determined by the values at enough scales. -/
theorem counts_determined {K : Type*} [Field K] (f g : Polynomial K) (s : Finset K) (hf : f.degree < #s)
    (hg : g.degree < #s) (h : ∀ x ∈ s, f.eval x = g.eval x) : f = g :=
  Polynomial.eq_of_degrees_lt_of_eval_finset_eq s hf hg h

theorem lattice_product_invariant {K : Type*} [Field K] (e f t0 t1 : K) (h0 : t0 ≠ 0) (h1 : t1 ≠ 0) :
    (e * t1 / t0) * (f * t0 / t1) = e * f := by
  field_simp

/-- The local value `d · log ∑ exp (−(λ/d) a k)` is homogeneous of degree one in scale and separation. -/
theorem value_homogeneous {n : ℕ} (a : Fin n → ℝ) (lam d t : ℝ) (ht : t ≠ 0) :
    (t * d) * Real.log (∑ k, Real.exp (-((t * lam) / (t * d)) * a k))
      = t * (d * Real.log (∑ k, Real.exp (-(lam / d) * a k))) := by
  rw [mul_div_mul_left lam d ht]
  ring

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
