import Mathlib

/-!
# Numerical evaluations: the logarithmic law and the soft maximum

The topical paper on arithmetic tensor geometry, chapter 3.

* `additive_monotone_linear` — an additive monotone real function is a multiple of the identity
  (no continuity is assumed).
* `log_law` — a monotone function on the positive reals that turns products into sums is a
  non-negative multiple of the logarithm.
* `nat_log_law` — a monotone function on the positive integers that turns products into sums is
  a non-negative multiple of the logarithm: the value of a shared label of `d` values.
* `soft` — the aggregation `w log Σ exp (a j / w)`.
* `soft_ge_max`, `soft_le_max_add` — it lies between the largest term and the largest term plus
  `w log m`.
* `soft_scale` — `l * soft (w / l) a = soft w (l a)`.
* `soft_variational` — for weights `t` of total one, `Σ t a + w h(t) ≤ soft w a`, with `h` the entropy.
* `soft_variational_eq` — equality at the weights `exp (a j / w) / Σ exp (a i / w)`.
-/

namespace ArithmeticTensor

open Real Finset

theorem additive_monotone_linear (g : ℝ → ℝ) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hmono : Monotone g) (x : ℝ) : g x = g 1 * x := by
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g hadd
  have hq : ∀ q : ℚ, g q = g 1 * q := by
    intro q
    have h := map_rat_smul G q (1 : ℝ)
    simp only [G, AddMonoidHom.mk'_apply, Rat.smul_def, mul_one] at h
    rw [h, mul_comm]
  have h0 : g 0 = 0 := by simpa using hq 0
  have h1 : 0 ≤ g 1 := by
    have := hmono (zero_le_one : (0 : ℝ) ≤ 1)
    rwa [h0] at this
  apply le_antisymm
  · -- g x ≤ g 1 * x: otherwise a rational r > x with g 1 * r < g x
    by_contra hlt
    rw [not_le] at hlt
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, zero_mul] at hlt
      obtain ⟨r, hr⟩ := exists_rat_gt x
      have := hmono hr.le
      rw [hq r, ← h, zero_mul] at this
      linarith
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < g x / g 1 by rwa [lt_div_iff₀ h, mul_comm])
      have := hmono hr1.le
      rw [hq r] at this
      rw [lt_div_iff₀ h] at hr2
      nlinarith
  · by_contra hlt
    rw [not_le] at hlt
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, zero_mul] at hlt
      obtain ⟨r, hr⟩ := exists_rat_lt x
      have := hmono hr.le
      rw [hq r, ← h, zero_mul] at this
      linarith
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show g x / g 1 < x by rwa [div_lt_iff₀ h, mul_comm])
      have := hmono hr2.le
      rw [hq r] at this
      rw [div_lt_iff₀ h] at hr1
      nlinarith

theorem log_law (g : ℝ → ℝ) (hmul : ∀ x y, 0 < x → 0 < y → g (x * y) = g x + g y)
    (hmono : ∀ x y, 0 < x → x ≤ y → g x ≤ g y) :
    0 ≤ g (Real.exp 1) ∧ ∀ x, 0 < x → g x = g (Real.exp 1) * Real.log x := by
  have hlin := additive_monotone_linear (fun t => g (Real.exp t))
    (fun s t => by simp only [Real.exp_add]; exact hmul _ _ (Real.exp_pos s) (Real.exp_pos t))
    (fun s t hst => hmono _ _ (Real.exp_pos s) (Real.exp_le_exp.mpr hst))
  refine ⟨?_, fun x hx => ?_⟩
  · have h0 : g 1 = 0 := by
      have := hmul 1 1 one_pos one_pos
      rw [mul_one] at this
      linarith
    have := hmono 1 (Real.exp 1) one_pos (by simp)
    rwa [h0] at this
  · have := hlin (Real.log x)
    simp only [Real.exp_log hx] at this
    exact this

theorem nat_log_law (f : ℕ → ℝ) (hmul : ∀ d e, 0 < d → 0 < e → f (d * e) = f d + f e)
    (hmono : ∀ d e, 0 < d → d ≤ e → f d ≤ f e) :
    0 ≤ f 2 / Real.log 2 ∧ ∀ d, 0 < d → f d = f 2 / Real.log 2 * Real.log d := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : f 1 = 0 := by
    have := hmul 1 1 one_pos one_pos
    simp at this
    linarith
  have hpow : ∀ d, 0 < d → ∀ n : ℕ, f (d ^ n) = n * f d := by
    intro d hd n
    induction n with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, hmul _ _ (pow_pos hd k) hd, ih]
      push_cast
      ring
  have hf2 : 0 ≤ f 2 := by
    have := hmono 1 2 one_pos (by norm_num)
    rwa [h1] at this
  refine ⟨div_nonneg hf2 hlog2.le, fun d hd => ?_⟩
  have hfd : 0 ≤ f d := by
    have := hmono 1 d one_pos hd
    rwa [h1] at this
  -- for every n: with k = ⌊n log₂ d⌋, 2^k ≤ d^n < 2^(k+1)
  have key : ∀ n : ℕ, 0 < n →
      |f d - f 2 / Real.log 2 * Real.log d| ≤ f 2 / n := by
    intro n hn
    have hdn : 0 < d ^ n := pow_pos hd n
    set k := Nat.log 2 (d ^ n) with hk
    have hlo : 2 ^ k ≤ d ^ n := Nat.pow_log_le_self 2 (ne_of_gt hdn)
    have hhi : d ^ n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have e1 : (k : ℝ) * f 2 ≤ n * f d := by
      have := hmono _ _ (pow_pos (by norm_num) k) hlo
      rwa [hpow 2 (by norm_num) k, hpow d hd n] at this
    have e2 : (n : ℝ) * f d ≤ (k + 1) * f 2 := by
      have := hmono _ _ hdn hhi.le
      rw [hpow 2 (by norm_num) (k + 1), hpow d hd n] at this
      push_cast at this
      exact this
    have l1 : (k : ℝ) * Real.log 2 ≤ n * Real.log d := by
      have : ((2 ^ k : ℕ) : ℝ) ≤ ((d ^ n : ℕ) : ℝ) := by exact_mod_cast hlo
      have := Real.log_le_log (by positivity) this
      push_cast at this
      rwa [Real.log_pow, Real.log_pow] at this
    have l2 : (n : ℝ) * Real.log d ≤ (k + 1) * Real.log 2 := by
      have : ((d ^ n : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hhi.le
      have := Real.log_le_log (by exact_mod_cast hdn) this
      push_cast at this
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      exact this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hw : 0 ≤ f 2 / Real.log 2 := div_nonneg hf2 hlog2.le
    have m1 : f 2 / Real.log 2 * ((k : ℝ) * Real.log 2) = k * f 2 := by field_simp
    have m2 : f 2 / Real.log 2 * (((k : ℝ) + 1) * Real.log 2) = (k + 1) * f 2 := by field_simp
    have u1 := mul_le_mul_of_nonneg_left l1 hw
    have u2 := mul_le_mul_of_nonneg_left l2 hw
    rw [m1] at u1
    rw [m2] at u2
    rw [abs_le]
    have t1 : (n : ℝ) * (f d - f 2 / Real.log 2 * Real.log d) ≤ f 2 := by nlinarith
    have t2 : -(f 2) ≤ (n : ℝ) * (f d - f 2 / Real.log 2 * Real.log d) := by nlinarith
    constructor
    · rw [neg_le, le_div_iff₀ hn']; nlinarith
    · rw [le_div_iff₀ hn']; nlinarith
  -- the difference is below f 2 / n for every n, hence zero
  by_contra hne
  have hpos : 0 < |f d - f 2 / Real.log 2 * Real.log d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f 2 / |f d - f 2 / Real.log 2 * Real.log d|)
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have : (0 : ℝ) ≤ f 2 / |f d - f 2 / Real.log 2 * Real.log d| := div_nonneg hf2 hpos.le
    simp at hn
    linarith
  have h := key n hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn'] at h
  nlinarith

/-- The aggregation of block sums at width `w`. -/
noncomputable def soft {ι : Type*} [Fintype ι] (w : ℝ) (a : ι → ℝ) : ℝ :=
  w * Real.log (∑ j, Real.exp (a j / w))

theorem soft_ge_max {ι : Type*} [Fintype ι] (w : ℝ) (hw : 0 < w) (a : ι → ℝ) (i : ι) :
    a i ≤ soft w a := by
  have h1 : Real.exp (a i / w) ≤ ∑ j, Real.exp (a j / w) :=
    Finset.single_le_sum (f := fun j => Real.exp (a j / w)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_div_cancel₀ _ (ne_of_gt hw)] at this
  exact this

theorem soft_le_max_add {ι : Type*} [Fintype ι] [Nonempty ι] (w : ℝ) (hw : 0 < w) (a : ι → ℝ)
    (M : ℝ) (hM : ∀ j, a j ≤ M) : soft w a ≤ M + w * Real.log (Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ j, Real.exp (a j / w) ≤ Fintype.card ι * Real.exp (M / w) := by
    calc ∑ j, Real.exp (a j / w) ≤ ∑ _j : ι, Real.exp (M / w) :=
          Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hM j) hw.le)
      _ = Fintype.card ι * Real.exp (M / w) := by simp
  have hpos : 0 < ∑ j, Real.exp (a j / w) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_mul (ne_of_gt hcard) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h2
  have := mul_le_mul_of_nonneg_left h2 hw.le
  unfold soft
  have e : w * (Real.log (Fintype.card ι) + M / w) = M + w * Real.log (Fintype.card ι) := by
    field_simp
    ring
  linarith

theorem soft_scale {ι : Type*} [Fintype ι] (w l : ℝ) (hl : l ≠ 0) (a : ι → ℝ) :
    l * soft (w / l) a = soft w (fun j => l * a j) := by
  unfold soft
  have : ∀ j, a j / (w / l) = l * a j / w := by
    intro j
    by_cases hw : w = 0
    · subst hw; simp
    · field_simp
  simp_rw [this]
  by_cases hw : w = 0
  · subst hw; simp
  · field_simp

theorem soft_variational {ι : Type*} [Fintype ι] (w : ℝ) (hw : 0 < w) (a t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1) :
    ∑ i, t i * a i + w * ∑ i, Real.negMulLog (t i) ≤ soft w a := by
  classical
  -- weighted inequality of the means with z i = exp (a i / w) / t i where t i > 0
  let z : ι → ℝ := fun i => if t i = 0 then 1 else Real.exp (a i / w) / t i
  have hz : ∀ i, 0 < z i := by
    intro i
    by_cases h : t i = 0
    · simp [z, h]
    · have : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm h)
      simp only [z, h, ite_false]
      positivity
  have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ t z (fun i _ => ht i) hsum
    (fun i _ => (hz i).le)
  have hprodpos : 0 < ∏ i, z i ^ t i := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hz i) _
  have h1 := Real.log_le_log hprodpos hmean
  rw [Real.log_prod (fun i _ => ne_of_gt (Real.rpow_pos_of_pos (hz i) _))] at h1
  have h2 : ∑ i, Real.log (z i ^ t i) = ∑ i, (t i * a i / w + Real.negMulLog (t i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (hz i)]
    by_cases h : t i = 0
    · simp [h, Real.negMulLog]
    · have hti : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm h)
      simp only [z, h, ite_false]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) h, Real.log_exp, Real.negMulLog]
      ring
  have h3 : ∑ i, t i * z i ≤ ∑ i, Real.exp (a i / w) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : t i = 0
    · simp [h, (Real.exp_pos _).le]
    · simp only [z, h, ite_false]
      rw [mul_div_cancel₀ _ h]
  have hpos : 0 < ∑ i, t i * z i := by
    have hne : ∃ i, t i ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hsum
    obtain ⟨i, hi⟩ := hne
    have hti : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm hi)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (ht j) (hz j).le)
      ⟨i, Finset.mem_univ i, mul_pos hti (hz i)⟩
  have h4 := Real.log_le_log hpos h3
  have h5 : ∑ i, (t i * a i / w + Real.negMulLog (t i)) ≤ Real.log (∑ i, Real.exp (a i / w)) := by
    rw [← h2]
    exact h1.trans h4
  have h6 := mul_le_mul_of_nonneg_left h5 hw.le
  unfold soft
  have e : w * ∑ i, (t i * a i / w + Real.negMulLog (t i))
      = ∑ i, t i * a i + w * ∑ i, Real.negMulLog (t i) := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  linarith

theorem soft_variational_eq {ι : Type*} [Fintype ι] [Nonempty ι] (w : ℝ) (hw : 0 < w) (a : ι → ℝ) :
    let Z := ∑ j, Real.exp (a j / w)
    ∑ i, (Real.exp (a i / w) / Z) * a i + w * ∑ i, Real.negMulLog (Real.exp (a i / w) / Z)
      = soft w a := by
  intro Z
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog : ∀ i, Real.negMulLog (Real.exp (a i / w) / Z)
      = -(Real.exp (a i / w) / Z) * (a i / w - Real.log Z) := by
    intro i
    rw [Real.negMulLog, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
  simp_rw [hlog]
  have hq : ∑ i, Real.exp (a i / w) / Z = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  unfold soft
  have e : ∀ i, Real.exp (a i / w) / Z * a i
      + w * (-(Real.exp (a i / w) / Z) * (a i / w - Real.log Z))
      = (Real.exp (a i / w) / Z) * (w * Real.log Z) := by
    intro i
    field_simp
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [e]
  rw [← Finset.sum_mul, hq, one_mul]

end ArithmeticTensor
