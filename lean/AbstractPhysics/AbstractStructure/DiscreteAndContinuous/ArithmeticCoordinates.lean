import Mathlib
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions

/-!
# Arithmetic coordinates

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

open Finset

/-- The coordinates of a positive rational by prime valuations are additive. -/
theorem valuation_coordinates_add (p : ℕ) [Fact p.Prime] (r t : ℚ) (hr : r ≠ 0) (ht : t ≠ 0) :
    padicValRat p (r * t) = padicValRat p r + padicValRat p t :=
  padicValRat.mul hr ht

/-- And they scale with a power of the ratio. -/
theorem valuation_coordinates_pow (p : ℕ) [Fact p.Prime] (r : ℚ) (k : ℕ) :
    padicValRat p (r ^ k) = k * padicValRat p r :=
  padicValRat.pow r

/-- Reconstruction: a ratio of positive whole numbers is the product of the primes to the differences of
their exponents. -/
theorem ratio_from_valuations (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∏ p ∈ (a * b).primeFactors, (p : ℚ) ^ ((a.factorization p : ℤ) - (b.factorization p : ℤ))
      = (a : ℚ) / b := by
  have hsub_a : a.primeFactors ⊆ (a * b).primeFactors := by
    rw [Nat.primeFactors_mul ha hb]; exact Finset.subset_union_left
  have hsub_b : b.primeFactors ⊆ (a * b).primeFactors := by
    rw [Nat.primeFactors_mul ha hb]; exact Finset.subset_union_right
  have prodnat : ∀ c : ℕ, c ≠ 0 → c.primeFactors ⊆ (a * b).primeFactors →
      ∏ p ∈ (a * b).primeFactors, (p : ℚ) ^ (c.factorization p) = (c : ℚ) := by
    intro c hc hsub
    have h := Nat.prod_factorization_pow_eq_self hc
    have h2 : ∏ p ∈ (a * b).primeFactors, p ^ (c.factorization p) = c := by
      rw [← Finset.prod_subset hsub]
      · simpa [Finsupp.prod, Nat.support_factorization] using h
      · intro p _ hp
        have : c.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
        rw [this, pow_zero]
    have := congrArg (fun x : ℕ => (x : ℚ)) h2
    simpa using this
  have e : ∀ p ∈ (a * b).primeFactors,
      (p : ℚ) ^ ((a.factorization p : ℤ) - (b.factorization p : ℤ))
        = (p : ℚ) ^ (a.factorization p) / (p : ℚ) ^ (b.factorization p) := by
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      exact_mod_cast this.ne'
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  rw [Finset.prod_congr rfl e, Finset.prod_div_distrib, prodnat a ha hsub_a, prodnat b hb hsub_b]

/-- Valuations do not extend continuously: `(2ⁿ + 1) / 2ⁿ` differs from one by `2⁻ⁿ`, and its exponent
of two is `−n`. -/
theorem valuation_not_continuous (n : ℕ) (hn : 0 < n) :
    ((2 ^ n + 1 : ℚ) / 2 ^ n - 1 = 1 / 2 ^ n) ∧ padicValRat 2 ((2 ^ n + 1 : ℚ) / 2 ^ n) = -n := by
  constructor
  · field_simp
    ring
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 : ((2 : ℚ) ^ n + 1) ≠ 0 := by positivity
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    rw [padicValRat.div h1 h2]
    have e1 : padicValRat 2 ((2 : ℚ) ^ n) = n := by
      rw [padicValRat.pow]
      have h22 : padicValRat 2 (2 : ℚ) = 1 := by
        have := padicValRat.self (p := 2) (by norm_num)
        simpa using this
      rw [h22, mul_one]
    have e2 : padicValRat 2 ((2 : ℚ) ^ n + 1) = 0 := by
      have : ((2 : ℚ) ^ n + 1) = ((2 ^ n + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this, padicValRat.of_nat]
      have hodd : ¬ 2 ∣ 2 ^ n + 1 := by
        intro hdvd
        have : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
        have := (Nat.dvd_add_right this).mp hdvd
        omega
      simp [multiplicity_eq_zero_of_not_dvd hodd]
    rw [e1, e2]
    ring

/-- The logarithms of the positive rationals are dense in the line. -/
theorem log_rationals_dense (x ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ |Real.log q - x| < ε := by
  have hc : ContinuousAt Real.log (Real.exp x) := Real.continuousAt_log (Real.exp_pos x).ne'
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  set δ' := min δ (Real.exp x / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Real.exp x - δ' < Real.exp x + δ' by linarith)
  have hqpos : (0 : ℝ) < q := by
    have : δ' ≤ Real.exp x / 2 := min_le_right _ _
    have := Real.exp_pos x
    linarith
  refine ⟨q, by exact_mod_cast hqpos, ?_⟩
  have hd : dist (q : ℝ) (Real.exp x) < δ := by
    rw [Real.dist_eq, abs_lt]
    have : δ' ≤ δ := min_le_left _ _
    constructor <;> linarith
  have := h hd
  rwa [Real.dist_eq, Real.log_exp] at this

/-- A discrete subgroup: the logarithms of the powers of one ratio `q > 1` are separated by `log q`. -/
theorem log_powers_separated (q : ℝ) (hq : 1 < q) (m n : ℤ) (hmn : m ≠ n) :
    Real.log q ≤ |Real.log (q ^ m) - Real.log (q ^ n)| := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  rw [Real.log_zpow, Real.log_zpow, ← sub_mul, abs_mul, abs_of_pos hlog]
  have : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
    have : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using this
  nlinarith

/-- Calibration on a cyclic subgroup: a response additive under composition of ratios takes the value
`n η(r₀)` at the `n`-th power, by composition alone. -/
theorem calibration_on_powers (η : ℝ → ℝ) (hη : ∀ x y : ℝ, 0 < x → 0 < y → η (x * y) = η x + η y)
    (r₀ : ℝ) (h0 : 0 < r₀) (n : ℕ) : η (r₀ ^ n) = n * η r₀ := by
  have h1 : η 1 = 0 := by
    have := hη 1 1 one_pos one_pos
    simp at this
    linarith
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, hη _ _ (pow_pos h0 n) h0, ih]
    push_cast
    ring

/-- An additive function of a real variable that is monotone is a multiple of the variable: the case
of the whole line of the earlier `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.order_preserving_additive_linear` (note J05, statement 5),
which holds on every additive subgroup of the real numbers. -/
theorem additive_monotone_is_linear (f : ℝ →+ ℝ) (hf : Monotone f) (x : ℝ) : f x = f 1 * x := by
  let g : (⊤ : AddSubgroup ℝ) →+ ℝ := f.comp (AddSubgroup.subtype ⊤)
  have hg : Monotone g := fun a b hab => hf hab
  have h := AbstractPhysics.AbstractStructure.DiscreteAndContinuous.order_preserving_additive_linear ⊤ g hg ⟨1, AddSubgroup.mem_top 1⟩ one_pos
    ⟨x, AddSubgroup.mem_top x⟩
  have e1 : g ⟨x, AddSubgroup.mem_top x⟩ = f x := rfl
  have e2 : g ⟨1, AddSubgroup.mem_top 1⟩ = f 1 := rfl
  rw [e1, e2] at h
  simp only [div_one] at h
  rw [h, mul_comm]

/-- The same on the rational branch alone: a monotone additive response of the logarithms of the
positive rationals is already a constant times the logarithm (the earlier theorem on the subgroup of
those logarithms). -/
theorem calibration_on_rationals (Γ : AddSubgroup ℝ) (g : Γ →+ ℝ) (hg : Monotone g) (a : Γ)
    (ha : 0 < (a : ℝ)) (x : Γ) : g x = (g a / a) * x := by
  rw [AbstractPhysics.AbstractStructure.DiscreteAndContinuous.order_preserving_additive_linear Γ g hg a ha x]
  ring

/-- Calibration under the weaker hypothesis: a response of positive ratios that is additive under
composition and monotone is a constant times the logarithm. -/
theorem calibration_monotone (η : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 < x → 0 < y → η (x * y) = η x + η y)
    (hmono : ∀ x y : ℝ, 0 < x → x ≤ y → η x ≤ η y) (r : ℝ) (hr : 0 < r) :
    η r = η (Real.exp 1) * Real.log r := by
  let f : ℝ →+ ℝ :=
    { toFun := fun x => η (Real.exp x)
      map_zero' := by
        have := hadd 1 1 one_pos one_pos
        simp only [mul_one] at this
        simp only [Real.exp_zero]
        linarith
      map_add' := fun x y => by
        simp only [Real.exp_add]
        exact hadd _ _ (Real.exp_pos x) (Real.exp_pos y) }
  have hfm : Monotone f := fun x y hxy =>
    hmono _ _ (Real.exp_pos x) (Real.exp_le_exp.mpr hxy)
  have h := additive_monotone_is_linear f hfm (Real.log r)
  have e : f (Real.log r) = η r := by
    show η (Real.exp (Real.log r)) = η r
    rw [Real.exp_log hr]
  rw [← e, h]
  rfl

/-- The exponents scale with every whole power of the ratio, negative ones included. -/
theorem valuation_coordinates_zpow (p : ℕ) [Fact p.Prime] (r : ℚ) (k : ℤ) :
    padicValRat p (r ^ k) = k * padicValRat p r :=
  padicValRat.zpow r

/-- Calibration on a cyclic subgroup, negative powers included. -/
theorem calibration_on_zpowers (η : ℝ → ℝ) (hη : ∀ x y : ℝ, 0 < x → 0 < y → η (x * y) = η x + η y)
    (r₀ : ℝ) (h0 : 0 < r₀) (n : ℤ) : η (r₀ ^ n) = n * η r₀ := by
  have h1 : η 1 = 0 := by
    have := hη 1 1 one_pos one_pos
    simp at this
    linarith
  cases n with
  | ofNat m =>
    have := calibration_on_powers η hη r₀ h0 m
    simpa using this
  | negSucc m =>
    have hp := calibration_on_powers η hη r₀ h0 (m + 1)
    have hpos : 0 < r₀ ^ (m + 1) := pow_pos h0 _
    have hinv : η ((r₀ ^ (m + 1))⁻¹) = -η (r₀ ^ (m + 1)) := by
      have := hη (r₀ ^ (m + 1)) ((r₀ ^ (m + 1))⁻¹) hpos (inv_pos.mpr hpos)
      rw [mul_inv_cancel₀ hpos.ne', h1] at this
      linarith
    rw [zpow_negSucc, hinv, hp]
    push_cast
    ring

/-- An additive function of a real variable that is continuous at one point is a multiple of the
variable. -/
theorem additive_continuous_at_point_is_linear (f : ℝ →+ ℝ) (x₀ : ℝ) (hf : ContinuousAt f x₀) (x : ℝ) :
    f x = f 1 * x := by
  have h0 : ContinuousAt f 0 := by
    have hshift : ContinuousAt (fun y : ℝ => f (y + x₀) - f x₀) 0 := by
      have h1 : ContinuousAt (fun y : ℝ => y + x₀) 0 := (continuous_id.add continuous_const).continuousAt
      have h2 : ContinuousAt f ((fun y : ℝ => y + x₀) 0) := by simpa using hf
      exact (ContinuousAt.comp (g := f) (f := fun y : ℝ => y + x₀) h2 h1).sub continuousAt_const
    have e : (fun y : ℝ => f (y + x₀) - f x₀) = f := by
      funext y
      rw [map_add]
      ring
    rwa [e] at hshift
  have hc : Continuous f := continuous_of_continuousAt_zero f h0
  have h := map_real_smul f hc x 1
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  ring

/-- The map of the exponents to the logarithmic line: for finitely supported families of integers on a
set of primes, `D n = Σ n_p log p` adds, and vanishes only on the family nought. -/
theorem coordinate_map_additive (s : Finset ℕ) (n m : ℕ → ℤ) :
    ∑ p ∈ s, ((n p + m p : ℤ) : ℝ) * Real.log p = ∑ p ∈ s, (n p : ℝ) * Real.log p + ∑ p ∈ s, (m p : ℝ) * Real.log p := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

theorem coordinate_map_injective (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ → ℤ)
    (h : ∑ p ∈ s, (n p : ℝ) * Real.log p = 0) : ∀ q ∈ s, n q = 0 := by
  classical
  -- the rational with these exponents
  set r : ℚ := ∏ p ∈ s, (p : ℚ) ^ (n p) with hr
  have hrpos : 0 < r := by
    apply Finset.prod_pos
    intro p hp
    have : (0 : ℚ) < p := by exact_mod_cast (hs p hp).pos
    exact zpow_pos this _
  have hlog : Real.log (r : ℝ) = ∑ p ∈ s, (n p : ℝ) * Real.log p := by
    rw [hr]
    push_cast
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Real.log_zpow]
    · intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
      exact (zpow_pos this _).ne'
  have hr1 : r = 1 := by
    have hpos : (0 : ℝ) < r := by exact_mod_cast hrpos
    have : (r : ℝ) = 1 := by
      have := Real.exp_log hpos
      rw [hlog, h, Real.exp_zero] at this
      exact this.symm
    exact_mod_cast this
  intro q hq
  have : Fact q.Prime := ⟨hs q hq⟩
  have hval : padicValRat q r = n q := by
    rw [hr]
    have key : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
        padicValRat q (∏ p ∈ t, (p : ℚ) ^ (n p)) = ∑ p ∈ t, if p = q then n p else 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro ht
        have hap : a.Prime := ht a (Finset.mem_insert_self a t)
        have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha0 : ((a : ℚ) ^ (n a)) ≠ 0 := by
          have : (0 : ℚ) < a := by exact_mod_cast hap.pos
          exact (zpow_pos this _).ne'
        have ht0 : (∏ p ∈ t, (p : ℚ) ^ (n p)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro p hp
          have : (0 : ℚ) < p := by exact_mod_cast (ht' p hp).pos
          exact (zpow_pos this _).ne'
        rw [padicValRat.mul ha0 ht0, ih ht', padicValRat.zpow]
        congr 1
        by_cases haq : a = q
        · subst haq
          simp [padicValRat.self hap.one_lt]
        · have : padicValRat q (a : ℚ) = 0 := by
            rw [padicValRat.of_nat]
            have hnd : ¬ q ∣ a := fun hd =>
              haq ((Nat.prime_dvd_prime_iff_eq (hs q hq) hap).mp hd).symm
            simp [multiplicity_eq_zero_of_not_dvd hnd]
          simp [this, haq]
    rw [key s hs, Finset.sum_ite_eq' s q]
    simp [hq]
  rw [hr1] at hval
  simpa using hval.symm

/-- Calibration for a decreasing response: the constant is then not positive. -/
theorem calibration_antitone (η : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 < x → 0 < y → η (x * y) = η x + η y)
    (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → η y ≤ η x) (r : ℝ) (hr : 0 < r) :
    η r = η (Real.exp 1) * Real.log r := by
  have h := calibration_monotone (fun x => -η x)
    (fun x y hx hy => by rw [hadd x y hx hy]; ring)
    (fun x y hx hxy => by linarith [hanti x y hx hxy]) r hr
  linarith

/-- The sequence `(2^n + 1) / 2^n` comes within any distance of one (only this limit is stated; with
`valuation_not_continuous`, where its exponent of two is `−n`, it shows that the exponent is not
continuous at one). -/
theorem valuation_sequence_tends (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |((2 : ℝ) ^ n + 1) / 2 ^ n - 1| < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn => ?_⟩
  have e : ((2 : ℝ) ^ n + 1) / 2 ^ n - 1 = (1 / 2) ^ n := by
    rw [one_div, inv_pow]
    field_simp
    ring
  rw [e, abs_of_pos (by positivity)]
  calc ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < ε := hN

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
