import Mathlib

/-!
# Junctions, hidden parts of a cycle, the unit of charge from conversions, sources

The topical paper on arithmetic tensor geometry, chapters 10, 11 and 12.

* `line_divisible`, `certified_label` — a visible line of a response that does not change under the
  phases of a state is a multiple of the common label; two verified lines can fix the label.
* `separate_scales`, `hidden_part_bound` — the losses that a hidden part must take up in repeated
  cycles, with a scale of its own at every prime.
* `equal_phases_equal_charges`, `loop_product_one`, `unit_iff_bounded_denominators`,
  `unit_of_finite_network`, `halving_chain_no_unit` — a unit of charge from conversions.
* `drives_from_work`, `residual_rate_zero` — the equations with sources from the work.
-/

namespace ArithmeticTensor.FurtherDerivations

open MeasureTheory

/-! ## Junctions -/

/-- If a response does not change when its phase is turned by one `g`-th of a turn, every line that it
contains has an index divisible by `g`. No line need be complete or strong. -/
theorem line_divisible {F : AddCircle (1 : ℝ) → ℂ} {g : ℕ} (hg : 0 < g)
    (h : ∀ t, F (t + ((1 / g : ℝ) : AddCircle (1 : ℝ))) = F t) {m : ℤ}
    (hm : fourierCoeff F m ≠ 0) : (g : ℤ) ∣ m := by
  set a : AddCircle (1 : ℝ) := ((1 / g : ℝ) : AddCircle (1 : ℝ)) with ha
  have h1 : fourierCoeff F m = fourier (-m) a * fourierCoeff F m := by
    unfold fourierCoeff
    conv_lhs => rw [← integral_add_right_eq_self _ a]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [h, smul_eq_mul, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    ring
  have h2 : fourier (-m) a = 1 := mul_right_cancel₀ hm (by rw [one_mul]; exact h1.symm)
  rw [ha, fourier_coe_apply, Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : (-m : ℂ) = n * g := by
    have h4 : (2 * Real.pi * Complex.I : ℂ) * (-m) = (2 * Real.pi * Complex.I) * (n * g) := by
      push_cast at hn; field_simp at hn; linear_combination (2 * Real.pi * Complex.I : ℂ) * hn
    exact mul_left_cancel₀ hp h4
  have h5 : -m = n * g := by exact_mod_cast h3
  exact ⟨-n, by linarith⟩

/-- An even label that divides two verified indices divides their greatest common divisor; with the
indices six and ten, or four and six, it is two. -/
theorem certified_label {g : ℕ} (h2 : 2 ∣ g) {a b : ℕ} (ha : g ∣ a) (hb : g ∣ b)
    (hab : Nat.gcd a b = 2) : g = 2 :=
  Nat.dvd_antisymm (hab ▸ Nat.dvd_gcd ha hb) h2

/-! ## The hidden part of a repeated cycle -/

/-- A loss with a non-increasing ratio to the scale and with a bound for the sum at a common scale has
the same bound when every prime has a scale of its own. -/
theorem separate_scales {ι : Type*} (s : Finset ι) (L : ι → ℝ → ℝ) (b : ℝ) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 < l i)
    (hmono : ∀ i ∈ s, ∀ x y, 0 < x → x ≤ y → L i y / y ≤ L i x / x)
    (hsum : ∀ x, 0 < x → ∑ i ∈ s, L i x ≤ x * b) (hb : 0 ≤ b) : ∑ i ∈ s, L i (l i) / l i ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hb
  · obtain ⟨j, hj, hmin⟩ := s.exists_min_image l hs
    calc ∑ i ∈ s, L i (l i) / l i ≤ ∑ i ∈ s, L i (l j) / l j :=
          Finset.sum_le_sum fun i hi => hmono i hi _ _ (hl j hj) (hmin i hi)
      _ = (∑ i ∈ s, L i (l j)) / l j := by rw [Finset.sum_div]
      _ ≤ b := by rw [div_le_iff₀ (hl j hj)]; linarith [hsum _ (hl j hj)]

/-- If `n` cycles with the records `A` and `B` differ by the initial and the final hidden parts `U` and
`V`, the losses that the records do not balance are bounded by the budgets of the hidden parts. -/
theorem hidden_part_bound {ι : Type*} (s : Finset ι) (LA LB LU LV l : ι → ℝ) (n a b : ℝ)
    (hl : ∀ i ∈ s, 0 < l i) (h : ∀ i ∈ s, LU i + n * LA i = LV i + n * LB i)
    (hn : 0 ≤ n) (hU : ∀ i ∈ s, 0 ≤ LU i) (hV : ∀ i ∈ s, 0 ≤ LV i)
    (ha : ∑ i ∈ s, LU i / l i ≤ a) (hb : ∑ i ∈ s, LV i / l i ≤ b) :
    n * ∑ i ∈ s, max (LA i - LB i) 0 / l i ≤ b ∧ n * ∑ i ∈ s, max (LB i - LA i) 0 / l i ≤ a := by
  constructor
  · refine le_trans ?_ hb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hl i hi).le
    rcases le_total (LA i - LB i) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]; exact hV i hi
    · rw [max_eq_left h0]; nlinarith [h i hi, hU i hi]
  · refine le_trans ?_ ha
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hl i hi).le
    rcases le_total (LB i - LA i) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]; exact hU i hi
    · rw [max_eq_left h0]; nlinarith [h i hi, hV i hi]

/-! ## The unit of charge from conversions -/

/-- Two amounts of matter that are turned alike by every value of one real control have equal
charges. -/
theorem equal_phases_equal_charges {x y : ℝ}
    (h : ∀ s : ℝ, Complex.exp (2 * Real.pi * Complex.I * (s * x : ℝ))
      = Complex.exp (2 * Real.pi * Complex.I * (s * y : ℝ))) : x = y := by
  by_contra hne
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h1 := h (1 / (2 * (x - y)))
  have h2 : Complex.exp (2 * Real.pi * Complex.I * ((1 / (2 * (x - y)) * x : ℝ))
      - 2 * Real.pi * Complex.I * ((1 / (2 * (x - y)) * y : ℝ))) = 1 := by
    rw [Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have h3 : (2 * Real.pi * Complex.I * ((1 / (2 * (x - y)) * x : ℝ))
      - 2 * Real.pi * Complex.I * ((1 / (2 * (x - y)) * y : ℝ)) : ℂ) = Real.pi * Complex.I := by
    have h4 : (1 / (2 * (x - y)) * x : ℝ) - (1 / (2 * (x - y)) * y : ℝ) = 1 / 2 := by
      field_simp
    have h5 : ((1 / (2 * (x - y)) * x : ℝ) : ℂ) - ((1 / (2 * (x - y)) * y : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_sub, h4]; norm_num
    linear_combination (2 * Real.pi * Complex.I) * h5
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- Round a closed chain of conversions the product of the ratios is one. -/
theorem loop_product_one (N : ℕ) (q ρ : ℕ → ℝ) (h : ∀ j < N, q (j + 1) = ρ j * q j)
    (hc : q N = q 0) (h0 : q 0 ≠ 0) : ∏ j ∈ Finset.range N, ρ j = 1 := by
  have key : ∀ k ≤ N, q k = (∏ j ∈ Finset.range k, ρ j) * q 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [h k (by omega), ih (by omega), Finset.prod_range_succ]; ring
  have := key N le_rfl
  rw [hc] at this
  exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact this)).symm

/-- Charges that are rational multiples `r i` of one charge `q0` have a common unit exactly when the
denominators of the `r i` are bounded by one common multiple. -/
theorem unit_iff_bounded_denominators {ι : Type*} (r : ι → ℚ) (i0 : ι) (h0 : r i0 = 1) {q0 : ℝ}
    (hq : q0 ≠ 0) :
    (∃ u : ℝ, u ≠ 0 ∧ ∀ i, ∃ n : ℤ, (r i : ℝ) * q0 = n * u) ↔
      ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ n : ℤ, r i * D = n := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨k, hk⟩ := h i0
    rw [h0, Rat.cast_one, one_mul] at hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hq (by simpa using hk)
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, fun i => ?_⟩
    obtain ⟨n, hn⟩ := h i
    have h1 : (r i : ℝ) * k = n := by
      rw [hk] at hn; exact mul_right_cancel₀ hu (by rw [← hn]; ring)
    have h2 : r i * k = n := by exact_mod_cast h1
    rcases Int.natAbs_eq k with e | e
    · have e' : ((k.natAbs : ℕ) : ℚ) = k :=
        (Int.cast_natCast (R := ℚ) k.natAbs).symm.trans (congrArg (fun z : ℤ => (z : ℚ)) e.symm)
      exact ⟨n, by rw [e', h2]⟩
    · refine ⟨-n, ?_⟩
      have e1 : ((k.natAbs : ℕ) : ℤ) = -k := by omega
      have e' : ((k.natAbs : ℕ) : ℚ) = ((-k : ℤ) : ℚ) :=
        (Int.cast_natCast (R := ℚ) k.natAbs).symm.trans (congrArg (fun z : ℤ => (z : ℚ)) e1)
      rw [e']; push_cast; rw [← h2]; ring
  · rintro ⟨D, hD, h⟩
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    refine ⟨q0 / D, div_ne_zero hq hD', fun i => ?_⟩
    obtain ⟨n, hn⟩ := h i
    refine ⟨n, ?_⟩
    have h1 : (r i : ℝ) * D = n := by exact_mod_cast hn
    rw [← h1]; field_simp

/-- For finitely many kinds of matter there is such a common multiple. -/
theorem unit_of_finite_network {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ n : ℤ, r i * D = n := by
  classical
  refine ⟨∏ i, (r i).den, Finset.prod_pos fun i _ => (r i).den_pos, fun i => ?_⟩
  refine ⟨(r i).num * ∏ j ∈ Finset.univ.erase i, ((r j).den : ℤ), ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (r j).den) (Finset.mem_univ i)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- A chain in which each charge is half the one before has exact conversions at every step and no
common unit. -/
theorem halving_chain_no_unit : ¬ ∃ D : ℕ, 0 < D ∧ ∀ i : ℕ, ∃ n : ℤ, (1 / 2 ^ i : ℚ) * D = n := by
  rintro ⟨D, hD, h⟩
  obtain ⟨n, hn⟩ := h D
  have hp : (0 : ℚ) < 2 ^ D := by positivity
  have h1 : (D : ℚ) = n * 2 ^ D := by field_simp at hn; linarith
  have h2 : (D : ℤ) = n * 2 ^ D := by exact_mod_cast h1
  have h3 : (D : ℤ) < 2 ^ D := by exact_mod_cast D.lt_two_pow_self
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hn0 : 0 < n := by
    by_contra hc; push_neg at hc
    nlinarith [show (0 : ℤ) < 2 ^ D by positivity]
  nlinarith

/-! ## Sources from the work -/

/-- Source drives that do not depend on the fields and change the rate of the energy by minus the work
`E · C`, for all values of the fields, are determined. -/
theorem drives_from_work {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ε κ : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (F G C : V)
    (h : ∀ E B : V, ε * inner ℝ E F + κ⁻¹ * inner ℝ B G = -inner ℝ E C) :
    F = -(ε⁻¹ • C) ∧ G = 0 := by
  constructor
  · have h1 : ∀ E : V, inner ℝ E (ε • F + C) = 0 := by
      intro E
      have := h E 0
      rw [inner_zero_left, mul_zero, add_zero] at this
      rw [inner_add_right, inner_smul_right, this]; ring
    have h2 := inner_self_eq_zero.mp (h1 (ε • F + C))
    have h3 : ε • F = -C := eq_neg_of_add_eq_zero_left h2
    rw [← smul_neg, ← h3, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  · have := h 0 G
    rw [inner_zero_left, inner_zero_left, mul_zero, zero_add, neg_zero] at this
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (inv_pos.mpr hκ).ne')

/-- With continuity the rate of `ε div E - ρ` is zero; `dv` and `cl` are linear with `dv ∘ cl = 0`. -/
theorem residual_rate_zero {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S] [Module ℝ S]
    (dv : V →ₗ[ℝ] S) (cl : V →ₗ[ℝ] V) (h0 : ∀ v, dv (cl v) = 0) {ε c : ℝ} (hε : ε ≠ 0) (B C Et : V)
    (ρt : S) (hE : Et = c ^ 2 • cl B - ε⁻¹ • C) (hc : ρt + dv C = 0) : ε • dv Et - ρt = 0 := by
  rw [hE, map_sub, map_smul, map_smul, h0, smul_zero, zero_sub, smul_neg, smul_smul,
    mul_inv_cancel₀ hε, one_smul, ← neg_add', add_comm, hc, neg_zero]

end ArithmeticTensor.FurtherDerivations
