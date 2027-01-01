import Mathlib

/-!
# Cycles and recurrence

The topical paper on arithmetic tensor geometry, chapter 10.

* `reading_iterate_of_descent` — a reading that descends (`O ∘ Φ = Φ' ∘ O`) carries iterates to iterates.
* `return_repeats_of_descent` — for such a reading one return of the reading gives the whole later
  sequence again.
* `state_return_of_injective` — a reading injective on the points concerned turns a return of the
  reading into a return of the state.
* `monotone_cycle_constant` — a quantity that does not decrease in a step is constant on a closed orbit.
* `no_cycle_of_strict_increase` — a quantity that increases strictly in every step admits no closed orbit.
* `scale_period_constant` — a non-decreasing function of the positive scale that repeats under a
  dilation by `q > 1` is constant.
* `scale_period_zero` — if moreover it is non-negative and at most `h` times the scale, it is zero.
* `commutator_trivial_iff` — the transport round a rectangle with inverse return paths is the identity
  exactly when the two transports commute.
* `two_component_turn` — in the two-component representation `diag (e^{-iθ/2}, e^{iθ/2})` one turn is
  minus the identity and two turns are the identity.
* `internal_flows_cancel` — the internal contributions to the rate of the total energy cancel.
* `path_asymmetry_nonneg` — `(p - q) log (p / q) ≥ 0` for positive `p`, `q`, zero only at `p = q`.
* `hysteresis_area` — the integral of `Y cos (t - φ)` against `d (X cos t)` over one period is
  `-π X Y sin φ`.
* `common_period_iff_rational` — two non-zero frequencies have a common positive period exactly when
  their ratio is rational.
* `two_reservoir_example` — the numbers of the example of the entropy exported in one cycle.
-/

namespace ArithmeticTensor

open Real

section Recurrence

variable {X Y : Type*}

theorem reading_iterate_of_descent (Φ : X → X) (Φ' : Y → Y) (O : X → Y)
    (h : ∀ x, O (Φ x) = Φ' (O x)) (j : ℕ) (x : X) : O (Φ^[j] x) = Φ'^[j] (O x) := by
  induction j generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, h, ← Function.iterate_succ_apply]

theorem return_repeats_of_descent (Φ : X → X) (Φ' : Y → Y) (O : X → Y)
    (h : ∀ x, O (Φ x) = Φ' (O x)) (N : ℕ) (x : X) (hret : O (Φ^[N] x) = O x) (j : ℕ) :
    O (Φ^[j] (Φ^[N] x)) = O (Φ^[j] x) := by
  rw [reading_iterate_of_descent Φ Φ' O h j (Φ^[N] x), hret, ← reading_iterate_of_descent Φ Φ' O h j x]

theorem state_return_of_injective (Φ : X → X) (O : X → Y) (N : ℕ) (x : X)
    (hinj : ∀ y, O y = O x → y = x) (hret : O (Φ^[N] x) = O x) : Φ^[N] x = x :=
  hinj _ hret

theorem monotone_cycle_constant (Φ : X → X) (V : X → ℝ) (hV : ∀ x, V x ≤ V (Φ x)) (N : ℕ) (x : X)
    (hret : Φ^[N] x = x) (j : ℕ) (hj : j ≤ N) : V (Φ^[j] x) = V x := by
  have mono : ∀ a b : ℕ, a ≤ b → V (Φ^[a] x) ≤ V (Φ^[b] x) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_refl _
    | succ k _ ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ_apply']
      exact hV _
  have h1 := mono 0 j (Nat.zero_le j)
  have h2 := mono j N hj
  rw [hret] at h2
  simp only [Function.iterate_zero, id] at h1
  exact le_antisymm h2 h1

theorem no_cycle_of_strict_increase (Φ : X → X) (V : X → ℝ) (hV : ∀ x, V x < V (Φ x)) (N : ℕ)
    (hN : 0 < N) (x : X) : Φ^[N] x ≠ x := by
  intro hret
  have h := monotone_cycle_constant Φ V (fun y => (hV y).le) N x hret 1 hN
  simp only [Function.iterate_one] at h
  exact absurd h (ne_of_gt (hV x))

end Recurrence

section Scale

theorem scale_period_constant (L : ℝ → ℝ) (q : ℝ) (hq : 1 < q)
    (hmono : ∀ a b, 0 < a → a ≤ b → L a ≤ L b) (hper : ∀ l, 0 < l → L (q * l) = L l)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : L a = L b := by
  have hq0 : 0 < q := lt_trans one_pos hq
  have hpow : ∀ n : ℕ, ∀ l, 0 < l → L (q ^ n * l) = L l := by
    intro n
    induction n with
    | zero => intro l _; simp
    | succ k ih =>
      intro l hl
      rw [pow_succ', mul_assoc, hper _ (mul_pos (pow_pos hq0 k) hl), ih l hl]
  have le_of : ∀ c d, 0 < c → 0 < d → L c ≤ L d := by
    intro c d hc hd
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / d) hq
    have h1 : c ≤ q ^ n * d := by
      rw [div_lt_iff₀ hd] at hn
      exact hn.le
    calc L c ≤ L (q ^ n * d) := hmono _ _ hc h1
      _ = L d := hpow n d hd
  exact le_antisymm (le_of a b ha hb) (le_of b a hb ha)

theorem scale_period_zero (L : ℝ → ℝ) (q h : ℝ) (hq : 1 < q)
    (hmono : ∀ a b, 0 < a → a ≤ b → L a ≤ L b) (hper : ∀ l, 0 < l → L (q * l) = L l)
    (hnn : ∀ l, 0 < l → 0 ≤ L l) (hbound : ∀ l, 0 < l → L l ≤ l * h) (a : ℝ) (ha : 0 < a) :
    L a = 0 := by
  refine le_antisymm ?_ (hnn a ha)
  by_contra hpos
  rw [not_le] at hpos
  have hh : 0 < h := by
    by_contra hh
    rw [not_lt] at hh
    have := hbound a ha
    nlinarith
  have hc : 0 < L a / h := div_pos hpos hh
  have hlt : L a / h / 2 < L a / h := by linarith
  have h1 := scale_period_constant L q hq hmono hper a (L a / h / 2) ha (by linarith)
  have h2 := hbound (L a / h / 2) (by linarith)
  rw [← h1] at h2
  have h3 : L a / h / 2 * h = L a / 2 := by field_simp
  linarith

end Scale

section Transport

theorem commutator_trivial_iff {G : Type*} [Group G] (A B : G) :
    B⁻¹ * A⁻¹ * B * A = 1 ↔ A * B = B * A := by
  constructor
  · intro h
    have : B * A = A * B * (B⁻¹ * A⁻¹ * B * A) := by group
    rw [h, mul_one] at this
    exact this.symm
  · intro h
    have : B⁻¹ * A⁻¹ * B * A = B⁻¹ * A⁻¹ * (B * A) := by group
    rw [this, ← h]
    group

theorem two_component_turn :
    Complex.exp (-(Complex.I * (2 * π) / 2)) = -1 ∧ Complex.exp (Complex.I * (2 * π) / 2) = -1 ∧
      Complex.exp (-(Complex.I * (4 * π) / 2)) = 1 ∧ Complex.exp (Complex.I * (4 * π) / 2) = 1 := by
  have e1 : Complex.I * (2 * (π : ℂ)) / 2 = π * Complex.I := by ring
  have e2 : Complex.I * (4 * (π : ℂ)) / 2 = 2 * π * Complex.I := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · rw [e1, Complex.exp_pi_mul_I]
  · rw [e2, Complex.exp_neg, Complex.exp_two_pi_mul_I]; norm_num
  · rw [e2, Complex.exp_two_pi_mul_I]

end Transport

section Balances

theorem internal_flows_cancel {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    ∑ i, ∑ j, (J j i - J i j) = 0 := by
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  ring

theorem path_asymmetry_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ (p - q) * Real.log (p / q) ∧ ((p - q) * Real.log (p / q) = 0 ↔ p = q) := by
  rcases lt_trichotomy p q with h | h | h
  · have h1 : p / q < 1 := (div_lt_one hq).mpr h
    have h2 : Real.log (p / q) < 0 := Real.log_neg (div_pos hp hq) h1
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h0; nlinarith
    · intro he; linarith
  · subst h
    simp
  · have h1 : 1 < p / q := (one_lt_div hq).mpr h
    have h2 : 0 < Real.log (p / q) := Real.log_pos h1
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h0; nlinarith
    · intro he; linarith

theorem two_reservoir_example : (600 : ℝ) - 400 = 200 ∧ -(600 : ℝ) / 600 + 400 / 300 = 1 / 3 := by
  constructor <;> norm_num

theorem hysteresis_area (X Y φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), Y * Real.cos (t - φ) * (-(X * Real.sin t)) = -(π * X * Y * Real.sin φ) := by
  have h1 : ∀ t : ℝ, Y * Real.cos (t - φ) * (-(X * Real.sin t))
      = (-(X * Y * Real.cos φ)) * (Real.sin t * Real.cos t) + (-(X * Y * Real.sin φ)) * Real.sin t ^ 2 := by
    intro t
    rw [Real.cos_sub]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, integral_sin_sq]
  · simp
    ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem common_period_iff_rational (w1 w2 : ℝ) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) :
    (∃ τ : ℝ, 0 < τ ∧ ∃ n1 n2 : ℤ, w1 * τ = 2 * π * n1 ∧ w2 * τ = 2 * π * n2) ↔
      ∃ r : ℚ, w1 / w2 = r := by
  constructor
  · rintro ⟨τ, hτ, n1, n2, e1, e2⟩
    have hn2 : (n2 : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e2
      rcases mul_eq_zero.mp e2 with h | h
      · exact h2 h
      · exact (ne_of_gt hτ) h
    refine ⟨(n1 : ℚ) / n2, ?_⟩
    have : w1 / w2 = (n1 : ℝ) / n2 := by
      rw [div_eq_div_iff h2 hn2]
      have hpi : (2 * π) ≠ 0 := by positivity
      have hτ0 : τ ≠ 0 := ne_of_gt hτ
      have e3 : w1 * τ * (2 * π * n2) = 2 * π * n1 * (w2 * τ) := by rw [e1, e2]
      have e4 : (w1 * n2 - n1 * w2) * (τ * (2 * π)) = 0 := by linarith
      rcases mul_eq_zero.mp e4 with h | h
      · linarith
      · exact absurd h (mul_ne_zero hτ0 hpi)
    rw [this]
    push_cast
    rfl
  · rintro ⟨r, hr⟩
    have hr0 : (r : ℝ) ≠ 0 := by
      intro h0
      rw [h0] at hr
      exact (div_ne_zero h1 h2) hr
    have hnum : (r.num : ℝ) ≠ 0 := by
      intro h0
      apply hr0
      have : r.num = 0 := by exact_mod_cast h0
      simp [Rat.zero_of_num_zero this]
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hw1 : w1 = w2 * ((r.num : ℝ) / r.den) := by
      have : (r : ℝ) = (r.num : ℝ) / r.den := by
        exact_mod_cast (Rat.num_div_den r).symm
      rw [← this, ← hr]
      field_simp
    -- the period 2 π den / |w2|
    by_cases hw : 0 < w2
    · refine ⟨2 * π * r.den / w2, by positivity, r.num, r.den, ?_, ?_⟩
      · rw [hw1]; field_simp
      · push_cast; field_simp
    · have hw' : w2 < 0 := lt_of_le_of_ne (not_lt.mp hw) h2
      refine ⟨2 * π * r.den / (-w2), by
        apply div_pos (by positivity) (by linarith), -r.num, -(r.den : ℤ), ?_, ?_⟩
      · rw [hw1]; push_cast; field_simp
      · push_cast; field_simp

end Balances

end ArithmeticTensor
