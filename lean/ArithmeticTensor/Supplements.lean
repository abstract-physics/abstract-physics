import ArithmeticTensor.Transfer
import ArithmeticTensor.LevelCurve

/-!
# Further formal statements for the topical paper on arithmetic tensor geometry

Further statements of chapters 3, 5, 6, 9 and 10 of the topical paper on arithmetic tensor geometry.

* `detector_of_total` — a detector that reads a total: exchange and identity agree on it, a detector
  of one channel tells them apart, and after an attenuation of one channel the totals differ.
* `bipartite_cycle_boundary`, `bipartite_cycle_cancels` — the cycle of the bipartite graph on two
  pairs has boundary zero, and it cancels in a reading in which the two actions have equal outcomes.
* `density_matrix_phase` — a common phase leaves the density matrix of a vector unchanged.
* `interference_probability` — the probability of recombination of two paths of which one has
  acquired a phase.
* `ring_stationary`, `ring_current`, `ring_relative_entropy` — the uniform law on a ring of three
  states is stationary, with the current `(p - q) / 3` on an edge; the relative entropy of a step
  against its reverse is `(p - q) log (p / q)`.
* `vector_full_turn` — the first component of the vector returns after a full turn.
* `level_at_D_neg` — at `u = D` the level function is negative strictly between the two ends.
* `near_returns`, `near_common_returns` — among the first `n` multiples of a real number one is within
  `1 / (n + 1)` of an integer; two frequencies have a time that is a period of one and as near to a
  period of the other as wished.
* `occupation_least_period`, `vector_least_period`, `entropy_least_period` — the periods of the
  two-channel model are the least ones.
* `level_pos_far`, `level_root_exists`, `level_root_existsUnique` — the level function has exactly one
  root `u ≥ D` for each `v`.
* `identity_kronecker` — the Kronecker product of two identity matrices is the identity.
* `denominator_size` — all quotients by `b` have absolute value at most one exactly when the absolute
  value of `b` is at least the largest of the numerators.
* `exists_margin` — a negative weighted sum stays negative after a small positive amount is added to
  every term.
-/

namespace ArithmeticTensor

open Real

theorem detector_of_total :
    let O : ℝ × ℝ → ℝ := fun e => e.1 + e.2
    let swap : ℝ × ℝ → ℝ × ℝ := fun e => (e.2, e.1)
    let damp : ℝ × ℝ → ℝ × ℝ := fun e => (e.1 / 2, e.2)
    (∀ e, O (swap e) = O e) ∧ swap ≠ id ∧ (swap (1, 0)).1 ≠ ((1 : ℝ), (0 : ℝ)).1 ∧
      O (damp (swap (1, 0))) ≠ O (damp (1, 0)) := by
  refine ⟨fun e => by simp [add_comm], ?_, by norm_num, by norm_num⟩
  intro h
  have := congrFun h ((1 : ℝ), (0 : ℝ))
  simp at this

/-- The coefficients of the chain `(e_A - e_B) ⊗ (e_0 - e_∞)` on the four edges. -/
def cycleCoeff (u d : Bool) : ℤ := (if u then -1 else 1) * (if d then -1 else 1)

theorem bipartite_cycle_boundary :
    (∀ d, cycleCoeff false d + cycleCoeff true d = 0) ∧
      (∀ u, cycleCoeff u false + cycleCoeff u true = 0) := by
  constructor
  · intro d; cases d <;> simp [cycleCoeff]
  · intro u; cases u <;> simp [cycleCoeff]

theorem bipartite_cycle_cancels (F : Bool → ℝ) (h : F false = F true) (d : Bool) :
    (cycleCoeff false d : ℝ) * F false + (cycleCoeff true d : ℝ) * F true = 0 := by
  rw [h]
  cases d <;> simp [cycleCoeff]

theorem density_matrix_phase {n : Type*} (ψ : n → ℂ) (φ : ℝ) (j k : n) :
    (Complex.exp (φ * Complex.I) * ψ j) * (starRingEnd ℂ) (Complex.exp (φ * Complex.I) * ψ k)
      = ψ j * (starRingEnd ℂ) (ψ k) := by
  have h : Complex.exp (φ * Complex.I) * (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [map_mul]
  linear_combination (ψ j * (starRingEnd ℂ) (ψ k)) * h

theorem interference_probability (φ : ℝ) :
    Complex.normSq (1 + Complex.exp (φ * Complex.I)) / 4 = (1 + Real.cos φ) / 2 := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im]
  have := Real.sin_sq_add_cos_sq φ
  nlinarith

/-- The kernel of a ring of three states: forwards with `p`, backwards with `q`. -/
noncomputable def ringKernel (p q : ℝ) (i j : Fin 3) : ℝ :=
  if j = i + 1 then p else if j = i + 2 then q else 1 - p - q

theorem ring_stationary (p q : ℝ) (j : Fin 3) : ∑ i, (1 / 3 : ℝ) * ringKernel p q i j = 1 / 3 := by
  fin_cases j <;> simp [Fin.sum_univ_three, ringKernel] <;> norm_num <;> ring

theorem ring_current (p q : ℝ) (i : Fin 3) :
    (1 / 3 : ℝ) * ringKernel p q i (i + 1) - (1 / 3 : ℝ) * ringKernel p q (i + 1) i = (p - q) / 3 := by
  fin_cases i <;> simp [ringKernel] <;> norm_num <;> ring

theorem ring_relative_entropy (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ∑ i : Fin 3, ((1 / 3 : ℝ) * ringKernel p q i (i + 1)
          * Real.log (ringKernel p q i (i + 1) / ringKernel p q (i + 1) i)
        + (1 / 3 : ℝ) * ringKernel p q i (i + 2)
          * Real.log (ringKernel p q i (i + 2) / ringKernel p q (i + 2) i))
      = (p - q) * Real.log (p / q) := by
  have hlog : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp), Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
    ring
  have e : ∀ i : Fin 3, ringKernel p q i (i + 1) = p ∧ ringKernel p q (i + 1) i = q ∧
      ringKernel p q i (i + 2) = q ∧ ringKernel p q (i + 2) i = p := by
    intro i
    fin_cases i <;> simp [ringKernel]
  simp only [fun i => (e i).1, fun i => (e i).2.1, fun i => (e i).2.2.1, fun i => (e i).2.2.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlog]
  push_cast
  ring

theorem vector_full_turn (θ : ℝ) : Real.cos (θ + 2 * π) = Real.cos θ := Real.cos_add_two_pi θ

theorem near_returns (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ |(k : ℝ) * ξ - round ((k : ℝ) * ξ)| ≤ 1 / ((n : ℝ) + 1) :=
  Real.exists_nat_abs_mul_sub_round_le ξ hn

theorem near_common_returns (w1 w2 ε : ℝ) (h2 : w2 ≠ 0) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ n1 n2 : ℤ, w2 * τ = 2 * π * n2 ∧ |w1 * τ - 2 * π * n1| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / ε)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨k, hk0, _, hk⟩ := near_returns (w1 / w2) n hn0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsmall : 2 * π * (1 / ((n : ℝ) + 1)) ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [mul_one_div, div_le_iff₀ hn1]
    nlinarith
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · refine ⟨2 * π * k / (-w2), div_pos (by positivity) (by linarith), -round ((k : ℝ) * (w1 / w2)), -(k : ℤ), ?_, ?_⟩
    · push_cast; field_simp
    · have e : w1 * (2 * π * k / (-w2)) - 2 * π * ((-round ((k : ℝ) * (w1 / w2)) : ℤ) : ℝ)
          = -(2 * π) * ((k : ℝ) * (w1 / w2) - round ((k : ℝ) * (w1 / w2))) := by
        push_cast; field_simp; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans hsmall
  · refine ⟨2 * π * k / w2, div_pos (by positivity) hpos, round ((k : ℝ) * (w1 / w2)), (k : ℤ), ?_, ?_⟩
    · push_cast; field_simp
    · have e : w1 * (2 * π * k / w2) - 2 * π * ((round ((k : ℝ) * (w1 / w2)) : ℤ) : ℝ)
          = (2 * π) * ((k : ℝ) * (w1 / w2) - round ((k : ℝ) * (w1 / w2))) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans hsmall

theorem occupation_least_period (τ : ℝ) (h0 : 0 < τ) (h1 : τ < π) :
    ¬ ∀ θ : ℝ, Real.cos (θ + τ) ^ 2 = Real.cos θ ^ 2 := by
  intro h
  have h2 := h 0
  simp only [zero_add, Real.cos_zero, one_pow] at h2
  have h3 : Real.sin τ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq τ]
  have h4 : Real.sin τ = 0 := by simpa using h3
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) h1).mp h4
  linarith

theorem vector_least_period (τ : ℝ) (h0 : 0 < τ) (h1 : τ < 2 * π) :
    ¬ ∀ θ : ℝ, Real.cos (θ + τ) = Real.cos θ := by
  intro h
  have h2 := h 0
  simp only [zero_add, Real.cos_zero] at h2
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).mp h2
  linarith

theorem binaryEntropy'_pos (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : 0 < binaryEntropy' p := by
  unfold binaryEntropy' Real.negMulLog
  have a : Real.log p < 0 := Real.log_neg h0 h1
  have b : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

theorem entropy_least_period (τ : ℝ) (h0 : 0 < τ) (h1 : τ < π / 2) :
    ¬ ∀ θ : ℝ, binaryEntropy' (Real.cos (θ + τ) ^ 2) = binaryEntropy' (Real.cos θ ^ 2) := by
  intro h
  have h2 := h 0
  simp only [zero_add, Real.cos_zero, one_pow] at h2
  have hz : binaryEntropy' 1 = 0 := by simp [binaryEntropy', Real.negMulLog]
  rw [hz] at h2
  have hc : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hp0 : 0 < Real.cos τ ^ 2 := by positivity
  have hp1 : Real.cos τ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq τ]
  have := binaryEntropy'_pos _ hp0 hp1
  linarith

theorem two_pow_sum_lt_three (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (2 : ℝ) ^ x + (2 : ℝ) ^ (1 - x) < 3 := by
  have hy1 : (1 : ℝ) < (2 : ℝ) ^ x := Real.one_lt_rpow (by norm_num) h0
  have hy2 : (2 : ℝ) ^ x < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    simpa using this
  have hpos : 0 < (2 : ℝ) ^ x := by linarith
  have e : (2 : ℝ) ^ (1 - x) = 2 / (2 : ℝ) ^ x := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [e, ← sub_pos]
  have : 3 - ((2 : ℝ) ^ x + 2 / (2 : ℝ) ^ x) = ((2 : ℝ) ^ x - 1) * (2 - (2 : ℝ) ^ x) / (2 : ℝ) ^ x := by
    field_simp
    ring
  rw [this]
  exact div_pos (mul_pos (by linarith) (by linarith)) hpos

theorem level_at_D_neg (D v : ℝ) (hD : 0 < D) (hv1 : -D < v) (hv2 : v < D) : levelFn D D v < 0 := by
  unfold levelFn
  have e1 : (D - v) / (D + D) = 1 - (D + v) / (D + D) := by field_simp; ring
  have e2 : 2 * D / (D + D) = 1 := by field_simp; ring
  rw [e1, e2, Real.rpow_one]
  have h := two_pow_sum_lt_three ((D + v) / (D + D)) (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))
  linarith

theorem level_pos_far (D v : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D) :
    0 < levelFn D (15 * D) v := by
  unfold levelFn
  have hden : (0 : ℝ) < 15 * D + D := by linarith
  have e1 : (7 : ℝ) / 8 ≤ (15 * D + v) / (15 * D + D) := by
    rw [le_div_iff₀ hden]; nlinarith
  have e2 : (7 : ℝ) / 8 ≤ (15 * D - v) / (15 * D + D) := by
    rw [le_div_iff₀ hden]; nlinarith
  have e3 : 2 * D / (15 * D + D) = 1 / 8 := by
    field_simp; ring
  have key : (3 : ℝ) / 2 ≤ (2 : ℝ) ^ ((7 : ℝ) / 8) := by
    have h1 : ((3 : ℝ) / 2) ^ (8 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e1
  have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e2
  have c : (2 : ℝ) ^ ((1 : ℝ) / 8) < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) / 8 < 1)
    simpa using this
  rw [e3]
  linarith

theorem levelFn_continuousOn (D v : ℝ) (hD : 0 < D) :
    ContinuousOn (fun u => levelFn D u v) (Set.Icc D (15 * D)) := by
  unfold levelFn
  have hne : ∀ u ∈ Set.Icc D (15 * D), u + D ≠ 0 := fun u hu => by
    have := hu.1
    linarith
  have c1 : ContinuousOn (fun u : ℝ => (u + v) / (u + D)) (Set.Icc D (15 * D)) :=
    (continuousOn_id.add continuousOn_const).div (continuousOn_id.add continuousOn_const) hne
  have c2 : ContinuousOn (fun u : ℝ => (u - v) / (u + D)) (Set.Icc D (15 * D)) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const) hne
  have c3 : ContinuousOn (fun u : ℝ => 2 * D / (u + D)) (Set.Icc D (15 * D)) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) hne
  have r : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc D (15 * D)) →
      ContinuousOn (fun u => (2 : ℝ) ^ g u) (Set.Icc D (15 * D)) := fun hg =>
    continuousOn_const.rpow hg fun _ _ => Or.inl two_ne_zero
  exact (((r c1).add (r c2)).sub continuousOn_const).sub (r c3)

theorem level_root_exists (D v : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D) :
    ∃ u, D ≤ u ∧ levelFn D u v = 0 := by
  have hab : D ≤ 15 * D := by linarith
  have himg := intermediate_value_Icc hab (levelFn_continuousOn D v hD)
  have h0 : (0 : ℝ) ∈ Set.Icc (levelFn D D v) (levelFn D (15 * D) v) :=
    ⟨level_at_D_nonpos D v hD hv1 hv2, (level_pos_far D v hD hv1 hv2).le⟩
  obtain ⟨u, hu, hfu⟩ := himg h0
  exact ⟨u, hu.1, hfu⟩

theorem level_root_existsUnique (D v : ℝ) (hD : 0 < D) (hv1 : -D ≤ v) (hv2 : v ≤ D) :
    ∃! u, D ≤ u ∧ levelFn D u v = 0 := by
  obtain ⟨u, hu, hfu⟩ := level_root_exists D v hD hv1 hv2
  exact ⟨u, ⟨hu, hfu⟩, fun u' ⟨hu', hfu'⟩ =>
    level_root_unique D v u' u hD hv1 hv2 hu' hu hfu' hfu⟩

theorem identity_kronecker (m n : ℕ) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℚ) (1 : Matrix (Fin n) (Fin n) ℚ) = 1 :=
  Matrix.one_kronecker_one

theorem denominator_size {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ℝ) (hb : 0 < b) :
    (∀ i, a i / b ≤ 1) ↔ ∀ i, a i ≤ b := by
  constructor
  · intro h i
    have := h i
    rwa [div_le_one hb] at this
  · intro h i
    rw [div_le_one hb]
    exact h i

theorem exists_margin {ι : Type*} [Fintype ι] (n x : ι → ℝ) (hn : ∀ v, 0 ≤ n v)
    (hneg : ∑ v, n v * x v < 0) : ∃ δ : ℝ, 0 < δ ∧ ∑ v, n v * (x v + 3 * δ) < 0 := by
  set N := ∑ v, n v with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun v _ => hn v
  refine ⟨-(∑ v, n v * x v) / (6 * (N + 1)), by apply div_pos <;> linarith, ?_⟩
  have e : ∑ v, n v * (x v + 3 * (-(∑ v, n v * x v) / (6 * (N + 1))))
      = ∑ v, n v * x v + 3 * (-(∑ v, n v * x v) / (6 * (N + 1))) * N := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hN]
    ring
  rw [e]
  have hpos : 0 < N + 1 := by linarith
  have : 3 * (-(∑ v, n v * x v) / (6 * (N + 1))) * N = -(∑ v, n v * x v) * (N / (2 * (N + 1))) := by
    field_simp
    ring
  rw [this]
  have hfrac : N / (2 * (N + 1)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  nlinarith

end ArithmeticTensor
