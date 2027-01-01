import Mathlib

/-!
# Mean field and occupations

Node of the theory: `Unification.QuantumClassicalCorrespondence`.
-/

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Filter Topology Finset

/-- Vector form of statement 1 of P09 (any dimension; operator-norm Taylor bound as hypothesis). -/
theorem mean_force_error_vector {ι E G : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (p : ι → ℝ) (x : ι → E) (F : E → G) (a : E) (c : E →L[ℝ] G) (M : ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (ha : ∑ i, p i • x i = a)
    (hT : ∀ y, ‖F y - F a - c (y - a)‖ ≤ M / 2 * ‖y - a‖ ^ 2) :
    ‖∑ i, p i • F (x i) - F a‖ ≤ M / 2 * ∑ i, p i * ‖x i - a‖ ^ 2 := by
  have e : ∑ i, p i • F (x i) - F a = ∑ i, p i • (F (x i) - F a - c (x i - a)) := by
    have h0 : ∑ i, p i • c (x i - a) = 0 := by
      have : ∑ i, p i • c (x i - a) = c (∑ i, p i • x i - (∑ i, p i) • a) := by
        simp [map_sum, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [this, ha, h1]; simp
    simp only [smul_sub, Finset.sum_sub_distrib] at h0 ⊢
    rw [← Finset.sum_smul, h1, one_smul, h0, sub_zero]
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hp i)]
  calc _ ≤ p i * (M / 2 * ‖x i - a‖ ^ 2) := mul_le_mul_of_nonneg_left (hT _) (hp i)
    _ = _ := by ring

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Finset Filter Topology

/-- Statement 1 of P09 in any dimension: places in a normed space `E`, force with values in a normed
space `G`, tangent map `c` at the mean. -/
theorem mean_force_error_vec {ι E G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ι → ℝ) (x : ι → E) (F : E → G) (a : E) (c : E →L[ℝ] G) (M : ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (ha : ∑ i, p i • x i = a)
    (hT : ∀ y, ‖F y - F a - c (y - a)‖ ≤ M / 2 * ‖y - a‖ ^ 2) :
    ‖∑ i, p i • F (x i) - F a‖ ≤ M / 2 * ∑ i, p i * ‖x i - a‖ ^ 2 := by
  have e : ∑ i, p i • F (x i) - F a = ∑ i, p i • (F (x i) - F a - c (x i - a)) := by
    have hc : ∑ i, p i • c (x i - a) = 0 := by
      have : ∑ i, p i • c (x i - a) = c (∑ i, p i • x i - (∑ i, p i) • a) := by
        rw [map_sub, map_sum, Finset.sum_smul, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [smul_sub]
      rw [this, h1, ha]; simp
    have hF : ∑ i, p i • F a = F a := by rw [← Finset.sum_smul, h1, one_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, hc, hF, sub_zero]
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  calc p i * ‖F (x i) - F a - c (x i - a)‖ ≤ p i * (M / 2 * ‖x i - a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hT (x i)) (hp i)
    _ = M / 2 * (p i * ‖x i - a‖ ^ 2) := by ring

/-- Statement 4 of P09, the algebra: with `[a, a†] = 1`, the commutators with the number `a† a` and with
the source term `a + a†` are `a` and `1`; so the rate of `⟨a⟩` contains only `⟨a⟩` and numbers. -/
theorem lowering_commutators {R : Type*} [Ring R] (a ad : R) (h : a * ad - ad * a = 1) :
    a * (ad * a) - (ad * a) * a = a ∧ a * (a + ad) - (a + ad) * a = 1 := by
  refine ⟨?_, ?_⟩
  · have : a * (ad * a) - (ad * a) * a = (a * ad - ad * a) * a := by noncomm_ring
    rw [this, h, one_mul]
  · have : a * (a + ad) - (a + ad) * a = a * ad - ad * a := by noncomm_ring
    rw [this, h]

/-- Statement 5 of P09 with the weights normalized: `e^{-l} lⁿ/n!` sum to one, have mean `l` and
variance `l`. -/
theorem poisson_normalized_mean_variance (l : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-l) * (l ^ n / n.factorial)) 1
    ∧ HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-l) * (l ^ n / n.factorial))) l
    ∧ HasSum (fun n : ℕ => ((n : ℝ) - l) ^ 2 * (Real.exp (-l) * (l ^ n / n.factorial))) l := by
  have h0 : HasSum (fun n : ℕ => l ^ n / (n.factorial : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (l ^ n / n.factorial)) (l * Real.exp l) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (h0.mul_left l).congr_fun fun n => ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (l ^ n / n.factorial)) (l ^ 2 * Real.exp l) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, Nat.cast_one,
      sub_self, mul_zero, zero_add, sub_zero]
    refine (h0.mul_left (l ^ 2)).congr_fun fun n => ?_
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have ee : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩
  · have := h0.mul_left (Real.exp (-l)); rwa [ee] at this
  · have := h1.mul_left (Real.exp (-l))
    have e2 : Real.exp (-l) * (l * Real.exp l) = l := by rw [mul_left_comm, ee, mul_one]
    rw [e2] at this
    exact this.congr_fun fun n => by ring
  · have h3 := ((h2.add ((h1.mul_left (1 - 2 * l)))).add (h0.mul_left (l ^ 2))).mul_left (Real.exp (-l))
    have e3 : Real.exp (-l) * (l ^ 2 * Real.exp l + (1 - 2 * l) * (l * Real.exp l) + l ^ 2 * Real.exp l) = l := by
      have : Real.exp (-l) * (l ^ 2 * Real.exp l + (1 - 2 * l) * (l * Real.exp l) + l ^ 2 * Real.exp l)
          = (Real.exp (-l) * Real.exp l) * l := by ring
      rw [this, ee, one_mul]
    rw [e3] at h3
    exact h3.congr_fun fun n => by ring

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Finset

theorem mean_force_error {ι : Type*} [Fintype ι] (p x : ι → ℝ) (F : ℝ → ℝ) (a c M : ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (ha : ∑ i, p i * x i = a)
    (hT : ∀ y, |F y - F a - c * (y - a)| ≤ M / 2 * (y - a) ^ 2) :
    |∑ i, p i * F (x i) - F a| ≤ M / 2 * ∑ i, p i * (x i - a) ^ 2 := by
  have e : ∑ i, p i * F (x i) - F a = ∑ i, p i * (F (x i) - F a - c * (x i - a)) := by
    have : ∑ i, p i * (F (x i) - F a - c * (x i - a))
        = ∑ i, p i * F (x i) - F a * ∑ i, p i - c * (∑ i, p i * x i - a * ∑ i, p i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, h1, ha]; ring
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i)]
  calc p i * |F (x i) - F a - c * (x i - a)| ≤ p i * (M / 2 * (x i - a) ^ 2) :=
        mul_le_mul_of_nonneg_left (hT (x i)) (hp i)
    _ = M / 2 * (p i * (x i - a) ^ 2) := by ring

theorem affine_force_exact {ι : Type*} [Fintype ι] (p x : ι → ℝ) (k f0 a : ℝ)
    (h1 : ∑ i, p i = 1) (ha : ∑ i, p i * x i = a) : ∑ i, p i * (k * x i + f0) = k * a + f0 := by
  have : ∑ i, p i * (k * x i + f0) = k * ∑ i, p i * x i + f0 * ∑ i, p i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, h1, ha]; ring

theorem cubic_force_mean {ι : Type*} [Fintype ι] (p x : ι → ℝ) (a : ℝ)
    (h1 : ∑ i, p i = 1) (ha : ∑ i, p i * x i = a) :
    ∑ i, p i * x i ^ 3 - a ^ 3 = 3 * a * ∑ i, p i * (x i - a) ^ 2 + ∑ i, p i * (x i - a) ^ 3 := by
  have : 3 * a * ∑ i, p i * (x i - a) ^ 2 + ∑ i, p i * (x i - a) ^ 3
      = ∑ i, p i * x i ^ 3 - 3 * a ^ 2 * ∑ i, p i * x i + 2 * a ^ 3 * ∑ i, p i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, h1, ha]; ring

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mean_amplitude_pythagoras (ψ v : E) (hψ : ‖ψ‖ = 1) :
    ‖v‖ ^ 2 = ‖inner ℂ ψ v‖ ^ 2 + ‖v - inner ℂ ψ v • ψ‖ ^ 2 := by
  have h := @norm_sub_sq ℂ E _ _ _ v (inner ℂ ψ v • ψ)
  have h2 : RCLike.re (inner ℂ v (inner ℂ ψ v • ψ)) = ‖inner ℂ ψ v‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm v ψ, RCLike.mul_conj]
    norm_cast
  have h3 : ‖inner ℂ ψ v • ψ‖ ^ 2 = ‖inner ℂ ψ v‖ ^ 2 := by rw [norm_smul, hψ, mul_one]
  rw [h, h2, h3]; ring

theorem energy_above_mean_field (ψ v : E) (hψ : ‖ψ‖ = 1) : ‖inner ℂ ψ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [mean_amplitude_pythagoras ψ v hψ]; nlinarith [sq_nonneg ‖v - inner ℂ ψ v • ψ‖]

theorem energy_equals_mean_field_iff (ψ v : E) (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ ψ v‖ ^ 2 = ‖v‖ ^ 2 ↔ ∃ α : ℂ, v = α • ψ := by
  constructor
  · intro h
    refine ⟨inner ℂ ψ v, ?_⟩
    have h2 := mean_amplitude_pythagoras ψ v hψ
    have h3 : ‖v - inner ℂ ψ v • ψ‖ ^ 2 = 0 := by linarith
    have h4 : ‖v - inner ℂ ψ v • ψ‖ = 0 := by simpa using h3
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  · rintro ⟨α, rfl⟩
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, norm_smul, hψ]
    simp

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Finset

theorem poisson_mean (l : ℝ) : HasSum (fun n : ℕ => (n : ℝ) * (l ^ n / n.factorial)) (l * Real.exp l) := by
  have h : HasSum (fun n : ℕ => l ^ n / (n.factorial : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine (h.mul_left l).congr_fun fun n => ?_
  rw [Nat.factorial_succ]; push_cast; field_simp; ring

theorem poisson_factorial_moment (l : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (l ^ n / n.factorial)) (l ^ 2 * Real.exp l) := by
  have h : HasSum (fun n : ℕ => l ^ n / (n.factorial : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, Nat.cast_one,
    sub_self, mul_zero, zero_add, sub_zero]
  refine (h.mul_left (l ^ 2)).congr_fun fun n => ?_
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring

theorem occupation_order (x : ℝ) (hx : 0 < x) :
    1 / (Real.exp x + 1) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 / (Real.exp x - 1) := by
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have he : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg]; ring
  rw [he]
  constructor
  · exact one_div_le_one_div_of_le (Real.exp_pos x) (by linarith)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem bose_minus_classical (x : ℝ) (hx : 0 < x) :
    1 / (Real.exp x - 1) - Real.exp (-x) = 1 / (Real.exp x - 1) * Real.exp (-x) := by
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [Real.exp_neg]; field_simp; ring

theorem classical_minus_fermi (x : ℝ) :
    Real.exp (-x) - 1 / (Real.exp x + 1) = 1 / (Real.exp x + 1) * Real.exp (-x) := by
  have h1 := Real.exp_pos x
  rw [Real.exp_neg]; field_simp; ring

theorem entropy_order (n : ℝ) (h0 : 0 < n) (h1 : n < 1) :
    -n * Real.log n - (1 - n) * Real.log (1 - n) ≤ n - n * Real.log n
    ∧ n - n * Real.log n ≤ (1 + n) * Real.log (1 + n) - n * Real.log n := by
  constructor
  · have hpos : 0 < 1 - n := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h2 : (1 - n) * (-Real.log (1 - n)) ≤ (1 - n) * ((1 - n)⁻¹ - 1) := mul_le_mul_of_nonneg_left h hpos.le
    have h3 : (1 - n) * ((1 - n)⁻¹ - 1) = n := by field_simp; ring
    linarith
  · have hpos : 0 < 1 + n := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h2 : (1 + n) * (-Real.log (1 + n)) ≤ (1 + n) * ((1 + n)⁻¹ - 1) := mul_le_mul_of_nonneg_left h hpos.le
    have h3 : (1 + n) * ((1 + n)⁻¹ - 1) = -n := by field_simp; ring
    linarith

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Finset

theorem mean_commutes_iff_affine (F : ℝ → ℝ) :
    (∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → F (t * x + (1 - t) * y) = t * F x + (1 - t) * F y)
      ↔ ∀ x, F x = F 0 + x * (F 1 - F 0) := by
  constructor
  · intro h x
    rcases le_or_gt x 0 with hx | hx
    · -- 0 = t x + (1 - t) 1 with t = 1/(1 - x)
      have hpos : 0 < 1 - x := by linarith
      have ht0 : 0 ≤ 1 / (1 - x) := by positivity
      have ht1 : 1 / (1 - x) ≤ 1 := by rw [div_le_one hpos]; linarith
      have e := h x 1 (1 / (1 - x)) ht0 ht1
      have e0 : 1 / (1 - x) * x + (1 - 1 / (1 - x)) * 1 = 0 := by field_simp; ring
      rw [e0] at e
      field_simp at e
      linarith
    · rcases le_or_gt x 1 with h1 | h1
      · have e := h 1 0 x hx.le h1
        have e0 : x * 1 + (1 - x) * 0 = x := by ring
        rw [e0] at e; linarith
      · have hpos : 0 < x := by linarith
        have ht0 : 0 ≤ 1 / x := by positivity
        have ht1 : 1 / x ≤ 1 := by rw [div_le_one hpos]; linarith
        have e := h x 0 (1 / x) ht0 ht1
        have e0 : 1 / x * x + (1 - 1 / x) * 0 = 1 := by field_simp; ring
        rw [e0] at e
        field_simp at e
        linarith
  · intro h x y t _ _
    rw [h (t * x + (1 - t) * y), h x, h y]; ring

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence
