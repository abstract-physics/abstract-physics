import ArithmeticTensor.Cycles
import ArithmeticTensor.Transfer

/-!
# Observation: what a reading keeps and what it loses

Statements of chapters 9 and 10 of the topical paper on arithmetic tensor geometry.

* `rotation_family_identity`, `rotation_family_five`, `rotation_family_five_not`,
  `rotation_family_near`, `gap_family_lower` — a family of rational rotations that tends to the
  identity, whose entries are prime to five while its determinant is divisible by five; the bound
  below of the gap along the family.
* `returning_reading_not_state` — if one reading returns and a second reading has increased, the
  state has not returned and the second reading is not a function of the first.
* `no_return_after_increase` — if the second reading does not decrease along the steps, the state
  returns at no positive step.
* `position_from_distances`, `signed_area` — a point of the plane from its distances to two points
  and the signed area.
* `locus_examples` — four loci of one form of equality.
* `imbalance_and_current`, `shared_phase_identity`, `shared_phase_residual` — two readings of a
  phase that lie on the unit circle; a third channel with a fixed offset, and the bound of the
  residual of measured values.
-/

namespace ArithmeticTensor

open Real

theorem rotation_family_identity (n : ℤ) : (n ^ 2 - 1) ^ 2 + (2 * n) ^ 2 = (n ^ 2 + 1) ^ 2 := by
  ring

theorem rotation_family_five (k : ℤ) : (5 : ℤ) ∣ (5 * k + 2) ^ 2 + 1 :=
  ⟨5 * k ^ 2 + 4 * k + 1, by ring⟩

theorem rotation_family_five_not (k : ℤ) : ¬ (5 : ℤ) ∣ 2 * (5 * k + 2) := by
  rintro ⟨c, hc⟩
  omega

theorem rotation_family_near (n : ℝ) (hn : 1 ≤ n) :
    |(n ^ 2 - 1) / (n ^ 2 + 1) - 1| ≤ 2 / n ∧ |2 * n / (n ^ 2 + 1)| ≤ 2 / n := by
  have hp : 0 < n ^ 2 + 1 := by positivity
  have hn0 : 0 < n := by linarith
  constructor
  · have h : (n ^ 2 - 1) / (n ^ 2 + 1) - 1 = -(2 / (n ^ 2 + 1)) := by
      field_simp
      ring
    rw [h, abs_neg, abs_of_pos (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) hn0
    nlinarith
  · rw [abs_of_pos (by positivity), div_le_div_iff₀ hp hn0]
    nlinarith

theorem gap_family_lower (l : ℝ) (hl : 0 < l) (r : ℕ) (hr : 1 ≤ r) :
    Real.log (2 / (1 + (5 : ℝ) ^ (-(2 * l)))) ≤
      Real.log (2 / (1 + (5 : ℝ) ^ (-(2 * (r : ℝ) * l)))) := by
  have h1 : (0 : ℝ) < (5 : ℝ) ^ (-(2 * l)) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (5 : ℝ) ^ (-(2 * (r : ℝ) * l)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (5 : ℝ) ^ (-(2 * (r : ℝ) * l)) ≤ (5 : ℝ) ^ (-(2 * l)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

section Readings

variable {X α : Type*}

theorem returning_reading_not_state (Φ : X → X) (F : X → α) (G : X → ℝ) (N : ℕ) (x : X)
    (hF : F (Φ^[N] x) = F x) (hG : G x < G (Φ^[N] x)) :
    Φ^[N] x ≠ x ∧ ∀ g : α → ℝ, ¬ (G (Φ^[N] x) = g (F (Φ^[N] x)) ∧ G x = g (F x)) := by
  refine ⟨fun h => ?_, fun g ⟨h1, h2⟩ => ?_⟩
  · rw [h] at hG
    exact lt_irrefl _ hG
  · rw [h1, h2, hF] at hG
    exact lt_irrefl _ hG

theorem no_return_after_increase (Φ : X → X) (G : X → ℝ) (hmono : ∀ y, G y ≤ G (Φ y)) (N : ℕ)
    (x : X) (hG : G x < G (Φ^[N] x)) (m : ℕ) (hm : 0 < m) : Φ^[m] x ≠ x := by
  intro hret
  have h1 : Φ^[m * N] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hret N
  have h2 := monotone_cycle_constant Φ G hmono (m * N) x h1 N (Nat.le_mul_of_pos_left N hm)
  linarith

end Readings

theorem position_from_distances (D x y a b : ℝ) (hD : D ≠ 0) (ha : a ^ 2 = x ^ 2 + y ^ 2)
    (hb : b ^ 2 = (x - D) ^ 2 + y ^ 2) : x = (D ^ 2 + a ^ 2 - b ^ 2) / (2 * D) := by
  rw [ha, hb]
  field_simp
  ring

theorem signed_area (D x y : ℝ) : (!![D, 0; x, y] : Matrix (Fin 2) (Fin 2) ℝ).det = D * y := by
  simp [Matrix.det_fin_two_of]

theorem locus_examples :
    (¬ ∃ _ : ℝ × ℝ, (0 : ℝ) = 1) ∧ (∀ x y : ℝ, 0 = x ^ 2 + y ^ 2 ↔ x = 0 ∧ y = 0) ∧
      (∀ _ y : ℝ, 0 = y ↔ y = 0) ∧ (∀ x y : ℝ, 0 = x ^ 2 + y ^ 2 - 1 ↔ x ^ 2 + y ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, h⟩
    norm_num at h
  · intro x y
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro _ y
    exact eq_comm
  · intro x y
    constructor <;> intro h <;> linarith

theorem imbalance_and_current (θ : ℝ) :
    cos θ ^ 2 - sin θ ^ 2 = cos (2 * θ) ∧ 2 * sin θ * cos θ = sin (2 * θ) ∧
      cos (2 * θ) ^ 2 + sin (2 * θ) ^ 2 = 1 := by
  refine ⟨?_, (Real.sin_two_mul θ).symm, Real.cos_sq_add_sin_sq (2 * θ)⟩
  have h1 := Real.cos_two_mul θ
  have h2 := Real.sin_sq_add_cos_sq θ
  linarith

theorem shared_phase_identity (φ δ : ℝ) : cos (φ + δ) = cos φ * cos δ - sin φ * sin δ :=
  Real.cos_add φ δ

theorem shared_phase_residual (φ δ δ' r' z' j' εr εz εj εδ : ℝ)
    (hr : |r' - cos (φ + δ)| ≤ εr) (hz : |z' - cos φ| ≤ εz) (hj : |j' - sin φ| ≤ εj)
    (hδ : |δ - δ'| ≤ εδ) :
    |r' - z' * cos δ' + j' * sin δ'| ≤ εr + εz * |cos δ'| + εj * |sin δ'| + εδ := by
  have key : r' - z' * cos δ' + j' * sin δ' =
      (r' - cos (φ + δ)) - (z' - cos φ) * cos δ' + (j' - sin φ) * sin δ' +
        (cos (φ + δ) - cos (φ + δ')) := by
    rw [Real.cos_add φ δ']
    ring
  have h4 : |cos (φ + δ) - cos (φ + δ')| ≤ εδ := by
    have h := Real.abs_cos_sub_cos_le (φ + δ) (φ + δ')
    have e : φ + δ - (φ + δ') = δ - δ' := by ring
    rw [e] at h
    exact h.trans hδ
  have a1 := abs_add_le ((r' - cos (φ + δ)) - (z' - cos φ) * cos δ' + (j' - sin φ) * sin δ')
    (cos (φ + δ) - cos (φ + δ'))
  have a2 := abs_add_le ((r' - cos (φ + δ)) - (z' - cos φ) * cos δ') ((j' - sin φ) * sin δ')
  have a3 := abs_sub (r' - cos (φ + δ)) ((z' - cos φ) * cos δ')
  have m1 := mul_le_mul_of_nonneg_right hz (abs_nonneg (cos δ'))
  have m2 := mul_le_mul_of_nonneg_right hj (abs_nonneg (sin δ'))
  rw [abs_mul] at a2 a3
  rw [key]
  linarith

end ArithmeticTensor
