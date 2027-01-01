import Mathlib

/-!
# Light: the senses of its rotation and the part of label zero

`J` is the generator of a turn; a part `v` has the label `n` if `J v = (n i) v`, so that the turn by
the angle `θ` acts on it as `e^{i n θ}`.

* `labels_two`, `labels_three` — the arithmetic: `n² = 1` has the two units, `n³ = n` has them and `0`.
* `label_of_full_turn` — if the turn moves everything (`J² = -1`), every label is `1` or `-1`, and
  `no_part_of_label_zero`, `two_parts`, `part_label` give the decomposition into the two senses.
* `label_of_partial_turn` — if the turn leaves something unmoved (`J³ = -J`), the labels are
  `-1, 0, 1`, and `three_parts`, `rest_label`, `sense_label` give the decomposition.
* `cross_cube`, `along_label_zero` — in three dimensions the turn about a direction is of the second
  kind: the part along the direction has the label zero.
* `third_direction`, `share_along_place` — with a fourth direction (the scale) there is one more
  direction across the advance; its share along the place is `κ² / (q² + κ²)`.
* `square_labels`, `square_even`, `square_full_turn` — a product of two objects of the odd kind.
* `pieces`, `piece_unique` — the turns that leave a body with the labels `(g p', g q')` unchanged
  fall into `g` pieces.
-/

namespace ArithmeticTensor.LightSenses

open Complex

/-! ### The arithmetic -/

theorem labels_two (n : ℤ) : n ^ 2 = 1 ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    have : (n - 1) * (n + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem labels_three (n : ℤ) : n ^ 3 = n ↔ n = -1 ∨ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    have : n * ((n - 1) * (n + 1)) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · right; left; exact h
    · rcases mul_eq_zero.mp h with h | h
      · right; right; linarith
      · left; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-! ### A turn that moves everything -/

section Turns

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (J : W →ₗ[ℂ] W)

theorem label_of_full_turn (hJ : ∀ v, J (J v) = -v) {v : W} (hv : v ≠ 0) {n : ℤ}
    (h : J v = ((n : ℂ) * I) • v) : n = 1 ∨ n = -1 := by
  have h2 : J (J v) = (((n : ℂ) * I) * ((n : ℂ) * I)) • v := by rw [h, map_smul, h, smul_smul]
  rw [hJ] at h2
  have h3 : ((((n : ℂ) * I) * ((n : ℂ) * I)) + 1) • v = 0 := by rw [add_smul, ← h2]; simp
  have h4 : ((n : ℂ) * I) * ((n : ℂ) * I) + 1 = 0 := (smul_eq_zero.mp h3).resolve_right hv
  have h5 : ((n : ℂ)) ^ 2 = 1 := by
    have : ((n : ℂ) * I) * ((n : ℂ) * I) = -((n : ℂ)) ^ 2 := by ring_nf; rw [I_sq]; ring
    rw [this] at h4; linear_combination -h4
  exact (labels_two n).mp (by exact_mod_cast h5)

theorem no_part_of_label_zero (hJ : ∀ v, J (J v) = -v) {v : W} (h : J v = 0) : v = 0 := by
  have := hJ v
  rw [h, map_zero] at this
  exact neg_eq_zero.mp this.symm

/-- The part of `v` with `J = s` (for `s = i` and `s = -i`). -/
noncomputable def part (s : ℂ) (v : W) : W := (1 / 2 : ℂ) • (v - s • J v)

theorem part_label (hJ : ∀ v, J (J v) = -v) {s : ℂ} (hs : s * s = -1) (v : W) :
    J (part J s v) = s • part J s v := by
  have e : s • s • J v = -J v := by rw [smul_smul, hs]; simp
  simp only [part, map_smul, map_sub, hJ, smul_sub, smul_neg]
  rw [smul_comm s (1 / 2 : ℂ) (s • J v), e]
  module

theorem two_parts (v : W) : part J I v + part J (-I) v = v := by
  simp only [part]; module

/-! ### A turn that leaves something unmoved -/

theorem label_of_partial_turn (hJ : ∀ v, J (J (J v)) = -J v) {v : W} (hv : v ≠ 0) {n : ℤ}
    (h : J v = ((n : ℂ) * I) • v) : n = -1 ∨ n = 0 ∨ n = 1 := by
  set c : ℂ := (n : ℂ) * I with hc
  have h3 : J (J (J v)) = (c * c * c) • v := by
    rw [h, map_smul, h, smul_smul, map_smul, h, smul_smul]
  rw [hJ, h] at h3
  have h4 : (c * c * c + c) • v = 0 := by rw [add_smul, ← h3]; simp
  have h5 : c * c * c + c = 0 := (smul_eq_zero.mp h4).resolve_right hv
  have h6 : ((n : ℂ)) ^ 3 = n := by
    have e : c * c * c + c = -I * ((n : ℂ) ^ 3 - n) := by
      rw [hc]; ring_nf; rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
    rw [e] at h5
    rcases mul_eq_zero.mp h5 with h | h
    · exact absurd (neg_eq_zero.mp h) I_ne_zero
    · linear_combination h
  exact (labels_three n).mp (by exact_mod_cast h6)

/-- The part left unmoved, and the two senses. -/
def rest (v : W) : W := v + J (J v)

noncomputable def sense (s : ℂ) (v : W) : W := (1 / 2 : ℂ) • (-J (J v) - s • J v)

theorem rest_label (hJ : ∀ v, J (J (J v)) = -J v) (v : W) : J (rest J v) = 0 := by
  simp [rest, hJ]

theorem sense_label (hJ : ∀ v, J (J (J v)) = -J v) {s : ℂ} (hs : s * s = -1) (v : W) :
    J (sense J s v) = s • sense J s v := by
  have e : s • s • J v = -J v := by rw [smul_smul, hs]; simp
  simp only [sense, map_smul, map_sub, map_neg, hJ, smul_sub, smul_neg, neg_neg]
  rw [smul_comm s (1 / 2 : ℂ) (s • J v), e]
  module

theorem three_parts (v : W) : rest J v + sense J I v + sense J (-I) v = v := by
  simp only [rest, sense]; module

/-- The part left unmoved is cut out once and for all: cutting twice is cutting once. -/
theorem rest_idem (hJ : ∀ v, J (J (J v)) = -J v) (v : W) : rest J (rest J v) = rest J v := by
  simp only [rest, map_add, hJ (J v)]; abel

/-- The part left unmoved has no sense, and a sense has no part left unmoved. -/
theorem rest_of_sense (hJ : ∀ v, J (J (J v)) = -J v) (s : ℂ) (v : W) :
    rest J (sense J s v) = 0 := by
  simp only [rest, sense, map_smul, map_sub, map_neg, hJ, hJ (J v)]
  module

end Turns

/-! ### Three dimensions: the turn about a direction -/

open Matrix in
theorem cross_cube (k v : Fin 3 → ℝ) :
    k ⨯₃ (k ⨯₃ (k ⨯₃ v)) = -(k ⬝ᵥ k) • (k ⨯₃ v) := by
  simp only [cross_apply]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three] <;> ring

open Matrix in
theorem along_label_zero (k : Fin 3 → ℝ) : k ⨯₃ k = 0 := cross_self k

/-! ### A fourth direction: the scale -/

/-- In the plane of the direction of advance along the place (first coordinate) and the scale
(second), the advance is `(q, κ)`. The direction `(κ, -q) / √(q² + κ²)` is across it and of length one. -/
theorem third_direction {q κ : ℝ} (h : 0 < q ^ 2 + κ ^ 2) :
    κ / √(q ^ 2 + κ ^ 2) * q + -q / √(q ^ 2 + κ ^ 2) * κ = 0 ∧
      (κ / √(q ^ 2 + κ ^ 2)) ^ 2 + (-q / √(q ^ 2 + κ ^ 2)) ^ 2 = 1 := by
  have hs : √(q ^ 2 + κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h2 : √(q ^ 2 + κ ^ 2) ^ 2 = q ^ 2 + κ ^ 2 := Real.sq_sqrt h.le
  constructor
  · field_simp; ring
  · field_simp; rw [h2]; ring

/-- Its share along the place is `κ² / (q² + κ²)`: none if the scale does not take part. -/
theorem share_along_place {q κ : ℝ} (h : 0 < q ^ 2 + κ ^ 2) :
    (κ / √(q ^ 2 + κ ^ 2)) ^ 2 = κ ^ 2 / (q ^ 2 + κ ^ 2) ∧
      ((κ / √(q ^ 2 + κ ^ 2)) ^ 2 = 0 ↔ κ = 0) := by
  have h2 : √(q ^ 2 + κ ^ 2) ^ 2 = q ^ 2 + κ ^ 2 := Real.sq_sqrt h.le
  have e : (κ / √(q ^ 2 + κ ^ 2)) ^ 2 = κ ^ 2 / (q ^ 2 + κ ^ 2) := by rw [div_pow, h2]
  refine ⟨e, ?_⟩
  rw [e, div_eq_zero_iff]
  constructor
  · rintro (h0 | h0)
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    · exact absurd h0 h.ne'
  · intro h0; left; rw [h0]; ring

/-! ### A product of two objects of the odd kind -/

theorem square_labels :
    ((({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)).image fun x => x.1 + x.2) = {-2, 0, 2} := by
  decide

/-- The label zero occurs twice among the four products, the labels `2` and `-2` once each. -/
theorem zero_label_twice :
    ((({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)).filter fun x => x.1 + x.2 = 0).card = 2 ∧
      ((({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)).filter fun x => x.1 + x.2 = 2).card = 1 ∧
      ((({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)).filter fun x => x.1 + x.2 = -2).card = 1 := by
  decide

/-- Two structures of three parts: the labels `-2, …, 2`, with the multiplicities `1, 2, 3, 2, 1`. -/
theorem three_times_three :
    ((({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).image fun x => x.1 + x.2)
      = {-2, -1, 0, 1, 2} ∧
    ((({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).filter fun x => x.1 + x.2 = 0).card = 3 ∧
    ((({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).filter fun x => x.1 + x.2 = 1).card = 2 := by
  decide

theorem square_even {a b : ℤ} (ha : Odd a) (hb : Odd b) : Even (a + b) := ha.add_odd hb

/-- One turn of the scale direction acts on a label `m` of the odd count as `(-1)^m`. -/
theorem odd_kind_full_turn (m : ℤ) : exp (m * (Real.pi * I)) = (-1) ^ m := by
  rw [Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

theorem square_full_turn {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    exp ((a + b : ℤ) * (Real.pi * I)) = 1 := by
  rw [odd_kind_full_turn]; exact Even.neg_one_zpow (ha.add_odd hb)

/-! ### The pieces of the turns that leave a body unchanged -/

theorem pieces {g : ℕ} (hg : 0 < g) (x : ℝ) :
    (∃ m : ℤ, (g : ℝ) * x = m) ↔ ∃ k : ℕ, k < g ∧ ∃ j : ℤ, (g : ℝ) * x = k + g * j := by
  constructor
  · rintro ⟨m, hm⟩
    have hg' : (0 : ℤ) < g := by exact_mod_cast hg
    have h1 : ((m % g).toNat : ℤ) = m % g := Int.toNat_of_nonneg (Int.emod_nonneg m hg'.ne')
    refine ⟨(m % g).toNat, ?_, m / g, ?_⟩
    · have := Int.emod_lt_of_pos m hg'
      omega
    · have h2 : (m : ℤ) = ((m % g).toNat : ℤ) + g * (m / g) := by
        rw [h1]; have := Int.emod_add_mul_ediv m g; linarith
      rw [hm]; exact_mod_cast h2
  · rintro ⟨k, -, j, h⟩
    exact ⟨k + g * j, by rw [h]; push_cast; ring⟩

theorem piece_unique {g k k' : ℕ} {j j' : ℤ} (hk : k < g) (hk' : k' < g)
    (h : (k : ℝ) + g * j = k' + g * j') : k = k' := by
  have hz : (k : ℤ) + g * j = k' + g * j' := by exact_mod_cast h
  have hd : (g : ℤ) ∣ (k : ℤ) - k' := ⟨j' - j, by linarith⟩
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-! ### The primes two and three -/

/-- Every integer satisfies `n³ = n` modulo three, and `n³ - n` is divisible by six. -/
theorem cube_mod_three (n : ℤ) : (n ^ 3 - n) % 3 = 0 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem six_dvd_cube_sub (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

/-- Five consecutive whole numbers have a product divisible by `120 = 2³ · 3 · 5`: the label equation of
the part of five, `n (n² - 1) (n² - 4) = 0`, holds for every whole number modulo `120`. -/
theorem five_consecutive (n : ℤ) : (120 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
  have h8 : (8 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
    have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨
        n % 8 = 7 := by omega
    apply Int.dvd_of_emod_eq_zero
    rcases h with h | h | h | h | h | h | h | h <;>
      simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h]
  have h3 : (3 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
    have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    apply Int.dvd_of_emod_eq_zero
    rcases h with h | h | h <;> simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h]
  have h5 : (5 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
    have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    apply Int.dvd_of_emod_eq_zero
    rcases h with h | h | h | h | h <;> simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h]
  have h24 : (24 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) :=
    (show (24 : ℤ) = 8 * 3 by norm_num) ▸
      IsCoprime.mul_dvd (by norm_num : IsCoprime (8 : ℤ) 3) h8 h3
  exact (show (120 : ℤ) = 24 * 5 by norm_num) ▸
    IsCoprime.mul_dvd (by norm_num : IsCoprime (24 : ℤ) 5) h24 h5

/-- The three labels are a complete set of residues modulo three. -/
theorem labels_residues (n : ℤ) : ∃ r : ℤ, (r = -1 ∨ r = 0 ∨ r = 1) ∧ (3 : ℤ) ∣ n - r := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨0, by simp, by omega⟩
  · exact ⟨1, by simp, by omega⟩
  · exact ⟨-1, by simp, by omega⟩

/-- Integer changes of description of two cycles, of determinant one, with the traces `-1, 0, 1`:
they return to the identity after `3`, `4` and `6` steps, and the last two pass through `-1` after `2`
and `3` steps. Only the primes two and three occur in these orders. -/
theorem orders_of_traces :
    ((!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1) ∧
      ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1) ∧
      ((!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1) ∧
      ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = !![-1, 0; 0, -1]) ∧
      ((!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = !![-1, 0; 0, -1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pow_succ, Matrix.mul_fin_two, Matrix.one_fin_two]

end ArithmeticTensor.LightSenses
