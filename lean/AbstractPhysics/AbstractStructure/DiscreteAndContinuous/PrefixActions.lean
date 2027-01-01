import Mathlib
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel

/-!
# Prefix actions

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

/-- DC (13): prepending a symbol `i` to a word of length `n` adds `i 2^n` to its rank. -/
theorem prefix_action_intertwines (i : Bool) (w : List Bool) :
    rank (i :: w) = i.toNat * 2 ^ w.length + rank w := by
  have : i :: w = [i] ++ w := rfl
  rw [this, rank_append]
  have : rank [i] = i.toNat := by simp [rank]
  rw [this]; ring

/-- DC (14) in whole numbers: a common prefix does not change the difference of ranks of two
words of one length, so relative to the number of cells the separation is divided by `2^m`. -/
theorem prefix_action_scales (u w v : List Bool) (h : w.length = v.length) :
    (rank (u ++ w) : ℤ) - rank (u ++ v) = (rank w : ℤ) - rank v := by
  rw [rank_append, rank_append, h]
  push_cast
  ring

/-- DC, counterexample 2: after deletion of the first symbol the neighbours `0 1…1` and
`1 0…0` become `1…1` and `0…0`, the two ends of their level. -/
theorem deletion_does_not_descend (j : ℕ) :
    rank (false :: List.replicate j true) + 1 = rank (true :: List.replicate j false) ∧
    rank (List.replicate j true) + 1 = 2 ^ j ∧ rank (List.replicate j false) = 0 := by
  refine ⟨?_, rank_replicate_true j, rank_replicate_false j⟩
  simpa using boundary_pair_adjacent [] j

/-- DC IV.3: `log 2 / log 3` is irrational: a rational value would give `2^q = 3^p` with `q > 0`. -/
theorem log_two_div_log_three_irrational : Irrational (Real.log 2 / Real.log 3) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  rw [irrational_iff_ne_rational]
  intro a b hb h
  -- reduce to positive denominator and non-negative numerator
  have key : ∀ p q : ℕ, 0 < q → (q : ℝ) * Real.log 2 = p * Real.log 3 → False := by
    intro p q hq he
    have e1 : Real.log ((2 : ℝ) ^ q) = Real.log ((3 : ℝ) ^ p) := by
      rw [Real.log_pow, Real.log_pow]; exact he
    have e2 : (2 : ℝ) ^ q = 3 ^ p :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) e1
    have e3 : (2 : ℕ) ^ q = 3 ^ p := by exact_mod_cast e2
    have hev : Even ((2 : ℕ) ^ q) := (Nat.even_pow.mpr ⟨even_two, hq.ne'⟩)
    have hodd : ¬ Even ((3 : ℕ) ^ p) := by
      rw [Nat.not_even_iff_odd]
      exact Odd.pow (by decide)
    rw [e3] at hev
    exact hodd hev
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have he : (b : ℝ) * Real.log 2 = a * Real.log 3 := by
    field_simp at h
    linarith
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · -- b < 0: then a < 0 as well
    have ha : a < 0 := by
      by_contra hna
      push Not at hna
      have : (b : ℝ) * Real.log 2 < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) h2
      have : (0 : ℝ) ≤ a * Real.log 3 := mul_nonneg (by exact_mod_cast hna) h3.le
      linarith
    apply key (-a).toNat (-b).toNat (by omega)
    have ea : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
      have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have eb : (((-b).toNat : ℕ) : ℝ) = -(b : ℝ) := by
      have : (((-b).toNat : ℕ) : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [ea, eb]; linarith
  · have ha : 0 ≤ a := by
      by_contra hna
      push Not at hna
      have : (0 : ℝ) < b * Real.log 2 := mul_pos (by exact_mod_cast hpos) h2
      have : (a : ℝ) * Real.log 3 < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hna) h3
      linarith
    apply key a.toNat b.toNat (by omega)
    have ea : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
      exact_mod_cast this
    have eb : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
      have : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [ea, eb]; exact he

/-- DC IV.3, the alternative to assuming continuity: an additive reading of a subgroup of the
real numbers that preserves order is linear, `g x = x g(a) / a` for any positive `a` of the
group. -/
theorem order_preserving_additive_linear (Γ : AddSubgroup ℝ) (g : Γ →+ ℝ) (hg : Monotone g)
    (a : Γ) (ha : 0 < (a : ℝ)) (x : Γ) : g x = (x : ℝ) * g a / a := by
  have hga : 0 ≤ g a := by
    have : g 0 ≤ g a := hg (by exact_mod_cast ha.le)
    simpa using this
  have bound : ∀ n : ℕ, (n : ℝ) * |g x - (x : ℝ) * g a / a| ≤ g a := by
    intro n
    set m : ℤ := ⌊(n : ℝ) * x / a⌋ with hm
    have h1 : (m : ℝ) ≤ (n : ℝ) * x / a := Int.floor_le _
    have h2 : (n : ℝ) * x / a < m + 1 := Int.lt_floor_add_one _
    have l1 : (m : ℝ) * a ≤ n * x := by rwa [le_div_iff₀ ha] at h1
    have l2 : (n : ℝ) * x < (m + 1) * a := by rwa [div_lt_iff₀ ha] at h2
    have o1 : m • a ≤ n • x := by
      rw [← Subtype.coe_le_coe]
      simpa using l1
    have o2 : n • x ≤ (m + 1) • a := by
      rw [← Subtype.coe_le_coe]
      have := l2.le
      simpa using this
    have g1 := hg o1
    have g2 := hg o2
    rw [map_zsmul, map_nsmul] at g1
    rw [map_zsmul, map_nsmul] at g2
    simp only [zsmul_eq_mul, nsmul_eq_mul] at g1 g2
    push_cast at g2
    have k1 : (m : ℝ) * g a ≤ n * ((x : ℝ) * g a / a) := by
      have := mul_le_mul_of_nonneg_right l1 (div_nonneg hga ha.le)
      calc (m : ℝ) * g a = m * a * (g a / a) := by field_simp
        _ ≤ n * x * (g a / a) := this
        _ = n * ((x : ℝ) * g a / a) := by ring
    have k2 : (n : ℝ) * ((x : ℝ) * g a / a) ≤ (m + 1) * g a := by
      have := mul_le_mul_of_nonneg_right l2.le (div_nonneg hga ha.le)
      calc (n : ℝ) * ((x : ℝ) * g a / a) = n * x * (g a / a) := by ring
        _ ≤ (m + 1) * a * (g a / a) := this
        _ = (m + 1) * g a := by field_simp
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |g x - (x : ℝ) * g a / a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (g a / |g x - (x : ℝ) * g a / a|)
  have := bound n
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- DC (16): the product of two first-order expressions, for a parameter that commutes with
everything; the coefficient of the parameter is `H₁ G₂ + G₁ H₂`, the product rule without
commuting factors. -/
theorem product_rule_from_linear_coefficient {R : Type*} [Ring R] (ε G₁ G₂ H₁ H₂ : R)
    (hε : ∀ x : R, ε * x = x * ε) :
    (G₁ + ε * H₁) * (G₂ + ε * H₂) = G₁ * G₂ + ε * (H₁ * G₂ + G₁ * H₂) + ε ^ 2 * (H₁ * H₂) := by
  have e1 : G₁ * (ε * H₂) = ε * (G₁ * H₂) := by rw [← mul_assoc, ← hε G₁, mul_assoc]
  have e2 : ε * H₁ * (ε * H₂) = ε ^ 2 * (H₁ * H₂) := by
    rw [mul_assoc, ← mul_assoc H₁, ← hε H₁, pow_two, mul_assoc, mul_assoc]
  rw [add_mul, mul_add, mul_add, e1, e2, mul_add, mul_assoc]
  abel

/-- DC (17), path consistency: averaging first inside the cells of a partition and then over
the cells, with the totals of the weights as weights, gives the average over the whole. -/
theorem aggregation_path_consistent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → κ) (w q : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ k, (∑ i with c i = k, w i) * ((∑ i with c i = k, w i * q i) / (∑ i with c i = k, w i)))
        / (∑ k, ∑ i with c i = k, w i)
      = (∑ i, w i * q i) / ∑ i, w i := by
  have hW : (∑ k, ∑ i with c i = k, w i) = ∑ i, w i := Finset.sum_fiberwise Finset.univ c w
  have hM : (∑ k, ∑ i with c i = k, w i * q i) = ∑ i, w i * q i :=
    Finset.sum_fiberwise Finset.univ c (fun i => w i * q i)
  rw [hW, ← hM]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (∑ i with c i = k, w i) = 0
  · have hempty : (Finset.univ.filter (fun i => c i = k)) = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have : 0 < ∑ i with c i = k, w i := Finset.sum_pos (fun i _ => hw i) ⟨i, hi⟩
      linarith
    simp [hempty]
  · field_simp

/-- DC IV.3: the group of DC (15), generated by `log 2` and `log 3`, is dense in the real
numbers: a subgroup of the real numbers is dense or generated by one element, and one generator
would make `log 2 / log 3` rational. -/
theorem log_group_dense :
    Dense ((AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : AddSubgroup ℝ) : Set ℝ) := by
  rcases AddSubgroup.dense_or_isCyclic (AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ)) with h | h
  · exact h
  · exfalso
    obtain ⟨g, hg⟩ := h.exists_generator
    have m2 : Real.log 2 ∈ AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) :=
      AddSubgroup.subset_closure (by simp)
    have m3 : Real.log 3 ∈ AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) :=
      AddSubgroup.subset_closure (by simp)
    obtain ⟨n, hn'⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨Real.log 2, m2⟩)
    obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨Real.log 3, m3⟩)
    set a : ℝ := (g : ℝ) with hadef
    have hn : n • a = Real.log 2 := by
      have := congrArg Subtype.val hn'
      simpa using this
    have hm : m • a = Real.log 3 := by
      have := congrArg Subtype.val hm'
      simpa using this
    have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      have : m = 0 := by exact_mod_cast h0
      rw [this, zero_smul] at hm
      linarith
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hm
      linarith
    apply log_two_div_log_three_irrational
    refine ⟨(n : ℚ) / m, ?_⟩
    rw [← hn, ← hm]
    simp only [zsmul_eq_mul]
    push_cast
    field_simp

/-- The group of DC (15): the group generated by `log 2` and `log 3` is the set of the numbers
`n log 2 + m log 3` with whole `n`, `m`. -/
theorem log_group_mem (x : ℝ) :
    x ∈ AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) ↔
      ∃ n m : ℤ, (n : ℝ) * Real.log 2 + (m : ℝ) * Real.log 3 = x := by
  rw [AddSubgroup.mem_closure_pair]
  simp only [zsmul_eq_mul]

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
