import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Scale action

Node of the theory: `Unification.ScaleAndRenormalization`.
-/

namespace AbstractPhysics.Unification.ScaleAndRenormalization

section

/-- The shifted coefficient of the summation by parts: `c 0 = 0`, `c (i + 1) = b i`. -/
def shiftCoeff (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => b i

/-- Summation by parts with the shifted coefficient: the terms `b i * η (i + 1)` are moved to the
index `i + 1`, leaving the end term `shiftCoeff b n * η n`. -/
theorem sum_by_parts (a b η : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a i * η i + b i * η (i + 1))
      = ∑ i ∈ Finset.range n, (a i + shiftCoeff b i) * η i + shiftCoeff b n * η n := by
  have h : ∑ i ∈ Finset.range (n + 1), shiftCoeff b i * η i
      = ∑ i ∈ Finset.range n, b i * η (i + 1) := by
    rw [Finset.sum_range_succ']
    simp [shiftCoeff]
  rw [Finset.sum_add_distrib, ← h, Finset.sum_range_succ]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- §7.2, discrete form. See the head of this file. The hypothesis `hL` is asked at every `i`,
also for `i ≥ n`, which is more than the statement needs (harmless). -/
theorem euler_lagrange_finite_dim (n : ℕ) (L : ℕ → ℝ × ℝ → ℝ) (L' : ℕ → (ℝ × ℝ) →L[ℝ] ℝ)
    (g : ℕ → ℝ) (hL : ∀ i, HasFDerivAt (L i) (L' i) (g i, g (i + 1))) :
    (∀ η : ℕ → ℝ, HasDerivAt
      (fun ε : ℝ => ∑ i ∈ Finset.range n, L i (g i + ε * η i, g (i + 1) + ε * η (i + 1)))
      (∑ i ∈ Finset.range n, (L' i (1, 0) * η i + L' i (0, 1) * η (i + 1))) 0) ∧
    ((∀ η : ℕ → ℝ, η 0 = 0 → η n = 0 →
        ∑ i ∈ Finset.range n, (L' i (1, 0) * η i + L' i (0, 1) * η (i + 1)) = 0) ↔
      ∀ i, 1 ≤ i → i < n → L' i (1, 0) + L' (i - 1) (0, 1) = 0) := by
  constructor
  · intro η
    apply HasDerivAt.fun_sum
    intro i _
    have hc : HasDerivAt (fun ε : ℝ => (g i + ε * η i, g (i + 1) + ε * η (i + 1)))
        (η i, η (i + 1)) 0 := by
      apply HasDerivAt.prodMk
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η i)).const_add (g i)
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η (i + 1))).const_add (g (i + 1))
    have h0 : HasFDerivAt (L i) (L' i)
        ((fun ε : ℝ => (g i + ε * η i, g (i + 1) + ε * η (i + 1))) 0) := by
      simpa using hL i
    have hcomp : HasDerivAt (fun ε : ℝ => L i (g i + ε * η i, g (i + 1) + ε * η (i + 1)))
        (L' i (η i, η (i + 1))) 0 := h0.comp_hasDerivAt (0 : ℝ) hc
    have e : ((η i, η (i + 1)) : ℝ × ℝ)
        = η i • ((1 : ℝ), (0 : ℝ)) + η (i + 1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have e2 : L' i (η i, η (i + 1)) = L' i (1, 0) * η i + L' i (0, 1) * η (i + 1) := by
      rw [e, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [← e2]
    exact hcomp
  · set a : ℕ → ℝ := fun i => L' i (1, 0) with ha
    set b : ℕ → ℝ := fun i => L' i (0, 1) with hb
    constructor
    · intro h i hi1 hin
      have hi0 : i ≠ 0 := by omega
      have := h (fun j => if j = i then 1 else 0) (by simp [hi0.symm]) (by simp; omega)
      rw [sum_by_parts a b _ n] at this
      have hn : (if n = i then (1 : ℝ) else 0) = 0 := by simp; omega
      rw [hn, mul_zero, add_zero, Finset.sum_eq_single i] at this
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        simpa [shiftCoeff, ha, hb] using this
      · intro j _ hji
        simp [hji]
      · intro hni
        exact absurd (Finset.mem_range.2 hin) hni
    · intro h η h0 hn
      rw [sum_by_parts a b η n, hn, mul_zero, add_zero]
      apply Finset.sum_eq_zero
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [h0, mul_zero]
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have := h (k + 1) (by omega) (Finset.mem_range.1 hi)
        simp only [Nat.add_sub_cancel] at this
        simp only [shiftCoeff, ha, hb]
        rw [this, zero_mul]

end

end AbstractPhysics.Unification.ScaleAndRenormalization
