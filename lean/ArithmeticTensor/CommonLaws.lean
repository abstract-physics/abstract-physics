import Mathlib

/-!
# The exact criterion for common laws, and the inequality that follows from the comparison

The topical paper on arithmetic tensor geometry, chapter 6.

* `common_point_of_support` — a compact convex set of finite dimension meets the non-negative
  orthant when its support function is non-negative in every non-negative direction. This is the
  step of separation in the criterion for common probability laws: the set is that of the vectors
  of expected values minus the targets, and its support function in a direction of multiplicities
  is the local maximum on the mixed product.
* `finite_loss_bound` — from the local bound at the finite places, the bound at the infinite places
  and the global inequality: the weighted losses at the finite places are non-negative, at most the
  weighted excess at the infinite places, and that is at most the weighted logarithmic sizes there.
* `local_bound_at_integral_place` — the local bound at a place where the tensor is integral.
* `envelope_limit` — the limit of a subadditive sequence over the number of factors (Fekete).
-/

namespace ArithmeticTensor

open Finset

theorem common_point_of_support {n : ℕ} (K : Set (Fin n → ℝ)) (hc : Convex ℝ K) (hk : IsCompact K)
    (hsupp : ∀ m : Fin n → ℝ, (∀ i, 0 ≤ m i) → ∃ x ∈ K, 0 ≤ ∑ i, m i * x i) :
    ∃ x ∈ K, ∀ i, 0 ≤ x i := by
  by_contra hno
  let t : Set (Fin n → ℝ) := {y | ∀ i, 0 ≤ y i}
  have ht_conv : Convex ℝ t := by
    intro a ha b hb s u hs hu _ i
    have h1 := ha i
    have h2 := hb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  have ht_closed : IsClosed t := by
    have : t = ⋂ i, {y : Fin n → ℝ | 0 ≤ y i} := by
      ext y
      simp [t]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hdisj : Disjoint K t := by
    rw [Set.disjoint_left]
    intro x hx hxt
    exact hno ⟨x, hx, hxt⟩
  obtain ⟨f, u, v, hfK, huv, hft⟩ := geometric_hahn_banach_compact_closed hc hk ht_conv ht_closed hdisj
  have hv : v < 0 := by
    have := hft 0 (fun i => le_refl _)
    simpa using this
  let m : Fin n → ℝ := fun i => f (Pi.single i 1)
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    by_contra hneg
    rw [not_le] at hneg
    have hs : 0 < v / m i := div_pos_of_neg_of_neg hv hneg
    have hb : (v / m i) • (Pi.single i 1 : Fin n → ℝ) ∈ t := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp; exact hs.le
      · simp [Pi.single_eq_of_ne hji]
    have := hft _ hb
    rw [map_smul, smul_eq_mul] at this
    have this' : v < v / m i * m i := this
    rw [div_mul_cancel₀ v (ne_of_lt hneg)] at this'
    exact lt_irrefl _ this'
  obtain ⟨x, hx, hxs⟩ := hsupp m hm
  have hfx : f x = ∑ i, m i * x i := by
    have hx' : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have := hfK x hx
  rw [hfx] at this
  linarith

theorem finite_loss_bound {ιf ιi : Type*} [Fintype ιf] [Fintype ιi] (nf : ιf → ℝ) (ni : ιi → ℝ)
    (hnf : ∀ v, 0 ≤ nf v) (hni : ∀ v, 0 ≤ ni v) (H : ℝ) (Pf : ιf → ℝ) (Pi' : ιi → ℝ)
    (logF : ιi → ℝ) (hfin : ∀ v, Pf v ≤ H) (hinf : ∀ v, Pi' v ≤ H + logF v)
    (hglobal : 0 ≤ ∑ v, nf v * (Pf v - H) + ∑ v, ni v * (Pi' v - H)) :
    0 ≤ ∑ v, nf v * (H - Pf v) ∧ ∑ v, nf v * (H - Pf v) ≤ ∑ v, ni v * (Pi' v - H) ∧
      ∑ v, ni v * (Pi' v - H) ≤ ∑ v, ni v * logF v := by
  have h1 : ∑ v, nf v * (H - Pf v) = -∑ v, nf v * (Pf v - H) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (hnf v) (by linarith [hfin v])
  · linarith
  · exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [hinf v]) (hni v)

/-- At a finite place where the tensor is integral the local bound gives `P ≤ H`. -/
theorem local_bound_at_integral_place (H P logF : ℝ) (hloc : P ≤ H + logF) (hint : logF ≤ 0) :
    P ≤ H := by linarith

theorem envelope_limit (r : ℕ → ℝ) (hsub : Subadditive r) (hbdd : BddBelow (Set.range fun n => r n / n)) :
    Filter.Tendsto (fun n => r n / n) Filter.atTop (nhds hsub.lim) :=
  hsub.tendsto_lim hbdd

end ArithmeticTensor
