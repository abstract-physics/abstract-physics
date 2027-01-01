import Mathlib

/-!
# Low temperature

Node of the theory: `ClassicalPhysics.Thermodynamics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

section

open Finset

/-- P17, statement 5: the least joint weight times the number of levels of the reservoir is at least
the least weight of the system times `exp(-β (Emax - Emin))`. -/
theorem reservoir_spread_bound {ρ : Type*} [Fintype ρ] [Nonempty ρ] (ER : ρ → ℝ) (β Emax Emin pS : ℝ)
    (hβ : 0 ≤ β) (hpS : 0 ≤ pS) (hmax : ∀ r, ER r ≤ Emax) (hmin : ∀ r, Emin ≤ ER r) :
    pS * Real.exp (-β * (Emax - Emin))
      ≤ pS * (Real.exp (-β * Emax) / ∑ r, Real.exp (-β * ER r)) * Fintype.card ρ := by
  have hZ0 : 0 < ∑ r, Real.exp (-β * ER r) := Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ : ∑ r, Real.exp (-β * ER r) ≤ Fintype.card ρ * Real.exp (-β * Emin) := by
    calc ∑ r, Real.exp (-β * ER r) ≤ ∑ _r : ρ, Real.exp (-β * Emin) :=
          Finset.sum_le_sum fun r _ => Real.exp_le_exp.mpr (by nlinarith [hmin r])
      _ = Fintype.card ρ * Real.exp (-β * Emin) := by simp [Finset.sum_const, nsmul_eq_mul]
  have e : Real.exp (-β * (Emax - Emin)) = Real.exp (-β * Emax) / Real.exp (-β * Emin) := by
    rw [← Real.exp_sub]; congr 1; ring
  have key : Real.exp (-β * (Emax - Emin)) ≤ Real.exp (-β * Emax) / (∑ r, Real.exp (-β * ER r)) * Fintype.card ρ := by
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) hZ0]
    nlinarith [Real.exp_pos (-β * Emax), hZ]
  calc pS * Real.exp (-β * (Emax - Emin))
      ≤ pS * (Real.exp (-β * Emax) / (∑ r, Real.exp (-β * ER r)) * Fintype.card ρ) :=
        mul_le_mul_of_nonneg_left key hpS
    _ = _ := by ring

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

section

open Finset

theorem weight_log_ge (p g : ℝ) (hp : 0 ≤ p) (hg : 0 < g) : p - g ≤ p * (Real.log p - Real.log g) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp; exact hg.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hg h)
    rw [Real.log_div hg.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : p * (g / p - 1) = g - p := by field_simp
    rw [h3] at h2
    nlinarith

theorem work_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (p E : ι → ℝ) (E' : κ → ℝ)
    (w : ι → κ → ℝ) (β T Z Z' : ℝ) (hT0 : 0 ≤ T) (hT : β * T = 1)
    (hZ : Z = ∑ a, Real.exp (-β * E a)) (hZ' : Z' = ∑ b, Real.exp (-β * E' b)) (hZ0 : 0 < Z) (hZ0' : 0 < Z')
    (hp : ∀ a, p a = Real.exp (-β * E a) / Z)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = 1) (hcol : ∀ b, ∑ a, w a b = 1) :
    -T * Real.log Z' - -T * Real.log Z ≤ ∑ a, ∑ b, p a * w a b * E' b - ∑ a, p a * E a := by
  set g : κ → ℝ := fun b => Real.exp (-β * E' b) / Z' with hg
  have hp1 : ∑ a, p a = 1 := by simp_rw [hp]; rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  have hg1 : ∑ b, g b = 1 := by simp_rw [hg]; rw [← Finset.sum_div, ← hZ', div_self hZ0'.ne']
  have hp0 : ∀ a, 0 ≤ p a := fun a => by rw [hp]; exact (div_pos (Real.exp_pos _) hZ0).le
  have hg0 : ∀ b, 0 < g b := fun b => div_pos (Real.exp_pos _) hZ0'
  have hlp : ∀ a, Real.log (p a) = -β * E a - Real.log Z := fun a => by
    rw [hp, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
  have hlg : ∀ b, Real.log (g b) = -β * E' b - Real.log Z' := fun b => by
    simp only [hg]; rw [Real.log_div (Real.exp_pos _).ne' hZ0'.ne', Real.log_exp]
  have hsum : ∑ a, ∑ b, w a b * (p a - g b) ≤ ∑ a, ∑ b, w a b * (p a * (Real.log (p a) - Real.log (g b))) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (weight_log_ge (p a) (g b) (hp0 a) (hg0 b)) (hw a b)
  have hL : ∑ a, ∑ b, w a b * (p a - g b) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a, ∑ b, w a b * p a = 1 := by simp_rw [← Finset.sum_mul, hrow, one_mul]; exact hp1
    have h2 : ∑ a, ∑ b, w a b * g b = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, one_mul]; exact hg1
    rw [h1, h2]; ring
  have hR : ∑ a, ∑ b, w a b * (p a * (Real.log (p a) - Real.log (g b)))
      = β * (∑ a, ∑ b, p a * w a b * E' b) - β * ∑ a, p a * E a - Real.log Z + Real.log Z' := by
    have e1 : ∀ a b, w a b * (p a * (Real.log (p a) - Real.log (g b)))
        = β * (p a * w a b * E' b) + w a b * (p a * (-β * E a - Real.log Z + Real.log Z')) := by
      intro a b; rw [hlp, hlg]; ring
    simp_rw [e1, Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul, ← Finset.mul_sum]
    have e2 : ∑ a, p a * (-β * E a - Real.log Z + Real.log Z')
        = -β * ∑ a, p a * E a + (-Real.log Z + Real.log Z') * ∑ a, p a := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, hp1]; ring
  rw [hL, hR] at hsum
  have h := mul_nonneg hT0 hsum
  have e : T * (β * (∑ a, ∑ b, p a * w a b * E' b) - β * ∑ a, p a * E a - Real.log Z + Real.log Z')
      = (β * T) * (∑ a, ∑ b, p a * w a b * E' b) - (β * T) * ∑ a, p a * E a - T * Real.log Z + T * Real.log Z' := by
    ring
  rw [e, hT] at h
  linarith

theorem no_work_at_one_temperature {ι : Type*} [Fintype ι] [Nonempty ι] (p E : ι → ℝ) (w : ι → ι → ℝ) (β : ℝ)
    (hβ : 0 < β) (hp : ∀ a, p a = Real.exp (-β * E a) / ∑ c, Real.exp (-β * E c))
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = 1) (hcol : ∀ b, ∑ a, w a b = 1) :
    0 ≤ ∑ a, ∑ b, p a * w a b * E b - ∑ a, p a * E a := by
  have hZ0 : 0 < ∑ c, Real.exp (-β * E c) := Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have h := work_lower_bound p E E w β (1 / β) _ _ (by positivity) (by field_simp) rfl rfl hZ0 hZ0 hp hw hrow hcol
  linarith

theorem weights_stay_bounded_below {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (p : ι → ℝ) (m : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hp : ∀ j, m ≤ p j) (i : ι) :
    m ≤ ∑ j, A i j * p j := by
  calc m = ∑ j, A i j * m := by rw [← Finset.sum_mul, hrow, one_mul]
    _ ≤ ∑ j, A i j * p j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hA i j)

theorem upper_levels_keep_weight {σ ρ : Type*} [Fintype σ] [Fintype ρ] (A : σ × ρ → σ × ρ → ℝ)
    (p : σ × ρ → ℝ) (m : ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hp : ∀ j, m ≤ p j)
    (B : Finset σ) :
    m * (B.card * Fintype.card ρ) ≤ ∑ s ∈ B, ∑ r : ρ, ∑ j, A (s, r) j * p j := by
  calc m * (B.card * Fintype.card ρ) = ∑ _s ∈ B, ∑ _r : ρ, m := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ s ∈ B, ∑ r : ρ, ∑ j, A (s, r) j * p j :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ => weights_stay_bounded_below A p m hA hrow hp (s, r)

theorem lowest_level_not_reached {σ ρ : Type*} [Fintype σ] [Fintype ρ] [Nonempty ρ] (A : σ × ρ → σ × ρ → ℝ)
    (p : σ × ρ → ℝ) (m : ℝ) (hm : 0 < m) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hp : ∀ j, m ≤ p j) (B : Finset σ) (hB : B.Nonempty) :
    0 < ∑ s ∈ B, ∑ r : ρ, ∑ j, A (s, r) j * p j := by
  refine lt_of_lt_of_le ?_ (upper_levels_keep_weight A p m hA hrow hp B)
  have h1 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h2 : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  positivity

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics
