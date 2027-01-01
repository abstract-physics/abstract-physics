import Mathlib
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses

/-!
# Collisions

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

/-- P18.3: occupations of the equilibrium form with equal kept totals are equal. -/
theorem equilibrium_unique {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → ℝ) (hf : ∀ a, 0 < f a)
    (hg : ∀ a, 0 < g a) (φ : κ → ι → ℝ) (c d : κ → ℝ) (hfl : ∀ a, Real.log (f a) = ∑ j, c j * φ j a)
    (hgl : ∀ a, Real.log (g a) = ∑ j, d j * φ j a) (ht : ∀ j, ∑ a, φ j a * f a = ∑ a, φ j a * g a) :
    f = g := by
  have h0 : ∑ a, (f a - g a) * (Real.log (f a) - Real.log (g a)) = 0 := by
    have : ∀ a, (f a - g a) * (Real.log (f a) - Real.log (g a))
        = ∑ j, (c j - d j) * (φ j a * f a - φ j a * g a) := by
      intro a; rw [hfl, hgl, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ht j, sub_self, mul_zero]
  have hn : ∀ a, 0 ≤ (f a - g a) * (Real.log (f a) - Real.log (g a)) := by
    intro a
    rcases le_total (f a) (g a) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.log_le_log (hf a) h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hg a) h])
  funext a
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hn a).mp h0 a (Finset.mem_univ a)
  rcases mul_eq_zero.mp ha with h | h
  · linarith
  · exact Real.log_injOn_pos (hf a) (hg a) (by linarith)

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

variable {ι : Type*} [Fintype ι]

/-- The collision term of the equation for the mean occupations. -/
def collisionTerm (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ) (a : ι) : ℝ :=
  ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b)

theorem sum_swap_within (G : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ a, ∑ b, ∑ c, ∑ d, G b a d c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

theorem sum_swap_pairs (G : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ a, ∑ b, ∑ c, ∑ d, G c d a b := by
  have e : ∀ H : ι → ι → ι → ι → ℝ,
      ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ x : ι × ι, ∑ y : ι × ι, H x.1 x.2 y.1 y.2 := by
    intro H; simp only [Fintype.sum_prod_type]
  rw [e G, e (fun a b c d => G c d a b), Finset.sum_comm]

theorem collision_weak_form (w : ι → ι → ι → ι → ℝ) (f φ : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c) :
    ∑ a, φ a * collisionTerm w f a
      = (1 / 4) * ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * (φ a + φ b - φ c - φ d) := by
  have hA : ∑ a, φ a * collisionTerm w f a
      = ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ a := by
    unfold collisionTerm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  have hB : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ b
      = ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ a := by
    rw [sum_swap_within (fun a b c d => w a b c d * (f c * f d - f a * f b) * φ b)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hs2 b a d c]; ring
  have hC : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ c
      = -∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ a := by
    rw [sum_swap_pairs (fun a b c d => w a b c d * (f c * f d - f a * f b) * φ c)]
    have : ∀ a b c d, w c d a b * (f a * f b - f c * f d) * φ a
        = (-1) * (w a b c d * (f c * f d - f a * f b) * φ a) := by
      intro a b c d; rw [hs1 c d a b]; ring
    simp_rw [this, ← Finset.mul_sum]; ring
  have hD : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ d
      = -∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ a := by
    rw [← hC, sum_swap_within (fun a b c d => w a b c d * (f c * f d - f a * f b) * φ d)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hs2 b a d c]; ring
  have hsplit : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * (φ a + φ b - φ c - φ d)
      = ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ a
        + ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ b
        - ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ c
        - ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * φ d := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hsplit, hB, hC, hD]; ring

theorem collision_keeps (w : ι → ι → ι → ι → ℝ) (f φ : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c)
    (hinv : ∀ a b c d, w a b c d ≠ 0 → φ a + φ b = φ c + φ d) :
    ∑ a, φ a * collisionTerm w f a = 0 := by
  rw [collision_weak_form w f φ hs1 hs2]
  have : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b) * (φ a + φ b - φ c - φ d) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h : w a b c d = 0
    · rw [h]; ring
    · rw [show φ a + φ b - φ c - φ d = 0 by linarith [hinv a b c d h]]; ring
  rw [this]; ring

omit [Fintype ι] in
theorem collision_term_nonpos (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ) (hw : ∀ a b c d, 0 ≤ w a b c d)
    (hf : ∀ a, 0 < f a) (a b c d : ι) :
    w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)) ≤ 0 := by
  have h := current_log_nonneg (f c * f d) (f a * f b) (mul_pos (hf c) (hf d)) (mul_pos (hf a) (hf b))
  rw [Real.log_mul (hf c).ne' (hf d).ne', Real.log_mul (hf a).ne' (hf b).ne'] at h
  have h2 := mul_nonneg (hw a b c d) h
  have e : w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d))
      = -(w a b c d * ((f c * f d - f a * f b)
        * (Real.log (f c) + Real.log (f d) - (Real.log (f a) + Real.log (f b))))) := by ring
  rw [e]; linarith

theorem h_theorem (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c)
    (hw : ∀ a b c d, 0 ≤ w a b c d) (hf : ∀ a, 0 < f a) :
    ∑ a, Real.log (f a) * collisionTerm w f a ≤ 0 := by
  rw [collision_weak_form w f (fun a => Real.log (f a)) hs1 hs2]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  exact Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => Finset.sum_nonpos fun c _ =>
    Finset.sum_nonpos fun d _ => collision_term_nonpos w f hw hf a b c d

theorem h_equality (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ)
    (hs1 : ∀ a b c d, w a b c d = w c d a b) (hs2 : ∀ a b c d, w a b c d = w b a d c)
    (hw : ∀ a b c d, 0 ≤ w a b c d) (hf : ∀ a, 0 < f a)
    (h0 : ∑ a, Real.log (f a) * collisionTerm w f a = 0) (a b c d : ι) (hpos : 0 < w a b c d) :
    f c * f d = f a * f b := by
  rw [collision_weak_form w f (fun a => Real.log (f a)) hs1 hs2] at h0
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)) = 0 := by linarith
  have t := collision_term_nonpos w f hw hf
  have s3 : ∀ a b c, ∑ d, w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)) ≤ 0 :=
    fun a b c => Finset.sum_nonpos fun d _ => t a b c d
  have s2 : ∀ a b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)) ≤ 0 :=
    fun a b => Finset.sum_nonpos fun c _ => s3 a b c
  have s1 : ∀ a, ∑ b, ∑ c, ∑ d, w a b c d * (f c * f d - f a * f b)
      * (Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)) ≤ 0 :=
    fun a => Finset.sum_nonpos fun b _ => s2 a b
  have e1 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ => s1 a).mp h1 a (Finset.mem_univ a)
  have e2 := (Finset.sum_eq_zero_iff_of_nonpos fun b _ => s2 a b).mp e1 b (Finset.mem_univ b)
  have e3 := (Finset.sum_eq_zero_iff_of_nonpos fun c _ => s3 a b c).mp e2 c (Finset.mem_univ c)
  have e4 := (Finset.sum_eq_zero_iff_of_nonpos fun d _ => t a b c d).mp e3 d (Finset.mem_univ d)
  have hX := mul_pos (hf c) (hf d)
  have hY := mul_pos (hf a) (hf b)
  have hl : Real.log (f a) + Real.log (f b) - Real.log (f c) - Real.log (f d)
      = Real.log (f a * f b) - Real.log (f c * f d) := by
    rw [Real.log_mul (hf a).ne' (hf b).ne', Real.log_mul (hf c).ne' (hf d).ne']; ring
  rw [hl, mul_assoc] at e4
  have e5 : (f c * f d - f a * f b) * (Real.log (f a * f b) - Real.log (f c * f d)) = 0 := by
    rcases mul_eq_zero.mp e4 with h | h
    · exact absurd h hpos.ne'
    · exact h
  rcases lt_trichotomy (f c * f d) (f a * f b) with h | h | h
  · have := Real.log_lt_log hX h; nlinarith
  · exact h
  · have := Real.log_lt_log hY h; nlinarith

theorem stationary_of_products_equal (w : ι → ι → ι → ι → ℝ) (f : ι → ℝ)
    (h : ∀ a b c d, w a b c d ≠ 0 → f c * f d = f a * f b) (a : ι) : collisionTerm w f a = 0 := by
  unfold collisionTerm
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases h0 : w a b c d = 0
  · rw [h0]; ring
  · rw [h a b c d h0]; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
