import Mathlib.Tactic

/-!
# Temporal factors

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

/-- The factor of a state with itself is one. -/
theorem cocycle_diag {S : Type*} (φ : S → S → ℝ) (hpos : ∀ a b, 0 < φ a b)
    (hc : ∀ a b c, φ c a = φ c b * φ b a) (a : S) : φ a a = 1 := by
  have h := hc a a a
  have hp := hpos a a
  have : φ a a * (φ a a - 1) = 0 := by linarith [h]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 (ne_of_gt hp)
  · linarith

/-- Exchanging the two states gives the reciprocal. -/
theorem cocycle_inv {S : Type*} (φ : S → S → ℝ) (hpos : ∀ a b, 0 < φ a b)
    (hc : ∀ a b c, φ c a = φ c b * φ b a) (a b : S) : φ a b * φ b a = 1 := by
  rw [← hc a b a]
  exact cocycle_diag φ hpos hc a

/-- C4.6 (a): a positive factor that composes is a ratio of values of one function of state. -/
theorem cocycle_is_ratio {S : Type*} (φ : S → S → ℝ) (hpos : ∀ a b, 0 < φ a b)
    (hc : ∀ a b c, φ c a = φ c b * φ b a) (u a b : S) : φ b a = φ b u / φ a u := by
  have h1 := hc a u b
  have h2 := cocycle_inv φ hpos hc u a
  have hne : φ a u ≠ 0 := ne_of_gt (hpos a u)
  rw [eq_div_iff hne, h1, mul_assoc, h2, mul_one]

/-- The converse: a ratio composes. -/
theorem ratio_is_cocycle {S : Type*} (g : S → ℝ) (hg : ∀ a, g a ≠ 0) (a b c : S) :
    g c / g a = g c / g b * (g b / g a) := by
  have := hg a
  have := hg b
  field_simp

/-- The scaling of one state alone, with the normalization, gives the law. -/
theorem one_state_scaling_gives_law (φ : ℝ → ℝ → ℝ)
    (hs : ∀ a w₂ w₁ : ℝ, 0 < a → 0 < w₂ → 0 < w₁ → φ (a * w₂) w₁ = a * φ w₂ w₁)
    (hn : ∀ w : ℝ, 0 < w → φ w w = 1) (w₂ w₁ : ℝ) (h₂ : 0 < w₂) (h₁ : 0 < w₁) :
    φ w₂ w₁ = w₂ / w₁ := by
  have h := hs (w₂ / w₁) w₁ w₁ (div_pos h₂ h₁) h₁ h₁
  rw [hn w₁ h₁, mul_one, div_mul_cancel₀ w₂ (ne_of_gt h₁)] at h
  exact h

/-- C4.7 (b): composing by itself and unchanged by reflection: trivial. -/
theorem even_multiplicative_trivial (J : ℝ → ℝ) (hpos : ∀ q, 0 < J q)
    (hc : ∀ q₁ q₂, J (q₁ + q₂) = J q₁ * J q₂) (he : ∀ q, J (-q) = J q) (q : ℝ) : J q = 1 := by
  have h0 : J 0 = 1 := by
    have h := hc 0 0
    rw [add_zero] at h
    have hp := hpos 0
    have : J 0 * (J 0 - 1) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 (ne_of_gt hp)
    · linarith
  have h := hc q (-q)
  rw [add_neg_cancel, h0, he q] at h
  have hp := hpos q
  have : (J q - 1) * (J q + 1) = 0 := by ring_nf; linarith [h]
  rcases mul_eq_zero.mp this with h1 | h2
  · linarith
  · linarith

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
