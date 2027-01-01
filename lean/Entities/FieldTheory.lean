import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Branch T8: statements of the abstract quantum field theory
(note `J-entities/J47`)

* `closure_gives_reciprocity` — §5: with `r₁ = ε₁ + g₁₂ m`, `r₂ = ε₂ + g₂₁ n`, agreement of the two
  orders of addition gives `g₁₂ = g₂₁`.
* `energy_from_increments`, `mixed_difference` — §5, §13: `E = ε₁ n + ε₂ m + g n m` has those
  increments, and `E₁₁ − E₁₀ − E₀₁ + E₀₀ = g`.
* `energy_unbounded_below` — §5: for `g < 0` the energy along `n = m` goes below every bound.
* `connected_four_point` — §7: `D − C₁C₂ = e^{−it(ε₁+ε₂)/ħ}(e^{−igt/ħ} − 1)`.
* `connected_vanishes_without_coupling` — §7: for `g = 0` the connected function is nought.
* `collective_term_bound` — §9.6: `k l ≤ n²/4` for `k + l = n`.
* `form_norms_equivalent` — §9.6: the two-sided bound of the form norms.
* `two_distances` — §11.5: two readings at different separations give the two strengths.
-/

namespace Entities.FieldTheory

theorem closure_gives_reciprocity (ε₁ ε₂ g₁₂ g₂₁ : ℝ)
    (h : ∀ n m : ℕ, (ε₁ + g₁₂ * m) + (ε₂ + g₂₁ * ((n : ℝ) + 1)) = (ε₂ + g₂₁ * n) + (ε₁ + g₁₂ * ((m : ℝ) + 1))) :
    g₁₂ = g₂₁ := by
  have := h 0 0
  simp at this
  linarith

theorem energy_from_increments (ε₁ ε₂ g n m : ℝ) :
    (ε₁ * (n + 1) + ε₂ * m + g * (n + 1) * m) - (ε₁ * n + ε₂ * m + g * n * m) = ε₁ + g * m
    ∧ (ε₁ * n + ε₂ * (m + 1) + g * n * (m + 1)) - (ε₁ * n + ε₂ * m + g * n * m) = ε₂ + g * n := by
  constructor <;> ring

theorem mixed_difference (ε₁ ε₂ g : ℝ) :
    (ε₁ * 1 + ε₂ * 1 + g * 1 * 1) - (ε₁ * 1 + ε₂ * 0 + g * 1 * 0) - (ε₁ * 0 + ε₂ * 1 + g * 0 * 1)
      + (ε₁ * 0 + ε₂ * 0 + g * 0 * 0) = g := by ring

theorem energy_unbounded_below (ε₁ ε₂ g : ℝ) (hg : g < 0) (M : ℝ) :
    ∃ n : ℕ, ε₁ * n + ε₂ * n + g * n * n < M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((|ε₁ + ε₂| + |M| + 1) / (-g)))
  refine ⟨n, ?_⟩
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : (|ε₁ + ε₂| + |M| + 1) / (-g) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hg' : 0 < -g := by linarith
  have h3 : |ε₁ + ε₂| + |M| + 1 < n * (-g) := (div_lt_iff₀ hg').mp hn2
  have h4 : (ε₁ + ε₂) * n ≤ |ε₁ + ε₂| * n :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h5 : -|M| ≤ M := neg_abs_le M
  have hn0 : (0 : ℝ) < n := by linarith
  nlinarith [abs_nonneg (ε₁ + ε₂), abs_nonneg M, mul_pos hn0 hn0]

theorem connected_four_point (ε₁ ε₂ g t ħ : ℝ) :
    Complex.exp (-Complex.I * (t * (ε₁ + ε₂ + g) / ħ : ℝ))
        - Complex.exp (-Complex.I * (t * ε₁ / ħ : ℝ)) * Complex.exp (-Complex.I * (t * ε₂ / ħ : ℝ))
      = Complex.exp (-Complex.I * (t * (ε₁ + ε₂) / ħ : ℝ))
        * (Complex.exp (-Complex.I * (g * t / ħ : ℝ)) - 1) := by
  rw [mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring

theorem connected_vanishes_without_coupling (ε₁ ε₂ t ħ : ℝ) :
    Complex.exp (-Complex.I * (t * (ε₁ + ε₂ + 0) / ħ : ℝ))
        - Complex.exp (-Complex.I * (t * ε₁ / ħ : ℝ)) * Complex.exp (-Complex.I * (t * ε₂ / ħ : ℝ)) = 0 := by
  rw [connected_four_point]
  simp

theorem collective_term_bound (k l n : ℝ) (h : k + l = n) : k * l ≤ n ^ 2 / 4 := by
  subst h
  nlinarith [sq_nonneg (k - l)]

theorem form_norms_equivalent (x q b β : ℝ) (_hx : 0 ≤ x) (hq : 0 ≤ q) (hb0 : 0 ≤ b)
    (hb : b ≤ β * x) (hβ : 0 ≤ β) :
    x + q ≤ x + (q + b) ∧ x + (q + b) ≤ (1 + β) * (x + q) := by
  constructor
  · linarith
  · nlinarith [mul_nonneg hβ hq]

theorem two_distances (γ L r₁ r₂ S₁ S₂ : ℝ) (h1 : S₁ = γ + L * r₁) (h2 : S₂ = γ + L * r₂)
    (hr : r₁ ≠ r₂) :
    L = (S₁ - S₂) / (r₁ - r₂) ∧ γ = (r₁ * S₂ - r₂ * S₁) / (r₁ - r₂) := by
  have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  subst h1 h2
  constructor <;> field_simp <;> ring

end Entities.FieldTheory
