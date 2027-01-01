import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Relabelled transformations

Node of the theory: `SpacetimeAndScaleGeometry.Deformation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Deformation

section

theorem ratio_of_readings (t t₀ f : ℝ → ℝ) (ω ω₀ J I : ℝ) (ht : HasDerivAt t ω I)
    (h₀ : HasDerivAt t₀ ω₀ I) (hf : HasDerivAt f J (t₀ I)) (h : t = f ∘ t₀) : ω = J * ω₀ := by
  have h1 : HasDerivAt t (J * ω₀) I := by
    rw [h]
    exact hf.comp I h₀
  exact ht.unique h1

theorem fixed_iff_relabelled {X : Type*} (U : ℝ → X → X) (c : ℝ) (hc : c ≠ 0) (x : X) :
    (∀ s, U s x = x) ↔ ∀ s, U (c * s) x = x := by
  constructor
  · intro h s
    exact h (c * s)
  · intro h s
    have h1 := h (s / c)
    rwa [mul_div_cancel₀ s hc] at h1

theorem relabelled_composition {X : Type*} (U : ℝ → X → X) (c : ℝ)
    (h : ∀ a b x, U (a + b) x = U a (U b x)) (a b : ℝ) (x : X) :
    U (c * (a + b)) x = U (c * a) (U (c * b) x) := by
  rw [mul_add, h]

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Deformation
