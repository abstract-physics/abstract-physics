import Mathlib

/-!
# Discrete generation

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset

/-- One identity for both generations: `D` additive with `D (x y) = D x * y + σ x * D y`.
`σ = id`: the differentiable form `B²`; `σ` = the step, `D` = the difference: the product across one step. -/
theorem generator_identity_twisted {R : Type*} [Ring R] (D σ : R → R)
    (hD : ∀ x y, D (x * y) = D x * y + σ x * D y) (G B : R) (h : D G = B * G) :
    D (D G) = (D B + σ B * B) * G := by
  rw [h, hD, h]; noncomm_ring

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset

/-- (P12, st. 4, one statement for both forms) For an additive `D` with the twisted product rule
`D (x y) = D x · y + σ x · D y`: `D G = B G` gives `D² G = (D B + σ B · B) G`. With `σ = id` this is
the theory's identity; with `σ` the shift and `D` the difference it is the discrete one. -/
theorem twisted_generator_identity {R : Type*} [Ring R] (D σ : R → R)
    (hD : ∀ x y, D (x * y) = D x * y + σ x * D y) (G B : R) (h : D G = B * G) :
    D (D G) = (D B + σ B * B) * G := by
  rw [h, hD, h]; noncomm_ring

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset

variable {α β γ : Type*}

variable {R : Type*} [Ring R]

theorem discrete_generator_identity (G B : ℕ → R) (h : ∀ n, G (n + 1) = (1 + B n) * G n) (n : ℕ) :
    G (n + 2) - 2 • G (n + 1) + G n = (B (n + 1) - B n + B (n + 1) * B n) * G n := by
  rw [h (n + 1), h n]; noncomm_ring

theorem discrete_minus_differentiable (B : ℕ → R) (n : ℕ) :
    (B (n + 1) - B n + B (n + 1) * B n) - (B (n + 1) - B n + B n * B n) = (B (n + 1) - B n) * B n := by
  noncomm_ring

end

end AbstractPhysics.AbstractStructure.Dynamics
