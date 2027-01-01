import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration

/-!
# General self composition

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

/-- M3-T021. The residual of the second principle for a general self-composition `q`. -/
def residualGen {M M' V : Type*} [AddGroup V] (L : M → V) (R : M' → V) (q : M → M') (K : V)
    (X : M) : V := L X + R (q X) - K

/-- M3-T021. The form in an associative algebra is the case `q(X) = X · X`. -/
theorem residual_eq_residualGen {k A V : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] (L R : A →ₗ[k] V) (K : V) (X : A) :
    residual L R K X = residualGen L R (fun Y => Y * Y) K X := rfl

/-- M3-T021. For maps of a set to itself the self-composition is `X ∘ X`. -/
theorem residualGen_comp {W V : Type*} [AddGroup V] (L R : (W → W) → V) (K : V) (X : W → W) :
    residualGen L R (fun Y => Y ∘ Y) K X = L X + R (X ∘ X) - K := rfl

/-- M3-T021. The equation holds exactly when the source is `L(X) + R(q(X))`. -/
theorem residualGen_zero_iff {M M' V : Type*} [AddGroup V] (L : M → V) (R : M' → V)
    (q : M → M') (K : V) (X : M) : residualGen L R q K X = 0 ↔ L X + R (q X) = K := by
  unfold residualGen; exact sub_eq_zero

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- M3-T022. The difference of the residuals at two elements: for any `X` and `H`,
`F(X + H) − F(X) = L(H) + R(X H + H X + H²)`; the source cancels. -/
theorem residual_difference (L R : A →ₗ[k] V) (K : V) (X H : A) :
    residual L R K (X + H) - residual L R K X = L H + R (X * H + H * X + H * H) := by
  unfold residual
  have e : (X + H) * (X + H) = X * X + (X * H + H * X + H * H) := by noncomm_ring
  rw [e, map_add, map_add]; abel

/-- M3-T022. Hence, given one solution `X`, the element `X + H` is a solution for the same
source exactly when `L(H) + R(X H + H X + H²) = 0`. -/
theorem solution_iff_difference (L R : A →ₗ[k] V) (K : V) (X H : A)
    (hX : residual L R K X = 0) :
    residual L R K (X + H) = 0 ↔ L H + R (X * H + H * X + H * H) = 0 := by
  rw [← residual_difference L R K X H, hX, sub_zero]

/-- M3-T022. In the differential realization: if `D B₁ + B₁² = K` and `D B₂ + B₂² = K`, the
difference `E = B₁ − B₂` satisfies the linear equation `D E + B₁ E + E B₂ = 0`. -/
theorem riccati_difference (D : A →+ A) (B₁ B₂ K : A) (h₁ : D B₁ + B₁ * B₁ = K)
    (h₂ : D B₂ + B₂ * B₂ = K) :
    D (B₁ - B₂) + B₁ * (B₁ - B₂) + (B₁ - B₂) * B₂ = 0 := by
  have e : D (B₁ - B₂) + B₁ * (B₁ - B₂) + (B₁ - B₂) * B₂
      = (D B₁ + B₁ * B₁) - (D B₂ + B₂ * B₂) := by
    rw [map_sub]; noncomm_ring
  rw [e, h₁, h₂, sub_self]

/-- M3-T022. Two sources for one element: if `X` solves the equation for `K` and for `K'`,
then `K = K'`. The source is determined by the solution; the content of the principle with a
prescribed source is the restriction it places on `X`. -/
theorem source_unique (L R : A →ₗ[k] V) (K K' : V) (X : A) (h : residual L R K X = 0)
    (h' : residual L R K' X = 0) : K = K' := by
  unfold residual at h h'
  have := sub_eq_zero.1 h
  have := sub_eq_zero.1 h'
  simp_all

end

end AbstractPhysics.AbstractStructure.CoreForms
