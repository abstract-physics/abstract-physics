import AbstractPhysics.ClassicalPhysics.Electromagnetism.ForceOnMoment

/-!
# Field momentum

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

/-- The divergence of the stress `T_ij`, from the values of the fields and their derivatives. -/
def stressDivergence (ρs H : ℝ) (X Y : Fin 3 → ℝ) (JX JY : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, (ρs * (JX i j * X j + X i * JX j j - X j * JX j i)
      + H * (JY i j * Y j + Y i * JY j j - Y j * JY j i))

/-- **The balance of momentum of the field.** -/
theorem momentum_balance (ρs H γ ρ : ℝ) (X Y C ρXt : Fin 3 → ℝ) (JX JY : Fin 3 → Fin 3 → ℝ)
    (hX : ρXt = (-H) • curlOf JY + γ • C)
    (hdivY : JY 0 0 + JY 1 1 + JY 2 2 = 0)
    (hdivX : ρs * (JX 0 0 + JX 1 1 + JX 2 2) = -(γ * ρ)) (i : Fin 3) :
    -((ρXt ⨯₃ Y) i) - ρs * (X ⨯₃ curlOf JX) i
      = stressDivergence ρs H X Y JX JY i + γ * ρ * X i - γ * (C ⨯₃ Y) i := by
  subst hX
  fin_cases i <;>
    simp [stressDivergence, cross_apply, curlOf, Fin.sum_univ_three, vecHead, vecTail]
  · linear_combination (-(H * Y 0)) * hdivY + (-(X 0)) * hdivX
  · linear_combination (-(H * Y 1)) * hdivY + (-(X 1)) * hdivX
  · linear_combination (-(H * Y 2)) * hdivY + (-(X 2)) * hdivX

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
