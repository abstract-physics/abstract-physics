import AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations

/-!
# Field energy

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {R : Type*} [CommRing R]

/-- **EM (16):** twice the skew part of the gradient, `a_i k_j − a_j k_i`, applied to a vector
`v` is `(k × a) × v`: the axial vector of `skw ∇a` is `½ ∇×a`. -/
theorem skew_gradient_axial (k a v : Fin 3 → R) (i : Fin 3) :
    ∑ j, (a i * k j - a j * k i) * v j = ((k ⨯₃ a) ⨯₃ v) i := by
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

/-- (Per wave vector, real symbols: for a complex amplitude apply it to the real and imaginary
parts.) **EM (33), first equality** (without the factor ¼ on both sides): the squared Frobenius
norm of `a_i k_j − a_j k_i` is `2 |k × a|²`; so `‖skw ∇a‖_F² = ½ |∇×a|²`. -/
theorem skew_gradient_norm (k a : Fin 3 → R) :
    ∑ i, ∑ j, (a i * k j - a j * k i) ^ 2 = 2 * ((k ⨯₃ a) ⬝ᵥ (k ⨯₃ a)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **EM (68), the identity:** `∇·(E × B) = B·(∇×E) − E·(∇×B)`, for a mode `E` with symbol
`k₁` and a mode `B` with symbol `k₂` (their product has symbol `k₁ + k₂`). -/
theorem div_cross (k₁ k₂ E B : Fin 3 → R) :
    (k₁ + k₂) ⬝ᵥ (E ⨯₃ B) = B ⬝ᵥ (k₁ ⨯₃ E) - E ⬝ᵥ (k₂ ⨯₃ B) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **EM (68), on solutions:** with `∇×E = −∂ₜB` and `∇×B = κ J + ε κ ∂ₜE` (the values of the
fields and of their derivatives at a point, as independent vectors):
`B·(∇×E) − E·(∇×B) = −B·∂ₜB − κ ε E·∂ₜE − κ E·J`. -/
theorem balance_pointwise (ε κ : R) (E B dE dB cE cB J : Fin 3 → R)
    (hF : cE = -dB) (hA : cB = κ • J + (ε * κ) • dE) :
    B ⬝ᵥ cE - E ⬝ᵥ cB = -(B ⬝ᵥ dB) - κ * ε * (E ⬝ᵥ dE) - κ * (E ⬝ᵥ J) := by
  subst hF hA
  simp [dotProduct, Fin.sum_univ_three]; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {K : Type*} [Field K]

/-- **EM (34):** `(ρ_s/2)|X|² = (ε_s/2)|E|²` with `E = −γ X`, for any value `X`. -/
theorem kinetic_density (ρs γ : K) (X : Fin 3 → K) (hγ : γ ≠ 0) :
    ρs / 2 * (X ⬝ᵥ X) = epsS ρs γ / 2 * ((-(γ • X)) ⬝ᵥ (-(γ • X))) := by
  have : (-(γ • X)) ⬝ᵥ (-(γ • X)) = γ ^ 2 * (X ⬝ᵥ X) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [this]; simp only [epsS]; field_simp

/-- **EM (33), second equality:** `(H/2)|Y|² = |B|²/(2κ)` with `B = γ Y`, for any value `Y`. -/
theorem distortion_density (H γ : K) (Y : Fin 3 → K) (hγ : γ ≠ 0) (hH : H ≠ 0) :
    H / 2 * (Y ⬝ᵥ Y) = ((γ • Y) ⬝ᵥ (γ • Y)) / (2 * kappa γ H) := by
  have : (γ • Y) ⬝ᵥ (γ • Y) = γ ^ 2 * (Y ⬝ᵥ Y) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [this]; simp only [kappa]; field_simp

/-- **EM (70):** `E × B/κ = −H X × Y` with `E = −γ X`, `B = γ Y`, for any values `X`, `Y`. -/
theorem energy_flux (H γ : K) (X Y : Fin 3 → K) (hγ : γ ≠ 0) (hH : H ≠ 0) :
    (1 / kappa γ H) • ((-(γ • X)) ⨯₃ (γ • Y)) = -(H • (X ⨯₃ Y)) := by
  ext i
  fin_cases i <;> simp [kappa, cross_apply] <;> field_simp <;> ring

/-- **EM (35):** the density of EM (7)–(8) in the potential variables, for any values `X`, `Y`,
`a`, `ψ` at a point:
`(ρ_s/2)|X|² − (H/2)|Y|² + γ(−ρψ + C·a + M·Y) = (ε_s/2)|E|² − |B|²/(2κ) − ρΦ + C·A_s + M·B`
with `E = −γX`, `B = γY`, `Φ = γψ`, `A_s = γ a`. -/
theorem density_in_potentials (ρs H γ ψ ρ : K) (X Y a C M : Fin 3 → K)
    (hγ : γ ≠ 0) (hH : H ≠ 0) :
    ρs / 2 * (X ⬝ᵥ X) - H / 2 * (Y ⬝ᵥ Y) + γ * (-(ρ * ψ) + C ⬝ᵥ a + M ⬝ᵥ Y)
      = epsS ρs γ / 2 * ((-(γ • X)) ⬝ᵥ (-(γ • X))) - ((γ • Y) ⬝ᵥ (γ • Y)) / (2 * kappa γ H)
          - ρ * (γ * ψ) + C ⬝ᵥ (γ • a) + M ⬝ᵥ (γ • Y) := by
  rw [kinetic_density ρs γ X hγ, distortion_density H γ Y hγ hH]
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- The density of EM (7)–(8) for values `X`, `Y`, `a`, `ψ` at a point. -/
def lagrangianDensity (ρs H γ ψ ρ : K) (X Y a C M : Fin 3 → K) : K :=
  ρs / 2 * (X ⬝ᵥ X) - H / 2 * (Y ⬝ᵥ Y) + γ * (-(ρ * ψ) + C ⬝ᵥ a + M ⬝ᵥ Y)

/-- **EM (36), (39), (40): the first variation of the density.** Exactly:
`L(X + ε δX, Y + ε δY, a + ε δa, ψ + ε δψ) = L + ε [ρ_s X·δX − H Y·δY + γ(−ρ δψ + C·δa + M·δY)]
+ ε² [(ρ_s/2)|δX|² − (H/2)|δY|²]`. The coefficient of `ε` is the expression `firstVariation` of
`Field/Variation` once `δX`, `δY` are those of a variation `(δa, δψ)` (`genX_linear`,
`genY_linear`). -/
theorem density_expansion (ρs H γ ψ ρ ε δψ : K) (X Y a C M δX δY δa : Fin 3 → K)
    (h2 : (2 : K) ≠ 0) :
    lagrangianDensity ρs H γ (ψ + ε * δψ) ρ (X + ε • δX) (Y + ε • δY) (a + ε • δa) C M
      = lagrangianDensity ρs H γ ψ ρ X Y a C M
        + ε * (ρs * (X ⬝ᵥ δX) - H * (Y ⬝ᵥ δY) + γ * (-(ρ * δψ) + C ⬝ᵥ δa + M ⬝ᵥ δY))
        + ε ^ 2 * (ρs / 2 * (δX ⬝ᵥ δX) - H / 2 * (δY ⬝ᵥ δY)) := by
  simp [lagrangianDensity, dotProduct, Fin.sum_univ_three]; field_simp; ring

/-- **EM (69):** the rate of the energy density `u = (ε/2)|E|² + |B|²/(2κ)` along a family of
values: with `u̇ = ε E·Ė + B·Ḃ/κ` (the product rule, by hand) and EM (68) on solutions,
`κ u̇ + [B·(∇×E) − E·(∇×B)] = −κ E·J`, i.e. `∂ₜu + ∇·P = −E·J_eff` with `P = E × B/κ`. -/
theorem energy_balance (ε κ : K) (E B dE dB cE cB J : Fin 3 → K)
    (hF : cE = -dB) (hA : cB = κ • J + (ε * κ) • dE) :
    κ * (ε * (E ⬝ᵥ dE)) + B ⬝ᵥ dB + (B ⬝ᵥ cE - E ⬝ᵥ cB) = -(κ * (E ⬝ᵥ J)) := by
  rw [balance_pointwise ε κ E B dE dB cE cB J hF hA]; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
