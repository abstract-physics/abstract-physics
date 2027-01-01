import AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations

/-!
# Generator variation

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {R : Type*} [CommRing R]

/-- The first variation of the density of EM (7)–(8) on a field mode `(s, k)` and a variation
mode `(−s, −k)`: EM (36), (39), (40). The sources `ρ`, `C`, `M` are modes with the symbols
`(s, k)` of the field, so that each product with the variation is constant. This is a statement
about densities: a single mode has no finite action integral. -/
def firstVariation (ρs H γ s : R) (k a : Fin 3 → R) (ψ ρ : R) (C M δa : Fin 3 → R) (δψ : R) :
    R :=
  ρs * (genX s k a ψ ⬝ᵥ genX (-s) (-k) δa δψ) - H * (genY k a ⬝ᵥ genY (-k) δa)
    + γ * (-(ρ * δψ) + C ⬝ᵥ δa + M ⬝ᵥ genY (-k) δa)

/-- The coefficient of `δψ`, EM (37): `−ρ_s ∇·X − γ ρ`. -/
def scalarCoefficient (ρs γ s : R) (k a : Fin 3 → R) (ψ ρ : R) : R :=
  -(ρs * (k ⬝ᵥ genX s k a ψ)) - γ * ρ

/-- The coefficient of `δa`, EM (41): `−ρ_s ∂ₜX − H ∇×Y + γ (C + ∇×M)`. -/
def vectorCoefficient (ρs H γ s : R) (k a : Fin 3 → R) (ψ : R) (C M : Fin 3 → R) : Fin 3 → R :=
  -((ρs * s) • genX s k a ψ) - H • (k ⨯₃ genY k a) + γ • (C + k ⨯₃ M)

/-- **EM (37), (41):** the integrations by parts, for a pair of opposite modes. -/
theorem firstVariation_eq (ρs H γ s : R) (k a : Fin 3 → R) (ψ ρ : R) (C M δa : Fin 3 → R)
    (δψ : R) :
    firstVariation ρs H γ s k a ψ ρ C M δa δψ
      = scalarCoefficient ρs γ s k a ψ ρ * δψ + vectorCoefficient ρs H γ s k a ψ C M ⬝ᵥ δa := by
  simp [firstVariation, scalarCoefficient, vectorCoefficient, genX, genY, cross_apply, dotProduct,
    Fin.sum_univ_three, vecHead, vecTail]
  ring

/-- **EM (38), (42):** the first variation vanishes for every variation if and only if the two
Euler–Lagrange expressions vanish. -/
theorem stationary_iff (ρs H γ s : R) (k a : Fin 3 → R) (ψ ρ : R) (C M : Fin 3 → R) :
    (∀ (δa : Fin 3 → R) (δψ : R), firstVariation ρs H γ s k a ψ ρ C M δa δψ = 0)
      ↔ scalarCoefficient ρs γ s k a ψ ρ = 0 ∧ vectorCoefficient ρs H γ s k a ψ C M = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 1
      rw [firstVariation_eq] at this
      simpa using this
    · ext i
      have := h (Pi.single i 1) 0
      rw [firstVariation_eq] at this
      simpa using this
  · rintro ⟨h1, h2⟩ δa δψ
    rw [firstVariation_eq, h1, h2]
    simp

/-- (Auxiliary; it is the commutativity of the scalar product.) The quadratic part of the density
is symmetric under exchange of the field mode and the variation mode. -/
theorem quadratic_part_symmetric (ρs H s : R) (k a δa : Fin 3 → R) (ψ δψ : R) :
    ρs * (genX s k a ψ ⬝ᵥ genX (-s) (-k) δa δψ) - H * (genY k a ⬝ᵥ genY (-k) δa)
      = ρs * (genX (-s) (-k) δa δψ ⬝ᵥ genX s k a ψ) - H * (genY (-k) δa ⬝ᵥ genY k a) := by
  simp [genX, genY, cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- The first variation for a variation mode with its own symbols `(s', k')`. -/
def firstVariationGeneral (ρs H γ s s' : R) (k k' a : Fin 3 → R) (ψ ρ : R) (C M δa : Fin 3 → R)
    (δψ : R) : R :=
  ρs * (genX s k a ψ ⬝ᵥ genX s' k' δa δψ) - H * (genY k a ⬝ᵥ genY k' δa)
    + γ * (-(ρ * δψ) + C ⬝ᵥ δa + M ⬝ᵥ genY k' δa)

/-- **EM (37), (41) with the boundary terms.** For a variation mode with symbols `(s', k')` the
first variation is the Euler–Lagrange part plus a time derivative and a divergence (the
symbols `s + s'` and `k + k'` are those of `∂ₜ` and `∇` acting on the product):
`∂ₜ[ρ_s X·δa] + ∇·[ρ_s δψ X + H Y×δa − γ M×δa]`. These are the terms that the integrations by
parts of EM (37), (41) discard under "compactly supported variations (or boundary data making
integration-by-parts terms vanish)". For opposite symbols they vanish identically
(`firstVariation_eq`). -/
theorem firstVariationGeneral_eq (ρs H γ s s' : R) (k k' a : Fin 3 → R) (ψ ρ : R)
    (C M δa : Fin 3 → R) (δψ : R) :
    firstVariationGeneral ρs H γ s s' k k' a ψ ρ C M δa δψ
      = scalarCoefficient ρs γ s k a ψ ρ * δψ + vectorCoefficient ρs H γ s k a ψ C M ⬝ᵥ δa
        + (s + s') * (ρs * (genX s k a ψ ⬝ᵥ δa))
        + (k + k') ⬝ᵥ ((ρs * δψ) • genX s k a ψ + H • (genY k a ⨯₃ δa) - γ • (M ⨯₃ δa)) := by
  simp [firstVariationGeneral, scalarCoefficient, vectorCoefficient, genX, genY, cross_apply,
    dotProduct, Fin.sum_univ_three, vecHead, vecTail]
  ring

/-- **EM (24), as written:** with a free change `Δψ` of the scalar and `a ↦ a + ∇ζ`, the
interaction changes by `γ[−ρ Δψ + C·∇ζ]`, which for a conserved source (EM (23)) is
`−γ ρ (Δψ + ∂ₜζ)` (source mode `(s, k)`, `ζ` with the opposite symbols): it vanishes for
`Δψ = −∂ₜζ`, EM (25). -/
theorem interaction_change_as_written (γ s ρ ζ Δψ : R) (k C : Fin 3 → R)
    (h : s * ρ + k ⬝ᵥ C = 0) :
    γ * (-(ρ * Δψ) + C ⬝ᵥ (ζ • (-k))) = -(γ * ρ * (Δψ + (-s) * ζ)) := by
  simp only [dotProduct, Fin.sum_univ_three] at h ⊢
  simp
  linear_combination (-(γ * ζ)) * h

/-- EM (24) with EM (25) already inserted: under `a ↦ a + ∇ζ`, `ψ ↦ ψ − ∂ₜζ` the interaction density EM (8) changes by
`γ [ρ ∂ₜζ + C·∇ζ]` (the moment term does not change, `∇×∇ζ = 0`). On a source mode `(s, k)`
and a mode `ζ` with the opposite symbols this is `−γ ζ (∂ₜρ + ∇·C)`: it vanishes for a conserved
source. -/
theorem interaction_change (γ s ρ ζ : R) (k C M : Fin 3 → R) :
    γ * (-(ρ * (-((-s) * ζ))) + C ⬝ᵥ (ζ • (-k)) + M ⬝ᵥ ((-k) ⨯₃ (ζ • (-k))))
      = -(γ * ζ * (s * ρ + k ⬝ᵥ C)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- EM (24)–(25): for a conserved source (`∂ₜρ + ∇·C = 0`) the interaction is unchanged. -/
theorem interaction_invariant (γ s ρ ζ : R) (k C M : Fin 3 → R) (h : s * ρ + k ⬝ᵥ C = 0) :
    γ * (-(ρ * (-((-s) * ζ))) + C ⬝ᵥ (ζ • (-k)) + M ⬝ᵥ ((-k) ⨯₃ (ζ • (-k)))) = 0 := by
  rw [interaction_change, h]; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
