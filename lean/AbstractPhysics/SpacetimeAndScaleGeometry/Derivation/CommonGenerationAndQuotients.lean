import Mathlib
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry

/-!
# Common generation and quotients

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- **The four conditional conclusions on which the common-generation statement of section 13
rests, joined in one statement.** The sizes `d`, `n`, `m` are not related here; that one system
(the two-by-two block) satisfies the hypotheses together is shown in note U08 and is not part of
this statement. Hypotheses, each of
the kind named in note U08:
* a reading space `E` of histories with a closed pointed total set of forward increments
  (Theorem T);
* a direction space `ℝ^d` with a non-zero alternating bilinear operation equivariant under
  every rotation (Theorem X);
* a set `S` of complex `n × n` matrices without common invariant subspace and a self-adjoint
  `Z` commuting with it (Theorem S);
* a traceless reading `x` with `Tr x² ≤ 1` in a block of size `m` (equation (8)).
Conclusions: one history direction, three ordinary directions with the operation a multiple of
the cross product, one central direction, and the reading `Q(x)` with `Tr Q² = 1` and traceless
part `x`. -/
theorem common_generation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (C : Set E) (hclosed : IsClosed C) (hpointed : ∀ v, v ∈ C → -v ∈ C → v = 0)
    (htotal : ∀ v, v ∈ C ∨ -v ∈ C)
    {d : ℕ} (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (halt : ∀ u, B u u = 0) (hne : B ≠ 0)
    (hequi : ∀ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v)
    {n : ℕ} (hn : 0 < n) (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ A ∈ S, ∀ w ∈ W, A *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ = Z) (hcomm : ∀ A ∈ S, A * Z = Z * A)
    {m : ℕ} (hm : 0 < m) (x : Matrix (Fin m) (Fin m) ℝ) (hx : x.trace = 0)
    (h1 : (x * x).trace ≤ 1) :
    Module.finrank ℝ E = 1 ∧
    (∃ h : d = 3, ∃ γ : ℝ, γ ≠ 0 ∧ ∀ u v : Fin 3 → ℝ,
      (h ▸ B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) u v = γ • (u ⨯₃ v)) ∧
    (∃ c : ℝ, Z = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    (let c := Real.sqrt ((1 - (x * x).trace) / m)
     ((x + c • 1) * (x + c • 1)).trace = 1 ∧
       (x + c • (1 : Matrix (Fin m) (Fin m) ℝ)) - (((x + c • 1).trace) / m) • 1 = x) :=
  ⟨theorem_T_finrank C hclosed hpointed htotal, theorem_X B halt hne hequi,
    theorem_S_irreducible hn S hirr Z hZ hcomm, model_inverse hm x hx h1⟩

/-- The count (10): with one history direction, the traceless sector of the two-by-two block
and one central direction, `1 + (2² − 1) + 1 = 5`. -/
theorem common_count : 1 + (2 ^ 2 - 1) + 1 = 5 := by norm_num

/-- **The right inverse of section 13.** The lift `g(s) = e^{2b(s − s₀)} g₀`,
`N(s) = e^{a(s − s₀)} N₀` returns `g₀`, `N₀` on the slice `s = s₀`, for every `a`, `b`; two
lifts with different `b` differ on every other slice when `g₀ ≠ 0`. -/
theorem right_inverse_of_lift (a b s₀ g₀ N₀ : ℝ) :
    Real.exp (2 * b * (s₀ - s₀)) * g₀ = g₀ ∧ Real.exp (a * (s₀ - s₀)) * N₀ = N₀ := by
  simp

theorem lifts_differ_off_the_slice (b b' s s₀ g₀ : ℝ) (hb : b ≠ b') (hs : s ≠ s₀) (hg : g₀ ≠ 0) :
    Real.exp (2 * b * (s - s₀)) * g₀ ≠ Real.exp (2 * b' * (s - s₀)) * g₀ := by
  intro h
  have h1 : Real.exp (2 * b * (s - s₀)) = Real.exp (2 * b' * (s - s₀)) :=
    mul_right_cancel₀ hg h
  have h2 := Real.exp_injective h1
  have h3 : (b - b') * (s - s₀) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact hb (by linarith)
  · exact hs (by linarith)

/-- **Dynamics on the quotient, equation (27), for a family with composition.** Let `P` be a
readout onto its image and `Û` a family of evolutions with `Û (t + s) = Û t ∘ Û s`. A reduced
family `U` with `P ∘ Û t = U t ∘ P` exists exactly under (27), and then it composes in the same
way. -/
theorem quotient_dynamics_family {α β T : Type*} [Add T] (P : α → β) (hP : Function.Surjective P)
    (Uh : T → α → α) (hcomp : ∀ t s g, Uh (t + s) g = Uh t (Uh s g)) :
    (∀ t g₁ g₂, P g₁ = P g₂ → P (Uh t g₁) = P (Uh t g₂)) ↔
      ∃ U : T → β → β, (∀ t g, P (Uh t g) = U t (P g)) ∧ ∀ t s b, U (t + s) b = U t (U s b) := by
  constructor
  · intro h
    refine ⟨fun t b => P (Uh t (Function.surjInv hP b)), ?_, ?_⟩
    · intro t g
      exact h t _ _ (Function.surjInv_eq hP (P g)).symm
    · intro t s b
      show P (Uh (t + s) (Function.surjInv hP b))
        = P (Uh t (Function.surjInv hP (P (Uh s (Function.surjInv hP b)))))
      rw [hcomp]
      exact h t _ _ (Function.surjInv_eq hP _).symm
  · rintro ⟨U, hU, _⟩ t g₁ g₂ h
    rw [hU, hU, h]

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
