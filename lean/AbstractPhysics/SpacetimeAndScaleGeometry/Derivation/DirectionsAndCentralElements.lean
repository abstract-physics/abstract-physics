import Mathlib.Tactic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Directions and central elements

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- **Theorem T.** Let `C` be closed, with `v ∈ C` and `−v ∈ C` only for `v = 0`, and with
`v ∈ C` or `−v ∈ C` for every `v`. Then any two vectors are linearly dependent: the space has
at most one direction. (Convexity and the cone property are not needed.) -/
theorem history_space_one_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hclosed : IsClosed C) (hpointed : ∀ v, v ∈ C → -v ∈ C → v = 0)
    (htotal : ∀ v, v ∈ C ∨ -v ∈ C) (u w : E) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • w = 0 := by
  set γ : ℝ → E := fun x => Real.cos (Real.pi * x) • u + Real.sin (Real.pi * x) • w with hγdef
  have hγ : Continuous γ := by
    have h1 : Continuous fun x : ℝ => Real.cos (Real.pi * x) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have h2 : Continuous fun x : ℝ => Real.sin (Real.pi * x) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact (h1.smul continuous_const).add (h2.smul continuous_const)
  have h0 : γ 0 = u := by simp [hγdef]
  have h1 : γ 1 = -u := by simp [hγdef]
  have hpre : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  have ht : IsClosed (γ ⁻¹' C) := hclosed.preimage hγ
  have ht' : IsClosed ((fun x => -γ x) ⁻¹' C) := hclosed.preimage hγ.neg
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' C ∪ (fun x => -γ x) ⁻¹' C := fun x _ => htotal (γ x)
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have key : (Set.Icc (0 : ℝ) 1 ∩ (γ ⁻¹' C ∩ (fun x => -γ x) ⁻¹' C)).Nonempty := by
    rcases htotal u with hu | hu
    · refine (isPreconnected_closed_iff.mp hpre) _ _ ht ht' hcover ⟨0, m0, ?_⟩ ⟨1, m1, ?_⟩
      · show γ 0 ∈ C
        rw [h0]; exact hu
      · show -γ 1 ∈ C
        rw [h1, neg_neg]; exact hu
    · refine (isPreconnected_closed_iff.mp hpre) _ _ ht ht' hcover ⟨1, m1, ?_⟩ ⟨0, m0, ?_⟩
      · show γ 1 ∈ C
        rw [h1]; exact hu
      · show -γ 0 ∈ C
        rw [h0]; exact hu
  obtain ⟨x, _, hx1, hx2⟩ := key
  have hz : γ x = 0 := hpointed _ hx1 hx2
  refine ⟨Real.cos (Real.pi * x), Real.sin (Real.pi * x), ?_, hz⟩
  by_contra h
  push Not at h
  have hs := Real.cos_sq_add_sin_sq (Real.pi * x)
  rw [h.1, h.2] at hs
  norm_num at hs

/-- The lexicographic cone of the plane, `x > 0` or (`x = 0` and `y ≥ 0`): it satisfies both
conditions (4), and it is not closed: the points `(1/(n+1), −1)` lie in it and `(0, −1)` does
not. -/
theorem lexicographic_cone :
    (∀ x y : ℝ, (x > 0 ∨ (x = 0 ∧ y ≥ 0)) → (-x > 0 ∨ (-x = 0 ∧ -y ≥ 0)) → x = 0 ∧ y = 0) ∧
    (∀ x y : ℝ, (x > 0 ∨ (x = 0 ∧ y ≥ 0)) ∨ (-x > 0 ∨ (-x = 0 ∧ -y ≥ 0))) ∧
    (∀ n : ℕ, (1 / ((n : ℝ) + 1) > 0 ∨ (1 / ((n : ℝ) + 1) = 0 ∧ (-1 : ℝ) ≥ 0))) ∧
    ¬ ((0 : ℝ) > 0 ∨ ((0 : ℝ) = 0 ∧ (-1 : ℝ) ≥ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y (h | ⟨h, hy⟩) (h' | ⟨h', hy'⟩)
    · linarith
    · linarith
    · linarith
    · exact ⟨h, by linarith⟩
  · intro x y
    rcases lt_trichotomy x 0 with h | h | h
    · right; left; linarith
    · rcases le_total 0 y with hy | hy
      · left; right; exact ⟨h, hy⟩
      · right; right; exact ⟨by linarith, by linarith⟩
    · left; left; exact h
  · intro n
    left
    positivity
  · rintro (h | ⟨_, h⟩) <;> linarith

/-- **Theorem X, first step.** If a map `B` satisfies `B(−u, −v) = B(u, v)` (bilinearity) and is
equivariant under the half turn `R = diag(−1, −1, 1)` in the plane of `e₀, e₁`, then
`B(e₀, e₁)` has no component in that plane. -/
theorem halfturn_excludes_plane (b : Fin 3 → ℝ)
    (h : ![-(b 0), -(b 1), b 2] = b) : b 0 = 0 ∧ b 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> linarith

/-- **Theorem X, first step, for a map.** Let `B` be any map with `B(−u, −v) = B(u, v)` for all
`u, v` (as for a bilinear map) that is equivariant under the half turn `R = diag(−1, −1, 1)`:
`B(Ru, Rv) = R B(u, v)`. Then `B(e₀, e₁)` has no component along `e₀` and `e₁`. -/
theorem halfturn_step (B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hneg : ∀ u v, B (-u) (-v) = B u v)
    (hequi : ∀ u v, B (fun i => ![-(u 0), -(u 1), u 2] i) (fun i => ![-(v 0), -(v 1), v 2] i)
      = fun i => ![-(B u v 0), -(B u v 1), B u v 2] i) :
    B ![1, 0, 0] ![0, 1, 0] 0 = 0 ∧ B ![1, 0, 0] ![0, 1, 0] 1 = 0 := by
  have h := hequi ![1, 0, 0] ![0, 1, 0]
  have e1 : (fun i => ![-((![1, 0, 0] : Fin 3 → ℝ) 0), -((![1, 0, 0] : Fin 3 → ℝ) 1),
      (![1, 0, 0] : Fin 3 → ℝ) 2] i) = -(![1, 0, 0] : Fin 3 → ℝ) := by
    funext i; fin_cases i <;> simp
  have e2 : (fun i => ![-((![0, 1, 0] : Fin 3 → ℝ) 0), -((![0, 1, 0] : Fin 3 → ℝ) 1),
      (![0, 1, 0] : Fin 3 → ℝ) 2] i) = -(![0, 1, 0] : Fin 3 → ℝ) := by
    funext i; fin_cases i <;> simp
  rw [e1, e2, hneg] at h
  exact halfturn_excludes_plane _ (by
    funext i
    have hi := congrFun h i
    fin_cases i <;> simpa using hi.symm)

/-- **Theorem X, dimension two.** The same argument with the half turn `−1` of the plane: the
value is fixed by `−1`, hence zero. -/
theorem plane_alternating_zero (b : Fin 2 → ℝ) (h : -b = b) : b = 0 := by
  have h2 : (2 : ℝ) • b = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Theorem X, dimension at least four.** A vector of a plane that is fixed by the quarter
turn of that plane is zero: the output cannot have a component in the complement of the pair. -/
theorem complement_rotation_fixes_zero (x y : ℝ) (h1 : -y = x) (h2 : x = y) : x = 0 ∧ y = 0 := by
  constructor <;> linarith

/-- **Theorem X, dimension three.** The cross product is equivariant under the rotations, in the
infinitesimal form: for every skew matrix with axial vector `l`,
`(l × u) × v + u × (l × v) = l × (u × v)`. -/
theorem cross_infinitesimally_equivariant (l u v : Fin 3 → ℝ) :
    (l ⨯₃ u) ⨯₃ v + u ⨯₃ (l ⨯₃ v) = l ⨯₃ (u ⨯₃ v) := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Equation (9): `n² − 1 = 3` exactly for `n = 2`. -/
theorem block_dimension_three (n : ℕ) : n ^ 2 - 1 = 3 ↔ n = 2 := by
  constructor
  · intro h
    have h4 : n ^ 2 = 4 := by omega
    have : n ≤ 2 := by nlinarith
    interval_cases n <;> simp_all
  · rintro rfl
    norm_num

/-- **Theorem S.** A complex matrix that commutes with every matrix of the full block is a
multiple of the identity. -/
theorem central_element_is_scalar {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, Commute A Z) :
    ∃ c : ℂ, Z = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hmem : Z ∈ Set.range (Matrix.scalar (Fin n)) :=
    Matrix.mem_range_scalar_of_commute_single (fun i j _ => h _)
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, by simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- Equation (6): a self-adjoint multiple of the identity (in a block of positive size) has a
real coefficient. -/
theorem central_selfadjoint_real {n : ℕ} (hn : 0 < n) (c : ℂ)
    (h : (c • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = c • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (starRingEnd ℂ) c = c := by
  have h0 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa [Matrix.conjTranspose_apply] using h0

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
