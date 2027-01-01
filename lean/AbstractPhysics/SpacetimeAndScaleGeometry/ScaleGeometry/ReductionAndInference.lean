import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reduction and inference

Node of the theory: `SpacetimeAndScaleGeometry.ScaleGeometry`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry

section

/-- §16.1: "This is transitivity of inference." `Hi`, `Di` are the admissible data of branch
`i`, `C` the hypotheses of the earlier derivation and `B` its conclusion. Second clause:
"Covering every physical solution of the original branch also requires surjectivity on the
specified solution space or a right inverse `I` with `P I(D) = D`." -/
theorem route_I_transitivity {Hs Ds : Type} (P : Hs → Ds) (Hi : Set Hs) (Di : Set Ds)
    (C B : Ds → Prop) (h1 : ∀ H ∈ Hi, P H ∈ Di ∧ C (P H)) (h2 : ∀ D ∈ Di, C D → B D) :
    (∀ H ∈ Hi, B (P H)) ∧
    (∀ I : Ds → Hs, (∀ D ∈ Di, P (I D) = D ∧ I D ∈ Hi) → ∀ D ∈ Di, ∃ H ∈ Hi, P H = D ∧ B D) := by
  refine ⟨fun H hH => h2 (P H) (h1 H hH).1 (h1 H hH).2, fun I hI D hD => ?_⟩
  refine ⟨I D, (hI D hD).2, (hI D hD).1, ?_⟩
  have := h1 (I D) (hI D hD).2
  rw [(hI D hD).1] at this
  exact h2 D hD this.2

/-- §16.3: for `g = 1`, `h = 1`, `f = a x` and a rod of coordinate length `L ≥ 0` along `x`:
Route I gives `√(1 + a²) L`, Route II the ambient distance `√(L² + (a L)²)`; they are equal,
and the slopes `a`, `-a` give the same length. -/
theorem first_calculation_both_routes (a L : ℝ) (hL : 0 ≤ L) :
    Real.sqrt (1 + a ^ 2) * L = Real.sqrt (L ^ 2 + (a * L) ^ 2) ∧
    Real.sqrt (L ^ 2 + (a * L) ^ 2) = Real.sqrt (L ^ 2 + (-a * L) ^ 2) := by
  constructor
  · have e : L ^ 2 + (a * L) ^ 2 = (1 + a ^ 2) * L ^ 2 := by ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hL]
  · congr 1
    ring

/-- §17: "`P H₁ = P H₂`, `P Û H₁ ≠ P Û H₂` ⟹ there is no `U` with `P Û = U P` on both
states." -/
theorem no_reduced_evolution_of_distinguishing_pair {Hs Ds : Type} (P : Hs → Ds) (Uh : Hs → Hs)
    (H1 H2 : Hs) (hP : P H1 = P H2) (hne : P (Uh H1) ≠ P (Uh H2)) :
    ¬ ∃ U : Ds → Ds, P (Uh H1) = U (P H1) ∧ P (Uh H2) = U (P H2) := by
  rintro ⟨U, h1, h2⟩
  exact hne (by rw [h1, h2, hP])

end

end AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry
