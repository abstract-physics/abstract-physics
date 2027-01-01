import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Reduction of variations

Node of the theory: `SpacetimeAndScaleGeometry.ScaleGeometry`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry

section

variable {U W E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- §11: "The chain rule gives … An ambient stationary solution in the lift image is stationary
under reduction." -/
theorem reduced_stationarity (A : E → ℝ) (I : U → E) (u : U) (A' : E →L[ℝ] ℝ) (I' : U →L[ℝ] E)
    (hA : HasFDerivAt A A' (I u)) (hI : HasFDerivAt I I' u) :
    HasFDerivAt (fun v => A (I v)) (A'.comp I') u ∧
    (A' = 0 → HasFDerivAt (fun v => A (I v)) (0 : U →L[ℝ] ℝ) u) := by
  have h := hA.comp u hI
  refine ⟨h, fun h0 => ?_⟩
  have e : A'.comp I' = 0 := by rw [h0]; simp
  rw [← e]
  exact h

/-- §11: "For the converse, take `Â(u, w) = u² + w` and set `w = 0`. The reduced action is
stationary at `u = 0`, while the ambient `w` derivative remains one." -/
theorem reduction_counterexample :
    HasDerivAt (fun u : ℝ => u ^ 2 + (0 : ℝ)) 0 0 ∧
    HasDerivAt (fun w : ℝ => (0 : ℝ) ^ 2 + w) 1 0 := by
  constructor
  · have h := (hasDerivAt_pow 2 (0 : ℝ)).add_const (0 : ℝ)
    simpa using h
  · have h := (hasDerivAt_id (0 : ℝ)).const_add ((0 : ℝ) ^ 2)
    simpa using h

/-- §11: "If all omitted equations `D_w Â(u, w_*(u)) = 0` are solved differentiably first,
substitution gives `D A_eff = D_u Â + D_w Â D_u w_* = D_u Â`. This suffices for two-way
stationarity on the selected branch." -/
theorem two_way_stationarity_condition (A : U × W → ℝ) (wstar : U → W) (u : U)
    (A' : U × W →L[ℝ] ℝ) (w' : U →L[ℝ] W) (hA : HasFDerivAt A A' (u, wstar u))
    (hw : HasFDerivAt wstar w' u)
    (hom : A'.comp (ContinuousLinearMap.inr ℝ U W) = 0) :
    HasFDerivAt (fun v => A (v, wstar v)) (A'.comp (ContinuousLinearMap.inl ℝ U W)) u ∧
    (A'.comp (ContinuousLinearMap.inl ℝ U W) = 0 ↔ A' = 0) := by
  have hpair : HasFDerivAt (fun v : U => (v, wstar v))
      ((ContinuousLinearMap.id ℝ U).prod w') u := (hasFDerivAt_id u).prodMk hw
  have h := hA.comp u hpair
  have hw0 : ∀ y : W, A' (0, y) = 0 := by
    intro y
    have := congrArg (fun L : W →L[ℝ] ℝ => L y) hom
    simpa using this
  have e : A'.comp ((ContinuousLinearMap.id ℝ U).prod w') = A'.comp (ContinuousLinearMap.inl ℝ U W) := by
    ext η
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply]
    have : ((η, w' η) : U × W) = (η, 0) + (0, w' η) := by simp
    rw [this, map_add, hw0, add_zero]
  refine ⟨by rw [← e]; exact h, ⟨fun h0 => ?_, fun h0 => by rw [h0]; simp⟩⟩
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨x, y⟩ := z
  have hx : A' (x, 0) = 0 := by
    have := congrArg (fun L : U →L[ℝ] ℝ => L x) h0
    simpa using this
  have : ((x, y) : U × W) = (x, 0) + (0, y) := by simp
  rw [this, map_add, hx, hw0]
  simp

/-- §11: "A response factors through `Q₀(r)` exactly when states with identical `r` give the
same response." -/
theorem response_factors_iff {S Rv V : Type} [Nonempty V] (r : S → Rv) (resp : S → V) :
    (∃ Q : Rv → V, ∀ x, resp x = Q (r x)) ↔ ∀ x y, r x = r y → resp x = resp y := by
  constructor
  · rintro ⟨Q, hQ⟩ x y h
    rw [hQ x, hQ y, h]
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ x, r x = v then resp hv.choose else Classical.arbitrary V,
      fun x => ?_⟩
    have hx : ∃ y, r y = r x := ⟨x, rfl⟩
    simp only [hx, dite_true]
    exact h x _ hx.choose_spec.symm

end

end AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry
