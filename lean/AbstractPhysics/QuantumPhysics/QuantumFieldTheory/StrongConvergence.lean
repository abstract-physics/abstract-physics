import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Strong convergence

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap Finset

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem powers_converge_strongly (A : ℕ → H →L[ℂ] H) (A' : H →L[ℂ] H) (hb : ∀ M, ‖A M‖ ≤ 1)
    (h : ∀ x, Tendsto (fun M => A M x) atTop (𝓝 (A' x))) (k : ℕ) (x : H) :
    Tendsto (fun M => (A M ^ k) x) atTop (𝓝 ((A' ^ k) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ M, (A M ^ (k + 1)) x - (A' ^ (k + 1)) x
        = A M ((A M ^ k) x - (A' ^ k) x) + (A M ((A' ^ k) x) - A' ((A' ^ k) x)) := by
      intro M
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub]
      abel
    rw [tendsto_iff_norm_sub_tendsto_zero] at ih ⊢
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (h ((A' ^ k) x)))
    have hsum := ih.add h2
    rw [add_zero] at hsum
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hsum
    rw [e M]
    calc ‖A M ((A M ^ k) x - (A' ^ k) x) + (A M ((A' ^ k) x) - A' ((A' ^ k) x))‖
        ≤ ‖A M ((A M ^ k) x - (A' ^ k) x)‖ + ‖A M ((A' ^ k) x) - A' ((A' ^ k) x)‖ := norm_add_le _ _
      _ ≤ ‖(A M ^ k) x - (A' ^ k) x‖ + ‖A M ((A' ^ k) x) - A' ((A' ^ k) x)‖ := by
        have := (A M).le_opNorm ((A M ^ k) x - (A' ^ k) x)
        have hn := norm_nonneg ((A M ^ k) x - (A' ^ k) x)
        nlinarith [hb M]

theorem isometries_converge_from_dense (W : ℕ → H → H) (W' : H → H)
    (hi : ∀ M x y, ‖W M x - W M y‖ = ‖x - y‖) (hi' : ∀ x y, ‖W' x - W' y‖ = ‖x - y‖)
    (D : Set H) (hD : Dense D) (h : ∀ y ∈ D, Tendsto (fun M => W M y) atTop (𝓝 (W' y))) (x : H) :
    Tendsto (fun M => W M x) atTop (𝓝 (W' x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.mp (hD x) (ε / 3) (by positivity)
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp (h y hyD) (ε / 3) (by positivity)
  refine ⟨M0, fun M hM => ?_⟩
  have h1 : dist (W M x) (W M y) = dist x y := by rw [dist_eq_norm, dist_eq_norm, hi]
  have h2 : dist (W' y) (W' x) = dist x y := by rw [dist_eq_norm, dist_eq_norm, hi', norm_sub_rev]
  calc dist (W M x) (W' x) ≤ dist (W M x) (W M y) + dist (W M y) (W' y) + dist (W' y) (W' x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [h1, h2]; linarith [hM0 M hM]
    _ = ε := by ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

/-- strong limits of products: left factors bounded, differences act on fixed exact vectors -/
theorem strong_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (A B : ℕ → H →L[ℂ] H) (A' B' : H →L[ℂ] H)
    (c : ℝ) (hA : ∀ M, ‖A M‖ ≤ c) (h1 : ∀ x, Tendsto (fun M => A M x) atTop (𝓝 (A' x)))
    (h2 : ∀ x, Tendsto (fun M => B M x) atTop (𝓝 (B' x))) (x : H) :
    Tendsto (fun M => A M (B M x)) atTop (𝓝 (A' (B' x))) := by
  have k : Tendsto (fun M => A M (B M x - B' x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun M => c * ‖B M x - B' x‖)
    · intro M
      exact ((A M).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA M) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (h2 x)).const_mul c
  have := k.add (h1 (B' x))
  simpa using this

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology Polynomial Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- polynomials of strongly convergent contractions -/
theorem poly_strong (A : ℕ → H →L[ℂ] H) (A' : H →L[ℂ] H) (hb : ∀ M, ‖A M‖ ≤ 1)
    (h : ∀ x, Tendsto (fun M => A M x) atTop (𝓝 (A' x))) (p : ℝ[X]) (x : H) :
    Tendsto (fun M => (aeval (A M) p) x) atTop (𝓝 ((aeval A' p) x)) := by
  simp only [aeval_eq_sum_range, sum_apply, smul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    (powers_converge_strongly A A' hb h k x).const_smul _

theorem cfc_strong (A : ℕ → H →L[ℂ] H) (A' : H →L[ℂ] H) (hb : ∀ M, ‖A M‖ ≤ 1)
    (hs : ∀ M, IsSelfAdjoint (A M)) (hs' : IsSelfAdjoint A')
    (hsp : ∀ M, spectrum ℝ (A M) ⊆ Set.Icc 0 1) (hsp' : spectrum ℝ A' ⊆ Set.Icc 0 1)
    (h : ∀ x, Tendsto (fun M => A M x) atTop (𝓝 (A' x)))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (x : H) :
    Tendsto (fun M => (cfc f (A M)) x) atTop (𝓝 ((cfc f A') x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (4 * (‖x‖ + 1)) with hδ
  have hx : 0 < ‖x‖ + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hδ0
  have key : ∀ B : H →L[ℂ] H, IsSelfAdjoint B → spectrum ℝ B ⊆ Set.Icc 0 1 →
      ‖(cfc f B) x - (aeval B p) x‖ ≤ ε / 4 := by
    intro B hB hsB
    have e : cfc f B - aeval B p = cfc (fun r => f r - p.eval r) B := by
      rw [cfc_sub (a := B) f (fun r => p.eval r) (hf.mono hsB) p.continuous.continuousOn, cfc_polynomial p B hB]
    have hn : ‖cfc f B - aeval B p‖ ≤ δ := by
      rw [e]
      refine norm_cfc_le hδ0.le fun r hr => ?_
      have := hp r (hsB hr)
      rw [Real.norm_eq_abs, abs_sub_comm]; exact this.le
    calc ‖(cfc f B) x - (aeval B p) x‖ = ‖(cfc f B - aeval B p) x‖ := by simp
      _ ≤ δ * ‖x‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ ≤ δ * (‖x‖ + 1) := by gcongr; linarith
      _ = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (poly_strong A A' hb h p x) (ε / 4) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  have h1 := key (A M) (hs M) (hsp M)
  have h2 := key A' hs' hsp'
  have h3 := hN M hM
  rw [dist_eq_norm] at h3 ⊢
  have : (cfc f (A M)) x - (cfc f A') x = ((cfc f (A M)) x - (aeval (A M) p) x)
      + ((aeval (A M) p) x - (aeval A' p) x) - ((cfc f A') x - (aeval A' p) x) := by abel
  rw [this]
  calc _ ≤ ‖((cfc f (A M)) x - (aeval (A M) p) x) + ((aeval (A M) p) x - (aeval A' p) x)‖ + ‖(cfc f A') x - (aeval A' p) x‖ := norm_sub_le _ _
    _ ≤ ‖(cfc f (A M)) x - (aeval (A M) p) x‖ + ‖(aeval (A M) p) x - (aeval A' p) x‖ + ‖(cfc f A') x - (aeval A' p) x‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

/-- the evolution: isometric `U M`, `U'` with `U M ∘ A M = C M + i S M` (real and imaginary parts of `f_t(A M)`) -/
theorem evolution_strong (A : ℕ → H →L[ℂ] H) (A' : H →L[ℂ] H) (hb : ∀ M, ‖A M‖ ≤ 1)
    (hs : ∀ M, IsSelfAdjoint (A M)) (hs' : IsSelfAdjoint A')
    (hsp : ∀ M, spectrum ℝ (A M) ⊆ Set.Icc 0 1) (hsp' : spectrum ℝ A' ⊆ Set.Icc 0 1)
    (h : ∀ x, Tendsto (fun M => A M x) atTop (𝓝 (A' x)))
    (c s : ℝ → ℝ) (hc : ContinuousOn c (Set.Icc 0 1)) (hsn : ContinuousOn s (Set.Icc 0 1))
    (U : ℕ → H →L[ℂ] H) (U' : H →L[ℂ] H) (hi : ∀ M x, ‖U M x‖ = ‖x‖) (hi' : ∀ x, ‖U' x‖ = ‖x‖)
    (hU : ∀ M x, U M (A M x) = cfc c (A M) x + Complex.I • cfc s (A M) x)
    (hU' : ∀ x, U' (A' x) = cfc c A' x + Complex.I • cfc s A' x)
    (hd : DenseRange A') (x : H) : Tendsto (fun M => U M x) atTop (𝓝 (U' x)) := by
  refine AbstractPhysics.QuantumPhysics.QuantumFieldTheory.isometries_converge_from_dense (fun M => U M) U'
    (fun M a b => by rw [← map_sub]; exact hi M _) (fun a b => by rw [← map_sub]; exact hi' _)
    (Set.range A') hd ?_ x
  rintro _ ⟨y, rfl⟩
  have h1 : Tendsto (fun M => U M (A M y)) atTop (𝓝 (U' (A' y))) := by
    simp only [hU, hU']
    exact (cfc_strong A A' hb hs hs' hsp hsp' h c hc y).add
      ((cfc_strong A A' hb hs hs' hsp hsp' h s hsn y).const_smul _)
  have h2 : Tendsto (fun M => U M (A' y - A M y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hi]
    have := (tendsto_const_nhds (x := A' y)).sub (h y)
    simpa using this.norm
  have := h1.add h2
  simpa [← map_add] using this

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

theorem damped_continuous (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ 1) (t : ℝ) :
    Continuous (fun r : ℝ => r * φ (t * (r⁻¹ - 1))) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    have : Tendsto (fun r : ℝ => r * φ (t * (r⁻¹ - 1))) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun r : ℝ => |r|) (fun x => ?_) (by simpa using (continuous_abs.tendsto (0:ℝ)))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (hb _)
    simpa [ContinuousAt] using this
  · exact continuousAt_id.mul (hφ.continuousAt.comp ((continuousAt_const.mul ((continuousAt_inv₀ hr).sub continuousAt_const))))

/-- the two functions of the evolution at the time `t`, real and imaginary part of `f_t` -/
theorem ft_parts (t : ℝ) : ContinuousOn (fun r : ℝ => r * Real.cos (t * (r⁻¹ - 1))) (Set.Icc 0 1)
    ∧ ContinuousOn (fun r : ℝ => r * -Real.sin (t * (r⁻¹ - 1))) (Set.Icc 0 1) :=
  ⟨(damped_continuous _ Real.continuous_cos Real.abs_cos_le_one t).continuousOn,
   (damped_continuous (fun x => -Real.sin x) Real.continuous_sin.neg (by intro x; simpa using Real.abs_sin_le_one x) t).continuousOn⟩

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
