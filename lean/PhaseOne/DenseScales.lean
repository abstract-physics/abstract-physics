import Mathlib

/-!
# The response in the scale recovered from a dense set of scales

Statements of the four papers of phase one: the theory's argument of
the part of the theory on discrete and continuous descriptions, with three further steps (all places with expectations; the limit keeps the bound; the limit is the value at that scale).

* `pointwise_scale_change` — from a loss that does not decrease in the scale and whose ratio to the scale does
  not increase: `0 ≤ L b - L a ≤ (b - a) / a * L a`.
* `mean_scale_change` — the same in the mean over a measure space (all places and samples together): if the
  mean loss at `a` is at most `a * h`, the mean absolute change between `a` and `b` is at most `(b - a) * h`.
* `lipschitz_of_mean_bound` — a family with that bound for every pair is Lipschitz on the positive scales.
* `agree_on_dense_scales` — two Lipschitz families on the positive scales that agree on a dense set of scales
  agree at every positive scale.
* `limit_is_value` — along scales tending to a positive scale the values tend to the value there.
* `limit_exists_from_dense` — in a complete space a Lipschitz family given on a set of scales only has a limit
  along every sequence of that set that converges.
* `extension_keeps_bound` — an extension continuous on the closure keeps the Lipschitz bound.
-/

namespace PhaseOne

open MeasureTheory Filter Topology

theorem pointwise_scale_change (La Lb a b : ℝ) (ha : 0 < a) (hab : a < b) (hmono : La ≤ Lb)
    (hratio : Lb / b ≤ La / a) : 0 ≤ Lb - La ∧ Lb - La ≤ (b - a) / a * La := by
  have hb : 0 < b := ha.trans hab
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  have h1 : Lb ≤ b * (La / a) := by
    have := (div_le_iff₀ hb).mp hratio
    linarith [mul_comm (La / a) b]
  have h2 : b * (La / a) - La = (b - a) / a * La := by field_simp
  linarith

theorem mean_scale_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (La Lb : Ω → ℝ) (a b h : ℝ)
    (ha : 0 < a) (hab : a < b) (hmono : ∀ ω, La ω ≤ Lb ω) (hratio : ∀ ω, Lb ω / b ≤ La ω / a)
    (hIa : Integrable La μ) (hIb : Integrable Lb μ) (hmean : ∫ ω, La ω ∂μ ≤ a * h) :
    ∫ ω, |Lb ω - La ω| ∂μ ≤ (b - a) * h := by
  have hpt : ∀ ω, |Lb ω - La ω| ≤ (b - a) / a * La ω := by
    intro ω
    obtain ⟨h0, h1⟩ := pointwise_scale_change (La ω) (Lb ω) a b ha hab (hmono ω) (hratio ω)
    rw [abs_of_nonneg h0]
    exact h1
  have hI : Integrable (fun ω => (b - a) / a * La ω) μ := hIa.const_mul _
  have step : ∫ ω, |Lb ω - La ω| ∂μ ≤ ∫ ω, (b - a) / a * La ω ∂μ :=
    integral_mono (hIb.sub hIa).abs hI hpt
  rw [integral_const_mul] at step
  have hc : 0 ≤ (b - a) / a := div_nonneg (sub_nonneg.mpr hab.le) ha.le
  have : (b - a) / a * ∫ ω, La ω ∂μ ≤ (b - a) / a * (a * h) := mul_le_mul_of_nonneg_left hmean hc
  have e : (b - a) / a * (a * h) = (b - a) * h := by field_simp
  linarith

theorem lipschitz_of_mean_bound {E : Type*} [PseudoMetricSpace E] (F : ℝ → E) (h : NNReal)
    (hF : ∀ a b : ℝ, 0 < a → a < b → dist (F b) (F a) ≤ (b - a) * h) :
    LipschitzOnWith h F (Set.Ioi 0) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [dist_comm (F x), dist_comm x, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy), mul_comm]
    exact hF x y hx hxy
  · rw [hxy, dist_self, dist_self, mul_zero]
  · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy), mul_comm]
    exact hF y x hy hxy

theorem agree_on_dense_scales {E : Type*} [MetricSpace E] (F G : ℝ → E) (K : NNReal) (S : Set ℝ)
    (hF : LipschitzOnWith K F (Set.Ioi 0)) (hG : LipschitzOnWith K G (Set.Ioi 0)) (hS : S ⊆ Set.Ioi 0)
    (hdense : Set.Ioi (0 : ℝ) ⊆ closure S) (hFG : Set.EqOn F G S) : Set.EqOn F G (Set.Ioi 0) := by
  intro x hx
  have hx' := hdense hx
  by_contra hne
  have hpos : 0 < dist (F x) (G x) := dist_pos.mpr hne
  obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp hx' (dist (F x) (G x) / (2 * (K + 1)))
    (div_pos hpos (by positivity))
  have h1 : dist (F x) (F s) ≤ K * dist x s := hF.dist_le_mul x hx s (hS hs)
  have h2 : dist (G s) (G x) ≤ K * dist s x := hG.dist_le_mul s (hS hs) x hx
  have h3 : dist (F x) (G x) ≤ dist (F x) (F s) + dist (G s) (G x) := by
    have := dist_triangle (F x) (F s) (G x)
    rw [hFG hs] at this ⊢
    exact this
  rw [dist_comm s x] at h2
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have h4 : dist (F x) (G x) ≤ 2 * K * dist x s := by linarith
  have h5 : 2 * (K : ℝ) * dist x s ≤ 2 * K * (dist (F x) (G x) / (2 * (K + 1))) :=
    mul_le_mul_of_nonneg_left hd.le (by positivity)
  have h6 : 2 * (K : ℝ) * (dist (F x) (G x) / (2 * (K + 1))) = (K / (K + 1)) * dist (F x) (G x) := by
    field_simp
  have h7 : (K : ℝ) / (K + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith

theorem limit_is_value {E : Type*} [PseudoMetricSpace E] (F : ℝ → E) (K : NNReal)
    (hF : LipschitzOnWith K F (Set.Ioi 0)) (u : ℕ → ℝ) (x : ℝ) (hu : ∀ n, 0 < u n) (hx : 0 < x)
    (hlim : Tendsto u atTop (𝓝 x)) : Tendsto (fun n => F (u n)) atTop (𝓝 (F x)) := by
  have hc : ContinuousWithinAt F (Set.Ioi 0) x := hF.continuousOn x hx
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hu⟩)

theorem limit_exists_from_dense {E : Type*} [MetricSpace E] [CompleteSpace E] (F : ℝ → E) (K : NNReal)
    (S : Set ℝ) (hF : LipschitzOnWith K F S) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ S) (x : ℝ)
    (hlim : Tendsto u atTop (𝓝 x)) : ∃ y, Tendsto (fun n => F (u n)) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  have hcu : CauchySeq u := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcu (ε / (K + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist (F (u n)) (F (u N)) ≤ K * dist (u n) (u N) := hF.dist_le_mul _ (hu n) _ (hu N)
  have h2 : (K : ℝ) * dist (u n) (u N) ≤ K * (ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left (hN n hn).le K.coe_nonneg
  have h3 : (K : ℝ) * (ε / (K + 1)) < ε := by
    have hK : (0 : ℝ) ≤ K := K.coe_nonneg
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem extension_keeps_bound {E : Type*} [PseudoMetricSpace E] (F : ℝ → E) (K : NNReal) (S : Set ℝ)
    (hF : LipschitzOnWith K F S) (hc : ContinuousOn F (closure S)) : LipschitzOnWith K F (closure S) :=
  hF.closure hc

/-- Existence of the extension: a family that is Lipschitz on a set of scales is the restriction of a family
that is Lipschitz, with the same constant, on the closure of the set. -/
theorem extension_exists {E : Type*} [MetricSpace E] [CompleteSpace E] (F : ℝ → E) (K : NNReal) (S : Set ℝ)
    (hF : LipschitzOnWith K F S) : ∃ G : ℝ → E, LipschitzOnWith K G (closure S) ∧ Set.EqOn G F S := by
  classical
  let P : ℝ → E → Prop := fun x y =>
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => F (u n)) atTop (𝓝 y)
  have hex : ∀ x, x ∈ closure S → ∃ y, P x y := by
    intro x hx
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨y, hy⟩ := limit_exists_from_dense F K S hF u hu x hlim
    exact ⟨y, u, hu, hlim, hy⟩
  have hbound : ∀ x y x' y', P x y → P x' y' → dist y y' ≤ K * dist x x' := by
    rintro x y x' y' ⟨u, hu, hux, huy⟩ ⟨v, hv, hvx, hvy⟩
    have h1 : Tendsto (fun n => dist (F (u n)) (F (v n))) atTop (𝓝 (dist y y')) := huy.dist hvy
    have h2 : Tendsto (fun n => (K : ℝ) * dist (u n) (v n)) atTop (𝓝 (K * dist x x')) :=
      (hux.dist hvx).const_mul _
    exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hF.dist_le_mul _ (hu n) _ (hv n))
  have hself : ∀ x, x ∈ S → P x (F x) := fun x hx =>
    ⟨fun _ => x, fun _ => hx, tendsto_const_nhds, tendsto_const_nhds⟩
  refine ⟨fun x => if hx : x ∈ closure S then Classical.choose (hex x hx) else F x, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    simp only [dif_pos hx, dif_pos hy]
    exact hbound _ _ _ _ (Classical.choose_spec (hex x hx)) (Classical.choose_spec (hex y hy))
  · intro x hx
    have hx' : x ∈ closure S := subset_closure hx
    simp only [dif_pos hx']
    have := hbound _ _ _ _ (Classical.choose_spec (hex x hx')) (hself x hx)
    rw [dist_self, mul_zero] at this
    exact dist_le_zero.mp this

/-- Restriction to the sample scales commutes with a dilation of the scale by an element `c` of a set of
scales closed under multiplication by `c`, and the dilated family has the constant `c` times as large. -/
theorem dilation_lipschitz {E : Type*} [PseudoMetricSpace E] (F : ℝ → E) (K c : NNReal) (hc : 0 < (c : ℝ))
    (hF : LipschitzOnWith K F (Set.Ioi 0)) : LipschitzOnWith (c * K) (fun x => F (c * x)) (Set.Ioi 0) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  have hx' : (c : ℝ) * x ∈ Set.Ioi (0 : ℝ) := mul_pos hc hx
  have hy' : (c : ℝ) * y ∈ Set.Ioi (0 : ℝ) := mul_pos hc hy
  have h := hF.dist_le_mul _ hx' _ hy'
  have e : dist ((c : ℝ) * x) (c * y) = c * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [e] at h
  rw [NNReal.coe_mul]
  linarith [h, mul_assoc (K : ℝ) c (dist x y), mul_comm (K : ℝ) c]

end PhaseOne
