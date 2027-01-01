import Mathlib
import AbstractPhysics.AbstractStructure.QuantumTheory.Labels

/-!
# Spectral criteria

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open Filter Topology MeasureTheory

open scoped InnerProductSpace ComplexInnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The weight of a vector on a closed subspace (for the point subspace: its atomic weight) and on the
orthogonal complement add to its squared norm. -/
theorem weight_decomposition (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    ‖ψ‖ ^ 2 = ‖K.starProjection ψ‖ ^ 2 + ‖ψ - K.starProjection ψ‖ ^ 2 := by
  have hm : K.starProjection ψ ∈ K := Submodule.starProjection_apply_mem K ψ
  have h : ⟪K.starProjection ψ, ψ - K.starProjection ψ⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal hm (K.sub_starProjection_mem_orthogonal ψ)
  have e : ψ = K.starProjection ψ + (ψ - K.starProjection ψ) := by abel
  conv_lhs => rw [e]
  rw [norm_add_sq (𝕜 := 𝕜), h]
  simp

/-- The criterion for two coexisting parts: both a subspace and its orthogonal complement are non-zero
exactly when some unit vector has a weight strictly between nought and one on the subspace. -/
theorem mixed_iff_partial_weight (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    (K ≠ ⊥ ∧ Kᗮ ≠ ⊥) ↔
      ∃ ψ : E, ‖ψ‖ = 1 ∧ 0 < ‖K.starProjection ψ‖ ^ 2 ∧ ‖K.starProjection ψ‖ ^ 2 < 1 := by
  constructor
  · rintro ⟨hK, hKo⟩
    obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
    have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    set u₁ : E := ((‖u‖⁻¹ : ℝ) : 𝕜) • u with hu₁
    set v₁ : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v with hv₁
    have hu₁K : u₁ ∈ K := K.smul_mem _ huK
    have hv₁K : v₁ ∈ Kᗮ := Kᗮ.smul_mem _ hvK
    have nu : ‖u₁‖ = 1 := by
      rw [hu₁, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hun]
    have nv : ‖v₁‖ = 1 := by
      rw [hv₁, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
    have hort : ⟪u₁, v₁⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal hu₁K hv₁K
    set c : ℝ := (Real.sqrt 2)⁻¹ with hc
    have hc2 : c ^ 2 = 1 / 2 := by
      rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hproj : K.starProjection ((c : 𝕜) • (u₁ + v₁)) = (c : 𝕜) • u₁ := by
      have hv0' : K.starProjection v₁ = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using hv₁K)
      rw [map_smul, map_add, Submodule.starProjection_eq_self_iff.mpr hu₁K, hv0', add_zero]
    refine ⟨(c : 𝕜) • (u₁ + v₁), ?_, ?_, ?_⟩
    · have h2 : ‖u₁ + v₁‖ ^ 2 = 2 := by
        rw [norm_add_sq (𝕜 := 𝕜), hort, nu, nv]; simp; norm_num
      have h3 : ‖(c : 𝕜) • (u₁ + v₁)‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs, hc2, h2]; norm_num
      have hnn : 0 ≤ ‖(c : 𝕜) • (u₁ + v₁)‖ := norm_nonneg _
      nlinarith [h3]
    · rw [hproj, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs, hc2, nu]
      norm_num
    · rw [hproj, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs, hc2, nu]
      norm_num
  · rintro ⟨ψ, hψ, hpos, hlt⟩
    have hdec := weight_decomposition K ψ
    rw [hψ] at hdec
    constructor
    · rintro rfl
      have hm : (⊥ : Submodule 𝕜 E).starProjection ψ ∈ (⊥ : Submodule 𝕜 E) :=
        Submodule.starProjection_apply_mem _ ψ
      rw [Submodule.mem_bot] at hm
      rw [hm] at hpos
      simp at hpos
    · intro hKo
      have hm := K.sub_starProjection_mem_orthogonal ψ
      rw [hKo, Submodule.mem_bot] at hm
      rw [hm] at hdec
      simp at hdec
      linarith

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open Filter Topology MeasureTheory

open scoped InnerProductSpace ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pure point type: every vector has all its weight on the subspace exactly when the orthogonal
complement is nought. -/
theorem all_weight_iff (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    (∀ ψ : E, ‖K.starProjection ψ‖ = ‖ψ‖) ↔ Kᗮ = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz : K.starProjection v = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using hv)
    have := h v
    rw [hz, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  · intro h ψ
    have hm := K.sub_starProjection_mem_orthogonal ψ
    rw [h, Submodule.mem_bot, sub_eq_zero] at hm
    rw [← hm]

/-- Pure continuous type: no vector has weight on the subspace exactly when the subspace is nought. -/
theorem no_weight_iff (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    (∀ ψ : E, K.starProjection ψ = 0) ↔ K = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [← Submodule.starProjection_eq_self_iff.mpr hv, h v]
  · rintro rfl ψ
    have hm : (⊥ : Submodule ℂ E).starProjection ψ ∈ (⊥ : Submodule ℂ E) :=
      Submodule.starProjection_apply_mem _ ψ
    simpa using hm

/-- The weights of a vector on unit eigenvectors of a symmetric operator at pairwise different real
levels add to at most its squared norm (with the earlier `different_labels_orthogonal`). -/
theorem atomic_weights_le {ι : Type*} (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (e : ι → E) (a : ι → ℝ)
    (ha : Function.Injective a) (he : ∀ i, T (e i) = (a i : ℂ) • e i) (hn : ∀ i, ‖e i‖ = 1)
    (s : Finset ι) (ψ : E) : ∑ i ∈ s, ‖inner ℂ (e i) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have ho : Orthonormal ℂ e := by
    refine ⟨hn, fun i j hij => ?_⟩
    exact AbstractPhysics.AbstractStructure.QuantumTheory.different_labels_orthogonal T hT (e i) (e j) (a i) (a j) (he i) (he j)
      (fun h => hij (ha h))
  exact ho.sum_inner_products_le ψ

/-- Hence at most `n` levels carry a weight of at least `1 / n` of a unit vector. -/
theorem heavy_levels_card {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i ≤ 1) (n : ℕ) (hn : 0 < n) :
    (s.filter (fun i => 1 / (n : ℝ) ≤ w i)).card ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((s.filter (fun i => 1 / (n : ℝ) ≤ w i)).card : ℝ) * (1 / n)
      ≤ ∑ i ∈ s.filter (fun i => 1 / (n : ℝ) ≤ w i), w i := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun i hi => (Finset.mem_filter.mp hi).2)
  have h2 : ∑ i ∈ s.filter (fun i => 1 / (n : ℝ) ≤ w i), w i ≤ ∑ i ∈ s, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hw i hi)
  have h3 : ((s.filter (fun i => 1 / (n : ℝ) ≤ w i)).card : ℝ) * (1 / n) ≤ 1 := by linarith
  have h4 : ((s.filter (fun i => 1 / (n : ℝ) ≤ w i)).card : ℝ) ≤ n := by
    rw [mul_one_div, div_le_one hn'] at h3
    exact h3
  exact_mod_cast h4

/-- For a symmetric operator the map `ψ ↦ T ψ − i ψ` carries the graph norm to the norm:
`‖T ψ − i ψ‖² = ‖T ψ‖² + ‖ψ‖²`. -/
theorem graph_norm_identity (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (ψ : E) :
    ‖T ψ - Complex.I • ψ‖ ^ 2 = ‖T ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
  have hreal : (⟪T ψ, ψ⟫_ℂ).im = 0 := by
    have h := hT ψ ψ
    have h2 : (starRingEnd ℂ) ⟪T ψ, ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := inner_conj_symm ψ (T ψ)
    have h3 : (starRingEnd ℂ) ⟪T ψ, ψ⟫_ℂ = ⟪T ψ, ψ⟫_ℂ := by rw [h2, ← h]
    exact Complex.conj_eq_iff_im.mp h3
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  simp only [Complex.norm_I, one_mul]
  have : (Complex.I * ⟪T ψ, ψ⟫_ℂ).re = 0 := by
    simp [Complex.mul_re, hreal]
  rw [RCLike.re_eq_complex_re, this]
  ring

/-- The same on a domain: for a linear map `T` defined on a subspace `D` only (an unbounded operator
with its domain) and symmetric there, `‖T ψ − i ψ‖² = ‖T ψ‖² + ‖ψ‖²` for `ψ` in `D`. -/
theorem graph_norm_identity_on_domain (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (hT : ∀ x y : D, ⟪T x, (y : E)⟫_ℂ = ⟪(x : E), T y⟫_ℂ) (ψ : D) :
    ‖T ψ - Complex.I • (ψ : E)‖ ^ 2 = ‖T ψ‖ ^ 2 + ‖(ψ : E)‖ ^ 2 := by
  have hreal : (⟪T ψ, (ψ : E)⟫_ℂ).im = 0 := by
    have h := hT ψ ψ
    have h2 : (starRingEnd ℂ) ⟪T ψ, (ψ : E)⟫_ℂ = ⟪(ψ : E), T ψ⟫_ℂ := inner_conj_symm (ψ : E) (T ψ)
    have h3 : (starRingEnd ℂ) ⟪T ψ, (ψ : E)⟫_ℂ = ⟪T ψ, (ψ : E)⟫_ℂ := by rw [h2, ← h]
    exact Complex.conj_eq_iff_im.mp h3
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  simp only [Complex.norm_I, one_mul]
  have : (Complex.I * ⟪T ψ, (ψ : E)⟫_ℂ).re = 0 := by
    simp [Complex.mul_re, hreal]
  rw [RCLike.re_eq_complex_re, this]
  ring

/-- A totally bounded set is approximated uniformly by a subspace of finite dimension. -/
theorem finite_approximation_of_totallyBounded (B : Set E) (hB : TotallyBounded B) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ V : Submodule ℂ E, ∃ _ : FiniteDimensional ℂ V, ∀ ψ ∈ B, ‖ψ - V.starProjection ψ‖ ≤ ε := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hB ε hε
  have : FiniteDimensional ℂ (Submodule.span ℂ t) := FiniteDimensional.span_of_finite ℂ ht
  refine ⟨Submodule.span ℂ t, inferInstance, fun ψ hψ => ?_⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hcov hψ)
  rw [Submodule.starProjection_minimal]
  have hy' : y ∈ Submodule.span ℂ t := Submodule.subset_span hy
  calc (⨅ x : Submodule.span ℂ t, ‖ψ - x‖) ≤ ‖ψ - (⟨y, hy'⟩ : Submodule.span ℂ t)‖ :=
        ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ _
    _ ≤ ε := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hd).le

/-- Conversely a bounded set approximated uniformly by subspaces of finite dimension is totally
bounded. -/
theorem totallyBounded_of_finite_approximation (B : Set E) (hb : Bornology.IsBounded B)
    (h : ∀ ε > 0, ∃ V : Submodule ℂ E, ∃ _ : FiniteDimensional ℂ V,
      ∀ ψ ∈ B, ‖ψ - V.starProjection ψ‖ ≤ ε) : TotallyBounded B := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨V, hV, hVB⟩ := h (ε / 3) (by positivity)
  -- the projected image, in the finite-dimensional space `V`, is bounded hence totally bounded
  set S : Set V := (fun ψ => V.orthogonalProjectionOnto ψ) '' B with hS
  have hSb : Bornology.IsBounded S :=
    V.orthogonalProjectionOnto.lipschitzWith.isBounded_image hb
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hSt : TotallyBounded S :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hSb.closure).totallyBounded.subset
      subset_closure
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hSt (ε / 3) (by positivity)
  refine ⟨(fun v : V => (v : E)) '' t, ht.image _, fun ψ hψ => ?_⟩
  have hmem : V.orthogonalProjectionOnto ψ ∈ S := ⟨ψ, hψ, rfl⟩
  obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.mp (hcov hmem)
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨(v : E), ⟨v, hv, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 := hVB ψ hψ
  have h2 : ‖V.starProjection ψ - (v : E)‖ < ε / 3 := by
    have := Metric.mem_ball.mp hd
    rw [dist_eq_norm] at this
    have e : ‖V.orthogonalProjectionOnto ψ - v‖ = ‖((V.orthogonalProjectionOnto ψ - v : V) : E)‖ := rfl
    rw [e, Submodule.coe_sub] at this
    rw [Submodule.starProjection_apply]
    exact this
  calc ‖ψ - (v : E)‖ = ‖(ψ - V.starProjection ψ) + (V.starProjection ψ - (v : E))‖ := by congr 1; abel
    _ ≤ ‖ψ - V.starProjection ψ‖ + ‖V.starProjection ψ - (v : E)‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The single test, as a property of a set: a bounded set of a Hilbert space is totally bounded
exactly when it is approximated uniformly by subspaces of finite dimension. No operator enters. -/
theorem totallyBounded_iff_finite_approximation (B : Set E) (hb : Bornology.IsBounded B) :
    TotallyBounded B ↔ ∀ ε > 0, ∃ V : Submodule ℂ E, ∃ _ : FiniteDimensional ℂ V,
      ∀ ψ ∈ B, ‖ψ - V.starProjection ψ‖ ≤ ε :=
  ⟨fun h ε hε => finite_approximation_of_totallyBounded B h ε hε,
   totallyBounded_of_finite_approximation B hb⟩

/-- Uniformity is essential: in a space of infinite dimension every subspace of finite dimension
misses a unit vector entirely. -/
theorem finite_cutoff_misses_unit_vector (hE : ¬ FiniteDimensional ℂ E) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] : ∃ ψ : E, ‖ψ‖ = 1 ∧ V.starProjection ψ = 0 := by
  have hne : Vᗮ ≠ ⊥ := by
    intro h
    have htop : V = ⊤ := Submodule.orthogonal_eq_bot_iff.mp h
    apply hE
    have hfin : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := htop ▸ (inferInstance : FiniteDimensional ℂ V)
    exact (Submodule.topEquiv (R := ℂ) (M := E)).finiteDimensional
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hun]
  · rw [map_smul]
    have : V.starProjection u = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal V.zero_mem (by simpa using hu)
    rw [this, smul_zero]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open Filter Topology MeasureTheory

open scoped InnerProductSpace ComplexInnerProductSpace

/-- For a real sequence of levels: every bounded window holds finitely many labels (levels counted with multiplicity) exactly when the
entries `1 / (1 + λ²)` of the squared modulus of the diagonal resolvent tend to nought along the labels. (That a
diagonal operator is compact exactly when its entries tend to nought is the cited standard step.) -/
theorem finite_windows_iff_resolvent_entries {ι : Type*} (lam : ι → ℝ) :
    (∀ R : ℝ, {n | |lam n| ≤ R}.Finite) ↔
      Tendsto (fun n => (1 + lam n ^ 2)⁻¹) cofinite (𝓝 0) := by
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfin := h (Real.sqrt (1 / ε))
    rw [Filter.eventually_cofinite]
    apply hfin.subset
    intro n hn
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hn
    simp only [Set.mem_ofPred_eq]
    have hpos : 0 < 1 + lam n ^ 2 := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos)] at hn
    have h1 : 1 + lam n ^ 2 ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      have := mul_le_mul_of_nonneg_left hn hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at this
      linarith
    apply Real.abs_le_sqrt
    linarith
  · intro h R
    rw [Metric.tendsto_nhds] at h
    have hpos : 0 < (1 + R ^ 2)⁻¹ := by positivity
    have := h _ hpos
    rw [Filter.eventually_cofinite] at this
    apply this.subset
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero]
    have hp : 0 < 1 + lam n ^ 2 := by positivity
    rw [abs_of_pos (inv_pos.mpr hp)]
    apply inv_anti₀ hp
    have : lam n ^ 2 ≤ R ^ 2 := by
      have h0 : 0 ≤ R := le_trans (abs_nonneg _) hn
      calc lam n ^ 2 = |lam n| ^ 2 := (sq_abs _).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hn 2
    linarith

/-- A uniform spacing bounds the number of levels in a window: reals in `[a, a + L]` whose mutual
distances are at least `δ > 0` number at most `1 + ⌊L / δ⌋`. -/
theorem spacing_bounds_levels (s : Finset ℝ) (a L δ : ℝ) (hδ : 0 < δ)
    (hwin : ∀ x ∈ s, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    s.card ≤ 1 + ⌊L / δ⌋₊ := by
  have hmap : ∀ x ∈ s, ⌊(x - a) / δ⌋₊ ∈ Finset.range (1 + ⌊L / δ⌋₊) := by
    intro x hx
    rw [Finset.mem_range]
    have h1 : (x - a) / δ ≤ L / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith [(hwin x hx).2]
    have := Nat.floor_le_floor h1
    omega
  have hinj : Set.InjOn (fun x : ℝ => ⌊(x - a) / δ⌋₊) s := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hsep x hx y hy hne
    have hx0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [(hwin x hx).1]) hδ.le
    have hy0 : 0 ≤ (y - a) / δ := div_nonneg (by linarith [(hwin y hy).1]) hδ.le
    have e1 := Nat.floor_le hx0
    have e2 := Nat.lt_floor_add_one ((x - a) / δ)
    have e3 := Nat.floor_le hy0
    have e4 := Nat.lt_floor_add_one ((y - a) / δ)
    simp only at hxy
    rw [hxy] at e1 e2
    have hlt : |(x - a) / δ - (y - a) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
    rw [this, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    linarith
  calc s.card ≤ (Finset.range (1 + ⌊L / δ⌋₊)).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = 1 + ⌊L / δ⌋₊ := Finset.card_range _

/-- No uniform gap from local finiteness: the levels `√n` have adjacent differences at most
`1 / (2 √n)`, which tend to nought. -/
theorem sqrt_levels_gap (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n + 1) - Real.sqrt n ≤ 1 / (2 * Real.sqrt n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have h2 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by linarith)
  have e1 : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have e2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (n + 1) - Real.sqrt n)]

/-- The weaker test: if a non-zero polynomial annihilates an element of a complex algebra, its spectrum
lies among the roots of the polynomial — finitely many levels, whatever their multiplicity. -/
theorem spectrum_in_roots_of_annihilating {A : Type*} [Ring A] [Algebra ℂ A] [Nontrivial A] (a : A)
    (p : Polynomial ℂ) (hp : Polynomial.aeval a p = 0) : ∀ z ∈ spectrum ℂ a, p.eval z = 0 := by
  intro z hz
  have h := spectrum.subset_polynomial_aeval a p ⟨z, hz, rfl⟩
  rw [hp, spectrum.zero_eq] at h
  simpa using h

/-- An idempotent has at most the two levels nought and one, whatever their multiplicity. -/
theorem idempotent_spectrum {A : Type*} [Ring A] [Algebra ℂ A] [Nontrivial A] (e : A) (he : e * e = e) :
    ∀ z ∈ spectrum ℂ e, z = 0 ∨ z = 1 := by
  intro z hz
  have hp : Polynomial.aeval e (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ) = 0 := by
    simp [pow_two, he]
  have h := spectrum.subset_polynomial_aeval e (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ) ⟨z, hz, rfl⟩
  rw [hp, spectrum.zero_eq] at h
  have h2 : z ^ 2 - z = 0 := by simpa using h
  have h3 : z * (z - 1) = 0 := by rw [← h2]; ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (sub_eq_zero.mp h4)

end

end AbstractPhysics.AbstractStructure.QuantumTheory
