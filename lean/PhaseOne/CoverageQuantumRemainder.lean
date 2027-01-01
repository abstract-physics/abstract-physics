import Mathlib
import PhaseOne.CoverageQuantum
import PhaseOne.CoverageQuantumFurther
import PhaseOne.CoverageQuantumCompletion
import PhaseOne.CoverageFoundationsCompletion

/-!
# Remaining formal steps of Paper III (quantum physics)

Formal statements, with proofs, of steps in the derivations of the paper on quantum physics that
the earlier modules of this package leave to the text. Each declaration names in its docstring the
statement of the paper and the clause that it covers. The declarations, by statement:

Chapter 1 (abstract quantum structures and numbers)
* III.01.T04: `orthonormal_family_of_orthogonal_subspaces`, `level_weights_hasSum`, `levelSpace`,
  `mem_levelSpace_iff`, `levelSpace_isClosed`, `levelSpace_hasOrthogonalProjection`,
  `levelSpaces_orthogonal`, `eigenvectorClosure_eq_levels`,
  `selfadjoint_orthonormal_eigenvectors`, `selfadjoint_level_weights_hasSum`,
  `selfadjoint_level_weights_le` (an orthonormal family of eigenvectors of a self-adjoint operator
  with closed span `K`; levels of any multiplicity).
* III.01.C01, remark: `weighted_infinite_sum_level` (the infinite sum `∑ₖ wₖ Pₖ`).

Chapter 2 (quantum mechanics)
* III.02.T04: `local_conservation_functions` (functions, any finite number of dimensions).
* III.02.T05: `rate_of_position`, `rate_of_momentum`, `equations_of_the_means` (the substitution
  `h = i a`, `c = 1/(2m)` and the equations of the means).
* III.02.T06: `mean_constant_in_time_iff_commute_of_separating`,
  `mean_constant_in_time_iff_commute_states_separate`,
  `mean_constant_in_time_iff_commute_bounded` (means constant in time in algebras other than that
  of matrices).

Chapter 3 (measurement)
* III.03.T04: `matrixSpectralMeasure`, `matrixSpectralMeasure_finite`, `exp_smul_hermitian`,
  `matrix_return_amplitude`, `matrixSpectralMeasure_carried`, `matrixSpectralMeasure_univ`,
  `matrix_return_average_limit_pos` (finite dimension: the spectral measure, carried by the
  eigenvalues; the limit is never zero).

Chapter 6 (free fields and gauge structures)
* III.06.C02: `gammaDerivative`, `gamma_derivative_squared` (`Γ² = □` on functions).
* III.06.T03: `derivative_of_inverse_element`, `transformed_covariant_derivative`,
  `field_strength_of_transformed_potential` (the transformed potential and its field strength).

Chapter 8 (quantum statistical mechanics)
* III.08.T03: `statePower`, `statePower_one`, `statePower_mul`,
  `two_covariances_inequality_general` (a general density matrix).

Chapter 9 (quantum thermodynamics)
* III.09.X02: `pure_state_ne_gibbs`, `reservoir_after_exchange_not_equilibrium` (the reservoir is
  not in equilibrium after one exchange).
-/

namespace PhaseOne.CoverageQuantumRemainder

/-! ## Chapter 1: levels of any multiplicity -/

section LevelsWithMultiplicity

open scoped InnerProductSpace
open PhaseOne.CoverageQuantumCompletion

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- III.01.T04, an orthonormal family from mutually orthogonal closed subspaces (the levels): each
subspace `G a` has an orthonormal family `v a` whose closed span it is, and the families of all
the subspaces together are orthonormal. -/
theorem orthonormal_family_of_orthogonal_subspaces {ι : Type v} (G : ι → Submodule ℂ E)
    (hc : ∀ a, IsClosed (G a : Set E))
    (ho : ∀ a b, a ≠ b → ∀ x ∈ G a, ∀ y ∈ G b, ⟪x, y⟫_ℂ = 0) :
    ∃ (w : ι → Type u) (e : (a : ι) → w a → E),
      Orthonormal ℂ (fun k : Σ a, w a => e k.1 k.2) ∧
      ∀ a, (Submodule.span ℂ (Set.range (e a))).topologicalClosure = G a := by
  have : ∀ a, CompleteSpace (G a) := fun a => (hc a).completeSpace_coe
  choose w b hb using fun a => exists_hilbertBasis ℂ (G a)
  refine ⟨fun a => w a, fun a i => ((b a i : G a) : E), ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, i⟩
    exact (b a).orthonormal.1 i
  · rintro ⟨a, i⟩ ⟨a', i'⟩ hne
    by_cases h : a = a'
    · subst h
      have hi : i ≠ i' := fun h' => hne (by rw [h'])
      exact (b a).orthonormal.2 hi
    · exact ho a a' h _ (b a i).2 _ (b a' i').2
  · intro a
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal _ _ (hc a)
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b a i).2
    · intro x hx
      have hd := (b a).dense_span
      have hx' : (⟨x, hx⟩ : G a) ∈ (Submodule.span ℂ (Set.range (b a))).topologicalClosure := by
        rw [hd]; trivial
      have hx'' : (⟨x, hx⟩ : G a) ∈ closure (Submodule.span ℂ (Set.range (b a)) : Set (G a)) := hx'
      have h1 := image_closure_subset_closure_image (f := (Subtype.val : G a → E))
        continuous_subtypeVal (Set.mem_image_of_mem _ hx'')
      have h2 : (Subtype.val : G a → E) '' (Submodule.span ℂ (Set.range (b a)) : Set (G a))
          ⊆ (Submodule.span ℂ (Set.range fun i => ((b a i : G a) : E)) : Set E) := by
        rintro _ ⟨y, hy, rfl⟩
        have h3 : (G a).subtype y ∈ (Submodule.span ℂ (Set.range (b a))).map (G a).subtype :=
          Submodule.mem_map_of_mem hy
        rw [Submodule.map_span, ← Set.range_comp] at h3
        exact h3
      exact closure_mono h2 h1

/-- III.01.T04 (1) and (2) for levels of any multiplicity: for mutually orthogonal closed
subspaces `G a` (the levels, with their projections) and `K` the closed span of all of them, the
weights `‖P_a ψ‖²` of the levels add up to the total weight `‖P_K ψ‖²`. -/
theorem level_weights_hasSum {ι : Type v} (G : ι → Submodule ℂ E)
    [∀ a, (G a).HasOrthogonalProjection] (hc : ∀ a, IsClosed (G a : Set E))
    (ho : ∀ a b, a ≠ b → ∀ x ∈ G a, ∀ y ∈ G b, ⟪x, y⟫_ℂ = 0)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (hK : (⨆ a, G a).topologicalClosure = K) (ψ : E) :
    HasSum (fun a => ‖(G a).starProjection ψ‖ ^ 2) (‖K.starProjection ψ‖ ^ 2) := by
  obtain ⟨w, e, he, hspan⟩ := orthonormal_family_of_orthogonal_subspaces G hc ho
  have hlevel : ∀ a, HasSum (fun i : w a => ‖⟪e a i, ψ⟫_ℂ‖ ^ 2)
      (‖(G a).starProjection ψ‖ ^ 2) := by
    intro a
    have hoa : Orthonormal ℂ (e a) :=
      he.comp (fun i : w a => (⟨a, i⟩ : Σ a, w a)) (fun i j h => by simpa using h)
    exact point_weight_eq_sum (e a) hoa (G a) (hspan a) ψ
  have htot : (Submodule.span ℂ (Set.range fun k : Σ a, w a => e k.1 k.2)).topologicalClosure
      = K := by
    rw [← hK]
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      rw [Submodule.span_le]
      rintro _ ⟨⟨a, i⟩, rfl⟩
      have : e a i ∈ G a := by
        rw [← hspan a]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (le_iSup G a) this
    · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      apply iSup_le
      intro a
      rw [← hspan a]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨a, i⟩, rfl⟩
  have hall := point_weight_eq_sum (fun k : Σ a, w a => e k.1 k.2) he K htot ψ
  exact hall.sigma hlevel

/-- Used for III.01.T04. The level `a` of an operator with a domain: the subspace of the vectors
`ψ` of the domain with `Aψ = aψ` (zero included). -/
def levelSpace (A : E →ₗ.[ℂ] E) (a : ℝ) : Submodule ℂ E :=
  A.graph.comap (LinearMap.prod LinearMap.id ((a : ℂ) • LinearMap.id))

omit [CompleteSpace E] in
/-- III.01.T04: a vector lies in the level `a` exactly when it is in the domain and
`Aψ = aψ`. -/
theorem mem_levelSpace_iff (A : E →ₗ.[ℂ] E) (a : ℝ) (ψ : E) :
    ψ ∈ levelSpace A a ↔ ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (a : ℂ) • ψ := by
  have hiff : ψ ∈ levelSpace A a ↔ ((ψ, (a : ℂ) • ψ) : E × E) ∈ A.graph := Iff.rfl
  rw [hiff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    have hy1' : (y : E) = ψ := hy1
    have hmem : ψ ∈ A.domain := hy1' ▸ y.2
    refine ⟨hmem, ?_⟩
    have hy : y = ⟨ψ, hmem⟩ := Subtype.ext hy1'
    rw [← hy]; exact hy2
  · rintro ⟨h, hA⟩
    exact ⟨⟨ψ, h⟩, rfl, hA⟩

/-- III.01.T04: each level of a self-adjoint operator is a closed subspace. -/
theorem levelSpace_isClosed (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (a : ℝ) :
    IsClosed (levelSpace A a : Set E) := by
  have hcl : IsClosed (A.graph : Set (E × E)) := hA.isClosed
  have hcont : Continuous fun ψ : E => (ψ, (a : ℂ) • ψ) := by fun_prop
  exact hcl.preimage hcont

/-- III.01.T04: each level of a self-adjoint operator has an orthogonal projection. -/
theorem levelSpace_hasOrthogonalProjection (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (a : ℝ) :
    (levelSpace A a).HasOrthogonalProjection := by
  have : CompleteSpace (levelSpace A a) := (levelSpace_isClosed A hA a).completeSpace_coe
  infer_instance

/-- III.01.T04: levels of a self-adjoint operator at different values are orthogonal. -/
theorem levelSpaces_orthogonal (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (a b : ℝ) (hab : a ≠ b)
    (x : E) (hx : x ∈ levelSpace A a) (y : E) (hy : y ∈ levelSpace A b) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨hxd, hxa⟩ := (mem_levelSpace_iff A a x).mp hx
  obtain ⟨hyd, hyb⟩ := (mem_levelSpace_iff A b y).mp hy
  have h := selfadjoint_symmetric_on_domain A hA ⟨x, hxd⟩ ⟨y, hyd⟩
  rw [hxa, hyb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have h2 : ((a : ℂ) - (b : ℂ)) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hab
  · exact h3

/-- III.01.T04: for a self-adjoint operator, the closed span `K` of its eigenvectors is the closed
span of its levels at real values (an eigenvector that is not zero has a real value). -/
theorem eigenvectorClosure_eq_levels (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    PhaseOne.CoverageFoundationsCompletion.eigenvectorClosure A.domain A.toFun
      = (⨆ a : ℝ, levelSpace A a).topologicalClosure := by
  unfold PhaseOne.CoverageFoundationsCompletion.eigenvectorClosure
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro ψ ⟨h, c, hc⟩
    by_cases h0 : ψ = 0
    · rw [h0]; exact Submodule.zero_mem _
    have hs := selfadjoint_symmetric_on_domain A hA ⟨ψ, h⟩ ⟨ψ, h⟩
    have hc' : A ⟨ψ, h⟩ = c • ψ := hc
    rw [hc', inner_smul_left, inner_smul_right] at hs
    have hne : ⟪ψ, ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
    have hreal : (starRingEnd ℂ) c = c := mul_right_cancel₀ hne hs
    have hcre : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
    have hmem : ψ ∈ levelSpace A c.re := by
      rw [mem_levelSpace_iff]
      exact ⟨h, by rw [hcre]; exact hc'⟩
    exact (le_iSup (fun a : ℝ => levelSpace A a) c.re) hmem
  · apply iSup_le
    intro a ψ hψ
    obtain ⟨h, hψa⟩ := (mem_levelSpace_iff A a ψ).mp hψ
    exact Submodule.subset_span ⟨h, (a : ℂ), hψa⟩

/-- III.01.T04, that the eigenvectors of a self-adjoint operator contain an orthonormal family
with closed span `K`: there is an orthonormal family of eigenvectors, at real levels, whose closed
span is the closed span `K` of all the eigenvectors. -/
theorem selfadjoint_orthonormal_eigenvectors (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    ∃ (κ : Type u) (v : κ → E), Orthonormal ℂ v ∧
      (∀ k, ∃ (h : v k ∈ A.domain) (a : ℝ), A ⟨v k, h⟩ = (a : ℂ) • v k) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure
        = PhaseOne.CoverageFoundationsCompletion.eigenvectorClosure A.domain A.toFun := by
  obtain ⟨w, e, he, hspan⟩ := orthonormal_family_of_orthogonal_subspaces
    (fun a : ℝ => levelSpace A a) (levelSpace_isClosed A hA) (levelSpaces_orthogonal A hA)
  have hmem : ∀ a (i : w a), e a i ∈ levelSpace A a := by
    intro a i
    rw [← hspan a]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Σ a, w a, fun k => e k.1 k.2, he, ?_, ?_⟩
  · rintro ⟨a, i⟩
    obtain ⟨h, ha⟩ := (mem_levelSpace_iff A a (e a i)).mp (hmem a i)
    exact ⟨h, a, ha⟩
  · rw [eigenvectorClosure_eq_levels A hA]
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      rw [Submodule.span_le]
      rintro _ ⟨⟨a, i⟩, rfl⟩
      exact (le_iSup (fun a : ℝ => levelSpace A a) a) (hmem a i)
    · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      apply iSup_le
      intro a
      change levelSpace A a ≤ _
      rw [← hspan a]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨a, i⟩, rfl⟩

/-- III.01.T04 (1) and (2) for a self-adjoint operator with levels of any multiplicity: with
`P_a` the projection on the level `a` and `P_K` the projection on the closed span of the
eigenvectors, the weights `‖P_a ψ‖²` of the levels add up to the total weight
`W(ψ) = ‖P_K ψ‖²`. -/
theorem selfadjoint_level_weights_hasSum (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    [∀ a, (levelSpace A a).HasOrthogonalProjection] (ψ : E) :
    HasSum (fun a : ℝ => ‖(levelSpace A a).starProjection ψ‖ ^ 2)
      (‖(PhaseOne.CoverageFoundationsCompletion.eigenvectorClosure A.domain
          A.toFun).starProjection ψ‖ ^ 2) :=
  level_weights_hasSum (fun a : ℝ => levelSpace A a) (levelSpace_isClosed A hA)
    (levelSpaces_orthogonal A hA) _ (eigenvectorClosure_eq_levels A hA).symm ψ

/-- III.01.T04 (1) for levels of any multiplicity: for a self-adjoint operator and finitely many
levels, the weights `‖P_a ψ‖²` add to at most `‖ψ‖²`. -/
theorem selfadjoint_level_weights_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    [∀ a, (levelSpace A a).HasOrthogonalProjection] (s : Finset ℝ) (ψ : E) :
    ∑ a ∈ s, ‖(levelSpace A a).starProjection ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have h := selfadjoint_level_weights_hasSum A hA ψ
  have h1 := sum_le_hasSum s (fun a _ => by positivity) h
  have h2 : ‖(PhaseOne.CoverageFoundationsCompletion.eigenvectorClosure A.domain
      A.toFun).starProjection ψ‖ ≤ ‖ψ‖ := Submodule.norm_starProjection_apply_le _ ψ
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)

end LevelsWithMultiplicity

/-! ## Chapter 1: the energy with infinitely many weights -/

section InfiniteWeightedSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}

/-- III.01.C01, the remark on a bounded cost, for the infinite sum: for projections `Pₖ` that
annihilate one another, a vector `v` of the weight space `j` (`Pⱼ v = v`) has
`∑ₖ wₖ Pₖ v = wⱼ v`, the sum over all weights converging: `v` is an eigenvector of the energy
`∑ₖ wₖ Pₖ` with the value `wⱼ`. -/
theorem weighted_infinite_sum_level (P : ι → E →L[ℂ] E) (w : ι → ℂ)
    (horth : ∀ k l, k ≠ l → ∀ u, P k (P l u) = 0) (j : ι) (v : E) (hv : P j v = v) :
    HasSum (fun k => w k • P k v) (w j • v) := by
  have h : ∀ k, k ≠ j → w k • P k v = 0 := by
    intro k hk
    rw [← hv, horth k j hk, smul_zero]
  have h2 := hasSum_single j h
  rwa [hv] at h2

end InfiniteWeightedSum

/-! ## Chapter 2: local conservation for functions -/

section LocalConservation

open ComplexConjugate Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- III.02.T04 for functions, in any finite number of space dimensions (three included). Let
`ψ τ y` be a function of the time and of the place, with the time derivative `ψt` at `(t, x)`;
along each coordinate line through `x` let `s ↦ ψ t (x + s eᵢ)` have the derivative `g' i s` near
`s = 0` (the partial derivative `∂ᵢψ` at `x + s eᵢ`) and let this have the derivative `g'' i` at
`s = 0` (the value of `∂ᵢ²ψ` at `x`). If the wave equation `i a ψt = −b ∑ᵢ ∂ᵢ²ψ + V ψ` holds at
the point, with real `a ≠ 0`, `b`, `V`, then `|ψ|²` has the time derivative `2 Re(ψ* ψt)`, the
component `jᵢ = (2b/a) Im(ψ* ∂ᵢψ)` of the current has, along its own coordinate line, the
derivative `(2b/a) Im(ψ* ∂ᵢ²ψ)`, and `∂_t|ψ|² + ∑ᵢ ∂ᵢjᵢ = 0`. -/
theorem local_conservation_functions (ψ : ℝ → (ι → ℝ) → ℂ) (t : ℝ) (x : ι → ℝ) (a b V : ℝ)
    (ha : a ≠ 0) (ψt : ℂ) (g' : ι → ℝ → ℂ) (g'' : ι → ℂ)
    (ht : HasDerivAt (fun τ => ψ τ x) ψt t)
    (h1 : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun r : ℝ => ψ t (x + r • Pi.single i (1 : ℝ))) (g' i s) s)
    (h2 : ∀ i, HasDerivAt (g' i) (g'' i) 0)
    (heq : Complex.I * a * ψt = -(b : ℂ) * ∑ i, g'' i + V * ψ t x) :
    HasDerivAt (fun τ => Complex.normSq (ψ τ x)) (2 * (conj (ψ t x) * ψt).re) t ∧
    (∀ i, HasDerivAt
      (fun s : ℝ => 2 * b / a * (conj (ψ t (x + s • Pi.single i (1 : ℝ))) * g' i s).im)
      (2 * b / a * (conj (ψ t x) * g'' i).im) 0) ∧
    2 * (conj (ψ t x) * ψt).re + ∑ i, 2 * b / a * (conj (ψ t x) * g'' i).im = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun τ => conj (ψ τ x)) (conj ψt) t := ht.star
    have hm := hc.mul ht
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hm
    have e : (fun τ => Complex.normSq (ψ τ x))
        = (Complex.reCLM : ℂ → ℝ) ∘ fun τ => conj (ψ τ x) * ψ τ x := by
      funext τ
      simp [Complex.normSq_apply]
    rw [e]
    convert hre using 1
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  · intro i
    have h0 : HasDerivAt (fun r : ℝ => ψ t (x + r • Pi.single i (1 : ℝ))) (g' i 0) 0 :=
      (h1 i).self_of_nhds
    have hc : HasDerivAt (fun r : ℝ => conj (ψ t (x + r • Pi.single i (1 : ℝ))))
        (conj (g' i 0)) 0 := h0.star
    have hm := hc.mul (h2 i)
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm
    have hfin := him.const_mul (2 * b / a)
    convert hfin using 1
    · funext s
      simp [Function.comp]
    · simp only [zero_smul, add_zero, Complex.imCLM_apply, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
  · have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hψt : ψt = (-Complex.I / a) * (-(b : ℂ) * ∑ i, g'' i + V * ψ t x) := by
      rw [← heq]; field_simp; ring_nf; simp
    have hsum : ∑ i, 2 * b / a * (conj (ψ t x) * g'' i).im
        = 2 * b / a * (conj (ψ t x) * ∑ i, g'' i).im := by
      rw [Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
    rw [hsum, hψt]
    set S := ∑ i, g'' i
    set z := ψ t x
    have : (conj z * (-Complex.I / a * (-(b : ℂ) * S + V * z))).re
        = -(b / a) * (conj z * S).im := by
      have e : conj z * (-Complex.I / a * (-(b : ℂ) * S + V * z))
          = ((b / a : ℝ) : ℂ) * (Complex.I * (conj z * S))
            - ((V / a : ℝ) : ℂ) * (Complex.I * ((Complex.normSq z : ℝ) : ℂ)) := by
        rw [Complex.normSq_eq_conj_mul_self]; push_cast; field_simp; ring
      rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_mul_re,
        Complex.I_mul_re, Complex.ofReal_im]
      ring
    rw [this]; ring

end LocalConservation

/-! ## Chapter 2: the substitution in the commutation relations -/

section Substitution

open AbstractPhysics.AbstractStructure.Statistics AbstractPhysics.QuantumPhysics.QuantumMechanics

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarRing A] [StarModule ℂ A] in
/-- III.02.T05, the substitution `h = i a`, `c = 1/(2m)` in `D_H X = [X, H]/(i a)`, for the
position: with `[Q, P] = i a`, `H = P²/(2m) + V` and `V` commuting with `Q` (as every polynomial in
`Q` does), `D_H Q = P/m`. -/
theorem rate_of_position (Q P V : A) (a m : ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
    (hc : Q * P - P * Q = (Complex.I * a) • (1 : A)) (hV : Q * V = V * Q) :
    (1 / (Complex.I * a)) • (Q * ((1 / (2 * (m : ℂ))) • (P * P) + V)
        - ((1 / (2 * (m : ℂ))) • (P * P) + V) * Q) = (1 / (m : ℂ)) • P := by
  rw [heisenberg_position Q P V (Complex.I * a) (1 / (2 * (m : ℂ))) hc hV, smul_smul]
  congr 1
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h2 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp [Complex.I_ne_zero]

omit [StarRing A] [StarModule ℂ A] in
/-- III.02.T05, the substitution `h = i a`, `c = 1/(2m)` in `D_H X = [X, H]/(i a)`, for the
momentum: with `[Q, P] = i a` and `H = P²/(2m) + V(Q)`, `V` a polynomial, `D_H P = −V'(Q)`. -/
theorem rate_of_momentum (Q P : A) (a m : ℝ) (ha : a ≠ 0)
    (hc : Q * P - P * Q = (Complex.I * a) • (1 : A)) (V : Polynomial ℂ) :
    (1 / (Complex.I * a)) • (P * ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V)
        - ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V) * P)
      = -Polynomial.aeval Q (Polynomial.derivative V) := by
  rw [heisenberg_momentum_polynomial Q P (Complex.I * a) (1 / (2 * (m : ℂ))) hc V, smul_smul]
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e : 1 / (Complex.I * a) * -(Complex.I * a) = -1 := by
    field_simp [Complex.I_ne_zero]
  rw [e, neg_one_smul]

/-- III.02.T05, the equations of the means: let `s t` be a state at each time, with the rates of
the means of `Q` and of `P` given by `D_H`, `d/dt φ_t(X) = φ_t(D_H X)` for `X = Q` and `X = P`,
where `D_H X = [X, H]/(i a)`, `[Q, P] = i a` and `H = P²/(2m) + V(Q)` with a polynomial `V`. Then
`d/dt ⟨Q⟩ = ⟨P⟩/m` and `d/dt ⟨P⟩ = −⟨V'(Q)⟩` at every time. -/
theorem equations_of_the_means (s : ℝ → State A) (Q P : A) (a m : ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
    (hc : Q * P - P * Q = (Complex.I * a) • (1 : A)) (V : Polynomial ℂ)
    (hQ : ∀ t, HasDerivAt (fun τ => (s τ).φ Q)
      ((s t).φ ((1 / (Complex.I * a)) • (Q * ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V)
        - ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V) * Q))) t)
    (hP : ∀ t, HasDerivAt (fun τ => (s τ).φ P)
      ((s t).φ ((1 / (Complex.I * a)) • (P * ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V)
        - ((1 / (2 * (m : ℂ))) • (P * P) + Polynomial.aeval Q V) * P))) t) (t : ℝ) :
    HasDerivAt (fun τ => (s τ).φ Q) ((s t).φ P / m) t ∧
      HasDerivAt (fun τ => (s τ).φ P)
        (-(s t).φ (Polynomial.aeval Q (Polynomial.derivative V))) t := by
  have hV : Q * Polynomial.aeval Q V = Polynomial.aeval Q V * Q :=
    (Polynomial.aeval_X (R := ℂ) Q ▸ (Polynomial.commute_X V).map (Polynomial.aeval Q)).eq
  constructor
  · have h := hQ t
    rw [rate_of_position Q P _ a m ha hm hc hV, map_smul, smul_eq_mul] at h
    convert h using 1
    ring
  · have h := hP t
    rw [rate_of_momentum Q P a m ha hc V, map_neg] at h
    exact h

end Substitution

/-! ## Chapter 2: means constant in time in algebras other than that of matrices -/

section ConstantMeans

open AbstractPhysics.AbstractStructure.Statistics

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- III.02.T06, the passage to a mean constant in time, in every complex Banach algebra with a
family of linear functionals (the means) that separates its elements: with the evolution
`U(t) = e^{-itH/a}`, `a ≠ 0`, the mean `φ(U(t)⁻¹ A U(t))` of `A` at time `t` is equal to `φ(A)` for
every functional of the family and every time exactly when `[A, H] = 0`. -/
theorem mean_constant_in_time_iff_commute_of_separating {ι : Type*} (φ : ι → 𝔸 →ₗ[ℂ] ℂ)
    (hsep : ∀ x : 𝔸, (∀ i, φ i x = 0) → x = 0) (H A : 𝔸) (a : ℝ) (ha : a ≠ 0) :
    (∀ i, ∀ t : ℝ, φ i (NormedSpace.exp (-((-Complex.I * t / a) • H)) * A
        * NormedSpace.exp ((-Complex.I * t / a) • H)) = φ i A) ↔ A * H = H * A := by
  have hU : ∀ z : ℂ, NormedSpace.exp (z • H) * NormedSpace.exp (-(z • H)) = 1 := by
    intro z
    rw [← PhaseOne.CoverageQuantumFurther.exp_add_of_commute_complex
      ((Commute.refl (z • H)).neg_right), add_neg_cancel, NormedSpace.exp_zero]
  have hkey := PhaseOne.CoverageQuantumCompletion.evolution_commutes_iff_generator_commutes
    ((-Complex.I / a) • H) A
  have e : ∀ t : ℝ, (t : ℂ) • ((-Complex.I / a) • H) = (-Complex.I * t / a) • H := by
    intro t; rw [smul_smul]; congr 1; ring
  have hne : (-Complex.I / a) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast ha)
  have hcomm : (-Complex.I / a) • H * A = A * ((-Complex.I / a) • H) ↔ A * H = H * A := by
    rw [smul_mul_assoc, mul_smul_comm]
    constructor
    · intro h; exact (smul_right_injective 𝔸 hne h).symm
    · intro h; rw [h]
  rw [← hcomm, ← hkey]
  constructor
  · intro h t
    rw [e]
    set z : ℂ := -Complex.I * t / a
    have h1 : NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H) - A = 0 := by
      apply hsep; intro i; rw [map_sub, h i t, sub_self]
    have h2 := sub_eq_zero.mp h1
    calc NormedSpace.exp (z • H) * A
        = NormedSpace.exp (z • H) * (NormedSpace.exp (-(z • H)) * A * NormedSpace.exp (z • H)) := by
          rw [h2]
      _ = (NormedSpace.exp (z • H) * NormedSpace.exp (-(z • H))) * A * NormedSpace.exp (z • H) := by
          simp only [mul_assoc]
      _ = A * NormedSpace.exp (z • H) := by rw [hU, one_mul]
  · intro h i t
    have h1 := h t
    rw [e] at h1
    set z : ℂ := -Complex.I * t / a
    have hU' : NormedSpace.exp (-(z • H)) * NormedSpace.exp (z • H) = 1 := by
      have := hU (-z); rwa [neg_smul, neg_neg] at this
    rw [mul_assoc, ← h1, ← mul_assoc, hU', one_mul]

/-- III.02.T06 in an algebra with the states of the package: in a complex Banach algebra with
involution whose states separate its elements, the mean `φ(U(t)⁻¹ A U(t))` of an observable `A`
without explicit dependence on time, `U(t) = e^{-itH/a}`, is constant in time in every state
exactly when `[A, H] = 0`. -/
theorem mean_constant_in_time_iff_commute_states_separate [StarRing 𝔸] [StarModule ℂ 𝔸]
    (hsep : ∀ x : 𝔸, (∀ s : State 𝔸, s.φ x = 0) → x = 0) (H A : 𝔸) (a : ℝ) (ha : a ≠ 0) :
    (∀ s : State 𝔸, ∀ t : ℝ, s.φ (NormedSpace.exp (-((-Complex.I * t / a) • H)) * A
        * NormedSpace.exp ((-Complex.I * t / a) • H)) = s.φ A) ↔ A * H = H * A :=
  mean_constant_in_time_iff_commute_of_separating (fun s : State 𝔸 => s.φ) hsep H A a ha

end ConstantMeans

section ConstantMeansHilbert

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- III.02.T06 for bounded operators on a complex Hilbert space of any dimension, with the means in
vectors: for a bounded self-adjoint energy `H`, `a ≠ 0` and a bounded `A`, the mean
`⟨ψ(t), A ψ(t)⟩` in the evolved vector `ψ(t) = e^{-itH/a} ψ` is equal to `⟨ψ, A ψ⟩` for every
vector `ψ` and every time exactly when `[A, H] = 0`. -/
theorem mean_constant_in_time_iff_commute_bounded (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (a : ℝ) (ha : a ≠ 0) :
    (∀ ψ : E, ∀ t : ℝ,
        ⟪NormedSpace.exp ((-Complex.I * t / a) • H) ψ,
          A (NormedSpace.exp ((-Complex.I * t / a) • H) ψ)⟫_ℂ = ⟪ψ, A ψ⟫_ℂ) ↔ A * H = H * A := by
  have hstar : ∀ t : ℝ, star (NormedSpace.exp ((-Complex.I * t / a) • H))
      = NormedSpace.exp (-((-Complex.I * t / a) • H)) := by
    intro t
    rw [NormedSpace.star_exp, star_smul, hH.star_eq, ← neg_smul]
    congr 2
    rw [Complex.star_def]
    simp [map_div₀, Complex.conj_ofReal]
    ring
  rw [← mean_constant_in_time_iff_commute_of_separating
    (fun ψ : E => (innerSL ℂ ψ : E →ₗ[ℂ] ℂ) ∘ₗ
      (ContinuousLinearMap.apply ℂ E ψ : (E →L[ℂ] E) →ₗ[ℂ] E)) ?_ H A a ha]
  · refine forall_congr' fun ψ => forall_congr' fun t => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    rw [← hstar t, ContinuousLinearMap.star_eq_adjoint]
    change _ ↔ ⟪ψ, ContinuousLinearMap.adjoint (NormedSpace.exp ((-Complex.I * t / a) • H))
      (A (NormedSpace.exp ((-Complex.I * t / a) • H) ψ))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
  · intro x hx
    have h0 : (x : E →ₗ[ℂ] E) = 0 := by
      rw [← inner_map_self_eq_zero]
      intro ψ
      have := hx ψ
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.apply_apply, innerSL_apply_apply] at this
      show ⟪x ψ, ψ⟫_ℂ = 0
      rw [← inner_conj_symm, this, map_zero]
    ext ψ
    simpa using congrArg (fun f : E →ₗ[ℂ] E => f ψ) h0

end ConstantMeansHilbert

/-! ## Chapter 3: the spectral measure of a matrix -/

section MatrixSpectralMeasure

open Matrix MeasureTheory PhaseOne.CoverageQuantumFurther PhaseOne.CoverageQuantumCompletion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Used for III.03.T04. The spectral measure of a vector `ψ` for a self-adjoint matrix `H`: the
sum over an orthonormal basis of eigenvectors `vᵢ` of the point masses `|⟨vᵢ, ψ⟩|²` at the
eigenvalues `λᵢ`. -/
noncomputable def matrixSpectralMeasure {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    Measure ℝ :=
  ∑ i, ENNReal.ofReal (Complex.normSq (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ ψ) i))
    • Measure.dirac (hH.eigenvalues i)

instance matrixSpectralMeasure_finite {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    IsFiniteMeasure (matrixSpectralMeasure hH ψ) := by
  refine ⟨?_⟩
  simp only [matrixSpectralMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top

/-- III.03.T04, the evolution of a self-adjoint matrix in its eigenbasis: `e^{zH} = V e^{zΛ} V*`
for every complex `z`. -/
theorem exp_smul_hermitian (H : Matrix n n ℂ) (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) = (hH.eigenvectorUnitary : Matrix n n ℂ)
      * Matrix.diagonal (fun k => Complex.exp (z * hH.eigenvalues k))
      * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  obtain ⟨v1, v2, s2, -⟩ := hermitian_spectral_form H hH
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have inv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv v2
  have a : z • H = V * Matrix.diagonal (fun k => z * (hH.eigenvalues k : ℂ)) * V⁻¹ := by
    rw [inv]; conv_lhs => rw [s2]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
  rw [a, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ v2), Matrix.exp_diagonal, inv]
  congr 3; ext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- III.03.T04, the return amplitude in finite dimension: for a self-adjoint matrix `H` and a
vector `ψ`, `⟨ψ, e^{-itH} ψ⟩` is the amplitude `∫ e^{-itλ} dμ_ψ(λ)` of the spectral measure of
`ψ`. -/
theorem matrix_return_amplitude (H : Matrix n n ℂ) (hH : H.IsHermitian) (ψ : n → ℂ) (t : ℝ) :
    star ψ ⬝ᵥ (NormedSpace.exp ((-Complex.I * t) • H) *ᵥ ψ)
      = ∫ l, Complex.exp (-Complex.I * t * l) ∂(matrixSpectralMeasure hH ψ) := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hint : ∀ i, Integrable (fun l : ℝ => Complex.exp (-Complex.I * t * l))
      (ENNReal.ofReal (Complex.normSq ((Vᴴ *ᵥ ψ) i)) • Measure.dirac (hH.eigenvalues i)) := by
    intro i
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac eNorm_lt_top
  rw [matrixSpectralMeasure, integral_finsetSum_measure (fun i _ => hint i)]
  simp only [integral_smul_measure, integral_dirac]
  rw [exp_smul_hermitian H hH]
  have e1 : star ψ ⬝ᵥ ((V * Matrix.diagonal (fun k => Complex.exp (-Complex.I * t * hH.eigenvalues k))
      * Vᴴ) *ᵥ ψ) = star (Vᴴ *ᵥ ψ) ⬝ᵥ (Matrix.diagonal
        (fun k => Complex.exp (-Complex.I * t * hH.eigenvalues k)) *ᵥ (Vᴴ *ᵥ ψ)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [e1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (Complex.normSq_nonneg _), Complex.real_smul,
    Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

/-- III.03.T04, that in finite dimension the spectral measure is carried by the finitely many
eigenvalues. -/
theorem matrixSpectralMeasure_carried {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    matrixSpectralMeasure hH ψ (↑(Finset.univ.image hH.eigenvalues) : Set ℝ)ᶜ = 0 := by
  simp only [matrixSpectralMeasure, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : hH.eigenvalues i ∉ (↑(Finset.univ.image hH.eigenvalues) : Set ℝ)ᶜ := by simp
  rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, Set.indicator_of_notMem this,
    mul_zero]

/-- III.03.T04: the total mass of the spectral measure of `ψ` is `‖ψ‖² = ∑ᵢ |ψᵢ|²`. -/
theorem matrixSpectralMeasure_univ {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    matrixSpectralMeasure hH ψ Set.univ = ENNReal.ofReal (∑ i, Complex.normSq (ψ i)) := by
  obtain ⟨v1, v2, -, -⟩ := hermitian_spectral_form H hH
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  simp only [matrixSpectralMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Complex.normSq_nonneg _]
  congr 1
  have h : star (Vᴴ *ᵥ ψ) ⬝ᵥ (Vᴴ *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, v2, Matrix.vecMul_one]
  have key : ∀ φ : n → ℂ, star φ ⬝ᵥ φ = ((∑ i, Complex.normSq (φ i) : ℝ) : ℂ) := by
    intro φ
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
  rw [key, key] at h
  exact_mod_cast h

/-- III.03.T04 in finite dimension, as worded: for a self-adjoint matrix `H` and a vector `ψ`
that is not zero, the average over `-T ≤ t ≤ T` of `|⟨ψ, e^{-itH} ψ⟩|²` tends, as `T → ∞`, to
`∑_λ μ_ψ({λ})²`, and this limit is positive: in finite dimension the limit is never zero. -/
theorem matrix_return_average_limit_pos (H : Matrix n n ℂ) (hH : H.IsHermitian) (ψ : n → ℂ)
    (hψ : ψ ≠ 0) :
    Filter.Tendsto (fun T : ℝ => (1 / (2 * T) : ℂ) * ∫ t in (-T)..T,
        ((Complex.normSq (star ψ ⬝ᵥ (NormedSpace.exp ((-Complex.I * t) • H) *ᵥ ψ)) : ℝ) : ℂ))
        Filter.atTop
      (nhds (((∑' x : ℝ, matrixSpectralMeasure hH ψ {x} ^ 2).toReal : ℝ) : ℂ)) ∧
    0 < (∑' x : ℝ, matrixSpectralMeasure hH ψ {x} ^ 2).toReal := by
  set μ := matrixSpectralMeasure hH ψ with hμ
  constructor
  · have h := return_probability_average_tends_to_sum μ
    simp only [matrix_return_amplitude H hH ψ]
    exact h
  · have hne : μ ≠ 0 := by
      intro h0
      have hu := matrixSpectralMeasure_univ hH ψ
      rw [← hμ, h0] at hu
      simp only [FunLike.coe_zero, Pi.zero_apply] at hu
      have hle : ∑ i, Complex.normSq (ψ i) ≤ 0 := ENNReal.ofReal_eq_zero.mp hu.symm
      apply hψ
      funext i
      have hi : Complex.normSq (ψ i) ≤ 0 :=
        (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (ψ j)) (Finset.mem_univ i)).trans hle
      exact Complex.normSq_eq_zero.mp (le_antisymm hi (Complex.normSq_nonneg _))
    have hpos := sum_sq_atoms_pos_of_finite_support μ hne _ (matrixSpectralMeasure_carried hH ψ)
    have hfin : ∑' x : ℝ, μ {x} ^ 2 ≠ ⊤ := by
      rw [← diagonal_mass_eq_sum_sq]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => measure_mono (Set.subset_univ _)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
    exact ENNReal.toReal_pos hpos.ne' hfin

end MatrixSpectralMeasure

/-! ## Chapter 6: the first-order operator on functions -/

section FirstOrderOnFunctions

open Matrix

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Used for III.06.C02. The operator `Γ = γ^ν ∂_ν` on functions of `n` real coordinates with
several complex components: `(Γφ)(y) = ∑_ν γ^ν (∂_νφ)(y)`, for constant matrices `γ^ν`. -/
noncomputable def gammaDerivative (γ : Fin n → Matrix κ κ ℂ) (φ : (Fin n → ℝ) → κ → ℂ)
    (y : Fin n → ℝ) : κ → ℂ :=
  ∑ ν, γ ν *ᵥ fderiv ℝ φ y (Pi.single ν 1)

/-- III.06.C02, that `Γ = γ^ν ∂_ν` on functions with several components satisfies `Γ² = □`: for
constant matrices with `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν}` and a function `ψ` of `n` real coordinates
with several complex components that is twice continuously differentiable at `x` (so that the
partial derivatives commute there), `(Γ(Γψ))(x) = ∑_{μν} η^{μν} (∂_μ∂_νψ)(x)`. -/
theorem gamma_derivative_squared (γ : Fin n → Matrix κ κ ℂ) (η : Fin n → Fin n → ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix κ κ ℂ))
    (ψ : (Fin n → ℝ) → κ → ℂ) (x : Fin n → ℝ) (hψ : ContDiffAt ℝ 2 ψ x) :
    gammaDerivative γ (gammaDerivative γ ψ) x
      = ∑ μ, ∑ ν, η μ ν •
          fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single ν 1)) x (Pi.single μ 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ ψ x := hψ.isSymmSndFDerivAt (by simp)
  have h1 : ∀ v : Fin n → ℝ, HasFDerivAt (fun y => fderiv ℝ ψ y v)
      ((ContinuousLinearMap.apply ℝ (κ → ℂ) v).comp (fderiv ℝ (fderiv ℝ ψ) x)) x := fun v =>
    (ContinuousLinearMap.apply ℝ (κ → ℂ) v).hasFDerivAt.comp x hd.hasFDerivAt
  set D : Fin n → Fin n → κ → ℂ :=
    fun μ ν => fderiv ℝ (fderiv ℝ ψ) x (Pi.single μ 1) (Pi.single ν 1) with hD
  have hDsymm : ∀ μ ν, D μ ν = D ν μ := fun μ ν => hsymm.eq _ _
  have key : ∀ μ ν, fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single ν 1)) x (Pi.single μ 1)
      = D μ ν := by
    intro μ ν
    rw [(h1 _).fderiv]; rfl
  let L : Fin n → (κ → ℂ) →L[ℝ] (κ → ℂ) := fun ν =>
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin (γ ν)).restrictScalars ℝ)
  have hL : ∀ ν (u : κ → ℂ), L ν u = γ ν *ᵥ u := fun ν u => rfl
  have h2 : HasFDerivAt (gammaDerivative γ ψ)
      (∑ ν, (L ν).comp ((ContinuousLinearMap.apply ℝ (κ → ℂ) (Pi.single ν 1)).comp
        (fderiv ℝ (fderiv ℝ ψ) x))) x := by
    have e : gammaDerivative γ ψ
        = fun y => ∑ ν, L ν (fderiv ℝ ψ y (Pi.single ν 1)) := by
      funext y; rfl
    rw [e]
    exact HasFDerivAt.fun_sum fun ν _ => (L ν).hasFDerivAt.comp x (h1 _)
  have h3 : ∀ μ, fderiv ℝ (gammaDerivative γ ψ) x (Pi.single μ 1) = ∑ ν, γ ν *ᵥ D μ ν := by
    intro μ
    rw [h2.fderiv, sum_apply]
    rfl
  have hS : gammaDerivative γ (gammaDerivative γ ψ) x = ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ D μ ν := by
    show ∑ μ, γ μ *ᵥ fderiv ℝ (gammaDerivative γ ψ) x (Pi.single μ 1) = _
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [h3, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.mulVec_mulVec]
  simp only [key]
  rw [hS]
  have hswap : ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ D μ ν = ∑ μ, ∑ ν, (γ ν * γ μ) *ᵥ D μ ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hDsymm]
  have hdouble : (2 : ℂ) • ∑ μ, ∑ ν, (γ μ * γ ν) *ᵥ D μ ν = (2 : ℂ) • ∑ μ, ∑ ν, η μ ν • D μ ν := by
    rw [two_smul]
    nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Matrix.add_mulVec, hγ, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
  exact smul_right_injective _ (two_ne_zero) hdouble

end FirstOrderOnFunctions

/-! ## Chapter 6: the transformed potential -/

section GaugePotential

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- III.06.T03, auxiliary: for an additive map `d` of a ring with the product rule, `d 1 = 0`, and
for `U V = 1`: `U (dV) = −(dU) V`. -/
theorem derivative_of_inverse_element (d : R →+ R) (leib : ∀ x y, d (x * y) = d x * y + x * d y)
    (U V : R) (hUV : U * V = 1) : U * d V = -(d U * V) := by
  have h1 : d 1 = 0 := by
    have := leib 1 1
    rw [mul_one, mul_one, one_mul] at this
    exact left_eq_add.mp this
  have h2 := leib U V
  rw [hUV, h1] at h2
  exact eq_neg_of_add_eq_zero_right h2.symm

/-- III.06.T03, the transformed covariant derivative: let the potentials and the transformations be
elements of a ring `R` acting on a module `M` of fields, with a derivative `d` on `R` and `δ` on
`M` and the product rules `d(xy) = (dx)y + x(dy)`, `δ(x ψ) = (dx) ψ + x (δψ)`. For an invertible
`U` (inverse `V`) and `D ψ = δψ + A ψ`, the transformed derivative `D' = U D U⁻¹` is again of the
form `D' ψ = δψ + A' ψ`, with `A' = U A U⁻¹ − (dU) U⁻¹`. -/
theorem transformed_covariant_derivative (d : R →+ R) (δ : M → M)
    (leibR : ∀ x y, d (x * y) = d x * y + x * d y)
    (leib : ∀ (x : R) (ψ : M), δ (x • ψ) = d x • ψ + x • δ ψ)
    (U V A : R) (hUV : U * V = 1) (ψ : M) :
    U • (δ (V • ψ) + A • (V • ψ)) = δ ψ + (U * A * V - d U * V) • ψ := by
  rw [leib, smul_add, smul_add, ← mul_smul, ← mul_smul, hUV, one_smul, ← mul_smul, ← mul_smul,
    derivative_of_inverse_element d leibR U V hUV, sub_smul, neg_smul]
  abel

/-- III.06.T03, that `U F U⁻¹` is the expression `F'` in the transformed potential: for two
derivatives `d₁`, `d₂` of the ring of the potentials (additive, with the product rule) that commute
on `U`, an invertible `U` with inverse `V`, and `A'ᵢ = U Aᵢ V − (dᵢU) V`,
`d₁A'₂ − d₂A'₁ + [A'₁, A'₂] = U (d₁A₂ − d₂A₁ + [A₁, A₂]) V`. -/
theorem field_strength_of_transformed_potential (d₁ d₂ : R →+ R)
    (leib₁ : ∀ x y, d₁ (x * y) = d₁ x * y + x * d₁ y)
    (leib₂ : ∀ x y, d₂ (x * y) = d₂ x * y + x * d₂ y)
    (U V A₁ A₂ : R) (hUV : U * V = 1) (hVU : V * U = 1) (comm : d₁ (d₂ U) = d₂ (d₁ U)) :
    d₁ (U * A₂ * V - d₂ U * V) - d₂ (U * A₁ * V - d₁ U * V)
        + ((U * A₁ * V - d₁ U * V) * (U * A₂ * V - d₂ U * V)
          - (U * A₂ * V - d₂ U * V) * (U * A₁ * V - d₁ U * V))
      = U * (d₁ A₂ - d₂ A₁ + (A₁ * A₂ - A₂ * A₁)) * V := by
  have hV₁ : d₁ V = -(V * d₁ U * V) := by
    have h := derivative_of_inverse_element d₁ leib₁ U V hUV
    calc d₁ V = (V * U) * d₁ V := by rw [hVU, one_mul]
      _ = V * (U * d₁ V) := by rw [mul_assoc]
      _ = -(V * d₁ U * V) := by rw [h]; noncomm_ring
  have hV₂ : d₂ V = -(V * d₂ U * V) := by
    have h := derivative_of_inverse_element d₂ leib₂ U V hUV
    calc d₂ V = (V * U) * d₂ V := by rw [hVU, one_mul]
      _ = V * (U * d₂ V) := by rw [mul_assoc]
      _ = -(V * d₂ U * V) := by rw [h]; noncomm_ring
  have e₁ : d₁ (U * A₂ * V - d₂ U * V)
      = d₁ U * A₂ * V + U * d₁ A₂ * V - U * A₂ * V * d₁ U * V - d₁ (d₂ U) * V
        + d₂ U * V * d₁ U * V := by
    rw [map_sub, leib₁, leib₁, leib₁, hV₁]; noncomm_ring
  have e₂ : d₂ (U * A₁ * V - d₁ U * V)
      = d₂ U * A₁ * V + U * d₂ A₁ * V - U * A₁ * V * d₂ U * V - d₂ (d₁ U) * V
        + d₁ U * V * d₂ U * V := by
    rw [map_sub, leib₂, leib₂, leib₂, hV₂]; noncomm_ring
  have p : ∀ X Y a b : R, (U * X * V - a * V) * (U * Y * V - b * V)
      = U * X * Y * V - U * X * V * b * V - a * Y * V + a * V * b * V := by
    intro X Y a b
    calc (U * X * V - a * V) * (U * Y * V - b * V)
        = (U * X - a) * (V * U) * (Y * V) - (U * X - a) * V * b * V := by noncomm_ring
      _ = U * X * Y * V - U * X * V * b * V - a * Y * V + a * V * b * V := by
          rw [hVU]; noncomm_ring
  rw [e₁, e₂, p, p, comm]
  noncomm_ring

end GaugePotential

/-! ## Chapter 8: the two covariances for a general state -/

section TwoCovariances

open Matrix PhaseOne.CoverageQuantumFurther PhaseOne.CoverageQuantumCompletion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Used for III.08.T03. The real power `ρ^u` of a self-adjoint matrix with positive eigenvalues
`p_a`: `V diag(p_a^u) V*` in an orthonormal basis of eigenvectors. -/
noncomputable def statePower {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (u : ℝ) : Matrix n n ℂ :=
  (hρ.eigenvectorUnitary : Matrix n n ℂ)
    * Matrix.diagonal (fun a => ((hρ.eigenvalues a ^ u : ℝ) : ℂ))
    * (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- III.08.T03: the power with exponent one is the state itself. -/
theorem statePower_one {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : statePower hρ 1 = ρ := by
  obtain ⟨-, -, s, -⟩ := hermitian_spectral_form ρ hρ
  simp only [statePower, Real.rpow_one]
  exact s.symm

/-- III.08.T03: the powers of a state with positive eigenvalues multiply by adding the
exponents, `ρ^u ρ^v = ρ^{u+v}`. -/
theorem statePower_mul {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hp : ∀ a, 0 < hρ.eigenvalues a)
    (u v : ℝ) : statePower hρ u * statePower hρ v = statePower hρ (u + v) := by
  obtain ⟨v1, -, -, -⟩ := hermitian_spectral_form ρ hρ
  set V : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hV
  simp only [statePower]
  rw [show V * Matrix.diagonal (fun a => ((hρ.eigenvalues a ^ u : ℝ) : ℂ)) * Vᴴ
      * (V * Matrix.diagonal (fun a => ((hρ.eigenvalues a ^ v : ℝ) : ℂ)) * Vᴴ)
      = V * (Matrix.diagonal (fun a => ((hρ.eigenvalues a ^ u : ℝ) : ℂ)) * (Vᴴ * V)
        * Matrix.diagonal (fun a => ((hρ.eigenvalues a ^ v : ℝ) : ℂ))) * Vᴴ by
    simp only [Matrix.mul_assoc], v1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  congr 3; ext a
  rw [Real.rpow_add (hp a)]; push_cast; rfl

/-- III.08.T03 for a general density matrix, by the passage to its eigenbasis: for a self-adjoint
`ρ` with positive eigenvalues and a self-adjoint `A` (such as a centred part),
`0 ≤ ∫₀¹ Tr(ρ^{1−u} A ρ^u A) du ≤ Tr(ρ A²)`. -/
theorem two_covariances_inequality_general {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hp : ∀ a, 0 < hρ.eigenvalues a) (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    0 ≤ ∫ u in (0 : ℝ)..1, ((statePower hρ (1 - u) * A * statePower hρ u * A).trace).re ∧
      ∫ u in (0 : ℝ)..1, ((statePower hρ (1 - u) * A * statePower hρ u * A).trace).re
        ≤ ((ρ * A * A).trace).re := by
  obtain ⟨v1, v2, s, -⟩ := hermitian_spectral_form ρ hρ
  set V : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hV
  set p := hρ.eigenvalues with hpdef
  have hA' : (Vᴴ * A * V).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hA
  have key : ∀ D₁ D₂ : Matrix n n ℂ,
      (V * D₁ * Vᴴ * A * (V * D₂ * Vᴴ) * A).trace
        = (D₁ * (Vᴴ * A * V) * D₂ * (Vᴴ * A * V)).trace := by
    intro D₁ D₂
    have e : V * D₁ * Vᴴ * A * (V * D₂ * Vᴴ) * A
        = V * (D₁ * (Vᴴ * A * V) * D₂ * (Vᴴ * A)) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have key2 : (ρ * A * A).trace
      = (Matrix.diagonal (fun a => (p a : ℂ)) * (Vᴴ * A * V) * (Vᴴ * A * V)).trace := by
    have e2 : Matrix.diagonal (fun a => (p a : ℂ)) * (Vᴴ * A * V) * (Vᴴ * A * V)
        = Matrix.diagonal (fun a => (p a : ℂ)) * Vᴴ * A * (V * Vᴴ) * A * V := by
      simp only [Matrix.mul_assoc]
    rw [e2, v2, Matrix.mul_one]
    calc (ρ * A * A).trace
        = (V * (Matrix.diagonal (fun a => (p a : ℂ)) * Vᴴ * A * A)).trace := by
          conv_lhs => rw [s]
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun a => (p a : ℂ)) * Vᴴ * A * A * V).trace :=
          Matrix.trace_mul_comm _ _
  have h := two_covariances_inequality p hp (Vᴴ * A * V) hA'
  have h1 : ∀ u : ℝ, statePower hρ u
      = V * Matrix.diagonal (fun a => ((p a ^ u : ℝ) : ℂ)) * Vᴴ := fun u => rfl
  simp only [h1, key]
  rw [key2]
  exact h

end TwoCovariances

/-! ## Chapter 9: the state of the reservoir after one exchange -/

section PureNotEquilibrium

open Matrix AbstractPhysics.AbstractStructure.QuantumTheory
  AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics PhaseOne.CoverageQuantum
  PhaseOne.CoverageQuantumCompletion

open scoped Kronecker

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- III.09.X02, the explanation: in a system with at least two states a pure state `|ψ⟩⟨ψ|` is not
an equilibrium state `e^{-βH}/Z`, for any `β` and any self-adjoint energy `H` (the pure state has
rank at most one, the equilibrium state is invertible). -/
theorem pure_state_ne_gibbs [Nontrivial m] (ψ : m → ℂ) (β : ℝ) (H : Matrix m m ℂ)
    (hH : H.IsHermitian) : vecMulVec ψ (star ψ) ≠ gibbs β H := by
  intro h
  have hr : (vecMulVec ψ (star ψ)).rank ≤ 1 := Matrix.rank_vecMulVec_le ψ (star ψ)
  have htr : (gibbs β H).trace = 1 := (gibbs_state β H hH).2
  have hc : (NormedSpace.exp ((-β : ℂ) • H)).trace⁻¹ ≠ 0 := by
    intro h0
    rw [gibbs, h0, zero_smul, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hu : IsUnit (gibbs β H) := by
    rw [gibbs]
    have hu' := (Matrix.isUnit_exp ((-β : ℂ) • H)).smul (Units.mk0 _ hc)
    rwa [Units.smul_def, Units.val_mk0] at hu'
  have hr2 : (gibbs β H).rank = Fintype.card m := Matrix.rank_of_isUnit _ hu
  rw [h, hr2] at hr
  have := Fintype.one_lt_card (α := m)
  omega

/-- III.09.X02, the explanation, for the state after one exchange: for two equal systems with at
least two states, the first in a pure state `|ψ⟩⟨ψ|` and the reservoir in its equilibrium state
`γ`, the joint state after one exchange is the product `γ ⊗ |ψ⟩⟨ψ|`, and its second factor, the
state of the reservoir, is not an equilibrium state for any `β'` and any self-adjoint energy `H'`:
the premise of III.09.C01 on the reservoir fails at this moment. -/
theorem reservoir_after_exchange_not_equilibrium [Nontrivial m] (β : ℝ) (H : Matrix m m ℂ)
    (ψ : m → ℂ) :
    exchangeMatrix m * (vecMulVec ψ (star ψ) ⊗ₖ gibbs β H) * (exchangeMatrix m)ᴴ
        = gibbs β H ⊗ₖ vecMulVec ψ (star ψ) ∧
      ∀ (β' : ℝ) (H' : Matrix m m ℂ), H'.IsHermitian → vecMulVec ψ (star ψ) ≠ gibbs β' H' :=
  ⟨exchange_product _ _, fun β' H' hH' => pure_state_ne_gibbs ψ β' H' hH'⟩

end PureNotEquilibrium

end PhaseOne.CoverageQuantumRemainder
