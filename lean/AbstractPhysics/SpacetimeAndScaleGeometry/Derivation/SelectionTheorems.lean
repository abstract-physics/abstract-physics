import Mathlib
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DirectionsAndCentralElements

/-!
# Selection theorems

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- **Theorem T, with the dimension as a number.** -/
theorem theorem_T_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (C : Set E) (hclosed : IsClosed C) (hpointed : ∀ v, v ∈ C → -v ∈ C → v = 0)
    (htotal : ∀ v, v ∈ C ∨ -v ∈ C) : Module.finrank ℝ E = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle : Module.finrank ℝ E ≤ 1 := by
    rw [finrank_le_one_iff]
    refine ⟨v, fun w => ?_⟩
    obtain ⟨a, b, hab, h⟩ := history_space_one_direction C hclosed hpointed htotal v w
    have hb : b ≠ 0 := by
      intro hb
      rw [hb, zero_smul, add_zero] at h
      rcases hab with ha | hb'
      · exact hv ((smul_eq_zero.mp h).resolve_left ha)
      · exact hb' hb
    refine ⟨-a / b, ?_⟩
    have h2 : b • w = -(a • v) := by
      have := eq_neg_of_add_eq_zero_right h
      exact this
    calc (-a / b) • v = b⁻¹ • (-(a • v)) := by
          rw [div_eq_inv_mul, mul_smul, neg_smul]
      _ = b⁻¹ • (b • w) := by rw [h2]
      _ = w := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  omega

/-- The sign function that is `−1` at `a` and at `b` and `1` elsewhere. -/
noncomputable def sgn2 {d : ℕ} (a b : Fin d) (x : Fin d) : ℝ :=
  (if x = a then -1 else 1) * (if x = b then -1 else 1)

theorem sgn2_sq {d : ℕ} (a b x : Fin d) : sgn2 a b x * sgn2 a b x = 1 := by
  unfold sgn2; split_ifs <;> norm_num

theorem sgn2_prod {d : ℕ} (a b : Fin d) : ∏ x, sgn2 a b x = 1 := by
  unfold sgn2
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

/-- The basis vectors. -/
noncomputable def ee {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

/-- Equivariance under the diagonal sign matrix of `sgn2 a b`, read on a pair of basis vectors
and one component. -/
theorem sign_step {d : ℕ} (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hequi : ∀ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v)
    (a b i j k : Fin d) :
    sgn2 a b i * sgn2 a b j * B (ee i) (ee j) k = sgn2 a b k * B (ee i) (ee j) k := by
  have hR : (diagonal (sgn2 a b))ᵀ * diagonal (sgn2 a b) = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    have : (fun x => sgn2 a b x * sgn2 a b x) = fun _ => (1 : ℝ) := funext (sgn2_sq a b)
    rw [this, diagonal_one]
  have hdet : (diagonal (sgn2 a b)).det = 1 := by rw [det_diagonal, sgn2_prod]
  have h := hequi _ hR hdet (ee i) (ee j)
  have hv : ∀ m : Fin d, diagonal (sgn2 a b) *ᵥ ee m = sgn2 a b m • ee m := by
    intro m
    funext x
    by_cases hx : x = m
    · subst hx; simp [mulVec_diagonal, ee]
    · simp [mulVec_diagonal, ee, hx]
  rw [hv i, hv j] at h
  simp only [map_smul, LinearMap.smul_apply, smul_smul] at h
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at hk
  linarith [hk]

/-- **Theorem X, the dimension.** A bilinear alternating operation on `ℝ^d` with values in
`ℝ^d` that is equivariant under every rotation (orthogonal matrix of determinant one) and is
not zero exists only for `d = 3`. -/
theorem theorem_X_dimension {d : ℕ} (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (halt : ∀ u, B u u = 0) (hne : B ≠ 0)
    (hequi : ∀ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v) : d = 3 := by
  by_contra hd
  apply hne
  have hzero : ∀ i j : Fin d, B (ee i) (ee j) = 0 := by
    intro i j
    by_cases hij : i = j
    · rw [hij]; exact halt _
    funext k
    show B (ee i) (ee j) k = 0
    by_cases hki : k = i
    · have h := sign_step B hequi i j i j k
      have hji : j ≠ i := fun h => hij h.symm
      subst hki
      simp [sgn2, hij, hji] at h
      linarith
    by_cases hkj : k = j
    · have h := sign_step B hequi i j i j k
      have hji : j ≠ i := fun h => hij h.symm
      subst hkj
      simp [sgn2, hij, hji] at h
      linarith
    -- three distinct labels: the dimension is at least three, hence at least four
    have h3 : ({i, j, k} : Finset (Fin d)).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨i, j, k, hij, fun h => hki h.symm, fun h => hkj h.symm, rfl⟩
    have hle : ({i, j, k} : Finset (Fin d)).card ≤ d := by
      simpa using Finset.card_le_univ ({i, j, k} : Finset (Fin d))
    have hd4 : 3 < d := by omega
    obtain ⟨l, hl⟩ : ∃ l : Fin d, l ∉ ({i, j, k} : Finset (Fin d)) := by
      by_contra hall
      push Not at hall
      have : (Finset.univ : Finset (Fin d)) ⊆ {i, j, k} := fun x _ => hall x
      have := Finset.card_le_card this
      simp at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have h := sign_step B hequi k l i j k
    have hik : i ≠ k := fun h => hki h.symm
    have hjk : j ≠ k := fun h => hkj h.symm
    have hil : i ≠ l := fun h => hl.1 h.symm
    have hjl : j ≠ l := fun h => hl.2.1 h.symm
    have hkl : k ≠ l := fun h => hl.2.2 h.symm
    simp [sgn2, hik, hjk, hil, hjl, hkl] at h
    linarith
  apply (Pi.basisFun ℝ (Fin d)).ext
  intro i
  apply (Pi.basisFun ℝ (Fin d)).ext
  intro j
  simpa [ee] using hzero i j

/-- The cyclic permutation of the three axes, a rotation. -/
def cyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem cyc_rotation : cycᵀ * cyc = 1 ∧ cyc.det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cyc, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [cyc, det_fin_three]

theorem cyc_ee : cyc *ᵥ ee 0 = ee 1 ∧ cyc *ᵥ ee 1 = ee 2 ∧ cyc *ᵥ ee 2 = ee 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext k
    fin_cases k <;> simp [cyc, ee, mulVec, dotProduct, Fin.sum_univ_three]

/-- **Theorem X, the form in three dimensions.** A bilinear alternating operation on `ℝ³` that
is equivariant under every rotation is a multiple of the cross product. -/
theorem theorem_X_form (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (halt : ∀ u, B u u = 0)
    (hequi : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v) :
    ∃ γ : ℝ, ∀ u v, B u v = γ • (u ⨯₃ v) := by
  have hanti : ∀ u v, B u v = -B v u := by
    intro u v
    have h := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  set γ : ℝ := B (ee 0) (ee 1) 2 with hγ
  have h01 : B (ee 0) (ee 1) = γ • ee 2 := by
    have h0 := sign_step B hequi 0 1 0 1 0
    have h1 := sign_step B hequi 0 1 0 1 1
    simp [sgn2] at h0 h1
    have z0 : B (ee 0) (ee 1) 0 = 0 := by linarith
    have z1 : B (ee 0) (ee 1) 1 = 0 := by linarith
    funext k
    fin_cases k
    · simpa [ee] using z0
    · simpa [ee] using z1
    · simp [ee, hγ]
  obtain ⟨c0, c1, c2⟩ := cyc_ee
  have h12 : B (ee 1) (ee 2) = γ • ee 0 := by
    have h := hequi cyc cyc_rotation.1 cyc_rotation.2 (ee 0) (ee 1)
    rw [c0, c1, h01, mulVec_smul, c2] at h
    exact h
  have h20 : B (ee 2) (ee 0) = γ • ee 1 := by
    have h := hequi cyc cyc_rotation.1 cyc_rotation.2 (ee 1) (ee 2)
    rw [c1, c2, h12, mulVec_smul, c0] at h
    exact h
  have h10 : B (ee 1) (ee 0) = -(γ • ee 2) := by rw [hanti, h01]
  have h21 : B (ee 2) (ee 1) = -(γ • ee 0) := by rw [hanti, h12]
  have h02 : B (ee 0) (ee 2) = -(γ • ee 1) := by rw [hanti, h20]
  have hB : B = γ • crossProduct := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    have hb : ∀ m : Fin 3, (Pi.basisFun ℝ (Fin 3)) m = ee m := fun m => by simp [ee]
    rw [hb i, hb j]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, LinearMap.smul_apply] <;>
      first
        | (rw [halt]; funext k; fin_cases k <;> simp [ee])
        | (rw [h01]; funext k; fin_cases k <;> simp [ee, cross_apply])
        | (rw [h12]; funext k; fin_cases k <;> simp [ee, cross_apply])
        | (rw [h20]; funext k; fin_cases k <;> simp [ee, cross_apply])
        | (rw [h10]; funext k; fin_cases k <;> simp [ee, cross_apply])
        | (rw [h21]; funext k; fin_cases k <;> simp [ee, cross_apply])
        | (rw [h02]; funext k; fin_cases k <;> simp [ee, cross_apply])
  exact ⟨γ, fun u v => by rw [hB]; rfl⟩

/-- **Theorem X** in one statement: under the conditions (5) the dimension is three and the
operation is a non-zero multiple of the cross product. The equality of dimensions is used to
carry the operation to `ℝ³`. -/
theorem theorem_X {d : ℕ} (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (halt : ∀ u, B u u = 0) (hne : B ≠ 0)
    (hequi : ∀ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ B u v) :
    ∃ h : d = 3, ∃ γ : ℝ, γ ≠ 0 ∧
      ∀ u v : Fin 3 → ℝ, (h ▸ B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) u v
        = γ • (u ⨯₃ v) := by
  have h := theorem_X_dimension B halt hne hequi
  subst h
  obtain ⟨γ, hγ⟩ := theorem_X_form B halt hequi
  refine ⟨rfl, γ, ?_, hγ⟩
  rintro rfl
  apply hne
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [hγ]; simp

/-- A rotation matrix of three dimensions is the transpose of its adjugate. -/
theorem rotation_transpose_eq_adjugate (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (hdet : R.det = 1) : Rᵀ = R.adjugate := by
  have h1 : R * R.adjugate = 1 := by rw [mul_adjugate, hdet, one_smul]
  calc Rᵀ = Rᵀ * (R * R.adjugate) := by rw [h1, mul_one]
    _ = (Rᵀ * R) * R.adjugate := by rw [Matrix.mul_assoc]
    _ = R.adjugate := by rw [hR, one_mul]

/-- **Theorem X, existence.** The cross product is equivariant under every rotation. -/
theorem cross_equivariant (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (hdet : R.det = 1)
    (u v : Fin 3 → ℝ) : (R *ᵥ u) ⨯₃ (R *ᵥ v) = R *ᵥ (u ⨯₃ v) := by
  have h := rotation_transpose_eq_adjugate R hR hdet
  rw [adjugate_fin_three] at h
  have e : ∀ i j, Rᵀ i j = _ := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp [transpose_apply] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  ext i
  fin_cases i <;> simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination -(u 1 * v 2 - u 2 * v 1) * e00 - (u 2 * v 0 - u 0 * v 2) * e10
      - (u 0 * v 1 - u 1 * v 0) * e20
  · linear_combination -(u 1 * v 2 - u 2 * v 1) * e01 - (u 2 * v 0 - u 0 * v 2) * e11
      - (u 0 * v 1 - u 1 * v 0) * e21
  · linear_combination -(u 1 * v 2 - u 2 * v 1) * e02 - (u 2 * v 0 - u 0 * v 2) * e12
      - (u 0 * v 1 - u 1 * v 0) * e22

/-- **Theorem S by the theory's argument.** -/
theorem theorem_S_irreducible {n : ℕ} (hn : 0 < n) (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ A ∈ S, ∀ w ∈ W, A *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ = Z) (hcomm : ∀ A ∈ S, A * Z = Z * A) :
    ∃ c : ℝ, Z = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Z)
  set W := Module.End.eigenspace (Matrix.toLin' Z) μ with hW
  have hinv : ∀ A ∈ S, ∀ w ∈ W, A *ᵥ w ∈ W := by
    intro A hA w hw
    rw [hW, Module.End.mem_eigenspace_iff] at hw ⊢
    rw [Matrix.toLin'_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← hcomm A hA, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have htop : W = ⊤ := by
    rcases hirr W hinv with h | h
    · exact absurd h hμ
    · exact h
  have hall : ∀ w : Fin n → ℂ, Z *ᵥ w = μ • w := by
    intro w
    have hw : w ∈ W := by rw [htop]; trivial
    rw [hW, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw
    exact hw
  have hZμ : Z = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    rw [Matrix.toLin'_apply, hall w, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hreal : (starRingEnd ℂ) μ = μ := central_selfadjoint_real hn μ (by rw [← hZμ]; exact hZ)
  refine ⟨μ.re, ?_⟩
  rw [hZμ]
  congr 1
  exact (Complex.conj_eq_iff_re.mp hreal).symm

/-- A continuous additive reading of positive dilations is a multiple of the logarithm. -/
theorem additive_reading_is_log (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Ioi 0))
    (hadd : ∀ r q : ℝ, 0 < r → 0 < q → f (r * q) = f r + f q) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → f r = c * Real.log r := by
  let b : ℝ →+ ℝ := AddMonoidHom.mk' (fun v => f (Real.exp v)) (by
    intro x y
    show f (Real.exp (x + y)) = f (Real.exp x) + f (Real.exp y)
    rw [Real.exp_add]
    exact hadd _ _ (Real.exp_pos x) (Real.exp_pos y))
  have hb : Continuous b := by
    show Continuous fun v => f (Real.exp v)
    exact hcont.comp_continuous Real.continuous_exp (fun v => Real.exp_pos v)
  refine ⟨b 1, fun r hr => ?_⟩
  have hlin := (b.toRealLinearMap hb).map_smul (Real.log r) 1
  simp only [smul_eq_mul, mul_one, AddMonoidHom.coe_toRealLinearMap] at hlin
  have hval : b (Real.log r) = f r := by
    show f (Real.exp (Real.log r)) = f r
    rw [Real.exp_log hr]
  rw [← hval, hlin, mul_comm]

/-- Two continuous additive calibrations of one history direction that are strictly increasing
differ by a positive factor. -/
theorem calibration_unique_up_to_scale (t₁ t₂ : ℝ →+ ℝ) (h₁ : Continuous t₁) (h₂ : Continuous t₂)
    (m₁ : StrictMono t₁) (m₂ : StrictMono t₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, t₂ x = c * t₁ x := by
  have l₁ : ∀ x : ℝ, t₁ x = x * t₁ 1 := by
    intro x
    have := (t₁.toRealLinearMap h₁).map_smul x 1
    simpa using this
  have l₂ : ∀ x : ℝ, t₂ x = x * t₂ 1 := by
    intro x
    have := (t₂.toRealLinearMap h₂).map_smul x 1
    simpa using this
  have p₁ : 0 < t₁ 1 := by have := m₁ zero_lt_one; simpa using this
  have p₂ : 0 < t₂ 1 := by have := m₂ zero_lt_one; simpa using this
  refine ⟨t₂ 1 / t₁ 1, div_pos p₂ p₁, fun x => ?_⟩
  rw [l₂ x, l₁ x]
  field_simp

/-- A clock rate that depends on position has no potential: there is no function `τ` of the
calibration `t` and the position `x` with `∂τ/∂t = 1 + x²` and `∂τ/∂x = 0` (here in the form
`τ(t, x) = τ(t, 0)`). -/
theorem clock_rate_without_potential :
    ¬ ∃ τ : ℝ → ℝ → ℝ, (∀ t x, τ t x = τ t 0) ∧
      ∀ t x, HasDerivAt (fun s => τ s x) (1 + x ^ 2) t := by
  rintro ⟨τ, hx, hd⟩
  have h0 := hd 0 0
  have h1 := hd 0 1
  have hfun : (fun s => τ s 1) = fun s => τ s 0 := funext fun s => hx s 1
  rw [hfun] at h1
  have := h0.unique h1
  norm_num at this

/-- Equation (2): the quadratic form of the Gram matrix is the square of the combination, and
the rank of the Gram matrix is the rank of the readings. -/
theorem rank_of_gram {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    c ⬝ᵥ ((Vᵀ * V) *ᵥ c) = (V *ᵥ c) ⬝ᵥ (V *ᵥ c) ∧ (Vᵀ * V).rank = V.rank := by
  refine ⟨?_, Matrix.rank_transpose_mul_self V⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Equation (3): with `C = VᵀV` invertible, `P = V C⁻¹ Vᵀ` is a symmetric projector and
`Q − BᵀC⁻¹B` is the Gram matrix of the residual directions `(1 − P) W`. -/
theorem residual_gram {m n k : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin k) ℝ)
    (Ci : Matrix (Fin n) (Fin n) ℝ) (h1 : Ci * (Vᵀ * V) = 1) (hs : Ciᵀ = Ci) :
    (V * Ci * Vᵀ) * (V * Ci * Vᵀ) = V * Ci * Vᵀ ∧ (V * Ci * Vᵀ)ᵀ = V * Ci * Vᵀ ∧
    Wᵀ * W - (Vᵀ * W)ᵀ * Ci * (Vᵀ * W) = ((1 - V * Ci * Vᵀ) * W)ᵀ * ((1 - V * Ci * Vᵀ) * W) := by
  have hP : (V * Ci * Vᵀ) * (V * Ci * Vᵀ) = V * Ci * Vᵀ := by
    calc (V * Ci * Vᵀ) * (V * Ci * Vᵀ) = V * (Ci * (Vᵀ * V)) * Ci * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * Ci * Vᵀ := by rw [h1, Matrix.mul_one]
  have hT : (V * Ci * Vᵀ)ᵀ = V * Ci * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  refine ⟨hP, hT, ?_⟩
  have hQ : (1 - V * Ci * Vᵀ)ᵀ * (1 - V * Ci * Vᵀ) = 1 - V * Ci * Vᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hT]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP]
    simp
  calc Wᵀ * W - (Vᵀ * W)ᵀ * Ci * (Vᵀ * W) = Wᵀ * (1 - V * Ci * Vᵀ) * W := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = Wᵀ * ((1 - V * Ci * Vᵀ)ᵀ * (1 - V * Ci * Vᵀ)) * W := by rw [hQ]
    _ = ((1 - V * Ci * Vᵀ) * W)ᵀ * ((1 - V * Ci * Vᵀ) * W) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Section 3 of the theory: a readout composed with the readings has at most the rank of
the readings; and when `k` controls act on clock and scale only through one parameter
(`g : 1 × k`, then `c = (1, f')ᵀ : 2 × 1`, then the readings `J : m × 2`), the readings against
the `k` controls have rank at most one. -/
theorem rank_bounds {m n p k : ℕ} (DP : Matrix (Fin p) (Fin m) ℝ) (DR : Matrix (Fin m) (Fin n) ℝ)
    (J : Matrix (Fin m) (Fin 2) ℝ) (c : Matrix (Fin 2) (Fin 1) ℝ) (g : Matrix (Fin 1) (Fin k) ℝ) :
    (DP * DR).rank ≤ DR.rank ∧ (J * c * g).rank ≤ 1 := by
  refine ⟨Matrix.rank_mul_le_right _ _, ?_⟩
  have h1 : (J * c * g).rank ≤ (J * c).rank := Matrix.rank_mul_le_left _ _
  have h2 : (J * c).rank ≤ 1 := Matrix.rank_le_width (J * c)
  omega

/-- Section 3 of the theory: for every `m` the two AP relations hold with a solution space
of dimension `m`. `A = 1`, `B = diag(1, …, 1, 2)`; the solutions of `A G = B G` are the vectors
with last coordinate zero; the projector `P` on them satisfies `P − P² = 0`. -/
theorem ap_relations_do_not_select (m : ℕ) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal fun i => if i = Fin.last m then 2 else 1
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal fun i => if i = Fin.last m then 0 else 1
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ≠ B ∧
    (∀ G : Fin (m + 1) → ℝ, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ G = B *ᵥ G ↔ G (Fin.last m) = 0) ∧
    P - P * P = 0 ∧
    Module.finrank ℝ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m))) = m := by
  intro B P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h (Fin.last m)) (Fin.last m)
    simp [B] at this
  · intro G
    constructor
    · intro h
      have := congrFun h (Fin.last m)
      simp [B, mulVec_diagonal] at this
      linarith
    · intro h
      funext i
      by_cases hi : i = Fin.last m
      · subst hi; simp [B, mulVec_diagonal, h]
      · simp [B, mulVec_diagonal, hi]
  · have hPP : P * P = P := by
      simp only [P, diagonal_mul_diagonal]
      congr 1
      funext i
      split_ifs <;> norm_num
    rw [hPP, sub_self]
  · have hs : Function.Surjective (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m)) :=
      LinearMap.proj_surjective _
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m))
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
    simp at h
    omega

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
