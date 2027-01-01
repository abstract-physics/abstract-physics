import Mathlib

/-!
# Forms and weights

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap

open scoped NNReal

theorem weighted_cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) (w : α → ℝ)
    (hw : ∀ x, 0 < w x) (hf : Integrable f μ) (h1 : Integrable (fun x => (w x)⁻¹) μ)
    (h2 : Integrable (fun x => w x * ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (∫ x, (w x)⁻¹ ∂μ) * ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
  have key : ∀ l : ℝ, 0 ≤ (∫ x, (w x)⁻¹ ∂μ) * (l * l) + (-2 * ∫ x, ‖f x‖ ∂μ) * l
      + ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
    intro l
    have h0 : 0 ≤ ∫ x, (l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖ + w x * ‖f x‖ ^ 2) ∂μ :=
      integral_nonneg fun x => by
        have hx := hw x
        have e : l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖ + w x * ‖f x‖ ^ 2
            = (w x)⁻¹ * (l - w x * ‖f x‖) ^ 2 := by field_simp; ring
        show 0 ≤ l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖ + w x * ‖f x‖ ^ 2
        rw [e]; positivity
    have ea : ∫ x, (l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖ + w x * ‖f x‖ ^ 2) ∂μ
        = l ^ 2 * ∫ x, (w x)⁻¹ ∂μ - 2 * l * ∫ x, ‖f x‖ ∂μ + ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
      have i1 : Integrable (fun x => l ^ 2 * (w x)⁻¹) μ := h1.const_mul (l ^ 2)
      have i2 : Integrable (fun x => 2 * l * ‖f x‖) μ := hf.norm.const_mul (2 * l)
      have s1 : ∫ x, (l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖ + w x * ‖f x‖ ^ 2) ∂μ
          = ∫ x, (l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖) ∂μ + ∫ x, w x * ‖f x‖ ^ 2 ∂μ :=
        integral_add (i1.sub i2) h2
      have s2 : ∫ x, (l ^ 2 * (w x)⁻¹ - 2 * l * ‖f x‖) ∂μ
          = ∫ x, l ^ 2 * (w x)⁻¹ ∂μ - ∫ x, 2 * l * ‖f x‖ ∂μ := integral_sub i1 i2
      rw [s1, s2, integral_const_mul, integral_const_mul]
    rw [ea] at h0
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hI : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  have hsq : ‖∫ x, f x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hI 2
  nlinarith

theorem weight_comparison (n k : ℕ) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (1 + ∑ j, a j) ^ (k + 1) ≤ ((n : ℝ) + 1) ^ k * (1 + ∑ j, a j ^ (k + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
    (Fin.cons 1 a) (by intro i _; positivity) (by simp; field_simp)
    (by intro i _; refine Fin.cases ?_ ?_ i <;> simp [ha]) (k + 1)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, one_pow] at h
  have e : 1 / ((n : ℝ) + 1) * (1 + ∑ j, a j) = (1 + ∑ j, a j) / ((n : ℝ) + 1) := by ring
  rw [e, div_pow, div_le_iff₀ (by positivity)] at h
  calc (1 + ∑ j, a j) ^ (k + 1)
      ≤ 1 / ((n : ℝ) + 1) * (1 + ∑ j, a j ^ (k + 1)) * ((n : ℝ) + 1) ^ (k + 1) := h
    _ = ((n : ℝ) + 1) ^ k * (1 + ∑ j, a j ^ (k + 1)) := by rw [pow_succ]; field_simp

theorem weight_comparison_lower (n s : ℕ) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    1 + ∑ j, a j ^ s ≤ ((n : ℝ) + 1) * (1 + ∑ j, a j) ^ s := by
  have hS : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have h1 : (1 : ℝ) ≤ (1 + ∑ j, a j) ^ s := one_le_pow₀ (by linarith)
  have h2 : ∀ j, a j ^ s ≤ (1 + ∑ j, a j) ^ s := fun j =>
    pow_le_pow_left₀ (ha j) (by
      have := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)
      linarith) s
  have h3 : ∑ j, a j ^ s ≤ ∑ _j : Fin n, (1 + ∑ j, a j) ^ s := Finset.sum_le_sum fun j _ => h2 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap

open scoped NNReal

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem form_operator_unique (j : V →L[ℂ] H) (g : H → V)
    (hg : ∀ v f, inner ℂ v (g f) = inner ℂ (j v) f) (f : H) : g f = adjoint j f := by
  apply ext_inner_left ℂ
  intro v
  rw [hg, adjoint_inner_right]

theorem operator_of_form_plus_bounded (j : V →L[ℂ] H) (B : H →L[ℂ] H) (u : V) (f : H) :
    (∀ v, inner ℂ v u + inner ℂ (j v) (B (j u)) = inner ℂ (j v) f) ↔ u = adjoint j (f - B (j u)) := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro v
    rw [adjoint_inner_right, inner_sub_right, ← h v]; ring
  · intro h v
    have := congrArg (fun x => inner ℂ v x) h
    simp only [adjoint_inner_right, inner_sub_right] at this
    rw [this]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap

open scoped NNReal

theorem bounded_integrand_limit (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => ∫ E, ‖Complex.exp (-(Complex.I * (E * t))) - 1‖ ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := fun (t : ℝ) (E : ℝ) => ‖Complex.exp (-(Complex.I * (E * t))) - 1‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => (4 : ℝ))
    (Eventually.of_forall fun t => by
      have : Continuous fun E : ℝ => ‖Complex.exp (-(Complex.I * (E * t))) - 1‖ ^ 2 := by fun_prop
      exact this.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun E => by
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : ‖Complex.exp (-(Complex.I * (E * t)))‖ = 1 := by
        rw [show -(Complex.I * ((E : ℂ) * t)) = ((-(E * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h1 : ‖Complex.exp (-(Complex.I * (E * t))) - 1‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-(Complex.I * (E * t)))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [h2]; norm_num
      nlinarith [norm_nonneg (Complex.exp (-(Complex.I * (E * t))) - 1)])
    (integrable_const _)
    (Eventually.of_forall fun E => by
      have : ContinuousAt (fun t : ℝ => ‖Complex.exp (-(Complex.I * (E * t))) - 1‖ ^ 2) 0 := by fun_prop
      simpa [ContinuousAt] using this.tendsto)
  simpa using key

theorem equivalent_norm_complete {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace V] (e : W ≃ₗ[ℂ] V) (C : ℝ) (K : ℝ≥0)
    (h1 : ∀ w, ‖e w‖ ≤ C * ‖w‖) (h2 : ∀ w, ‖w‖ ≤ K * ‖e w‖) : CompleteSpace W := by
  let f : W →L[ℂ] V := (e : W →ₗ[ℂ] V).mkContinuous C h1
  have hu : IsUniformEmbedding f :=
    ContinuousLinearMap.isUniformEmbedding_of_bound (f := f) (K := K) (by intro x; simpa [f] using h2 x)
  have hu' : IsUniformEmbedding (e.toEquiv : W → V) := hu
  exact (completeSpace_congr (e := e.toEquiv) hu').mpr inferInstance

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
