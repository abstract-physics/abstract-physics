import Mathlib

/-!
# Capacity from cost

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open Filter Topology MeasureTheory

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The counting step: on a subspace where the cost is at most `c ‖ψ‖²`, if the part of each vector
outside a cut-off `P` is at most `ε` times its cost and `ε c < 1`, then the cut-off is one to one on
the subspace. -/
theorem cutoff_injective_on_low (P : E →ₗ[𝕜] E) (Q : E → ℝ) (S : Submodule 𝕜 E) (ε c : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ ∈ S, ‖ψ - P ψ‖ ^ 2 ≤ ε * Q ψ) (hεc : ε * c < 1) :
    ∀ ψ ∈ S, P ψ = 0 → ψ = 0 := by
  intro ψ hψ hP
  have a := h2 ψ hψ
  rw [hP, sub_zero] at a
  have b := h1 ψ hψ
  have hn : 0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
  have : ‖ψ‖ ^ 2 ≤ ε * c * ‖ψ‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left b hε]
  have h0 : ‖ψ‖ ^ 2 = 0 := by nlinarith
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- Hence the bound on the number of levels: the dimension of such a subspace is at most the rank of the
cut-off. -/
theorem level_count_bound (P : E →ₗ[𝕜] E) [FiniteDimensional 𝕜 (LinearMap.range P)] (Q : E → ℝ)
    (S : Submodule 𝕜 E) (ε c : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ ∈ S, ‖ψ - P ψ‖ ^ 2 ≤ ε * Q ψ) (hεc : ε * c < 1) :
    Module.finrank 𝕜 S ≤ Module.finrank 𝕜 (LinearMap.range P) := by
  have hinj : Function.Injective (P.domRestrict S) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := cutoff_injective_on_low P Q S ε c hε h1 h2 hεc x.1 x.2 (by simpa using hx)
    exact Subtype.ext this
  have hle : LinearMap.range (P.domRestrict S) ≤ LinearMap.range P := by
    rintro y ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  calc Module.finrank 𝕜 S = Module.finrank 𝕜 (LinearMap.range (P.domRestrict S)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range P) := Submodule.finrank_mono hle

/-- The count with the threshold itself, with no condition on the costs of the low weights: if the cost
of every vector cut off to nought is at least `W ‖ψ‖²`, and the cost is at most `c ‖ψ‖²` on a subspace
with `c < W`, the cut-off is one to one there. -/
theorem threshold_injective_on_low (P : E →ₗ[𝕜] E) (Q : E → ℝ) (S : Submodule 𝕜 E) (c W : ℝ)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ : E, P ψ = 0 → W * ‖ψ‖ ^ 2 ≤ Q ψ) (hcW : c < W) :
    ∀ ψ ∈ S, P ψ = 0 → ψ = 0 := by
  intro ψ hψ hP
  have a := h2 ψ hP
  have b := h1 ψ hψ
  have hn : 0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
  have h0 : ‖ψ‖ ^ 2 = 0 := by nlinarith
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- Hence the theory's count: the dimension of the subspace is at most the rank of the cut-off whenever
`c < W`. -/
theorem threshold_level_count (P : E →ₗ[𝕜] E) [FiniteDimensional 𝕜 (LinearMap.range P)] (Q : E → ℝ)
    (S : Submodule 𝕜 E) (c W : ℝ)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ : E, P ψ = 0 → W * ‖ψ‖ ^ 2 ≤ Q ψ) (hcW : c < W) :
    Module.finrank 𝕜 S ≤ Module.finrank 𝕜 (LinearMap.range P) := by
  have hinj : Function.Injective (P.domRestrict S) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := threshold_injective_on_low P Q S c W h1 h2 hcW x.1 x.2 (by simpa using hx)
    exact Subtype.ext this
  have hle : LinearMap.range (P.domRestrict S) ≤ LinearMap.range P := by
    rintro y ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  calc Module.finrank 𝕜 S = Module.finrank 𝕜 (LinearMap.range (P.domRestrict S)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range P) := Submodule.finrank_mono hle

/-- The low subspace itself has finite dimension (so that the comparison of dimensions above is not
between a space of infinite dimension, counted as nought, and the rank). -/
theorem low_subspace_finite (P : E →ₗ[𝕜] E) [FiniteDimensional 𝕜 (LinearMap.range P)] (Q : E → ℝ)
    (S : Submodule 𝕜 E) (c W : ℝ)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ : E, P ψ = 0 → W * ‖ψ‖ ^ 2 ≤ Q ψ) (hcW : c < W) :
    FiniteDimensional 𝕜 S := by
  have hinj : Function.Injective (P.rangeRestrict.domRestrict S) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : P x.1 = 0 := by
      have := congrArg Subtype.val hx
      simpa using this
    exact Subtype.ext (threshold_injective_on_low P Q S c W h1 h2 hcW x.1 x.2 hx')
  exact FiniteDimensional.of_injective _ hinj

/-- The low subspace has finite dimension also in the form with the constant `ε`. -/
theorem low_subspace_finite_eps (P : E →ₗ[𝕜] E) [FiniteDimensional 𝕜 (LinearMap.range P)] (Q : E → ℝ)
    (S : Submodule 𝕜 E) (ε c : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ ψ ∈ S, Q ψ ≤ c * ‖ψ‖ ^ 2) (h2 : ∀ ψ ∈ S, ‖ψ - P ψ‖ ^ 2 ≤ ε * Q ψ) (hεc : ε * c < 1) :
    FiniteDimensional 𝕜 S := by
  have hinj : Function.Injective (P.rangeRestrict.domRestrict S) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : P x.1 = 0 := by
      have := congrArg Subtype.val hx
      simpa using this
    exact Subtype.ext (cutoff_injective_on_low P Q S ε c hε h1 h2 hεc x.1 x.2 hx')
  exact FiniteDimensional.of_injective _ hinj

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

set_option linter.style.header false

open Filter Topology MeasureTheory

variable {ι : Type*} [DecidableEq ι]

/-- The tail bound for weights: if the cost dominates `Σ w_i ψ_i²` with `w_i ≥ 0` everywhere and
`w_i ≥ W > 0` outside a set of low labels, the part outside is at most the cost over `W`. -/
theorem tail_bound_from_cost (s low : Finset ι) (w ψ : ι → ℝ) (W Q : ℝ) (hW : 0 < W)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hwW : ∀ i ∈ s, i ∉ low → W ≤ w i)
    (hQ : ∑ i ∈ s, w i * ψ i ^ 2 ≤ Q) :
    ∑ i ∈ s.filter (fun i => i ∉ low), ψ i ^ 2 ≤ Q / W := by
  rw [le_div_iff₀ hW]
  calc (∑ i ∈ s.filter (fun i => i ∉ low), ψ i ^ 2) * W
      = ∑ i ∈ s.filter (fun i => i ∉ low), W * ψ i ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i ∈ s.filter (fun i => i ∉ low), w i * ψ i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter] at hi
        exact mul_le_mul_of_nonneg_right (hwW i hi.1 hi.2) (sq_nonneg _)
    _ ≤ ∑ i ∈ s, w i * ψ i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => mul_nonneg (hw0 i hi) (sq_nonneg _))
    _ ≤ Q := hQ

/-- The tail bound when the costs of the low weights may be negative but are bounded below by `−c`,
with the cost also at least the squared norm: the constant is then `(1 + c) / W`. -/
theorem tail_bound_general (s low : Finset ι) (w ψ : ι → ℝ) (W Q c : ℝ)
    (hW : 0 < W) (hc : 0 ≤ c) (hwc : ∀ i ∈ s, -c ≤ w i) (hwW : ∀ i ∈ s, i ∉ low → W ≤ w i)
    (hQ : ∑ i ∈ s, w i * ψ i ^ 2 ≤ Q) (hnorm : ∑ i ∈ s, ψ i ^ 2 ≤ Q) :
    ∑ i ∈ s.filter (fun i => i ∉ low), ψ i ^ 2 ≤ (1 + c) * Q / W := by
  rw [le_div_iff₀ hW]
  have hsplit : ∑ i ∈ s, w i * ψ i ^ 2
      = ∑ i ∈ s.filter (fun i => i ∉ low), w i * ψ i ^ 2
        + ∑ i ∈ s.filter (fun i => ¬ i ∉ low), w i * ψ i ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => i ∉ low) _).symm
  have hlow : -c * ∑ i ∈ s, ψ i ^ 2 ≤ ∑ i ∈ s.filter (fun i => ¬ i ∉ low), w i * ψ i ^ 2 := by
    have h1 : ∑ i ∈ s.filter (fun i => ¬ i ∉ low), (-c) * ψ i ^ 2
        ≤ ∑ i ∈ s.filter (fun i => ¬ i ∉ low), w i * ψ i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hwc i (Finset.mem_filter.mp hi).1) (sq_nonneg _)
    have h2 : ∑ i ∈ s.filter (fun i => ¬ i ∉ low), ψ i ^ 2 ≤ ∑ i ∈ s, ψ i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
    rw [← Finset.mul_sum] at h1
    nlinarith
  have htail : (∑ i ∈ s.filter (fun i => i ∉ low), ψ i ^ 2) * W
      ≤ ∑ i ∈ s.filter (fun i => i ∉ low), w i * ψ i ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hwW i hi.1 hi.2) (sq_nonneg _)
  nlinarith

/-- Without the condition on the low weights the constant fails: for the cost
`Q ψ = −ψ₀² + 10 ψ₁² + (√(5/2) ψ₀ + ψ₁)²`, which is at least `ψ₀² + ψ₁²`, the vector
`(−√(2/5), 1)` has cost `48/5` while ten times its part of weight one is `10`. -/
theorem cost_counterexample :
    (-((-(Real.sqrt (2 / 5))) ^ 2) + 10 * (1 : ℝ) ^ 2
        + (Real.sqrt (5 / 2) * (-(Real.sqrt (2 / 5))) + 1) ^ 2 = 48 / 5) ∧ ((48 : ℝ) / 5 < 10 * 1 ^ 2) := by
  have h1 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt (5 / 2) * Real.sqrt (2 / 5) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  constructor
  · have : Real.sqrt (5 / 2) * (-(Real.sqrt (2 / 5))) + 1 = 0 := by linarith
    rw [this]
    nlinarith [h1]
  · norm_num

/-- The cost of the counterexample is at least the squared norm, and at least
`−ψ₀² + 10 ψ₁²`. -/
theorem cost_counterexample_bounds (x y : ℝ) :
    x ^ 2 + y ^ 2 ≤ -x ^ 2 + 10 * y ^ 2 + (Real.sqrt (5 / 2) * x + y) ^ 2 ∧
    -x ^ 2 + 10 * y ^ 2 ≤ -x ^ 2 + 10 * y ^ 2 + (Real.sqrt (5 / 2) * x + y) ^ 2 := by
  have h1 : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have key : -x ^ 2 + 10 * y ^ 2 + (Real.sqrt (5 / 2) * x + y) ^ 2 - (x ^ 2 + y ^ 2)
        = (1 / 2) * x ^ 2 + 2 * Real.sqrt (5 / 2) * x * y + 10 * y ^ 2 := by
      have : (Real.sqrt (5 / 2) * x + y) ^ 2 = Real.sqrt (5 / 2) ^ 2 * x ^ 2
          + 2 * Real.sqrt (5 / 2) * x * y + y ^ 2 := by ring
      rw [this, h1]; ring
    have pos : 0 ≤ (1 / 2) * x ^ 2 + 2 * Real.sqrt (5 / 2) * x * y + 10 * y ^ 2 := by
      have : (1 / 2) * x ^ 2 + 2 * Real.sqrt (5 / 2) * x * y + 10 * y ^ 2
          = (1 / 2) * (x + 2 * Real.sqrt (5 / 2) * y) ^ 2 + (10 - 2 * Real.sqrt (5 / 2) ^ 2) * y ^ 2 := by
        ring
      rw [this, h1]
      have : (0 : ℝ) ≤ (10 - 2 * (5 / 2)) * y ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith [sq_nonneg (x + 2 * Real.sqrt (5 / 2) * y)]
    linarith
  · nlinarith [sq_nonneg (Real.sqrt (5 / 2) * x + y)]

/-- A bounded response packs infinitely many weights into one window: `k² / (1 + k²) < 1` for every
weight. -/
theorem bounded_response_in_window (k : ℤ) : ((k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

end

end AbstractPhysics.AbstractStructure.QuantumTheory
