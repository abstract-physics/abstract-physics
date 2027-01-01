import Mathlib

/-!
# Collision integrability

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Set

/-- integrability of the weight in c variables, both directions -/
theorem weight_integrable_iff (c : ℕ) (hc : 0 < c) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin c) => (1 + ‖x‖ ^ 2) ^ (-s)) ↔ (c : ℝ) < 2 * s := by
  constructor
  · intro h
    have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    have h1 := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin c)))
      (f := fun r : ℝ => (1 + r ^ 2) ^ (-s))).mp h
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : IntegrableOn (fun u : ℝ => (2:ℝ)^(-s) * u ^ ((c:ℝ) - 1 - 2 * s)) (Ioi 1) := by
      refine Integrable.mono' (h1.mono_set (Ioi_subset_Ioi zero_le_one)) (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have hu1 : (1:ℝ) < u := hu
      have hu0 : 0 < u := by linarith
      have e1 : (u ^ (c - 1) : ℝ) = u ^ ((c:ℝ) - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hc]; simp
      have e2 : u ^ ((c:ℝ) - 1 - 2 * s) = u ^ ((c:ℝ) - 1) * (u ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
        congr 1; push_cast; ring
      have e3 : (2 * u ^ 2) ^ (-s) ≤ (1 + u ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at e3
      rw [Real.norm_of_nonneg (by positivity), e1, e2]
      have : 0 ≤ u ^ ((c:ℝ) - 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e3 this]
    have h3 : IntegrableOn (fun u : ℝ => u ^ ((c:ℝ) - 1 - 2 * s)) (Ioi 1) := by
      have := h2.const_mul ((2:ℝ)^s)
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only []
      rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; simp
    have := (integrableOn_Ioi_rpow_iff one_pos).mp h3
    linarith
  · intro h
    have h' : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) : ℕ) : ℝ) < 2 * s := by simpa using h
    have := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (EuclideanSpace ℝ (Fin c)))) h'
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only []; congr 1; ring

theorem radial_tail (c s : ℝ) : IntegrableOn (fun u : ℝ => u ^ (c - 1 - 2 * s)) (Set.Ioi 1) ↔ c < 2 * s := by
  rw [integrableOn_Ioi_rpow_iff one_pos]; constructor <;> intro h <;> linarith

theorem cases_of_the_criterion :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ)))
    ∧ Integrable (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)))
    ∧ ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ))) := by
  refine ⟨(weight_integrable_iff 1 (by norm_num) 1 (by norm_num)).mpr (by norm_num),
    (weight_integrable_iff 3 (by norm_num) 2 (by norm_num)).mpr (by norm_num), ?_⟩
  intro h
  have := (weight_integrable_iff 3 (by norm_num) 1 (by norm_num)).mp h
  norm_num at this

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
