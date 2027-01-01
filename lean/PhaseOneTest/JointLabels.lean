import PhaseOne.JointLabels

/-!
Tests of `PhaseOne.JointLabels`.
-/

namespace PhaseOneTest

open PhaseOne Matrix

theorem test_joint_projection_idem (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) :
    (P 0 * Q 1) * (P 0 * Q 1) = P 0 * Q 1 :=
  joint_projection_idem P Q hP hQ hc 0 1

theorem test_joint_projection_orthogonal (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) :
    (P 0 * Q 1) * (P 0 * Q 0) = 0 :=
  joint_projection_orthogonal P Q hP hQ hc 0 0 1 0 (by decide)

theorem test_joint_projection_sum (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ) (sP : ∑ i, P i = 1)
    (sQ : ∑ j, Q j = 1) : ∑ i, ∑ j, P i * Q j = 1 :=
  joint_projection_sum P Q sP sQ

theorem test_joint_projection_reads_first (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) :
    (∑ i', (![3, 7] : Fin 2 → ℚ) i' • P i') * (P 1 * Q 0) = (7 : ℚ) • (P 1 * Q 0) :=
  joint_projection_reads_first P Q ![3, 7] hP 1 0

theorem test_joint_projection_reads_second (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) :
    (∑ j', (![3, 7] : Fin 2 → ℚ) j' • Q j') * (P 1 * Q 0) = (3 : ℚ) • (P 1 * Q 0) :=
  joint_projection_reads_second P Q ![3, 7] hQ hc 1 0

theorem test_label_of_block (C P T : Matrix (Fin 4) (Fin 4) ℚ) (hPP : P * P = P)
    (hC : C * P = (2 : ℚ) • P) (hT : T * P = P * T) : C * (T * P) = (2 : ℚ) • (T * P) :=
  (label_of_block C P T 2 hPP hC hT).2

theorem test_sharp_reading (P : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ) (ρ : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hρ : P 1 * ρ = ρ) :
    ((∑ i', (![3, 7] : Fin 2 → ℚ) i' • P i') * ρ).trace = 7 * ρ.trace :=
  sharp_reading P ![3, 7] ρ hP 1 hρ

/-- A length of six units read in units of three, against a reference of two units: the ratio is three. -/
theorem test_calibrated_reading_unit_free : ((6 : ℝ) / 3) / (2 / 3) = 6 / 2 :=
  calibrated_reading_unit_free 6 2 3 (by norm_num) (by norm_num)

theorem test_power_law_constant (q1 q2 : ℝ) (h : q1 = 5 * q2 ^ 2) :
    q1 / 10 = (5 * (3 : ℝ) ^ 2 / 10) * (q2 / 3) ^ 2 :=
  power_law_constant q1 q2 5 10 3 2 (by norm_num) (by norm_num) h

theorem test_reading_not_injective : ∃ G G' : ℤ × ℤ, G ≠ G' ∧ G.1 + G.2 = G'.1 + G'.2 :=
  reading_not_injective

/-- A concrete instance: the coordinate projections on three points, taken for both families. -/
theorem test_joint_projection_concrete (i j : Fin 3) :
    ((Matrix.diagonal fun k => if k = i then (1 : ℤ) else 0) * (Matrix.diagonal fun k => if k = j then (1 : ℤ) else 0))
      * ((Matrix.diagonal fun k => if k = i then (1 : ℤ) else 0) * (Matrix.diagonal fun k => if k = j then (1 : ℤ) else 0))
      = (Matrix.diagonal fun k => if k = i then (1 : ℤ) else 0) * (Matrix.diagonal fun k => if k = j then (1 : ℤ) else 0) :=
  joint_projection_idem (fun i : Fin 3 => Matrix.diagonal fun k => if k = i then (1 : ℤ) else 0)
    (fun j : Fin 3 => Matrix.diagonal fun k => if k = j then (1 : ℤ) else 0)
    coordinate_resolution coordinate_resolution
    (fun i j => by rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext k; ring) i j

theorem test_coordinate_resolution_sum :
    ∑ i : Fin 3, (Matrix.diagonal fun k => if k = i then (1 : ℤ) else 0) = 1 :=
  coordinate_resolution_sum

theorem test_joint_projection_reads_product (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ) (a b : Fin 2 → ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) :
    ((∑ i', a i' • P i') * (∑ j', b j' • Q j')) * (P 0 * Q 1) = (a 0 * b 1) • (P 0 * Q 1) :=
  joint_projection_reads_product P Q a b hP hQ hc 0 1

theorem test_joint_selection_rule (P Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ) (T : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i)
    (hTP : ∀ i, T * P i = P i * T) (hTQ : ∀ j, T * Q j = Q j * T) :
    (P 0 * Q 0) * T * (P 0 * Q 1) = 0 :=
  joint_selection_rule P Q T hP hQ hc hTP hTQ 0 0 0 1 (by decide)

theorem test_joint_weight_conserved (J U V ρ : Matrix (Fin 4) (Fin 4) ℚ) (hVU : V * U = 1)
    (hU : U * J = J * U) : (U * ρ * V * J).trace = (ρ * J).trace :=
  joint_weight_conserved J U V ρ hVU hU

theorem test_noncommuting_with_joint_label :
    (!![1, 0, 0; 0, 2, 0; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ) * !![5, 0, 0; 0, 0, 1; 0, 1, 0]
        ≠ !![5, 0, 0; 0, 0, 1; 0, 1, 0] * !![1, 0, 0; 0, 2, 0; 0, 0, 3] :=
  noncommuting_with_joint_label.1

theorem test_noncommuting_shared_vector :
    (!![5, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).mulVec ![1, 0, 0] = (5 : ℤ) • ![1, 0, 0] :=
  noncommuting_with_joint_label.2.2

theorem test_power_law_constant_rpow (q1 : ℝ) (h : q1 = 5 * (4 : ℝ) ^ (1 / 2 : ℝ)) :
    q1 / 3 = (5 * (2 : ℝ) ^ (1 / 2 : ℝ) / 3) * ((4 : ℝ) / 2) ^ (1 / 2 : ℝ) :=
  power_law_constant_rpow q1 4 5 3 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) h

theorem test_ratio_not_shift_invariant : ((3 : ℝ) + 1) / (2 + 1) ≠ 3 / 2 := ratio_not_shift_invariant

theorem test_affine_reading_invariant (x : ℝ) :
    ((x + 7) / 3 - ((0 : ℝ) + 7) / 3) / (((1 : ℝ) + 7) / 3 - ((0 : ℝ) + 7) / 3) = (x - 0) / (1 - 0) :=
  affine_reading_invariant x 0 1 7 3 (by norm_num) (by norm_num)

theorem test_affine_relation_keeps_form (q1 q2 : ℝ) (h : q1 = 1 * q2 + 1) :
    q1 / 2 = (1 * 3 / 2) * (q2 / 3) + 1 / 2 :=
  affine_relation_keeps_form q1 q2 1 1 2 3 (by norm_num) (by norm_num) h

theorem test_conversion_constants_compose (q1 q2 q3 : ℝ) (h12 : q1 = 2 * q2) (h23 : q2 = 3 * q3) :
    q1 = (2 * 3) * q3 :=
  conversion_constants_compose q1 q2 q3 2 3 h12 h23

end PhaseOneTest
#print axioms PhaseOne.joint_projection_idem
#print axioms PhaseOne.joint_projection_orthogonal
#print axioms PhaseOne.joint_projection_sum
#print axioms PhaseOne.joint_projection_reads_first
#print axioms PhaseOne.joint_projection_reads_second
#print axioms PhaseOne.label_of_block
#print axioms PhaseOne.sharp_reading
#print axioms PhaseOne.joint_projection_reads_product
#print axioms PhaseOne.joint_selection_rule
#print axioms PhaseOne.joint_weight_conserved
#print axioms PhaseOne.coordinate_resolution
#print axioms PhaseOne.coordinate_resolution_sum
#print axioms PhaseOne.noncommuting_with_joint_label
#print axioms PhaseOne.calibrated_reading_unit_free
#print axioms PhaseOne.power_law_constant
#print axioms PhaseOne.power_law_constant_rpow
#print axioms PhaseOne.ratio_not_shift_invariant
#print axioms PhaseOne.affine_reading_invariant
#print axioms PhaseOne.affine_relation_keeps_form
#print axioms PhaseOne.conversion_constants_compose
#print axioms PhaseOne.reading_not_injective
