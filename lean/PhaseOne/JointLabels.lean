import Mathlib

/-!
# Joint labels of commuting operators, and readings with units

Statements of the four papers of phase one:

Joint spectral projections (I.11, III.1):
* `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum` — for two commuting
  resolutions of the identity `P i`, `Q j`, the products `P i * Q j` are again a resolution of the identity.
* `joint_projection_reads_first`, `joint_projection_reads_second` — on the range of `P i * Q j` the operators
  `A = ∑ a i • P i` and `B = ∑ b j • Q j` have the values `a i` and `b j`: the pair is a joint label.
* `label_of_block` — a label that is not one-dimensional: if `C` has the value `c` on the range of a
  projection `P` that commutes with a family of operators, every operator of the family maps that range into
  itself and `C` keeps the value `c` there.
* `sharp_reading` — the mean of `A` in a state carried by one projection is its value there (one
  implication).
* `joint_projection_reads_product`, `joint_selection_rule`, `joint_weight_conserved` — the statements of note
  P12 in joint form: a product reads the product of the values; an operator commuting with all the projections
  has no part between different joint labels; the weights of the joint labels are kept by such an evolution.
* `coordinate_resolution`, `coordinate_resolution_sum` — a concrete family satisfying the hypotheses.
* `noncommuting_with_joint_label` — two operators that do not commute can still share an eigenvector.

Readings with units (I.7):
* `calibrated_reading_unit_free` — the ratio of a reading to its value on a reference is unchanged by a
  change of unit.
* `power_law_constant` — under changes of units a power law keeps its form and its constant changes by the
  stated factor.
* `power_law_constant_rpow` — the same for a real exponent and positive readings and units.
* `ratio_not_shift_invariant`, `affine_reading_invariant` — a reading with a free zero: the ratio of values
  depends on the zero, the ratio of differences does not depend on zero or unit.
* `affine_relation_keeps_form` — a relation with two constants keeps its form when both are rescaled.
* `conversion_constants_compose` — if two proportionalities hold, the third constant is their product.
* `reading_not_injective` — two pairs of integers with equal sums (an illustration only).

The matrix statements hold over any commutative ring; the statements on units are over the reals
(`power_law_constant` with a natural exponent).
-/

namespace PhaseOne

open Matrix

variable {n ι κ R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [CommRing R]

theorem joint_projection_idem (P : ι → Matrix n n R) (Q : κ → Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) (i : ι)
    (j : κ) : (P i * Q j) * (P i * Q j) = P i * Q j := by
  calc (P i * Q j) * (P i * Q j) = P i * (Q j * P i) * Q j := by simp only [Matrix.mul_assoc]
    _ = P i * (P i * Q j) * Q j := by rw [hc]
    _ = (P i * P i) * (Q j * Q j) := by simp only [Matrix.mul_assoc]
    _ = P i * Q j := by rw [hP, hQ]; simp

theorem joint_projection_orthogonal (P : ι → Matrix n n R) (Q : κ → Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) (i i' : ι)
    (j j' : κ) (h : (i, j) ≠ (i', j')) : (P i * Q j) * (P i' * Q j') = 0 := by
  have e : (P i * Q j) * (P i' * Q j') = (P i * P i') * (Q j * Q j') := by
    calc (P i * Q j) * (P i' * Q j') = P i * (Q j * P i') * Q j' := by simp only [Matrix.mul_assoc]
      _ = P i * (P i' * Q j) * Q j' := by rw [hc]
      _ = (P i * P i') * (Q j * Q j') := by simp only [Matrix.mul_assoc]
  rw [e, hP, hQ]
  by_cases hi : i = i'
  · by_cases hj : j = j'
    · exact absurd (by rw [hi, hj]) h
    · simp [hj]
  · simp [hi]

theorem joint_projection_sum (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (sP : ∑ i, P i = 1)
    (sQ : ∑ j, Q j = 1) : ∑ i, ∑ j, P i * Q j = 1 := by
  simp_rw [← Matrix.mul_sum, sQ, Matrix.mul_one, sP]

theorem joint_projection_reads_first (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (a : ι → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (i : ι) (j : κ) :
    (∑ i', a i' • P i') * (P i * Q j) = a i • (P i * Q j) := by
  rw [Matrix.sum_mul]
  have e : ∀ i' ∈ (Finset.univ : Finset ι), (a i' • P i') * (P i * Q j)
      = if i' = i then a i • (P i * Q j) else 0 := by
    intro i' _
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, hP]
    by_cases h : i' = i
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl e]
  simp

theorem joint_projection_reads_second (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (b : κ → R)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) (i : ι)
    (j : κ) : (∑ j', b j' • Q j') * (P i * Q j) = b j • (P i * Q j) := by
  rw [hc i j, joint_projection_reads_first Q P b hQ j i]

/-- A label that need not be one-dimensional: on the range of a projection `P` commuting with an operator `T`
and on which `C` has the value `c`, the operator `T` maps the range into itself and `C` keeps the value. -/
theorem label_of_block (C P T : Matrix n n R) (c : R) (hPP : P * P = P) (hC : C * P = c • P)
    (hT : T * P = P * T) : P * (T * P) = T * P ∧ C * (T * P) = c • (T * P) := by
  constructor
  · rw [hT, ← Matrix.mul_assoc, hPP]
  · rw [hT, ← Matrix.mul_assoc, hC, Matrix.smul_mul]

/-- The mean of `∑ a i • P i` in a state carried by one projection is the value there. -/
theorem sharp_reading (P : ι → Matrix n n R) (a : ι → R) (ρ : Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (i : ι) (hρ : P i * ρ = ρ) :
    ((∑ i', a i' • P i') * ρ).trace = a i * ρ.trace := by
  have e : (∑ i', a i' • P i') * ρ = a i • ρ := by
    conv_lhs => rw [← hρ]
    rw [Matrix.sum_mul]
    have e' : ∀ i' ∈ (Finset.univ : Finset ι), (a i' • P i') * (P i * ρ) = if i' = i then a i • (P i * ρ) else 0 := by
      intro i' _
      rw [Matrix.smul_mul, ← Matrix.mul_assoc, hP]
      by_cases h : i' = i
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl e']
    simp [hρ]
  rw [e, Matrix.trace_smul, smul_eq_mul]

theorem joint_projection_reads_product (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (a : ι → R) (b : κ → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i) (i : ι)
    (j : κ) : ((∑ i', a i' • P i') * (∑ j', b j' • Q j')) * (P i * Q j) = (a i * b j) • (P i * Q j) := by
  rw [Matrix.mul_assoc, joint_projection_reads_second P Q b hQ hc, Matrix.mul_smul,
    joint_projection_reads_first P Q a hP, smul_smul, mul_comm]

/-- Selection rule: an operator commuting with all the projections has no part between two different joint
labels. -/
theorem joint_selection_rule (P : ι → Matrix n n R) (Q : κ → Matrix n n R) (T : Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hc : ∀ i j, P i * Q j = Q j * P i)
    (hTP : ∀ i, T * P i = P i * T) (hTQ : ∀ j, T * Q j = Q j * T) (i i' : ι) (j j' : κ)
    (h : (i, j) ≠ (i', j')) : (P i * Q j) * T * (P i' * Q j') = 0 := by
  have e : T * (P i' * Q j') = (P i' * Q j') * T := by
    rw [← Matrix.mul_assoc, hTP, Matrix.mul_assoc, hTQ, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, joint_projection_orthogonal P Q hP hQ hc i i' j j' h,
    Matrix.zero_mul]

/-- The weight of a projection `J` in a state is kept by an evolution `ρ ↦ U ρ V` (`V U = 1`) that commutes
with `J`. -/
theorem joint_weight_conserved (J U V ρ : Matrix n n R) (hVU : V * U = 1) (hU : U * J = J * U) :
    (U * ρ * V * J).trace = (ρ * J).trace := by
  have e : U * ρ * V * J = U * (ρ * V * J) := by simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  have e2 : ρ * V * J * U = ρ * (V * U) * J := by
    simp only [Matrix.mul_assoc]
    rw [← hU]
  rw [e2, hVU, Matrix.mul_one]

/-- A concrete family satisfying the hypotheses: the coordinate projections. -/
theorem coordinate_resolution (i i' : n) :
    (Matrix.diagonal fun k => if k = i then (1 : R) else 0) * (Matrix.diagonal fun k => if k = i' then (1 : R) else 0)
      = if i = i' then (Matrix.diagonal fun k => if k = i then (1 : R) else 0) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : i = i'
  · subst h
    simp only [if_true]
    congr 1
    funext k
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  · simp only [h, if_false]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext k
    by_cases hk : k = i
    · have hk' : ¬ k = i' := fun e => h (hk.symm.trans e)
      rw [if_pos hk, if_neg hk']
      simp
    · rw [if_neg hk]
      simp

theorem coordinate_resolution_sum :
    ∑ i : n, (Matrix.diagonal fun k => if k = i then (1 : R) else 0) = 1 := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : r = c
  · simp [h]
  · simp [h]

/-- Two operators that do not commute can share an eigenvector: a joint label on a proper subspace. -/
theorem noncommuting_with_joint_label :
    (!![1, 0, 0; 0, 2, 0; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ) * !![5, 0, 0; 0, 0, 1; 0, 1, 0]
        ≠ !![5, 0, 0; 0, 0, 1; 0, 1, 0] * !![1, 0, 0; 0, 2, 0; 0, 0, 3]
      ∧ (!![1, 0, 0; 0, 2, 0; 0, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ).mulVec ![1, 0, 0] = (1 : ℤ) • ![1, 0, 0]
      ∧ (!![5, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).mulVec ![1, 0, 0] = (5 : ℤ) • ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  · ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Readings with units -/

theorem calibrated_reading_unit_free (q qref u : ℝ) (hu : u ≠ 0) (hq : qref ≠ 0) :
    (q / u) / (qref / u) = q / qref := by
  field_simp

/-- A power law `q₁ = k q₂ ^ p` between two readings keeps its form under changes of the two units, with the
constant multiplied by `u₂ ^ p / u₁`. -/
theorem power_law_constant (q1 q2 k u1 u2 : ℝ) (p : ℕ) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (h : q1 = k * q2 ^ p) : q1 / u1 = (k * u2 ^ p / u1) * (q2 / u2) ^ p := by
  rw [h, div_pow]
  field_simp

/-- The same for a real exponent, positive readings and positive units. -/
theorem power_law_constant_rpow (q1 q2 k u1 u2 p : ℝ) (hq2 : 0 < q2) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (h : q1 = k * q2 ^ p) : q1 / u1 = (k * u2 ^ p / u1) * (q2 / u2) ^ p := by
  rw [h, Real.div_rpow hq2.le hu2.le]
  have h1 : u2 ^ p ≠ 0 := (Real.rpow_pos_of_pos hu2 p).ne'
  field_simp

/-- A reading with a free zero: the ratio of two values is changed by a change of the zero. -/
theorem ratio_not_shift_invariant : ((3 : ℝ) + 1) / (2 + 1) ≠ 3 / 2 := by norm_num

/-- For any two different values the ratio is changed by some change of the zero. -/
theorem ratio_depends_on_zero (x y : ℝ) (hy : y ≠ 0) (h : x ≠ y) :
    ∃ c : ℝ, y + c ≠ 0 ∧ (x + c) / (y + c) ≠ x / y := by
  refine ⟨y, by simpa [← two_mul] using hy, ?_⟩
  intro e
  have h2 : y + y ≠ 0 := by simpa [← two_mul] using hy
  rw [div_eq_div_iff h2 hy] at e
  apply h
  have : y * (y - x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 hy
  · linarith

/-- The ratio of differences does not depend on the zero or on the unit. -/
theorem affine_reading_invariant (x x0 x1 c u : ℝ) (hu : u ≠ 0) (h : x1 ≠ x0) :
    ((x + c) / u - (x0 + c) / u) / ((x1 + c) / u - (x0 + c) / u) = (x - x0) / (x1 - x0) := by
  have h' : x1 - x0 ≠ 0 := sub_ne_zero.mpr h
  have e1 : (x + c) / u - (x0 + c) / u = (x - x0) / u := by field_simp; ring
  have e2 : (x1 + c) / u - (x0 + c) / u = (x1 - x0) / u := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- A relation with two constants keeps its form when both constants are rescaled. -/
theorem affine_relation_keeps_form (q1 q2 a b u1 u2 : ℝ) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (h : q1 = a * q2 + b) :
    q1 / u1 = (a * u2 / u1) * (q2 / u2) + b / u1 := by
  rw [h]
  field_simp

/-- If two proportionalities hold, the third conversion constant is the product of the two. -/
theorem conversion_constants_compose (q1 q2 q3 k12 k23 : ℝ) (h12 : q1 = k12 * q2) (h23 : q2 = k23 * q3) :
    q1 = (k12 * k23) * q3 := by
  rw [h12, h23, mul_assoc]

/-- Two pairs of integers with equal sums (an illustration that a reading need not be one-to-one). -/
theorem reading_not_injective : ∃ G G' : ℤ × ℤ, G ≠ G' ∧ G.1 + G.2 = G'.1 + G'.2 :=
  ⟨(1, 2), (2, 1), by decide, by decide⟩

end PhaseOne
