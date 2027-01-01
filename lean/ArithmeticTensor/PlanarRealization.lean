import Mathlib

/-!
# Planar realization of pairwise distances

The topical paper on arithmetic tensor geometry, chapter 4.

* `gram_of_points` — for points of a real inner product space the array
  `(d(i,0)² + d(j,0)² - d(i,j)²) / 2` is the inner product of the positions relative to the point `0`.
* `distances_of_gram` — conversely vectors whose inner products are that array, formed from a
  non-negative array of distances with zero diagonal, have these distances.
* `independent_of_unit_gram` — three vectors with inner products `1` on the diagonal and `1/2` off it
  are linearly independent.
* `no_four_unit_points` — four points at distance one from each other do not lie in a space of
  dimension at most two.
* `three_unit_points_gram` — the trace `2` and the determinant `3/4` of the corresponding array of
  three such points, which are those of the eigenvalues `3/2` and `1/2`.
-/

namespace ArithmeticTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_of_points (x0 xi xj : E) :
    (dist xi x0 ^ 2 + dist xj x0 ^ 2 - dist xi xj ^ 2) / 2 = (inner ℝ (xi - x0) (xj - x0)) := by
  have key : ∀ a b : E, (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 = inner ℝ a b := by
    intro a b
    rw [norm_sub_sq_real]
    ring
  have h : xi - xj = (xi - x0) - (xj - x0) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
  exact key _ _

theorem distances_of_gram {ι : Type*} (y : ι → E) (d : ι → ι → ℝ) (d0 : ι → ℝ)
    (hd : ∀ i j, 0 ≤ d i j) (hd0 : ∀ i, 0 ≤ d0 i) (hdiag : ∀ i, d i i = 0)
    (hB : ∀ i j, (inner ℝ (y i) (y j)) = (d0 i ^ 2 + d0 j ^ 2 - d i j ^ 2) / 2) :
    (∀ i, ‖y i‖ = d0 i) ∧ ∀ i j, ‖y i - y j‖ = d i j := by
  have hsq : ∀ i, ‖y i‖ ^ 2 = d0 i ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, hB i i, hdiag i]
    ring
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) (hd0 i) two_ne_zero).mp (hsq i)
  · have h : ‖y i - y j‖ ^ 2 = d i j ^ 2 := by
      rw [norm_sub_sq_real, hsq i, hsq j, hB i j]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (hd i j) two_ne_zero).mp h

theorem independent_of_unit_gram (y : Fin 3 → E) (h1 : ∀ i, (inner ℝ (y i) (y i)) = 1)
    (h2 : ∀ i j, i ≠ j → (inner ℝ (y i) (y j)) = 1 / 2) : LinearIndependent ℝ y := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ j, ∑ i, g i * (inner ℝ (y j) (y i)) = 0 := by
    intro j
    have := congrArg (fun v => (inner ℝ (y j) (v))) hg
    simp only [inner_sum, inner_smul_right, inner_zero_right] at this
    exact this
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [Fin.sum_univ_three] at k0 k1 k2
  rw [h1 0, h2 0 1 (by decide), h2 0 2 (by decide)] at k0
  rw [h1 1, h2 1 0 (by decide), h2 1 2 (by decide)] at k1
  rw [h1 2, h2 2 0 (by decide), h2 2 1 (by decide)] at k2
  intro i
  fin_cases i
  · show g 0 = 0; linarith
  · show g 1 = 0; linarith
  · show g 2 = 0; linarith

theorem no_four_unit_points [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ 2) (x0 : E)
    (x : Fin 3 → E) (h0 : ∀ i, dist (x i) x0 = 1) (hx : ∀ i j, i ≠ j → dist (x i) (x j) = 1) :
    False := by
  have hind : LinearIndependent ℝ fun i => x i - x0 := by
    apply independent_of_unit_gram
    · intro i
      rw [← gram_of_points, h0 i, dist_self]
      norm_num
    · intro i j hij
      rw [← gram_of_points, h0 i, h0 j, hx i j hij]
      norm_num
  have := hind.fintype_card_le_finrank
  simp at this
  omega

theorem three_unit_points_gram :
    (1 : ℝ) + 1 = 3 / 2 + 1 / 2 ∧ (1 : ℝ) * 1 - 1 / 2 * (1 / 2) = 3 / 2 * (1 / 2) := by
  constructor <;> norm_num

end ArithmeticTensor
