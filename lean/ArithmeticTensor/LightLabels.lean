import Mathlib

/-!
# The labels of a body of light

On the closed three-dimensional space the operation of turning, `curl = 2 + 2 L·S`, falls into three parts;
`j` is the half-whole number of the place, `c = j + 1, j, j - 1` that of the part, and
`2 L·S = c (c + 1) - j (j + 1) - 2`.

* `three_rates` — the rates `2j + 2`, `0`, `-2j`: two senses and a stationary part of label zero.
* `triples_plus`, `triples_iff` — which triples `(n, a, b)` of labels occur, for one sense and for both;
  `no_label_below_two`, `parity_of_triples`.
* `lattice_index_two` — they span exactly the triples of even sum.
* `count_of_label` — a sense has `n² - 1` parts of the label `n`.
* `product_bodies` — the labels with `n = a + b` are `a, b ≥ 1`.
* `least_size` — energy times size reading is at least `4 N²`.
* `displacement_from_two_sizes`, `near_the_centre` — the displacement in time and the turn of large size.
-/

namespace ArithmeticTensor.LightLabels

/-- `curl` on the part `c`, for the place number `j`. -/
def rate (j c : ℚ) : ℚ := 2 + (c * (c + 1) - j * (j + 1) - 2)

theorem three_rates (j : ℚ) :
    rate j (j + 1) = 2 * j + 2 ∧ rate j j = 0 ∧ rate j (j - 1) = -(2 * j) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rate] <;> ring

/-- The parts of one sense with the label `n = k + 2`: the two half-whole numbers `(k + 2) / 2` and
`k / 2`, with projections `(k + 2) / 2 - i` and `k / 2 - l`; `a` is their sum, `b` their difference. -/
def OccursPlus (n a b : ℤ) : Prop :=
  ∃ k i l : ℤ, 0 ≤ k ∧ 0 ≤ i ∧ i ≤ k + 2 ∧ 0 ≤ l ∧ l ≤ k ∧ n = k + 2 ∧ a = k + 1 - i - l ∧ b = 1 - i + l

/-- The other sense: the two half-whole numbers exchanged. -/
def OccursMinus (n a b : ℤ) : Prop := OccursPlus n a (-b)

theorem triples_plus (n a b : ℤ) :
    OccursPlus n a b ↔ 2 ≤ n ∧ (n + a + b) % 2 = 0 ∧ |a + b| ≤ n ∧ |a - b| ≤ n - 2 := by
  constructor
  · rintro ⟨k, i, l, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    rw [abs_le] at h3 h4
    exact ⟨n - 2, (n - a - b) / 2, (n - 2 - a + b) / 2, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

theorem triples_iff (n a b : ℤ) :
    (OccursPlus n a b ∨ OccursMinus n a b) ↔
      2 ≤ n ∧ (n + a + b) % 2 = 0 ∧ |a| + |b| ≤ n ∧ (a * b = 0 → |a| + |b| ≤ n - 2) := by
  have hab : a * b = 0 ↔ a = 0 ∨ b = 0 := mul_eq_zero
  rw [OccursMinus, triples_plus, triples_plus, hab]
  rcases abs_cases a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (a + b) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (a - b) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  rcases abs_cases (a + -b) with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
  rcases abs_cases (a - -b) with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;>
  rw [h1, h2, h3, h4, h5, h6] <;> omega

theorem no_label_below_two {n a b : ℤ} (h : OccursPlus n a b) : 2 ≤ n := ((triples_plus _ _ _).mp h).1

theorem parity_of_triples {n a b : ℤ} (h : OccursPlus n a b) : (n + a + b) % 2 = 0 :=
  ((triples_plus _ _ _).mp h).2.1

/-- Four triples that occur span every triple of even sum: a sublattice of index two. -/
theorem lattice_index_two {n a b : ℤ} (h : (n + a + b) % 2 = 0) :
    OccursPlus 2 0 0 ∧ OccursPlus 3 1 0 ∧ OccursPlus 2 1 1 ∧ OccursMinus 2 1 (-1) ∧
    ∃ x y u v : ℤ, n = 2 * x + 3 * y + 2 * u + 2 * v ∧ a = y + u + v ∧ b = u - v := by
  refine ⟨(triples_plus _ _ _).mpr (by norm_num), (triples_plus _ _ _).mpr (by norm_num),
    (triples_plus _ _ _).mpr (by norm_num), (triples_plus _ _ _).mpr (by norm_num), ?_⟩
  exact ⟨-n - (a - n), n, (a - n + b) / 2, (a - n - b) / 2, by omega, by omega, by omega⟩

theorem count_of_label (k : ℕ) : (k + 3) * (k + 1) = (k + 2) ^ 2 - 1 := by
  have : (k + 2) ^ 2 = (k + 3) * (k + 1) + 1 := by ring
  omega

/-- The bodies with `n = a + b` are those with both labels at least one. -/
theorem product_bodies (a b : ℤ) : OccursPlus (a + b) a b ↔ 1 ≤ a ∧ 1 ≤ b := by
  rw [triples_plus]
  constructor
  · rintro ⟨h1, -, -, h4⟩; rw [abs_le] at h4; omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega

/-- The turn of size `R` reads `(R E + K / R) / 2`, and this is at least `2 N` for every `R`. -/
theorem least_size {E K N : ℝ} (hE : 0 < E) (hK : 0 < K) (hN : 0 ≤ N)
    (h : ∀ R : ℝ, 0 < R → 2 * N ≤ (R * E + K / R) / 2) : 4 * N ^ 2 ≤ E * K := by
  have hq : 0 < √(K / E) := Real.sqrt_pos.mpr (by positivity)
  have h1 := h _ hq
  have h2 : √(K / E) ^ 2 = K / E := Real.sq_sqrt (by positivity)
  have h3 : K / √(K / E) = √(K / E) * E := by
    rw [div_eq_iff hq.ne']
    have : √(K / E) * E * √(K / E) = √(K / E) ^ 2 * E := by ring
    rw [this, h2]; field_simp
  rw [h3] at h1
  have h4 : 2 * N ≤ √(K / E) * E := by linarith
  have h5 : (√(K / E) * E) ^ 2 = E * K := by rw [mul_pow, h2]; field_simp
  nlinarith

/-- Component in time of the turn of size `R`, at the time `t` and the squared distance `r2`. -/
noncomputable def Ht (R t r2 : ℝ) : ℝ := (R + (t ^ 2 + r2) / R) / 2

/-- Component along a place coordinate `x`. -/
noncomputable def Hx (R t x : ℝ) : ℝ := t * x / R

theorem displacement_from_two_sizes {R S : ℝ} (hR : R ≠ 0) (hS : S ≠ 0) (t r2 x : ℝ) :
    R * Ht R t r2 - S * Ht S t r2 = (R ^ 2 - S ^ 2) / 2 ∧ R * Hx R t x - S * Hx S t x = 0 := by
  constructor
  · simp only [Ht]; field_simp; ring
  · simp only [Hx]; field_simp; ring

/-- Near the centre the turn of size `R`, taken `2 / R` times, is the displacement in time up to terms
of the order (distance / size) squared. -/
theorem near_the_centre {R : ℝ} (hR : 0 < R) (t r2 x : ℝ) (hr : 0 ≤ r2) :
    |2 / R * Ht R t r2 - 1| = (t ^ 2 + r2) / R ^ 2 ∧ |2 / R * Hx R t x| = 2 * |t * x| / R ^ 2 := by
  constructor
  · have : 2 / R * Ht R t r2 - 1 = (t ^ 2 + r2) / R ^ 2 := by simp only [Ht]; field_simp; ring
    rw [this, abs_of_nonneg (by positivity)]
  · have : 2 / R * Hx R t x = 2 * (t * x) / R ^ 2 := by simp only [Hx]; field_simp
    rw [this, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2)]; norm_num

end ArithmeticTensor.LightLabels
