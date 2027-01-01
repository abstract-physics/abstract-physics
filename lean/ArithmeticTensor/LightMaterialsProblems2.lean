import Mathlib

/-! Key steps of problems Q3, Q4, Q7, Q9, Q10, Q11 and Q12 of the plan for light in materials. -/

namespace ArithmeticTensor.LightMaterialsProblems2

open Matrix

/-- Three sectors in a ring. The charge of a sector is the difference of two neighbouring
links, so in the part that turns by a third the charge is `(1 - ω)` times the link order;
the size of this factor squared is three. -/
theorem boundary_factor (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) : (1 - ω) * (1 - ω ^ 2) = 3 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  linear_combination ω ^ 3 - 1 - h + h3 - (ω ^ 3 - 1)

/-- If one order `F` gives both the charge `q = l * F` and the converted light `B = c * F`,
two preparations satisfy `q a * B b - q b * B a = 0`. -/
theorem one_order_two_readings (l c Fa Fb : ℂ) :
    (l * Fa) * (c * Fb) - (l * Fb) * (c * Fa) = 0 := by ring

/-- The multiple of a body: if all labels
of a body are congruent to `s` modulo `d`, every composite of `h` of its parts has a label
congruent to `h * s` modulo `d`. The lattice of the differences is not changed by the multiple. -/
theorem multiple_of_body (h : ℕ) (d s : ℤ) (x : Fin h → ℤ) (hx : ∀ i, d ∣ x i - s) :
    d ∣ (∑ i, x i) - h * s := by
  have e : (∑ i, x i) - h * s = ∑ i, (x i - s) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  exact Finset.dvd_sum fun i _ => hx i

/-- Example: a body with the labels 2 and 4; its composites of two parts have the labels 4, 6, 8,
which generate the multiples of 2 and not of 4. -/
theorem multiple_of_body_example : Nat.gcd (Nat.gcd 4 6) 8 = 2 := by decide

/-- For the orders 2, 3, 4, 6 every class prime to the
order is `1` or `-1`, so with a common label `g` prime to `k` the least order with a mean field
is `g` itself; for the order five this fails. -/
theorem least_order_is_label :
    (∀ g : ZMod 2, IsUnit g → g = 1 ∨ g = -1) ∧ (∀ g : ZMod 3, IsUnit g → g = 1 ∨ g = -1) ∧
    (∀ g : ZMod 4, IsUnit g → g = 1 ∨ g = -1) ∧ (∀ g : ZMod 6, IsUnit g → g = 1 ∨ g = -1) ∧
    ¬ (∀ g : ZMod 5, IsUnit g → g = 1 ∨ g = -1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Number of pairs of places of `s` at the distance `d` in a ring of `n` steps. -/
def pairs (n : ℕ) (s : List ℕ) (d : ℕ) : ℕ :=
  ((s.product s).filter fun p => (p.1 + d) % n = p.2 % n).length

/-- Two different shares over a ring of eight steps of the scale with the same reading
for every pair distance (eight is the least number of steps for which this occurs). -/
theorem equal_pair_readings_eight :
    ∀ d < 8, pairs 8 [0, 1, 3, 4] d = pairs 8 [0, 1, 2, 5] d := by decide

/-- The same for two shares over twelve steps (not used in the paper). -/
theorem equal_pair_readings_twelve :
    ∀ d < 12, pairs 12 [0, 1, 4, 6] d = pairs 12 [0, 1, 3, 7] d := by decide

/-- The body with both senses, labels (phase, turn) `(1, 1)` and `(1, -1)`: index two. -/
theorem index_both_senses : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -2 := by
  simp [det_fin_two]

/-- A wave with its second harmonic of the opposite sense: index three, and the lattice
is that of the labels with `3 ∣ a - b`. -/
theorem index_wave_and_harmonic : (!![1, 1; 2, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -3 := by
  simp [det_fin_two]

theorem lattice_wave_and_harmonic (a b : ℤ) :
    (∃ x y : ℤ, a = x + 2 * y ∧ b = x - y) ↔ 3 ∣ a - b := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩; exact ⟨y, by ring⟩
  · rintro ⟨y, hy⟩; exact ⟨b + y, y, by linarith, by ring⟩

/-- With a coherent part of the label zero the lattice is the whole: no fractional winding. -/
theorem index_with_label_zero : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  simp [det_fin_two]

/-- The network of two lines at one and two fifths of the pump: five locked states. -/
theorem network_two_lines : (!![-2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = -5 := by
  simp [det_fin_two]

/-- Three lines at one, two and three sevenths of the pump: seven locked states. -/
theorem network_three_lines :
    (!![-2, 1, 0; -1, -1, 1; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℤ).det = 7 := by
  simp [det_fin_three]

/-- The class `x₁ + 2 x₂` modulo five is kept by both conversions of the first network. -/
theorem network_two_lines_class : (5 : ℤ) ∣ 1 * (-2) + 2 * 1 ∧ (5 : ℤ) ∣ 1 * 1 + 2 * 2 := by
  constructor <;> norm_num

/-- Q10: the turns of the phase of a pulse of the total label `j` that a material of the order
`k` cannot tell apart from its own returns: the classes `c` with `j * n ≡ c` modulo `k` are
the multiples of the greatest common divisor, so `k / gcd j k` values of the phase are told apart. -/
theorem phase_classes (j k c : ℤ) : (∃ n : ℤ, k ∣ j * n - c) ↔ (Int.gcd j k : ℤ) ∣ c := by
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (Int.gcd j k : ℤ) ∣ j * n := Dvd.dvd.mul_right (Int.gcd_dvd_left j k) n
    have h2 : (Int.gcd j k : ℤ) ∣ j * n - c := dvd_trans (Int.gcd_dvd_right j k) hn
    have := dvd_sub h1 h2
    simpa using this
  · rintro ⟨t, ht⟩
    refine ⟨Int.gcdA j k * t, ⟨-(Int.gcdB j k * t), ?_⟩⟩
    have hb := Int.gcd_eq_gcd_ab j k
    rw [ht, hb]; ring

/-- Q11: two equal three-fold layers. The index of a coincidence is a value of `a² - a b + b²`,
which never leaves the remainder two on division by three: the primes 2, 5, 11 do not occur. -/
theorem triangular_norm_mod_three : ∀ a b : ZMod 3, a ^ 2 - a * b + b ^ 2 ≠ 2 := by decide

/-- Q11: the indices seven, thirteen and nineteen occur. -/
theorem triangular_norms : (3 : ℤ) ^ 2 - 3 * 1 + 1 ^ 2 = 7 ∧ (4 : ℤ) ^ 2 - 4 * 1 + 1 ^ 2 = 13
    ∧ (5 : ℤ) ^ 2 - 5 * 2 + 2 ^ 2 = 19 := by norm_num

/-- Q11: two equal four-fold layers: `a² + b²` never leaves the remainder three on division
by four, so the primes 3, 7, 11 do not occur. -/
theorem square_norm_mod_four : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide

/-- Q12: a layer of the order `k` with two charged orders of the charges four and six and the
turn labels `a` and `b`. The neutral labels that light can read are the multiples of
`gcd k (3 a - 2 b)`. -/
theorem neutral_labels (k a b m : ℤ) :
    (∃ α β γ : ℤ, 4 * α + 6 * β = 0 ∧ m = α * a + β * b + γ * k)
      ↔ (Int.gcd k (3 * a - 2 * b) : ℤ) ∣ m := by
  constructor
  · rintro ⟨α, β, γ, h0, rfl⟩
    obtain ⟨t, h1, h2⟩ : ∃ t, α = 3 * t ∧ β = -2 * t := ⟨α / 3, by omega, by omega⟩
    have e : α * a + β * b + γ * k = t * (3 * a - 2 * b) + γ * k := by rw [h1, h2]; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) t)
      (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) γ)
  · rintro ⟨t, ht⟩
    have hb := Int.gcd_eq_gcd_ab k (3 * a - 2 * b)
    refine ⟨3 * (Int.gcdB k (3 * a - 2 * b) * t), -2 * (Int.gcdB k (3 * a - 2 * b) * t),
      Int.gcdA k (3 * a - 2 * b) * t, by ring, ?_⟩
    rw [ht, hb]; ring

/-- Q12: the label `3 a - 2 b` does not depend on the choice of the phase of the charge. -/
theorem neutral_label_fixed (a b c : ℤ) : 3 * (a + 4 * c) - 2 * (b + 6 * c) = 3 * a - 2 * b := by
  ring

end ArithmeticTensor.LightMaterialsProblems2
