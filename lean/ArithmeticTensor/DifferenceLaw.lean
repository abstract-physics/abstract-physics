import Mathlib

/-!
# The law of light in whole numbers: differences on a network of (time, place, scale)

`d` directions of any kind (time, places, scale); a site is a vector of whole numbers; `A i x` is a whole
number on the link from `x` in the direction `i`. `F i j` is the count round the elementary face.

* `face_antisymm`, `boundary_of_boundary` — the sum of the faces round a cell is zero: an identity of whole
  numbers, for every `A`.
* `unchanged_by_labels` — a change of the labels of the sites changes no face.
* `source_kept` — the source, the boundary of the order `G`, has itself no boundary, for every
  antisymmetric `G`, whatever the weights in it.
* `count_of_faces` — the number of faces for `4` and `5` directions: `6 = 3 + 3` and `10 = 3 + 3 + 3 + 1`.
* `across_rate`, `along_rate`, `three_parts_same_rate` — an advance `P` along places and scale: every part
  across it has the same rate `P · P`, the part along it the rate zero.
-/

namespace ArithmeticTensor.DifferenceLaw

variable {d : ℕ}

abbrev Site (d : ℕ) := Fin d → ℤ

def e (i : Fin d) : Site d := Pi.single i 1

/-- The difference along `i`. -/
def D {R : Type*} [AddCommGroup R] (i : Fin d) (f : Site d → R) (x : Site d) : R := f (x + e i) - f x

theorem D_comm {R : Type*} [AddCommGroup R] (i j : Fin d) (f : Site d → R) (x : Site d) :
    D i (D j f) x = D j (D i f) x := by
  simp only [D]
  rw [add_right_comm x (e i) (e j)]
  abel

/-- The count round the face in the directions `i`, `j`. -/
def F {R : Type*} [AddCommGroup R] (A : Fin d → Site d → R) (i j : Fin d) (x : Site d) : R :=
  D i (A j) x - D j (A i) x

theorem face_antisymm {R : Type*} [AddCommGroup R] (A : Fin d → Site d → R) (i j : Fin d) (x : Site d) :
    F A i j x = -F A j i x := by simp only [F]; abel

theorem D_sub {R : Type*} [AddCommGroup R] (i : Fin d) (f g : Site d → R) (x : Site d) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by simp only [D]; abel

theorem boundary_of_boundary {R : Type*} [AddCommGroup R] (A : Fin d → Site d → R) (i j k : Fin d)
    (x : Site d) : D i (F A j k) x + D j (F A k i) x + D k (F A i j) x = 0 := by
  have h1 : D i (F A j k) x = D i (D j (A k)) x - D i (D k (A j)) x := D_sub i _ _ x
  have h2 : D j (F A k i) x = D j (D k (A i)) x - D j (D i (A k)) x := D_sub j _ _ x
  have h3 : D k (F A i j) x = D k (D i (A j)) x - D k (D j (A i)) x := D_sub k _ _ x
  rw [h1, h2, h3, D_comm i j, D_comm i k, D_comm j k]
  abel

theorem unchanged_by_labels {R : Type*} [AddCommGroup R] (A : Fin d → Site d → R) (l : Site d → R)
    (i j : Fin d) (x : Site d) : F (fun k y => A k y + D k l y) i j x = F A i j x := by
  have h : ∀ (i : Fin d) (f g : Site d → R), D i (fun y => f y + g y) x = D i f x + D i g x :=
    fun i f g => by simp only [D]; abel
  simp only [F]
  rw [h i, h j, D_comm i j l x]
  abel

/-- The source belonging to an order `G` on the faces. -/
def source {R : Type*} [AddCommGroup R] (G : Fin d → Fin d → Site d → R) (j : Fin d) (x : Site d) : R :=
  ∑ i, D i (G i j) x

theorem source_kept (G : Fin d → Fin d → Site d → ℝ) (hG : ∀ i j x, G i j x = -G j i x) (x : Site d) :
    ∑ j, D j (source G j) x = 0 := by
  have h1 : ∀ j, D j (source G j) x = ∑ i, D j (D i (G i j)) x := fun j => by
    simp only [D, source, Finset.sum_sub_distrib]
  have h2 : ∑ j, ∑ i, D j (D i (G i j)) x = -∑ j, ∑ i, D j (D i (G i j)) x := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_comm]
    have : G i j = fun y => -G j i y := funext fun y => hG i j y
    rw [this]
    simp only [D]; ring
  simp only [h1]
  linarith

theorem count_of_faces : Nat.choose 4 2 = 3 + 3 ∧ Nat.choose 5 2 = 3 + 3 + 3 + 1 := by decide

/-! ### The rates of the parts -/

/-- The double difference on an advance `P`: `v ↦ (P · P) v - (P · v) P`. -/
def W {n : ℕ} (P v : Fin n → ℝ) : Fin n → ℝ := fun i => (∑ k, P k * P k) * v i - (∑ k, P k * v k) * P i

theorem across_rate {n : ℕ} (P v : Fin n → ℝ) (h : ∑ k, P k * v k = 0) :
    W P v = fun i => (∑ k, P k * P k) * v i := by
  funext i; simp [W, h]

theorem along_rate {n : ℕ} (P : Fin n → ℝ) : W P P = 0 := by
  funext i; simp [W]

/-- Three places and the scale, the advance `(q, 0, 0, κ)`: the two directions across it in the places
and the third `(κ, 0, 0, -q)` all have the rate `q² + κ²`. -/
theorem three_parts_same_rate (q κ : ℝ) :
    W ![q, 0, 0, κ] ![0, 1, 0, 0] = (q ^ 2 + κ ^ 2) • ![0, 1, 0, 0] ∧
    W ![q, 0, 0, κ] ![0, 0, 1, 0] = (q ^ 2 + κ ^ 2) • ![0, 0, 1, 0] ∧
    W ![q, 0, 0, κ] ![κ, 0, 0, -q] = (q ^ 2 + κ ^ 2) • ![κ, 0, 0, -q] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [W, Fin.sum_univ_four] <;> ring

end ArithmeticTensor.DifferenceLaw
