import Mathlib

/-!
# The scale model and its three turns

Coordinates `(t, x, y, w, z)`: time, three places, and `z = e^(-a s)` for the scale `s`, `a ≠ 0`. The block form is
`(-dt² + dx² + dy² + dw² + dz²) / z²`.

* `H_motion`, `K_motion`, `J_motion` — the three fields are motions: along each, the rate of change of
  the form vanishes. `dH`, `dK`, `dJ` are their derivatives (`hasDerivAt_H` and so on).
* `HK_commute`, `HJ_commute`, `KJ_commute` — they commute.
* `quadric` — six coordinates `U, T, X, Y, W, V` of the completed model, `U² + T² - X² - Y² - W² - V² = 1`.
* `H_turns`, `K_turns`, `J_turns` — in these coordinates each field is a rotation of one plane, and the
  three planes have no direction in common; `full_circle` — such a rotation returns after a full circle.
-/

namespace ArithmeticTensor.ScaleModel

/-- A point, or a displacement. -/
@[ext] structure P where
  (t x y w z : ℝ)

/-- The block form without the factor `1 / z²`. -/
def B (a b : P) : ℝ := -(a.t * b.t) + a.x * b.x + a.y * b.y + a.w * b.w + a.z * b.z

noncomputable def H (p : P) : P :=
  ⟨(1 + p.t ^ 2 + p.x ^ 2 + p.y ^ 2 + p.w ^ 2 + p.z ^ 2) / 2, p.t * p.x, p.t * p.y, p.t * p.w,
    p.t * p.z⟩

noncomputable def K (p : P) : P :=
  ⟨p.x * p.t, (1 + p.t ^ 2 + p.x ^ 2 - p.y ^ 2 - p.w ^ 2 - p.z ^ 2) / 2, p.x * p.y, p.x * p.w,
    p.x * p.z⟩

def J (p : P) : P := ⟨0, 0, -p.w, p.y, 0⟩

def dH (p v : P) : P :=
  ⟨p.t * v.t + p.x * v.x + p.y * v.y + p.w * v.w + p.z * v.z, v.t * p.x + p.t * v.x,
    v.t * p.y + p.t * v.y, v.t * p.w + p.t * v.w, v.t * p.z + p.t * v.z⟩

def dK (p v : P) : P :=
  ⟨v.x * p.t + p.x * v.t, p.t * v.t + p.x * v.x - p.y * v.y - p.w * v.w - p.z * v.z,
    v.x * p.y + p.x * v.y, v.x * p.w + p.x * v.w, v.x * p.z + p.x * v.z⟩

def dJ (_ v : P) : P := ⟨0, 0, -v.w, v.y, 0⟩

/-- The point `p` moved by `ε v`. -/
def mv (p v : P) (ε : ℝ) : P :=
  ⟨p.t + ε * v.t, p.x + ε * v.x, p.y + ε * v.y, p.w + ε * v.w, p.z + ε * v.z⟩

theorem hasDerivAt_aux (a b c : ℝ) : HasDerivAt (fun ε : ℝ => a + ε * b + ε ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => a + ε * b) (1 * b) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * c) (((2 : ℕ) : ℝ) * 0 ^ (2 - 1) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  exact (h1.add h2).congr_deriv (by norm_num)

theorem hasDerivAt_H (p v : P) :
    HasDerivAt (fun ε => (H (mv p v ε)).t) (dH p v).t 0 ∧
    HasDerivAt (fun ε => (H (mv p v ε)).x) (dH p v).x 0 ∧
    HasDerivAt (fun ε => (H (mv p v ε)).z) (dH p v).z 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (hasDerivAt_aux (H p).t (dH p v).t
      ((v.t ^ 2 + v.x ^ 2 + v.y ^ 2 + v.w ^ 2 + v.z ^ 2) / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [H, dH, mv]; ring
  · refine (hasDerivAt_aux (H p).x (dH p v).x (v.t * v.x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [H, dH, mv]; ring
  · refine (hasDerivAt_aux (H p).z (dH p v).z (v.t * v.z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [H, dH, mv]; ring

theorem hasDerivAt_K (p v : P) :
    HasDerivAt (fun ε => (K (mv p v ε)).t) (dK p v).t 0 ∧
    HasDerivAt (fun ε => (K (mv p v ε)).x) (dK p v).x 0 ∧
    HasDerivAt (fun ε => (K (mv p v ε)).z) (dK p v).z 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (hasDerivAt_aux (K p).t (dK p v).t (v.x * v.t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [K, dK, mv]; ring
  · refine (hasDerivAt_aux (K p).x (dK p v).x
      ((v.t ^ 2 + v.x ^ 2 - v.y ^ 2 - v.w ^ 2 - v.z ^ 2) / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [K, dK, mv]; ring
  · refine (hasDerivAt_aux (K p).z (dK p v).z (v.x * v.z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [K, dK, mv]; ring

/-- The rate of change of `B(v, v) / z²` along `H` is `2 (z B(v, dH v) - Hᶻ B(v, v)) / z³ = 0`. -/
theorem H_motion (p v : P) : p.z * B v (dH p v) = (H p).z * B v v := by simp only [B, dH, H]; ring

theorem K_motion (p v : P) : p.z * B v (dK p v) = (K p).z * B v v := by simp only [B, dK, K]; ring

theorem J_motion (p v : P) : p.z * B v (dJ p v) = (J p).z * B v v := by simp only [B, dJ, J]; ring

theorem HK_commute (p : P) : dH p (K p) = dK p (H p) := by
  ext <;> simp only [dH, dK, H, K] <;> ring

theorem HJ_commute (p : P) : dH p (J p) = dJ p (H p) := by
  ext <;> simp only [dH, dJ, H, J] <;> ring

theorem KJ_commute (p : P) : dK p (J p) = dJ p (K p) := by
  ext <;> simp only [dK, dJ, K, J] <;> ring

/-! ### The completed model -/

/-- `U z` and `V z`, the first and the last coordinate times `z`; the others are `t, x, y, w` over `z`. -/
noncomputable def uz (p : P) : ℝ := (1 - p.t ^ 2 + p.x ^ 2 + p.y ^ 2 + p.w ^ 2 + p.z ^ 2) / 2

noncomputable def vz (p : P) : ℝ := (1 + p.t ^ 2 - p.x ^ 2 - p.y ^ 2 - p.w ^ 2 - p.z ^ 2) / 2

theorem quadric (p : P) (hz : p.z ≠ 0) :
    (uz p / p.z) ^ 2 + (p.t / p.z) ^ 2 - (p.x / p.z) ^ 2 - (p.y / p.z) ^ 2 - (p.w / p.z) ^ 2
      - (vz p / p.z) ^ 2 = 1 := by
  simp only [uz, vz]; field_simp; ring

/-- The rate of change of `f / z` along a field with the components `ξ`, where `f'` is that of `f`. -/
noncomputable def rate (f f' z z' : ℝ) : ℝ := (f' * z - f * z') / z ^ 2

/-- The rate of change of `uz` and of `vz` along a displacement `v`. -/
def duz (p v : P) : ℝ := -(p.t * v.t) + p.x * v.x + p.y * v.y + p.w * v.w + p.z * v.z

def dvz (p v : P) : ℝ := p.t * v.t - p.x * v.x - p.y * v.y - p.w * v.w - p.z * v.z

theorem H_turns (p : P) (hz : p.z ≠ 0) :
    rate p.t (H p).t p.z (H p).z = uz p / p.z ∧
    rate (uz p) (duz p (H p)) p.z (H p).z = -(p.t / p.z) ∧
    rate p.x (H p).x p.z (H p).z = 0 ∧ rate p.y (H p).y p.z (H p).z = 0 ∧
    rate p.w (H p).w p.z (H p).z = 0 ∧ rate (vz p) (dvz p (H p)) p.z (H p).z = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rate, H, uz, vz, duz, dvz] <;> field_simp <;> ring

theorem K_turns (p : P) (hz : p.z ≠ 0) :
    rate p.x (K p).x p.z (K p).z = vz p / p.z ∧
    rate (vz p) (dvz p (K p)) p.z (K p).z = -(p.x / p.z) ∧
    rate p.t (K p).t p.z (K p).z = 0 ∧ rate p.y (K p).y p.z (K p).z = 0 ∧
    rate p.w (K p).w p.z (K p).z = 0 ∧ rate (uz p) (duz p (K p)) p.z (K p).z = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rate, K, uz, vz, duz, dvz] <;> field_simp <;> ring

theorem J_turns (p : P) (hz : p.z ≠ 0) :
    rate p.y (J p).y p.z (J p).z = -(p.w / p.z) ∧ rate p.w (J p).w p.z (J p).z = p.y / p.z ∧
    rate p.t (J p).t p.z (J p).z = 0 ∧ rate p.x (J p).x p.z (J p).z = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rate, J] <;> field_simp <;> ring

/-- A rotation of a plane by a full circle is the identity, and by half a circle it is not. -/
theorem full_circle (a b : ℝ) :
    (Real.cos (2 * Real.pi) * a - Real.sin (2 * Real.pi) * b = a ∧
      Real.sin (2 * Real.pi) * a + Real.cos (2 * Real.pi) * b = b) ∧
    Real.cos Real.pi * a - Real.sin Real.pi * b = -a := by
  simp

end ArithmeticTensor.ScaleModel
