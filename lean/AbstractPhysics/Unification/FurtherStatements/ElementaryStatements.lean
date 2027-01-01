import Mathlib
import AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.CollisionIntegrability

/-!
# Further statements: elementary statements of the four papers

Node of the theory: `Unification`. Statements of the four papers of phase one whose proofs in
the text are elementary and are stated here formally, in whole or in part.

* Paper I: I.02.X03, I.03.T07, I.03.X03, I.20.X02, I.04.X01, I.13.T05, I.21.X02, I.09.X01,
  I.09.X03, I.10.P01, I.10.X01, I.16.X01, I.16.X02.
* Paper II: II.02.X01, II.03.P01, II.03.X01, II.05.P01, II.05.T02, II.05.X01, II.04.T03, II.04.X01,
  II.04.X02, II.08.C01, II.08.X01, II.10.C03, II.10.C05, II.10.C07, II.10.T01, II.10.X01.
* Paper III: III.01.T07, III.01.X02, III.02.T06, III.04.X01, III.04.T07, III.06.T02, III.07.X01,
  III.09.X01, III.09.X02.
* Paper IV: IV.02.T08, IV.04.X01, IV.03.C02, IV.03.X02, IV.03.T07, IV.06.T02, IV.08.X02,
  IV.08.X03.

Tests on concrete instances: `PhaseOneTest.ElementaryStatements`.
-/

open scoped TensorProduct ComplexOrder

namespace AbstractPhysics.Unification.FurtherStatements

section Mechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Work and kinetic energy (II.05.T02): along a history with rate `v` and acceleration `a` at
`t`, the kinetic energy `m ‖v‖² / 2` changes at the rate `(m a) · v`. With `m a = F` this is the
power `F · v` of the force, for any force. -/
theorem kinetic_energy_rate (m : ℝ) (v : ℝ → E) (a : E) (t : ℝ) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => m / 2 * ‖v s‖ ^ 2) (inner ℝ (m • a) (v t)) t := by
  have h := (hv.norm_sq).const_mul (m / 2)
  convert h using 1
  rw [inner_smul_left, real_inner_comm]
  simp
  ring

/-- A force proportional to the rate (II.05.X01): with `m a = F - γ v` the kinetic energy changes
at the rate `F · v - γ ‖v‖²`; the second term is not positive for `γ ≥ 0`. -/
theorem damped_energy_rate (m γ : ℝ) (v : ℝ → E) (a F : E) (t : ℝ) (hv : HasDerivAt v a t)
    (hF : m • a = F - γ • v t) :
    HasDerivAt (fun s => m / 2 * ‖v s‖ ^ 2) (inner ℝ F (v t) - γ * ‖v t‖ ^ 2) t := by
  have h := kinetic_energy_rate m v a t hv
  rw [hF, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at h
  simpa using h

omit [InnerProductSpace ℝ E] in
theorem damping_term_nonpos (γ : ℝ) (hγ : 0 ≤ γ) (w : E) : -(γ * ‖w‖ ^ 2) ≤ 0 := by
  have := mul_nonneg hγ (sq_nonneg ‖w‖)
  linarith

/-- A Lagrangian of degree one (II.04.X02): for `L(v) = μ ‖v‖` the momentum `p = μ v / ‖v‖`
satisfies `p · v - L = 0` for every `v ≠ 0`. -/
theorem degree_one_energy_zero (μ : ℝ) (v : E) (hv : v ≠ 0) :
    inner ℝ ((μ / ‖v‖) • v) v - μ * ‖v‖ = 0 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [inner_smul_left, real_inner_self_eq_norm_sq]
  simp
  field_simp
  ring

/-- The momentum of a Lagrangian of degree one depends only on the direction of the rate
(II.04.X02): `v` and `c v` with `c > 0` have the same momentum, so the map is not one to one. -/
theorem degree_one_momentum_direction (μ c : ℝ) (hc : 0 < c) (v : E) (hv : v ≠ 0) :
    (μ / ‖c • v‖) • (c • v) = (μ / ‖v‖) • v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

/-- A momentum that vanishes identically (II.04.X01): `L = v₁² / 2 - V` does not depend on the
second rate, so its derivative in that rate is zero at every rate. -/
theorem vanishing_momentum (v₁ V : ℝ) (v₂ : ℝ) :
    HasDerivAt (fun _ : ℝ => v₁ ^ 2 / 2 - V) 0 v₂ :=
  hasDerivAt_const v₂ _

end Mechanics

section Readings

/-- The converse when the readings separate states (IV.02.T08): if the family `O` of readings of
the second description separates its states and every reading agrees along the two evolutions,
then the map intertwines the evolutions. -/
theorem intertwines_of_separating {X Y ι : Type*} {Z : ι → Type*} (F : X → Y) (U : X → X)
    (V : Y → Y) (O : ∀ i, Y → Z i) (hsep : ∀ y y' : Y, (∀ i, O i y = O i y') → y = y')
    (h : ∀ i x, O i (F (U x)) = O i (V (F x))) : ∀ x, F (U x) = V (F x) :=
  fun x => hsep _ _ fun i => h i x

/-- A reading with no evolution of its own (I.16.X01): for states `(x, s)`, the reading `x` and
the evolution `(x, s) ↦ (x + s, s)`, no map of the reading alone reproduces the evolution. -/
theorem no_induced_evolution :
    ¬ ∃ f : ℝ → ℝ, ∀ p : ℝ × ℝ, f p.1 = p.1 + p.2 := by
  rintro ⟨f, hf⟩
  have h0 := hf (0, 0)
  have h1 := hf (0, 1)
  simp at h0 h1
  linarith

/-- A ratio with no global factor (I.03.X03): for `h(y) = y² + 1` and the factor `2`, the ratio
`h(2y) / h(y)` is `5/2` at `y = 1` and `37/10` at `y = 3`. -/
theorem ratio_depends_on_state :
    (((2 * 1 : ℝ)) ^ 2 + 1) / ((1 : ℝ) ^ 2 + 1) = 5 / 2 ∧
    (((2 * 3 : ℝ)) ^ 2 + 1) / ((3 : ℝ) ^ 2 + 1) = 37 / 10 ∧ (5 / 2 : ℝ) ≠ 37 / 10 := by
  norm_num

/-- Two ways in which the zero set grows (I.20.X02). (a) With `P(z) = z`, `φ = exp` and
`ψ(r) = e^{2r} - 1`, the changed rule `w² - 1` agrees with `ψ` along `φ`, and vanishes at `-1`,
which `φ` does not reach; `ψ` vanishes only at `0`. (b) With `ψ(r) = r (r - 1)` the changed
rule vanishes at `1`, where the rule `P = id` does not. -/
theorem zero_set_grows :
    (∀ r : ℝ, Real.exp r ^ 2 - 1 = Real.exp (2 * r) - 1) ∧ ((-1 : ℝ) ^ 2 - 1 = 0) ∧
    (∀ r : ℝ, Real.exp r ≠ -1) ∧ ((1 : ℝ) * (1 - 1) = 0 ∧ (1 : ℝ) ≠ 0) ∧
    (∀ r : ℝ, Real.exp (2 * r) - 1 = 0 ↔ r = 0) := by
  refine ⟨fun r => ?_, by norm_num, fun r => ?_, by norm_num, fun r => ⟨fun h => ?_, ?_⟩⟩
  · rw [← Real.exp_natCast_mul]; norm_num
  · have := Real.exp_pos r; linarith
  · have h1 : Real.exp (2 * r) = 1 := by linarith
    have h2 := (Real.exp_eq_one_iff (2 * r)).mp h1
    linarith
  · rintro rfl; simp

/-- The arithmetic of an example of composition (IV.04.X01): the product of the two statistical
states gives `0.72` and `0.02` to the two states of the middle sector, and equal weights in that
sector give `0.37` to each. -/
theorem composition_example :
    (0.9 * 0.8 : ℝ) = 0.72 ∧ (0.1 * 0.2 : ℝ) = 0.02 ∧ ((0.72 + 0.02) / 2 : ℝ) = 0.37 ∧
    (0.72 : ℝ) ≠ 0.37 := by
  norm_num

end Readings

section Algebra

/-- A source that is not cancellable (I.02.X03), in its algebra: with `X = diag(1, 0)`,
`K = diag(1, 2)` and `G = diag(g, 0)`: `X² = X`, `(X - K) G = 0`, and `X ≠ K`. -/
theorem not_cancellable (g : ℝ) :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] ∧
    ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 0; 0, 2]) * !![g, 0; 0, 0] = 0 ∧
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![1, 0; 0, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 1) 1
    simp at this

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- The label of a product is the sum (III.01.T07): if `Q₁ u = q₁ u` and `Q₂ v = q₂ v` then
`(Q₁ ⊗ 1 + 1 ⊗ Q₂)(u ⊗ v) = (q₁ + q₂) (u ⊗ v)`. -/
theorem label_of_product (Q₁ : V →ₗ[K] V) (Q₂ : W →ₗ[K] W) (u : V) (v : W) (q₁ q₂ : K)
    (h₁ : Q₁ u = q₁ • u) (h₂ : Q₂ v = q₂ • v) :
    (Q₁.rTensor W + Q₂.lTensor V) (u ⊗ₜ[K] v) = (q₁ + q₂) • (u ⊗ₜ[K] v) := by
  simp [h₁, h₂, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

variable {n : Type*} [Fintype n]

/-- Conservation and commutation (III.02.T06), for matrices: the pairing `Tr(ρ C)` vanishes for
every `ρ` exactly when `C = 0`. With `C = [A, H]`: the rate of the mean of `A` vanishes in every
state exactly when `A` commutes with `H` (the states span the matrices). -/
theorem trace_pairing_separates (C : Matrix n n ℂ) :
    (∀ ρ : Matrix n n ℂ, (ρ * C).trace = 0) ↔ C = 0 := by
  constructor
  · intro h
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (h C.conjTranspose)
  · rintro rfl ρ
    simp

end Algebra

section SecondGroup

/-- Three slices from one distribution of scales (I.10.X01): for `e^s = 1, 3` with equal weights,
the mean of `e^{2s}` is `5`, the square of the mean of `e^s` is `4`, and `e^{2 s̄}` at the mean of
`s` is `3`. -/
theorem three_slices :
    (((1 : ℝ) ^ 2 + 3 ^ 2) / 2 = 5) ∧ ((((1 : ℝ) + 3) / 2) ^ 2 = 4) ∧
    Real.exp (2 * ((Real.log 1 + Real.log 3) / 2)) = 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h : 2 * ((Real.log 1 + Real.log 3) / 2) = Real.log 3 := by rw [Real.log_one]; ring
  rw [h, Real.exp_log (by norm_num)]

/-- A decaying pair (I.16.X02): two states with the same initial reading and different scales
have different readings at every later time: `b δ (e^{-ct} - e^{-at}) / (a - c) ≠ 0` for `a ≠ c`,
`b ≠ 0`, `δ ≠ 0`, `t ≠ 0`. -/
theorem decaying_pair_separates (a b c δ t : ℝ) (hac : a ≠ c) (hb : b ≠ 0) (hδ : δ ≠ 0)
    (ht : t ≠ 0) : b * δ * (Real.exp (-(c * t)) - Real.exp (-(a * t))) / (a - c) ≠ 0 := by
  have h1 : Real.exp (-(c * t)) - Real.exp (-(a * t)) ≠ 0 := by
    intro h
    have h2 : -(c * t) = -(a * t) := Real.exp_injective (sub_eq_zero.mp h)
    have h3 : (a - c) * t = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hac (sub_eq_zero.mp h4)
    · exact ht h4
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hb hδ) h1) (sub_ne_zero.mpr hac)

/-- The second reading recovers the scale (I.16.X02): from `ẋ = -a x + b s` with `b ≠ 0`,
`s = (ẋ + a x) / b`. -/
theorem scale_from_two_readings (a b x s xdot : ℝ) (hb : b ≠ 0) (h : xdot = -a * x + b * s) :
    s = (xdot + a * x) / b := by
  rw [h]; field_simp; ring

/-- A form without null directions (II.03.X01): for the Euclidean form on the plane the only
null vector is zero. -/
theorem euclidean_null_is_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- The balance with the reservoir (II.10.C03): a step that keeps the sum of the two energies
changes the energy of the system by exactly what the reservoir loses. -/
theorem joint_step_balance (U U' E E' : ℝ) (h : U' + E' = U + E) : U' - U = -(E' - E) := by
  linarith

/-- A pure whole with mixed parts (III.04.X01): for the vector with components `c` on the two
diagonal pairs and `c * c = 1/2`, the reduced state of the first part is one half of the
identity. -/
theorem reduced_state_of_diagonal_pair (c : ℝ) (hc : c * c = 1 / 2) (i j : Fin 2) :
    ∑ k : Fin 2, (if i = k then c else 0) * (if j = k then c else 0)
      = if i = j then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hc]

/-- The reduced state of the second part, for the same vector (III.04.X01). -/
theorem reduced_state_of_diagonal_pair_second (c : ℝ) (hc : c * c = 1 / 2) (i j : Fin 2) :
    ∑ k : Fin 2, (if k = i then c else 0) * (if k = j then c else 0)
      = if i = j then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hc]

/-- Existence without joint compatibility (I.04.X01): modulo seven the relations `g = 1` and
`g = 2` each have a solution and have none in common; the solutions of `g² = 1` are closed under multiplication and
not under addition. -/
theorem modulo_seven_example :
    (∃ g : ZMod 7, g = 1) ∧ (∃ g : ZMod 7, g = 2) ∧ (¬ ∃ g : ZMod 7, g = 1 ∧ g = 2) ∧
    (∀ g h : ZMod 7, g ^ 2 = 1 → h ^ 2 = 1 → (g * h) ^ 2 = 1) ∧
    (∃ g h : ZMod 7, g ^ 2 = 1 ∧ h ^ 2 = 1 ∧ (g + h) ^ 2 ≠ 1) := by
  refine ⟨⟨1, rfl⟩, ⟨2, rfl⟩, by decide, fun g h hg hh => by rw [mul_pow, hg, hh, mul_one],
    ⟨1, 1, by decide⟩⟩

/-- Frequencies at two places (IV.03.T07 (i)): with `N₁ ω₁ = N₂ ω₂ = E / a` and `E ≠ 0`, the
local frequencies are in the inverse ratio of the clock rates. -/
theorem frequency_ratio (N₁ N₂ ω₁ ω₂ E a : ℝ) (hN₁ : N₁ ≠ 0) (hE : E ≠ 0) (ha : a ≠ 0)
    (h₁ : N₁ * ω₁ = E / a) (h₂ : N₂ * ω₂ = E / a) : ω₁ / ω₂ = N₂ / N₁ := by
  have hEa : E / a ≠ 0 := div_ne_zero hE ha
  have hω₂ : ω₂ ≠ 0 := by
    rintro rfl; rw [mul_zero] at h₂; exact hEa h₂.symm
  rw [div_eq_div_iff hω₂ hN₁]
  linarith

variable {R : Type*} [Ring R]

/-- Restriction to a reducing subspace (III.04.T07): if the projection `P` commutes with `H`,
every power of the compression `P H P` agrees with the power of `H` on the range of `P`. -/
theorem compression_powers (P H : R) (hP : P * P = P) (hc : P * H = H * P) (n : ℕ) :
    (P * H * P) ^ n * P = H ^ n * P := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : P * H * P * P = P * H := by
      calc P * H * P * P = P * H * (P * P) := by simp only [mul_assoc]
        _ = P * H * P := by rw [hP]
        _ = H * P * P := by rw [hc]
        _ = H * (P * P) := by simp only [mul_assoc]
        _ = H * P := by rw [hP]
        _ = P * H := hc.symm
    calc (P * H * P) ^ (k + 1) * P = (P * H * P) ^ k * (P * H * P * P) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = (P * H * P) ^ k * P * H := by rw [e]; simp only [mul_assoc]
      _ = H ^ k * P * H := by rw [ih]
      _ = H ^ k * (P * H) := by simp only [mul_assoc]
      _ = H ^ k * (H * P) := by rw [hc]
      _ = H ^ (k + 1) * P := by rw [pow_succ]; simp only [mul_assoc]

/-- The second order of the comparison (III.04.T07): for a projection `P`, the difference
`P H² P - (P H P)²` is `P H (1 - P) H P`. (That it vanishes exactly when `(1 - P) H P` has zero
norm, in a realization with an adjoint, is not part of this statement.) -/
theorem compression_second_order (P H : R) (hP : P * P = P) :
    P * H * H * P - (P * H * P) * (P * H * P) = P * H * (1 - P) * H * P := by
  have h : (P * H * P) * (P * H * P) = P * H * (P * P) * H * P := by noncomm_ring
  rw [h, hP]; noncomm_ring

end SecondGroup

section ThirdGroup

/-- No global factor (I.03.X03): for `h(y) = y² + 1` there is no constant `c` with
`h(2y) = c h(y)` for every `y`. -/
theorem no_global_factor : ¬ ∃ c : ℝ, ∀ y : ℝ, (2 * y) ^ 2 + 1 = c * (y ^ 2 + 1) := by
  rintro ⟨c, h⟩
  have h0 := h 0
  have h1 := h 1
  norm_num at h0 h1
  linarith

/-- The map from rates to momenta is not one to one (II.04.X01): for `L = v₁² / 2 - V` the
momenta are `(v₁, 0)`, so rates that differ in the second component have the same momenta. -/
theorem legendre_map_not_injective :
    ¬ Function.Injective (fun v : ℝ × ℝ => (v.1, (0 : ℝ))) := by
  intro h
  have h1 : ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := h rfl
  have h2 := congrArg Prod.snd h1
  norm_num at h2

/-- A joint step keeps the mean energy (II.10.C03): a step `T` on finitely many joint levels
with column sums one that moves weight only between levels of equal total energy `e` leaves the
mean of `e` unchanged, for every list of weights `p`. -/
theorem joint_step_keeps_mean_energy {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) (e p : ι → ℝ)
    (hcol : ∀ j, ∑ i, T i j = 1) (hsupp : ∀ i j, T i j ≠ 0 → e i = e j) :
    ∑ i, e i * ∑ j, T i j * p j = ∑ j, e j * p j := by
  have h : ∀ i j, e i * T i j = e j * T i j := by
    intro i j
    by_cases h0 : T i j = 0
    · simp [h0]
    · rw [hsupp i j h0]
  calc ∑ i, e i * ∑ j, T i j * p j = ∑ i, ∑ j, e i * T i j * p j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, e j * T i j * p j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h i j]
    _ = ∑ j, e j * p j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : ∑ i, e j * T i j * p j = e j * p j * ∑ i, T i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2, hcol j, mul_one]

/-- Pure states separate (III.02.T06): on a complex inner product space, a linear map whose
mean vanishes in every vector is zero. With the map `[A, H]`: the rate of the mean of `A`
vanishes in every pure state exactly when `A` commutes with `H`. -/
theorem pure_states_separate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (C : V →ₗ[ℂ] V) : (∀ x : V, inner ℂ (C x) x = 0) ↔ C = 0 :=
  inner_map_self_eq_zero C

end ThirdGroup

section FourthGroup

/-- Composition alone does not give integral weights (I.21.X02): the response `r ↦ r^√2`
composes, and it is the response of no whole weight. -/
theorem sqrt_two_response :
    (∀ r t : ℝ, 0 ≤ r → 0 ≤ t → (r * t) ^ (Real.sqrt 2) = r ^ (Real.sqrt 2) * t ^ (Real.sqrt 2)) ∧
    ¬ ∃ n : ℤ, ∀ r : ℝ, 0 < r → r ^ (Real.sqrt 2) = r ^ n := by
  refine ⟨fun r t hr ht => Real.mul_rpow hr ht, ?_⟩
  rintro ⟨n, h⟩
  have h2 := h 2 (by norm_num)
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num), Real.log_zpow] at h3
  have hlog : Real.log 2 ≠ 0 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
  have h4 : Real.sqrt 2 = (n : ℝ) := mul_right_cancel₀ hlog h3
  exact irrational_sqrt_two.ne_int n h4

/-- The Newtonian energy to first order (II.05.P01), with its remainder: for `u ≥ 0`,
`0 ≤ 1 + u/2 - √(1+u) ≤ u²/8`, and the energy `(1+φ) ε₀ √(1+u)` differs from
`ε₀ (1 + u/2 + φ)` by `ε₀ [(√(1+u) - 1 - u/2)(1+φ) + φ u / 2]`. -/
theorem newtonian_energy_remainder (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 + u / 2 - Real.sqrt (1 + u) ∧ 1 + u / 2 - Real.sqrt (1 + u) ≤ u ^ 2 / 8 := by
  set s := Real.sqrt (1 + u) with hs
  have hss : s * s = 1 + u := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs]; exact Real.one_le_sqrt.mpr (by linarith)
  have hu' : u = s * s - 1 := by linarith
  constructor
  · nlinarith [sq_nonneg (s - 1)]
  · have h := mul_nonneg (sq_nonneg (s - 1)) (show (0 : ℝ) ≤ (s + 1) ^ 2 - 4 by nlinarith)
    rw [hu']
    nlinarith [h]

theorem newtonian_energy_identity (ε₀ φ u s : ℝ) :
    (1 + φ) * (ε₀ * s) - ε₀ * (1 + u / 2 + φ) = ε₀ * ((s - 1 - u / 2) * (1 + φ) + φ * u / 2) := by
  ring

set_option maxRecDepth 100000 in
/-- A dense additive reading with no bound (IV.08.X03): the two points `53 log 3` and
`84 log 2` of the group generated by `log 2` and `log 3` differ by less than `22/10000`, while
the reading that counts the multiples of `log 2` takes the values `0` and `84` there. -/
theorem dense_reading_step :
    0 < 53 * Real.log 3 - 84 * Real.log 2 ∧ 53 * Real.log 3 - 84 * Real.log 2 < 22 / 10000 := by
  have h1 : (2 : ℝ) ^ 84 < 3 ^ 53 := by
    exact_mod_cast (by norm_num : (2 : ℕ) ^ 84 < 3 ^ 53)
  have h2' : (3 : ℝ) ^ 53 * 10000 < 2 ^ 84 * 10022 := by
    exact_mod_cast (by norm_num : (3 : ℕ) ^ 53 * 10000 < 2 ^ 84 * 10022)
  have h2 : (3 : ℝ) ^ 53 < 2 ^ 84 * (1 + 22 / 10000) := by
    have e : (2 : ℝ) ^ 84 * (1 + 22 / 10000) = 2 ^ 84 * 10022 / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num)]
    exact h2'
  have e2 : Real.log ((2 : ℝ) ^ 84) = 84 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have e3 : Real.log ((3 : ℝ) ^ 53) = 53 * Real.log 3 := by rw [Real.log_pow]; norm_num
  have p1 := Real.log_lt_log (by positivity) h1
  have p2 := Real.log_lt_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by norm_num)] at p2
  rw [e2, e3] at p1 p2
  have p3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 22 / 10000 by norm_num)
  constructor <;> linarith

/-- Another output gives nothing (I.09.X03): a bilinear map that changes sign when both
arguments change sign is zero. -/
theorem odd_bilinear_is_zero {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (h : ∀ x y, B (-x) (-y) = -(B x y)) : B = 0 := by
  ext x y
  have h1 := h x y
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at h1
  have h2 : (2 : ℝ) • B x y = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  have h3 : B x y = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  simpa using h3

/-- Equal mean fields with different energies (IV.03.X02): if `N` is symmetric, `N ψ = n ψ` and
`N φ = (n - 1) φ`, then `ψ` and `φ` are orthogonal. With `φ = a ψ`: a state of exactly `n`
quanta has mean amplitude zero. -/
theorem number_state_mean_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (N : V →ₗ[ℂ] V) (hN : ∀ x y, inner ℂ (N x) y = inner ℂ x (N y)) (ψ φ : V) (n : ℝ)
    (h1 : N ψ = (n : ℂ) • ψ) (h2 : N φ = ((n : ℂ) - 1) • φ) : inner ℂ ψ φ = 0 := by
  have h := hN ψ φ
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  linear_combination h

/-- The mean field obeys the classical equation (IV.03.C02), in its algebra: with
`a a† - a† a = 1`, the commutator of `a` with `ω a† a - g (a + a†)` is `ω a - g`. -/
theorem lowering_commutator {R : Type*} [Ring R] [Algebra ℝ R] (a ad : R) (ω g : ℝ)
    (h : a * ad - ad * a = 1) :
    a * (ω • (ad * a) - g • (a + ad)) - (ω • (ad * a) - g • (a + ad)) * a
      = ω • a - g • (1 : R) := by
  have e1 : a * (ad * a) - ad * a * a = a := by rw [← mul_assoc, ← sub_mul, h, one_mul]
  calc a * (ω • (ad * a) - g • (a + ad)) - (ω • (ad * a) - g • (a + ad)) * a
      = ω • (a * (ad * a) - ad * a * a) - g • (a * ad - ad * a) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add,
          smul_sub]
        abel
    _ = ω • a - g • (1 : R) := by rw [e1, h]

/-- The inequality is not monotone in time (III.09.X02): the exchange of the two parts applied
twice is the identity, and for a weight `0 < p < 1` the quantity `-ln p` after one exchange is
positive. -/
theorem exchange_returns {α β : Type*} (x : α × β) : Prod.swap (Prod.swap x) = x :=
  Prod.swap_swap x

theorem exchange_quantity_positive (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : 0 < -Real.log p := by
  have := Real.log_neg h0 h1; linarith

end FourthGroup

section FifthGroup

/-- One constant is needed along a direction (II.02.X01 (a)): the maps of `(ω, k) = (5/4, 3/4)`
and `(5/4, 3/8)` at `ω₀ = 1` have the ratios `(ω² - ω₀²)/k² = 1` and `4`, and their product, in
either order, has the unequal diagonal entries `43/16` and `59/32`, so it is not a member of the family. -/
theorem two_constants_one_direction :
    (((5 : ℚ) / 4) ^ 2 - 1) / (3 / 4) ^ 2 = 1 ∧ (((5 : ℚ) / 4) ^ 2 - 1) / (3 / 8) ^ 2 = 4 ∧
    (!![5 / 4, 3 / 4; 3 / 4, 5 / 4] : Matrix (Fin 2) (Fin 2) ℚ) * !![5 / 4, 3 / 8; 3 / 2, 5 / 4]
      = !![43 / 16, 45 / 32; 45 / 16, 59 / 32] ∧
    (!![5 / 4, 3 / 8; 3 / 2, 5 / 4] : Matrix (Fin 2) (Fin 2) ℚ) * !![5 / 4, 3 / 4; 3 / 4, 5 / 4]
      = !![59 / 32, 45 / 32; 45 / 16, 43 / 16] ∧
    (43 : ℚ) / 16 ≠ 59 / 32 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩ <;>
    · rw [Matrix.mul_fin_two]; norm_num

/-- One constant is needed across directions (II.02.X01 (b)): the two composites
`(ω, k_x, k_y) = (25/16, 3/4, 15/32)` and `(25/16, 15/16, 3/8)` have the ratios
`(ω² - 1)/(k_x² + k_y²) = 164/89` and `41/29`, which differ, and both keep
`ω² - k_x² - 4 k_y² = 1`. -/
theorem two_constants_two_directions :
    (((25 : ℚ) / 16) ^ 2 - 1) / ((3 / 4) ^ 2 + (15 / 32) ^ 2) = 164 / 89 ∧
    (((25 : ℚ) / 16) ^ 2 - 1) / ((15 / 16) ^ 2 + (3 / 8) ^ 2) = 41 / 29 ∧
    (164 : ℚ) / 89 ≠ 41 / 29 ∧
    ((25 : ℚ) / 16) ^ 2 - (3 / 4) ^ 2 - 4 * (15 / 32) ^ 2 = 1 ∧
    ((25 : ℚ) / 16) ^ 2 - (15 / 16) ^ 2 - 4 * (3 / 8) ^ 2 = 1 := by
  norm_num

/-- The mechanics of chapter 2 from the Lagrangian (II.04.T03): for
`L(q, v) = m ‖v‖² / 2 - V(q)` the derivative in the rate at `v` is the functional `w ↦ m ⟨v, w⟩`
(the momentum `m v`), and the derivative in the position is minus that of `V`. -/
theorem newtonian_lagrangian_derivatives {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℝ) (V : E → ℝ) (V' : E →L[ℝ] ℝ) (q v : E)
    (hV : HasFDerivAt V V' q) :
    HasFDerivAt (fun w : E => m / 2 * ‖w‖ ^ 2 - V q) (m • innerSL ℝ v) v ∧
    HasFDerivAt (fun x : E => m / 2 * ‖v‖ ^ 2 - V x) (-V') q := by
  constructor
  · have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (m / 2)).sub_const (V q)
    convert h using 1
    ext w
    simp
    ring
  · simpa using hV.const_sub (m / 2 * ‖v‖ ^ 2)

/-- The Euler–Lagrange equation of II.04.T03: if the momentum `m v` has the rate `-∇V`, with
`v` the rate `a` at `t`, then `m a = -∇V`. -/
theorem newtonian_equation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) (v : ℝ → E) (a g : E) (t : ℝ) (hv : HasDerivAt v a t)
    (hEL : HasDerivAt (fun s => m • v s) (-g) t) : m • a = -g :=
  (hv.const_smul m).unique hEL

/-- The scale action leaves the type open (III.01.X02), the weight: `√3 x` is a unit vector on
`[0, 1]` and carries the weight `1/8` on the first half. -/
theorem mixed_level_weight :
    (∫ x in (0 : ℝ)..1, (Real.sqrt 3 * x) ^ 2) = 1 ∧
    (∫ x in (0 : ℝ)..(1 / 2), (Real.sqrt 3 * x) ^ 2) = 1 / 8 := by
  have h : ∀ x : ℝ, (Real.sqrt 3 * x) ^ 2 = 3 * x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [h]
  constructor <;> · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- The squared moduli of the entries of a unitary matrix have row sums and column sums one
(III.09.X01). -/
theorem unitary_weights_doubly_stochastic {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (∀ i, ∑ j, Complex.normSq (U i j) = 1) ∧ (∀ j, ∑ i, Complex.normSq (U i j) = 1) := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  constructor
  · intro i
    have h := congrFun (congrFun h1 i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have e : ((∑ j, Complex.normSq (U i j) : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj (U i j)).symm
    exact_mod_cast e
  · intro j
    have h := congrFun (congrFun h2 j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have e : ((∑ i, Complex.normSq (U i j) : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      exact Finset.sum_congr rfl fun i _ => Complex.normSq_eq_conj_mul_self
    exact_mod_cast e

/-- With moving levels the weights can change while the entropy of the state is constant
(III.09.X01): after a sudden change the weights `∑ₐ |U b a|² pₐ` in the new basis have an
entropy not less than that of `p`. -/
theorem sudden_change_entropy {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (p : n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    AbstractPhysics.AbstractStructure.Statistics.shannon p ≤
      AbstractPhysics.AbstractStructure.Statistics.shannon
        (fun b => ∑ a, Complex.normSq (U b a) * p a) :=
  AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy
    (fun b a => Complex.normSq (U b a)) p (fun _ _ => Complex.normSq_nonneg _)
    (unitary_weights_doubly_stochastic U hU).1 (unitary_weights_doubly_stochastic U hU).2 hp

/-- The two principles select no dimension (I.09.X01): with `A = 1` and
`B = diag(1, …, 1, 2)` of size `m + 1`, a vector solves `A v = B v` exactly when its last
component is zero. -/
theorem no_dimension_selected (m : ℕ) (v : Fin (m + 1) → ℝ) :
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).mulVec v =
      (Matrix.diagonal (fun i : Fin (m + 1) => if i = Fin.last m then (2 : ℝ) else 1)).mulVec v
      ↔ v (Fin.last m) = 0 := by
  rw [Matrix.one_mulVec]
  constructor
  · intro h
    have h1 := congrFun h (Fin.last m)
    rw [Matrix.mulVec_diagonal] at h1
    simp only [ite_true] at h1
    linarith
  · intro h
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = Fin.last m
    · subst hi; simp [h]
    · simp [hi]

/-- The solution space of I.09.X01 has dimension `m`, for every `m`. -/
theorem no_dimension_selected_dim (m : ℕ) :
    Module.finrank ℝ (LinearMap.ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m))) = m := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m))
  have hs : LinearMap.range
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) (Fin.last m)) = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.proj_surjective _)
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- Aggregation alone does not select weights (II.08.X01), the case of normalization only:
strictly positive weights on `n` labels have an entropy at most `ln n`, the entropy of equal
weights. -/
theorem uniform_maximizes_entropy {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → ℝ)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    -∑ i, q i * Real.log (q i) ≤ Real.log (Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h : ∀ i, q i * (-Real.log (Fintype.card ι) - Real.log (q i))
      ≤ 1 / (Fintype.card ι : ℝ) - q i := by
    intro i
    have hqi := hq i
    have hpos : 0 < ((Fintype.card ι : ℝ) * q i)⁻¹ := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv, Real.log_mul hn.ne' hqi.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hqi.le
    have e : q i * (((Fintype.card ι : ℝ) * q i)⁻¹ - 1) = 1 / (Fintype.card ι : ℝ) - q i := by
      field_simp
    rw [e] at h2
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  have e1 : ∑ i, q i * (-Real.log (Fintype.card ι) - Real.log (q i))
      = -Real.log (Fintype.card ι) - ∑ i, q i * Real.log (q i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
  have e2 : ∑ i : ι, (1 / (Fintype.card ι : ℝ) - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [e1, e2] at hs
  linarith

/-- Equal weights reach the bound of `uniform_maximizes_entropy`. -/
theorem uniform_entropy {ι : Type*} [Fintype ι] [Nonempty ι] :
    -∑ _i : ι, (1 / (Fintype.card ι : ℝ)) * Real.log (1 / (Fintype.card ι : ℝ))
      = Real.log (Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, Real.log_inv]
  field_simp

/-- The quantity of III.09.X02 after one exchange, for any pure state: with weights `w i ≥ 0`
of sum one (the squared moduli of the components of the pure state in the eigenbasis of the
energy) and Gibbs weights `0 < p i < 1`, the mean `∑ w i (-ln p i)` is positive. -/
theorem exchange_quantity_positive_mean {ι : Type*} [Fintype ι] (w p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    0 < ∑ i, w i * (-Real.log (p i)) := by
  have hne : ∃ i ∈ Finset.univ, 0 < w i := by
    by_contra hcon
    push Not at hcon
    have hz : ∑ i, w i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hcon i hi) (hw i)
    rw [hz] at hw1
    exact zero_ne_one hw1
  obtain ⟨i, hi, hwi⟩ := hne
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (hw j) (exchange_quantity_positive _ (hp0 j) (hp1 j)).le)
    ⟨i, hi, mul_pos hwi (exchange_quantity_positive _ (hp0 i) (hp1 i))⟩

/-- The lowering operator lowers the number by one (IV.03.X02): if `a a† - a† a = 1` and
`a† a ψ = n ψ`, then `a† a (a ψ) = (n - 1) (a ψ)`. With `number_state_mean_zero`, a state of
exactly `n` quanta has mean amplitude `⟨ψ, a ψ⟩ = 0`. -/
theorem lowering_shifts_number {V : Type*} [AddCommGroup V] [Module ℂ V] (a ad : V →ₗ[ℂ] V)
    (h : a * ad - ad * a = 1) (ψ : V) (n : ℝ) (h1 : (ad * a) ψ = (n : ℂ) • ψ) :
    (ad * a) (a ψ) = ((n : ℂ) - 1) • a ψ := by
  have e : ad * a * a = a * (ad * a) - a := by
    have : a * (ad * a) - ad * a * a = a := by rw [← mul_assoc, ← sub_mul, h, one_mul]
    exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp this).symm
  have e2 : (ad * a) (a ψ) = (ad * a * a) ψ := rfl
  have e3 : (a * (ad * a)) ψ = a ((ad * a) ψ) := rfl
  rw [e2, e, LinearMap.sub_apply, e3, h1, map_smul, sub_smul, one_smul]

/-- A state of exactly `n` quanta has mean amplitude zero (IV.03.X02), from the commutation
relation alone. -/
theorem number_state_mean_amplitude_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hN : ∀ x y, inner ℂ ((ad * a) x) y = inner ℂ x ((ad * a) y)) (ψ : V) (n : ℝ)
    (h1 : (ad * a) ψ = (n : ℂ) • ψ) : inner ℂ ψ (a ψ) = 0 :=
  number_state_mean_zero (ad * a) hN ψ (a ψ) n h1 (lowering_shifts_number a ad h ψ n h1)

end FifthGroup

section SixthGroup

open AbstractPhysics.AbstractStructure.Statistics

/-- The elementary inequality behind the inequality of Gibbs, with zeros admitted:
`-q ln q + q ln p ≤ p - q` for `q ≥ 0`, `p ≥ 0`, and `p > 0` where `q > 0`. -/
theorem negMulLog_add_mul_log_le (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p) (hpq : 0 < q → 0 < p) :
    Real.negMulLog q + q * Real.log p ≤ p - q := by
  rcases hq.eq_or_lt with h | h
  · subst h; simpa using hp
  · have hp' := hpq h
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp' h)
    rw [Real.log_div hp'.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have e : q * (p / q - 1) = p - q := by field_simp
    rw [e] at h2
    have e3 : Real.negMulLog q + q * Real.log p = q * (Real.log p - Real.log q) := by
      unfold Real.negMulLog; ring
    rw [e3]; exact h2

/-- The inequality of Gibbs for a reservoir (II.10.C05, II.10.C07): if `r` are Gibbs weights at
`β` for the levels `E` and `r'` are any weights, then `S(r') - S(r) ≤ β (⟨E⟩' - ⟨E⟩)`. -/
theorem reservoir_gibbs_inequality {ι : Type*} [Fintype ι] (r r' E : ι → ℝ) (β lnZ : ℝ)
    (hr : ∀ i, 0 < r i) (hG : ∀ i, Real.log (r i) = -β * E i - lnZ) (hr1 : ∑ i, r i = 1)
    (hr' : ∀ i, 0 ≤ r' i) (hr'1 : ∑ i, r' i = 1) :
    shannon r' - shannon r ≤ β * ((∑ i, r' i * E i) - ∑ i, r i * E i) := by
  have key : ∀ w : ι → ℝ, ∑ i, w i * Real.log (r i) = -β * (∑ i, w i * E i) - lnZ * ∑ i, w i := by
    intro w
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hG]; ring
  have h1 : ∑ i, (Real.negMulLog (r' i) + r' i * Real.log (r i)) ≤ ∑ i, (r i - r' i) :=
    Finset.sum_le_sum fun i _ =>
      negMulLog_add_mul_log_le _ _ (hr' i) (hr i).le (fun _ => hr i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, key r', hr1, hr'1] at h1
  have e2 : shannon r = β * (∑ i, r i * E i) + lnZ := by
    have := key r
    rw [hr1] at this
    unfold shannon
    have e : ∑ i, Real.negMulLog (r i) = -∑ i, r i * Real.log (r i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold Real.negMulLog; ring
    rw [e, this]; ring
  have e3 : shannon r' = ∑ i, Real.negMulLog (r' i) := rfl
  rw [e2, e3]; linarith

/-- The entropy of joint weights is at most the sum of the entropies of the two parts. -/
theorem entropy_subadditive {α β : Type*} [Fintype α] [Fintype β] (P : α → β → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hP1 : ∑ i, ∑ j, P i j = 1) :
    ∑ i, ∑ j, Real.negMulLog (P i j)
      ≤ shannon (fun i => ∑ j, P i j) + shannon (fun j => ∑ i, P i j) := by
  have ha : ∀ i, 0 ≤ ∑ j, P i j := fun i => Finset.sum_nonneg fun j _ => hP i j
  have hb : ∀ j, 0 ≤ ∑ i, P i j := fun j => Finset.sum_nonneg fun i _ => hP i j
  have hterm : ∀ i j, Real.negMulLog (P i j)
      + (P i j * Real.log (∑ j', P i j') + P i j * Real.log (∑ i', P i' j))
      ≤ (∑ j', P i j') * (∑ i', P i' j) - P i j := by
    intro i j
    rcases (hP i j).eq_or_lt with h | h
    · rw [← h]; simpa using mul_nonneg (ha i) (hb j)
    · have h1 : 0 < ∑ j', P i j' :=
        lt_of_lt_of_le h (Finset.single_le_sum (fun j' _ => hP i j') (Finset.mem_univ j))
      have h2 : 0 < ∑ i', P i' j :=
        lt_of_lt_of_le h (Finset.single_le_sum (fun i' _ => hP i' j) (Finset.mem_univ i))
      have := negMulLog_add_mul_log_le (P i j) _ h.le (mul_nonneg h1.le h2.le)
        (fun _ => mul_pos h1 h2)
      rw [Real.log_mul h1.ne' h2.ne', mul_add] at this
      exact this
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
  have e1 : ∑ i, ∑ j, ((∑ j', P i j') * (∑ i', P i' j) - P i j) = 0 := by
    have hc : ∑ j, ∑ i, P i j = 1 := by rw [Finset.sum_comm]; exact hP1
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hP1, hc]
    norm_num
  have e2 : ∑ i, ∑ j, (Real.negMulLog (P i j)
      + (P i j * Real.log (∑ j', P i j') + P i j * Real.log (∑ i', P i' j)))
      = ∑ i, ∑ j, Real.negMulLog (P i j)
        - shannon (fun i => ∑ j, P i j) - shannon (fun j => ∑ i, P i j) := by
    simp_rw [Finset.sum_add_distrib]
    have a1 : ∑ i, ∑ j, P i j * Real.log (∑ j', P i j') = -shannon (fun i => ∑ j, P i j) := by
      unfold shannon
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; unfold Real.negMulLog; ring
    have a2 : ∑ i, ∑ j, P i j * Real.log (∑ i', P i' j) = -shannon (fun j => ∑ i, P i j) := by
      rw [Finset.sum_comm]
      unfold shannon
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; unfold Real.negMulLog; ring
    rw [a1, a2]; ring
  rw [e1, e2] at hs
  linarith

/-- One joint step of a system and a reservoir (II.10.C05, II.10.C07): the system has any
weights `p`, the reservoir Gibbs weights `r` at `β` for the levels `E`, uncorrelated; the joint
weights after the step are `P'`, with entropy not less than `S(p) + S(r)` (II.10.T02 for a
step with row and column sums one). Then `ΔS_S ≥ β Q`, with `Q = -ΔE_R` the energy the
reservoir gives up, and the entropy of the reservoir changes by at most `-β Q`. -/
theorem joint_step_entropy_heat {α ι : Type*} [Fintype α] [Fintype ι] (p : α → ℝ)
    (r E : ι → ℝ) (β lnZ : ℝ) (P' : α → ι → ℝ)
    (hr : ∀ j, 0 < r j) (hG : ∀ j, Real.log (r j) = -β * E j - lnZ) (hr1 : ∑ j, r j = 1)
    (hP' : ∀ i j, 0 ≤ P' i j) (hP'1 : ∑ i, ∑ j, P' i j = 1)
    (hstep : shannon p + shannon r ≤ ∑ i, ∑ j, Real.negMulLog (P' i j)) :
    β * ((∑ j, r j * E j) - ∑ j, (∑ i, P' i j) * E j)
        ≤ shannon (fun i => ∑ j, P' i j) - shannon p ∧
    shannon (fun j => ∑ i, P' i j) - shannon r
        ≤ -(β * ((∑ j, r j * E j) - ∑ j, (∑ i, P' i j) * E j)) := by
  have h1 := entropy_subadditive P' hP' hP'1
  have h2 := reservoir_gibbs_inequality r (fun j => ∑ i, P' i j) E β lnZ hr hG hr1
    (fun j => Finset.sum_nonneg fun i _ => hP' i j) (by rw [Finset.sum_comm]; exact hP'1)
  constructor <;> linarith

/-- The entropy of uncorrelated joint weights is the sum of the entropies of the parts. -/
theorem entropy_of_product {α ι : Type*} [Fintype α] [Fintype ι] (p : α → ℝ) (r : ι → ℝ)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ j, r j = 1) :
    ∑ i, ∑ j, Real.negMulLog (p i * r j) = shannon p + shannon r := by
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold shannon
  rw [hp1, hr1]; ring

/-- Composition alone does not give integral weights (I.21.X02), against the form that
condition A gives in one dimension by I.21.C01 (1): the response `r ^ √2` is no finite sum
`∑ c k * r ^ k` over integers `k` with complementary idempotent coefficients. -/
theorem sqrt_two_not_laurent (s : Finset ℤ) (c : ℤ → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, c i * c j = if i = j then c i else 0)
    (hsum : ∑ k ∈ s, c k = 1) :
    ¬ ∀ r : ℝ, 0 < r → r ^ (Real.sqrt 2) = ∑ k ∈ s, c k * r ^ k := by
  intro h
  have hex : ∃ k ∈ s, c k ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, hk, hck⟩ := hex
  have hz : ∀ j ∈ s, j ≠ k → c j = 0 := by
    intro j hj hjk
    have h1 := horth j hj k hk
    rw [if_neg hjk] at h1
    exact (mul_eq_zero.mp h1).resolve_right hck
  have hck1 : c k = 1 := by
    rw [Finset.sum_eq_single_of_mem k hk hz] at hsum
    exact hsum
  apply sqrt_two_response.2
  refine ⟨k, fun r hr => ?_⟩
  rw [h r hr, Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by rw [hz j hj hjk, zero_mul]),
    hck1, one_mul]

/-- The Newtonian energy to first order (II.05.P01), the joined estimate: for `ε₀ ≥ 0` and
`u ≥ 0` the energy `(1 + φ) ε₀ √(1 + u)` differs from `ε₀ (1 + u/2 + φ)` by at most
`ε₀ (|1 + φ| u²/8 + |φ| u/2)`. -/
theorem newtonian_energy_estimate (ε₀ φ u : ℝ) (hε : 0 ≤ ε₀) (hu : 0 ≤ u) :
    |(1 + φ) * (ε₀ * Real.sqrt (1 + u)) - ε₀ * (1 + u / 2 + φ)|
      ≤ ε₀ * (|1 + φ| * (u ^ 2 / 8) + |φ| * (u / 2)) := by
  rw [newtonian_energy_identity, abs_mul, abs_of_nonneg hε]
  apply mul_le_mul_of_nonneg_left _ hε
  obtain ⟨hb1, hb2⟩ := newtonian_energy_remainder u hu
  have e1 : |(Real.sqrt (1 + u) - 1 - u / 2) * (1 + φ)| ≤ |1 + φ| * (u ^ 2 / 8) := by
    rw [abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e2 : |φ * u / 2| = |φ| * (u / 2) := by
    rw [mul_div_assoc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u / 2)]
  calc |(Real.sqrt (1 + u) - 1 - u / 2) * (1 + φ) + φ * u / 2|
      ≤ |(Real.sqrt (1 + u) - 1 - u / 2) * (1 + φ)| + |φ * u / 2| := abs_add_le _ _
    _ ≤ |1 + φ| * (u ^ 2 / 8) + |φ| * (u / 2) := by rw [e2]; linarith

/-- The labels are below the constant (IV.06.T02): with `ω² = ω₀² + c² k²` and `ω₀ ≠ 0`,
`|c k| < |ω|`. -/
theorem label_below_constant (ω ω₀ c k : ℝ) (h : ω ^ 2 = ω₀ ^ 2 + c ^ 2 * k ^ 2)
    (h0 : ω₀ ≠ 0) : |c * k| < |ω| := by
  apply sq_lt_sq.mp
  have : 0 < ω₀ ^ 2 := by positivity
  nlinarith

/-- One joint step of a system and a reservoir (II.10.C05, II.10.C07), from the step itself:
the joint weights `p i * r j` are carried by a matrix `A` with entries not negative and row and
column sums one. Then `ΔS_S ≥ β Q` and the entropy of the reservoir changes by at most
`-β Q`, with `Q` the energy the reservoir gives up. -/
theorem joint_step_entropy_heat_of_matrix {α ι : Type*} [Fintype α] [Fintype ι]
    (A : α × ι → α × ι → ℝ) (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y = 1)
    (hcol : ∀ y, ∑ x, A x y = 1) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (r E : ι → ℝ) (β lnZ : ℝ) (hr : ∀ j, 0 < r j)
    (hG : ∀ j, Real.log (r j) = -β * E j - lnZ) (hr1 : ∑ j, r j = 1)
    (P' : α → ι → ℝ) (hP' : ∀ i j, P' i j = ∑ y : α × ι, A (i, j) y * (p y.1 * r y.2)) :
    β * ((∑ j, r j * E j) - ∑ j, (∑ i, P' i j) * E j)
        ≤ shannon (fun i => ∑ j, P' i j) - shannon p ∧
    shannon (fun j => ∑ i, P' i j) - shannon r
        ≤ -(β * ((∑ j, r j * E j) - ∑ j, (∑ i, P' i j) * E j)) := by
  have hw : ∀ y : α × ι, 0 ≤ p y.1 * r y.2 := fun y => mul_nonneg (hp y.1) (hr y.2).le
  have hw1 : ∑ y : α × ι, p y.1 * r y.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hr1, mul_one]
    exact hp1
  have hnn : ∀ i j, 0 ≤ P' i j := fun i j => by
    rw [hP']; exact Finset.sum_nonneg fun y _ => mul_nonneg (hA _ _) (hw y)
  have hsum : ∑ i, ∑ j, P' i j = 1 := by
    simp_rw [hP']
    rw [← Fintype.sum_prod_type (f := fun x : α × ι => ∑ y : α × ι, A x y * (p y.1 * r y.2)),
      Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    exact hw1
  have hstep : shannon p + shannon r ≤ ∑ i, ∑ j, Real.negMulLog (P' i j) := by
    have h1 := doubly_stochastic_entropy A (fun y : α × ι => p y.1 * r y.2) hA hrow hcol hw
    have e1 : shannon (fun y : α × ι => p y.1 * r y.2) = shannon p + shannon r := by
      rw [← entropy_of_product p r hp1 hr1]
      unfold shannon
      rw [Fintype.sum_prod_type]
    have e2 : shannon (fun x : α × ι => ∑ y, A x y * (p y.1 * r y.2))
        = ∑ i, ∑ j, Real.negMulLog (P' i j) := by
      unfold shannon
      rw [Fintype.sum_prod_type]
      simp_rw [hP']
    rw [e1, e2] at h1
    exact h1
  exact joint_step_entropy_heat p r E β lnZ P' hr hG hr1 hnn hsum hstep

/-- The label of a member is below the constant (IV.06.T02): with `ω² = ω₀² + c² k²`,
`ω₀ ≠ 0` and `c > 0`, the label `u = c² k / ω` has `|u| < c`. -/
theorem label_bound (ω ω₀ c k : ℝ) (h : ω ^ 2 = ω₀ ^ 2 + c ^ 2 * k ^ 2) (h0 : ω₀ ≠ 0)
    (hc : 0 < c) : |c ^ 2 * k / ω| < c := by
  have h1 := label_below_constant ω ω₀ c k h h0
  have hω : 0 < |ω| := lt_of_le_of_lt (abs_nonneg _) h1
  have e : c ^ 2 * k / ω = c * (c * k / ω) := by ring
  rw [e, abs_mul, abs_of_pos hc, abs_div]
  have h2 : |c * k| / |ω| < 1 := (div_lt_one hω).mpr h1
  nlinarith

/-- The bound on the work (II.10.C05): with `W = ΔU - Q`, `T = 1/β`, `β > 0` and
`β Q ≤ ΔS`, the work is at least `ΔU - T ΔS`. -/
theorem work_bound_of_heat_bound (β Q ΔS ΔU : ℝ) (hβ : 0 < β) (h : β * Q ≤ ΔS) :
    ΔU - 1 / β * ΔS ≤ ΔU - Q := by
  have h1 : Q ≤ 1 / β * ΔS := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]; linarith
  linarith

end SixthGroup

section SeventhGroup

open MeasureTheory

/-- The invariant measure on the scale (I.10.P01): under a change of the coordinate of scale
`s = φ(u)` with `φ' ≥ 0` on the interval, the coefficient becoming `h(φ u) φ'(u)²`, the integral of a scalar
`g` against `√h ds` is unchanged. -/
theorem scale_measure_invariant (g h φ φ' : ℝ → ℝ) (a b : ℝ)
    (hφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (φ' x) x) (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hpos : ∀ x ∈ Set.uIcc a b, 0 ≤ φ' x) (hg : Continuous fun s => g s * Real.sqrt (h s)) :
    ∫ u in a..b, g (φ u) * Real.sqrt (h (φ u) * φ' u ^ 2)
      = ∫ s in φ a..φ b, g s * Real.sqrt (h s) := by
  have e : Set.EqOn (fun u => g (φ u) * Real.sqrt (h (φ u) * φ' u ^ 2))
      (fun u => ((fun s => g s * Real.sqrt (h s)) ∘ φ) u * φ' u) (Set.uIcc a b) := by
    intro u hu
    simp only [Function.comp_apply]
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (hpos u hu)]
    ring
  rw [intervalIntegral.integral_congr e]
  exact intervalIntegral.integral_comp_mul_deriv hφ hφ' hg

/-- The numbers of I.10.P01: for `h = (1 + s)²` (so `√h = 1 + s` on `[0, 1]`), `ρ = 1` and the
reading `s`, the invariant average is `5/9`; the average with the bare `ds` is `1/2`, and in
the coordinate `u` with `s = u²` the average with the bare `du` is `1/3`. -/
theorem scale_average_numbers :
    (∫ s in (0 : ℝ)..1, s * (1 + s)) / (∫ s in (0 : ℝ)..1, (1 + s)) = 5 / 9 ∧
    (∫ s in (0 : ℝ)..1, s) = 1 / 2 ∧ (∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 := by
  have h1 : (∫ s in (0 : ℝ)..1, s * (1 + s)) = 5 / 6 := by
    have e : ∀ s : ℝ, s * (1 + s) = s + s ^ 2 := fun s => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (f := fun s : ℝ => s) (g := fun s : ℝ => s ^ 2)
      (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
      integral_id, integral_pow]
    norm_num
  have h2 : (∫ s in (0 : ℝ)..1, (1 + s)) = 3 / 2 := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => s)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const]
    norm_num
  refine ⟨by rw [h1, h2]; norm_num, by rw [integral_id]; norm_num, by rw [integral_pow]; norm_num⟩

/-- Where the criterion places the cases (III.07.X01): the weight `(1 + ‖x‖²)^(-s)` in `c`
variables is integrable exactly for `c < 2 s`. For `c = 1`, `s = 1` it is; for `c = 2`,
`s = 1` it is not; for `c = 3` and whole `s > 0` it is exactly for `s ≥ 2`. -/
theorem criterion_cases :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ))) ∧
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ))) ∧
    ∀ s : ℕ, 0 < s →
      (Integrable (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖ ^ 2) ^ (-(s : ℝ))) ↔ 2 ≤ s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_integrable_iff 1
      (by norm_num) 1 (by norm_num)).mpr (by norm_num)
  · intro h
    have := (AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_integrable_iff 2
      (by norm_num) 1 (by norm_num)).mp h
    norm_num at this
  · intro s hs
    rw [AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_integrable_iff 3
      (by norm_num) (s : ℝ) (by exact_mod_cast hs)]
    constructor
    · intro h
      have h' : (3 : ℝ) < 2 * (s : ℝ) := by exact_mod_cast h
      have : (3 : ℕ) < 2 * s := by exact_mod_cast h'
      omega
    · intro h
      have : (3 : ℕ) < 2 * s := by omega
      exact_mod_cast this

/-- Free fall as an instance of the first principle (II.03.P01): with the equation of motion
`m_i a = m_g g`, `g ≠ 0` and `m_i ≠ 0`, the maps `x ↦ m_i x` and `x ↦ m_g x` agree exactly when
`m_i = m_g`, and that holds exactly when `a = g`. -/
theorem free_fall_instance (mi mg g a : ℝ) (hg : g ≠ 0) (hmi : mi ≠ 0)
    (hmot : mi * a = mg * g) :
    ((∀ x : ℝ, mi * x = mg * x) ↔ mi = mg) ∧ (mi = mg ↔ a = g) := by
  refine ⟨⟨fun h => by simpa using h 1, fun h x => by rw [h]⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← h] at hmot
    exact mul_left_cancel₀ hmi hmot
  · rw [h] at hmot
    exact mul_right_cancel₀ hg hmot

/-- With a cut-off no commutator is the identity (III.06.T02): for square complex matrices on a
non-empty finite index set the commutator of any two has trace zero, and it is not the
identity. -/
theorem commutator_trace_zero_ne_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℂ) : (A * B - B * A).trace = 0 ∧ A * B - B * A ≠ 1 := by
  have h : (A * B - B * A).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  refine ⟨h, fun h1 => ?_⟩
  rw [h1, Matrix.trace_one] at h
  have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this h

/-- Heat with several reservoirs (II.10.T01): if the rate of each weight is the sum of the
rates due to the reservoirs, the rate of heat is the sum of the rates of heat from each. -/
theorem heat_rate_several_reservoirs {ι ρ : Type*} [Fintype ι] [Fintype ρ] (E : ι → ℝ)
    (pdot : ρ → ι → ℝ) :
    ∑ i, (∑ r, pdot r i) * E i = ∑ r, ∑ i, pdot r i * E i := by
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

end SeventhGroup

end AbstractPhysics.Unification.FurtherStatements
