import Mathlib
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes

/-!
# Two mode correlations

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem number_choose (r : ℕ) (f : Occ) (n m : ℕ) :
    (raise₁^[r] (lower₁^[r] f)) n m = ((r.factorial * n.choose r : ℕ) : ℂ) * f n m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction r generalizing f n with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    cases n with
    | zero => simp [raise₁]
    | succ k =>
      simp only [raise₁]
      rw [ih (lower₁ f) k, Nat.succ_descFactorial_succ]
      simp only [lower₁]
      have h := sqrt_mul_self_cast k
      push_cast
      linear_combination ((k.descFactorial r : ℂ) * f (k + 1) m) * h

/-- The theory's two mixtures: weight one half on the occupations `(0,0)`, `(1,1)`, and weight
one half on `(0,1)`, `(1,0)`. -/
noncomputable def mixA (a b : ℕ) : ℝ := if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) then 1 / 2 else 0

noncomputable def mixB (a b : ℕ) : ℝ := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 / 2 else 0

theorem mixtures_marginals_equal :
    (∀ a < 2, ∑ b ∈ range 2, mixA a b = ∑ b ∈ range 2, mixB a b)
    ∧ (∀ b < 2, ∑ a ∈ range 2, mixA a b = ∑ a ∈ range 2, mixB a b) := by
  constructor <;> intro x hx <;> interval_cases x <;> simp [mixA, mixB]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

/-- The energy of §5. -/
def en (ε₁ ε₂ g : ℝ) (n m : ℕ) : ℝ := ε₁ * n + ε₂ * m + g * n * m

/-- The evolution on components, and its inverse. -/
noncomputable def evolve (ε₁ ε₂ g θ : ℝ) (f : Occ) : Occ := fun n m => ph (θ * en ε₁ ε₂ g n m) * f n m

noncomputable def unevolve (ε₁ ε₂ g θ : ℝ) (f : Occ) : Occ := fun n m => ph (-(θ * en ε₁ ε₂ g n m)) * f n m

/-- An operator at the time `θ`: `A(t) = U(t)† A U(t)`. -/
noncomputable def heis (ε₁ ε₂ g θ : ℝ) (A : Occ → Occ) (f : Occ) : Occ :=
  unevolve ε₁ ε₂ g θ (A (evolve ε₁ ε₂ g θ f))

/-- The component of the state with occupations `(a, b)`. -/
def basis (a b : ℕ) : Occ := fun n m => if n = a ∧ m = b then 1 else 0

theorem ph_neg_mul (x y : ℝ) : ph (-x) * ph y = ph (y - x) := by
  rw [← ph_add]; congr 1; ring

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem number_apply (f : Occ) (n m : ℕ) : raise₁ (lower₁ f) n m = (n : ℂ) * f n m := by
  cases n with
  | zero => simp [raise₁]
  | succ k =>
    simp only [raise₁, lower₁]
    rw [← mul_assoc, sqrt_mul_self_cast]; push_cast; ring

theorem lower_evolved (ε₁ ε₂ g θ : ℝ) (f : Occ) (n m : ℕ) :
    heis ε₁ ε₂ g θ lower₁ f n m = ph (θ * (ε₁ + g * m)) * lower₁ f n m := by
  simp only [heis, unevolve, evolve, lower₁]
  have h : ph (-(θ * en ε₁ ε₂ g n m)) * ph (θ * en ε₁ ε₂ g (n + 1) m) = ph (θ * (ε₁ + g * m)) := by
    rw [ph_neg_mul]; congr 1; simp only [en]; push_cast; ring
  calc ph (-(θ * en ε₁ ε₂ g n m)) * ((Real.sqrt (n + 1) : ℂ) * (ph (θ * en ε₁ ε₂ g (n + 1) m) * f (n + 1) m))
      = (ph (-(θ * en ε₁ ε₂ g n m)) * ph (θ * en ε₁ ε₂ g (n + 1) m)) * ((Real.sqrt (n + 1) : ℂ) * f (n + 1) m) := by ring
    _ = ph (θ * (ε₁ + g * m)) * ((Real.sqrt (n + 1) : ℂ) * f (n + 1) m) := by rw [h]

theorem lower₂_evolved (ε₁ ε₂ g θ : ℝ) (f : Occ) (n m : ℕ) :
    heis ε₁ ε₂ g θ lower₂ f n m = ph (θ * (ε₂ + g * n)) * lower₂ f n m := by
  simp only [heis, unevolve, evolve, lower₂]
  have h : ph (-(θ * en ε₁ ε₂ g n m)) * ph (θ * en ε₁ ε₂ g n (m + 1)) = ph (θ * (ε₂ + g * n)) := by
    rw [ph_neg_mul]; congr 1; simp only [en]; push_cast; ring
  calc ph (-(θ * en ε₁ ε₂ g n m)) * ((Real.sqrt (m + 1) : ℂ) * (ph (θ * en ε₁ ε₂ g n (m + 1)) * f n (m + 1)))
      = (ph (-(θ * en ε₁ ε₂ g n m)) * ph (θ * en ε₁ ε₂ g n (m + 1))) * ((Real.sqrt (m + 1) : ℂ) * f n (m + 1)) := by ring
    _ = ph (θ * (ε₂ + g * n)) * ((Real.sqrt (m + 1) : ℂ) * f n (m + 1)) := by rw [h]

theorem two_point_value (ε₁ ε₂ g θ : ℝ) :
    heis ε₁ ε₂ g θ lower₁ (raise₁ (basis 0 0)) 0 0 = ph (θ * ε₁) := by
  rw [lower_evolved]
  simp [lower₁, raise₁, basis]

theorem four_point_value (ε₁ ε₂ g θ : ℝ) :
    heis ε₁ ε₂ g θ lower₁ (heis ε₁ ε₂ g θ lower₂ (raise₂ (raise₁ (basis 0 0)))) 0 0
      = ph (θ * (ε₁ + ε₂ + g)) := by
  rw [lower_evolved]
  simp only [lower₁]
  rw [lower₂_evolved]
  have h : θ * (ε₁ + ε₂ + g) = θ * (ε₁ + g * (0 : ℕ)) + θ * (ε₂ + g * ((0 + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h, ph_add]
  simp [lower₂, raise₂, raise₁, basis]

theorem one_point_vanish (ε₁ ε₂ g θ : ℝ) : heis ε₁ ε₂ g θ lower₁ (basis 0 0) 0 0 = 0 := by
  rw [lower_evolved]; simp [lower₁, basis]

theorem cross_pairing_vanish (ε₁ ε₂ g θ : ℝ) :
    heis ε₁ ε₂ g θ lower₁ (raise₂ (basis 0 0)) 0 0 = 0 := by
  rw [lower_evolved]; simp [lower₁, raise₂]

/-- The sum over the sectors with occupations below two, for `B† = a₁†` on the preparation: the
weights `|⟨n, m| a₁† |0, 0⟩|²` with the phases of the energies give the direct value. -/
theorem sector_sum (ε₁ ε₂ g θ : ℝ) :
    ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range 2,
      ((‖raise₁ (basis 0 0) n m‖ ^ 2 : ℝ) : ℂ) * ph (θ * (en ε₁ ε₂ g n m - en ε₁ ε₂ g 0 0))
      = ph (θ * ε₁) := by
  simp [Finset.sum_range_succ, raise₁, basis, en]

theorem mixture_two_point (ε₁ ε₂ g θ : ℝ) (a b : ℕ) :
    heis ε₁ ε₂ g θ lower₁ (raise₁ (basis a b)) a b = ((a : ℂ) + 1) * ph (θ * (ε₁ + g * b)) := by
  rw [lower_evolved]
  simp only [lower₁, raise₁, basis]
  simp only [and_self, ite_true, mul_one]
  rw [mul_comm, sqrt_mul_self_cast]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

/-- the complete sum over sectors, all occupations -/
noncomputable def sectors (ε₁ ε₂ g θ : ℝ) (v : Occ) : ℂ :=
  ∑' p : ℕ × ℕ, ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ) * ph (θ * (en ε₁ ε₂ g p.1 p.2 - en ε₁ ε₂ g 0 0))

theorem sectors_basis (ε₁ ε₂ g θ : ℝ) (a b : ℕ) :
    sectors ε₁ ε₂ g θ (basis a b) = ph (θ * (en ε₁ ε₂ g a b - en ε₁ ε₂ g 0 0)) := by
  unfold sectors
  rw [tsum_eq_single (a, b)]
  · simp [basis]
  · rintro ⟨n, m⟩ h
    have : ¬ (n = a ∧ m = b) := fun e => h (by rw [e.1, e.2])
    simp [basis, this]

theorem raise₁_vac : raise₁ (basis 0 0) = basis 1 0 := by
  funext n m; rcases n with _ | _ | n <;> simp [raise₁, basis]

theorem raise₂_vac : raise₂ (basis 0 0) = basis 0 1 := by
  funext n m; rcases m with _ | _ | m <;> simp [raise₂, basis]

theorem raise₂₁_vac : raise₂ (raise₁ (basis 0 0)) = basis 1 1 := by
  rw [raise₁_vac]; funext n m; rcases m with _ | _ | m <;> simp [raise₂, basis]

theorem two_routes (ε₁ ε₂ g θ : ℝ) :
    sectors ε₁ ε₂ g θ (raise₁ (basis 0 0)) = heis ε₁ ε₂ g θ lower₁ (raise₁ (basis 0 0)) 0 0
    ∧ sectors ε₁ ε₂ g θ (raise₂ (basis 0 0)) = heis ε₁ ε₂ g θ lower₂ (raise₂ (basis 0 0)) 0 0
    ∧ sectors ε₁ ε₂ g θ (raise₂ (raise₁ (basis 0 0)))
      = heis ε₁ ε₂ g θ lower₁ (heis ε₁ ε₂ g θ lower₂ (raise₂ (raise₁ (basis 0 0)))) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [two_point_value, raise₁_vac, sectors_basis]; simp [en]
  · rw [lower₂_evolved, raise₂_vac, sectors_basis]; simp [en, lower₂, basis]
  · rw [four_point_value, raise₂₁_vac, sectors_basis]; simp [en]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem mixtures_two_point_differ (ε₁ ε₂ g θ : ℝ) :
    (∑ a ∈ range 2, ∑ b ∈ range 2, (mixA a b : ℂ) * heis ε₁ ε₂ g θ lower₁ (raise₁ (basis a b)) a b)
      - (∑ a ∈ range 2, ∑ b ∈ range 2, (mixB a b : ℂ) * heis ε₁ ε₂ g θ lower₁ (raise₁ (basis a b)) a b)
      = ph (θ * ε₁) * (ph (g * θ) - 1) / 2 := by
  have h := mixtures_equal_marginals_differ ε₁ g θ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mixture_two_point, mixA, mixB]
  simp only [Nat.cast_zero, Nat.cast_one] at h ⊢
  norm_num at h ⊢
  linear_combination h

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology

/-- §7: the series of a diagonal mixture of finite mean occupation is summable. -/
theorem mixture_summable (p : ℕ × ℕ → ℝ) (hp : ∀ x, 0 ≤ p x) (h : Summable fun x : ℕ × ℕ => p x * (x.1 + 1)) (θ : ℕ × ℕ → ℝ) :
    Summable fun x : ℕ × ℕ => (p x : ℂ) * ((x.1 : ℂ) + 1) * Complex.exp (θ x * Complex.I) := by
  refine Summable.of_norm ?_
  convert h using 2 with x
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp x)]
  congr 1
  have : ((x.1 : ℂ) + 1) = ((x.1 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]; push_cast; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

/-- row 7.5: the remaining one-point functions and pairings -/
theorem rest_vanish (a b g θ : ℝ) :
    heis a b g θ lower₂ (basis 0 0) 0 0 = 0 ∧ heis a b g θ lower₂ (raise₁ (basis 0 0)) 0 0 = 0
    ∧ heis a b g θ lower₁ (heis a b g θ lower₂ (basis 0 0)) 0 0 = 0 ∧ raise₂ (raise₁ (basis 0 0)) 0 0 = 0
    ∧ raise₁ (basis 0 0) 0 0 = 0 ∧ raise₂ (basis 0 0) 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lower₂_evolved]; simp [lower₂, basis]
  · rw [lower₂_evolved]; simp [lower₂, raise₁]
  · rw [lower_evolved]; simp only [lower₁]; rw [lower₂_evolved]; simp [lower₂, basis]
  · simp [raise₂]
  · simp [raise₁]
  · simp [raise₂]

theorem number_choose₂ (r : ℕ) (f : Occ) (n m : ℕ) :
    (raise₂^[r] (lower₂^[r] f)) n m = ((r.factorial * m.choose r : ℕ) : ℂ) * f n m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction r generalizing f m with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    cases m with
    | zero => simp [raise₂]
    | succ k =>
      simp only [raise₂]
      rw [ih (lower₂ f) k, Nat.succ_descFactorial_succ]
      simp only [lower₂]
      have h := sqrt_mul_self_cast k
      push_cast
      linear_combination ((k.descFactorial r : ℂ) * f n (k + 1)) * h

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
