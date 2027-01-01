import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two modes

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory

/-- 4.5 for any finite nonempty index (two modes with a cutoff: `Fin K × Fin K`). -/
theorem cutoff_general {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A B : Matrix ι ι ℂ) :
    A * B - B * A ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one] at ht
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this ht.symm

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

/-- In finite dimension no two matrices have the commutator one; the proof takes the trace. -/
theorem cutoff_commutator_trace (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * B - B * A ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one] at ht
  simp at ht
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact this ht.symm

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

theorem extended_mode_commutator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h : H →ₗ[ℂ] H) (f : H) (γ : ℂ) (hf : inner ℂ f f = (1 : ℂ)) :
    h (γ • (inner ℂ f f • f)) - γ • (inner ℂ f (h f) • f) = γ • (h f - inner ℂ f (h f) • f) := by
  rw [hf, one_smul, map_smul, smul_sub]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

/-- Components on the occupations of two modes. -/
abbrev Occ := ℕ → ℕ → ℂ

noncomputable def lower₁ (f : Occ) : Occ := fun n m => (Real.sqrt (n + 1) : ℂ) * f (n + 1) m

noncomputable def lower₂ (f : Occ) : Occ := fun n m => (Real.sqrt (m + 1) : ℂ) * f n (m + 1)

noncomputable def raise₁ (f : Occ) : Occ := fun n m =>
  match n with
  | 0 => 0
  | (k + 1) => (Real.sqrt (k + 1) : ℂ) * f k m

noncomputable def raise₂ (f : Occ) : Occ := fun n m =>
  match m with
  | 0 => 0
  | (k + 1) => (Real.sqrt (k + 1) : ℂ) * f n k

theorem sqrt_mul_self_cast (k : ℕ) :
    ((Real.sqrt (k + 1) : ℂ)) * ((Real.sqrt (k + 1) : ℂ)) = ((k : ℂ) + 1) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring

theorem ccr₁ (f : Occ) (n m : ℕ) : lower₁ (raise₁ f) n m - raise₁ (lower₁ f) n m = f n m := by
  cases n with
  | zero => simp [lower₁, raise₁]
  | succ k =>
    simp only [lower₁, raise₁]
    have e1 : (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * ((Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * f (k + 1) m)
        = ((k : ℂ) + 2) * f (k + 1) m := by
      rw [← mul_assoc]
      have := sqrt_mul_self_cast (k + 1)
      push_cast at this ⊢
      rw [this]; ring
    have e2 : (Real.sqrt (k + 1) : ℂ) * ((Real.sqrt (k + 1) : ℂ) * f (k + 1) m)
        = ((k : ℂ) + 1) * f (k + 1) m := by
      rw [← mul_assoc, sqrt_mul_self_cast]
    push_cast at e1 ⊢
    rw [e1, e2]; ring

theorem ccr₂ (f : Occ) (n m : ℕ) : lower₂ (raise₂ f) n m - raise₂ (lower₂ f) n m = f n m := by
  cases m with
  | zero => simp [lower₂, raise₂]
  | succ k =>
    simp only [lower₂, raise₂]
    have e1 : (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * ((Real.sqrt ((k + 1 : ℕ) + 1) : ℂ) * f n (k + 1))
        = ((k : ℂ) + 2) * f n (k + 1) := by
      rw [← mul_assoc]
      have := sqrt_mul_self_cast (k + 1)
      push_cast at this ⊢
      rw [this]; ring
    have e2 : (Real.sqrt (k + 1) : ℂ) * ((Real.sqrt (k + 1) : ℂ) * f n (k + 1))
        = ((k : ℂ) + 1) * f n (k + 1) := by
      rw [← mul_assoc, sqrt_mul_self_cast]
    push_cast at e1 ⊢
    rw [e1, e2]; ring

/-- `[a_j, a_j†] = 1` for both modes, on every sequence. -/
theorem ccr_same (f : Occ) :
    (fun n m => lower₁ (raise₁ f) n m - raise₁ (lower₁ f) n m) = f
    ∧ (fun n m => lower₂ (raise₂ f) n m - raise₂ (lower₂ f) n m) = f :=
  ⟨by funext n m; exact ccr₁ f n m, by funext n m; exact ccr₂ f n m⟩

/-- Lowering of one mode commutes with raising of the other. -/
theorem ccr_distinct (f : Occ) :
    lower₁ (raise₂ f) = raise₂ (lower₁ f) ∧ lower₂ (raise₁ f) = raise₁ (lower₂ f) := by
  constructor
  · funext n m
    cases m with
    | zero => simp [lower₁, raise₂]
    | succ k => simp only [lower₁, raise₂]; ring
  · funext n m
    cases n with
    | zero => simp [lower₂, raise₁]
    | succ k => simp only [lower₂, raise₁]; ring

theorem lower_commute (f : Occ) :
    lower₁ (lower₂ f) = lower₂ (lower₁ f) ∧ raise₁ (raise₂ f) = raise₂ (raise₁ f) := by
  constructor
  · funext n m; simp only [lower₁, lower₂]; ring
  · funext n m
    cases n with
    | zero => cases m <;> simp [raise₁, raise₂]
    | succ k =>
      cases m with
      | zero => simp [raise₁, raise₂]
      | succ l => simp only [raise₁, raise₂]; ring

/-- The field of two modes at a point, `Ψ = u₁ a₁ + u₂ a₂`, and its adjoint combination
`Ψ† = conj(w₁) a₁† + conj(w₂) a₂†`: the commutator is the number `u₁ conj(w₁) + u₂ conj(w₂)`
(the projection kernel when `u_j = u_j(x)`, `w_j = u_j(y)`). -/
theorem field_commutator_kernel (u₁ u₂ w₁ w₂ : ℂ) (f : Occ) (n m : ℕ) :
    (u₁ * lower₁ (fun a b => (starRingEnd ℂ) w₁ * raise₁ f a b + (starRingEnd ℂ) w₂ * raise₂ f a b) n m
      + u₂ * lower₂ (fun a b => (starRingEnd ℂ) w₁ * raise₁ f a b + (starRingEnd ℂ) w₂ * raise₂ f a b) n m)
    - ((starRingEnd ℂ) w₁ * raise₁ (fun a b => u₁ * lower₁ f a b + u₂ * lower₂ f a b) n m
      + (starRingEnd ℂ) w₂ * raise₂ (fun a b => u₁ * lower₁ f a b + u₂ * lower₂ f a b) n m)
    = (u₁ * (starRingEnd ℂ) w₁ + u₂ * (starRingEnd ℂ) w₂) * f n m := by
  have h1 := ccr₁ f n m
  have h2 := ccr₂ f n m
  have h12 := congrFun (congrFun (ccr_distinct f).1 n) m
  have h21 := congrFun (congrFun (ccr_distinct f).2 n) m
  have l1 : ∀ (g h : Occ) (c d : ℂ), lower₁ (fun a b => c * g a b + d * h a b) n m
      = c * lower₁ g n m + d * lower₁ h n m := by intro g h c d; simp only [lower₁]; ring
  have l2 : ∀ (g h : Occ) (c d : ℂ), lower₂ (fun a b => c * g a b + d * h a b) n m
      = c * lower₂ g n m + d * lower₂ h n m := by intro g h c d; simp only [lower₂]; ring
  have r1 : ∀ (g h : Occ) (c d : ℂ), raise₁ (fun a b => c * g a b + d * h a b) n m
      = c * raise₁ g n m + d * raise₁ h n m := by
    intro g h c d; cases n <;> simp only [raise₁] <;> ring
  have r2 : ∀ (g h : Occ) (c d : ℂ), raise₂ (fun a b => c * g a b + d * h a b) n m
      = c * raise₂ g n m + d * raise₂ h n m := by
    intro g h c d; cases m <;> simp only [raise₂] <;> ring
  rw [l1, l2, r1, r2]
  linear_combination (u₁ * (starRingEnd ℂ) w₁) * h1 + (u₂ * (starRingEnd ℂ) w₂) * h2
    + (u₁ * (starRingEnd ℂ) w₂) * h12 + (u₂ * (starRingEnd ℂ) w₁) * h21

/-- The energy of §5 as a multiplication on components. -/
def energy (ε₁ ε₂ g : ℝ) (f : Occ) : Occ :=
  fun n m => ((ε₁ * n + ε₂ * m + g * n * m : ℝ) : ℂ) * f n m

/-- §7: `[H, a₁] = −(ε₁ + g N₂) a₁`, and the same for the other mode. -/
theorem comm_energy_lower (ε₁ ε₂ g : ℝ) (f : Occ) (n m : ℕ) :
    energy ε₁ ε₂ g (lower₁ f) n m - lower₁ (energy ε₁ ε₂ g f) n m
        = -((ε₁ + g * m : ℝ) : ℂ) * lower₁ f n m
    ∧ energy ε₁ ε₂ g (lower₂ f) n m - lower₂ (energy ε₁ ε₂ g f) n m
        = -((ε₂ + g * n : ℝ) : ℂ) * lower₂ f n m := by
  constructor <;> simp only [energy, lower₁, lower₂] <;> push_cast <;> ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap Finset

theorem lower_bound_sector (N : ℕ) (f : Occ) :
    ∑ n ∈ range N, ‖lower₁ f n (N - 1 - n)‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ range (N + 1), ‖f n (N - n)‖ ^ 2 := by
  rw [Finset.sum_range_succ' (fun n => ‖f n (N - n)‖ ^ 2), mul_add, Finset.mul_sum]
  have h : ∀ n ∈ range N, ‖lower₁ f n (N - 1 - n)‖ ^ 2 ≤ (N : ℝ) * ‖f (n + 1) (N - (n + 1))‖ ^ 2 := by
    intro n hn
    have hn' : n < N := Finset.mem_range.mp hn
    have e : N - 1 - n = N - (n + 1) := by omega
    simp only [lower₁]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    have : ((n : ℝ) + 1) ≤ N := by exact_mod_cast hn'
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h0 : 0 ≤ (N : ℝ) * ‖f 0 (N - 0)‖ ^ 2 := by positivity
  linarith [Finset.sum_le_sum h]

theorem raise_bound_sector (N : ℕ) (f : Occ) :
    ∑ n ∈ range (N + 2), ‖raise₁ f n (N + 1 - n)‖ ^ 2
      ≤ ((N : ℝ) + 1) * ∑ n ∈ range (N + 1), ‖f n (N - n)‖ ^ 2 := by
  rw [Finset.sum_range_succ' (fun n => ‖raise₁ f n (N + 1 - n)‖ ^ 2), Finset.mul_sum]
  have h : ∀ n ∈ range (N + 1), ‖raise₁ f (n + 1) (N + 1 - (n + 1))‖ ^ 2
      ≤ ((N : ℝ) + 1) * ‖f n (N - n)‖ ^ 2 := by
    intro n hn
    have hn' : n < N + 1 := Finset.mem_range.mp hn
    have e : N + 1 - (n + 1) = N - n := by omega
    simp only [raise₁]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    have : ((n : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast hn'
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h0 : ‖raise₁ f 0 (N + 1 - 0)‖ ^ 2 = 0 := by simp [raise₁]
  linarith [Finset.sum_le_sum h]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory

noncomputable def ket (n m : ℕ) : Occ := fun a b => if a = n ∧ b = m then 1 else 0

theorem adj₁ (n m k l : ℕ) : lower₁ (ket n m) k l = (starRingEnd ℂ) (raise₁ (ket k l) n m) := by
  cases n with
  | zero => simp [lower₁, raise₁, ket]
  | succ p =>
    simp only [lower₁, raise₁, ket]
    by_cases h : k = p <;> by_cases h' : l = m <;> simp [h, h', eq_comm] <;> simp_all [eq_comm]

theorem adj₂ (n m k l : ℕ) : lower₂ (ket n m) k l = (starRingEnd ℂ) (raise₂ (ket k l) n m) := by
  cases m with
  | zero => simp [lower₂, raise₂, ket]
  | succ p =>
    simp only [lower₂, raise₂, ket]
    by_cases h : l = p <;> by_cases h' : k = n <;> simp [h, h', eq_comm] <;> simp_all [eq_comm]

theorem raise_adjoint (n m k l : ℕ) :
    lower₁ (ket n m) k l = (starRingEnd ℂ) (raise₁ (ket k l) n m)
    ∧ lower₂ (ket n m) k l = (starRingEnd ℂ) (raise₂ (ket k l) n m) :=
  ⟨adj₁ n m k l, adj₂ n m k l⟩

/-- 4.2, finite sections: `Σ_{n<N} conj(g n m) (a f) n m = Σ_{n<N+1} conj((a† g) n m) f n m`. -/
theorem raise_adjoint_sections (f g : Occ) (N : ℕ) (m : ℕ) :
    ∑ n ∈ Finset.range N, (starRingEnd ℂ) (g n m) * lower₁ f n m
      = ∑ n ∈ Finset.range (N + 1), (starRingEnd ℂ) (raise₁ g n m) * f n m := by
  rw [Finset.sum_range_succ']
  simp only [raise₁, lower₁, map_zero, zero_mul, add_zero, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
