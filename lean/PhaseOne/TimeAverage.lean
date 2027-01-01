import Mathlib

/-!
# The average over time of a direct evolution against a statistical state fixed by conserved labels

Statements of the four papers of phase one:

For a family of projections `P i` with `P i * P j = δ P i` (the sectors of a conserved label; that they add to
the identity is not assumed, nor that `ρ` is a state):
* `dephase` — the block-diagonal part `∑ P i * ρ * P i`, and `statState` — `∑ (w i / d i) • P i` with the
  weights `w i = tr (ρ P i)` and `d i = tr (P i)`. No statement here connects `dephase` with an evolution in
  time; `time_average_bound` is the estimate for one scalar phase from which that connection is derived.
* `dephase_reads_functions`, `statState_reads_functions` — both read `∑ f i • P i` as `∑ f i * w i`.
* `agree_on_scalar_compressions` — both read alike every `A` whose compressions `P i * A * P i` are multiples
  of `P i`, whatever its elements between sectors.
* `dephase_eq_statState_of_scalar_blocks` — they are equal when every block of `ρ` is a multiple of its
  projection.
* `dephase_ne_statState_example` — one sector of dimension two: the readings `1` and `1/2`.
* `dephase_commutes` — the block-diagonal part commutes with every projection of the family.
* `time_average_bound` — the average over a time `T` of `exp (i ω t)`, `ω ≠ 0`, is at most `2 / (T |ω|)`.
* `cycle_time_average` — a sum over `ZMod m` is unchanged by a translation (a reindexing; no iterated map).
* `entropy_max_uniform` — Jensen's inequality for `-p log p` on a sector (no statement of uniqueness).
-/

namespace PhaseOne

open Matrix

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Field R]

def dephase (P : ι → Matrix n n R) (ρ : Matrix n n R) : Matrix n n R := ∑ i, P i * ρ * P i

def statState (P : ι → Matrix n n R) (ρ : Matrix n n R) : Matrix n n R :=
  ∑ i, ((ρ * P i).trace / (P i).trace) • P i

omit [DecidableEq n] in
theorem trace_block (P : ι → Matrix n n R) (ρ : Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (i : ι) :
    (P i * ρ * P i).trace = (ρ * P i).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, if_pos rfl, Matrix.trace_mul_comm]

theorem dephase_reads_functions (P : ι → Matrix n n R) (ρ : Matrix n n R) (f : ι → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) :
    (dephase P ρ * ∑ j, f j • P j).trace = ∑ i, f i * (ρ * P i).trace := by
  unfold dephase
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : P i * ρ * P i * ∑ j, f j • P j = f i • (P i * ρ * P i) := by
    rw [Matrix.mul_sum]
    have e' : ∀ j ∈ (Finset.univ : Finset ι), P i * ρ * P i * (f j • P j)
        = if j = i then f i • (P i * ρ * P i) else 0 := by
      intro j _
      rw [Matrix.mul_smul, Matrix.mul_assoc, hP]
      by_cases h : i = j
      · subst h
        simp
      · have h' : ¬ j = i := fun e => h e.symm
        simp [h, h']
    rw [Finset.sum_congr rfl e']
    simp
  rw [e, Matrix.trace_smul, smul_eq_mul]
  rw [trace_block P ρ hP i]

theorem statState_reads_functions (P : ι → Matrix n n R) (ρ : Matrix n n R) (f : ι → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hd : ∀ i, (P i).trace ≠ 0) :
    (statState P ρ * ∑ j, f j • P j).trace = ∑ i, f i * (ρ * P i).trace := by
  unfold statState
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : ((ρ * P i).trace / (P i).trace) • P i * ∑ j, f j • P j
      = (((ρ * P i).trace / (P i).trace) * f i) • P i := by
    rw [Matrix.mul_sum]
    have e' : ∀ j ∈ (Finset.univ : Finset ι), ((ρ * P i).trace / (P i).trace) • P i * (f j • P j)
        = if j = i then (((ρ * P i).trace / (P i).trace) * f i) • P i else 0 := by
      intro j _
      rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
      by_cases h : i = j
      · subst h
        simp
      · have h' : ¬ j = i := fun e => h e.symm
        simp [h, h']
    rw [Finset.sum_congr rfl e']
    simp
  rw [e, Matrix.trace_smul, smul_eq_mul]
  field_simp [hd i]

/-- Readings with scalar compressions: `tr (P i * A * P i)`-data only. -/
theorem agree_on_scalar_compressions (P : ι → Matrix n n R) (ρ A : Matrix n n R) (a : ι → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hd : ∀ i, (P i).trace ≠ 0)
    (hA : ∀ i, P i * A * P i = a i • P i) :
    (dephase P ρ * A).trace = ∑ i, a i * (ρ * P i).trace
      ∧ (statState P ρ * A).trace = ∑ i, a i * (ρ * P i).trace := by
  have hPP : ∀ i, P i * P i = P i := fun i => by rw [hP, if_pos rfl]
  constructor
  · unfold dephase
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (P i * ρ * P i * A).trace = (ρ * (P i * A * P i)).trace := by
      rw [Matrix.mul_assoc (P i * ρ), Matrix.mul_assoc (P i), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, hA, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  · unfold statState
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (P i * A).trace = a i * (P i).trace := by
      have : (P i * A).trace = (P i * A * P i).trace := by
        rw [Matrix.trace_mul_comm (P i * A), ← Matrix.mul_assoc, hPP]
      rw [this, hA, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, e]
    field_simp [hd i]

theorem dephase_eq_statState_of_scalar_blocks (P : ι → Matrix n n R) (ρ : Matrix n n R) (c : ι → R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hd : ∀ i, (P i).trace ≠ 0)
    (hblock : ∀ i, P i * ρ * P i = c i • P i) : dephase P ρ = statState P ρ := by
  unfold dephase statState
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ht : (ρ * P i).trace = c i * (P i).trace := by
    rw [← trace_block P ρ hP i, hblock, Matrix.trace_smul, smul_eq_mul]
  rw [hblock, ht, mul_div_assoc, div_self (hd i), mul_one]

theorem dephase_commutes (P : ι → Matrix n n R) (ρ : Matrix n n R)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (j : ι) :
    P j * dephase P ρ = dephase P ρ * P j := by
  unfold dephase
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.mul_assoc (P i * ρ), hP]
  by_cases h : j = i
  · subst h
    simp
  · have h' : ¬ i = j := fun e => h e.symm
    simp [h, h']

/-- One sector of dimension two (the resolution with the single projection `1`): the block-diagonal part of
`ρ = diag(1, 0)` is `ρ` itself, the statistical state is half the identity, and the reading `diag(1, 0)`
tells them apart. -/
theorem dephase_ne_statState_example :
    (dephase (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℚ)) !![1, 0; 0, 0] * !![1, 0; 0, 0]).trace = 1
      ∧ (statState (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℚ)) !![1, 0; 0, 0] * !![1, 0; 0, 0]).trace
          = 1 / 2 := by
  constructor
  · simp [dephase, Matrix.trace, Fin.sum_univ_two]
  · simp [statState, Matrix.trace, Fin.sum_univ_two]

/-- The average over the time `T` of a phase with frequency `ω ≠ 0` is at most `2 / (T |ω|)`. -/
theorem time_average_bound (ω T : ℝ) (hω : ω ≠ 0) (hT : 0 < T) :
    ‖(1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T, Complex.exp ((ω * Complex.I) * t)‖ ≤ 2 / (T * |ω|) := by
  have hc : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h1 : ‖Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ)) - Complex.exp ((ω : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ ≤ 2 := by
    have a1 : ‖Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ))‖ = 1 := by
      have : (ω : ℂ) * Complex.I * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have a2 : ‖Complex.exp ((ω : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ = 1 := by simp
    calc _ ≤ ‖Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ))‖ + ‖Complex.exp ((ω : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [a1, a2]; norm_num
  have h2 : ‖(ω : ℂ) * Complex.I‖ = |ω| := by simp
  have hω' : 0 < |ω| := abs_pos.mpr hω
  have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [norm_mul, norm_div, norm_div, norm_one, h2, hTn]
  have e : 1 / T * (‖Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ)) - Complex.exp ((ω : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ / |ω|)
      = ‖Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ)) - Complex.exp ((ω : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ / (T * |ω|) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- A cyclic shift: the sum of a reading along one period from any start is its sum over all places. -/
theorem cycle_time_average (m : ℕ) [NeZero m] (f : ZMod m → ℝ) (x : ZMod m) :
    ∑ k : ZMod m, f (x + k) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

/-- Among non-negative weights on a sector of `d` places with a given total, the sum of `-p log p` is at most
its value for equal weights. -/
theorem entropy_max_uniform {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, Real.negMulLog (p i) ≤ d * Real.negMulLog ((∑ i, p i) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ : Fin d => (1 : ℝ) / d)
    (p := p) (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hp i)
  simp only [smul_eq_mul] at h
  have e1 : ∑ i : Fin d, 1 / (d : ℝ) * Real.negMulLog (p i) = (∑ i, Real.negMulLog (p i)) / d := by
    rw [← Finset.mul_sum]; ring
  have e2 : ∑ i : Fin d, 1 / (d : ℝ) * p i = (∑ i, p i) / d := by
    rw [← Finset.mul_sum]; ring
  rw [e1, e2] at h
  have := (div_le_iff₀ hd').mp h
  linarith [mul_comm (Real.negMulLog ((∑ i, p i) / d)) (d : ℝ)]

end PhaseOne
