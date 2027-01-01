import Mathlib

/-!
# Transfer to physical systems, and the two-channel model

The topical paper on arithmetic tensor geometry, chapters 9 and 10.

* `transfer_iterate` — if the reading is the decoding of the encoded state and the encoding
  intertwines the operation with its representation, the reading after `n` steps is the decoding
  of the `n`-th represented step.
* `loss_of_multiple` — the loss of a multiple of a tensor differs by `- l log |m|_v`.
* `gap_scalar_invariant` — the local gap `H + l log F - P` does not change under a scalar.
* `gap_example_pos` — the gap of the example at the prime five is positive.
* `occupation_quarter_turn`, `occupation_half_turn` — the occupation `cos² θ` goes to its
  complement after a quarter turn and returns after a half turn.
* `binary_entropy_symm` — the entropy of the occupation is the same for an occupation and its
  complement.
* `two_channel_components` — the two real components of the solution and their derivatives.
* `two_channel_first_order` — with these, the derivative of the state is the fixed element times
  the state, and the square of the fixed element is `- ω²`.
* `energy_current` — the rate of the energy of the first channel.
* `loss_two_strictMono`, `loss_two_bounds` — the loss at the prime two of the encoding
  `diag (1, 2)` increases strictly with the scale and stays between `0` and `log 2`.
* `rest_energy_change` — the change of a rest energy `C + m c²` between two branches.
-/

namespace ArithmeticTensor

open Real

theorem transfer_iterate {S T R : Type*} (Φ : S → S) (U : T → T) (Enc : S → T) (Dec : T → R)
    (O : S → R) (hO : ∀ x, O x = Dec (Enc x)) (hint : ∀ x, Enc (Φ x) = U (Enc x)) (n : ℕ) (x : S) :
    O (Φ^[n] x) = Dec (U^[n] (Enc x)) := by
  rw [hO]
  congr 1
  induction n generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hint, ← Function.iterate_succ_apply]

theorem loss_of_multiple (H P l logm : ℝ) :
    (H - (P + l * logm)) - (H - P) = -(l * logm) := by ring

theorem gap_scalar_invariant (H P l logF logc : ℝ) :
    H + l * (logF + logc) - (P + l * logc) = H + l * logF - P := by ring

theorem gap_example_pos (l : ℝ) (hl : 0 < l) : 0 < Real.log (2 / (1 + (5 : ℝ) ^ (-(2 * l)))) := by
  apply Real.log_pos
  have h1 : (5 : ℝ) ^ (-(2 * l)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 0 < (5 : ℝ) ^ (-(2 * l)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem occupation_quarter_turn (θ : ℝ) : Real.cos (θ + π / 2) ^ 2 = 1 - Real.cos θ ^ 2 := by
  rw [Real.cos_add_pi_div_two]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem occupation_half_turn (θ : ℝ) : Real.cos (θ + π) ^ 2 = Real.cos θ ^ 2 := by
  rw [Real.cos_add_pi]
  ring

/-- The entropy of an occupation `p` of one of two channels. -/
noncomputable def binaryEntropy' (p : ℝ) : ℝ := Real.negMulLog p + Real.negMulLog (1 - p)

theorem binary_entropy_symm (p : ℝ) : binaryEntropy' (1 - p) = binaryEntropy' p := by
  unfold binaryEntropy'
  rw [sub_sub_cancel]
  ring

theorem entropy_quarter_period (θ : ℝ) :
    binaryEntropy' (Real.cos (θ + π / 2) ^ 2) = binaryEntropy' (Real.cos θ ^ 2) := by
  rw [occupation_quarter_turn, binary_entropy_symm]

theorem two_channel_components (ω t : ℝ) :
    HasDerivAt (fun s => Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t ∧
      HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have h : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  constructor
  · have := h.cos
    convert this using 1
    ring
  · have := h.sin
    convert this using 1
    ring

theorem two_channel_first_order (ω c s : ℝ) :
    ((-(ω * s) : ℝ) : ℂ) = (-Complex.I * ω) * (-Complex.I * s) ∧
      (-Complex.I * ((ω * c : ℝ) : ℂ)) = (-Complex.I * ω) * (c : ℂ) ∧
      (-Complex.I * (ω : ℂ)) ^ 2 = -(ω : ℂ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    linear_combination (-(ω : ℂ) * s) * Complex.I_sq
  · push_cast
    ring
  · linear_combination (ω : ℂ) ^ 2 * Complex.I_sq

theorem energy_current (E ω t : ℝ) :
    HasDerivAt (fun s => E * Real.cos (ω * s) ^ 2) (-(E * ω * Real.sin (2 * (ω * t)))) t := by
  have h := (two_channel_components ω t).1
  have h2 := (h.pow 2).const_mul E
  convert h2 using 1
  rw [Real.sin_two_mul]
  simp
  ring

/-- The loss at the prime two of the encoding `diag (1, 2)` at scale `l`. -/
noncomputable def lossTwo (l : ℝ) : ℝ := Real.log (2 / (1 + (2 : ℝ) ^ (-l)))

theorem loss_two_strictMono : StrictMono lossTwo := by
  intro a b hab
  unfold lossTwo
  have ha : 0 < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < (2 : ℝ) ^ (-b) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : (2 : ℝ) ^ (-b) < (2 : ℝ) ^ (-a) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  apply Real.log_lt_log (by positivity)
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

theorem loss_two_bounds (l : ℝ) (hl : 0 ≤ l) : 0 ≤ lossTwo l ∧ lossTwo l < Real.log 2 := by
  unfold lossTwo
  have h0 : 0 < (2 : ℝ) ^ (-l) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (2 : ℝ) ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    linarith
  · apply Real.log_lt_log (by positivity)
    rw [div_lt_iff₀ (by linarith)]
    linarith

theorem rest_energy_change (C C' m m' c c' : ℝ) :
    (C' + m' * c' ^ 2) - (C + m * c ^ 2)
      = (C' - C) + c ^ 2 * (m' - m) + m' * (c' - c) * (c' + c) := by ring

end ArithmeticTensor
