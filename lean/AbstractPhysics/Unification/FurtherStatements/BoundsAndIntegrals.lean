import Mathlib

/-!
# Further statements: a sharp bound, a first integral, a gap, a phase estimate

Node of the theory: `Unification`. Statements cited by the four papers of phase one:
the identity behind the bound `2√2` for two pairs of readings (I.15.T06, III.04.T05);
the first integral of motion in a static field of clock rates (II.03.T02);
the gap between counted weights and Gibbs weights of a finite reservoir (IV.04.T02);
the estimate of a phase used for a finite time of observation (IV.08.T07).
-/

namespace AbstractPhysics.Unification.FurtherStatements

section SharpBound

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- With `A i * A i = 1`, `B j * B j = 1`, each `A i` commuting with each `B j`, and `r * r = 2`:
the sum of two squares equals `8 - 2 r C`, where `C = A₁(B₁+B₂) + A₂(B₁-B₂)`.
Where squares are non-negative this is `C ≤ 4 / r = 2√2`. -/
theorem two_pairs_sharp_identity (A₁ A₂ B₁ B₂ : R) (r : ℝ) (hr : r * r = 2)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h₁₁ : A₁ * B₁ = B₁ * A₁) (h₁₂ : A₁ * B₂ = B₂ * A₁)
    (h₂₁ : A₂ * B₁ = B₁ * A₂) (h₂₂ : A₂ * B₂ = B₂ * A₂) :
    (r • A₁ - (B₁ + B₂)) * (r • A₁ - (B₁ + B₂)) + (r • A₂ - (B₁ - B₂)) * (r • A₂ - (B₁ - B₂))
      = (8 : ℝ) • (1 : R) - (2 * r) • (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) := by
  have e₁ : (r • A₁ - (B₁ + B₂)) * (r • A₁ - (B₁ + B₂))
      = (r * r) • (A₁ * A₁) - r • (A₁ * B₁) - r • (A₁ * B₂) - r • (B₁ * A₁) - r • (B₂ * A₁)
        + B₁ * B₁ + B₁ * B₂ + B₂ * B₁ + B₂ * B₂ := by
    simp only [sub_mul, mul_sub, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  have e₂ : (r • A₂ - (B₁ - B₂)) * (r • A₂ - (B₁ - B₂))
      = (r * r) • (A₂ * A₂) - r • (A₂ * B₁) + r • (A₂ * B₂) - r • (B₁ * A₂) + r • (B₂ * A₂)
        + B₁ * B₁ - B₁ * B₂ - B₂ * B₁ + B₂ * B₂ := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  rw [e₁, e₂, hr, hA₁, hA₂, hB₁, hB₂, ← h₁₁, ← h₁₂, ← h₂₁, ← h₂₂]
  simp only [mul_add, mul_sub]
  module

end SharpBound

/-- The first integral of motion in a static field of clock rates: with `ε² = E₀² + c₂ p²`,
`E = N ε` and the rate `v = N c₂ p / ε`, the combination `(1 - v²/(c₂ N²))/N²` equals `E₀²/E²`. -/
theorem first_integral_static (E₀ c₂ p N ε : ℝ) (_hc : c₂ ≠ 0) (hN : N ≠ 0) (hε : ε ≠ 0)
    (h : ε ^ 2 = E₀ ^ 2 + c₂ * p ^ 2) :
    (1 - (N * c₂ * p / ε) ^ 2 / (c₂ * N ^ 2)) / N ^ 2 = E₀ ^ 2 / (N * ε) ^ 2 := by
  have h' : E₀ ^ 2 = ε ^ 2 - c₂ * p ^ 2 := by linarith
  rw [h']
  field_simp

/-- The gap between the ratio of the Gibbs weights and the ratio of successive counted weights
of a finite reservoir, and its sign. -/
theorem counted_ratio_gap (M n k : ℝ) (hMn : n < M) (hk : 0 ≤ k) :
    n / (M - n) - (n - k) / (M - n + k + 1) = (k * M + n) / ((M - n) * (M - n + k + 1)) := by
  have h1 : M - n ≠ 0 := by linarith
  have h2 : M - n + k + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem counted_ratio_below (M n k : ℝ) (hn : 0 < n) (hMn : n < M) (hk : 0 ≤ k) :
    (n - k) / (M - n + k + 1) < n / (M - n) := by
  have h := counted_ratio_gap M n k hMn hk
  have hpos : 0 < (k * M + n) / ((M - n) * (M - n + k + 1)) := by
    apply div_pos
    · have : 0 ≤ k * M := mul_nonneg hk (by linarith)
      linarith
    · exact mul_pos (by linarith) (by linarith)
  linarith

/-- The derivative of the frequency on the branch `ω² = ω₀² + c₂ k²`: the packet rate is `c₂ k / ω`. -/
theorem branch_packet_rate (ω₀ c₂ k : ℝ) (hpos : 0 < ω₀ ^ 2 + c₂ * k ^ 2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (ω₀ ^ 2 + c₂ * x ^ 2))
      (c₂ * k / Real.sqrt (ω₀ ^ 2 + c₂ * k ^ 2)) k := by
  have h1 : HasDerivAt (fun x : ℝ => ω₀ ^ 2 + c₂ * x ^ 2) (c₂ * (2 * k)) k := by
    have := ((hasDerivAt_pow 2 k).const_mul c₂).const_add (ω₀ ^ 2)
    simpa using this
  have h2 := h1.sqrt (ne_of_gt hpos)
  convert h2 using 1
  field_simp

/-- Two successive bonds of a chain of variables `±1`: summing over the middle variable gives one bond
whose parameter is the product of the two. Hence `b` bonds give the parameter `t ^ b` (IV.07.C03). -/
theorem chain_two_bonds (t u s₀ s₁ : ℝ) :
    (1 + t * s₀ * 1) * (1 + u * 1 * s₁) + (1 + t * s₀ * (-1)) * (1 + u * (-1) * s₁)
      = 2 * (1 + (t * u) * s₀ * s₁) := by
  ring

/-- The parameter of `b` successive bonds: by induction from `chain_two_bonds`, with the factor `2 ^ (b - 1)`
left out, the composite parameter of a bond of parameter `t` repeated `b + 1` times is `t ^ (b + 1)`. -/
theorem chain_parameter (t : ℝ) : ∀ b : ℕ, (fun u => t * u)^[b] t = t ^ (b + 1)
  | 0 => by simp
  | b + 1 => by
      rw [Function.iterate_succ_apply', chain_parameter t b]
      ring

/-- A phase over a time `t` changes by at most `|t| |E - E'| / |a|` when the energy is moved from `E` to `E'`
(IV.08.T07, the estimate for a finite time of observation). -/
theorem phase_change_le (t E E' a : ℝ) :
    ‖Complex.exp (Complex.I * ((-(t * E / a) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(t * E' / a) : ℝ) : ℂ))‖
      ≤ |t| * |E - E'| / |a| := by
  have h : Complex.exp (Complex.I * ((-(t * E / a) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(t * E' / a) : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((-(t * E' / a) : ℝ) : ℂ))
        * (Complex.exp (Complex.I * ((-(t * E / a) - -(t * E' / a) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * ((-(t * E' / a) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs]
  have : -(t * E / a) - -(t * E' / a) = -(t * (E - E') / a) := by ring
  rw [this, abs_neg, abs_div, abs_mul]

/-- With `a = cos θ` for a member of the circular branch, `0 < |θ| < π/2`: some power of the member has
`cos (n θ) ≤ 0`. So a family closed under composition in which every member has `a > 0` contains no such
member (the remark after II.02.C02). -/
theorem circular_member_reaches_nonpositive (θ : ℝ) (h0 : 0 < |θ|) (h1 : |θ| < Real.pi / 2) :
    ∃ n : ℕ, Real.cos (n * θ) ≤ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.pi / 2 / |θ|)
  have hpos : (0 : ℝ) < Real.pi / 2 := by positivity
  -- the least such n
  classical
  let P : ℕ → Prop := fun m => Real.pi / 2 ≤ m * |θ|
  have hP : ∃ m, P m := ⟨n, by
    have := (div_le_iff₀ h0).mp hn
    simpa [P] using this⟩
  let m := Nat.find hP
  have hm : Real.pi / 2 ≤ m * |θ| := Nat.find_spec hP
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    simp at hm
    linarith
  have hlt : ((m - 1 : ℕ) : ℝ) * |θ| < Real.pi / 2 := by
    have := Nat.find_min hP (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
    simpa [P, not_le] using this
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]; simp
  rw [hcast] at hlt
  have hup : (m : ℝ) * |θ| ≤ Real.pi + Real.pi / 2 := by nlinarith
  refine ⟨m, ?_⟩
  have habs : Real.cos (m * θ) = Real.cos (m * |θ|) := by
    rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [habs]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le hm hup

end AbstractPhysics.Unification.FurtherStatements
