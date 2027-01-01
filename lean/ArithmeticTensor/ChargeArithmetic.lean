import Mathlib

/-!
# the arithmetic form of the interaction of charges on (place, scale)

Nodes are pairs (place, scale), or blocks of such pairs. No temperature, no distance in parts 1 to 4.

1. *The integer coupling matrix*: `pairing_integral`, `den_dvd_det`, `prime_of_den`, `den_dvd_return`,
   `coprime_classes_integral`, `energy_after_move`, `order_of_group`, `prime_parts`.
2. *What is kept, and the turn of the scale*: `total_kept`, `neutral_of_solution`, `parity_kept`,
   `double_cover_det`, `turn_factor_diff`, `turn_factor_mul`, `common_prime_two`, `odd_kind_of_cover`.
3. *Sums over blocks of squares of enclosed counts*: `block_energy`, `block_energy_nonneg`,
   `two_charges`, `equal_cost_opposite_gain`, `potential_le_own`, `bound_order_costs`,
   `coupled_structure_gains`, `blocks_from_diagonal`, `count_through_surface`, `group_in_large_blocks`.
4. *Parity and the alternating structure*: `parity_minimal`, `alternating_box`, `alternating_lowest`.
5. *Readings by distance*: `scales_that_act`, `inverse_distance`.
6. *Prime by prime*: `scales_in_common`, `layer_log`, `all_places_zero`, `neutral_unit_free`.
-/

namespace ArithmeticTensor.ChargeArithmetic

open Matrix Finset

/-! ### 1. The integer coupling matrix -/

section Network

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `K` with rational entries. -/
abbrev rat (K : Matrix n n ℤ) : Matrix n n ℚ := K.map (Int.castRingHom ℚ)

/-- A configuration with rational entries. -/
abbrev ratv (t : n → ℤ) : n → ℚ := fun i => (t i : ℚ)

/-- The pairing `tᵀ K⁻¹ s` of two integer configurations. -/
noncomputable def pairing (K : Matrix n n ℤ) (t s : n → ℤ) : ℚ := ratv t ⬝ᵥ ((rat K)⁻¹ *ᵥ ratv s)

lemma det_rat (K : Matrix n n ℤ) : (rat K).det = (K.det : ℚ) := by
  exact ((Int.castRingHom ℚ).map_det K).symm

lemma isUnit_rat {K : Matrix n n ℤ} (h : K.det ≠ 0) : IsUnit (rat K).det := by
  rw [det_rat]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast h)

lemma mulVec_rat (K : Matrix n n ℤ) (z : n → ℤ) : rat K *ᵥ ratv z = ratv (K *ᵥ z) := by
  ext i; simp [mulVec, dotProduct, ratv]

lemma dot_rat (t z : n → ℤ) : ratv t ⬝ᵥ ratv z = ((t ⬝ᵥ z : ℤ) : ℚ) := by
  simp [dotProduct, ratv]

/-- If `m` copies of `s` are the image of the integer potential `z`, then `m` times the pairing is an
integer. -/
theorem mul_pairing_of_return {K : Matrix n n ℤ} (h : K.det ≠ 0) (t : n → ℤ) {s z : n → ℤ} {m : ℤ}
    (hz : K *ᵥ z = m • s) : (m : ℚ) * pairing K t s = ((t ⬝ᵥ z : ℤ) : ℚ) := by
  have h1 : (m : ℚ) • ratv s = rat K *ᵥ ratv z := by
    rw [mulVec_rat, hz]; ext i; simp [ratv]
  have h2 : (m : ℚ) • ((rat K)⁻¹ *ᵥ ratv s) = ratv z := by
    rw [← mulVec_smul, h1, mulVec_mulVec, nonsing_inv_mul _ (isUnit_rat h), one_mulVec]
  rw [pairing, ← smul_eq_mul, ← dotProduct_smul, h2, dot_rat]

/-- The return after `det K` copies: the potential `adj K · s`. -/
theorem return_after_det (K : Matrix n n ℤ) (s : n → ℤ) : K *ᵥ (K.adjugate *ᵥ s) = K.det • s := by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- `det K · tᵀK⁻¹s` is the integer `tᵀ adj(K) s`. -/
theorem pairing_integral {K : Matrix n n ℤ} (h : K.det ≠ 0) (t s : n → ℤ) :
    (K.det : ℚ) * pairing K t s = ((t ⬝ᵥ (K.adjugate *ᵥ s) : ℤ) : ℚ) :=
  mul_pairing_of_return h t (return_after_det K s)

lemma den_dvd_of_mul {x : ℚ} {m k : ℤ} (h : (m : ℚ) * x = k) : (x.den : ℤ) ∣ m := by
  have h1 : m * x.num = k * x.den := by
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have : (m : ℚ) * (x.num / x.den) = k := by rw [Rat.num_div_den]; exact h
    field_simp at this
    rw [mul_comm k]; exact_mod_cast this
  have h2 : (x.den : ℤ) ∣ m * x.num := ⟨k, by rw [h1]; ring⟩
  have h3 : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  exact h3.dvd_of_dvd_mul_right h2

/-- The denominator of the pairing divides every number of copies with an integer potential. -/
theorem den_dvd_return {K : Matrix n n ℤ} (h : K.det ≠ 0) (t : n → ℤ) {s z : n → ℤ} {m : ℤ}
    (hz : K *ᵥ z = m • s) : ((pairing K t s).den : ℤ) ∣ m :=
  den_dvd_of_mul (mul_pairing_of_return h t hz)

/-- The denominator of the pairing divides `det K`. -/
theorem den_dvd_det {K : Matrix n n ℤ} (h : K.det ≠ 0) (t s : n → ℤ) :
    ((pairing K t s).den : ℤ) ∣ K.det := den_dvd_return h t (return_after_det K s)

/-- Only primes of `det K` occur in the denominator. -/
theorem prime_of_den {K : Matrix n n ℤ} (h : K.det ≠ 0) (t s : n → ℤ) {p : ℕ}
    (hp : p ∣ (pairing K t s).den) : (p : ℤ) ∣ K.det :=
  (Int.natCast_dvd_natCast.mpr hp).trans (den_dvd_det h t s)

lemma pairing_comm {K : Matrix n n ℤ} (hK : K.IsSymm) (t s : n → ℤ) :
    pairing K t s = pairing K s t := by
  have h1 : ((rat K)⁻¹)ᵀ = (rat K)⁻¹ := by
    rw [transpose_nonsing_inv]; congr 1; ext i j; simp [hK.apply i j]
  unfold pairing
  rw [dotProduct_mulVec, ← mulVec_transpose, h1, dotProduct_comm]

/-- Two configurations whose returns are coprime have an integral pairing: different primes do not
interact in the fractional part. -/
theorem coprime_classes_integral {K : Matrix n n ℤ} (h : K.det ≠ 0) (hK : K.IsSymm)
    {t s y z : n → ℤ} {a b : ℤ} (hab : IsCoprime a b) (ht : K *ᵥ y = a • t) (hs : K *ᵥ z = b • s) :
    ∃ k : ℤ, pairing K t s = k := by
  obtain ⟨u, v, huv⟩ := hab
  have h1 := mul_pairing_of_return h s ht
  have h2 := mul_pairing_of_return h t hs
  rw [pairing_comm hK] at h1
  refine ⟨u * (s ⬝ᵥ y) + v * (t ⬝ᵥ z), ?_⟩
  have h3 : (u : ℚ) * a + v * b = 1 := by exact_mod_cast huv
  push_cast
  rw [← h1, ← h2]
  linear_combination (-(pairing K t s)) * h3

/-- A move of the structure (adding `K z`) changes the energy by an integer. -/
theorem energy_after_move {K : Matrix n n ℤ} (h : K.det ≠ 0) (hK : K.IsSymm) (t z : n → ℤ) :
    pairing K (t + K *ᵥ z) (t + K *ᵥ z)
      = pairing K t t + ((2 * (t ⬝ᵥ z) + (K *ᵥ z) ⬝ᵥ z : ℤ) : ℚ) := by
  have e (r : n → ℤ) : pairing K r (K *ᵥ z) = ((r ⬝ᵥ z : ℤ) : ℚ) := by
    simpa using mul_pairing_of_return (m := 1) h r (by simp : K *ᵥ z = (1 : ℤ) • (K *ᵥ z))
  have add_r (r s s' : n → ℤ) : pairing K r (s + s') = pairing K r s + pairing K r s' := by
    have : ratv (s + s') = ratv s + ratv s' := by ext i; simp [ratv]
    simp only [pairing, this, mulVec_add, dotProduct_add]
  rw [add_r, e, pairing_comm hK _ t, add_r, e, add_dotProduct]
  push_cast; ring

/-- The configurations modulo the moves of the structure form a group with `|det K|` elements. -/
theorem order_of_group {K : Matrix n n ℤ} (h : K.det ≠ 0) :
    Nat.card ((n → ℤ) ⧸ LinearMap.range (Matrix.toLin' K)) = K.det.natAbs := by
  have hinj : Function.Injective (Matrix.toLin' K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero h (by simpa using hv)
  have := Submodule.natAbs_det_equiv (LinearMap.range (Matrix.toLin' K))
    (LinearEquiv.ofInjective (Matrix.toLin' K) hinj)
  rw [← this]
  congr 1
  have h2 : ((LinearMap.range (Matrix.toLin' K)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap
        ((LinearEquiv.ofInjective (Matrix.toLin' K) hinj : _ ≃ₗ[ℤ] _) : (n → ℤ) →+ _))
      = Matrix.toLin' K := by
    ext; rfl
  rw [h2, LinearMap.det_toLin']

end Network

/-- A fraction whose denominator is a product of pairwise coprime parts is a sum of fractions with these
denominators: the energy is a sum of parts at the primes, up to an integer that can be put into any of
them. -/
theorem prime_parts {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℤ) (hd : ∀ i ∈ S, d i ≠ 0)
    (hc : (S : Set ι).Pairwise fun i j => IsCoprime (d i) (d j)) (a : ℤ) :
    ∃ (k : ℤ) (c : ι → ℤ), (a : ℚ) / ∏ i ∈ S, (d i : ℚ) = k + ∑ i ∈ S, (c i : ℚ) / d i := by
  induction S using Finset.induction_on generalizing a with
  | empty => exact ⟨a, 0, by simp⟩
  | insert i S hi ih =>
    have hcop : IsCoprime (d i) (∏ j ∈ S, d j) := by
      refine IsCoprime.prod_right fun j hj => hc (by simp) (by simp [hj]) ?_
      rintro rfl; exact hi hj
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨k, c, hk⟩ := ih (fun j hj => hd j (by simp [hj]))
      (hc.mono (by intro j hj; simp at hj ⊢; exact Or.inr hj)) (a * u)
    refine ⟨k, Function.update c i (a * v), ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hs : ∑ j ∈ S, ((Function.update c i (a * v) j : ℤ) : ℚ) / d j = ∑ j ∈ S, (c j : ℚ) / d j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    rw [hs, Function.update_self]
    have h1 : (d i : ℚ) ≠ 0 := by exact_mod_cast hd i (by simp)
    have h2 : (∏ j ∈ S, (d j : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by exact_mod_cast hd j (by simp [hj])
    have h3 : (u : ℚ) * d i + v * ∏ j ∈ S, (d j : ℚ) = 1 := by exact_mod_cast huv
    have h4 : (k : ℚ) + (((a * v : ℤ) : ℚ) / d i + ∑ j ∈ S, (c j : ℚ) / d j)
        = ((a * v : ℤ) : ℚ) / d i + ((a * u : ℤ) : ℚ) / ∏ j ∈ S, (d j : ℚ) := by rw [hk]; ring
    rw [h4]
    push_cast
    field_simp
    linear_combination (-(a : ℚ)) * h3

/-! ### 2. What is kept, and the turn of the scale -/

section Turn

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma sum_mulVec (K : Matrix n n ℤ) (z : n → ℤ) :
    ∑ i, (K *ᵥ z) i = ∑ j, (∑ i, K i j) * z j := by
  simp only [mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm

/-- Closed network, periodic scale: the columns of `K` have the sum zero, and every move keeps the total
charge. -/
theorem total_kept {K : Matrix n n ℤ} (hK : ∀ j, ∑ i, K i j = 0) (t z : n → ℤ) :
    ∑ i, (t + K *ᵥ z) i = ∑ i, t i := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_mulVec, hK, zero_mul, Finset.sum_const_zero,
    add_zero]

/-- In such a network a potential exists only for the total charge zero. -/
theorem neutral_of_solution {K : Matrix n n ℝ} (hK : ∀ j, ∑ i, K i j = 0) {t f : n → ℝ}
    (h : K *ᵥ f = t) : ∑ i, t i = 0 := by
  rw [← h]; simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hK]

/-- Closed network, antiperiodic scale: the columns have even sums, and every move keeps the parity
of the total charge. -/
theorem parity_kept {K : Matrix n n ℤ} (hK : ∀ j, Even (∑ i, K i j)) (t z : n → ℤ) :
    Even (∑ i, (t + K *ᵥ z) i) ↔ Even (∑ i, t i) := by
  have : Even (∑ i, (K *ᵥ z) i) := by
    rw [sum_mulVec]; exact Finset.even_sum _ fun j _ => (hK j).mul_right _
  simp only [Pi.add_apply, Finset.sum_add_distrib, Int.even_add, this, iff_true]

/-- `2M` scales without a turn hold `M` scales of the even kind (`A + B`) and `M` scales of the odd kind
(`A - B`): the determinants multiply. -/
theorem double_cover_det (A B : Matrix n n ℤ) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  have h : fromBlocks 1 1 0 1 * fromBlocks A B B A * fromBlocks 1 (-1) 0 1
      = fromBlocks (A + B) 0 B (A - B) := by
    simp only [fromBlocks_multiply]
    congr 1 <;> simp <;> abel
  have h2 := congrArg Matrix.det h
  rwa [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_one, one_mul, one_mul, mul_one] at h2

/-- The response of the odd kind is the difference, that of the even kind the sum, of the two responses
at the lags `s` and `s + M` of the doubled scale; for positive responses it is smaller in size. -/
theorem odd_kind_of_cover {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) : |g - h| ≤ g + h := by
  rw [abs_le]; constructor <;> linarith

end Turn

/-- `c_M(μ)`, the trace of `M` steps along the scale at the place stiffness `μ`:
`c_0 = 2`, `c_1 = μ + 2`, `c_{M+2} = (μ + 2) c_{M+1} - c_M`. -/
def trace (μ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => μ + 2
  | M + 2 => (μ + 2) * trace μ (M + 1) - trace μ M

/-- At `μ = 0` the trace is `2` for every number of scales: the periodic factor `c - 2` is `0`, the
antiperiodic factor `c + 2` is `4`. -/
theorem trace_zero : ∀ M, trace 0 M = 2
  | 0 => rfl
  | 1 => rfl
  | M + 2 => by rw [trace, trace_zero (M + 1), trace_zero M]; norm_num

/-- The two factors differ by four. -/
theorem turn_factor_diff (μ : ℤ) (M : ℕ) : (trace μ M + 2) - (trace μ M - 2) = 4 := by ring

lemma trace_mul_aux (μ : ℤ) : ∀ N M, trace μ (N + M) * trace μ N = trace μ (2 * N + M) + trace μ M
  | 0, M => by simp [trace]; ring
  | 1, M => by
    rw [show 2 * 1 + M = M + 2 by ring, show 1 + M = M + 1 by ring, trace, trace]; ring
  | N + 2, M => by
    have h1 := trace_mul_aux μ (N + 1) (M + 1)
    have h2 := trace_mul_aux μ N (M + 2)
    rw [show N + 1 + (M + 1) = N + 2 + M by ring, show 2 * (N + 1) + (M + 1) = 2 * N + M + 3 by ring] at h1
    rw [show N + (M + 2) = N + 2 + M by ring, show 2 * N + (M + 2) = 2 * N + M + 2 by ring] at h2
    have h3 : trace μ (2 * (N + 2) + M) = (μ + 2) * trace μ (2 * N + M + 3) - trace μ (2 * N + M + 2) := by
      rw [show 2 * (N + 2) + M = (2 * N + M + 2) + 2 by ring, trace]
    have h4 : trace μ (M + 2) = (μ + 2) * trace μ (M + 1) - trace μ M := by rw [trace]
    have h5 : trace μ (N + 2) = (μ + 2) * trace μ (N + 1) - trace μ N := by rw [trace]
    rw [h5, h3]
    linear_combination (μ + 2) * h1 - h2 - h4

/-- The product of the periodic and the antiperiodic factor for `M` scales is the periodic factor for
`2M` scales. -/
theorem turn_factor_mul (μ : ℤ) (M : ℕ) :
    (trace μ M - 2) * (trace μ M + 2) = trace μ (2 * M) - 2 := by
  have := trace_mul_aux μ M 0
  simp only [add_zero] at this
  rw [show trace μ 0 = 2 from rfl] at this
  linear_combination this

/-- At one stiffness the periodic and the antiperiodic factor have no common prime but two. -/
theorem common_prime_two {μ : ℤ} {M p : ℕ} (hp : p.Prime) (h1 : (p : ℤ) ∣ trace μ M - 2)
    (h2 : (p : ℤ) ∣ trace μ M + 2) : p = 2 := by
  have h : (p : ℤ) ∣ 4 := by rw [← turn_factor_diff μ M]; exact dvd_sub h2 h1
  have h' : p ∣ 2 ^ 2 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h')

/-! ### 3. Sums over blocks of squares of enclosed counts -/

section Blocks

variable {β ι : Type*} [Fintype ι]

/-- The count (with the signs `a B i`, in the simplest case `0` or `1`) enclosed by the block `B`. -/
def count (a : β → ι → ℝ) (B : β) (t : ι → ℝ) : ℝ := ∑ i, a B i * t i

/-- The potential between two sites: the weights of the blocks that hold both. -/
def potential (S : Finset β) (w : β → ℝ) (a : β → ι → ℝ) (i j : ι) : ℝ := ∑ B ∈ S, w B * (a B i * a B j)

/-- The pairing of two configurations is the sum over the blocks of the products of the counts. -/
theorem block_energy (S : Finset β) (w : β → ℝ) (a : β → ι → ℝ) (t s : ι → ℝ) :
    ∑ i, ∑ j, t i * s j * potential S w a i j = ∑ B ∈ S, w B * (count a B t * count a B s) := by
  have h : ∀ B, w B * (count a B t * count a B s)
      = ∑ i, ∑ j, t i * s j * (w B * (a B i * a B j)) := fun B => by
    rw [count, count, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h, potential, Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The energy is a sum of squares and is not negative. -/
theorem block_energy_nonneg (S : Finset β) {w : β → ℝ} (hw : ∀ B ∈ S, 0 ≤ w B) (a : β → ι → ℝ)
    (t : ι → ℝ) : 0 ≤ ∑ i, ∑ j, t i * t j * potential S w a i j := by
  rw [block_energy]
  exact Finset.sum_nonneg fun B hB => mul_nonneg (hw B hB) (mul_self_nonneg _)

/-- Two charges: the energy together minus the energies alone is `2 q q' V`. -/
theorem two_charges (S : Finset β) (w : β → ℝ) (a : β → ι → ℝ) (i j : ι) (q q' : ℝ) :
    ∑ B ∈ S, w B * (a B i * q + a B j * q') ^ 2 - ∑ B ∈ S, w B * (a B i * q) ^ 2
      - ∑ B ∈ S, w B * (a B j * q') ^ 2 = 2 * q * q' * potential S w a i j := by
  simp only [potential, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun B _ => by ring

/-- If the blocks hold sites with the factors `0` or `1` and one block of positive weight holds both,
equal charges cost and opposite charges gain, for every choice of the weights of the scales. -/
theorem equal_cost_opposite_gain (S : Finset β) {w : β → ℝ} (hw : ∀ B ∈ S, 0 ≤ w B) {a : β → ι → ℝ}
    (ha : ∀ B i, 0 ≤ a B i) {i j : ι} (hB : ∃ B ∈ S, 0 < w B ∧ 0 < a B i ∧ 0 < a B j) {q q' : ℝ} :
    (0 < q * q' → 0 < 2 * q * q' * potential S w a i j) ∧
    (q * q' < 0 → 2 * q * q' * potential S w a i j < 0) := by
  have hV : 0 < potential S w a i j := by
    obtain ⟨B, hS, h1, h2, h3⟩ := hB
    exact Finset.sum_pos' (fun C hC => mul_nonneg (hw C hC) (mul_nonneg (ha _ _) (ha _ _)))
      ⟨B, hS, by positivity⟩
  constructor <;> intro h <;> nlinarith

/-- The potential between two sites is at most that of a site with itself. -/
theorem potential_le_own (S : Finset β) {w : β → ℝ} (hw : ∀ B ∈ S, 0 ≤ w B) {a : β → ι → ℝ}
    (ha : ∀ B i, a B i = 0 ∨ a B i = 1) (i j : ι) : potential S w a i j ≤ potential S w a i i := by
  refine Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_ (hw B hB)
  rcases ha B i with h | h <;> rcases ha B j with h' | h' <;> simp [h, h']

/-- *Bound order*: if the order on the boundary of a block is bound to the enclosed count, its energy is
a cost, and of all distributions `x` over the parts of the boundary with the total `N` the even one is
lowest. -/
theorem bound_order_costs {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    (∑ k, x k) ^ 2 / Fintype.card κ ≤ ∑ k, x k ^ 2 := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)

/-- *Coupled structure*: if a structure `h` of stiffness `κ` only answers to the count, the same count
gives a gain, least value `-N² / 2κ`. -/
theorem coupled_structure_gains {κ N : ℝ} (hκ : 0 < κ) (h : ℝ) :
    -(N ^ 2 / (2 * κ)) ≤ κ / 2 * h ^ 2 - N * h ∧
      κ / 2 * (N / κ) ^ 2 - N * (N / κ) = -(N ^ 2 / (2 * κ)) := by
  constructor
  · have : κ / 2 * h ^ 2 - N * h + N ^ 2 / (2 * κ) = κ / 2 * (h - N / κ) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg (half_pos hκ).le (sq_nonneg (h - N / κ))]
  · field_simp; ring

/-- A symmetric potential is a sum over blocks as soon as its diagonal and the energies of the opposite
pairs are: the step from the theorem of Kirchhoff to the sum over blocks. -/
theorem blocks_from_diagonal (S : Finset β) (w : β → ℝ) (a : β → ι → ℝ) (G : ι → ι → ℝ)
    (hs : ∀ i j, G i j = G j i) (hd : ∀ i, G i i = ∑ B ∈ S, w B * a B i ^ 2)
    (hp : ∀ i j, G i i + G j j - G i j - G j i = ∑ B ∈ S, w B * (a B i - a B j) ^ 2) (i j : ι) :
    G i j = potential S w a i j := by
  have h1 := hp i j
  rw [hd i, hd j, ← hs i j] at h1
  have h2 : ∑ B ∈ S, w B * (a B i - a B j) ^ 2
      = ∑ B ∈ S, w B * a B i ^ 2 + ∑ B ∈ S, w B * a B j ^ 2 - 2 * potential S w a i j := by
    simp only [potential, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun B _ => by ring
  linarith

/-- *The count through a surface*: what goes out through the links from a region `R` is the count in it,
whatever the region and the weights `c` of the links. -/
theorem count_through_surface [DecidableEq ι] (c : ι → ι → ℝ) (hc : ∀ i j, c i j = c j i) (f ρ : ι → ℝ)
    (h : ∀ i, ∑ j, c i j * (f i - f j) = ρ i) (R : Finset ι) :
    ∑ i ∈ R, ∑ j ∈ Rᶜ, c i j * (f i - f j) = ∑ i ∈ R, ρ i := by
  have h0 : ∑ i ∈ R, ∑ j ∈ R, c i j * (f i - f j) = 0 := by
    have h1 : ∑ i ∈ R, ∑ j ∈ R, c i j * (f i - f j) = ∑ i ∈ R, ∑ j ∈ R, c i j * (f j - f i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc]
    have h2 : ∑ i ∈ R, ∑ j ∈ R, c i j * (f j - f i) = -∑ i ∈ R, ∑ j ∈ R, c i j * (f i - f j) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h3 : ∑ i ∈ R, ρ i = ∑ i ∈ R, (∑ j ∈ R, c i j * (f i - f j) + ∑ j ∈ Rᶜ, c i j * (f i - f j)) :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_add_sum_compl, h]
  rw [h3, Finset.sum_add_distrib, h0, zero_add]

/-- Blocks that hold a whole group see only its number: for them the energy is `u N² / 2`, the same for
all arrangements, with `u` the sum of `w` over these blocks. -/
theorem group_in_large_blocks (S : Finset β) (w : β → ℝ) (a : β → ι → ℝ) (t : ι → ℝ)
    (h : ∀ B ∈ S, ∀ i, t i ≠ 0 → a B i = 1) :
    ∑ B ∈ S, w B / 2 * count a B t ^ 2 = (∑ B ∈ S, w B) * (∑ i, t i) ^ 2 / 2 := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun B hB => ?_
  have : count a B t = ∑ i, t i := Finset.sum_congr rfl fun i _ => by
    by_cases ht : t i = 0
    · simp [ht]
    · rw [h B hB i ht, one_mul]
  rw [this]; ring

end Blocks

/-! ### 4. Parity and the alternating structure -/

/-- In a block, a configuration of odd charges with the count `0`, `1` or `-1` has the least square of
the count among all configurations of odd charges. -/
theorem parity_minimal {ι : Type*} (B : Finset ι) {e t : ι → ℤ} (he : ∀ i, Odd (e i)) (ht : ∀ i, Odd (t i))
    (h : |∑ i ∈ B, e i| ≤ 1) : (∑ i ∈ B, e i) ^ 2 ≤ (∑ i ∈ B, t i) ^ 2 := by
  have hpar : Even (∑ i ∈ B, t i - ∑ i ∈ B, e i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.even_sum _ fun i _ => (ht i).sub_odd (he i)
  rw [sq_le_sq]
  by_contra hlt
  push Not at hlt
  have h0 : ∑ i ∈ B, t i = 0 := abs_eq_zero.mp (by have := abs_nonneg (∑ i ∈ B, t i); omega)
  rw [h0] at hpar hlt
  have h1 : |∑ i ∈ B, e i| = 1 := by simp at hlt; have := abs_pos.mpr hlt; omega
  rcases (abs_eq (by norm_num)).mp h1 with h2 | h2 <;> rw [h2] at hpar <;> revert hpar <;> decide

lemma alternating_line (a : ℤ) (l : ℕ) :
    ∑ k ∈ Finset.range l, ((a + k).negOnePow : ℤ) = if Even l then 0 else (a.negOnePow : ℤ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, Int.negOnePow_add]
    rcases Nat.even_or_odd l with h | h
    · have h' : ¬ Even (l + 1) := by simpa [Nat.even_add_one] using h
      have : ((l : ℤ)).negOnePow = 1 := Int.negOnePow_even _ (by exact_mod_cast h)
      simp [h, h', this]
    · have h' : Even (l + 1) := h.add_one
      have : ((l : ℤ)).negOnePow = -1 := Int.negOnePow_odd _ (by exact_mod_cast h)
      simp [h', Nat.not_even_iff_odd.mpr h, this]

/-- Alternating charges in a cubic block of side `l` at any place, in any dimension `d ≥ 1`: the square of
the count is `0` for even and `1` for odd `l`. -/
theorem alternating_box {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (l : ℕ) :
    (∑ k ∈ Fintype.piFinset fun _ : Fin d => Finset.range l, ∏ i, ((a i + k i).negOnePow : ℤ)) ^ 2
      = if Even l then 0 else 1 := by
  rw [← Finset.prod_univ_sum (fun _ => Finset.range l) (fun i k => ((a i + (k : ℤ)).negOnePow : ℤ))]
  simp only [alternating_line]
  by_cases h : Even l
  · simp only [h, ite_true]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    simp [hd.ne']
  · simp only [h, ite_false]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases Int.even_or_odd (a i) with h | h
    · simp [Int.negOnePow_even _ h]
    · simp [Int.negOnePow_odd _ h]

/-- For any family of blocks in which the configuration `e` of odd charges has the counts `0`, `1`, `-1`,
and for every choice of weights, no configuration of odd charges has a lower energy than `e`. -/
theorem alternating_lowest {ι β : Type*} (S : Finset β) (B : β → Finset ι) {w : β → ℝ}
    (hw : ∀ b ∈ S, 0 ≤ w b) {e t : ι → ℤ} (he : ∀ i, Odd (e i)) (ht : ∀ i, Odd (t i))
    (h : ∀ b ∈ S, |∑ i ∈ B b, e i| ≤ 1) :
    ∑ b ∈ S, w b * ((∑ i ∈ B b, e i : ℤ) : ℝ) ^ 2 ≤ ∑ b ∈ S, w b * ((∑ i ∈ B b, t i : ℤ) : ℝ) ^ 2 :=
  Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
    (by exact_mod_cast parity_minimal (B b) he ht (h b hb)) (hw b hb)

/-! ### 5. Readings by distance -/

/-- A ball holds two places only if its scale `R` is at least half their distance: at the distance `r`
only the scales above `r/2` act. -/
theorem scales_that_act {X : Type*} [PseudoMetricSpace X] {x y z : X} {R : ℝ}
    (hx : dist x z ≤ R) (hy : dist y z ≤ R) : dist x y / 2 ≤ R := by
  have := dist_triangle_right x y z; linarith

open MeasureTheory Set Filter Topology in
/-- *The inverse distance.* `π (4R + r)(2R - r)² / 12` is the volume of the centres of the balls of radius
`R` that hold two places at the distance `r`. Summed over the scales with the weight `1 / (π R⁵)` it gives
exactly `1 / r`. -/
theorem inverse_distance {r : ℝ} (hr : 0 < r) :
    ∫ R in Ioi (r / 2), (1 / (Real.pi * R ^ 5)) * (Real.pi * (4 * R + r) * (2 * R - r) ^ 2 / 12) = 1 / r := by
  have hd : ∀ R ∈ Ici (r / 2), HasDerivAt
      (fun R : ℝ => (-16 * R⁻¹ + 6 * r * (R⁻¹) ^ 2 - r ^ 3 / 4 * (R⁻¹) ^ 4) / 12)
      ((1 / (Real.pi * R ^ 5)) * (Real.pi * (4 * R + r) * (2 * R - r) ^ 2 / 12)) R := by
    intro R hR
    have hR0 : R ≠ 0 := (lt_of_lt_of_le (by positivity) (show r / 2 ≤ R from hR)).ne'
    have hi := hasDerivAt_inv hR0
    have h := (((hi.const_mul (-16)).add ((hi.pow 2).const_mul (6 * r))).sub
      ((hi.pow 4).const_mul (r ^ 3 / 4))).div_const 12
    refine h.congr_deriv ?_
    have := Real.pi_ne_zero
    norm_num
    field_simp
    ring
  have hlim : Tendsto (fun R : ℝ => (-16 * R⁻¹ + 6 * r * (R⁻¹) ^ 2 - r ^ 3 / 4 * (R⁻¹) ^ 4) / 12)
      atTop (𝓝 0) := by
    have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have := (((hi.const_mul (-16)).add ((hi.pow 2).const_mul (6 * r))).sub
      ((hi.pow 4).const_mul (r ^ 3 / 4))).div_const 12
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd ?_ hlim]
  · field_simp; ring
  · intro R hR
    have h2 : r / 2 < R := hR
    have : 0 < R := by linarith
    have := Real.pi_pos
    positivity

/-! ### 6. Prime by prime -/

/-- The number of scales `s = 1, …, S` at which two places with the difference `z` lie in one block
modulo `π ^ s` is the exponent of `π` in `z`, once `S` is large enough. -/
theorem scales_in_common {A : Type*} [CommRing A] [DecidableRel ((· ∣ ·) : A → A → Prop)] {q z : A}
    (hf : FiniteMultiplicity q z) {S : ℕ} (hS : multiplicity q z ≤ S) :
    #{s ∈ Finset.Icc 1 S | q ^ s ∣ z} = multiplicity q z := by
  have : {s ∈ Finset.Icc 1 S | q ^ s ∣ z} = Finset.Icc 1 (multiplicity q z) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, hf.pow_dvd_iff_le_multiplicity]
    omega
  rw [this]; simp

/-- *The layer.* Places are Gaussian integers. The logarithm of the squared distance (the norm of the
difference) is the sum over the Gaussian primes of the difference, each as often as it divides, of the
logarithm of its norm. -/
theorem layer_log {z : GaussianInt} (hz : z ≠ 0) :
    Real.log (z.norm.natAbs) =
      ((UniqueFactorizationMonoid.factors z).map fun q => Real.log (q.norm.natAbs)).sum := by
  have key : ∀ s : Multiset GaussianInt, (∀ q ∈ s, q ≠ 0) →
      Real.log ((s.prod).norm.natAbs) = (s.map fun q => Real.log (q.norm.natAbs)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons q s ih =>
      intro h
      have h1 : q ≠ 0 := h q (by simp)
      have h2 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => h 0 (by simp [h0]) rfl
      rw [Multiset.prod_cons, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.cast_mul, Real.log_mul,
        ih fun x hx => h x (by simp [hx]), Multiset.map_cons, Multiset.sum_cons]
      · exact_mod_cast Int.natAbs_ne_zero.mpr (GaussianInt.norm_pos.mpr h1).ne'
      · exact_mod_cast Int.natAbs_ne_zero.mpr (GaussianInt.norm_pos.mpr h2).ne'
  have hp := UniqueFactorizationMonoid.factors_prod hz
  rw [← key _ fun q hq => (UniqueFactorizationMonoid.prime_of_factor q hq).ne_zero]
  obtain ⟨u, hu⟩ := hp
  have hn : (u : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  conv_lhs => rw [← hu]
  rw [Zsqrtd.norm_mul, Int.natAbs_mul, hn, mul_one]

/-- *Zero as the sum of all places.* For two different places of the layer the ordinary potential
`-log |z|²` and the terms at the primes add to zero, for every pair of charges. -/
theorem all_places_zero {z : GaussianInt} (hz : z ≠ 0) (q q' : ℤ) :
    (q * q' : ℝ) * (-Real.log (z.norm.natAbs)) + (q * q' : ℝ) *
      ((UniqueFactorizationMonoid.factors z).map fun q => Real.log (q.norm.natAbs)).sum = 0 := by
  rw [layer_log hz]; ring

/-- *What neutrality does.* A constant added to the potential (another unit of length, another number of
scales) changes the pairing by the constant times the product of the totals; it drops out when one of the
two configurations is neutral. -/
theorem neutral_unit_free {ι : Type*} [Fintype ι] (V : ι → ι → ℝ) (c : ℝ) (t s : ι → ℝ) :
    ∑ i, ∑ j, t i * s j * (V i j + c) = ∑ i, ∑ j, t i * s j * V i j + c * ((∑ i, t i) * ∑ j, s j) := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end ArithmeticTensor.ChargeArithmetic
