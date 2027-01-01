import Mathlib

/-!
# The interaction of charge labels on (place, scale)

The points are all pairs (place, scale); the links join neighbouring places at one
scale and neighbouring scales at one place. An *order* `F` is a number on every link, its *boundary* the
label density at the points. No constant interaction of the charges is assumed.

* `turn_of_label`, `odd_order_no_label`, `even_order_lowest` — one turn of the scale leaves the label of a
  charge, an odd order has no label at its boundary, and the order of least energy is even.
* `residual_constant`, `drive_from_work` — the boundary law is kept, and follows from the work.
* `order_energy`, `closed_total_zero`, `even_mode_no_stiffness`,
  `stiffness_of_open_links` — energy of the order for a given boundary.
* `potential_nonneg`, `potential_pos`, `interaction_of_labels`, `equal_labels_repel` — the sign.
* `free_variable_attracts` — the same response with the other sign for a structure without a boundary law.
* `modes_decreasing`, `far_only_the_label`, `even_labels_sum`, `odd_labels_sum` — distance and scale labels.
* `capacity_bound` — what remains of `u N² / 2`.
* `spin_against_charge_iff` — the attraction through an odd structure against the derived repulsion.
-/

namespace ArithmeticTensor.ChargeAcrossScales

open Matrix Real

/-! ## What one turn of the scale does to the label of a charge -/

/-- One turn acts on the group of labels by an automorphism. If it leaves one label other than zero as it
is (the charge is a reading), it leaves all: of the two automorphisms `1` and `-1` only `1` remains. -/
theorem turn_of_label (τ : ℤ ≃+ ℤ) {n : ℤ} (hn : n ≠ 0) (h : τ n = n) : ∀ m, τ m = m := by
  have key : ∀ m : ℤ, τ m = m * τ 1 := fun m => by
    have := map_zsmul τ m 1
    simpa [smul_eq_mul] using this
  have h1 : τ 1 = 1 := by
    have h2 := key n
    rw [h] at h2
    have : n * (τ 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hn
    · linarith
  intro m; rw [key, h1, mul_one]

section Turn

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `T` one turn on the orders, `d` the boundary. An order that changes its sign after one turn has no
label density that one turn leaves as it is, except zero. -/
theorem odd_order_no_label (d : V →ₗ[ℝ] W) (T : V → V) {F : V} (hodd : T F = -F)
    (hread : d (T F) = d F) : d F = 0 := by
  rw [hodd, map_neg] at hread
  have h : (2 : ℝ) • d F = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hread]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- The energy is `‖F‖² / 2`, unchanged by a turn. For a label density that one turn leaves as it is, the
mean of `F` and of the turned `F` has the same boundary and less energy, unless `F` is even. That the order
of a charge returns after one turn is therefore not a premise. -/
theorem even_order_lowest (d : V →ₗ[ℝ] W) (T : V → V) (hT : ∀ F, ‖T F‖ = ‖F‖) {F : V}
    (hread : d (T F) = d F) :
    d ((1 / 2 : ℝ) • (F + T F)) = d F ∧
      ‖(1 / 2 : ℝ) • (F + T F)‖ ^ 2 = ‖F‖ ^ 2 - ‖F - T F‖ ^ 2 / 4 := by
  constructor
  · rw [map_smul, map_add, hread, ← two_smul ℝ (d F), smul_smul]; norm_num
  · have h := parallelogram_law_with_norm ℝ F (T F)
    rw [hT F] at h
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith

end Turn

/-! ## The order and its boundary -/

section Order

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The energy of an order with the weights `e` on the links. -/
noncomputable def orderEnergy (e F : κ → ℝ) : ℝ := ∑ l, F l ^ 2 / (2 * e l)

/-- `B` takes differences along the links, `Bᵀ` is the boundary. The free change of the order has no
boundary (`Bᵀ R = 0`), the sources change it by `-C`, and the density changes by minus the boundary of `C`:
the rate of `Bᵀ F - ρ` vanishes. -/
theorem residual_constant (B : Matrix κ ι ℝ) (F' R C : κ → ℝ) (ρ' : ι → ℝ) (hR : Bᵀ *ᵥ R = 0)
    (hF : F' = R - C) (hρ : ρ' = -(Bᵀ *ᵥ C)) : Bᵀ *ᵥ F' - ρ' = 0 := by
  rw [hF, hρ, mulVec_sub, hR]; simp

/-- The change `X` of the order by a source is fixed by the work: if the energy changes by
`-∑ (F / e) C` whatever the order, then `X = -C`. -/
theorem drive_from_work [DecidableEq κ] (e C X : κ → ℝ) (he : ∀ l, 0 < e l)
    (h : ∀ F : κ → ℝ, ∑ l, F l / e l * X l = -∑ l, F l / e l * C l) : X = -C := by
  funext l
  have h1 := h (Pi.single l (e l))
  simp only [Pi.single_apply, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, div_self (he l).ne', one_mul] at h1
  simpa using h1

/-- For every order `F` with the boundary `ρ`, and `φ` with `K φ = ρ`, `K = Bᵀ e B`: the energy is
`ρ φ / 2` plus squares. The least energy is `+ρ φ / 2`, taken by `F = e B φ` alone. -/
theorem order_energy (B : Matrix κ ι ℝ) (e : κ → ℝ) (he : ∀ l, 0 < e l) (F : κ → ℝ) (ρ φ : ι → ℝ)
    (hF : Bᵀ *ᵥ F = ρ) (hφ : Bᵀ *ᵥ (fun l => e l * (B *ᵥ φ) l) = ρ) :
    orderEnergy e F = ρ ⬝ᵥ φ / 2 + ∑ l, (F l - e l * (B *ᵥ φ) l) ^ 2 / (2 * e l) := by
  have hpair : ∀ X : κ → ℝ, (Bᵀ *ᵥ X) ⬝ᵥ φ = ∑ l, X l * (B *ᵥ φ) l := fun X => by
    rw [mulVec_transpose, ← dotProduct_mulVec]; rfl
  have h1 := hpair F
  have h2 := hpair fun l => e l * (B *ᵥ φ) l
  rw [hF] at h1; rw [hφ] at h2
  have h3 : ∀ l, F l ^ 2 / (2 * e l) = (F l - e l * (B *ᵥ φ) l) ^ 2 / (2 * e l)
      + F l * (B *ᵥ φ) l - e l * (B *ᵥ φ) l * (B *ᵥ φ) l / 2 := fun l => by
    have := (he l).ne'; field_simp; ring
  unfold orderEnergy
  simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [← h1, ← h2]; ring

/-- If no link leads away (`B` takes the constant to zero), an order has boundaries of total label zero
only. -/
theorem closed_total_zero (B : Matrix κ ι ℝ) (hB : B *ᵥ 1 = 0) (F : κ → ℝ) : ∑ i, (Bᵀ *ᵥ F) i = 0 := by
  have : (Bᵀ *ᵥ F) ⬝ᵥ (1 : ι → ℝ) = F ⬝ᵥ (B *ᵥ 1) := by rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [hB, dotProduct_zero] at this
  simpa [dotProduct] using this

/-- The structure of the boundary has no stiffness against the constant: there is no `k0`. -/
theorem even_mode_no_stiffness (B : Matrix κ ι ℝ) (hB : B *ᵥ 1 = 0) (e : κ → ℝ) :
    Bᵀ *ᵥ (fun l => e l * (B *ᵥ (1 : ι → ℝ)) l) = 0 := by
  have : (fun l => e l * (B *ᵥ (1 : ι → ℝ)) l) = 0 := by funext l; rw [hB]; simp
  rw [this, mulVec_zero]

/-- The matrix `K = Bᵀ e B` of the potentials. -/
def stiffness (B : Matrix κ ι ℝ) (e : κ → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => ∑ l, B l i * (e l * B l j)

theorem stiffness_mulVec (B : Matrix κ ι ℝ) (e : κ → ℝ) (φ : ι → ℝ) :
    stiffness B e *ᵥ φ = Bᵀ *ᵥ (fun l => e l * (B *ᵥ φ) l) := by
  funext i
  simp only [stiffness, mulVec, dotProduct, of_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- What the sign of the interaction uses holds for every open set of links: each link has two ends with
opposite signs, or one end if it leads away (`B l i * B l j ≤ 0`), and only the zero potential has no
differences along the links. -/
theorem stiffness_of_open_links (B : Matrix κ ι ℝ) (e : κ → ℝ) (he : ∀ l, 0 < e l)
    (hends : ∀ l i j, i ≠ j → B l i * B l j ≤ 0) (hopen : ∀ v : ι → ℝ, B *ᵥ v = 0 → v = 0) :
    (stiffness B e)ᵀ = stiffness B e ∧ (∀ i j, i ≠ j → stiffness B e i j ≤ 0) ∧
      ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ stiffness B e *ᵥ v := by
  refine ⟨?_, fun i j hij => ?_, fun v hv => ?_⟩
  · ext i j
    simp only [stiffness, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [stiffness, of_apply]
    refine Finset.sum_nonpos fun l _ => ?_
    have := mul_nonneg (he l).le (neg_nonneg.mpr (hends l i j hij)); nlinarith
  · have h : v ⬝ᵥ stiffness B e *ᵥ v = ∑ l, e l * (B *ᵥ v) l ^ 2 := by
      rw [stiffness_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    have h1 : B *ᵥ v ≠ 0 := fun h0 => hv (hopen v h0)
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h1
    exact Finset.sum_pos' (fun l _ => mul_nonneg (he l).le (sq_nonneg _))
      ⟨l, Finset.mem_univ l, mul_pos (he l) (by simp only [Pi.zero_apply] at hl; positivity)⟩

/-! ## The sign of the interaction -/

/-- `K` has no positive entry off the diagonal and is positive. A label density without negative part has a
potential without negative part, at every place and every scale. -/
theorem potential_nonneg (K : Matrix ι ι ℝ) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ K *ᵥ v) (φ ρ : ι → ℝ) (hφ : K *ᵥ φ = ρ) (hρ : ∀ i, 0 ≤ ρ i) :
    ∀ i, 0 ≤ φ i := by
  set m : ι → ℝ := fun i => max (-φ i) 0 with hm
  have hm0 : ∀ i, 0 ≤ m i := fun i => le_max_right _ _
  have h1 : 0 ≤ m ⬝ᵥ K *ᵥ φ := by
    rw [hφ]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hm0 i) (hρ i)
  have h2 : m ⬝ᵥ K *ᵥ φ ≤ -(m ⬝ᵥ K *ᵥ m) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hj : 0 ≤ φ j + m j := by
      have := le_max_left (-φ j) 0; simp only [hm]; linarith
    rcases eq_or_ne i j with rfl | hij
    · have : m i * (φ i + m i) = 0 := by
        rcases le_total (φ i) 0 with h | h
        · simp [hm, max_eq_left (neg_nonneg.mpr h)]
        · simp [hm, max_eq_right (neg_nonpos.mpr h)]
      have : m i * (K i i * φ i) + m i * (K i i * m i) = 0 := by linear_combination K i i * this
      linarith
    · have := mul_nonneg (mul_nonneg (hm0 i) hj) (neg_nonneg.mpr (hoff i j hij))
      nlinarith
  have h3 : m = 0 := by
    by_contra h
    linarith [hpos m h]
  intro i
  have h4 := congrFun h3 i
  have := le_max_left (-φ i) 0
  simp only [hm, Pi.zero_apply] at h4
  linarith

/-- It is positive wherever the density is, and at every point joined to a point where it is positive; so,
on a connected set of places and scales, everywhere. -/
theorem potential_pos (K : Matrix ι ι ℝ) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ K *ᵥ v) (φ ρ : ι → ℝ) (hφ : K *ᵥ φ = ρ) (hρ : ∀ i, 0 ≤ ρ i)
    {a b : ι} (ha : 0 < ρ a) (hab : Relation.ReflTransGen (fun i j => K j i < 0) a b) : 0 < φ b := by
  classical
  have hn := potential_nonneg K hoff hpos φ ρ hφ hρ
  have row : ∀ i, K i i * φ i + ∑ j ∈ Finset.univ.erase i, K i j * φ j = ρ i := fun i => by
    rw [Finset.add_sum_erase _ (fun j => K i j * φ j) (Finset.mem_univ i), ← hφ]; rfl
  have hle : ∀ i, ∀ j ∈ Finset.univ.erase i, K i j * φ j ≤ 0 := fun i j hj =>
    mul_nonpos_of_nonpos_of_nonneg (hoff i j (Finset.ne_of_mem_erase hj).symm) (hn j)
  have hzero : ∀ i, φ i = 0 → ρ i = 0 ∧ ∀ j, K i j < 0 → φ j = 0 := fun i hi => by
    have h1 := row i
    rw [hi, mul_zero, zero_add] at h1
    have h2 := Finset.sum_nonpos (hle i)
    have h3 : ρ i = 0 := le_antisymm (by linarith) (hρ i)
    refine ⟨h3, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hi
    · have h4 := (Finset.sum_eq_zero_iff_of_nonpos (hle i)).mp (by linarith) j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      exact (mul_eq_zero.mp h4).resolve_left hj.ne
  induction hab with
  | refl =>
    refine lt_of_le_of_ne (hn a) fun h => ?_
    have := (hzero a h.symm).1; linarith
  | tail _ hbc ih =>
    refine lt_of_le_of_ne (hn _) fun h => ?_
    have := (hzero _ h.symm).2 _ hbc; linarith

/-- Two label densities `n1 ρ1`, `n2 ρ2` with the potentials `n1 φ1`, `n2 φ2`: the energy together is the
sum of the separate ones plus `n1 n2 ρ1 φ2`. -/
theorem interaction_of_labels (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (φ1 φ2 ρ1 ρ2 : ι → ℝ) (h1 : K *ᵥ φ1 = ρ1)
    (h2 : K *ᵥ φ2 = ρ2) (n1 n2 : ℝ) :
    (n1 • ρ1 + n2 • ρ2) ⬝ᵥ (n1 • φ1 + n2 • φ2) / 2 =
      (n1 • ρ1) ⬝ᵥ (n1 • φ1) / 2 + (n2 • ρ2) ⬝ᵥ (n2 • φ2) / 2 + n1 * n2 * (ρ1 ⬝ᵥ φ2) := by
  have hsym : ρ2 ⬝ᵥ φ1 = ρ1 ⬝ᵥ φ2 := by
    rw [← h1, ← h2, dotProduct_comm (K *ᵥ φ2), dotProduct_mulVec, ← mulVec_transpose, hK]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  ring

/-- Densities without negative part: labels of one sign raise the energy when present together, labels of
opposite sign lower it. -/
theorem equal_labels_repel (K : Matrix ι ι ℝ) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ K *ᵥ v) (φ2 ρ1 ρ2 : ι → ℝ) (h2 : K *ᵥ φ2 = ρ2)
    (hρ1 : ∀ i, 0 ≤ ρ1 i) (hρ2 : ∀ i, 0 ≤ ρ2 i) {a b : ι} (ha : 0 < ρ2 a) (hb : 0 < ρ1 b)
    (hab : Relation.ReflTransGen (fun i j => K j i < 0) a b) (n1 n2 : ℝ) :
    (0 < n1 * n2 → 0 < n1 * n2 * (ρ1 ⬝ᵥ φ2)) ∧ (n1 * n2 < 0 → n1 * n2 * (ρ1 ⬝ᵥ φ2) < 0) := by
  have hn := potential_nonneg K hoff hpos φ2 ρ2 h2 hρ2
  have hp : 0 < ρ1 ⬝ᵥ φ2 := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hρ1 i) (hn i)) ⟨b, Finset.mem_univ b, ?_⟩
    exact mul_pos hb (potential_pos K hoff hpos φ2 ρ2 h2 hρ2 ha hab)
  exact ⟨fun h => mul_pos h hp, fun h => mul_neg_of_neg_of_pos h hp⟩

/-- A structure `x` with the same stiffness that is free, and to which the densities couple linearly, takes
the least energy `-ρ φ / 2`: the opposite sign. -/
theorem free_variable_attracts (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (hpos : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ K *ᵥ v)
    (φ ρ : ι → ℝ) (hφ : K *ᵥ φ = ρ) (x : ι → ℝ) :
    -(ρ ⬝ᵥ φ / 2) ≤ x ⬝ᵥ K *ᵥ x / 2 + ρ ⬝ᵥ x ∧
      (-φ) ⬝ᵥ K *ᵥ (-φ) / 2 + ρ ⬝ᵥ (-φ) = -(ρ ⬝ᵥ φ / 2) := by
  have hs : φ ⬝ᵥ K *ᵥ x = ρ ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, hK, hφ]
  constructor
  · have h := hpos (x + φ)
    rw [mulVec_add, hφ, add_dotProduct, dotProduct_add, dotProduct_add, hs, dotProduct_comm x ρ,
      dotProduct_comm φ ρ] at h
    linarith
  · rw [mulVec_neg, hφ, neg_dotProduct_neg, dotProduct_neg, dotProduct_comm φ ρ]; ring

/-- What remains of a constant repulsion: `s` a distribution of total one on the region with the constant
potential `u` there. Every distribution `ρ` on the region with the total `N` has at least the energy
`u N² / 2`. -/
theorem capacity_bound (G : Matrix ι ι ℝ) (hG : Gᵀ = G) (hpos : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ G *ᵥ v)
    (s ρ : ι → ℝ) {u N : ℝ} (hs1 : ∑ i, s i = 1) (hsu : ∀ i, s i ≠ 0 ∨ ρ i ≠ 0 → (G *ᵥ s) i = u)
    (hN : ∑ i, ρ i = N) : u * N ^ 2 / 2 ≤ ρ ⬝ᵥ G *ᵥ ρ / 2 := by
  have h1 : ∀ v : ι → ℝ, (∀ i, v i ≠ 0 → s i ≠ 0 ∨ ρ i ≠ 0) → v ⬝ᵥ G *ᵥ s = u * ∑ i, v i := fun v hv => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (v i) 0 with h | h
    · simp [h]
    · rw [hsu i (hv i h)]; ring
  have hss := h1 s fun i h => Or.inl h
  have hρs := h1 ρ fun i h => Or.inr h
  rw [hs1] at hss; rw [hN] at hρs
  have hsρ : s ⬝ᵥ G *ᵥ ρ = u * N := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm, hρs]
  have h := hpos (ρ - N • s)
  rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, hss, hρs, hsρ] at h
  simp only [smul_eq_mul] at h
  nlinarith

end Order

/-! ## Distance and scale labels, in the three directions of space -/

section Distance

variable {P : Type*} (s : Finset P) (w μ : P → ℝ)

/-- `w p ≥ 0` the weight of the scale mode `p`, `μ p ≥ 0` the root of its stiffness. The interaction
`∑ w e^{-μ r} / r` of equal labels falls with the distance, at every distance. -/
theorem modes_decreasing (hw : ∀ p ∈ s, 0 ≤ w p) (hμ : ∀ p ∈ s, 0 ≤ μ p) {o : P} (ho : o ∈ s)
    (hwo : 0 < w o) {r r' : ℝ} (hr : 0 < r) (h : r < r') :
    (∑ p ∈ s, w p * exp (-(μ p * r'))) / r' < (∑ p ∈ s, w p * exp (-(μ p * r))) / r := by
  have h1 : ∑ p ∈ s, w p * exp (-(μ p * r')) ≤ ∑ p ∈ s, w p * exp (-(μ p * r)) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw p hp)
    have := mul_le_mul_of_nonneg_left h.le (hμ p hp); linarith
  have h2 : 0 < ∑ p ∈ s, w p * exp (-(μ p * r)) :=
    Finset.sum_pos' (fun p hp => mul_nonneg (hw p hp) (exp_pos _).le) ⟨o, ho, mul_pos hwo (exp_pos _)⟩
  calc _ ≤ (∑ p ∈ s, w p * exp (-(μ p * r))) / r' := by gcongr; exact (hr.trans h).le
    _ < _ := div_lt_div_of_pos_left h2 hr h

/-- Far away only the mode `o` without stiffness is left: `r` times the interaction differs from its weight
by at most `e^{-ν r}` times the other weights, `ν` the least root of the other stiffnesses. -/
theorem far_only_the_label [DecidableEq P] (hw : ∀ p ∈ s, 0 ≤ w p) {o : P} (ho : o ∈ s) (hμo : μ o = 0)
    {ν r : ℝ} (hν : ∀ p ∈ s.erase o, ν ≤ μ p) (hr : 0 < r) :
    0 ≤ ∑ p ∈ s, w p * exp (-(μ p * r)) - w o ∧
      ∑ p ∈ s, w p * exp (-(μ p * r)) - w o ≤ exp (-(ν * r)) * ∑ p ∈ s.erase o, w p := by
  have h0 : ∑ p ∈ s, w p * exp (-(μ p * r)) - w o = ∑ p ∈ s.erase o, w p * exp (-(μ p * r)) := by
    rw [← Finset.add_sum_erase s _ ho, hμo]; simp
  have hw' : ∀ p ∈ s.erase o, 0 ≤ w p := fun p hp => hw p (Finset.mem_of_mem_erase hp)
  rw [h0]
  refine ⟨Finset.sum_nonneg fun p hp => mul_nonneg (hw' p hp) (exp_pos _).le, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hw' p hp)
  have := mul_le_mul_of_nonneg_right (hν p hp) hr.le; linarith

/-- The even labels of a closed scale direction, all with one weight: `1 + 2 ∑ e^{-2nx} = coth x`. -/
theorem even_labels_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 2 * exp (-(2 * x)) ^ (n + 1)) (cosh x / sinh x - 1) := by
  have hq : exp (-(2 * x)) < 1 := by rw [exp_lt_one_iff]; linarith
  have h := ((hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left (2 * exp (-(2 * x))))
  have hs := (sinh_pos_iff.mpr hx).ne'
  have e : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
  have hxx : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have hne : 1 - exp (-(2 * x)) ≠ 0 := by linarith
  convert h using 1
  · funext n; rw [pow_succ]; ring
  · rw [← div_eq_mul_inv, div_sub_one hs, cosh_sub_sinh, div_eq_div_iff hs hne, sinh_eq, e]
    linear_combination (-(exp (-x))) * hxx

/-- The odd labels: `2 ∑ e^{-(2n+1)x} = 1 / sinh x`. -/
theorem odd_labels_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 2 * exp (-x) * exp (-(2 * x)) ^ n) (1 / sinh x) := by
  have hq : exp (-(2 * x)) < 1 := by rw [exp_lt_one_iff]; linarith
  have h := ((hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left (2 * exp (-x)))
  have hs := (sinh_pos_iff.mpr hx).ne'
  have e : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
  have hxx : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have hne : 1 - exp (-(2 * x)) ≠ 0 := by linarith
  convert h using 1
  rw [← div_eq_mul_inv, div_eq_div_iff hs hne, sinh_eq, e]
  linear_combination -hxx

/-- An attraction `a / (r sinh x)` through an odd structure against the repulsion `b coth x / r` of the
charge order on the same closed scale direction (`x = π r / L`, both at one scale): it prevails only for
`a > b`, inside `cosh x < a / b`. -/
theorem spin_against_charge_iff {a b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    b * (cosh x / sinh x) < a / sinh x ↔ cosh x < a / b := by
  have hs := sinh_pos_iff.mpr hx
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hs, lt_div_iff₀ hb, mul_comm]

theorem spin_never_prevails {a b x : ℝ} (hb : 0 < b) (hx : 0 < x) (hab : a ≤ b) :
    a / sinh x < b * (cosh x / sinh x) := by
  have hs := sinh_pos_iff.mpr hx
  have h1 : 1 < cosh x := one_lt_cosh.mpr hx.ne'
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (by nlinarith) hs

/-- Weights of either sign: what remains far away is the part of the mode without stiffness, up to a bound that
falls with the distance. -/
theorem far_only_the_constant {P : Type*} [DecidableEq P] (s : Finset P) (w μ : P → ℝ) {o : P} (ho : o ∈ s)
    (hμo : μ o = 0) {ν r : ℝ} (hν : ∀ p ∈ s, p ≠ o → ν ≤ μ p) (hr : 0 ≤ r) :
    |∑ p ∈ s, w p * exp (-(μ p * r)) - w o| ≤ (∑ p ∈ s.erase o, |w p|) * exp (-(ν * r)) := by
  rw [← Finset.add_sum_erase s _ ho, hμo]
  simp only [zero_mul, neg_zero, exp_zero, mul_one, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
  have := hν p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  nlinarith [mul_le_mul_of_nonneg_right this hr]

end Distance

end ArithmeticTensor.ChargeAcrossScales
