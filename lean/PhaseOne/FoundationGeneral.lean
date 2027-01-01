import Mathlib

/-!
# General statements at the level of the foundation

Statements of the four papers of phase one: one
general definition or proposition for each row, before any realization.

Actions and composition (I.1, I.3):
* `pcomp`, `pcomp_assoc`, `pcomp_isSome_iff` — partially defined actions compose associatively; the composite
  is defined exactly where the first is defined and the second is defined on its value.
* `actions_need_not_commute`, `operation_need_not_be_associative` — two examples.
* `local_actions_commute` — actions on different members of a family commute.
* `mean_not_associative`, `wagg_assoc` — the mean of two is not an associative aggregation; the aggregation
  that carries its weights is.

Structured zero (I.4):
* `zero_set_invariant` — a joint change of the argument and of the readout rule keeps the zero set when the
  rules are intertwined by a map that vanishes only at zero.
* `reading_stays_zero_iff` — along a differentiable path the reading stays zero exactly when it starts at
  zero and its rate vanishes throughout.

Common solution set (I.5):
* `common_solutions_preserved` — a map preserving each relation in both directions preserves the common
  solution set in both directions.
* `existence_without_closure` — existence does not give closure.

Composable evolution (I.8):
* `propagator_of_frames`, `propagator_of_frames_id` — a family of invertible frames gives a composable
  evolution; `propagator_inverse`, `propagator_factor` — conversely a composable evolution is invertible and
  factors through one reference parameter; `constraint_transported`; `non_composable_example`;
  `composable_without_generator`; `generator_independent_of_start`.

Indexed families (I.9):
* `index_fibre_exchange`, `index_fibre_commute` — transformations of the index and of the values.
* `conserved_by_sum_not_by_parts` — a quantity conserved by a sum of two interactions and by neither.

Finite-resolution agreement (I.21):
* `Agree`, `agree_zero_iff`, `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_observed`,
  `agree_of_observed`, `agree_says_nothing_outside`.
-/

namespace PhaseOne

/-! ### Actions and composition -/

/-- Composition of partially defined actions (`none` = not defined). -/
def pcomp {α : Type*} (g f : α → Option α) : α → Option α := fun x => (f x).bind g

theorem pcomp_assoc {α : Type*} (h g f : α → Option α) : pcomp h (pcomp g f) = pcomp (pcomp h g) f := by
  funext x
  simp only [pcomp, Option.bind_assoc]
  rfl

theorem pcomp_isSome_iff {α : Type*} (g f : α → Option α) (x : α) :
    (pcomp g f x).isSome ↔ ∃ y, f x = some y ∧ (g y).isSome := by
  unfold pcomp
  cases h : f x with
  | none => simp
  | some y => simp

/-- Typed composition: an action with objects of type `α` and outputs of type `β`, followed by one with
objects of type `β` and outputs of type `γ` (the theory's typing: object type and output type may differ). -/
def tcomp {α β γ : Type*} (g : β → Option γ) (f : α → Option β) : α → Option γ := fun x => (f x).bind g

theorem tcomp_assoc {α β γ δ : Type*} (h : γ → Option δ) (g : β → Option γ) (f : α → Option β) :
    tcomp h (tcomp g f) = tcomp (tcomp h g) f := by
  funext x
  simp only [tcomp, Option.bind_assoc]
  rfl

theorem tcomp_isSome_iff {α β γ : Type*} (g : β → Option γ) (f : α → Option β) (x : α) :
    (tcomp g f x).isSome ↔ ∃ y, f x = some y ∧ (g y).isSome := by
  unfold tcomp
  cases h : f x with
  | none => simp
  | some y => simp

/-- Coexisting actions need not commute. -/
theorem actions_need_not_commute :
    (fun x : ℕ => 2 * x) ∘ (fun x : ℕ => x + 1) ≠ (fun x : ℕ => x + 1) ∘ (fun x : ℕ => 2 * x) := by
  intro h
  have := congrFun h 0
  simp at this

/-- On the integers the maps `g ↦ a - g` and `g ↦ b - g` do not commute for `a ≠ b`. -/
theorem subtraction_maps_not_commute (a b : ℤ) (h : a ≠ b) :
    (fun g : ℤ => a - g) ∘ (fun g : ℤ => b - g) ≠ (fun g : ℤ => b - g) ∘ (fun g : ℤ => a - g) := by
  intro e
  have h0 := congrFun e 0
  simp only [Function.comp_apply] at h0
  exact h (by omega)

/-- A general action `Φ(A, G)` need not be an associative operation (subtraction on the integers), while
composition of the induced maps is always associative (`pcomp_assoc`, `Function.comp_assoc`). -/
theorem operation_need_not_be_associative : ((5 : ℤ) - 3) - 1 ≠ 5 - (3 - 1) := by norm_num

theorem local_actions_commute {ι α : Type*} [DecidableEq ι] (G : ι → α) (i j : ι) (hij : i ≠ j)
    (f g : α → α) :
    Function.update (Function.update G i (f (G i))) j (g (G j))
      = Function.update (Function.update G j (g (G j))) i (f (G i)) :=
  Function.update_comm hij _ _ _

/-- A local action: the member `i` is changed by a map of that member alone. -/
def localAct {ι α : Type*} [DecidableEq ι] (i : ι) (f : α → α) (G : ι → α) : ι → α :=
  Function.update G i (f (G i))

theorem localAct_comm {ι α : Type*} [DecidableEq ι] (G : ι → α) (i j : ι) (hij : i ≠ j) (f g : α → α) :
    localAct j g (localAct i f G) = localAct i f (localAct j g G) := by
  unfold localAct
  rw [Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_comm hij]

/-- A cross-scale map `c` under which an action on the finer level corresponds to one on the coarser level
(`c ∘ T₁ = T₂ ∘ c`): the action descends, objects with the same image keep the same image. -/
theorem cross_scale_descends {G₁ G₂ : Type*} (c : G₁ → G₂) (T₁ : G₁ → G₁) (T₂ : G₂ → G₂)
    (h : ∀ g, c (T₁ g) = T₂ (c g)) (g g' : G₁) (hg : c g = c g') : c (T₁ g) = c (T₁ g') := by
  rw [h, h, hg]

theorem mean_not_associative : (((0 : ℚ) + 0) / 2 + 4) / 2 ≠ (0 + (0 + 4) / 2) / 2 := by norm_num

/-- Aggregation that carries its weight: `(w₁, x₁) ⊕ (w₂, x₂) = (w₁ + w₂, (w₁ x₁ + w₂ x₂)/(w₁ + w₂))`. -/
def wagg (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 + q.1, (p.1 * p.2 + q.1 * q.2) / (p.1 + q.1))

theorem wagg_assoc (p q r : ℚ × ℚ) (hp : 0 < p.1) (hq : 0 < q.1) (hr : 0 < r.1) :
    wagg (wagg p q) r = wagg p (wagg q r) := by
  have h1 : p.1 + q.1 ≠ 0 := by positivity
  have h2 : q.1 + r.1 ≠ 0 := by positivity
  have h3 : p.1 + q.1 + r.1 ≠ 0 := by positivity
  have h4 : p.1 + (q.1 + r.1) ≠ 0 := by positivity
  simp only [wagg, Prod.mk.injEq]
  constructor
  · ring
  · field_simp
    ring

theorem wagg_comm (p q : ℚ × ℚ) : wagg p q = wagg q p := by
  simp only [wagg, Prod.mk.injEq]
  constructor
  · ring
  · rw [add_comm p.1 q.1, add_comm (p.1 * p.2)]

/-! ### Structured zero -/

/-- If the changed readout rule `P'` composed with the change `φ` of the argument is the old rule followed by
a map `ψ` that vanishes only at zero, the zero set is kept. -/
theorem zero_set_invariant {Z Z' R R' : Type*} [Zero R] [Zero R'] (P : Z → R) (P' : Z' → R') (φ : Z → Z')
    (ψ : R → R') (h : ∀ z, P' (φ z) = ψ (P z)) (hψ : ∀ r, ψ r = 0 ↔ r = 0) (z : Z) :
    P' (φ z) = 0 ↔ P z = 0 := by
  rw [h, hψ]

/-- Along a differentiable path the reading stays zero exactly when it is zero at the start and its rate
vanishes at every parameter. -/
theorem reading_stays_zero_iff (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    (∀ t, f t = 0) ↔ (f 0 = 0 ∧ ∀ t, deriv f t = 0) := by
  constructor
  · intro h
    refine ⟨h 0, fun t => ?_⟩
    have : f = fun _ => (0 : ℝ) := funext h
    rw [this]
    simp
  · rintro ⟨h0, hd⟩ t
    have := is_const_of_deriv_eq_zero hf hd t 0
    rw [this, h0]

/-! ### Common solution set -/

theorem common_solutions_preserved {ι G : Type*} (R : ι → G → Prop) (σ : G → G)
    (h : ∀ i g, R i g ↔ R i (σ g)) (g : G) : (∀ i, R i g) ↔ ∀ i, R i (σ g) :=
  forall_congr' (fun i => h i g)

/-- Existence without closure: the solution set `{1}` is not empty and is not kept by the successor. -/
theorem existence_without_closure :
    (∃ x : ℕ, x = 1) ∧ ¬ (∀ x : ℕ, x = 1 → x + 1 = 1) := by
  refine ⟨⟨1, rfl⟩, fun h => ?_⟩
  have := h 1 rfl
  norm_num at this

/-! ### Composable evolution -/

/-- The evolution from parameter `a` to parameter `b` made from a family of invertible frames. -/
def propagatorOfFrames {P α : Type*} (V : P → Equiv.Perm α) (b a : P) : α → α :=
  fun x => V b ((V a).symm x)

theorem propagator_of_frames {P α : Type*} (V : P → Equiv.Perm α) (a b c : P) (x : α) :
    propagatorOfFrames V c b (propagatorOfFrames V b a x) = propagatorOfFrames V c a x := by
  simp [propagatorOfFrames]

theorem propagator_of_frames_id {P α : Type*} (V : P → Equiv.Perm α) (a : P) (x : α) :
    propagatorOfFrames V a a x = x := by
  simp [propagatorOfFrames]

/-- A composable evolution with identities is invertible: going back undoes going forth. -/
theorem propagator_inverse {P α : Type*} (U : P → P → α → α) (hid : ∀ a x, U a a x = x)
    (hc : ∀ a b c x, U c b (U b a x) = U c a x) (a b : P) (x : α) : U a b (U b a x) = x := by
  rw [hc, hid]

/-- A composable evolution factors through any reference parameter `o`. -/
theorem propagator_factor {P α : Type*} (U : P → P → α → α)
    (hc : ∀ a b c x, U c b (U b a x) = U c a x) (o a b : P) (x : α) : U b a x = U b o (U o a x) :=
  (hc a o b x).symm

/-- An ordered evolution (defined for `a ≤ b` only) can be composable without being invertible: the
projection `(x, y) ↦ (x, 0)` for `a < b` and the identity for `a = b`. -/
def projEvolution (b a : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := if a = b then v else (v.1, 0)

theorem ordered_evolution_composes (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (v : ℤ × ℤ) :
    projEvolution c b (projEvolution b a v) = projEvolution c a v := by
  unfold projEvolution
  by_cases h1 : a = b
  · by_cases h2 : b = c
    · simp [h1, h2]
    · have : ¬ b = c := h2
      simp [h1, this]
  · by_cases h2 : b = c
    · have h3 : ¬ a = c := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ a = c := by omega
      simp [h1, h2, h3]

theorem ordered_evolution_not_injective :
    projEvolution 1 0 (0, 1) = projEvolution 1 0 (0, 2) ∧ ((0, 1) : ℤ × ℤ) ≠ (0, 2) := by
  constructor
  · simp [projEvolution]
  · decide

/-- A constraint carried by each step is carried by composites: constraints are a separate datum. -/
theorem constraint_transported {P α : Type*} (U : P → P → α → α) (C : P → α → Prop)
    (h : ∀ a b x, C a x → C b (U b a x)) (a b c : P) (x : α) (hx : C a x) : C c (U c b (U b a x)) :=
  h b c _ (h a b x hx)

/-- A family depending on the two parameters that is not composable: `U_{b,a} x = (1 + (b − a)²) x`. -/
theorem non_composable_example :
    (1 + ((2 : ℚ) - 1) ^ 2) * ((1 + ((1 : ℚ) - 0) ^ 2) * 1) ≠ (1 + ((2 : ℚ) - 0) ^ 2) * 1 := by norm_num

/-- `U_{b,a} x = (f b / f a) x` is composable for every `f` without zeros; nothing is assumed about
differentiability of `f` (so composability does not supply a generator). -/
theorem composable_ratio (f : ℝ → ℝ) (hf : ∀ t, f t ≠ 0) (a b c x : ℝ) :
    f c / f b * (f b / f a * x) = f c / f a * x := by
  have := hf a
  have := hf b
  field_simp

/-- With `U_{b,a} = V_b V_a⁻¹`, the generator `(∂_b U_{b,a}) U_{b,a}⁻¹` is `(∂_b V_b) V_b⁻¹`, independent of the
starting parameter `a` (derivatives as symbols). -/
theorem generator_independent_of_start {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (Va Vai Vbi dVb : Matrix n n R) (ha : Vai * Va = 1) :
    (dVb * Vai) * (Va * Vbi) = dVb * Vbi := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vai, ha, Matrix.one_mul]

/-! ### Indexed families -/

/-- The action of a bijection of the index on a family. -/
def actIndex {X α : Type*} (τ : Equiv.Perm X) (G : X → α) : X → α := fun x => G (τ.symm x)

/-- The action of a family of maps of the values. -/
def actFibre {X α : Type*} (g : X → α → α) (G : X → α) : X → α := fun x => g x (G x)

/-- A change of the values, then a change of the index, is the change of the index followed by the transported
change of the values. -/
theorem index_fibre_exchange {X α : Type*} (τ : Equiv.Perm X) (g : X → α → α) (G : X → α) :
    actIndex τ (actFibre g G) = actFibre (fun x => g (τ.symm x)) (actIndex τ G) := rfl

/-- The two commute when the change of the values is the same along the orbits of the change of index. -/
theorem index_fibre_commute {X α : Type*} (τ : Equiv.Perm X) (g : X → α → α) (hg : ∀ x, g (τ.symm x) = g x)
    (G : X → α) : actIndex τ (actFibre g G) = actFibre g (actIndex τ G) := by
  funext x
  simp [actIndex, actFibre, hg]

/-- In general they do not commute. -/
theorem index_fibre_need_not_commute :
    actIndex (Equiv.swap (0 : Fin 2) 1) (actFibre (fun x v => if x = 0 then v + 1 else v) (fun _ => (0 : ℤ)))
      ≠ actFibre (fun x v => if x = 0 then v + 1 else v) (actIndex (Equiv.swap (0 : Fin 2) 1) (fun _ => (0 : ℤ))) := by
  intro h
  have := congrFun h 0
  simp [actIndex, actFibre] at this

/-- A quantity conserved by the sum of two interactions and by neither of them, the sum not being zero:
`Q(v) = v₁ + v₂`, `H₁ v = (v₂, 0)`, `H₂ v = (0, −v₂)`. -/
theorem conserved_by_sum_not_by_parts :
    (∀ v : ℤ × ℤ, (v.2 + 0) + (0 + -v.2) = 0) ∧ ((1 : ℤ) + 0 ≠ 0) ∧ ((0 : ℤ) + -1 ≠ 0)
      ∧ (((1 : ℤ) + 0, (0 : ℤ) + -1) ≠ (0, 0)) := by
  refine ⟨fun v => by ring, by norm_num, by norm_num, by decide⟩

/-! ### Finite-resolution agreement -/

/-- Two readings agree to the tolerance `ε` on the domain of observation `D`, across the map `F`. -/
def Agree {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂) (D : Set Z₁)
    (ε : ℝ) : Prop := ∀ z ∈ D, dist (O₁ z) (O₂ (F z)) ≤ ε

theorem agree_zero_iff {Z₁ Z₂ M : Type*} [MetricSpace M] (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂)
    (D : Set Z₁) : Agree O₁ O₂ F D 0 ↔ ∀ z ∈ D, O₁ z = O₂ (F z) := by
  unfold Agree
  constructor
  · intro h z hz
    exact dist_le_zero.mp (h z hz)
  · intro h z hz
    rw [h z hz, dist_self]

/-- Tolerances add under composition of the maps. -/
theorem agree_comp {Z₁ Z₂ Z₃ M : Type*} [PseudoMetricSpace M] (O₁ : Z₁ → M) (O₂ : Z₂ → M) (O₃ : Z₃ → M)
    (F : Z₁ → Z₂) (F' : Z₂ → Z₃) (D : Set Z₁) (ε₁ ε₂ : ℝ) (h₁ : Agree O₁ O₂ F D ε₁)
    (h₂ : Agree O₂ O₃ F' (F '' D) ε₂) : Agree O₁ O₃ (F' ∘ F) D (ε₁ + ε₂) := by
  intro z hz
  calc dist (O₁ z) (O₃ (F' (F z))) ≤ dist (O₁ z) (O₂ (F z)) + dist (O₂ (F z)) (O₃ (F' (F z))) :=
        dist_triangle _ _ _
    _ ≤ ε₁ + ε₂ := add_le_add (h₁ z hz) (h₂ (F z) ⟨z, hz, rfl⟩)

theorem agree_mono {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂)
    (D D' : Set Z₁) (ε ε' : ℝ) (hD : D' ⊆ D) (hε : ε ≤ ε') (h : Agree O₁ O₂ F D ε) : Agree O₁ O₂ F D' ε' :=
  fun z hz => (h z (hD hz)).trans hε

/-- A change of calibration that is Lipschitz with constant `K` changes the tolerance to `K ε`. -/
theorem agree_lipschitz {Z₁ Z₂ M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] (O₁ : Z₁ → M)
    (O₂ : Z₂ → M) (F : Z₁ → Z₂) (D : Set Z₁) (ε : ℝ) (c : M → N) (K : NNReal) (hc : LipschitzWith K c)
    (h : Agree O₁ O₂ F D ε) : Agree (c ∘ O₁) (c ∘ O₂) F D (K * ε) := by
  intro z hz
  calc dist (c (O₁ z)) (c (O₂ (F z))) ≤ K * dist (O₁ z) (O₂ (F z)) := hc.dist_le_mul _ _
    _ ≤ K * ε := mul_le_mul_of_nonneg_left (h z hz) K.coe_nonneg

/-- From agreement to what is observed: with errors of observation at most `η` on each side, the observed
values differ by at most `ε + 2 η`. -/
theorem agree_observed {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ o₁ : Z₁ → M) (O₂ o₂ : Z₂ → M)
    (F : Z₁ → Z₂) (D : Set Z₁) (ε η : ℝ) (h : Agree O₁ O₂ F D ε) (e₁ : ∀ z ∈ D, dist (o₁ z) (O₁ z) ≤ η)
    (e₂ : ∀ z ∈ D, dist (o₂ (F z)) (O₂ (F z)) ≤ η) : Agree o₁ o₂ F D (ε + 2 * η) := by
  intro z hz
  have t := dist_triangle4 (o₁ z) (O₁ z) (O₂ (F z)) (o₂ (F z))
  have e₂' : dist (O₂ (F z)) (o₂ (F z)) ≤ η := by rw [dist_comm]; exact e₂ z hz
  linarith [h z hz, e₁ z hz]

/-- From what is observed to agreement: observed values within `δ` give agreement within `δ + 2 η`. -/
theorem agree_of_observed {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ o₁ : Z₁ → M) (O₂ o₂ : Z₂ → M)
    (F : Z₁ → Z₂) (D : Set Z₁) (δ η : ℝ) (h : Agree o₁ o₂ F D δ) (e₁ : ∀ z ∈ D, dist (o₁ z) (O₁ z) ≤ η)
    (e₂ : ∀ z ∈ D, dist (o₂ (F z)) (O₂ (F z)) ≤ η) : Agree O₁ O₂ F D (δ + 2 * η) := by
  intro z hz
  have t := dist_triangle4 (O₁ z) (o₁ z) (o₂ (F z)) (O₂ (F z))
  have e₁' : dist (O₁ z) (o₁ z) ≤ η := by rw [dist_comm]; exact e₁ z hz
  linarith [h z hz, e₂ z hz]

/-- For a finite non-empty domain the condition is a bound on the largest of the distances. -/
theorem agree_iff_sup {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ : Z₁ → M) (O₂ : Z₂ → M) (F : Z₁ → Z₂)
    (D : Finset Z₁) (hD : D.Nonempty) (ε : ℝ) :
    Agree O₁ O₂ F (D : Set Z₁) ε ↔ D.sup' hD (fun z => dist (O₁ z) (O₂ (F z))) ≤ ε := by
  rw [Finset.sup'_le_iff]
  rfl

/-- A correspondence that preserves the readings and intertwines an action gives exact agreement of the
readings on every domain, also after the action. -/
theorem equivalence_gives_exact_agreement {Z₁ Z₂ M : Type*} [PseudoMetricSpace M] (O₁ : Z₁ → M)
    (O₂ : Z₂ → M) (e : Z₁ ≃ Z₂) (T₁ : Z₁ → Z₁) (T₂ : Z₂ → Z₂) (hO : ∀ z, O₁ z = O₂ (e z))
    (hT : ∀ z, e (T₁ z) = T₂ (e z)) (D : Set Z₁) :
    Agree O₁ O₂ e D 0 ∧ Agree (O₁ ∘ T₁) (O₂ ∘ T₂) e D 0 := by
  constructor
  · intro z _
    rw [hO z, dist_self]
  · intro z _
    simp only [Function.comp]
    rw [hO (T₁ z), hT z, dist_self]

/-- Exact agreement of one reading on a domain does not give such a correspondence: the readings agree at
`0` across the map `z ↦ 0`, which is not injective. -/
theorem exact_agreement_without_equivalence :
    Agree (fun z : ℝ => z * 0) (fun z : ℝ => z) (fun _ => (0 : ℝ)) Set.univ 0
      ∧ ¬ Function.Injective (fun _ : ℝ => (0 : ℝ)) := by
  constructor
  · intro z _
    simp
  · intro h
    have : (0 : ℝ) = 1 := @h 0 1 rfl
    norm_num at this

/-- From sampled points to a whole domain: if both readings are Lipschitz and every point of `D` is within
`δ` of a sampled point, agreement to `ε` on the sample gives agreement to `ε + (K₁ + K₂) δ` on `D`. -/
theorem agree_of_net {Z M : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace M] (O₁ O₂ : Z → M)
    (K₁ K₂ : NNReal) (h₁ : LipschitzWith K₁ O₁) (h₂ : LipschitzWith K₂ O₂) (D D' : Set Z) (ε δ : ℝ)
    (hnet : ∀ z ∈ D, ∃ z' ∈ D', dist z z' ≤ δ) (h : Agree O₁ O₂ id D' ε) :
    Agree O₁ O₂ id D (ε + (K₁ + K₂) * δ) := by
  intro z hz
  obtain ⟨z', hz', hd⟩ := hnet z hz
  have a1 : dist (O₁ z) (O₁ z') ≤ K₁ * δ :=
    (h₁.dist_le_mul z z').trans (mul_le_mul_of_nonneg_left hd K₁.coe_nonneg)
  have a2 : dist (O₂ z') (O₂ z) ≤ K₂ * δ := by
    rw [dist_comm z z'] at hd
    exact (h₂.dist_le_mul z' z).trans (mul_le_mul_of_nonneg_left hd K₂.coe_nonneg)
  have a3 : dist (O₁ z') (O₂ z') ≤ ε := h z' hz'
  have t := dist_triangle4 (O₁ z) (O₁ z') (O₂ z') (O₂ z)
  simp only [id]
  linarith

/-- Agreement on a finite domain says nothing outside it: two readings equal on `{0}` and far apart at `1`. -/
theorem agree_says_nothing_outside :
    Agree (fun z : ℝ => z) (fun z : ℝ => 100 * z) id {0} 0 ∧ dist ((1 : ℝ)) (100 * 1) > 1 := by
  constructor
  · intro z hz
    simp only [Set.mem_singleton_iff] at hz
    simp [hz]
  · rw [Real.dist_eq]
    norm_num

end PhaseOne
