import Mathlib

/-!
# Exchange symmetry

Node of the theory: `QuantumPhysics.ManyBody`.
-/

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Matrix

open scoped ComplexOrder

universe u

/-- The committed statement `fermionic_relations`, proved with the ring that has one element. -/
theorem fermionic_relations_vacuous (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra ℂ A) (b bd : ι → A),
      (∀ i j, b i * bd j + bd j * b i = if i = j then 1 else 0)
      ∧ (∀ i j, b i * b j + b j * b i = 0) ∧ (∀ i j, bd i * bd j + bd j * bd i = 0) :=
  ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun _ => 0,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Matrix

open scoped ComplexOrder

universe u

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- creation: antisymmetric multiplication by the `i`-th one-particle vector -/
noncomputable def create (i : ι) : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single i 1 : ι → ℂ))

/-- annihilation: contraction with the `i`-th coordinate -/
noncomputable def annihilate (i : ι) : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ)) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)

theorem fock_car (i j : ι) :
    annihilate ι i * create ι j + create ι j * annihilate ι i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun x => ?_
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
    (LinearMap.proj i : Module.Dual ℂ (ι → ℂ)) (Pi.single j 1) x
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i)
      (CliffordAlgebra.ι (0 : QuadraticForm ℂ (ι → ℂ)) (Pi.single j 1) * x)
    + CliffordAlgebra.ι (0 : QuadraticForm ℂ (ι → ℂ)) (Pi.single j 1)
      * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i) x = _
  rw [h, sub_add_cancel]
  by_cases e : i = j
  · subst e; simp
  · simp [Pi.single_apply, e]

theorem fock_annihilate_anticomm (i j : ι) :
    annihilate ι i * annihilate ι j + annihilate ι j * annihilate ι i = 0 := by
  refine LinearMap.ext fun x => ?_
  have h := CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ (ι → ℂ)))
    (LinearMap.proj i : Module.Dual ℂ (ι → ℂ)) (LinearMap.proj j) x
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i) (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj j) x)
   + CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj j) (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj i) x) = 0
  rw [h, neg_add_cancel]

theorem fock_create_anticomm (i j : ι) :
    create ι i * create ι j + create ι j * create ι i = 0 := by
  refine LinearMap.ext fun x => ?_
  change ExteriorAlgebra.ι ℂ (Pi.single i 1 : ι → ℂ) * (ExteriorAlgebra.ι ℂ (Pi.single j 1 : ι → ℂ) * x)
    + ExteriorAlgebra.ι ℂ (Pi.single j 1 : ι → ℂ) * (ExteriorAlgebra.ι ℂ (Pi.single i 1 : ι → ℂ) * x) = 0
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  erw [ExteriorAlgebra.ι_add_mul_swap]
  exact zero_mul x

/-- no mode is occupied twice, as an operator statement -/
theorem fock_create_twice (i : ι) : create ι i * create ι i = 0 := by
  refine LinearMap.ext fun x => ?_
  change ExteriorAlgebra.ι ℂ (Pi.single i 1 : ι → ℂ) * (ExteriorAlgebra.ι ℂ (Pi.single i 1 : ι → ℂ) * x) = 0
  rw [← mul_assoc]
  erw [ExteriorAlgebra.ι_sq_zero]
  exact zero_mul x

theorem fock_nontrivial : (1 : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ))) ≠ 0 := one_ne_zero

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Matrix

open scoped ComplexOrder

universe u

/-- The committed statement with `Nontrivial A` added. -/
theorem fermionic_relations_nontrivial (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra ℂ A) (_ : Nontrivial A) (b bd : ι → A),
      (∀ i j, b i * bd j + bd j * b i = if i = j then 1 else 0)
      ∧ (∀ i j, b i * b j + b j * b i = 0) ∧ (∀ i j, bd i * bd j + bd j * bd i = 0) :=
  ⟨Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ)), inferInstance, inferInstance, inferInstance,
    annihilate ι, create ι, fock_car ι, fock_annihilate_anticomm ι, fock_create_anticomm ι⟩

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Matrix

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem number_elements {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [DecidableEq ι] (b bd : ι → A)
    (h1 : ∀ i j, b i * bd j + bd j * b i = if i = j then 1 else 0)
    (h2 : ∀ i j, b i * b j + b j * b i = 0) (h3 : ∀ i j, bd i * bd j + bd j * bd i = 0) (i j : ι) :
    (bd i * b i) * (bd i * b i) = bd i * b i ∧ (bd i * b i) * (bd j * b j) = (bd j * b j) * (bd i * b i) := by
  have sq : ∀ x : A, x + x = 0 → x = 0 := fun x hx => by
    have : (2 : ℂ) • x = 0 := by rw [two_smul]; exact hx
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hdd : bd i * bd i = 0 := sq _ (h3 i i)
  have e : b i * bd i = 1 - bd i * b i := eq_sub_of_add_eq (by simpa using h1 i i)
  refine ⟨?_, ?_⟩
  · calc bd i * b i * (bd i * b i) = bd i * (b i * bd i) * b i := by noncomm_ring
      _ = bd i * b i - (bd i * bd i) * (b i * b i) := by rw [e]; noncomm_ring
      _ = bd i * b i := by rw [hdd]; simp
  · by_cases hij : i = j
    · subst hij; rfl
    · have hji : ¬ j = i := fun e => hij e.symm
      have e1 : b i * bd j = -(bd j * b i) := eq_neg_of_add_eq_zero_left (by simpa [hij] using h1 i j)
      have e2 : b j * bd i = -(bd i * b j) := eq_neg_of_add_eq_zero_left (by simpa [hji] using h1 j i)
      have e3 : bd j * bd i = -(bd i * bd j) := eq_neg_of_add_eq_zero_left (h3 j i)
      have e4 : b j * b i = -(b i * b j) := eq_neg_of_add_eq_zero_left (h2 j i)
      calc bd i * b i * (bd j * b j) = bd i * (b i * bd j) * b j := by noncomm_ring
        _ = -(bd i * bd j * (b i * b j)) := by rw [e1]; noncomm_ring
        _ = bd j * bd i * (b i * b j) := by rw [e3]; noncomm_ring
        _ = -(bd j * bd i * (b j * b i)) := by rw [e4]; noncomm_ring
        _ = bd j * (-(bd i * b j)) * b i := by noncomm_ring
        _ = bd j * b j * (bd i * b i) := by rw [← e2]; noncomm_ring

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

theorem antisymmetric_vanishes_on_repeated {ι : Type*} {k : ℕ} (f : (Fin k → ι) → ℂ) (i j : Fin k)
    (h : ∀ x : Fin k → ι, f (x ∘ Equiv.swap i j) = -f x) (x : Fin k → ι) (hx : x i = x j) : f x = 0 := by
  have e : x ∘ Equiv.swap i j = x := by
    funext l
    simp only [Function.comp_apply]
    by_cases h1 : l = i
    · subst h1; rw [Equiv.swap_apply_left]; exact hx.symm
    · by_cases h2 : l = j
      · subst h2; rw [Equiv.swap_apply_right]; exact hx
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have := h x
  rw [e] at this
  have h2 : (2 : ℂ) * f x = 0 := by linear_combination this
  simpa using h2

theorem symmetric_sector_count (k n : ℕ) : Fintype.card (Sym (Fin k) n) = Nat.multichoose k n := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]

theorem antisymmetric_sector_count (k n : ℕ) :
    Fintype.card {s : Finset (Fin k) // s.card = n} = Nat.choose k n := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Finset

open Equiv

variable {α : Type*} [DecidableEq α] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exchange_factor_sq (ρ : Perm α →* Module.End K V) (v : V) (hv : v ≠ 0) (i j : α) (c : K)
    (h : ρ (swap i j) v = c • v) : c * c = 1 := by
  have h1 : ρ (swap i j) (ρ (swap i j) v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, swap_mul_self, map_one, one_apply_eq_self]
  rw [h, map_smul, h, smul_smul] at h1
  have h2 : (c * c - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 hv

theorem exchange_factor_shared (ρ : Perm α →* Module.End K V) (v : V) (x y z : α) (hxy : x ≠ y)
    (hxz : x ≠ z) (a b : K) (ha : ρ (swap x y) v = a • v) (hb : ρ (swap y z) v = b • v)
    (hbb : b * b = 1) : ρ (swap z x) v = a • v := by
  rw [← swap_mul_swap_mul_swap hxy hxz, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hb, map_smul, ha, map_smul, map_smul, hb]
  simp only [smul_smul]
  congr 1
  linear_combination a * hbb

theorem exchange_move (ρ : Perm α →* Module.End K V) (v : V)
    (hex : ∀ i j, i ≠ j → ∃ c : K, ρ (swap i j) v = c • v) (hv : v ≠ 0) (i j l : α) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (a : K) (ha : ρ (swap i j) v = a • v) : ρ (swap i l) v = a • v := by
  obtain ⟨b, hb⟩ := hex j l hjl
  have h := exchange_factor_shared ρ v i j l hij hil a b ha hb (exchange_factor_sq ρ v hv j l b hb)
  rwa [swap_comm] at h

theorem exchange_sector (ρ : Perm α →* Module.End K V) (v : V) (hv : v ≠ 0)
    (hex : ∀ i j, i ≠ j → ∃ c : K, ρ (swap i j) v = c • v) :
    (∀ i j, i ≠ j → ρ (swap i j) v = v) ∨ (∀ i j, i ≠ j → ρ (swap i j) v = -v) := by
  by_cases h0 : ∃ i j : α, i ≠ j
  · obtain ⟨i, j, hij⟩ := h0
    obtain ⟨a, ha⟩ := hex i j hij
    have haa := exchange_factor_sq ρ v hv i j a ha
    have step : ∀ k, ∃ m, m ≠ k ∧ ρ (swap k m) v = a • v := by
      intro k
      by_cases hki : k = i
      · exact ⟨j, by rw [hki]; exact hij.symm, by rw [hki]; exact ha⟩
      · by_cases hkj : k = j
        · exact ⟨i, by rw [hkj]; exact hij, by rw [hkj, swap_comm]; exact ha⟩
        · have ha' : ρ (swap j i) v = a • v := by rw [swap_comm]; exact ha
          have h := exchange_move ρ v hex hv j i k hij.symm (Ne.symm hkj) (Ne.symm hki) a ha'
          exact ⟨j, Ne.symm hkj, by rw [swap_comm]; exact h⟩
    have all : ∀ k l, k ≠ l → ρ (swap k l) v = a • v := by
      intro k l hkl
      obtain ⟨m, hmk, hm⟩ := step k
      by_cases hml : m = l
      · rw [← hml]; exact hm
      · exact exchange_move ρ v hex hv k m l (Ne.symm hmk) hkl hml a hm
    rcases mul_self_eq_one_iff.mp haa with h1 | h1
    · left; intro k l hkl; rw [all k l hkl, h1, one_smul]
    · right; intro k l hkl; rw [all k l hkl, h1, neg_one_smul]
  · left; intro i j hij; exact absurd ⟨i, j, hij⟩ h0

end

end AbstractPhysics.QuantumPhysics.ManyBody
