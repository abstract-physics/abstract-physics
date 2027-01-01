import Mathlib

/-!
# Diagonal operator

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open scoped ENNReal

variable {ι : Type*} [DecidableEq ι]

/-- maximal domain, multiplication by a real sequence -/
noncomputable def diag (E : ι → ℝ) : lp (fun _ : ι => ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι => ℂ) 2 where
  domain :=
    { carrier := {c | Memℓp (fun i => (E i : ℂ) * c i) 2}
      zero_mem' := by
        have : (fun i => (E i : ℂ) * (0 : lp (fun _ : ι => ℂ) 2) i) = 0 := by ext; simp
        exact (congrArg (Memℓp · 2) this).mpr (zero_memℓp : Memℓp (0 : ι → ℂ) 2)
      add_mem' := by
        intro a b ha hb
        have h := Memℓp.add ha hb
        have e : (fun i => (E i : ℂ) * (a + b) i)
          = (fun i => (E i : ℂ) * a i) + fun i => (E i : ℂ) * b i := by ext; simp [mul_add]
        exact (congrArg (Memℓp · 2) e).mpr h
      smul_mem' := by
        intro c x hx
        have h := Memℓp.const_smul hx c
        have e : (fun i => (E i : ℂ) * (c • x) i) = c • fun i => (E i : ℂ) * x i := by
          ext; simp; ring
        exact (congrArg (Memℓp · 2) e).mpr h }
  toFun :=
    { toFun := fun c => ⟨fun i => (E i : ℂ) * c.1 i, c.2⟩
      map_add' := by intro a b; ext i; simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add, mul_add]
      map_smul' := by intro a b; ext i; simp; ring }

omit [DecidableEq ι] in
theorem diag_apply (E : ι → ℝ) (c : (diag E).domain) (i : ι) :
    (diag E c) i = (E i : ℂ) * (c : lp (fun _ : ι => ℂ) 2) i := rfl

theorem single_mem (E : ι → ℝ) (i : ι) (a : ℂ) : lp.single 2 i a ∈ (diag E).domain := by
  have : (fun k => (E k : ℂ) * (lp.single 2 i a : lp (fun _ : ι => ℂ) 2) k)
      = ((lp.single 2 i ((E i : ℂ) * a) : lp (fun _ : ι => ℂ) 2) : ι → ℂ) := by
    ext k
    by_cases h : k = i
    · subst h; simp
    · simp [lp.single_apply, h]
  change Memℓp _ 2
  rw [this]; exact lp.memℓp _

theorem diag_dense (E : ι → ℝ) : Dense ((diag E).domain : Set (lp (fun _ : ι => ℂ) 2)) := by
  intro f
  have h := lp.hasSum_single (p := 2) (by norm_num) f
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => single_mem E i _)

theorem diagonal_selfadjoint (E : ι → ℝ) : IsSelfAdjoint (diag E) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hf : (diag E).IsFormalAdjoint (diag E) := by
    intro x y
    simp only [lp.inner_eq_tsum, diag_apply]
    congr 1; ext i; simp; ring
  have hle := LinearPMap.IsFormalAdjoint.le_adjoint (diag_dense E) hf
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  have h : ∀ i, (E i : ℂ) * y i = ((diag E).adjoint ⟨y, hy⟩ : lp (fun _ : ι => ℂ) 2) i := by
    intro i
    have := (LinearPMap.adjoint_isFormalAdjoint (diag_dense E)).symm
      ⟨_, single_mem E i 1⟩ ⟨y, hy⟩
    have e : diag E ⟨_, single_mem E i 1⟩ = lp.single 2 i ((E i : ℂ)) := by
      ext k
      rw [diag_apply]
      by_cases h : k = i
      · subst h; simp
      · simp [lp.single_apply, h]
    rw [e, lp.inner_single_left, lp.inner_single_left] at this
    simpa [mul_comm] using this
  change Memℓp _ 2
  rw [funext h]; exact lp.memℓp _

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

theorem direct_sum_complete {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, CompleteSpace (E i)] : CompleteSpace (lp E 2) := inferInstance

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 9.13: finitely supported families are dense in a Hilbert sum -/
theorem finite_families_dense {G : ℕ → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)] :
    Dense {f : lp G 2 | {i | (f : ∀ i, G i) i ≠ 0}.Finite} := by
  classical
  intro f
  have h := lp.hasSum_single (E := G) (p := 2) (by norm_num) f
  apply mem_closure_of_tendsto h
  filter_upwards with s
  apply (s.finite_toSet).subset
  intro i hi
  by_contra hs
  apply hi
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [lp.single_apply]
  exact Pi.single_eq_of_ne (fun e => hs (by simpa [e] using hj)) _

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
