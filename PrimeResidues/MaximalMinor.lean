module

public import PrimeResidues.Seed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maximal integer minors without a rank computation -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {α : Type*} {A : α → Fin d → ℤ} {v : α → ℤ}

def square (A : α → Fin d → ℤ) (x : Fin r → α) (j : Fin r → Fin d) :=
  Matrix.of (fun i k ↦ A (x i) (j k))

def Minor (A : α → Fin d → ℤ) (r : ℕ) :=
  ∃ (x : Fin r → α) (j : Fin r → Fin d), (square A x j).det ≠ 0

theorem minor_le (h : Minor A r) : r ≤ d := by
  obtain ⟨x,j,h⟩ := h
  by_contra! hlt
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simpa using hlt)
  exact h (det_zero_of_column_eq hab (fun i ↦ by simp [square,he]))

theorem maximal (A : α → Fin d → ℤ) :
    ∃ r ≤ d, Minor A r ∧ ¬ Minor A (r+1) := by
  have hz : Minor A 0 := ⟨Fin.elim0,Fin.elim0,by rw [det_fin_zero]; exact one_ne_zero⟩
  refine ⟨Nat.findGreatest (Minor A) d,Nat.findGreatest_le d,
    Nat.findGreatest_spec (Nat.zero_le d) hz,?_⟩
  intro h
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (minor_le h) h)

def augment (A : α → Fin d → ℤ) (x : Fin (r+1) → α)
    (j : Fin r → Fin d) (v : α → ℤ) :=
  Matrix.of (fun i ↦ Fin.cons (α:=fun _ ↦ ℤ) (v (x i)) (fun k ↦ A (x i) (j k)))

theorem augment_zero (x : Fin (r+1) → α) (j : Fin r → Fin d)
    (hn : ¬ Minor A (r+1)) (l : Fin d) :
    (augment A x j (fun a ↦ A a l)).det = 0 := by
  by_contra h
  refine hn ⟨x,Fin.cons l j,?_⟩
  have he : square A x (Fin.cons (α:=fun _ ↦ Fin d) l j) = augment A x j (fun a ↦ A a l) := by
    ext i k
    cases k using Fin.cases <;> simp [square,augment]
  rwa [he]

theorem augment_cofactor (x : Fin (r+1) → α) (j : Fin r → Fin d)
    (v : α → ℤ) (i : Fin (r+1)) :
    (augment A x j v).submatrix i.succAbove Fin.succ =
      square A (x ∘ i.succAbove) j := by
  ext a b; simp [square,augment]


theorem column_expansion (x : Fin (r+1) → α) (j : Fin r → Fin d) (v : α → ℤ) :
    (augment A x j v).det =
      ∑ i, (-1 : ℤ)^i.val * v (x i) * (square A (x ∘ i.succAbove) j).det := by
  rw [det_succ_column_zero]
  simp only [augment_cofactor]
  exact sum_congr rfl fun _ _ ↦ by simp [augment]

theorem column_congruence (x : Fin (r+1) → α) (j : Fin r → Fin d)
    (hn : ¬ Minor A (r+1)) (u : Fin d → ZMod q)
    (hv : ∀ a, (v a : ZMod q) = ∑ l, (A a l : ZMod q) * u l) :
    (q:ℤ) ∣ (augment A x j v).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,column_expansion]
  push_cast
  simp_rw [hv,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  have he := congrArg (fun z : ℤ ↦ (z : ZMod q)) (augment_zero x j hn l)
  rw [column_expansion] at he
  push_cast at he
  refine Eq.trans ?_ (mul_eq_zero_of_left he (u l))
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ by ring

theorem row_dvd (a : α) (x : Fin r → α) (j : Fin r → Fin d)
    (hz : (augment A (Fin.cons a x) j v).det = 0)
    (ht : ∀ l, (t:ℤ) ∣ A a l) :
    (t:ℤ) ∣ v a * (square A x j).det := by
  let M := augment A (Fin.cons a x) j v
  have he : M.submatrix Fin.succ Fin.succ = square A x j := by
    ext i k; simp [M,augment,square]
  have h0 : M 0 0 = v a := by simp [M,augment]
  change M.det = 0 at hz
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,h0,
    Fin.succAbove_zero,he] at hz
  rw [eq_neg_of_add_eq_zero_left hz,dvd_neg]
  refine Finset.dvd_sum (fun i _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _)
  simpa only [M,augment,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ] using ht (j i)

end Frequencies

end
end
end Residues
