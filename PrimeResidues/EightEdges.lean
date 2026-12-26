module

public import PrimeResidues.Seed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The eight-step trace and cyclic relabelling -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

abbrev Pos := Fin 8

def product8 (M : Pos → Matrix I I ℝ) :=
  M 0 * (M 1 * (M 2 * (M 3 * (M 4 * (M 5 * (M 6 * M 7))))))

def cycle (M : Pos → Matrix I I ℝ) (v : Pos → I) :=
  ∏ i : Pos, M i (v i) (v (i+1))

def weight (B : Matrix I I ℝ) (v : Pos → I) := cycle (fun _ ↦ B) v

omit [DecidableEq I] in
theorem expand_sum (f : (Fin (n+1) → I) → ℝ) :
    ∑ t, f t = ∑ a : I, ∑ t : Fin n → I, f (Fin.cons (α:=fun _ ↦ I) a t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ I)) f,Fintype.sum_prod_type]
  rfl

omit [DecidableEq I] in
theorem eight (M : Pos → Matrix I I ℝ) :
    (product8 M).trace = ∑ v, cycle M v := by
  unfold product8 cycle Pos
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,expand_sum,Fintype.sum_unique,
    Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

theorem trace_eight (B : Matrix I I ℝ) :
    (B^8).trace = ∑ v, weight B v := by
  rw [show B^8 = product8 (fun _ ↦ B) by
    unfold product8
    simp only [pow_succ',pow_zero,mul_one],eight]
  rfl

def shift (i : Pos) : Equiv.Perm (Pos → I) :=
  (Equiv.addRight i).symm.arrowCongr (Equiv.refl I)

omit [Fintype I] [DecidableEq I]

theorem shift_apply (i : Pos) (v : Pos → I) (j : Pos) : shift i v j = v (j+i) := rfl

theorem rotate (i : Pos) (v : Pos → I) (B : Matrix I I ℝ) :
    weight B (shift i v) = weight B v := by
  unfold weight cycle
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addRight i)
    (fun j ↦ B (v j) (v (j+1))))
  exact prod_congr rfl fun j _ ↦ by
    simp only [shift_apply,Equiv.coe_addRight]
    rw [add_right_comm j 1 i]


end Repeats

end
end
end Residues
