module

public import PrimeResidues.UnitCrossing
public import PrimeResidues.CrossedMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expansion of one fibre of the crossed quadratic form -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

open Frequencies
variable {q : ℕ} {C : ℝ}

variable {D : Data q} {w : (ZMod q)ˣ}

variable {S Y : ℝ} {α β : ℤ → ℂ}
open scoped ComplexConjugate

variable {c : D.Label → ℂ}

def vector (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ) (w : (ZMod q)ˣ) (i : D.Coord w) :=
  conj (c i.1) * α i.2.val

def pair (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ) (t t' : D.Label)
    (x y m : ℤ) :=
  (D.chi x * D.chi y) *
    (D.psi m ^ 2 * kernel (D.a t') m x * kernel (D.a t) m y) *
    (conj (conj (c t) * α x) * (conj (c t') * α y)).re

theorem form_columns (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ)
    (w : (ZMod q)ˣ) (hr : 0 < R) :
    R * form (D.crossed w R) (vector D c α w) =
    ∑ t, ∑ t', ∑ x ∈ D.columns w t, ∑ y ∈ D.columns w t',
      ∑ m ∈ D.mids w t t', pair D c α t t' x y m := by
  simp only [form,Data.crossed,Matrix.of_apply,vector,Fintype.sum_sigma]
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_comm (t:=univ (α:=D.Label)),mul_sum]
  refine sum_congr rfl fun t' _ ↦ ?_
  rw [mul_sum,←sum_coe_sort (D.columns w t)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum,←sum_coe_sort (D.columns w t')]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [Data.entries,pair,←sum_mul,←mul_sum]
  field_simp

theorem quadratic_pairs [NeZero q] (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ)
    (hr : 0 < R) :
    R * (∑ w, form (D.crossed w R) (vector D c α w)) =
    ∑ t, ∑ t', ∑ x ∈ D.N, ∑ y ∈ D.N, ∑ m ∈ D.M,
      if (m:ZMod q)*x = D.b t' ∧ (m:ZMod q)*y = D.b t then pair D c α t t' x y m else 0 := by
  rw [mul_sum]
  simp_rw [fun w ↦ form_columns D c α w hr]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun t' _ ↦ cross_box D t t' _


end Repeats

end
end
end Residues
