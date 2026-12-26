module

public import PrimeResidues.TraceReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separate the prime labels from the eight column progressions in the trace -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats

variable (D₀ : Data q) (w : (ZMod q)ˣ)

abbrev ListOf (D₀ : Data q) := Pos → D₀.Label

def distinctLists (D₀ : Data q) := (univ : Finset (ListOf D₀)).filter Function.Injective

def choices (t : ListOf D₀) := Fintype.piFinset fun i ↦ D₀.columns w (t i)

abbrev Points (t : ListOf D₀) := ∀ i, ↥(D₀.columns w (t i))

def separate : (Pos → D₀.Coord w) ≃ (Σ t : ListOf D₀, Points D₀ w t) where
  toFun v := ⟨fun i ↦ (v i).1,fun i ↦ (v i).2⟩
  invFun x i := ⟨x.1 i,x.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fixed (R : ℝ) (t : ListOf D₀) :=
  ∑ n ∈ choices D₀ w t, ∏ i : Pos,
    D₀.entries w R (t i) (t (i+1)) (n i) (n (i+1))

theorem no_self (i : Pos) : i ≠ i+1 := by
  intro hi
  exact (by decide : (0:Pos) ≠ 1) (add_left_cancel ((add_zero i).trans hi))

theorem attached (t : ListOf D₀) (ht : Function.Injective t) (R : ℝ) :
    (∑ n : Points D₀ w t, weight (D₀.deleted w R) (fun i ↦ ⟨t i,n i⟩)) =
      fixed D₀ w R t := by
  refine sum_bij (fun n _ i ↦ (n i).val) ?_ ?_ ?_ ?_
  · intro n _
    exact Fintype.mem_piFinset.mpr fun i ↦ (n i).property
  · intro n _ n' _ h
    exact funext fun i ↦ Subtype.ext (congrFun h i)
  · intro n hn
    exact ⟨fun i ↦ ⟨n i,Fintype.mem_piFinset.mp hn i⟩,mem_univ _,rfl⟩
  · intro n _
    unfold weight cycle
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [Data.deleted,Matrix.of_apply,ite_eq_right (show t i ≠ t (i+1) from fun he ↦ no_self i (ht he)),Data.crossed]

theorem distinct_fixed (R : ℝ) :
    distinct (D₀.label w) (D₀.deleted w R) =
      ∑ t ∈ distinctLists D₀, fixed D₀ w R t := by
  rw [distinct,←Equiv.sum_comp (separate D₀ w).symm,
    Fintype.sum_sigma,distinctLists,sum_filter]
  refine sum_congr rfl fun t _ ↦ ?_
  change (∑ n : Points D₀ w t, if Function.Injective t then
    weight (D₀.deleted w R) (fun i ↦ ⟨t i,n i⟩) else 0) = _
  split
  · rename_i ht
    simpa only [ite_eq_left ht] using attached D₀ w t ht R
  · simp

theorem fixed_mean [NeZero q] (R : ℝ) :
    distinctMean D₀ R =
      (∑ t ∈ distinctLists D₀, ∑ w : (ZMod q)ˣ, fixed D₀ w R t)/(q:ℝ) := by
  simp_rw [distinctMean,distinct_fixed]
  rw [sum_comm]

end Smooth

end
end
end Residues
