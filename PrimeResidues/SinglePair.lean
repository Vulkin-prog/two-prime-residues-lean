module

public import PrimeResidues.RepeatError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One signed coincidence as a sum of traces of diagonal compressions -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

def pin (τ : I → L) (B : Matrix I I ℝ) (i j : Pos) :=
  ∑ v : Pos → I, if τ (v i) = τ (v j) then weight B v else 0

def mask (τ : I → L) (l : L) : Matrix I I ℝ :=
  diagonal (fun x ↦ if τ x = l then 1 else 0)

def test (τ : I → L) (B : Matrix I I ℝ) (k : Pos) (l : L) (i : Pos) :=
  if i = 0 ∨ i = k then mask τ l * B else B

omit [DecidableEq I] [Fintype L] in
theorem pin_rotate (τ : I → L) (B : Matrix I I ℝ) (i j : Pos) :
    pin τ B i j = pin τ B 0 (j-i) := by
  refine (Fintype.sum_equiv (shift i) _ _ ?_)
  intro v
  rw [rotate,shift_apply,shift_apply,zero_add,sub_add_cancel]

omit [DecidableEq I] [Fintype L] in
theorem pin_swap (τ : I → L) (B : Matrix I I ℝ) (i j : Pos) :
    pin τ B i j = pin τ B j i := by
  exact sum_congr rfl fun v _ ↦ by simp [eq_comm]

omit [DecidableEq I] [Fintype L] in
theorem short_gap (p : Pair) (τ : I → L) (B : Matrix I I ℝ) :
    ∃ k : Pos, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧ signed p τ B = pin τ B 0 k := by
  have he : ∀ i j : Pos, i < j →
      ((j-i = 1 ∨ j-i = 2 ∨ j-i = 3 ∨ j-i = 4) ∨
      (i-j = 1 ∨ i-j = 2 ∨ i-j = 3 ∨ i-j = 4)) := by decide
  have hs : signed p τ B = pin τ B p.val.1 p.val.2 := by
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases h : τ (v p.val.1) = τ (v p.val.2) <;> simp [hit,h]
  rw [hs]
  rcases he _ _ p.property with h | h
  · exact ⟨_,h,pin_rotate ..⟩
  · exact ⟨_,h,(pin_swap ..).trans (pin_rotate ..)⟩

omit [Fintype L] in
theorem test_cycle (τ : I → L) (B : Matrix I I ℝ) (k : Pos) (l : L) (v : Pos → I) :
    cycle (test τ B k l) v =
      if τ (v 0) = l ∧ τ (v k) = l then weight B v else 0 := by
  split
  · rename_i h
    unfold weight cycle
    refine prod_congr rfl fun i _ ↦ ?_
    unfold test
    split
    · rename_i hi
      have hh : τ (v i) = l := by rcases hi with rfl | rfl; exact h.1; exact h.2
      rw [mask,diagonal_mul,ite_eq_left hh,one_mul]
    · rfl
  · rename_i h
    have he : ∃ i : Pos, (i = 0 ∨ i = k) ∧ τ (v i) ≠ l := by
      by_cases h0 : τ (v 0) = l
      · exact ⟨k,Or.inr rfl,fun hx ↦ h ⟨h0,hx⟩⟩
      · exact ⟨0,Or.inl rfl,h0⟩
    obtain ⟨i,hi,hh⟩ := he
    unfold cycle
    apply prod_eq_zero (mem_univ i)
    rw [test,ite_eq_left hi,mask,diagonal_mul,ite_eq_right hh,zero_mul]

theorem test_trace (τ : I → L) (B : Matrix I I ℝ) (k : Pos) :
    pin τ B 0 k = ∑ l, (product8 (test τ B k l)).trace := by
  simp_rw [eight,test_cycle]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (τ (v 0))]
  · simp [eq_comm]
  · intro l _ hl; rw [ite_eq_right (fun h ↦ hl h.1.symm)]
  · simp


end Repeats

end
end
end Residues
