module

public import PrimeResidues.SinglePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two powers with one coincident label -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

def meet (τ : I → L) (A D : Matrix I I ℝ) :=
  ∑ i, ∑ j ∈ block τ (τ i), A i j * D j i

theorem meet_eq (τ : I → L) (A D : Matrix I I ℝ) :
    (∑ l, ((mask τ l * A) * (mask τ l * D)).trace) = meet τ A D := by
  simp only [trace,diag_apply]
  rw [sum_comm]
  unfold meet
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single (τ i)]
  · rw [Matrix.mul_apply]
    simp only [mask,diagonal_mul]
    unfold block
    rw [sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : τ j = τ i <;> simp [h]
  · intro l _ hl; rw [Matrix.mul_apply]; simp [mask,diagonal_mul,Ne.symm hl]
  · simp

omit [Fintype L] in
theorem product_gap (τ : I → L) (B : Matrix I I ℝ) (l : L) (k : Pos)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    product8 (test τ B k l) =
      (mask τ l * B^k.val) * (mask τ l * B^(8-k.val)) := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    norm_num [Pos,product8,test,pow_succ',Matrix.mul_assoc]

theorem meet_gap (τ : I → L) (B : Matrix I I ℝ) (p : Pair) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧
      signed p τ B = meet τ (B^k) (B^(8-k)) := by
  obtain ⟨k,hk,h⟩ := short_gap p τ B
  refine ⟨k.val,?_,?_⟩
  · rcases hk with rfl | rfl | rfl | rfl <;> decide
  · rw [h,test_trace,←meet_eq]
    exact sum_congr rfl fun l _ ↦ congrArg trace (product_gap τ B l k hk)


end Repeats

end
end
end Residues
