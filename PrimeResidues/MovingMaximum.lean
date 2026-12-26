module

public import PrimeResidues.ProductShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A maximum over independently translated intervals for each multiplier -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v t L B : ℕ} {x y : ZMod D}

variable [NeZero D]

def largest (L : ℕ) (x : ZMod D) := univ.sup' univ_nonempty fun y ↦ pref L x y

theorem le_largest (ht : t ≤ L) (x y : ZMod D) : ‖partialSum t x y‖ ≤ largest L x :=
  (le_pref ht _ _).trans (le_sup' (fun y ↦ pref L x y) (mem_univ _))

theorem largest_nonneg (L : ℕ) (x : ZMod D) : 0 ≤ largest L x :=
  (norm_nonneg _).trans (le_largest le_rfl _ 0)

theorem any_origin (L B : ℕ) (x : ZMod D) :
    ∃ y : ZMod D, ∃ t ≤ L, largest L x = ‖partialSum t x (y+B)‖ := by
  obtain ⟨y,_,he⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty (fun y ↦ pref L x y)
  obtain ⟨t,ht,he'⟩ := pref_exists L x y
  exact ⟨y-B,t,ht,by rw [sub_add_cancel]; exact he.trans he'⟩

def rowCost (U M : ℕ) : ℝ := 8*(M:ℝ)*U*(1+log (2*U))

theorem cost_nonneg (hU : 0 < U) (M : ℕ) : 0 ≤ rowCost U M := by
  have he : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have hh := log_nonneg (by linarith : 1 ≤ 2*(U:ℝ))
  unfold rowCost
  positivity

theorem largest_sum (hU : 0 < U) (hm : U ≤ M) (hD : 4*M*U < D)
    (hu : admissible D U) (hl : L + 2*U*W ≤ M) :
    ((U:ℝ)*W)^6 * ∑ x : ZMod D, (largest L x)^6 ≤
      2^6 * (((U:ℝ)*M)^4 * rowCost U M * maximal D W) := by
  choose A a ha he using any_origin (D:=D) L (2*U*W)
  let F (z : ZMod D × ZMod D) := pref W z.1 z.2
  have hh := row_six (F:=F) (fun _ ↦ pref_nonneg ..) (cost_nonneg hU M)
    (fun x _ ↦ row_bound hU hm hD hu A x)
  have heq : ∑ z : ZMod D × ZMod D, F z^6 = maximal D W := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [indices_card,Nat.cast_mul,heq] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have hi := shift_norm hU hu (show a x + 2*U*W ≤ M by have := ha x;omega) x (A x)
  rw [he x,←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hi 6


end Moving

end
end
end Residues
