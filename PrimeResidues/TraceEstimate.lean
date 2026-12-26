module

public import PrimeResidues.LargeContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bound for the distinct trace before the choice of exponents -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable (D₀ : Data q) (hl : Labels D₀.primes R q)
variable [NeZero q] (U : Fitted k L q R S V H ξ)
    (hT : 8*(2*span k+3) ≤ R^(2/3:ℝ)) (hR : threshold 6 < R)
    (P : Selection q R V ε C T)
include U hT hR P

theorem per_divisor (b : ℤ) (hd : d ∈ T) :
    ∑ t : Lists D₀, (smallTerm (walkOf D₀ hl t) k L R S H b d +
      largeTerm (walkOf D₀ hl t) k R V H ε C d) ≤
      R^8 * (smallBudget k R S H + largeBudget k R V H ξ ε C) := by
  have : NeZero d := ⟨(P.dp hd).ne'⟩
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ (large_sum D₀ hl U hR (P.divides _ hd) (P.hp hd) P.cost ε)
  by_cases hh : R^13 ≤ d
  · exact small_sum D₀ hl U hT b (feasible6 U hR hh) (P.divides _ hd)
  · simp only [smallTerm,ite_eq_right hh,sum_const_zero]
    exact mul_nonneg (by positivity) (smallBudget_pos U.one U.sp U.hp k).le

theorem total_sum (b : ℤ) :
    (∑ t : Lists D₀, (walkOf D₀ hl t).total k L S H b) / R^8 ≤
      C*R^ε*(smallBudget k R S H + largeBudget k R V H ξ ε C) := by
  have hr := U.pos
  have hs := smallBudget_pos U.one U.sp U.hp k
  have hg := largeBudget_pos hr U.vp U.hp P.cost k ε (ξ:=ξ)
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun t _ ↦ combined (walkOf D₀ hl t) U (walk_good D₀ hl t) P b)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun d hd ↦ per_divisor D₀ hl U hT hR P b hd)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right P.length (by positivity)).trans_eq (by ring)

def traceBudget (k : ℕ) (R S V H ξ ε C : ℝ) :=
  2^8*totalCost k / R^43 + ampCost k / V^16 *
    (C*R^ε*(smallBudget k R S H + largeBudget k R V H ξ ε C))

include hl in
theorem estimate (ha : Placed D₀ k L a b) :
    |distinctMean D₀ R| ≤ traceBudget k R S V H ξ ε C := by
  refine (trace_bound D₀ hl U ha).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (total_sum D₀ hl U hT hR P b)
    (div_nonneg (zero_le_one.trans (amp_one _)) (by positivity))

end Conductors

end
end
end Residues
