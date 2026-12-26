module

public import PrimeResidues.LargeContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two conductor estimates in the original R and V variables -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def smallConstant (k : ℕ) :=
  8 * pathCost 6 * 256 * width (k+2) * 36 * pairCost k

def largeConstant (k : ℕ) :=
  maxCost * 3^16 * (16 * peakCost k)^8

theorem small_pos (k : ℕ) : 0 < smallConstant k := by
  have hh := pairCost_pos k
  have he := pathCost_pos 6
  have hw : 0 < width (k+2) := by linarith [width_one (k+2)]
  unfold smallConstant
  positivity

theorem large_pos (k : ℕ) : 0 < largeConstant k := by
  have hh := max_pos
  have he := peakCost_pos k
  unfold largeConstant
  positivity

variable (U : Fitted k L q R S V H ξ)
include U

theorem small_formula :
    smallBudget k R S H =
      smallConstant k * V^11 * (R^ξ)^8 * (1+log R) * R^(-(1/3:ℝ)) := by
  have hr := U.pos
  have hv := U.vp
  unfold smallBudget smallConstant eighthCap pairWeight
  rw [U.step,U.band,rpow_add hr,rpow_one,
    show -(1/3:ℝ) = 2/3-1 by norm_num,rpow_sub hr,rpow_one]
  field_simp


theorem large_formula (C : ℝ) :
    largeBudget k R V H ξ ξ C = largeConstant k * C * V^11 * (R^ξ)^37 * R^(-(1/3:ℝ)) := by
  have hr := U.pos
  have hv := U.vp
  have ht : R^(18*ξ) = (R^ξ)^18 := by
    rw [mul_comm (18:ℝ)]
    simpa using rpow_mul_natCast hr.le ξ 18
  unfold largeBudget largeConstant secondWeight needed
  rw [U.band,rpow_add hr,rpow_one,ht,
    show (25/3:ℝ) = 8+1/3 by norm_num,rpow_add hr, rpow_neg hr.le]
  norm_num
  field_simp
  ring


end Conductors

end
end
end Residues
