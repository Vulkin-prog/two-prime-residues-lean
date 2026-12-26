module

public import PrimeResidues.BudgetFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common rate for the distinct contribution and the repeated labels -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable {η : ℝ} {Y₀ : ℝ}

def baseLoss (R V : ℝ) := R^(-(1/3:ℝ)) / V^5

def rate (R V η : ℝ) := baseLoss R V * R^(16*η)

theorem base_pos (hr : 0 < R) (hv : 0 < V) : 0 < baseLoss R V := by
  unfold baseLoss
  positivity

theorem rate_pos (hr : 0 < R) (hv : 0 < V) (η : ℝ) : 0 < rate R V η :=
  mul_pos (base_pos hr hv) (rpow_pos_of_pos hr _)

variable (U : Fitted k L q R S V H ξ)
include U

theorem compare_sqrt : 1/√R ≤ baseLoss R V := by
  have hr := U.pos
  have hv := U.vp
  unfold baseLoss
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sqrt_eq_rpow,←rpow_add hr]
  refine (pow_le_pow_left₀ hv.le U.vhigh 5).trans ?_
  rw [←rpow_mul_natCast hr.le]
  exact rpow_le_rpow_of_exponent_le U.one (by norm_num)

theorem compare_T (ha : 35*ξ ≤ 16*η) : (R^ξ)^35 ≤ R^(16*η) := by
  rw [←rpow_mul_natCast U.pos.le]
  apply rpow_le_rpow_of_exponent_le U.one
  push_cast
  rwa [mul_comm ξ]

theorem one_rate (he : 0 ≤ η) : 1/√R ≤ rate R V η :=
  (compare_sqrt U).trans (le_mul_of_one_le_right (base_pos U.pos U.vp).le
    (one_le_rpow U.one (by positivity)))

theorem near_rate (ha : 35*ξ ≤ 16*η) :
    (R^ξ)^9*(1+log R) ≤ (1+1/ξ)*R^(16*η) := by
  have hr := U.pos
  have hs := U.small
  have hh := one_le_rpow U.one hs.le
  have ht : 1 + log R ≤ (1+1/ξ)*R^ξ := by
    exact (add_le_add hh (log_le_rpow_div hr.le hs)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm,←pow_succ]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hh
    (by decide : 9+1 ≤ 35)).trans (compare_T U ha)) (by positivity)

end Conductors

end
end
end Residues
