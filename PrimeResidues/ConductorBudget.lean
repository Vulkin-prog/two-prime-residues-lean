module

public import PrimeResidues.FeasibleLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single squared inequality for all seven active lengths -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def needed (R V : ℝ) := R^(25/3:ℝ) * V^5

theorem needed_pos (hr : 0 < R) (hv : 0 < V) : 0 < needed R V := by
  unfold needed
  positivity

theorem low_product (R V : ℝ) (hd : 1 ≤ (d:ℝ)) :
    required R V ≤ low R V d * d :=
  (div_le_iff₀ (zero_lt_one.trans_le hd)).mp (le_max_right _ _)

variable (U : Fitted k L q R S V H ξ)
include U

theorem square_need : needed R V ^ 2 = R^(50/3:ℝ) * V^10 := by
  rw [needed,mul_pow,←rpow_mul_natCast U.pos.le,←pow_mul]
  norm_num

theorem square_full : needed R V ^ 2 ≤ R^17 := by
  have hr := U.pos
  rw [square_need U]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ U.vp.le U.vhigh 10)
    (by positivity)).trans ?_
  rw [←rpow_mul_natCast hr.le,←rpow_add hr,←rpow_natCast]
  apply rpow_le_rpow_of_exponent_le U.one
  norm_num

theorem size_constraint (he : numSteps R H d < 6) :
    (d:ℝ) ≤ R^2 * R^(2*numSteps R H d) * (R^ξ)^6 * V^6 := by
  have hr := U.pos
  have ht := one_le_rpow U.one U.small.le
  have hv := U.vp
  have hx : (R^ξ*V)^(numSteps R H d+1) ≤ (R^ξ*V)^6 :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ht U.vlow) (Nat.succ_le_iff.mpr he)
  refine (stops he).le.trans ?_
  rw [show R*H = R^2 * (R^ξ*V) by rw [U.band,rpow_add hr,rpow_one]; ring,
    mul_pow]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  rw [mul_pow,←pow_mul,Nat.mul_add,pow_add]
  ring

theorem intermediate (hd : 1 ≤ (d:ℝ)) (he : numSteps R H d < 6) :
    needed R V ^ 2 ≤ low R V d * R^2 * R^(2*numSteps R H d) * (R^ξ)^6 := by
  have hr := U.pos
  have hv := U.vp
  have hl := low_pos (V:=V) hr d
  apply le_of_mul_le_mul_right _ (pow_pos hv 6)
  rw [square_need U,mul_assoc,←pow_add]
  refine (low_product R V hd).trans
    ((mul_le_mul_of_nonneg_left (size_constraint U he) hl.le).trans_eq ?_)
  ring

theorem budget_square (hd : 1 ≤ (d:ℝ)) :
    needed R V ^ 2 ≤ low R V d * (min R d)^2 * R^(2*numSteps R H d) * (R^ξ)^6 := by
  have hr := U.pos
  have hv := U.vp
  have hl := low_pos (V:=V) hr d
  have ht := one_le_pow₀ (one_le_rpow U.one U.small.le) (n:=6)
  rcases le_total (d:ℝ) R with h|h
  · rw [min_eq_right h]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ U.one))
    rw [square_need U]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ U.vlow (by decide : 10 ≤ 16))
      (rpow_nonneg hr.le _)).trans ((low_product R V hd).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) hl.le))
  rw [min_eq_left h]
  rcases (length6 R H d).eq_or_lt with he|he
  · rw [he]
    refine (square_full U).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
    exact (show R^17 = R^3 * R^2 * R^(2*6) by ring).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity))
  · exact intermediate U hd he

theorem budget (hd : 1 ≤ (d:ℝ)) :
    needed R V ≤ R^(numSteps R H d) * min R d * √(low R V d) * (R^ξ)^3 := by
  have hr := U.pos
  have hl := low_pos (V:=V) hr d
  have hp := zero_lt_one.trans_le hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hl.le,←pow_mul,←pow_mul]
  simpa only [show 3*2=6 by decide,mul_comm (numSteps R H d) 2,
    mul_assoc,mul_left_comm,mul_comm] using budget_square U hd

end Conductors

end
end
end Residues
