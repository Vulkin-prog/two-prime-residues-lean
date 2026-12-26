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

theorem low_product (R : ℝ) (hd : 1 ≤ (d:ℝ)) : R^18 ≤ low R d * d :=
  (div_le_iff₀ (zero_lt_one.trans_le hd)).mp (le_max_right _ _)

variable (U : Fitted k L q R S V H ξ)
include U

theorem budget_square (hd : 1 ≤ (d:ℝ)) :
    R^17 ≤ low R d * (min R d)^2 * R^(2*numSteps R H d) := by
  have hr := U.pos
  have hl := low_pos hr d
  have ht := low_product R hd
  rcases le_total (d:ℝ) R with h|h
  · rw [min_eq_right h]
    refine (pow_le_pow_right₀ U.one (by decide : 17 ≤ 18)).trans
      (ht.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ U.one))))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) hl.le
  rw [min_eq_left h]
  rcases (length6 R H d).eq_or_lt with he|he
  · rw [he]
    exact (show R^17 = R^3 * R^2 * R^(2*6) by ring).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity))
  · have hm := (stops he).le.trans (short_scale U (Nat.succ_le_iff.mpr he))
    have hc := ht.trans (mul_le_mul_of_nonneg_left hm hl.le)
    apply le_of_mul_le_mul_right _ hr
    refine le_trans (le_of_eq (show R^17 * R = R^18 by ring)) (hc.trans_eq ?_)
    rw [show 2*(numSteps R H d+1)+1 = 2+2*numSteps R H d+1 by omega,
      pow_succ,pow_add]
    ring

theorem budget (hd : 1 ≤ (d:ℝ)) :
    R^8 * √R ≤ R^(numSteps R H d) * min R d * √(low R d) := by
  have hr := U.pos
  have hl := low_pos hr d
  have hp := zero_lt_one.trans_le hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hr.le,sq_sqrt hl.le,←pow_mul,←pow_mul]
  simpa only [show 8*2=16 by decide,show R^16*R=R^17 by ring,
    mul_comm (numSteps R H d) 2,mul_assoc,mul_left_comm,mul_comm] using budget_square U hd

end Conductors

end
end
end Residues
