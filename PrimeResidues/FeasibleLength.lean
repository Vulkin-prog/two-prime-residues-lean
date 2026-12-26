module

public import PrimeResidues.PairContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The longest usable path and its elementary modulus bound -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def numSteps (R H : ℝ) (d : ℕ) :=
  Nat.findGreatest (fun j ↦ (R*H)^j ≤ d) 6

theorem length6 (R H : ℝ) (d : ℕ) : numSteps R H d ≤ 6 := Nat.findGreatest_le 6

theorem works (R H : ℝ) (hd : 1 ≤ (d:ℝ)) :
    (R*H)^(numSteps R H d) ≤ d := by
  apply Nat.findGreatest_spec (P:=fun j ↦ (R*H)^j ≤ d) (Nat.zero_le _)
  simpa only [pow_zero] using hd

theorem stops {R H : ℝ} (hd : numSteps R H d < 6) :
    (d:ℝ) < (R*H)^(numSteps R H d+1) :=
  lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun j ↦ (R*H)^j ≤ d)
    (Nat.lt_succ_self _) hd)

variable (U : Fitted k L q R S V H ξ)
include U

theorem short_scale (hm : m ≤ 6) :
    (R*H)^m ≤ R^(2*m+1) := by
  have hr := U.pos
  have hh := U.hp
  have he : R*H ≤ R^(2+ξ+1/33:ℝ) := by
    rw [U.band,rpow_add hr,rpow_add hr,rpow_add hr,rpow_one,rpow_two]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U.vhigh
      (by positivity)) hr.le).trans_eq (by ring)
  refine (pow_le_pow_left₀ (by positivity) he m).trans ?_
  rw [←rpow_mul_natCast hr.le,←rpow_natCast]
  apply rpow_le_rpow_of_exponent_le U.one
  push_cast
  have hi : (m:ℝ) ≤ 6 := by exact_mod_cast hm
  nlinarith [U.tiny,mul_le_mul_of_nonneg_right U.tiny (Nat.cast_nonneg (α:=ℝ) m)]

theorem feasible (hR : threshold 6 < R) (hd : 1 ≤ (d:ℝ)) :
    Scale R H (numSteps R H d) d :=
  ⟨(threshold_le (length6 _ _ _)).trans_lt hR,U.hmin,U.hmax,works _ _ hd⟩

theorem feasible6 (hR : threshold 6 < R) (hd : R^13 ≤ d) : Scale R H 6 d :=
  ⟨hR,U.hmin,U.hmax,(short_scale U (le_refl 6)).trans
    ((pow_le_pow_right₀ U.one (by decide : 2*6+1 ≤ 13)).trans hd)⟩

end Conductors

end
end
end Residues
