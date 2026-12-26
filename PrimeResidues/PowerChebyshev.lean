module

public import PrimeResidues.MertensRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Chebyshev bound with the full logarithm of each prime power -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

open Chebyshev

def powerLog (m : ℕ) := if IsPrimePow m then log (m:ℝ) else 0
theorem powerLog_nonneg (m : ℕ) : 0 ≤ powerLog m := by
  unfold powerLog
  split
  · exact log_natCast_nonneg _
  · exact le_rfl

theorem powerLog_le (hx : 1 ≤ X) (hm : m ∈ Ioc 0 ⌊X⌋₊) :
    powerLog m ≤ (if m.Prime then log (m:ℝ) else 0) +
      (log X / log 2) * (Λ m - (if m.Prime then log (m:ℝ) else 0)) := by
  have he := log_nonneg hx
  have hh := l2
  by_cases hp : m.Prime
  · simp [powerLog, hp,hp.isPrimePow,ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [ite_eq_right hp,zero_add,sub_zero]
  have h0 := ArithmeticFunction.vonMangoldt_nonneg (n:=m)
  unfold powerLog
  split
  · rename_i h
    have hu : log 2 ≤ Λ m := by
      rw [ArithmeticFunction.vonMangoldt_apply,ite_eq_left h]
      exact log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime h.ne_one).two_le)
    have hm' := log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hm).1)
      ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp (mem_Ioc.mp hm).2)
    exact hm'.trans (le_trans (div_mul_cancel₀ _ hh.ne').symm.le
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  · positivity

theorem log_square (hx : 1 ≤ X) : (log X)^2 ≤ 16 * √X := by
  have hx0 : 0 ≤ X := by linarith
  have h := pow_le_pow_left₀ (log_nonneg hx)
    (log_le_rpow_div hx0 (show (0:ℝ)<1/4 by norm_num)) 2
  rw [div_pow,← Real.rpow_mul_natCast hx0] at h
  rw [Real.sqrt_eq_rpow]
  norm_num at h ⊢
  linarith

def chebC := log 4 + 32/log 2
theorem chebC_pos : 0 < chebC := by
  have := l2; have := log_pos (by norm_num : (1:ℝ)<4); unfold chebC; positivity

theorem powers_le (hx : 1 ≤ X) :
    ∑ m ∈ Ioc 0 ⌊X⌋₊, powerLog m ≤ chebC * X := by
  have he := sum_le_sum (fun m h ↦ powerLog_le hx (m:=m) h)
  rw [sum_add_distrib,←sum_filter,←mul_sum,sum_sub_distrib,←sum_filter,
    ←Chebyshev.theta,←Chebyshev.psi] at he
  have hl := log_nonneg hx
  have ht := l2
  have hx0 : 0 ≤ X := by linarith
  refine he.trans (le_trans (add_le_add (theta_le_log4_mul_x hx0)
    (mul_le_mul_of_nonneg_left (psi_sub_theta_le hx) (by positivity))) ?_)
  unfold chebC
  rw [add_mul]
  apply add_le_add_right
  have h := mul_le_mul_of_nonneg_left (log_square hx) (sqrt_nonneg X)
  rw [←mul_assoc, mul_comm (√X) 16,mul_assoc,←pow_two,sq_sqrt hx0] at h
  field_simp
  linarith


end Omitted

end
end
end Residues
