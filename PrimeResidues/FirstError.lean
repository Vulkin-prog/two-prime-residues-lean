module

public import PrimeResidues.ShortColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first power-saving error, uniform in the unit and in the prime list -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Repeats Frequencies

namespace Walk

variable (W : Walk q)

def firstCost (k : ℕ) := span k ^ 8 * 8 * (5*span k)^8

theorem first_pos (k : ℕ) : 0 < firstCost k := by
  have hw : 0 < span k := by linarith [span_one k]
  unfold firstCost
  positivity

variable [NeZero q] (U : Fitted k L q R S V H ξ) (J : W.good R)
include U J

theorem first_error (a b : ℤ) (w : (ZMod q)ˣ) :
    ‖W.value k L R b w (W.raw k L a w) -
      W.value k L R b w (W.shortCol k L S H a w)‖ ≤ firstCost k/R^51 := by
  have hr := U.pos
  have hs := U.sp
  have hw : 0 < span k := by linarith [span_one k]
  let C := 5 * span k * R
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by linarith [span_one k]) U.one
  have he (m : Octet) :
      ‖mass k L b m * (∏ i, W.raw k L a w m i) -
        mass k L b m * ∏ i, W.shortCol k L S H a w m i‖ ≤ 8*(R*(1/R^60))*C^8 := by
    rw [←mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mass_le ..)).trans
      (eight_error _ _ hc (by positivity) ?_ ?_ ?_)
    · exact fun i ↦ (W.raw_crude U a w m i).trans (mul_le_mul
        (by linarith : 4*span k ≤ 5*span k) U.smax hs.le (by positivity))
    · exact fun i ↦ (W.short_crude U J a w m i).trans
        (mul_le_mul_of_nonneg_left U.smax (by positivity))
    · exact fun i ↦ (W.close_column U J a w m i).trans
        (mul_le_mul_of_nonneg_right U.smax (by positivity))
  rw [value,value,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,←sum_sub_distrib]
  refine div_le_of_le_mul₀ (by positivity) (div_nonneg (first_pos k).le (by positivity))
    ((norm_sum_le _ _).trans ((sum_le_sum (fun m _ ↦ he m)).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  have hb := (W.box_card U.toSizes b w).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left U.smax hw.le) 8)
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  unfold C firstCost
  field_simp


end Walk

end Smooth

end
end
end Residues
