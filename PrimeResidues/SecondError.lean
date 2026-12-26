module

public import PrimeResidues.PathAmplitude
public import PrimeResidues.FirstError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replacing every remaining progression by a short sum -/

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

def secondCost (k : ℕ) := 3^8 * ampCost k * 8 * (5*span k)^8

def totalCost (k : ℕ) := firstCost k + secondCost k

theorem second_pos (k : ℕ) : 0 < secondCost k := by
  have hw : 0 < span k := by linarith [span_one k]
  have hc : 0 < ampCost k := zero_lt_one.trans_le (amp_one _)
  unfold secondCost
  positivity

theorem total_pos (k : ℕ) : 0 < totalCost k := add_pos (first_pos k) (second_pos k)

variable [NeZero q] (U : Fitted k L q R S V H ξ) (J : W.good R)
include U J

theorem second_term (a b : ℤ) (w : (ZMod q)ˣ) (h : Octet) :
    ‖W.amplitude k L S a h * stdAddChar (W.A h*w.val) *
      (∏ i, W.exactFactors k L S b w h i) - W.amplitude k L S a h *
      stdAddChar (W.A h*w.val) * ∏ i, W.factors k L S H b w h i‖ ≤
      ampCost k * (8*(1/R^60)*(5*span k)^8) := by
  have hh : 1 ≤ 5*span k := by linarith [span_one k]
  have hr := U.pos
  have hl (i : Pos) : ‖W.exactFactors k L S b w h i‖ ≤ 5*span k := by
    refine (crude_sample U.toSizes (by norm_num) ((W.edge i).fn_le (h i) (h (i+1))) b
      (W.mid w i)).trans ?_
    linarith [span_one k]
  rw [←mul_sub,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
  exact mul_le_mul (W.amp_crude U J a h)
    (eight_error _ _ hh (by positivity) hl
      (fun i ↦ (W.edge i).crude U (W.dyad J i (i+1)) b (h i) (h (i+1)) (W.target i) w)
      (fun i ↦ (W.edge i).accuracy U (W.dyad J i (i+1)) b (h i) (h (i+1)) (W.target i) w))
    (norm_nonneg _) (zero_le_one.trans (amp_one _))

theorem second_error (a b : ℤ) (w : (ZMod q)ˣ) :
    ‖W.paths k L R S H a w (W.exactFactors k L S b w) -
      W.paths k L R S H a w (W.factors k L S H b w)‖ ≤ secondCost k/R^52 := by
  have hr := U.pos
  have hh := U.hp
  have hc : 0 < ampCost k := zero_lt_one.trans_le (amp_one _)
  rw [paths,paths,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,←sum_sub_distrib,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun h _ ↦ W.second_term U J a b w h)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hb := (freq_card (U.one.trans U.hmin)).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left U.hmax (by norm_num : (0:ℝ) ≤ 3)) 8)
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  unfold secondCost
  field_simp


theorem path_error (a b : ℤ) (w : (ZMod q)ˣ) :
    ‖W.value k L R b w (W.raw k L a w) -
      W.paths k L R S H a w (W.factors k L S H b w)‖ ≤ totalCost k/R^51 := by
  have he := W.first_error U J a b w
  rw [W.first_path U.sp] at he
  rw [totalCost,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((W.second_error U J a b w).trans
      (div_le_div_of_nonneg_left (second_pos k).le (pow_pos U.pos _)
        (pow_le_pow_right₀ U.one (by decide)))))

end Walk

end Smooth

end
end
end Residues
