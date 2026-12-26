module

public import PrimeResidues.PowerAllowance
public import PrimeResidues.TraceEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The final distinct trace bound at any prescribed positive loss -/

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

def cSmall (k : ℕ) (C ξ : ℝ) :=
  ampCost k * C * smallConstant k * (1+1/ξ)

def cLarge (k : ℕ) (C : ℝ) := ampCost k * C^2 * largeConstant k

def cTrace (k : ℕ) (C ξ : ℝ) := 2^8*totalCost k + (cSmall k C ξ + cLarge k C)

theorem c_trace_pos (hk : 1 ≤ C) (ht : 0 < ξ) (k : ℕ) : 0 < cTrace k C ξ := by
  have hc := zero_lt_one.trans_le hk
  have hw := zero_lt_one.trans_le (amp_one k)
  have he := small_pos k
  have hg := large_pos k
  have hp := total_pos k
  unfold cTrace cSmall cLarge
  positivity

variable (U : Fitted k L q R S V H ξ)
include U

variable (hc : 1 ≤ C) (ha : 35*ξ ≤ 16*η)
include hc ha

theorem small_rate :
    ampCost k / V^16 * (C*R^ξ*smallBudget k R S H) ≤
      cSmall k C ξ * rate R V η := by
  have hr := U.pos
  have hv := U.vp
  have hb := base_pos hr hv
  have hw := zero_lt_one.trans_le (amp_one k)
  have he := small_pos k
  have ht := zero_lt_one.trans_le hc
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (near_rate U ha)
    (by positivity : 0 ≤ ampCost k * C * smallConstant k * baseLoss R V)).trans_eq ?_)
  · rw [small_formula U,baseLoss]
    field_simp
  · unfold cSmall rate
    ring

theorem large_rate :
    ampCost k / V^16 * (C*R^ξ*largeBudget k R H ξ C) ≤
      cLarge k C * rate R V η := by
  have hr := U.pos
  have hv := U.vp
  have hw := zero_lt_one.trans_le (amp_one k)
  have he := large_pos k
  have hp : 0 ≤ cLarge k C := by unfold cLarge; positivity
  have ht := zero_lt_one.trans_le hc
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (compare_sqrt U) (compare_T U ha) (by positivity) (base_pos hr hv).le) hp)
  rw [large_formula U,cLarge]
  field_simp

theorem trace_rate : traceBudget k R S V H ξ C ≤ cTrace k C ξ * rate R V η := by
  have hr := U.pos
  have hw := total_pos k
  have ht : 0 ≤ η := by linarith [U.small]
  have hl : 1/ R^43 ≤ rate R V η := by
    refine le_trans (one_div_le_one_div_of_le (sqrt_pos_of_pos hr) ?_) (one_rate U ht)
    rw [sqrt_eq_rpow,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le U.one (by norm_num)
  rw [traceBudget,cTrace,add_mul,add_mul (cSmall ..),mul_add,mul_add]
  refine add_le_add ?_ (add_le_add (small_rate U hc ha) (large_rate U hc ha))
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 2^8*totalCost k)

end Conductors

end
end
end Residues
