module

public import PrimeResidues.DistinctEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponent 1/48 and the full V saving after taking the sixteenth root -/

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

def saving (R V η : ℝ) :=
  (V^33 / R)^(1/48:ℝ) * R^η

def rootRate (R V η : ℝ) := saving R V η / V

theorem saving_pos (hr : 0 < R) (hv : 0 < V) (η : ℝ) : 0 < saving R V η := by
  unfold saving
  positivity

theorem power_rate (hr : 0 < R) (hv : 0 < V) (η : ℝ) : rootRate R V η ^ 16 = rate R V η := by
  have he : ((V^33/R)^(1/48:ℝ))^16 = V^11 / R^(1/3:ℝ) := by
    rw [←rpow_mul_natCast (by positivity),show (1/48:ℝ)*(16:ℕ) = 1/3 by norm_num,
      div_rpow (by positivity) hr.le]
    congr 1
    rw [←rpow_natCast_mul hv.le,show ((33:ℕ):ℝ)*(1/3) = 11 by norm_num]
    norm_num
  rw [rootRate,saving,div_pow,mul_pow,he,←rpow_mul_natCast hr.le,
    show η*((16:ℕ):ℝ) = 16*η by push_cast; ring,rate,baseLoss,rpow_neg hr.le]
  field_simp

def traceFactor (k : ℕ) (C ξ : ℝ) :=
  1 + 2*cTrace k C ξ + errorC (blockCost (width (k+2)))

theorem repeated_pos (k : ℕ) : 0 < errorC (blockCost (width (k+2))) := by
  have hw : 0 < width (k+2) := by linarith [width_one (k+2)]
  unfold errorC blockCost
  positivity

theorem factor_one (hc : 1 ≤ C) (ht : 0 < ξ) (k : ℕ) : 1 ≤ traceFactor k C ξ := by
  unfold traceFactor
  linarith [c_trace_pos hc ht k,repeated_pos k]

theorem root_pos (hr : 0 < R) (hv : 0 < V) (η : ℝ) : 0 < rootRate R V η :=
  div_pos (saving_pos hr hv η) hv

variable (U : Fitted k L q R S V H ξ)
include U

variable (hc : 1 ≤ C) (ha : 38*ξ ≤ 16*η)
include hc ha

theorem sixteen : 2*traceBudget k R S V H ξ ξ C + errorC (blockCost (width (k+2)))/√R ≤
    (traceFactor k C ξ * rootRate R V η)^16 := by
  have hr := U.pos
  have he := one_rate U (show 0 ≤ η by linarith [U.small])
  have ht := rate_pos hr U.vp η
  rw [mul_pow,power_rate hr U.vp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (factor_one hc U.small k) (by decide : 16 ≠ 0)) ht.le)
  unfold traceFactor
  rw [add_mul,add_mul (1:ℝ),one_mul,mul_assoc (2:ℝ)]
  apply add_le_add
  · exact le_add_of_nonneg_of_le ht.le (mul_le_mul_of_nonneg_left (trace_rate U hc ha)
      (by norm_num))
  · simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left he
      (repeated_pos k).le

theorem diagonal : 1/R ≤ (traceFactor k C ξ * rootRate R V η)^2 := by
  have hr := U.pos
  have he := one_rate U (show 0 ≤ η by linarith [U.small])
  have ht := rate_pos hr U.vp η
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  rw [div_pow,one_pow,←pow_mul,show 2*8=16 by decide,mul_pow,power_rate hr U.vp]
  refine le_trans ?_ (le_mul_of_one_le_left ht.le (one_le_pow₀ (factor_one hc U.small k)))
  refine le_trans (one_div_le_one_div_of_le (sqrt_pos_of_pos hr) ?_) he
  rw [sqrt_eq_rpow,←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le U.one (by norm_num)

end Conductors

end
end
end Residues
