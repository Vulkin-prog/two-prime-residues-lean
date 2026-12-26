module

public import PrimeResidues.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized tail and a short approximation for any periodic function -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

namespace Sizes

variable (U : Sizes k L q R S V H ξ)
include U

theorem ratio (hd : (d:ℝ) ≤ 4*R^2) :
    (d:ℝ)/S/H ≤ 4/R^ξ := by
  have hr := U.pos
  have hv := U.vp
  rw [U.step,U.band,rpow_add hr, rpow_one]
  field_simp
  nlinarith

theorem k_decay (hd : (d:ℝ) ≤ 4*R^2) :
    ((d:ℝ)/S/H)^k ≤ (4:ℝ)^k/R^64 := by
  have hs := U.sp
  have hh := U.hp
  have hr := U.pos
  refine (pow_le_pow_left₀ (by positivity) (U.ratio hd) k).trans ?_
  rw [div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [←rpow_mul_natCast hr.le,←rpow_natCast]
  apply rpow_le_rpow_of_exponent_le U.one
  exact_mod_cast U.many

variable [NeZero q] [NeZero d] [NeZero (q*d)] {B : ℝ} {f : ZMod d → ℂ}

theorem tail (a : ℤ) (hd : (d:ℝ) ≤ 4*R^2) :
    ∑ h ∈ discarded (q*d) H, ‖gamma k L q d S a h‖ ≤ tailCost k / R^60 := by
  have hs := U.sp
  have hh := U.hp
  have hr := U.pos
  have hq := U.qp
  have hc : ((d:ℝ)/S)^2 ≤ (4*R^2)^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_self (by positivity) U.sone).trans hd) 2
  simp_rw [gamma_norm hs.le]
  rw [←sum_div,div_le_iff₀ (by positivity)]
  refine (tail_sum k a U.lp hs U.below hh).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left U.above (by positivity : 0 ≤ (k:ℝ)+7)
  have h₂ := mul_le_mul h₁ (U.k_decay hd) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h₂ hc (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold tailCost
  field_simp
  ring

theorem approximation (hc : q.Coprime d) (hd : (d:ℝ) ≤ 4*R^2)
    (a : ℤ) (w : ZMod q) (hb : ∀ v, ‖hat f v‖ ≤ B) :
    ‖samples (k+2) L a w f / S - Smooth.band k L S H a w f‖ ≤
      tailCost k / R^60 * (B/d) := by
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  exact (error_band hc k L S a w hb U.hp.le (U.short_mul (NeZero.pos _))).trans
    (mul_le_mul_of_nonneg_right (U.tail a hd) (by positivity))

end Sizes

end Smooth

end
end
end Residues
