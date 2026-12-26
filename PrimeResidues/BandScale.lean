module

public import PrimeResidues.ShortBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single degree of smoothing works for arbitrarily large moduli -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

structure Sizes (k L q : ℕ) (R S V H ξ : ℝ) : Prop where
  large : 10 ≤ R
  small : 0 < ξ
  tiny : ξ ≤ 1/1000
  many : 64 ≤ ξ*k
  vlow : 1 ≤ V
  vhigh : V ≤ R^(1/33:ℝ)
  step : S = R/V
  band : H = R^(1+ξ)*V
  modulus : R^18 ≤ q
  below : (q:ℝ)*S ≤ L
  above : (L:ℝ) ≤ 2*q*S

namespace Sizes

variable (U : Sizes k L q R S V H ξ)
include U

theorem one : 1 ≤ R := by linarith [U.large]
theorem pos : 0 < R := by linarith [U.large]
theorem vp : 0 < V := by linarith [U.vlow]
theorem sp : 0 < S := by rw [U.step]; exact div_pos U.pos U.vp
theorem qp : 0 < q := by
  exact_mod_cast lt_of_lt_of_le (pow_pos U.pos 18) U.modulus
theorem lp : 0 < L := by
  exact_mod_cast lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr U.qp) U.sp) U.below
theorem smax : S ≤ R := U.step.le.trans (div_le_self U.pos.le U.vlow)
theorem smin : R ^ (2/3:ℝ) ≤ S := by
  rw [U.step,le_div_iff₀ U.vp]
  refine (mul_le_mul_of_nonneg_left U.vhigh (rpow_nonneg U.pos.le _)).trans ?_
  rw [← rpow_add U.pos]
  exact rpow_le_self_of_one_le U.one (by norm_num)
theorem sone : 1 ≤ S :=
  (one_le_rpow U.one (by norm_num : (0:ℝ) ≤ 2/3)).trans U.smin

theorem hmin : R ≤ H := by
  rw [U.band]
  exact (show R ≤ R^(1+ξ) from (rpow_one R).symm.le.trans
    (rpow_le_rpow_of_exponent_le U.one (by linarith [U.small]))).trans
    (le_mul_of_one_le_right (rpow_nonneg U.pos.le _) U.vlow)

theorem hp : 0 < H := U.pos.trans_le U.hmin

theorem hmax : H ≤ R^2 := by
  rw [U.band]
  refine (mul_le_mul_of_nonneg_left U.vhigh (rpow_nonneg U.pos.le _)).trans ?_
  rw [←rpow_add U.pos,← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le U.one
  push_cast
  linarith [U.tiny]

theorem short : 2*H < q := by
  have he : 2*R^2 < R^3 := by
    nlinarith [mul_pos (sq_pos_of_pos U.pos) (show 0 < R-2 by linarith [U.large])]
  exact (mul_le_mul_of_nonneg_left U.hmax (by norm_num : (0:ℝ) ≤ 2)).trans_lt
    (he.trans_le ((pow_le_pow_right₀ U.one (by decide : 3 ≤ 18)).trans U.modulus))

theorem short_mul (hd : 0 < d) : 2*H < ((q*d:ℕ):ℝ) :=
  U.short.trans_le (by exact_mod_cast Nat.le_mul_of_pos_right _ hd)

end Sizes

end Smooth

end
end
end Residues
