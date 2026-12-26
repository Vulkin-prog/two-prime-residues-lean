module

public import PrimeResidues.FirstPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform V savings before either conductor estimate -/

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

def ampCost (k : ℕ) := peakCost k ^ 8

theorem amp_one (k : ℕ) : 1 ≤ ampCost k := by
  apply one_le_pow₀
  unfold peakCost
  linarith [Nat.cast_nonneg (α:=ℝ) k]

variable (U : Fitted k L q R S V H ξ) (J : W.good R)
include U J

theorem amp_bound (a : ℤ) (h : Octet) :
    ‖W.amplitude k L S a h‖ ≤ ampCost k / V^16 := by
  have hr := U.pos
  have hs := U.sp
  have hv := U.vp
  have hk := peakCost_pos k
  have he (i : Pos) :
      ‖W.pref k L S a i (h i) * (S:ℂ)‖ ≤ peakCost k / V^2 := by
    have hd : R^2 ≤ (W.modulus i:ℝ) := (W.dyad J _ _).lower hr
    rw [pref,norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr) hd) hs.le).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gamma_le U.qp hs U.above k (W.modulus i) a (h i)) hs.le)
      (sq_nonneg _)) hs.le).trans_eq ?_
    rw [U.step]
    field_simp
  refine (Finset.norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ he i)).trans_eq ?_)
  rw [prod_const,card_univ,show Fintype.card Pos = 8 from rfl,div_pow,←pow_mul]
  rfl

theorem amp_crude (a : ℤ) (h : Octet) : ‖W.amplitude k L S a h‖ ≤ ampCost k :=
  (W.amp_bound U J a h).trans (div_le_self (zero_le_one.trans (amp_one _)) (one_le_pow₀ U.vlow))

end Walk

end Smooth

end
end
end Residues
