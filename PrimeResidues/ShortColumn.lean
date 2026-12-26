module

public import PrimeResidues.EightErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common entrywise approximation for each of the eight columns -/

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

theorem center_crude [Fact p.Prime] (u : (ZMod p)ˣ) (z x : ℤ) :
    ‖center u z x‖ ≤ 2 := by
  rw [center_cast,Complex.norm_real,Real.norm_eq_abs]
  refine (kernel_le u Fact.out z x).trans ?_
  have h := two (p:=p)
  have he : 2/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)
  split <;> linarith

theorem test_crude (i : Pos) (m : Octet) (z : ZMod (W.modulus i)) :
    ‖W.test i m z‖ ≤ 4 := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
  rw [test,column,pair_int,norm_mul]
  exact (mul_le_mul (center_crude _ _ _) (center_crude _ _ _) (norm_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

variable [NeZero q]

def shortCol (k L : ℕ) (S H : ℝ) (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :=
  (S:ℂ)*band k L S H a (W.loc w i) (W.test i m)

variable (U : Fitted k L q R S V H ξ) (J : W.good R)
include U

theorem raw_crude (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :
    ‖W.raw k L a w m i‖ ≤ 4*span k*S := by
  have he := crude_sample U.toSizes (by norm_num) (W.test_crude i m) a (W.loc w i)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.sp,div_le_iff₀ U.sp] at he
  rw [mul_comm (4:ℝ)]
  exact he

include J

theorem close_column (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :
    ‖W.raw k L a w m i - W.shortCol k L S H a w m i‖ ≤ S*(1/R^60) := by
  have hr := U.pos
  have hs := U.sp
  have hj := W.dyad J (i-1) (i+1)
  have he := U.error (W.mod_base i) (hj.lower hr) (hj.upper hr) a (W.loc w i)
    (show ∀ v, ‖hat (W.test i m) v‖ ≤ 16 * √(W.modulus i:ℝ) from fun v ↦
      (column_bound ..).trans (by
        have hn := Real.one_le_sqrt.mpr (U.one.trans ((le_self_pow₀ U.one (by decide : 2 ≠ 0)).trans
          (hj.lower hr)))
        linarith))
  unfold raw shortCol
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he hs.le)
  conv_rhs => lhs; rw [←abs_of_pos hs, ← Real.norm_eq_abs, ←Complex.norm_real]
  rw [← norm_mul,mul_sub,mul_div_cancel₀ _ (by exact_mod_cast hs.ne')]

theorem short_crude (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :
    ‖W.shortCol k L S H a w m i‖ ≤ 5*span k*S := by
  have h := W.close_column U J a w m i
  rw [norm_sub_rev] at h
  have he : 1/R^60 ≤ span k := U.unit_error.trans ((one_div_le_one_div_of_le zero_lt_one
    U.one).trans (by linarith [span_one k]))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h.trans
    (mul_le_mul_of_nonneg_left he U.sp.le)) (W.raw_crude U a w m i)).trans_eq (by ring))

end Walk

end Smooth

end
end
end Residues
