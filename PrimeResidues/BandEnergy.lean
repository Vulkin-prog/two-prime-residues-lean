module

public import PrimeResidues.FiniteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy of a window and its retained complete transforms -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Frequencies
variable {B : ℝ} {f : ZMod d → ℂ}

theorem cover_count (k L : ℕ) (a : ℤ) : (cover k L a).card = (2*k+5)*L := by
  rw [cover,Int.card_Ico,show a+5*(L:ℤ)+k*L-(a-(k:ℤ)*L) = (((2*k+5)*L:ℕ):ℤ)
    by push_cast; ring]
  exact Int.toNat_natCast _

namespace Sizes

variable (U : Sizes k L q R S V H ξ)
include U

theorem width_bound (a : ℤ) : Repeats.Width (cover (k+2) L a) (width (k+2)*q*S) := by
  rw [mul_assoc]
  exact cover_width a (by rw [←mul_assoc]; exact U.above) _

theorem cover_bound (a : ℤ) : ((cover (k+2) L a).card:ℝ) ≤ width (k+2)*q*S := by
  rw [cover_count]
  push_cast
  exact (mul_le_mul_of_nonneg_left U.above (by positivity)).trans_eq (by unfold width; push_cast; ring)

variable [NeZero d] [NeZero (q*d)]

theorem gamma_energy (hw : width (k+2) < R) (hd : R^2 ≤ d) (a : ℤ) :
    ∑ h ∈ interval H, ‖gamma k L q d S a h‖^2 ≤ width (k+2)*d/S := by
  have hr := U.pos
  have hs := U.sp
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr U.qp
  have hm : width (k+2)*q*S < ((q*d:ℕ):ℝ) := by
    rw [Nat.cast_mul,mul_comm (width _),mul_assoc]
    apply mul_lt_mul_of_pos_left _ hq
    exact (mul_lt_mul_of_pos_right hw hs).trans_le
      ((mul_le_mul_of_nonneg_left U.smax hr.le).trans (by rwa [←sq]))
  simp_rw [gamma_norm hs.le,div_pow]
  rw [←sum_div,div_le_iff₀ (by positivity)]
  have he := transform_energy (U.width_bound a) hm
  refine (sum_le_sum_of_subset_of_nonneg (retained U.hp.le (U.short_mul (NeZero.pos d)))
    (fun _ _ _ ↦ sq_nonneg _)).trans (he.trans ?_)
  refine (mul_le_mul_of_nonneg_left (U.cover_bound a) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp

theorem beta_energy (hw : width (k+2) < R) (hd : R^2 ≤ d) (a : ℤ)
    (hf : ∀ v, ‖hat f v‖ ≤ 16 * √(d:ℝ)) :
    ∑ h ∈ interval H, ‖beta k L q S a f h‖^2 ≤ 256 * width (k+2)/S := by
  have hs := U.sp
  have he := U.gamma_energy hw hd a
  refine (sum_le_sum (s:=interval H) (fun h _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (beta_le hf k L q S a h) 2)).trans ?_
  simp_rw [mul_pow]
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hdpos : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp
  norm_num

end Sizes

end Smooth

end
end
end Residues
