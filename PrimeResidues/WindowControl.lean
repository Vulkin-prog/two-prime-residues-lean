module

public import PrimeResidues.Consecutive
public import PrimeResidues.BandEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling a smoothed progression by moving unsmoothed progressions -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving Repeats

variable {B : ℝ} {f : ZMod d → ℂ}

theorem sample_bound (w : ZMod q) (hl : 0 < L)
    (hc : ∀ (t : ℤ) (w : ZMod q),
      ‖∑ z ∈ progression (base k L a) w, f ((z+t:ℤ):ZMod d)‖ ≤ B) :
    ‖samples k L a w f‖ ≤ B := by
  let F (z : ℤ) := if (z:ZMod q) = w then f z else 0
  have he (t : ℤ) :
      ∑ z ∈ base k L a, F (z+t) =
      ∑ z ∈ progression (base k L a) (w-(t:ZMod q)), f ((z+t:ℤ):ZMod d) := by
    simp only [F,progression,sum_filter,Int.cast_add,eq_sub_iff_add_eq]
  have hw : samples k L a w f =
      ∑ z ∈ cover k L a, ((cutoff k L a z ^ 2:ℝ):ℂ) * F z := by
    simp only [F,samples,progression,sum_filter,mul_ite,mul_zero]
  rw [hw,shift_avg,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  simp_rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun s _ ↦ hc (offset s) (w - (offset s:ZMod q)))).trans_eq ?_)
  simp [Shifts,mul_comm]

def span (k : ℕ) := 3 * width (k+2)

theorem span_one (k : ℕ) : 1 ≤ span k := by unfold span; linarith [width_one (k+2)]

namespace Sizes

variable (U : Sizes k L q R S V H ξ)
include U

theorem count [NeZero q] (a : ℤ) (w : ZMod q) :
    ((progression (cover (k+2) L a) w).card:ℝ) ≤ span k * S :=
  progression_count U.sone (width_one _) (U.width_bound a) w

theorem base_card [NeZero q] (a : ℤ) (w : ZMod q) :
    (progression (base (k+2) L a) w).card ≤ Moving.length (span k) S := by
  have h : base (k+2) L a ⊆ cover (k+2) L a := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨hl,hu.trans_le (le_add_of_nonneg_right (by positivity))⟩
  have he := (card_le_card (filter_subset_filter (fun z : ℤ ↦ (z:ZMod q) = w) h))
  refine he.trans (Nat.le_succ_of_le (Nat.le_floor ((U.count a w).trans ?_)))
  have hp := U.sp
  nlinarith [mul_pos (by linarith [span_one k] : 0 < span k) hp]

theorem samples_g [NeZero q] [NeZero d] (hc : q.Coprime d) (a : ℤ)
    (w : ZMod q) (x : ZMod d) :
    ‖samples (k+2) L a w (g x) / S‖ ≤ normalized (span k) S (x*(q:ZMod d)⁻¹) := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.sp,normalized]
  apply div_le_div_of_nonneg_right _ U.sp.le
  exact sample_bound w U.lp (fun t w' ↦ progression_g _ _ t w' x hc (U.base_card a w'))

end Sizes

theorem compare_samples (U : Sizes k L q R S V H ξ) [NeZero q] {g : ZMod d → ℂ}
    (hB : 0 ≤ B) (hf : ∀ t, ‖f t - g t‖ ≤ B) (a : ℤ) (w : ZMod q) :
    ‖samples (k+2) L a w f / S - samples (k+2) L a w g / S‖ ≤ span k * B := by
  rw [←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.sp,div_le_iff₀ U.sp,
    samples,samples,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun _ ↦ B) (fun x _ ↦ ?_)).trans ?_)
  · rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow]
    simpa using mul_le_mul (pow_le_one₀ (abs_nonneg _) (cutoff_le (k+2) L a x) (n:=2))
      (hf (x:ZMod d)) (norm_nonneg _) zero_le_one
  · rw [sum_const,nsmul_eq_mul,mul_right_comm (span k)]
    exact mul_le_mul_of_nonneg_right (U.count a w) hB

theorem crude_sample (U : Sizes k L q R S V H ξ) [NeZero q] (hB : 0 ≤ B)
    (hf : ∀ t, ‖f t‖ ≤ B) (a : ℤ) (w : ZMod q) :
    ‖samples (k+2) L a w f / S‖ ≤ span k * B := by
  have he := compare_samples U (g:=fun _ ↦ 0) hB
    (fun t ↦ by simpa using hf t) a w (f:=f)
  simpa [samples] using he

end Smooth

end
end
end Residues
