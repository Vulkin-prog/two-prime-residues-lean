module

public import PrimeResidues.CoprimeFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncation of the exact progression formula -/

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

def gamma (k L q d : ℕ) (S : ℝ) (a h : ℤ) :=
  transform (k+2) L (q*d) a h / ((q:ℂ)*S)

def beta [NeZero d] (k L q : ℕ) (S : ℝ) (a : ℤ) (f : ZMod d → ℂ) (h : ℤ) :=
  gamma k L q d S a h * hat f ((h:ZMod d)*(q:ZMod d)⁻¹) / d

def band [NeZero q] [NeZero d] (k L : ℕ) (S H : ℝ) (a : ℤ)
    (w : ZMod q) (f : ZMod d → ℂ) :=
  ∑ h ∈ interval H, beta k L q S a f h * carry d h w

def peakCost (k : ℕ) : ℝ := 2*((k:ℝ)+7)
def tailCost (k : ℕ) : ℝ := 128*((k:ℝ)+7)*4^k

theorem peakCost_pos (k : ℕ) : 0 < peakCost k := by unfold peakCost; positivity
theorem tailCost_pos (k : ℕ) : 0 < tailCost k := by unfold tailCost; positivity

theorem gamma_norm (hs : 0 ≤ S) (k L q d : ℕ) (a h : ℤ) :
    ‖gamma k L q d S a h‖ = ‖transform (k+2) L (q*d) a h‖ / ((q:ℝ)*S) := by
  rw [gamma,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs]

theorem gamma_le (hq : 0 < q) (hs : 0 < S) (hl : (L:ℝ) ≤ 2*q*S)
    (k d : ℕ) (a h : ℤ) : ‖gamma k L q d S a h‖ ≤ peakCost k := by
  rw [gamma_norm hs.le,div_le_iff₀ (by positivity)]
  refine (transform_crude ..).trans ?_
  push_cast
  unfold peakCost
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)

variable [NeZero q] [NeZero d] [NeZero (q*d)]

omit [NeZero q] [NeZero (q*d)] in
theorem beta_le (hb : ∀ v, ‖hat f v‖ ≤ B) (k L q : ℕ) (S : ℝ) (a h : ℤ) :
    ‖beta k L q S a f h‖ ≤ ‖gamma k L q d S a h‖ * (B/d) := by
  rw [beta,norm_div,Complex.norm_natCast,norm_mul,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    (by positivity)

theorem normalized_samples (hc : q.Coprime d) (k L : ℕ) (S : ℝ) (a : ℤ)
    (w : ZMod q) (f : ZMod d → ℂ) :
    samples (k+2) L a w f / S =
    ∑ h ∈ reps (q*d), beta k L q S a f h * carry d h w := by
  rw [finite_poisson hc]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun h _ ↦ ?_
  simp only [beta,gamma,Nat.cast_mul,mul_inv,div_eq_mul_inv]
  ring

theorem error_band (hc : q.Coprime d) (k L : ℕ) (S : ℝ) (a : ℤ)
    (w : ZMod q) (hb : ∀ v, ‖hat f v‖ ≤ B) (hH : 0 ≤ H) (hd : 2*H < ((q*d:ℕ):ℝ)) :
    ‖samples (k+2) L a w f / S - band k L S H a w f‖ ≤
      (∑ h ∈ discarded (q*d) H, ‖gamma k L q d S a h‖) * (B/d) := by
  rw [normalized_samples hc,band,←sum_sdiff_eq_sub (retained hH hd),sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum (fun h _ ↦ ?_))
  rw [norm_mul,carry,AddChar.norm_apply,mul_one]
  exact beta_le hb _ _ _ _ _ _


end Smooth

end
end
end Residues
