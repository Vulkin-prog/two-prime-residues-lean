module

public import PrimeResidues.SecondError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quantity to be estimated after averaging over the crossed unit -/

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

variable [NeZero q]

def phase (k L : ℕ) (S H : ℝ) (b : ℤ) (w : (ZMod q)ˣ) (h : Octet) :=
  stdAddChar (W.A h*w.val) * ∏ i, W.factors k L S H b w h i

def correlation (k L : ℕ) (S H : ℝ) (b : ℤ) (h : Octet) :=
  (∑ w : (ZMod q)ˣ, W.phase k L S H b w h)/(q:ℂ)

def total (k L : ℕ) (S H : ℝ) (b : ℤ) :=
  ∑ h ∈ freqBox H, ‖W.correlation k L S H b h‖

theorem path_mean (k L : ℕ) (R S H : ℝ) (a b : ℤ) :
    (∑ w : (ZMod q)ˣ, W.paths k L R S H a w (W.factors k L S H b w))/(q:ℂ) =
     (∑ h ∈ freqBox H, W.amplitude k L S a h * W.correlation k L S H b h)/(R:ℂ)^8 := by
  simp only [paths,correlation,phase,←sum_div]
  rw [sum_comm,div_right_comm]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [←mul_div_assoc,mul_sum]
  simp only [mul_assoc]

variable (U : Fitted k L q R S V H ξ) (J : W.good R)
include U J

theorem mean_bound (a b : ℤ) :
    ‖(∑ w : (ZMod q)ˣ, W.paths k L R S H a w (W.factors k L S H b w))/(q:ℂ)‖ ≤
      ampCost k / V^16 * W.total k L S H b / R^8 := by
  rw [W.path_mean,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.pos,
    total,mul_sum]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum
    (fun h _ ↦ ?_))) (by positivity)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (W.amp_bound U J a h) (norm_nonneg _)

theorem exact_mean (a b : ℤ) :
    ‖(∑ w : (ZMod q)ˣ, W.value k L R b w (W.raw k L a w))/(q:ℂ)‖ ≤
      totalCost k/R^51 + ampCost k / V^16 * W.total k L S H b / R^8 := by
  have hr := U.pos
  have ht := total_pos k
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (W.mean_bound U J a b))
  rw [←sub_div,←sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀
    (Nat.cast_pos.mpr U.qp)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun w _ ↦ W.path_error U J a b w)).trans ?_)
  rw [sum_const,card_univ,card_units_eq_totient,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)

end Walk

end Smooth

end
end
end Residues
