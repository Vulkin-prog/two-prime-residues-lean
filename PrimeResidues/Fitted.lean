module

public import PrimeResidues.WindowControl
public import PrimeResidues.UnitEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common scale for all distinct pairs of primes -/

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

structure Dyad (R : ℝ) (p r : ℕ) : Prop where
  left : R < p
  lmax : (p:ℝ) ≤ 2*R
  right : R < r
  rmax : (r:ℝ) ≤ 2*R

theorem Dyad.lower (h : Dyad R p r) (hr : 0 < R) : R^2 ≤ ((p*r:ℕ):ℝ) := by
  rw [Nat.cast_mul,sq]
  exact mul_le_mul h.left.le h.right.le hr.le (Nat.cast_nonneg _)

theorem Dyad.upper (h : Dyad R p r) (hr : 0 < R) : ((p*r:ℕ):ℝ) ≤ 4*R^2 := by
  rw [Nat.cast_mul]
  exact (mul_le_mul h.lmax h.rmax (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

structure Fitted (k L q : ℕ) (R S V H ξ : ℝ) : Prop extends Sizes k L q R S V H ξ where
  room : width (k+2) < R
  tail_small : 16*tailCost k ≤ R

namespace Fitted

variable (U : Fitted k L q R S V H ξ)
include U

theorem unit_error : 1/R^60 ≤ 1/R :=
  one_div_le_one_div_of_le U.pos (le_self_pow₀ U.one (by decide : 60 ≠ 0))

theorem sqrt_ratio (hd : R^2 ≤ d) : 16 * √(d:ℝ) / d ≤ 16 / R := by
  have hr := U.pos
  have hd' := (sq_pos_of_pos hr).trans_le hd
  have he := (le_sqrt (by positivity) (by positivity)).mpr hd
  apply (div_le_div_iff₀ hd' hr).mpr
  nlinarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg (d:ℝ)),Real.sq_sqrt hd'.le]

theorem beta_estimate [NeZero d] (a v : ℤ)
    (hf : ∀ t, ‖hat f t‖ ≤ 16 * √(d:ℝ)) (hd : R^2 ≤ d) :
    ‖beta k L q S a f v‖ ≤ 16 * peakCost k / R := by
  refine (beta_le hf ..).trans ?_
  exact (mul_le_mul (gamma_le U.qp U.sp U.above _ _ _ _) (U.sqrt_ratio hd)
    (by positivity) (peakCost_pos k).le).trans_eq (by ring)

theorem error [NeZero q] [NeZero d] [NeZero (q*d)] (hc : q.Coprime d)
    (hd : R^2 ≤ d) (hu : (d:ℝ) ≤ 4*R^2)
    (a : ℤ) (w : ZMod q) (hf : ∀ t, ‖hat f t‖ ≤ 16 * √(d:ℝ)) :
    ‖samples (k+2) L a w f / S - Smooth.band k L S H a w f‖ ≤ 1/R^60 := by
  have hr := U.pos
  have ht := tailCost_pos k
  refine (U.toSizes.approximation hc hu a w hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (U.sqrt_ratio hd) (by positivity)).trans ?_
  field_simp
  nlinarith [U.tail_small]

end Fitted

end Smooth

end
end
end Residues
