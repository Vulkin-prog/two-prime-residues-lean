module

public import PrimeResidues.EdgeAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moments of the exact and truncated progressions for a fixed pair of frequencies -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

theorem power_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u+v)^n ≤ 2^n*(u^n+v^n) := by
  rcases le_total u v with h|h
  · refine (pow_le_pow_left₀ (by positivity) (show u+v ≤ 2*v by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · refine (pow_le_pow_left₀ (by positivity) (show u+v ≤ 2*u by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] (E : Edge q p r) {h' : ℤ}

namespace Edge

variable [NeZero q]
variable {w : (ZMod q)ˣ}

variable (U : Fitted k L q R S V H ξ) (J : Dyad R p r)
include U J

theorem average_full (a h h' : ℤ) (b : (ZMod q)ˣ) :
    ∑ w : (ZMod q)ˣ, ‖E.exactG k L S a h h' b w‖^2 ≤
      (q:ℝ) * (4*(1+256*width (k+2))/S) := by
  have hr := U.pos
  have hs := U.sp
  have he : (1/R)^2 ≤ 1/S := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le hs (U.smax.trans (le_self_pow₀ U.one (by decide)))
  have hb (w : (ZMod q)ˣ) :
      ‖E.exactG k L S a h h' b w‖^2 ≤ 4*((1/R)^2 + ‖E.G k L S H a h h' b w‖^2) := by
    have hc := (E.accuracy U J a h h' b w).trans U.unit_error
    have hd := (norm_le_norm_sub_add _ _).trans (add_le_add_left hc _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
    simpa only [show (2:ℝ)^2=4 by norm_num] using power_add
      (by positivity : 0 ≤ 1/R) (norm_nonneg (E.G k L S H a h h' b w)) 2
  refine (sum_le_sum (fun w _ ↦ hb w)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,card_units_eq_totient]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le q)) he (sq_nonneg _) (Nat.cast_nonneg _))
    (E.average U J a h h' b)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem eighth (a h h' : ℤ) (b : (ZMod q)ˣ) :
    ∑ w : (ZMod q)ˣ, ‖E.G k L S H a h h' b w‖^8 ≤
      (q:ℝ) * (256*width (k+2)/S) * E.budget k R S h h'^6 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (E.average U J a h h' b)
    (by positivity : 0 ≤ E.budget k R S h h'^6))
  rw [sum_mul]
  refine sum_le_sum fun w _ ↦ ?_
  rw [show 8 = 2+6 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (E.maximum U J a h h' b w) 6) (sq_nonneg _)
end Edge

end Smooth

end
end
end Residues
