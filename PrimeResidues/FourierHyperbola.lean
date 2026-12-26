module

public import PrimeResidues.FourierIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete hyperbola sum with one unrestricted frequency -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

variable [NeZero q]

def complete (a : (ZMod q)ˣ) (h k : ZMod q) :=
  ∑ x : (ZMod q)ˣ, phase h (x⁻¹).val * phase k (a*x).val

theorem complete_zero (a : (ZMod q)ˣ) : complete a 0 0 = (q.totient:ℂ) := by
  simp [complete,phase,AddChar.map_zero_eq_one,ZMod.card_units_eq_totient]

theorem complete_swap (a : (ZMod q)ˣ) (h k : ZMod q) : complete a h k = complete a k h := by
  let e := (Equiv.mulLeft a).trans (Equiv.inv _)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have he : e x = (a*x)⁻¹ := rfl
  rw [he,inv_inv, show a*(a*x)⁻¹ = x⁻¹ by simp [mul_comm],mul_comm]

def weil (q : ℕ) := (q.divisors.card:ℝ) * √q

theorem complete_le (a : (ZMod q)ˣ) (h k : ZMod q) :
    ‖complete a h k‖ ≤ weil q * √(q.gcd h.val:ℝ) := by
  have he : complete a h k = Kl.K q (-(h.val:ℤ)) (((-(k*a.val)).val):ℤ) := by
    unfold complete Kl.K kloostermanUnitSum
    refine sum_congr rfl fun x _ => ?_
    rw [phase,phase,← AddChar.map_add_eq_mul, Int.cast_neg,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Units.val_mul]
    congr 1
    ring
  rw [he]
  simpa only [ng, Int.natAbs_neg, Int.natAbs_natCast, weil] using
    Kl.with_gcd q (-(h.val:ℤ)) (((-(k*a.val)).val):ℤ)

def mode (U V : ℕ) (a : (ZMod q)ˣ) (h k : ZMod q) :=
  coeff U h * coeff V k * complete a h k

theorem mode_swap (U V : ℕ) (a : (ZMod q)ˣ) (h k : ZMod q) :
    mode U V a h k = mode V U a k h := by
  rw [mode,mode,complete_swap,mul_comm (coeff U h)]

theorem mode_nonzero (U V : ℕ) (a : (ZMod q)ˣ) {h : ZMod q} (hh : h ≠ 0) (k : ZMod q) :
    ‖mode U V a h k‖ ≤ fee h * ‖coeff V k‖ * weil q := by
  rw [mode,norm_mul,norm_mul,fee,ite_eq_right hh]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (coeff_nonzero U hh) (norm_nonneg _))
    (complete_le a h k) (norm_nonneg _)
      (mul_nonneg (Cut.weight_pos _).le (norm_nonneg _))).trans_eq ?_
  ring


end Hyperbola

end
end
end Residues
