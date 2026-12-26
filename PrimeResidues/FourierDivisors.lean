module

public import PrimeResidues.HarmonicGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolute sum retaining the gcd in a nonprimitive frequency -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

variable [NeZero q]

def fee (h : ZMod q) := if h = 0 then 0 else
  Cut.weight h * √(q.gcd h.val : ℝ)

def half (h : ZMod q) : ℝ := (q.gcd h.val:ℝ) / h.val

theorem fee_nonneg (h : ZMod q) : 0 ≤ fee h := by
  have := Cut.weight_pos h
  unfold fee
  split <;> positivity

theorem half_sum (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, half h ≤ (q.divisors.card:ℝ) * (1 + log q) := by
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),show half (0 : ZMod q) = 0 by simp [half],
    add_zero]
  refine le_trans ?_ (harmonic_gcd q)
  refine sum_le_sum_of_injOn ZMod.val (fun _ _ _ _ he => ZMod.val_injective q he) ?_
    (fun h _ => le_rfl) (fun _ _ _ => by positivity)
  intro k hk
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).mpr (ne_of_mem_erase hh)),
    (ZMod.val_lt h).le⟩

theorem two_halves (h : ZMod q) : fee h ≤ half h + half (-h) := by
  by_cases hh : h = 0
  · simp [hh,fee,half]
  let : NeZero h := ⟨hh⟩
  have hp := Cut.weight_pos h
  have he : √(q.gcd h.val:ℝ) ≤ q.gcd h.val := by
    simpa only [FreeNumerator.ng,Int.natAbs_natCast] using FreeNumerator.sqrt_ng_le (NeZero.pos q) (h.val:ℤ)
  rw [fee,ite_eq_right hh]
  refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
  rw [half,half,ZMod.val_neg_of_ne_zero, Nat.gcd_self_sub_right (ZMod.val_lt h).le,
    Cut.weight,ite_eq_right hh,zmodFrequencyDistance,mul_comm,←div_eq_mul_inv]
  rcases min_choice h.val (q-h.val) with hm | hm
  · rw [hm]; exact le_add_of_nonneg_right (by positivity)
  · rw [hm]; exact le_add_of_nonneg_left (by positivity)

theorem fee_sum (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, fee h ≤ 2 * ((q.divisors.card:ℝ) * (1 + log q)) := by
  refine (sum_le_sum (fun h _ => two_halves h)).trans ?_
  rw [sum_add_distrib, show ∑ h : ZMod q, half (-h) = ∑ h : ZMod q, half h from
    Equiv.sum_comp (Equiv.neg _) half, two_mul]
  exact add_le_add (half_sum q) (half_sum q)


end Hyperbola

end
end
end Residues
