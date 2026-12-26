module

public import PrimeResidues.FirstCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean cost of one fresh prime denominator -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {c : Fin d → ZMod q} {y v : ZMod q} {z z' : Fin (d+1) → ℤ}

def step (m : ℕ) (H : ℝ) : ℝ := (6 + 9*(m:ℝ)) * H

theorem step_nonneg (m : ℕ) (hh : 0 ≤ H) : 0 ≤ step m H := by unfold step; positivity

theorem step_le (hm : k ≤ m) (hh : 0 ≤ H) : step k H ≤ step m H := by
  unfold step
  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_le (α:=ℝ)).mpr hm]) hh

theorem prime_budget (hs : Scale R H m q) (hl : Labels S R q)
    {T : Finset ℕ} (ht : T ⊆ S) (hc : T.card ≤ 3*m) :
    (∑ p ∈ S, (3*H/R + if p ∈ T then 3*H else 0)) ≤ step m H := by
  rw [sum_add_distrib,←sum_filter,sum_const,
    show S.filter (· ∈ T) = T by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun h ↦ ht h),
    sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hr := hs.rpos
  have hh := hs.hpos
  have ht' : (T.card:ℝ) ≤ 3*m := by exact_mod_cast hc
  refine (add_le_add (mul_le_mul_of_nonneg_right (hl.card hr.le) (by positivity))
    (mul_le_mul_of_nonneg_right ht' (by positivity))).trans_eq ?_
  unfold step; field_simp; ring

theorem fresh [NeZero q] (hs : Scale R H (d+1) q) (hl : Labels S R q)
    (hv : IsUnit v) (c : Fin d → ZMod q) :
    ∑ p ∈ S, (peak H (extend p v c):ℝ) ≤ (peak H c:ℝ) * step (d+1) H := by
  obtain ⟨T,ht,hc,h⟩ := first_rare hs hl hv c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_budget hs hl ht hc) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨y,_,he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun y ↦ (fiber H (extend p v c) y).card)
  rw [peak,he]
  refine (Nat.cast_le.mpr (fiber_step hs.hpos.le p v y c)).trans ?_
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := hs.hpos
  have hr := hs.rpos
  have ha (a) (ha : a ∈ first p H v c y) := first_bound hh.le ha
  split
  · have hb := class_count (R:=1) zero_lt_one (hs.one.le.trans hs.low)
      (t:=1) (by norm_num) _ ha (fun _ _ _ _ ↦ by simp)
    rw [div_one] at hb
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  · rename_i h'
    rw [add_zero]
    exact class_count hr hs.low (hl p hp).2.1.le _ ha (h p hp h' y)


end Frequencies

end
end
end Residues
