module

public import PrimeResidues.ConductorBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum the large-conductor estimate over labels and both frequency boxes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def maxCost := ∑ m ∈ range 7, pathCost m

theorem cost_le (hm : m ≤ 6) : pathCost m ≤ maxCost :=
  single_le_sum (f:=pathCost) (fun j _ ↦ (pathCost_pos j).le) (mem_range.mpr (by omega : m < 7))

theorem max_pos : 0 < maxCost := (pathCost_pos 6).trans_le (cost_le le_rfl)

def largeBudget (k : ℕ) (R V H ξ ε C : ℝ) :=
  maxCost * (3*H)^16 * secondWeight k R * (C*R^(18*ε)) * (R^ξ)^3 / needed R V

theorem largeBudget_pos (hr : 0 < R) (hv : 0 < V) (hh : 0 < H) (hc : 1 ≤ C) (k : ℕ) (ε : ℝ) :
    0 < largeBudget k R V H ξ ε C := by
  have hp := max_pos
  have hn := needed_pos hr hv
  have hk := peakCost_pos k
  have := zero_lt_one.trans_le hc
  unfold largeBudget secondWeight
  positivity

theorem budget_product (U : Fitted k L q R S V H ξ)
    (hd : 1 ≤ (d:ℝ)) (hc : 1 ≤ C) (ε : ℝ) :
    pathCost (numSteps R H d) * (3*H)^8 / R^(numSteps R H d) * R^8 *
      (secondWeight k R * ((3*H)^8 / min R d * loss R V ε C d)) ≤
      R^8 * largeBudget k R V H ξ ε C := by
  have hr := U.pos
  have hh := U.hp
  have hp := zero_lt_one.trans_le hd
  have hl := low_pos (V:=V) hr d
  have hn := needed_pos hr U.vp
  have hw := loss_nonneg V hr hc ε d
  have hs : 0 ≤ secondWeight k R := by unfold secondWeight; positivity
  have hm := max_pos
  have hc' := zero_lt_one.trans_le hc
  unfold largeBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (budget U hd)) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_le (length6 _ _ _)) (by positivity)) (by positivity))
    (by positivity)) (by positivity)).trans_eq ?_
  unfold loss
  field_simp


variable (D₀ : Data q) (hl : Labels D₀.primes R q) (hd : d ∣ q)

variable [NeZero d]

theorem large_sum (U : Fitted k L q R S V H ξ) (hR : threshold 6 < R)
    (hd : d ∣ q) (hp : 1 ≤ (d:ℝ)) (hc : 1 ≤ C) (ε : ℝ) :
    (∑ t : Lists D₀, largeTerm (walkOf D₀ hl t) k R V H ε C d) ≤
      R^8 * largeBudget k R V H ξ ε C := by
  have hr := U.pos
  have hh := U.hp
  have hw := loss_nonneg V hr hc ε d
  have hs : 0 ≤ secondWeight k R := by unfold secondWeight; positivity
  have := zero_lt_one.trans_le hp
  have ha := countA D₀ hl hd (length6 R H d) (feasible U hR hp)
  refine le_trans ?_ (budget_product U hp hc ε)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [sum_mul]
  exact sum_le_sum (fun t _ ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (countB (walkOf D₀ hl t) U.one U.hmin hd) hw) hs) (Nat.cast_nonneg _))

end Conductors

end
end
end Residues
