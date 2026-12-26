module

public import PrimeResidues.ListAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small conductor contribution after summing all injective lists -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def smallBudget (k : ℕ) (R S H : ℝ) :=
  8 * pathCost 6 * (H/R)^6 * H^2 * eighthCap k R S

theorem smallBudget_pos (hr : 1 ≤ R) (hs : 0 < S) (hh : 0 < H) (k : ℕ) :
    0 < smallBudget k R S H := by
  have hp := pathCost_pos 6
  have he := eighth_pos hr hs k
  have := zero_lt_one.trans_le hr
  unfold smallBudget
  positivity

variable (D₀ : Data q) (hl : Labels D₀.primes R q) (hd : d ∣ q)

variable [NeZero q] [NeZero d] (U : Fitted k L q R S V H ξ)
    (hT : 8*(2*span k+3) ≤ R^(2/3:ℝ))
include U hT

theorem sum_moment (t : Lists D₀) (i : Pos) (b : ℤ) :
    ∑ x ∈ interval H, ∑ y ∈ interval H, localMoment (walkOf D₀ hl t) k L S H b i x y ≤
    H^2 * eighthCap k R S := by
  let W := walkOf D₀ hl t
  have h := walk_good D₀ hl t
  simp only [localMoment,←sum_div]
  rw [div_le_iff₀ (Nat.cast_pos.mpr U.qp),mul_comm _ (q:ℝ),← mul_assoc]
  exact (W.edge i).free_eighth U (W.dyad h i (i+1)) hT b _

theorem constrained (i : Pos) (b : ℤ) (hs : Scale R H 6 d) (hv : d ∣ q) :
    ∑ t : Lists D₀, ∑ h ∈ aSet (walkOf D₀ hl t) H d,
      localMoment (walkOf D₀ hl t) k L S H b i (h i) (h (i+1)) ≤
      pathCost 6 * (H/R)^6 * R^8 * (H^2 * eighthCap k R S) := by
  have he := eighth_pos U.one U.sp k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (average_peak D₀ hl hv (by decide : 6 ≤ 6) i hs) (by positivity))
  rw [sum_mul]
  exact sum_le_sum (fun t _ ↦
    (six_internal D₀ hl hv i t H (localMoment (walkOf D₀ hl t) k L S H b i)
      (moment_nonneg _ _ _ _ _ _ _)).trans (mul_le_mul_of_nonneg_left
        (sum_moment D₀ hl U hT t i b) (Nat.cast_nonneg _)))

theorem small_sum (b : ℤ) (hs : Scale R H 6 d) (hv : d ∣ q) :
    ∑ t : Lists D₀, smallTerm (walkOf D₀ hl t) k L R S H b d ≤
      R^8 * smallBudget k R S H := by
  by_cases hh : R^13 ≤ d
  · simp only [smallTerm,ite_eq_left hh]
    rw [sum_comm]
    refine (sum_le_sum (fun i _ ↦ constrained D₀ hl U hT i b hs hv)).trans_eq ?_
    rw [sum_const,card_univ,show Fintype.card Pos = 8 from rfl,nsmul_eq_mul]
    unfold smallBudget
    push_cast
    ring
  · simp only [smallTerm,ite_eq_right hh,sum_const_zero]
    exact mul_nonneg (by positivity) (smallBudget_pos U.one U.sp U.hp k).le

end Conductors

end
end
end Residues
