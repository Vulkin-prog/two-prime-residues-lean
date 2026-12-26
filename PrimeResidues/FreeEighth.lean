module

public import PrimeResidues.BudgetSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An eighth moment summed over the two free neighbouring frequencies -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving Frequencies

def eighthCap (k : ℕ) (R S : ℝ) :=
  256 * width (k+2)/S * (36 * pairWeight k R S)

theorem eighth_pos (hr : 1 ≤ R) (hs : 0 < S) (k : ℕ) :
    0 < eighthCap k R S := by
  have hw : 0 < width (k+2) := by linarith [width_one (k+2)]
  have he := pairWeight_pos hr hs k
  unfold eighthCap
  positivity



variable [Fact p.Prime] [Fact r.Prime] (E : Edge q p r) {h' : ℤ}

namespace Edge

variable (U : Fitted k L q R S V H ξ) (J : Dyad R p r)
include U J

variable (hT : 8*(2*span k+3) ≤ R^(2/3:ℝ))
include hT

theorem budget_six :
    ∑ h ∈ interval H, ∑ h' ∈ interval H, E.budget k R S h h'^6 ≤
      H^2 * (36 * pairWeight k R S) := by
  have hr := U.pos
  have hw := pairWeight_pos U.one U.sp k
  have ht : p ≠ r := by
    intro he
    subst r
    exact (Fact.out : p.Prime).ne_one ((Nat.coprime_self _).mp E.distinct)
  have he : Parameters (span k) R S p r :=
    ⟨⟨Fact.out,Fact.out⟩,ht,⟨J.left,J.lmax⟩,⟨J.right,J.rmax⟩,
      by linarith [U.large],span_one _,hT,U.smin,U.smax⟩
  refine (E.free_pair hr U.hmin J.left.le J.right.le
    (fun z ↦ mapBudget k R S z ^ 6) (fun _ ↦ by positivity)).trans ?_
  have hd := (total_budget he).trans (mul_le_mul_of_nonneg_right (J.upper hr) hw.le)
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

variable [NeZero q]

theorem free_eighth (a : ℤ) (b : (ZMod q)ˣ) :
    ∑ h ∈ interval H, ∑ h' ∈ interval H, ∑ w : (ZMod q)ˣ,
      ‖E.G k L S H a h h' b w‖^8 ≤ (q:ℝ) * H^2 * eighthCap k R S := by
  have hw : 0 < width (k+2) := by linarith [width_one (k+2)]
  have hs := U.sp
  refine (sum_le_sum (fun h _ ↦ sum_le_sum (fun h' _ ↦ E.eighth U J a h h' b))).trans ?_
  simp_rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (E.budget_six U J hT) (by positivity)).trans_eq
    (by unfold eighthCap; ring)

end Edge

end Smooth

end
end
end Residues
