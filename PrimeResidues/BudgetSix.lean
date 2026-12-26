module

public import PrimeResidues.EdgeMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combine the sixth moment with the reciprocal correction on one edge -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving Frequencies

def pairCost (k : ℕ) := (2:ℝ)^6 * (cost (span k) + (7*span k)^6)

def pairWeight (k : ℕ) (R S : ℝ) :=
  pairCost k * R^(2/3:ℝ) * (1+log R)/S^2

def mapBudget (k : ℕ) (R S : ℝ) [NeZero d] (z : ZMod d) :=
  normalized (span k) S z + 7 * span k / R

theorem pairCost_pos (k : ℕ) : 0 < pairCost k := by
  have hc := cost_pos (span_one k)
  unfold pairCost
  positivity

theorem pairWeight_pos (hr : 1 ≤ R) (hs : 0 < S) (k : ℕ) :
    0 < pairWeight k R S := by
  have ht := log_nonneg hr
  have hc := pairCost_pos k
  have h : 0 < R := by linarith
  unfold pairWeight
  positivity

theorem power_gap (hr : 1 ≤ R) (hs : 0 < S) (hs' : S ≤ R) (k : ℕ) :
    (7*span k / R)^6 ≤ (7*span k)^6 * R^(2/3:ℝ) * (1+log R)/S^2 := by
  have hp : 0 < R := by linarith
  have he : S^2 ≤ R^6 := (pow_le_pow_left₀ hs.le hs' 2).trans
    (pow_le_pow_right₀ hr (by decide : 2 ≤ 6))
  rw [div_pow]
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs) he).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact ((le_mul_of_one_le_right (by positivity : 0 ≤ (7*span k)^6)
    (one_le_rpow hr (by norm_num : (0:ℝ) ≤ 2/3))).trans
      (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (log_nonneg hr))))

theorem total_budget [Fact p.Prime] [Fact r.Prime] (hp : Parameters (span k) R S p r) :
    (∑ z : ZMod (p*r), mapBudget k R S z ^ 6) ≤ (p*r:ℕ) * pairWeight k R S := by
  have hr : 1 ≤ R := by linarith [hp.large]
  have hs : 0 < S := by linarith [hp.one]
  have hs' : 0 < span k := by linarith [span_one k]
  have h : 0 < R := by linarith
  have ht (z : ZMod (p*r)) :
      mapBudget k R S z ^ 6 ≤ 2^6*(normalized (span k) S z ^ 6 + (7*span k/R)^6) :=
    power_add (div_nonneg (largest_nonneg ..) hs.le) (by positivity) 6
  refine (sum_le_sum (fun z _ ↦ ht z)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hw := power_gap hr hs hp.upper k
  refine (mul_le_mul_of_nonneg_left (add_le_add (moving_six hp)
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2^6)).trans_eq ?_
  unfold pairWeight pairCost
  ring

end Smooth

end
end
end Residues
