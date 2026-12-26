module

public import PrimeResidues.StripAggregate
public import PrimeResidues.PrimeTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The saving for a band whose shape and level are powers of the logarithm -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

theorem power_small (hu : β < 1) :
    ∀ᶠ X : ℝ in atTop, (log X)^β ≤ log X/10 := by
  filter_upwards [tendsto_log_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hu)).eventually (eventually_ge_atTop 10)),
    eventually_gt_atTop 1] with X he hx
  have hp := log_pos hx
  rw [Real.rpow_sub hp,Real.rpow_one,le_div_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact he

theorem strip_rates (hb : 0 < β) (hw : β ≤ γ) (hu : β+γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      cumulative (X*exp ((log X)^β)) (strip X ((log X)^γ)) ≤
        C * (strip X ((log X)^γ)).card * (log X)^(β+γ-1) := by
  obtain ⟨G,hG,h⟩ := corollary_1_3
  refine ⟨6*G,by positivity,?_⟩
  filter_upwards [h,power_small (by linarith : γ < 1),
    power_small (by linarith : β < 1),loglog_large,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (Distribution.polylog 1 hb)]
    with X ht h₁ h₂ h₃ h₄ h₅
  rw [Real.rpow_one] at h₅
  have hl := zero_lt_one.trans_le h₄
  have he := Real.rpow_le_rpow_of_exponent_le h₄ hw
  refine (ht _ _ (Real.one_le_rpow h₄ (hb.le.trans hw)) h₁ (by positivity) h₂).2.2.trans ?_
  have hw' : densityFactor X ((log X)^γ) ((log X)^β) ≤ 6*(log X)^(β+γ-1) := by
    rw [densityFactor,Real.rpow_sub hl,Real.rpow_add hl,Real.rpow_one,← mul_div_assoc]
    have hx : 0 ≤ log (log X) := by linarith
    refine div_le_div_of_nonneg_right ?_ hl.le
    refine (mul_le_mul (by linarith :
      (log X)^β + log (log X) ≤ 2*(log X)^β)
      (by linarith : (log X)^β + (log X)^γ + log (log X) ≤ 3*(log X)^γ)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  exact (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ G*
    (strip X ((log X)^γ)).card)).trans_eq (by ring)

theorem strip_example :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      cumulative (X*exp ((log X)^(1/4:ℝ))) (strip X ((log X)^(2/3:ℝ))) ≤
        C * (strip X ((log X)^(2/3:ℝ))).card * (log X)^(-1/12:ℝ) := by
  rw [← show (1:ℝ)/4 + 2/3 - 1 = -1/12 by norm_num]
  exact strip_rates (by norm_num) (by norm_num) (by norm_num)

end Products

end
end
end Residues
