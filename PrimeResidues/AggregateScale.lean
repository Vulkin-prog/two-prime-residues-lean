module

public import PrimeResidues.MissingMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic height of the missing portion of a plate -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Aggregate

open PrimePairs Hyperbola Transfer Distribution Omitted Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ : ℝ} {I J : Set ℝ}

def height (X M Q : ℝ) := log (log X) + max 0 (log (Q/M))

theorem log_V (hq : 0 < Q) (hm : 0 < M) :
    log (max 1 (Q/M)) = max 0 (log (Q/M)) := by
  rcases le_total (Q/M) 1 with h | h
  · rw [max_eq_left h,log_one,max_eq_left (log_nonpos (by positivity) h)]
  · rw [max_eq_right h,max_eq_right (log_nonneg h)]

theorem height_one (hl : 1 ≤ log (log X)) (M Q : ℝ) :
    1 ≤ height X M Q :=
  hl.trans (le_add_of_nonneg_right (le_max_left _ _))

theorem height_weight (hx : 1 < X) (hl : 2 ≤ log X) (hm : 0 < M)
    (hq : X^(1/2:ℝ) ≤ Q) :
    ∑ n ∈ badDyad (threshold (max 1 (Q/M)) (log X) 1 433) (endpoint Q (1/19)) Q,
        invPhi n ≤ (866*rawCost) * height X M Q / log X := by
  have hx' := zero_lt_one.trans hx
  have hq' := (Real.one_lt_rpow hx (by norm_num : (0:ℝ) < 1/2)).trans_le hq
  have hv := le_max_left (1:ℝ) (Q/M)
  have he := threshold_large hv hl (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 433)
  refine (bad_weight hq' he).trans ?_
  have hp := log_le_log (Real.rpow_pos_of_pos hx' _) hq
  rw [Real.log_rpow hx'] at hp
  have hL := log_pos hx
  have hL' := log_nonneg (by linarith : 1 ≤ log X)
  have h₁ : log (threshold (max 1 (Q/M)) (log X) 1 433) ≤ 433 * height X M Q := by
    rw [threshold_log hv (by linarith),log_V (zero_lt_one.trans hq') hm,height]
    linarith [le_max_left (0:ℝ) (log (Q/M))]
  have hc := rawCost_pos
  have hw : 0 ≤ height X M Q := add_nonneg hL' (le_max_left _ _)
  rw [div_le_div_iff₀ (log_pos hq') hL]
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc.le) hL.le
  linarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hc.le hw)]

theorem plate_range (ha : a < 4/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ,
      0 ≤ M → M ≤ N → M*N=X^2 → N ≤ X^a → Q ≤ X^a →
      ∀ n ∈ dyad Q, E n M N ≤ K*X^2/(n.totient * (log X)^2) := by
  let b := (a+4/3)/2
  have he : a < b := by unfold b; linarith
  obtain ⟨K,hK,h⟩ := plate_strong (show b < 4/3 by unfold b; linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop 1,(tendsto_rpow_atTop
    (sub_pos.mpr he)).eventually (eventually_ge_atTop 2)] with
    X hX hx hu M N Q hm hn hmn hN hq n hw
  have hx' := zero_lt_one.trans hx
  have hl := Real.rpow_le_rpow_of_exponent_le hx.le he.le
  refine hX M N hm (hm.trans hn) hmn (hn.trans (hN.trans hl))
    (hN.trans hl) n (dyad_pos hw) ?_
  rw [Real.rpow_sub hx',le_div_iff₀ (by positivity)] at hu
  have hc : (n:ℝ) ≤ 2 * X^a := by
    rw [Omitted.dyad] at hw
    exact (Nat.le_floor_iff (by positivity)).mp
      ((mem_Ioc.mp hw).2.trans (Nat.floor_mono (by linarith : 2*Q ≤ 2*X^a)))
  exact hc.trans hu


end Aggregate

end
end
end Residues
