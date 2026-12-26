module

public import PrimeResidues.AggregateScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete dyadic estimate from the large moduli and the exceptional set -/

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

theorem price_missing (hk : 0 < K) (hx : 1 < X) (hl : 2 ≤ log X) (hm : 0 < M)
    (hq : X^(1/2:ℝ) ≤ Q)
    (h : ∀ n ∈ dyad Q, E n M N ≤ K*X^2/(n.totient * (log X)^2)) :
    ∑ n ∈ badDyad (threshold (max 1 (Q/M)) (log X) 1 433) (endpoint Q (1/19)) Q, E n M N ≤
      (K*(866*rawCost))*X^2/(log X)^3 * height X M Q := by
  have he := height_weight hx hl hm hq
  have hw (n : ℕ) (hn : n ∈ badDyad (threshold (max 1 (Q/M)) (log X) 1 433)
      (endpoint Q (1/19)) Q) : E n M N ≤ K*X^2/(log X)^2 * invPhi n := by
    exact (h n (mem_filter.mp hn).1).trans (le_of_eq (by unfold invPhi; ring))
  refine (sum_le_sum hw).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

theorem loglog_large : ∀ᶠ X : ℝ in atTop, 1 ≤ log (log X) :=
  (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop _)

theorem large_dyad (ha : a < 4/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → M ≤ N → N ≤ X^a → X^(1/2:ℝ) ≤ Q → Q ≤ X^a →
      ∑ n ∈ dyad Q, E n M N ≤ C*X^2/(log X)^3 * height X M Q := by
  obtain ⟨K,hK,h⟩ := plate_range ha
  obtain ⟨G,hG,hg⟩ := power_good (by norm_num : (0:ℝ) < 3)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (144:ℝ)*3 < 433)
  have hc := rawCost_pos
  refine ⟨G+K*(866*rawCost),by positivity,?_⟩
  filter_upwards [h,hg,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 2),loglog_large] with X hw hb hx hl ht M N Q hmn hm hn hN hq hQ
  have hx' := zero_lt_one.trans hx
  have hp := Real.rpow_pos_of_pos hx' (1/2)
  have hm' := hp.trans_le hm
  obtain ⟨hv,hv'⟩ := chosen_V hm' Q
  have he := hb M N Q _ (1/19) hmn hm (hm.trans hn) (hp.trans_le hq) hv hv'
    (hv'.trans hn) (by norm_num) (by norm_num)
  have hh := price_missing hK hx hl hm' hq (hw M N Q hm'.le hn hmn hN hQ)
  rw [dyad_split _ (threshold (max 1 (Q/M)) (log X) 1 433) (endpoint Q (1/19))]
  have hl' := log_pos hx
  norm_cast at he
  refine (add_le_add (he.trans (le_mul_of_one_le_right (by positivity)
    (height_one ht M Q))) hh).trans (le_of_eq (by ring))


end Aggregate

end
end
end Residues
