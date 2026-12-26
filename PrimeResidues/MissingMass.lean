module

public import PrimeResidues.GoodRange
public import PrimeResidues.IndividualPlate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of the omitted moduli, even for an empty selection interval -/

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

def rawCost := 38 * (Omitted.cost+8)

theorem rawCost_pos : 0 < rawCost := by
  have := Omitted.cost_pos
  unfold rawCost
  positivity

theorem bad_weight (hq : 1 < Q) (hu : 2 ≤ U) :
    ∑ n ∈ badDyad U (endpoint Q (1/19)) Q, invPhi n ≤
      rawCost * log U / log Q := by
  have hq' := zero_lt_one.trans hq
  have hl := log_pos hq
  have hc := Omitted.cost_pos
  have hw : 1 < U := by linarith
  have hl' := log_pos hw
  rcases le_total U (endpoint Q (1/19)) with he | he
  · have hh := (Omitted.lemma_3_1 hq'.le hu rfl he).2
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold rawCost; linarith) hl'.le) hl.le)
  · have h₁ := log_le_log (by unfold endpoint; positivity) he
    rw [endpoint,log_div (by positivity) (by norm_num),log_rpow hq'] at h₁
    have hh : log Q ≤ 38 * log U := by
      linarith [log_le_log (by norm_num : (0:ℝ) < 2) hu]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show badDyad U (endpoint Q (1/19)) Q ⊆ dyad Q from filter_subset _ _)
      (fun n _ _ => invPhi_nonneg n)) ?_
    refine le_trans (Sieve.dyadic_phi hq') ?_
    rw [le_div_iff₀ hl,rawCost]
    nlinarith

theorem bad_count (hq : 1 < Q) (hu : 2 ≤ U) :
    ((badDyad U (endpoint Q (1/19)) Q).card:ℝ) ≤
      2*Q*(rawCost * log U/log Q) := by
  have hq' := zero_lt_one.trans hq
  rw [mul_comm (2*Q),← div_le_iff₀ (by positivity)]
  exact (cardinal _ _ hq').trans (bad_weight hq hu)

theorem dyad_split (f : ℕ → ℝ) (U P Q : ℝ) :
    ∑ n ∈ dyad Q, f n = (∑ n ∈ good U P Q, f n) +
      ∑ n ∈ badDyad U P Q, f n := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem threshold_log (hv : 1 ≤ V) (hl : 1 ≤ L) (ε C : ℝ) :
    log (threshold V L ε C) = (33+ε)*log V + C*log L := by
  have hv' := zero_lt_one.trans_le hv
  have hl' := zero_lt_one.trans_le hl
  rw [threshold,log_mul (by positivity) (by positivity),log_rpow hv',log_rpow hl']

theorem threshold_large (hv : 1 ≤ V) (hl : 2 ≤ L) (he : 0 < ε) (hc : 1 ≤ C) :
    2 ≤ threshold V L ε C := by
  have hp : 1 ≤ L := by linarith
  have hw : L ≤ L^C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp hc
  exact (hl.trans hw).trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hv (by linarith)))


end Aggregate

end
end
end Residues
