module

public import PrimeResidues.PrimeBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the two pieces over all cofactors -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B U V M N L Q D H K ε η C W : ℝ} {I J : Set ℝ}

theorem recovered (hC : 0 < C) (h : LocalEstimate η C)
    (hp : 0 < Q) (hr : 2 ≤ R) (hq : R * required R V ≤ Q/2)
    (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ)) (hm : Q/V ≤ M) (hn : Q/V ≤ N)
    (a : Classes) (I J : Set ℝ) :
    ∑ q ∈ cofactors Q R, firstSum a q (labels q R) (slice M I) (slice N J) ≤
      100*C*(M*N)*saving R V η := by
  have hr' : 0 < R := by linarith
  have hv' := zero_lt_one.trans_le hv
  have hh : 0 < Q/V := by positivity
  have hm' := hh.trans_le hm
  have hn' := hh.trans_le hn
  have he := saving_pos hr' hv' η
  let price := (5*M/(Q/V))*(5*N/(Q/V)) * (C*(2*Q/R)*(R/V)^2*saving R V η)
  refine le_trans (sum_le_card_nsmul _ _ price fun q hw => ?_) ?_
  · obtain ⟨_,hl,ht⟩ := cofactor_ok hp hr' hw
    have low := (div_lt_iff₀ (by positivity)).mp hl
    have bound : required R V ≤ q := by
      apply le_of_mul_le_mul_left _ hr'
      linarith
    have hs : Q/V ≤ 4*q*(R/V) := by
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right hv']
      linarith
    refine (first_estimate hC h hr bound hv hu (labels_ok hr'.le q)
      hh hs hm hn a I J).trans ?_
    unfold price
    gcongr
  · rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (cofactor_count hp hr')
      (show 0 ≤ price by unfold price; positivity)) ?_
    unfold price
    exact le_of_eq (by field_simp; ring)

theorem second_total (hl : 0 ≤ L) (Q R : ℝ) (S T : Finset ℕ) :
    ∑ q ∈ cofactors Q R, 4 * secondCost L q S T ≤
      100 * twistSum L S T (2*Q/R) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show cofactors Q R ⊆ Icc 1 ⌊2*Q/R⌋₊ from filter_subset _ _)
    (fun q _ _ => mul_nonneg (by norm_num) (second_nonneg hl q _ _))) ?_
  rw [twistSum,mul_sum]
  exact sum_le_sum fun q _ => le_of_eq (by unfold secondCost; ring)

theorem block_estimate (hC : 0 < C) (h : LocalEstimate η C)
    (hp : 0 < Q) (hr : 2 ≤ R) (hq : R * required R V ≤ Q/2)
    (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ)) (hm : Q/V ≤ M) (hn : Q/V ≤ N)
    (hl : 1 ≤ log X) (hz : 2*Q/R ≤ X^2) (a : Classes) (I J : Set ℝ) :
    blockCost a Q R (slice M I) (slice N J) ≤
      100*C*(M*N)*saving R V η +
      100 * twistSum (log X) (slice M I) (slice N J) (2*Q/R) := by
  refine (sum_le_sum (s:=cofactors Q R) fun q hw =>
    label_split hl (cofactor_ok hp (by linarith : 0 < R) hw).1
      ((cofactor_ok hp (by linarith : 0 < R) hw).2.2.trans hz) hr
      (S:=slice M I) (T:=slice N J) (fun _ h => slice_prime h)
      (fun _ h => slice_prime h) a).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (recovered hC h hp hr hq hv hu hm hn a I J)
    (second_total (zero_le_one.trans hl) _ _ _ _)


end Transfer

end
end
end Residues
