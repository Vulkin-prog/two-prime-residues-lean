module

public import PrimeResidues.SieveLimit
public import PrimeResidues.ExceptionalSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Embedding a power window in the good-modulus construction -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

theorem include_left (ha : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hr : δ * (33+ε) < ρ) :
    ∀ᶠ Q : ℝ in atTop, bottom A ε Q (Q^δ) ≤ Q^ρ := by
  filter_upwards [eventually_gt_atTop 1,
    Distribution.polylog (cutoff A) (sub_pos.mpr hr)] with Q hq h
  have hp := zero_lt_one.trans hq
  have hv := (Real.one_lt_rpow hq hd).le
  have hu := Real.rpow_le_rpow_of_exponent_le hq.le hd'
  obtain ⟨_,hm,hl⟩ := ratio_low hq hv hu
  have ht := log_le_log (by positivity) hm
  have hc : 0 ≤ cutoff A := by linarith [cutoff_large ha]
  have hw := (Real.rpow_le_rpow (by linarith [log_pos hq]) ht hc).trans h
  rw [bottom,threshold,← Real.rpow_mul hp.le]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Q^(δ*(33+ε)))).trans_eq ?_
  rw [← Real.rpow_add hp,add_sub_cancel]

theorem include_right (hg : γ < 33/599) :
    ∀ᶠ Q : ℝ in atTop, Q^γ ≤ endpoint Q (33/599) := by
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop
    (sub_pos.mpr hg)).eventually (eventually_ge_atTop 2)] with Q hq h
  have hp := zero_lt_one.trans hq
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at h
  rw [endpoint,le_div_iff₀ (by norm_num),mul_comm]
  exact h

theorem bad_subset (hu : U ≤ x) (hp : y ≤ P) (Q : ℝ) :
    badDyad U P Q ⊆ badDyad x y Q := by
  intro n hn
  obtain ⟨hn,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,bad_iff.mpr ?_⟩
  rintro ⟨p,h₁,h₂,h₃,h₄⟩
  exact bad_iff.mp hb ⟨p,h₁,hu.trans_lt h₂,h₃.trans hp,h₄⟩

theorem combined (ha : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/2) (he : 0 < ε)
    (hr : δ * (33+ε) < ρ) (hg : 0 < γ) (hu : γ < 33/599) (hk : Even k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      ((exceptional A Q (Q^δ)).card:ℝ) ≤
        Q * (C / (log Q)^3 + upper k ρ γ Q) := by
  obtain ⟨C,hC,h⟩ := good_misses ha he
  refine ⟨C,hC,?_⟩
  filter_upwards [h,include_left ha hd hd' hr,include_right hu,
    eventually_gt_atTop 1] with Q h₁ h₂ h₃ hq
  have hb := h₁ (Q^δ) (33/599) (Real.one_lt_rpow hq hd).le
    (Real.rpow_le_rpow_of_exponent_le hq.le hd') (by norm_num) le_rfl
  have hm := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (bad_subset h₂ h₃ Q))
  rw [mul_add,← mul_div_assoc,mul_comm Q C]
  exact (count_split A Q (Q^δ) _ _).trans (add_le_add hb
    (hm.trans (upper_bound hq hg ρ hk)))

end Density

end
end
end Residues
