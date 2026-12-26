module

public import PrimeResidues.LargeDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dyadic estimate without a lower restriction on the level -/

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

def initial (X : ℝ) := X / (log X)^10

theorem initial_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → M ≤ N →
      ∑ n ∈ Icc 1 ⌊initial X⌋₊, E n M N ≤ C*X^2/(log X)^3 := by
  obtain ⟨C,hC,h⟩ := small_moduli (by norm_num : (0:ℝ) < 3)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X he M N hmn hm hn
  have hw := he M N _ hmn hm (hm.trans hn) le_rfl
  norm_num at hw
  exact hw

theorem initial_room : ∀ᶠ X : ℝ in atTop, 2 * X^(1/2:ℝ) ≤ initial X := by
  filter_upwards [polylog 11 (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X he hx hl
  have hp := zero_lt_one.trans hx
  have hg := log_pos hx
  norm_cast at he
  rw [initial,le_div_iff₀ (by positivity)]
  have hw : X^(1/2:ℝ)*X^(1/2:ℝ)=X := by
    rw [← Real.rpow_add hp,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  calc
    _ ≤ X^(1/2:ℝ) * (log X)^11 := by
      rw [pow_succ (log X) 10]
      linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ X^(1/2:ℝ)*(log X)^10)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq hw

theorem E_pos_of_mem (M N : ℝ) (hn : n ∈ Icc 1 m) : 0 ≤ E n M N := by
  let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp hn).1).ne'⟩
  exact E_nonneg n M N

theorem E_pos_dyad (M N : ℝ) (hn : n ∈ dyad Q) : 0 ≤ E n M N := by
  let : NeZero n := ⟨(dyad_pos hn).ne'⟩
  exact E_nonneg n M N

theorem any_dyad (ha : a < 4/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → M ≤ N → N ≤ X^a → Q ≤ X^a →
      ∑ n ∈ dyad Q, E n M N ≤ C*X^2/(log X)^3 * height X M Q := by
  obtain ⟨C,hC,h⟩ := large_dyad ha
  obtain ⟨K,hK,hs⟩ := initial_bound
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [h,hs,initial_room,loglog_large,eventually_gt_atTop 1] with
    X hw hb hu hl hx M N Q hmn hm hn hN hq
  have hg := log_pos hx
  have ht := height_one hl M Q
  have he := zero_lt_one.trans_le ht
  rcases le_total (X^(1/2:ℝ)) Q with hQ | hQ
  · refine (hw M N Q hmn hm hn hN hQ hq).trans ?_
    gcongr
    linarith
  · have sub : dyad Q ⊆ Icc 1 ⌊initial X⌋₊ := fun n hn =>
      mem_Icc.mpr ⟨dyad_pos hn,(mem_Ioc.mp hn).2.trans
        (Nat.floor_mono (by linarith : 2*Q ≤ initial X))⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun _ hw _ => E_pos_of_mem M N hw)) ((hb M N hmn hm hn).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
    gcongr
    linarith


end Aggregate

end
end
end Residues
