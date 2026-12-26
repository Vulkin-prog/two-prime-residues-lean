module

public import PrimeResidues.ExceptionCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the common exceptional set, uniform even in the shortening -/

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

def loss (Q V : ℝ) := log V + log (log Q)

theorem loss_large (hv : 1 ≤ V) (hl : 1 ≤ log (log Q)) : 1 ≤ loss Q V :=
  hl.trans (le_add_of_nonneg_left (log_nonneg hv))

theorem cutoff_large (ha : 0 < A) : 34 ≤ cutoff A := by unfold cutoff; linarith

theorem bad_exceptions (ha : 0 < A) (hq : 1 < Q) (hl : 4 ≤ log Q)
    (hv : 1 ≤ V) (hu : V ≤ Q^(1/2:ℝ)) :
    ((badDyad (bottom A 1 Q V) (endpoint Q (1/19)) Q).card:ℝ) ≤
      (2*rawCost*cutoff A) * (Q * loss Q V/log Q) := by
  obtain ⟨_,hm,he⟩ := ratio_low hq hv hu
  have hp := zero_lt_one.trans hq
  have hv' := zero_lt_one.trans_le hv
  have hc := cutoff_large ha
  have hl' : 2 ≤ log (Q/V) := by linarith
  have hb : 2 ≤ bottom A 1 Q V :=
    threshold_large hv hl' (by norm_num) (by linarith)
  have he' : log (bottom A 1 Q V) ≤ cutoff A * loss Q V := by
    rw [bottom,threshold_log hv (by linarith),loss]
    have ht := log_le_log (by linarith : 0 < log (Q/V))
      (log_le_log (by positivity) hm)
    nlinarith [log_nonneg hv]
  have hr := rawCost_pos
  refine (bad_count hq hb).trans ?_
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' hr.le) (log_pos hq).le) (by positivity)).trans_eq (by ring)

theorem small_loss (hq : 1 < Q) (hl : 1 ≤ log Q) (he : 1 ≤ log (log Q))
    (hv : 1 ≤ V) :
    Q/(log Q)^3 ≤ Q * loss Q V /log Q := by
  have hp := zero_lt_one.trans hq
  have hg := log_pos hq
  rw [div_le_div_iff₀ (by positivity) hg]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_self_pow₀ hl (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (loss_large hv he))) hp.le

theorem long_loss (hq : 1 < Q) (he : 1 ≤ log (log Q)) (hu : Q^(1/2:ℝ) ≤ V)
    (A : ℝ) :
    ((exceptional A Q V).card:ℝ) ≤ 4 * (Q * loss Q V/log Q) := by
  have hp := zero_lt_one.trans hq
  have hg := log_pos hq
  have hw := log_le_log (Real.rpow_pos_of_pos hp _) hu
  rw [log_rpow hp] at hw
  have ht : log Q/2 ≤ loss Q V := by unfold loss; linarith
  refine le_trans (Nat.cast_le.mpr (card_le_card
    (show exceptional A Q V ⊆ dyad Q from filter_subset _ _))) ((dyad_card hp).2.trans ?_)
  rw [← mul_div_assoc,le_div_iff₀ hg]
  nlinarith


/-- The order bound in Theorem 1.1. Above √Q it follows from the size of the dyad. -/
theorem exceptions (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V →
      ((exceptional A Q V).card:ℝ) ≤ C * (Q * loss Q V / log Q) := by
  obtain ⟨K,hK,h⟩ := good_misses ha (by norm_num : (0:ℝ)<1)
  refine ⟨max 4 (K + 2*rawCost*cutoff A),lt_max_of_lt_left (by norm_num),?_⟩
  filter_upwards [h,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 4),loglog_large] with Q hw hq hl he V hv
  have hp := zero_lt_one.trans hq
  have hg := log_pos hq
  have hh := zero_lt_one.trans_le (loss_large hv he)
  rcases le_total (Q^(1/2:ℝ)) V with hu | hu
  · exact (long_loss hq he hu A).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [add_mul]
  have ht := hw V (1/19) hv hu (by norm_num) (by norm_num)
  rw [mul_div_assoc] at ht
  exact (count_split A Q V _ _).trans (add_le_add
    (ht.trans (mul_le_mul_of_nonneg_left (small_loss hq (by linarith) he hv) hK.le))
    (bad_exceptions ha hq hl hv hu))

end Density

end
end
end Residues
