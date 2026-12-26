module

public import PrimeResidues.RelativeCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower bound for primes in a fixed upper proportion of an interval -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Density Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

theorem left_price (hz : 0 < z) (he : 0 < ε) (he' : ε ≤ 1/3) :
    ∀ᶠ T : ℝ in atTop, (⌊z*T⌋₊.primeCounting:ℝ) ≤
      (1+3*ε)*z*(T/log T) := by
  filter_upwards [(tendsto_id.atTop_mul_const hz).eventually (pnt he),
    eventually_gt_atTop 1,tendsto_log_atTop.eventually
      (eventually_ge_atTop (-(log z)/ε))] with T ht ht' hl
  have hp := zero_lt_one.trans ht'
  have hg := log_pos ht'
  have hw : (1-ε)*log T ≤ log (z*T) := by
    rw [log_mul hz.ne' hp.ne']
    linarith [(div_le_iff₀ he).mp hl]
  have hw' : 0 < log (z*T) := lt_of_lt_of_le (mul_pos (by linarith) hg) hw
  change _ ∧ (⌊T*z⌋₊.primeCounting:ℝ) ≤ (1+ε)*(T*z/log (T*z)) at ht
  rw [mul_comm T z] at ht
  refine ht.2.trans ?_
  have h : (1+ε)*log T ≤ (1+3*ε)*log (z*T) := by
    have hh : 1+ε ≤ (1+3*ε)*(1-ε) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh hg.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hw' hg]
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ z*T)]

theorem rich_window (hz : 0 < z) (hu : z < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      c*(T/log T) ≤ ((window (z*T) T).card:ℝ) := by
  let c := (1-z)/8
  have hc : 0 < c := by unfold c; linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [left_price hz hc (by unfold c; linarith),pnt hc,
    eventually_gt_atTop 1] with T h₁ h₂ h₃
  have hp := zero_lt_one.trans h₃
  have hg := log_pos h₃
  rw [window_card (mul_le_of_le_one_left hp.le hu.le)]
  have he : c ≤ 1-c - (1+3*c)*z := by
    have hw : 8*c = 1-z := by unfold c; ring
    nlinarith
  linarith [h₂.1,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ T/log T)]

theorem enough (hz : 0 ≤ z) (hu : z < 1) :
    ∀ᶠ Q : ℝ in atTop, ∀ X T α : ℝ,
      Q^(1/2:ℝ) ≤ X → X ≤ Q → X/2 ≤ T → T ≤ 2*X → 0 ≤ α → α ≤ z →
      X/(log Q)^2 ≤ ((window (α*T) T).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := rich_window (show 0 < (z+1)/2 by linarith) (by linarith)
  obtain ⟨T₀,h₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually
    (eventually_ge_atTop (4/c)),(tendsto_rpow_atTop
      (by norm_num : (0:ℝ)<1/2)).eventually
        (eventually_ge_atTop (max (2*T₀) 4))] with Q hq hl hx X T α h₁ h₂ h₃ h₄ h₅ h₆
  have hp : 0 < Q := by linarith
  have hg := log_pos (show 1 < Q by linarith)
  have ht : 1 < T := by linarith [(le_max_right (2*T₀) (4:ℝ)).trans (hx.trans h₁)]
  have hw : T₀ ≤ T := by linarith [(le_max_left (2*T₀) (4:ℝ)).trans (hx.trans h₁)]
  have ht' := zero_lt_one.trans ht
  have hT := log_pos ht
  have hs : window ((z+1)/2 * T) T ⊆ window (α*T) T :=
    fun p h => (mem_window (by positivity) ht'.le).mpr (by
      obtain ⟨hp',hw',h'⟩ := (mem_window (by positivity) ht'.le).mp h
      exact ⟨hp',(mul_le_mul_of_nonneg_right (by linarith) ht'.le).trans_lt hw',h'⟩)
  have hb := log_le_log ht' (show T ≤ Q^2 by nlinarith)
  rw [log_pow] at hb
  norm_num at hb
  refine le_trans ?_ ((h₀ T hw).trans (Nat.cast_le.mpr (card_le_card hs)))
  have he : X*log T ≤ 4*T*log Q := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : X ≤ 2*T) hT.le]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hT]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hl)
    (by positivity : 0 ≤ T*log Q)]

end Products

end
end
end Residues
