module

public import PrimeResidues.ThresholdControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the large-modulus term geometrically -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ : ℝ} {I J : Set ℝ}

theorem number_blocks (hx : 1 ≤ X) (hl : 1 ≤ log X) (U P : ℝ) :
    ((indices U P X).card:ℝ) ≤ 3 * log X := by
  have hc : (indices U P X).card ≤ (range (depth X)).card := card_le_card (filter_subset _ _)
  rw [card_range] at hc
  exact ((Nat.cast_le.mpr hc).trans (depth_count hx)).trans (by linarith)

theorem sum_blocks (h : Permitted B ε C θ) (hv : 1 ≤ V) (hl : 1 ≤ log X)
    (hx : 1 < X) (hk : 0 < K) (hd : 0 < D) (a : Classes) (S T : Finset ℕ)
    (he : ∀ R, threshold V (log X) ε C ≤ R → R ≤ P →
      blockCost a Q R S T ≤ 100*K*X^2*saving R V (1/48-θ) +
        100 * (D*X^2/(log X)^(B+1))) :
    ∑ i ∈ indices (threshold V (log X) ε C) P X,
      blockCost a Q (scale (threshold V (log X) ε C) i) S T ≤
      (100*K*geometricCost θ+300*D)*X^2/(log X)^B := by
  have hn := log_pos hx
  have hu := threshold_pos (zero_lt_one.trans_le hv) hn ε C
  refine (sum_le_sum (fun i hi => he _ (scale_lower hu.le i) (mem_filter.mp hi).2)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hw := mul_le_mul_of_nonneg_left (gain_sum h hv hl X P)
    (show 0 ≤ 100*K*X^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right (number_blocks hx.le hl
    (threshold V (log X) ε C) P) (show 0 ≤ 100 * (D*X^2/(log X)^(B+1)) by positivity)
  refine (add_le_add hw hc).trans (le_of_eq ?_)
  rw [Real.rpow_add hn,Real.rpow_one]
  field_simp
  ring

theorem good_eq_empty (he : P ≤ U) (Q : ℝ) : good U P Q = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
  obtain ⟨_,t,_,h₁,h₂,_⟩ := mem_good.mp hl
  exact h₁.not_ge (h₂.trans he)

theorem rect_empty (hk : 0 ≤ K) (M N : ℝ) : RectBound ∅ M N K := by
  intro I J _ _ a
  rw [sum_empty]
  exact hk

theorem below_center (hm : Q/V ≤ M) (hn : Q/V ≤ N)
    (h : M*N=X^2) (hx : 0 < X) (hq : 0 < Q) (hv : 1 ≤ V) : Q/V ≤ X := by
  have hp := zero_lt_one.trans_le hv
  have h₁ : 0 < Q/V := by positivity
  have hw := mul_le_mul hm hn h₁.le (h₁.trans_le hm).le
  nlinarith

theorem fixed_good (hb : 0 < B) (he : 0 < ε) (hc : 48*B < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q V P : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → 0 < Q → 1 ≤ V → Q/V ≤ M → Q/V ≤ N →
      (threshold V (log X) ε C < P → P * required P V ≤ Q/2) →
      RectBound (good (threshold V (log X) ε C) P Q) M N (G*X^2/(log X)^B) := by
  obtain ⟨θ,hθ⟩ := choose_exponent hb he hc
  obtain ⟨K,hk,h⟩ := local_estimate (sub_pos.mpr hθ.2.1)
  obtain ⟨D,hd,hd'⟩ := twist_limit (by linarith : 0 < B+1)
  have hg := geometricCost_pos hθ.1
  refine ⟨100*K*geometricCost θ+300*D,by positivity,?_⟩
  filter_upwards [hd',power_ready hb hc,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    X hdX hw hx hl M N Q V P hmn hM hN hq hv hm hn ht
  have hl' := log_pos hx
  rcases le_or_gt P (threshold V (log X) ε C) with hp | hp
  · rw [good_eq_empty hp]
    exact rect_empty (by positivity) _ _
  have hx' := zero_lt_one.trans hx
  have ht' := ht hp
  have hm' := below_center hm hn hmn hx' hq hv
  have hz {r : ℝ} := cofactor_level (R:=r) he hv hl hb hw hx' hm'
  have hu := (lower_scale he hv hl hb hw).1
  have hp' := limit_scale (by linarith : 1 ≤ P) hv ht' hl hb hx' (hz hp.le)
  intro I J hi hj a
  refine (linked_sum hq (by linarith : 1 ≤ threshold V (log X) ε C)
    hx.le hp' a _ _).trans (sum_blocks hθ hv hl hx hk hd a _ _ ?_)
  intro R hr hrp
  have hw' : 2*Q/R ≤ X/(log X)^(B+1-1) := by
    rw [add_sub_cancel_right]
    exact hz hr
  have hy := (level_limit (by linarith : 0 < B+1) hx hl hw').1
  have hc' : 0 < C := by linarith
  have hb' := block_estimate hk h hq (hu.trans hr)
    (scale_allowed (by linarith : 0 < R) hrp hv ht') hv (label_parameter hv hl he hc' hr)
    hm hn hl hy a I J
  rw [hmn] at hb'
  exact hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hdX M N _ hmn hM hN hw' I J hi.2 hj.2) (by norm_num)))

end Transfer

end
end
end Residues
