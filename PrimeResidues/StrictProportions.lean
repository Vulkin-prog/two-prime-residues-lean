module

public import PrimeResidues.IncludedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict proportions relative to the exact size of the dyad -/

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

def proportion (A δ b : ℝ) :=
  ∀ᶠ Q : ℝ in atTop, b * ((dyad Q).card:ℝ) < ((majority A Q (Q^δ)).card:ℝ)

theorem strict_count (hq : 0 < Q) (hb : b ≤ 1) (h : x + (1-b)/Q < 1-b)
    (hc : ((exceptional A Q V).card:ℝ) ≤ Q * x) :
    b * ((dyad Q).card:ℝ) < ((majority A Q V).card:ℝ) := by
  have he := mul_lt_mul_of_pos_left h hq
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at he
  have ht := mul_le_mul_of_nonneg_left (dyad_card hq).1 (sub_nonneg.mpr hb)
  have hw : ((exceptional A Q V).card:ℝ) + ((majority A Q V).card:ℝ) =
      ((dyad Q).card:ℝ) := by exact_mod_cast dichotomy A Q V
  linarith

theorem window_proportion (ha : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/2) (he : 0 < ε)
    (hr : δ * (33+ε) < ρ) (hg : ρ ≤ γ) (hu : γ < 33/599) (hk : Even k)
    (ho : γ*k < 1) (hb : b ≤ 1) (h : budget k ρ γ < 1-b) :
    proportion A δ b := by
  have hp := lt_trans (by positivity : 0 < δ*(33+ε)) hr
  obtain ⟨C,_,hc⟩ := combined ha hd hd' he hr (hp.trans_le hg) hu hk
  have ht : Tendsto (fun Q : ℝ => C / (log Q)^3 + upper k ρ γ Q + (1-b)/Q)
      atTop (𝓝 (budget k ρ γ)) := by
    have h₁ := tendsto_const_nhds (x:=C) |>.div_atTop
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_log_atTop)
    have h₂ := upper_limit hp hg (by linarith) ho
    have h₃ := tendsto_const_nhds (x:=1-b) |>.div_atTop (tendsto_id (α:=ℝ) (x:=atTop))
    simpa only [zero_add,add_zero,Function.comp_def,id_eq] using ((h₁.add h₂).add h₃)
  unfold proportion
  filter_upwards [hc,ht.eventually (gt_mem_nhds h),eventually_gt_atTop 0]
    with Q h₁ h₂ hq
  exact strict_count hq hb h₂ h₁

/-- The window can approach both boundary exponents. A strict target
absorbs the polylogarithmic slack and the factor two at the upper end. -/
theorem proportion_limit (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hk : Even k) (ho : 33/599*(k:ℝ) ≤ 1) (hb : b ≤ 1)
    (h : budget k (33*δ) (33/599) < 1-b) :
    proportion A δ b := by
  let f (t : ℝ) := δ*(33+2*t)
  let g (t : ℝ) := 33/599-t
  have hf : ContinuousAt f 0 := by exact continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have hg : ContinuousAt g 0 := by exact continuousAt_const.sub continuousAt_id
  have hf' : 0 < f 0 := by unfold f; positivity
  have hg' : 0 < g 0 := by norm_num [g]
  have hw : ContinuousAt (fun t => budget k (f t) (g t)) 0 := by
    exact (hf.div hg hg'.ne').add
      (((hg.div hf hf'.ne').log (div_pos hg' hf').ne').pow (k+1) |>.div_const _)
  have he : budget k (f 0) (g 0) < 1-b := by
    simpa [f,g,mul_comm δ] using h
  have ht : f 0 < g 0 := by unfold f g; linarith
  obtain ⟨t,ht',h₁,h₂⟩ :=
    ((hw.eventually (gt_mem_nhds he)).and (hf.eventually_lt hg ht)).exists_gt
  have hu : g t < 33/599 := sub_lt_self _ ht'
  have hr : δ*(33+t) < f t :=
    mul_lt_mul_of_pos_left (by linarith) hd
  have hki : g t * k < 1 := by
    by_cases h0 : k = 0
    · simp [h0]
    exact (mul_lt_mul_of_pos_right hu (by positivity : 0 < (k:ℝ))).trans_le ho
  exact window_proportion ha hd (by linarith) ht' hr h₂.le hu hk hki hb h₁

end Density

end
end
end Residues
