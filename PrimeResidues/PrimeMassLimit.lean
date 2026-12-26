module

public import PrimeResidues.LogWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mass of a fixed power window by Abel summation -/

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

open Strip MeasureTheory

theorem pi_boundary (hδ : 0 < δ) (hx : 1 < x)
    (hu : piCount x ≤ (1+δ)*(x/log x)) (h : (1+δ)/δ ≤ log x) :
    0 ≤ piCount x / x ∧ piCount x / x ≤ δ := by
  have hp := zero_lt_one.trans hx
  refine ⟨by unfold piCount; positivity, (div_le_iff₀ hp).2 (hu.trans ?_)⟩
  rw [← mul_div_assoc,div_le_iff₀ (log_pos hx)]
  have he := (div_le_iff₀ hδ).1 h
  nlinarith [mul_le_mul_of_nonneg_right he hp.le]

theorem power_gap (hq : 1 < Q) (hr : 0 < ρ) (hg : 0 < γ) :
    log (log (Q^γ)) - log (log (Q^ρ)) = log (γ/ρ) := by
  have hp := zero_lt_one.trans hq
  have hl := log_pos hq
  rw [log_rpow hp,log_rpow hp,log_mul hg.ne' hl.ne',log_mul hr.ne' hl.ne',
    log_div hg.ne' hr.ne']
  ring

theorem mass_limit (hr : 0 < ρ) (hg : ρ ≤ γ) :
    Tendsto (fun Q : ℝ => mass (window (Q^ρ) (Q^γ))) atTop (𝓝 (log (γ/ρ))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hL : 0 ≤ log (γ/ρ) := log_nonneg ((one_le_div hr).2 hg)
  let δ := ε / (2*(log (γ/ρ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (log (γ/ρ)+1) = ε/2 := by
    unfold δ
    have h : 0 < log (γ/ρ)+1 := by positivity
    field_simp
  have ht := tendsto_rpow_atTop hr
  obtain ⟨T,hT⟩ := eventually_atTop.1 (pnt hd)
  filter_upwards [ht.eventually (eventually_ge_atTop T),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop ((1+δ)/δ)),
    eventually_gt_atTop 1] with Q hq hl hp
  have ha := Real.one_lt_rpow hp hr
  have hb := Real.rpow_le_rpow_of_exponent_le hp.le hg
  have hao := zero_lt_one.trans ha
  have h₁ := pi_boundary hd ha (hT _ hq).2 hl
  have h₂ := pi_boundary hd (ha.trans_le hb) (hT _ (hq.trans hb)).2
    (le_trans hl (log_le_log hao hb))
  have hu := upper_integral ha hb (K:=1+δ) (fun x hx => (hT x (hq.trans hx)).2)
  have hw := lower_integral ha hb (K:=1-δ) (fun x hx => (hT x (hq.trans hx)).1)
  rw [power_gap hp hr (hr.trans_le hg)] at hu hw
  rw [Real.dist_eq,abel_mass hao hb,abs_lt]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end Density

end
end
end Residues
