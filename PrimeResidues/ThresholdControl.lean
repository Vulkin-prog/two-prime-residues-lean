module

public import PrimeResidues.SavingExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common bounds at every scale including the last incomplete block -/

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

theorem power_ready (hb : 0 < B) (hc : 48*B < C) :
    ∀ᶠ X : ℝ in atTop, 2 * (log X)^B ≤ (log X)^C := by
  have he : 0 < C-B := by linarith
  filter_upwards [((tendsto_rpow_atTop he).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop 2),eventually_gt_atTop 1] with X hw hx
  change 2 ≤ (log X)^(C-B) at hw
  rw [Real.rpow_sub (log_pos hx),le_div_iff₀ (Real.rpow_pos_of_pos (log_pos hx) _)] at hw
  exact hw

theorem lower_scale (he : 0 < ε) (hv : 1 ≤ V) (hl : 1 ≤ L) (hb : 0 < B)
    (hw : 2*L^B ≤ L^C) : 2 ≤ threshold V L ε C ∧ 2*V*L^B ≤ threshold V L ε C := by
  have hv' := zero_lt_one.trans_le hv
  have he' : V ≤ V^(33+ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv
      (by linarith : 1 ≤ 33+ε)
  have ht : 2*V*L^B ≤ threshold V L ε C := by
    rw [mul_comm 2 V,mul_assoc]
    exact mul_le_mul he' hw (by positivity) (by positivity)
  exact ⟨le_trans (le_mul_of_one_le_right (by norm_num) hv)
    ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl hb.le)).trans ht),ht⟩

theorem cofactor_level (he : 0 < ε) (hv : 1 ≤ V) (hl : 1 ≤ L) (hb : 0 < B)
    (hw : 2*L^B ≤ L^C) (hx : 0 < X) (hq : Q/V ≤ X)
    (hr : threshold V L ε C ≤ R) :
    2*Q/R ≤ X/L^B := by
  have hv' := zero_lt_one.trans_le hv
  obtain ⟨ht,hu⟩ := lower_scale he hv hl hb hw
  have hr' : 0 < R := by linarith
  rw [div_le_div_iff₀ hr' (by positivity)]
  rw [div_le_iff₀ hv'] at hq
  linarith [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ L^B),
    mul_le_mul_of_nonneg_left (hu.trans hr) hx.le]

theorem limit_scale (hr : 1 ≤ R) (hv : 1 ≤ V) (he : R * required R V ≤ Q/2)
    (hl : 1 ≤ L) (hb : 0 < B) (hx : 0 < X) (hu : 2*Q/R ≤ X/L^B) : R ≤ X := by
  have hr' := zero_lt_one.trans_le hr
  have h₁ : R ≤ required R V :=
    (le_self_pow₀ hr (by decide : 16 ≠ 0)).trans (required_min hr hv)
  have h₂ : required R V ≤ 2*Q/R := by
    rw [le_div_iff₀ hr']
    have hp := mul_pos hr' (required_pos hr hv)
    linarith
  exact h₁.trans (h₂.trans (hu.trans (div_le_self hx.le (Real.one_le_rpow hl hb.le))))

theorem scale_allowed (hr : 0 < R) (hrp : R ≤ P) (hv : 1 ≤ V)
    (hp : P * required P V ≤ Q/2) : R * required R V ≤ Q/2 := by
  have hp' := hr.trans_le hrp
  refine le_trans ?_ hp
  unfold required
  gcongr


end Transfer

end
end
end Residues
