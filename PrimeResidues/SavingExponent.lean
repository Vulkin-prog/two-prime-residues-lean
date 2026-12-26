module

public import PrimeResidues.GoodFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local gain as a geometric progression above the chosen threshold -/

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

def threshold (V L ε C : ℝ) := V^(33+ε) * L^C

def Permitted (B ε C θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1/48 ∧ 33/48 ≤ (33+ε)*θ ∧ B ≤ C*θ

theorem choose_exponent (hb : 0 < B) (he : 0 < ε) (hc : 48*B < C) :
    ∃ θ : ℝ, Permitted B ε C θ := by
  have hc' : 0 < C := by linarith
  have he' : 0 < 33+ε := by linarith
  refine ⟨max ((33/48)/(33+ε)) (B/C),lt_max_of_lt_right (by positivity),
    max_lt ?_ ?_,?_,?_⟩
  · rw [div_lt_iff₀ he']; linarith
  · rw [div_lt_iff₀ hc']; linarith
  · rw [mul_comm,← div_le_iff₀ he']
    exact le_max_left _ _
  · rw [mul_comm,← div_le_iff₀ hc']
    exact le_max_right _ _

theorem threshold_lower (hv : 1 ≤ V) (hl : 1 ≤ L) (he : 0 < ε) (hc : 0 < C) :
    V^33 ≤ threshold V L ε C := by
  refine le_trans ?_ (le_mul_of_one_le_right
    (by positivity : 0 ≤ V^(33+ε)) (Real.one_le_rpow hl hc.le))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num; linarith)

theorem label_parameter (hv : 1 ≤ V) (hl : 1 ≤ L) (he : 0 < ε) (hc : 0 < C)
    (hu : threshold V L ε C ≤ R) : V ≤ R^(1/33:ℝ) := by
  have hp := zero_le_one.trans hv
  have hn := (threshold_lower hv hl he hc).trans hu
  have hw := Real.rpow_le_rpow (by positivity) hn
    (by norm_num : (0:ℝ) ≤ 1/33)
  rw [← Real.rpow_natCast_mul hp,show ((33:ℕ):ℝ)*(1/33)=1 by norm_num,
    Real.rpow_one] at hw
  exact hw

theorem threshold_pos (hv : 0 < V) (hl : 0 < L) (ε C : ℝ) :
    0 < threshold V L ε C := by unfold threshold; positivity

theorem gain_fraction (hr : 0 < R) (hv : 0 < V) (θ : ℝ) :
    saving R V (1/48-θ) = V^(33/48:ℝ) / R^θ := by
  rw [saving,Real.div_rpow (by positivity) hr.le,Real.rpow_sub hr,
    ← Real.rpow_natCast_mul hv.le,show ((33:ℕ):ℝ)*(1/48)=33/48 by norm_num]
  field_simp

theorem gain_bound (h : Permitted B ε C θ) (hv : 1 ≤ V) (hl : 1 ≤ L) (i : ℕ) :
    saving (scale (threshold V L ε C) i) V (1/48-θ) ≤
      ((2:ℝ)^θ)⁻¹ ^ i / L^B := by
  have hv' := zero_lt_one.trans_le hv
  have hl' := zero_lt_one.trans_le hl
  have hu := threshold_pos hv' hl' ε C
  have hp := hu.trans_le (scale_lower hu.le i)
  rw [gain_fraction hp hv',scale,Real.mul_rpow hu.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),threshold,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hv'.le,
    ← Real.rpow_mul hl'.le,inv_pow]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hv h.2.2.1
  have h₂ := Real.rpow_le_rpow_of_exponent_le hl h.2.2.2
  field_simp
  rw [mul_comm θ C]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)


def geometricCost (θ : ℝ) := (1-((2:ℝ)^θ)⁻¹)⁻¹

theorem ratio_lt (ht : 0 < θ) : ((2:ℝ)^θ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) ht)

theorem geometricCost_pos (ht : 0 < θ) : 0 < geometricCost θ :=
  inv_pos.mpr (sub_pos.mpr (ratio_lt ht))

theorem gain_sum (h : Permitted B ε C θ) (hv : 1 ≤ V) (hl : 1 ≤ L)
    (X P : ℝ) :
    ∑ i ∈ indices (threshold V L ε C) P X,
        saving (scale (threshold V L ε C) i) V (1/48-θ) ≤ geometricCost θ / L^B := by
  refine (sum_le_sum fun i _ => gain_bound h hv hl i).trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := ratio_lt h.1
  have ht := (summable_geometric_of_lt_one (by positivity) he).sum_le_tsum
    (indices (threshold V L ε C) P X) (fun _ _ => by positivity)
  rwa [tsum_geometric_of_lt_one (by positivity) he] at ht

end Transfer

end
end
end Residues
