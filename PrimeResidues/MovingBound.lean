module

public import PrimeResidues.MovingScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sixth moment for all residues with a moving origin and one logarithm -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

def normalized (C S : ℝ) [NeZero D] (x : ZMod D) := largest (length C S) x / S

def cost (C : ℝ) := 2^6*8*2*sixthConstant*(2*C+3)^5

theorem sixth_pos : 0 < sixthConstant := by unfold sixthConstant;norm_num

theorem cost_pos (hC : 1 ≤ C) : 0 < cost C := by
  have hc : 0 < C := by linarith
  have := sixth_pos
  unfold cost
  positivity

theorem Scales.normalization (h : Parameters C R S p r) (s : Scales C R S p r U W M) :
    (M:ℝ)^5*(1+log (2*U)) ≤
      2*(2*C+3)^5 * (U:ℝ)*R^(2/3:ℝ)*S^4*(1+log R) := by
  have hu := s.upos
  have hr : 0 < R := by linarith [h.large]
  have hc : 0 < C := by linarith [h.constant]
  have hx : 0 ≤ 1 + log (2*(U:ℝ)) := by
    have := log_nonneg (show 1 ≤ 2*(U:ℝ) by exact_mod_cast (show 1 ≤ 2*U by omega))
    linarith
  have hm := pow_le_pow_left₀ (by positivity) s.window_size 5
  have he := mul_le_mul_of_nonneg_right s.gain (show 0 ≤ (2*C+3)^5*S^4 by positivity)
  have he' : (M:ℝ)^5 ≤ 2*(2*C+3)^5 * (U:ℝ)*R^(2/3:ℝ)*S^4 := by
    linear_combination hm + he
  exact mul_le_mul he' (add_le_add_right (log_le_log (by positivity) s.log_size) _)
    hx (by positivity)

theorem normalized_lift {Z : ℝ} (h : Parameters C R S p r) (s : Scales C R S p r U W M)
    (hZ : ((U:ℝ)*W)^6 * Z ≤
      2^6 * (((U:ℝ)*M)^4 * rowCost U M * (sixthConstant * (p*r:ℕ)*(W:ℝ)^6))) :
    Z/S^6 ≤ cost C*(p*r:ℕ)*R^(2/3:ℝ)*(1+log R)/S^2 := by
  have hs : 0 < S := by linarith [h.one]
  have hu := s.upos
  have hw := s.wpos
  have ht := sixth_pos
  have he := mul_le_mul_of_nonneg_left (s.normalization h)
    (show 0 ≤ 2^6*8*(U:ℝ)^5*sixthConstant*(p*r:ℕ)*(W:ℝ)^6 by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((U:ℝ)*W)^6 by positivity)
  unfold rowCost at hZ
  unfold cost
  have h₁ := mul_le_mul_of_nonneg_right hZ (sq_nonneg S)
  have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg S)
  linear_combination h₁ + h₂

/-- All residues are allowed and the interval can start anywhere. -/
theorem moving_six [Fact p.Prime] [Fact r.Prime] (h : Parameters C R S p r) :
    (∑ x : ZMod (p*r), normalized C S x ^ 6) ≤
      cost C*(p*r:ℕ)*R^(2/3:ℝ)*(1+log R)/S^2 := by
  obtain ⟨U,W,M,s⟩ := h.scales
  have hp : (3:ℝ) < p := by linarith [h.left.1,h.large]
  have hr : (3:ℝ) < r := by linarith [h.right.1,h.large]
  have he := maximal_uniform h.distinct s.left s.right (by exact_mod_cast hp)
    (by exact_mod_cast hr) s.cube
  simp only [normalized,div_pow,←sum_div]
  refine normalized_lift h s ((largest_sum s.upos s.small s.nowrap s.units s.enough).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by positivity) (cost_nonneg s.upos _))) (by positivity)

end Moving

end
end
end Residues
