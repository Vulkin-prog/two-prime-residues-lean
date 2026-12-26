module

public import PrimeResidues.DensityConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The aggregate discrepancy below a subexponential level -/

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

open Asymptotics

def total (X B : ℝ) := ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n X X

theorem monotone_total (hx : 0 < X) (h : B ≤ b) : total X B ≤ total X b :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hx.le))) fun _ hn _ => E_pos_of_mem X X hn

theorem total_nn (X B : ℝ) : 0 ≤ total X B :=
  sum_nonneg fun _ hn => E_pos_of_mem X X hn

theorem small_levels {f : ℝ → ℝ} (hf : f =o[atTop] (fun X => √(log X))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, total X (f X) ≤
      C * ((|f X|+log (log X))/√(log X))^2 * (X^2/(log X)^2) := by
  obtain ⟨C,_,hc,_,h⟩ := theorem_1_2
  refine ⟨C,hc,?_⟩
  filter_upwards [h,hf.def (by norm_num : (0:ℝ)<1/10),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X he h₁ hl hx
  have hp := zero_lt_one.trans hx
  have hg := zero_lt_one.trans_le hl
  have hs : √(log X) ≤ log X := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/2:ℝ) ≤ 1))
  have hy : X^(9/10:ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num : (9/10:ℝ) ≤ 1)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at h₁
  refine (monotone_total hp (le_abs_self (f X))).trans ?_
  refine ((he X X (Real.sqrt_mul_self hp.le).symm hy le_rfl).1 _
    (abs_nonneg _) (by linarith)).trans_eq ?_
  rw [bill,div_self hp.ne',log_one,add_zero,div_pow,Real.sq_sqrt hg.le]
  field_simp

theorem abstract_aggregate {f : ℝ → ℝ} (hf : f =o[atTop] (fun X => √(log X))) :
    (fun X => total X (f X)) =o[atTop] (fun X => X^2/(log X)^2) := by
  obtain ⟨C,_,h⟩ := small_levels hf
  have he : (fun X => log (log X)) =o[atTop] (fun X => √(log X)) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp_tendsto
        tendsto_log_atTop
  have ht := ((hf.norm_left.add he).tendsto_div_nhds_zero.pow 2).const_mul C
  simp only [Real.norm_eq_abs,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with X hh hu
  rw [Real.norm_eq_abs,abs_of_nonneg (total_nn X _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ X^2/(log X)^2)]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_of_lt hu) (by positivity))

theorem aggregate_pi {f : ℝ → ℝ} (hf : f =o[atTop] (fun X => √(log X))) :
    (fun X => total X (f X)) =o[atTop] (fun X => (piCount X)^2) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [(abstract_aggregate hf).def (show 0 < ε/4 by positivity),
    pnt (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 1] with X he hp hx
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  have ht := pow_le_pow_left₀ (by norm_num; positivity) hp.1 2
  rw [mul_pow,div_pow] at ht
  rw [Real.norm_eq_abs (X^2/(log X)^2),abs_of_nonneg (by positivity : 0 ≤ X^2/(log X)^2)]
    at he
  refine he.trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),piCount]
  linarith [mul_le_mul_of_nonneg_left ht hε.le]

end Products

end
end
end Residues
