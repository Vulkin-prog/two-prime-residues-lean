module

public import PrimeResidues.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bound for moduli without a prime of multiplicity one -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def cost := 8 * massC * chebC

theorem cost_pos : 0 < cost := by
  have := massC_pos; have := chebC_pos; unfold cost; positivity

theorem cardinal (U P : ℝ) (hq : 0 < Q) :
    ((badDyad U P Q).card:ℝ) / (2*Q) ≤ ∑ n ∈ badDyad U P Q, invPhi n := by
  have he (n) (hn : n ∈ badDyad U P Q) : 1/(2*Q) ≤ invPhi n := by
    have hh := (mem_filter.mp hn).1
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (dyad_pos hh))
      ((mem_dyad hq.le).mp hh).2).trans (by rw [one_div]; exact invPhi_lower (dyad_pos hh))
  refine le_trans ?_ (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]

/-- A variable upper prime cutoff, with an absolute constant. -/
theorem mass_bad (hq : 2 ≤ Q) (hu : 2 ≤ U) (hp : U ≤ P) (hx : P ≤ 2*Q) :
    ∑ n ∈ badDyad U P Q, invPhi n ≤ cost * log U / log P := by
  have hq0 : 0 < Q := by linarith
  have hp0 : 0 < log P := log_pos (by linarith)
  have hl : 0 < log Q := log_pos (by linarith)
  have hu0 : 0 < log U := log_pos (by linarith)
  have hl2 : log (2*Q) ≤ 2*log Q := by
    rw [log_mul (by norm_num) hq0.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hq]
  have hc := chebC_pos
  have hm := massC_pos
  rw [le_div_iff₀ hp0]
  apply le_of_mul_le_mul_left _ hl
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (reindex U P hq0) hp0.le).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mass_with_log hu hp hx) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_right hl2
    (by positivity : 0 ≤ massC * log U * (4*chebC))
  unfold cost
  linarith


theorem power_cutoff (hq : 0 ≤ Q) (hu : 2 ≤ U) (ha : 1 ≤ A)
    (hp : P = Q ^ (1 / A) / 2) (hup : U ≤ P) :
    ∑ n ∈ badDyad U P Q, invPhi n ≤ (2*A*cost) * log U / log Q := by
  have ha0 : 0 < A := by linarith
  have hq1 : 1 < Q := by
    by_contra! h
    linarith [Real.rpow_le_one hq h (show 0 ≤ 1 / A by positivity)]
  have he := rpow_le_self_of_one_le hq1.le (show 1/A ≤ 1 by
    rw [div_le_iff₀ ha0,one_mul]; exact ha)
  have hh : 2 ≤ Q := by linarith
  have hl := log_pos hq1
  have hu0 : 0 < log U := log_pos (by linarith)
  have hp0 : 0 < log P := log_pos (by linarith)
  have hc := cost_pos
  have hq0 : 0 < Q := by linarith
  have hi : log Q ≤ 2*A*log P := by
    have hh' : log 2 ≤ log P := log_le_log (by norm_num) (hu.trans hup)
    have hlog : log P = (1/A) * log Q - log 2 := by
      rw [hp,log_div (by positivity) (by norm_num),log_rpow hq0]
    have hl' : log Q ≤ (2*log P)*A := by
      rw [←div_le_iff₀ ha0,div_eq_inv_mul]
      rw [one_div] at hlog
      linarith
    linarith
  refine (mass_bad hh hu hup (by linarith)).trans ?_
  rw [div_le_div_iff₀ hp0 hl]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)

/-- Lemma 3.1, with no limit condition on U and also at the endpoint U = P. -/
theorem lemma_3_1 (hq : 0 ≤ Q) (hu : 2 ≤ U)
    (hp : P = Q ^ ((1:ℝ) / 19) / 2) (hup : U ≤ P) :
    ((badDyad U P Q).card:ℝ) / (2*Q) ≤ ∑ n ∈ badDyad U P Q, invPhi n ∧
    ∑ n ∈ badDyad U P Q, invPhi n ≤ 38 * cost * log U / log Q := by
  have hq0 : 0 < Q := by
    rcases hq.eq_or_lt with h | h
    · rw [←h,zero_rpow (by norm_num),zero_div] at hp
      linarith
    · exact h
  refine ⟨cardinal _ _ hq0,?_⟩
  have ht := power_cutoff hq hu (by norm_num : (1:ℝ)≤19) hp hup
  norm_num at ht
  exact ht

end Omitted

end
end
end Residues
