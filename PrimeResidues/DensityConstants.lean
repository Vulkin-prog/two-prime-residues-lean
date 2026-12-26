module

public import PrimeResidues.StrictProportions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact rational certificates for the two proportion thresholds -/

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

theorem power_proportion (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hb : b ≤ 1) (h : 599*δ + log (1/(599*δ))^19 / (Nat.factorial 19:ℝ) < 1-b) :
    proportion A δ b := by
  apply proportion_limit ha hd hd' (by decide : Even 18) (by norm_num) hb
  have he : (33*δ)/(33/599) = 599*δ := by ring
  have he' : (33/599)/(33*δ) = 1/(599*δ) := by field_simp
  rw [budget,he,he']
  exact h

theorem small_log : log ((70000:ℝ)/599) ≤ 24/5 := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h : (27:ℝ)/10 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hi : ((70000:ℝ)/599)^5 ≤ (exp (24/5))^5 := by
    refine le_trans (b:=((27:ℝ)/10)^24) (by norm_num) ?_
    apply le_trans (pow_le_pow_left₀ (by norm_num) h 24)
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity) hi

theorem large_log : log ((1000:ℝ)/599) ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith [Real.exp_one_gt_two]

theorem proportion_of_cap (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hb : b ≤ 1) (hw : log (1/(599*δ)) ≤ K)
    (h : 599*δ + K^19 / (Nat.factorial 19:ℝ) < 1-b) :
    proportion A δ b := by
  have ht : 0 ≤ log (1/(599*δ)) := log_nonneg ((one_le_div (by positivity : 0 < 599*δ)).2 (by linarith))
  refine power_proportion ha hd hd' hb (lt_of_le_of_lt ?_ h)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ht hw _) (by positivity))

theorem numerical (ha : 0 < A) :
    proportion A (1/70000) (9913/10000) ∧ proportion A (1/1000) (4009/10000) := by
  constructor
  · apply proportion_of_cap ha (by norm_num) (by norm_num) (by norm_num) (K:=24/5)
    · convert small_log using 2
      norm_num
    · norm_num [Nat.factorial]
  · apply proportion_of_cap ha (by norm_num) (by norm_num) (by norm_num) (K:=1)
    · convert large_log using 2
      norm_num
    · norm_num [Nat.factorial]

theorem weaken (h : proportion A δ b) (hb : a ≤ b) : proportion A δ a := by
  unfold proportion at *
  filter_upwards [h] with Q hq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (by positivity)) hq

/-- All three assertions of Theorem 1.1 at one common threshold. -/
theorem theorem_1_1 (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      (∀ V : ℝ, 1 ≤ V → V ≤ Q^(1/10:ℝ) →
        ((exceptional A Q V).card:ℝ) ≤ C * (Q * (log V + log (log Q)) / log Q)) ∧
      99/100 * ((dyad Q).card:ℝ) < ((majority A Q (Q^(1/70000:ℝ))).card:ℝ) ∧
      37/100 * ((dyad Q).card:ℝ) < ((majority A Q (Q^(1/1000:ℝ))).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := exceptions ha
  obtain ⟨h₁,h₂⟩ := numerical ha
  have he := weaken h₁ (by norm_num : (99:ℝ)/100 ≤ 9913/10000)
  have he' := weaken h₂ (by norm_num : (37:ℝ)/100 ≤ 4009/10000)
  unfold proportion at he he'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he,he'] with Q hq h₃ h₄
  exact ⟨fun V hv _ => hq V hv,h₃,h₄⟩

end Density

end
end
end Residues
