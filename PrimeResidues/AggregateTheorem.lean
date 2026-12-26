module

public import PrimeResidues.LevelHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both conclusions of Theorem 1.2 with a common absolute threshold -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Aggregate

open PrimePairs Hyperbola Transfer Distribution Omitted Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ : ℝ} {I J : Set ℝ}

theorem power_side (hx : 1 < X) (hmn : M*N=X^2)
    (hm : X^(2-a) ≤ M) (hn : M ≤ N) : N ≤ X^a := by
  have hp := zero_lt_one.trans hx
  have hm' := (Real.rpow_pos_of_pos hp _).trans_le hm
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (2-a))
  rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_two,← hmn]
  exact mul_le_mul_of_nonneg_right hm (hm'.le.trans hn)

theorem power_conditions (ha : a < 4/3) (hx : 1 < X)
    (hmn : X = √(M*N)) (hm : X^(2-a) ≤ M) (hn : M ≤ N) :
    M*N=X^2 ∧ X^(1/2:ℝ) ≤ M ∧ N ≤ X^a := by
  have hp := zero_lt_one.trans hx
  have hm' := (Real.rpow_pos_of_pos hp _).le.trans hm
  have he := (Real.sqrt_eq_iff_eq_sq (mul_nonneg hm' (hm'.trans hn)) hp.le).mp hmn.symm
  exact ⟨he,(Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1/2 ≤ 2-a)).trans hm,
    power_side hx he hm hn⟩

/-- At every fixed a below 4/3. No lower bound on Q is used. -/
theorem aggregate_strong (ha : a < 4/3) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ,
      X = √(M*N) → X^(2-a) ≤ M → M ≤ N →
      (∀ B : ℝ, 0 ≤ B → B ≤ (a-1)*log X →
        ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ C * bill X M B) ∧
      (∀ Q : ℝ, Q ≤ X^a →
        ∑ n ∈ dyad Q, E n M N ≤ K*X^2/(log X)^3 * height X M Q) := by
  obtain ⟨C,hC,h⟩ := all_levels ha
  obtain ⟨K,hK,hw⟩ := any_dyad ha
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [h,hw,eventually_gt_atTop 1] with X hc hk hx M N he hm hn
  obtain ⟨hmn,hM,hN⟩ := power_conditions ha hx he hm hn
  exact ⟨fun B hb ht => hc M N B hmn hM hn hN hb ht,
    fun Q hq => hk M N Q hmn hM hn hN hq⟩

/-- Equations (all) and (one). D may even vary with the parameters. -/
theorem theorem_1_2 :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ,
      X = √(M*N) → X^(9/10:ℝ) ≤ M → M ≤ N →
      (∀ B : ℝ, 0 ≤ B → B ≤ log X/10 →
        ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ C * bill X M B) ∧
      (∀ D Q : ℝ, 0 < D → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
        ∑ n ∈ dyad Q, E n M N ≤ K*X^2/(log X)^3 * height X M Q) := by
  obtain ⟨C,K,hC,hK,h⟩ := aggregate_strong (by norm_num : (11/10:ℝ) < 4/3)
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [h] with X hw M N he hm hn
  obtain ⟨h₁,h₂⟩ := hw M N he (by rwa [show (2:ℝ)-11/10=9/10 by norm_num]) hn
  exact ⟨fun B hb ht => h₁ B hb (by linarith),fun _ Q _ _ hq => h₂ Q hq⟩


end Aggregate

end
end
end Residues
