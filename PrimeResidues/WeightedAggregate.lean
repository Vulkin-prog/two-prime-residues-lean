module

public import PrimeResidues.WeightedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmically weighted form of the cumulative bound -/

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

theorem weight_factor (hx : 5 ≤ X) (hq : 0 < q) :
    weightedE q X ≤ 4*(log X)^2 * E q X X := by
  let : NeZero q := ⟨hq.ne'⟩
  have hp : 0 < X := by linarith
  have ho : (1:ℝ) ≤ (↑(⌊4*X⌋₊+1):ℝ) := by norm_cast; omega
  have hw : (↑(⌊4*X⌋₊+1):ℝ) ≤ X^2 := by
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith [Nat.floor_le (by positivity : 0 ≤ 4*X)]
  have he := log_le_log (zero_lt_one.trans_le ho) hw
  rw [log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  refine (weighted_max hp).trans (mul_le_mul_of_nonneg_right ?_ (E_nonneg q X X))
  exact (pow_le_pow_left₀ (log_nonneg ho) he 2).trans_eq (by ring)

theorem weighted (ha : 1 ≤ a) (ha' : a < 4/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ (a-1)*log X →
      ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, weightedE n X ≤
      C * (X^2 * (B+log (log X))^2 / log X) := by
  obtain ⟨C,_,hc,_,h⟩ := aggregate_strong ha'
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 5] with X he hx B hb hu
  have ht : 1 < X := by linarith
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hm : X^(2-a) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht.le
      (show 2-a ≤ 1 by linarith)
  have hw := (he X X (Real.sqrt_mul_self hp.le).symm hm le_rfl).1 B hb hu
  rw [bill,div_self hp.ne',log_one,add_zero] at hw
  refine (sum_le_sum (s:=Icc 1 ⌊X*exp B⌋₊) fun n hn =>
    weight_factor hx (mem_Icc.mp hn).1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*(log X)^2)).trans_eq ?_
  field_simp

end Products

end
end
end Residues
