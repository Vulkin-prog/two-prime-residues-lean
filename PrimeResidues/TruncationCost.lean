module

public import PrimeResidues.SievedDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Increment estimates for the two Bonferroni errors -/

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

def tailRate (k : ℕ) (x : ℝ) : ℝ := x^(k+1) / (k+1).factorial

theorem pow_increment (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + (k+1:ℝ) * x^k * y ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+y) (k+1),Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy))
    rw [pow_succ x (k+1),pow_succ x k]
    nlinarith only [show 0 ≤ ((k:ℝ)+1) * x^k * y^2 by positivity]

theorem rate_increment (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    tailRate (k+1) x + y * tailRate k x ≤ tailRate (k+1) (x+y) := by
  have he := pow_increment hx hy (k+1)
  have hn := Nat.factorial_pos (k+1)
  have hn' : 0 < ((k+1).factorial:ℝ) := by exact_mod_cast hn
  unfold tailRate
  rw [Nat.factorial_succ (k+1),Nat.cast_mul]
  field_simp
  simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,mul_comm,mul_left_comm] using he

theorem round_increment (hx : 0 ≤ x) (k : ℕ) :
    x^(k+1) + x^k ≤ (x+1)^(k+1) := by
  apply le_trans _ (pow_increment hx (by norm_num : (0:ℝ) ≤ 1) k)
  nlinarith only [show 0 ≤ (k:ℝ)*x^k by positivity]

end Density

end
end
end Residues
