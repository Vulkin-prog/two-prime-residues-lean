module

public import PrimeResidues.ConductorWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum over the complementary factor first to retain the sharp linear term -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

def cost (L : ℝ) (S T : Finset ℕ) (n : ℕ) :=
  ∑ d ∈ Icc 1 n, (d.totient:ℝ)⁻¹ * component L S T d

theorem cofactor_sum (hl : 0 ≤ L) (S T : Finset ℕ) (Z : ℝ) :
    twistSum L S T Z ≤
      ∑ m ∈ Icc 1 ⌊Z⌋₊, (m.totient:ℝ)⁻¹ * cost L S T (⌊Z⌋₊/m) := by
  calc
    _ = ∑ q ∈ Icc 1 ⌊Z⌋₊, ∑ m ∈ q.divisors,
        (q.totient:ℝ)⁻¹ * component L S T (q/m) := by
      refine sum_congr rfl fun q hq => ?_
      let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      rw [by_conductor, ← Nat.sum_div_divisors q (component L S T),mul_sum]
    _ ≤ _ := by
      rw [Sieve.divisors_swap]
      refine sum_le_sum fun m hm => ?_
      have mp : 0 < m := (mem_Icc.mp hm).1
      rw [cost,mul_sum]
      refine sum_le_sum fun d hd => ?_
      have dp : 0 < d := (mem_Icc.mp hd).1
      have mt := Nat.totient_pos.mpr mp
      have dt := Nat.totient_pos.mpr dp
      rw [Nat.mul_div_cancel_left d mp,← mul_assoc,← mul_inv]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.totient_super_multiplicative m d))
        (comp_nonneg hl _ _ _)

/-- An affine primitive bound costs a logarithm on its intercept alone. -/
theorem affine_lift (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : 1 ≤ Y) (hz : Z ≤ Y)
    (h : ∀ n : ℕ, (n:ℝ) ≤ Y → cost L S T n ≤ A + B*n) :
    twistSum L S T Z ≤ 4*(1+log Y)*A + 4*B*⌊Z⌋₊ := by
  have hn : (⌊Z⌋₊ : ℝ) ≤ Y :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (by linarith))
  refine (cofactor_sum hl S T Z).trans ?_
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊Z⌋₊, ((m.totient:ℝ)⁻¹ * A +
        (m.totient:ℝ)⁻¹ * (m:ℝ)⁻¹ * (B * ⌊Z⌋₊)) := by
      refine sum_le_sum fun m hm => ?_
      have mp : 0 < m := (mem_Icc.mp hm).1
      have ht := h (⌊Z⌋₊/m) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hn)
      refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
      rw [mul_add]
      refine add_le_add le_rfl ?_
      have hd : (↑(⌊Z⌋₊/m):ℝ) ≤ (⌊Z⌋₊:ℝ) * (m:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self ⌊Z⌋₊ m
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hb)
        (by positivity)) (le_of_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,mul_assoc 4 B]
      exact add_le_add (mul_le_mul_of_nonneg_right (phi_log hy hn) ha)
        (mul_le_mul_of_nonneg_right (Sieve.totient_series _) (by positivity))


end Distribution

end
end
end Residues
