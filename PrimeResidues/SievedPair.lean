module

public import PrimeResidues.SievedSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted second moment on each conductor prefix -/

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

def scaled (L : ℝ) (S : Finset ℕ) (u : Σ d, DC d) :=
  √((u.1:ℝ) / u.1.totient) * enlarged L S u.2

theorem scaled_square (L : ℝ) (S : Finset ℕ) (n : ℕ) :
    ∑ u ∈ (Icc 1 n).sigma primitive, (scaled L S u)^2 = squareSum L S n := by
  rw [sum_sigma,squareSum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun χ _ => by
    simp only [scaled,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)/d.totient)]

def weighted (L : ℝ) (S T : Finset ℕ) (d : ℕ) :=
  ((d:ℝ)/d.totient) * component L S T d

theorem weighted_nonneg (hl : 0 ≤ L) (S T : Finset ℕ) (d : ℕ) : 0 ≤ weighted L S T d :=
  mul_nonneg (by positivity) (comp_nonneg hl _ _ _)

theorem weighted_cauchy (hl : 0 ≤ L) (S T : Finset ℕ) (n : ℕ) :
    ∑ d ∈ Icc 1 n, weighted L S T d ≤ √(squareSum L S n) * √(squareSum L T n) := by
  have he := Real.sum_mul_le_sqrt_mul_sqrt ((Icc 1 n).sigma primitive)
    (scaled L S) (scaled L T)
  rw [scaled_square,scaled_square,sum_sigma] at he
  refine le_trans (sum_le_sum fun d _ => ?_) he
  rw [weighted,component,mul_sum]
  refine sum_le_sum fun χ _ => ?_
  simp only [scaled,mul_mul_mul_comm (√((d:ℝ)/d.totient)) (enlarged L S χ)
    (√((d:ℝ)/d.totient)),Real.mul_self_sqrt (by positivity : 0 ≤ (d:ℝ)/d.totient)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · exact le_rfl
  · exact mul_nonneg (enlarged_nonneg hl _ _) (enlarged_nonneg hl _ _)

theorem Side.root_square (h : Side L M S) (n : ℕ) :
    √(squareSum L S n) ≤ √7200 * (√M / √L) * (√M + n) := by
  have hm := zero_lt_one.trans_le h.one
  have hl := zero_lt_one.trans_le h.logarithm
  refine (Real.sqrt_le_sqrt (h.mean_square n)).trans ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity), Real.sqrt_div hm.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hm.le,
    show 0 ≤ √M * (n:ℝ) by positivity]⟩

theorem weighted_prefix (hs : Side L M S) (ht : Side L N T)
    (hx : 0 ≤ X) (h : M*N=X^2) (n : ℕ) :
    ∑ d ∈ Icc 1 n, weighted L S T d ≤
      (7200 * (X/L)) * (X + (√M+√N)*n + (n:ℝ)^2) := by
  have hm := zero_lt_one.trans_le hs.one
  have hl := zero_lt_one.trans_le hs.logarithm
  refine (weighted_cauchy hl.le S T n).trans ((mul_le_mul (hs.root_square n)
    (ht.root_square n) (by positivity) (by positivity)).trans (le_of_eq ?_))
  have he : √M * √N = X := by rw [← Real.sqrt_mul hm.le,h,Real.sqrt_sq hx]
  calc
    _ = ((√7200)^2 * ((√M*√N) / (√L)^2)) *
        (√M * √N + (√M + √N) * n + (n:ℝ)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7200),Real.sq_sqrt hl.le,he]


end Distribution

end
end
end Residues
