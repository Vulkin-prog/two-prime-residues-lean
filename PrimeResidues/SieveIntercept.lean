module

public import PrimeResidues.SievedConductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two sides need only exceed the square root of the common scale -/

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

theorem scale_root (hx : 0 < X) (hm : X^(1/2:ℝ) ≤ M)
    (hu : U ≤ X^(1/4:ℝ)) : U ≤ √M := by
  refine hu.trans ?_
  rw [Real.le_sqrt (by positivity) ((Real.rpow_pos_of_pos hx _).le.trans hm),
    ← Real.rpow_mul_natCast hx.le]
  norm_num
  exact hm

theorem middle_price (hm : 0 ≤ M) (hx : 0 ≤ X) (hu : 0 < U)
    (hmn : M*N=X^2) (hm' : U*L ≤ √M) (hn' : U*L ≤ √N)
    (he : 1+log Y ≤ 3*L) :
    X/U + (√M+√N)*(1+log Y) ≤ 7 * (X/U) := by
  have he' : √M * √N = X := by rw [← Real.sqrt_mul hm,hmn,Real.sqrt_sq hx]
  have h₁ : √M*L ≤ X/U := by
    rw [le_div_iff₀ hu,← he']
    exact (le_of_eq (by ring : √M*L*U=√M*(U*L))).trans
      (mul_le_mul_of_nonneg_left hn' (by positivity))
  have h₂ : √N*L ≤ X/U := by
    rw [le_div_iff₀ hu,← he',mul_comm (√M)]
    exact (le_of_eq (by ring : √N*L*U=√N*(U*L))).trans
      (mul_le_mul_of_nonneg_left hm' (by positivity))
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ √M+√N by positivity)]

theorem intercept_bound (hm : 0 ≤ M) (hx : 0 ≤ X) (hu : 0 < U)
    (hmn : M*N=X^2) (hm' : U*L ≤ √M) (hn' : U*L ≤ √N)
    (he : 1+log Y ≤ 3*L) (hy : 1 ≤ Y) (hl : 1 ≤ L) (K : ℝ) :
    4*(1+log Y) *
      intercept X Y L M N U (K*(M/(U*L))) (K*(N/(U*L))) ≤
        (12*(K^2+50400)) * (X^2/U) := by
  have hl' := zero_lt_one.trans_le hl
  have hy' := log_nonneg hy
  have sm : U * (K * (M/(U*L)) * (K * (N/(U*L)))) ≤ K^2 * (X^2 / (U*L)) := by
    calc
      _ = K^2 * (X^2 / (U*L)) / L := by rw [← hmn]; field_simp
      _ ≤ _ := div_le_self (by positivity) hl
  have big := mul_le_mul_of_nonneg_left (middle_price hm hx hu hmn hm' hn' he)
    (show 0 ≤ 7200 * (X/L) by positivity)
  have he' := mul_le_mul_of_nonneg_left (add_le_add sm big)
    (show 0 ≤ 4*(1+log Y) by positivity)
  refine he'.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) ?_
  exact le_of_eq (by field_simp; ring)


end Distribution

end
end
end Residues
