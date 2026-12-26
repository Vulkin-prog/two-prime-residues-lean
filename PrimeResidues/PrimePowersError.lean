module

public import PrimeResidues.IndividualPlate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the higher prime powers in a Dirichlet twist -/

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

def theta (χ : DC q) (X : ℝ) :=
  ∑ p ∈ primes X, (log p:ℂ) * χ p

def psi (χ : DC q) (X : ℝ) :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) * χ n

theorem prime_filter (X : ℝ) :
    primes X = (Icc 1 ⌊X⌋₊).filter Nat.Prime := by
  ext m
  rw [primes,Nat.mem_primesLE,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

theorem theta_le (χ : DC q) (hx : 0 ≤ X) : ‖theta χ X‖ ≤ log 4 * X := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hx)
  rw [theta,Chebyshev.theta_eq_sum_primesLE]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl (χ.norm_le_one _)

theorem powers_error (χ : DC q) (hx : 1 ≤ X) :
    ‖psi χ X - theta χ X‖ ≤ 2 * √X * log X := by
  let L := ArithmeticFunction.vonMangoldt
  have he : Chebyshev.psi X = ∑ n ∈ Icc 1 ⌊X⌋₊, L n := by
    rw [Chebyshev.psi,show Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ by ext n; simp; omega]
  have hw : Chebyshev.theta X = ∑ n ∈ Icc 1 ⌊X⌋₊,
      (if n.Prime then log (n:ℝ) else 0) := by
    rw [Chebyshev.theta_eq_sum_primesLE,←sum_filter,←prime_filter,primes]
  refine le_trans ?_ ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx))
  rw [he,hw,← sum_sub_distrib,psi,theta,prime_filter,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  change ‖(L n:ℂ) * χ n - _‖ ≤ _
  by_cases hn : n.Prime
  · have hl : L n = log n := ArithmeticFunction.vonMangoldt_apply_prime hn
    simp [hn,hl]
  · have hl : 0 ≤ L n := ArithmeticFunction.vonMangoldt_nonneg
    simp only [ite_eq_right hn,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hl]
    exact mul_le_of_le_one_right hl (χ.norm_le_one _)


end Distribution

end
end
end Residues
