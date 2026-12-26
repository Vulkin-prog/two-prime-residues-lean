module

public import PrimeResidues.IndividualPlate
import LeanLab.PNTPort.PsiChi.Final
import LeanLab.PNTPort.BV.Helpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The classical nonprincipal character input and its ineffective constants -/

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

/-- The nonprincipal estimate in the classical Siegel–Walfisz range. -/
theorem sw_input (hD : 0 < D) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, [NeZero q] →
    ∀ χ : DC q, χ ≠ 1 → (q:ℝ) ≤ (log x)^D →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) * χ n‖ ≤ C * x / (log x)^A := by
  obtain ⟨c,K,hc,h⟩ := LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound D hD
  obtain ⟨B,hB,hb⟩ := LeanLab.PNTPort.BV.exp_neg_sqrt_log_le c hc A
  refine ⟨(|K|+1)*B,by positivity,?_⟩
  intro x hx q _ χ hχ hq
  have hp : 0 < x := by linarith
  refine (h x hx q χ hχ hq).trans ?_
  calc
    _ ≤ ((|K|+1)*x) * (B / (log x)^A) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hp.le)
        (hb x hx) (exp_pos _).le (by positivity)
    _ = _ := by ring

theorem log_cost (A ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → (log x)^A ≤ K * x^ε :=
  LeanLab.PNTPort.BV.log_rpow_le_rpow A ε he

theorem prime_count_cost (hq : 0 < q) :
    (q.primeFactors.card : ℝ) * log 2 ≤ log q :=
  LeanLab.PNTPort.BV.card_primeFactors_mul_log_two_le hq


end Distribution

end
end
end Residues
