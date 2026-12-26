module

public import PrimeResidues.PrimePowersError
public import PrimeResidues.ClassicalInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Siegel–Walfisz estimates with primes and a logarithmic weight -/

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

theorem polylog (A : ℝ) (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, (log X)^A ≤ X^ε := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A he).def (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 1] with X h hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (log_nonneg hx) A),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) ε),one_mul] using h

theorem powers_saving (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 2 ≤ X → 2 * √X * log X ≤ B * X / (log X)^A := by
  obtain ⟨K,hK,h⟩ := log_cost (A+1) (1/2) (by norm_num)
  refine ⟨2*K,by positivity,?_⟩
  intro X hx
  have hp : 0 < X := by linarith
  have hl := log_pos (by linarith : 1 < X)
  rw [le_div_iff₀ (by positivity)]
  have he := h X hx
  rw [← sqrt_eq_rpow,Real.rpow_add_one hl.ne'] at he
  calc
    _ = 2 * √X * ((log X)^A * log X) := by ring
    _ ≤ 2 * √X * (K * √X) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hp.le]

theorem theta_saving (hD : 0 < D) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → ∀ q : ℕ, [NeZero q] →
    ∀ χ : DC q, χ ≠ 1 → (q:ℝ) ≤ (log X)^D →
    ‖theta χ X‖ ≤ K * X / (log X)^A := by
  obtain ⟨U,hu,h⟩ := sw_input hD A
  obtain ⟨V,hv,h'⟩ := powers_saving A
  refine ⟨U+V,by positivity,?_⟩
  intro X hx q _ χ hχ hq
  have hp : ‖psi χ X‖ ≤ U * X / (log X)^A := h X hx q χ hχ hq
  have he := (powers_error χ (by linarith : 1 ≤ X)).trans (h' X hx)
  rw [norm_sub_rev] at he
  rw [add_mul,add_div]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add he hp)).trans_eq (add_comm _ _)


end Distribution

end
end
end Residues
