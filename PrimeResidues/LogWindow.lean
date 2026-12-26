module

public import PrimeResidues.PrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The main integral for the reciprocal sum of primes -/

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

open Strip MeasureTheory

def kernelLog (x : ℝ) := x⁻¹ / log x

theorem log_continuous (ha : 1 < a) (b : ℝ) :
    ContinuousOn kernelLog (Set.Icc a b) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (zero_lt_one.trans (ha.trans_le hx.1)).ne'
  exact (continuousOn_id.inv₀ hp).div (continuousOn_id.log hp)
    (fun x hx => (log_pos (ha.trans_le hx.1)).ne')

theorem main_integral (ha : 1 < a) (hb : a ≤ b) :
    ∫ x in Set.Ioc a b, kernelLog x = log (log b) - log (log a) := by
  rw [← intervalIntegral.integral_of_le hb]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hb]
    intro x hx
    have he := ha.trans_le hx.1
    exact (Real.hasDerivAt_log (zero_lt_one.trans he).ne').log (log_pos he).ne'
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]; exact log_continuous ha b

theorem main_log (hx : 1 < X) : 1/X^2 * (X/log X) = kernelLog X := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  unfold kernelLog
  field_simp

theorem lower_integral (ha : 1 < a) (hb : a ≤ b)
    (h : ∀ x, a ≤ x → K * (x/log x) ≤ piCount x) :
    K * (log (log b) - log (log a)) ≤ ∫ x in Set.Ioc a b, 1/x^2*piCount x := by
  rw [← main_integral ha hb,← integral_const_mul]
  have hi := (continuousOn_const (c:=K)).mul (log_continuous ha b)
  refine setIntegral_mono_on (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (pi_integrable (zero_lt_one.trans ha) b) measurableSet_Ioc fun x hx => ?_
  rw [← main_log (ha.trans hx.1),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ hx.1.le) (by positivity)

theorem upper_integral (ha : 1 < a) (hb : a ≤ b)
    (h : ∀ x, a ≤ x → piCount x ≤ K * (x/log x)) :
    (∫ x in Set.Ioc a b, 1/x^2*piCount x) ≤ K * (log (log b) - log (log a)) := by
  rw [← main_integral ha hb,← integral_const_mul]
  have hi := (continuousOn_const (c:=K)).mul (log_continuous ha b)
  refine setIntegral_mono_on (pi_integrable (zero_lt_one.trans ha) b)
    (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioc fun x hx => ?_
  rw [← main_log (ha.trans hx.1),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ hx.1.le) (by positivity)


end Density

end
end
end Residues
