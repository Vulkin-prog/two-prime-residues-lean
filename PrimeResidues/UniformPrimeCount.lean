module

public import PrimeResidues.UniformAllowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime counting and a common threshold for the two sides -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

def primeHyp (X ε : ℝ) :=
  ∀ Y : ℝ, X^ε ≤ Y → ((primes Y).card:ℝ) ≤ 4 * Y / (ε * log X)

theorem eventually_hyp (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, primeHyp X ε := by
  obtain ⟨Y₀,hh⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop Y₀)] with X hx hY
  intro Y hy
  have hp := zero_lt_one.trans hx
  have hy₀ := (Real.one_lt_rpow hx he).trans_le hy
  have hy₁ := zero_lt_one.trans hy₀
  have hl := Real.log_pos hx
  have hl' : ε * log X ≤ log Y := Real.log_rpow hp ε ▸
    Real.log_le_log (by positivity) hy
  rw [primes,Nat.primesLE_card_eq_primeCounting]
  refine (hh _ (hY.trans hy)).trans ?_
  have he' : Real.log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right he' hy₁.le)
    (by positivity) hl'

theorem prime_mean (q : ℕ) [NeZero q] (hx : 1 < X) (he : 0 < ε) (hh : primeHyp X ε)
    (hmn : M*N = X^2) (hm : X^ε ≤ 4*M) (hn : X^ε ≤ 4*N) :
    fullMean q (4*M) (4*N) ≤
      (256/ε^2) * X^2 / (q.totient * (log X)^2) := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hf := Nat.totient_pos.mpr (NeZero.pos q)
  have hu := (Nat.cast_nonneg _).trans (hh _ hm)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (hh _ hm) (hh _ hn) (by positivity) hu) (Nat.cast_nonneg q.totient)).trans_eq ?_
  rw [← hmn]
  field_simp
  ring

theorem log_eventually (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, log X ≤ X^ε := by
  filter_upwards [(isLittleO_log_rpow_atTop he).def (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 1] with X h hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) ε),one_mul] using h


end PrimePairs

end
end
end Residues
