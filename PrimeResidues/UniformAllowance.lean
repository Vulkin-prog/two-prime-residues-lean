module

public import PrimeResidues.EffectivePlate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for all four divisor variables away from the critical exponent -/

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

/-- The factor φ(q) has already been paid for. No lower bound on q is needed. -/
theorem allowance_scaled (q : ℕ) [NeZero q] (hx : 0 ≤ M) (hy : 0 ≤ N)
    (hu : M ≤ R) (hv : N ≤ R) (hq : (q:ℝ) ≤ R)
    (hz : 1 ≤ Z) (ht : (q.divisors.card:ℝ) ≤ Z) (hl : log (q:ℝ) ≤ 2*Z) :
    allowance q (4*M) (4*N) * q.totient ≤ 1000 * Z^4 * √R * R := by
  have hp := NeZero.pos q
  have hr : 1 ≤ R := le_trans (by exact_mod_cast hp : (1:ℝ) ≤ q) hq
  have h₀ := zero_le_one.trans hz
  have h₁ := zero_le_one.trans hr
  have h₂ : loss q ≤ 108 * Z^4 := by
    rw [loss]
    have hn := log_q q
    calc
      _ ≤ 12 * Z^2 * (3*Z)^2 := by gcongr; linarith
      _ = _ := by ring
  have h₃ : allowance q (4*M) (4*N) * q =
      loss q * √q * (q+4*M+4*N) + (4*M+4*N) := by
    rw [allowance,cost]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q))
    (allowance_nonneg q (by positivity) (by positivity))).trans ?_
  rw [h₃]
  have hc : 1 ≤ Z^4 * √R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hz)
    (Real.one_le_sqrt.mpr hr)
  calc
    _ ≤ 108 * Z^4 * √R * (9*R) + Z^4 * √R * (8*R) := by
      refine add_le_add (mul_le_mul (mul_le_mul h₂ (Real.sqrt_le_sqrt hq) (by positivity)
        (by positivity)) (by linarith) (by positivity) (by positivity)) ?_
      exact (show 4*M + 4*N ≤ 8*R by linarith).trans (le_mul_of_one_le_left (by positivity) hc)
    _ ≤ _ := by linarith [show 0 ≤ Z^4 * √R * R by positivity]

theorem power_budget (hx : 1 ≤ X) (ha : 3*a + 20*ε ≤ 4) :
    (X^ε)^10 * √(X^a) * X^a ≤ X^2 := by
  have hp := zero_lt_one.trans_le hx
  rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
    ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith


theorem price_uniform (q : ℕ) [NeZero q] (hx : 1 < X) (he : 0 < ε)
    (ha : 3*a + 20*ε ≤ 4) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hu : M ≤ X^a) (hv : N ≤ X^a) (hq : (q:ℝ) ≤ X^a)
    (ht : (q.divisors.card:ℝ) ≤ X^ε) (hl : log X ≤ X^ε) :
    260 * (X^ε)^4 * allowance q (4*M) (4*N) * ((q.totient:ℝ) * (log X)^2) ≤
      260000 * X^2 := by
  have hp := zero_lt_one.trans hx
  have hr := Real.one_lt_rpow hx he
  have hl₀ := Real.log_pos hx
  have hq₀ := NeZero.pos q
  have hg : log (q:ℝ) ≤ 2 * X^ε := by
    refine (Real.log_le_log (by positivity) hq).trans ?_
    rw [Real.log_rpow hp]
    exact (mul_le_mul_of_nonneg_right (by linarith : a ≤ 2) hl₀.le).trans (by linarith)
  have hc := allowance_scaled q hm hn hu hv hq hr.le ht hg
  calc
    _ = 260 * (X^ε)^4 * (allowance q (4*M) (4*N) * q.totient) * (log X)^2 := by ring
    _ ≤ 260 * (X^ε)^4 * (1000 * (X^ε)^4 * √(X^a) * X^a) * (X^ε)^2 := by gcongr
    _ = 260000 * ((X^ε)^10 * √(X^a) * X^a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_budget hx.le ha) (by norm_num)

theorem majorant_scaled (q : ℕ) [NeZero q] (hx : 1 < X) (he : 0 < ε)
    (ha : 3*a + 20*ε ≤ 4) (hm : 0 ≤ M) (hn : 0 ≤ N) (hmn : M*N = X^2)
    (hu : M ≤ X^a) (hv : N ≤ X^a) (hq : (q:ℝ) ≤ X^a)
    (ht : (q.divisors.card:ℝ) ≤ X^ε) (hl : log X ≤ X^ε) :
    majorant q (4*M) (4*N) (X^ε) ≤
      (64/ε^2 + 260000) * X^2 / (q.totient * (log X)^2) := by
  have hp := zero_lt_one.trans hx
  have hl₀ := Real.log_pos hx
  have hf := Nat.totient_pos.mpr (NeZero.pos q)
  rw [le_div_iff₀ (by positivity),majorant,add_mul,add_mul,Real.log_rpow hp]
  refine add_le_add (le_of_eq ?_) (price_uniform q hx he ha hm hn hu hv hq ht hl)
  rw [← hmn]
  field_simp
  ring

end PrimePairs

end
end
end Residues
