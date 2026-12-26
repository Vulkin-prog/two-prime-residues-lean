module

public import PrimeResidues.SieveGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact Selberg weights on squarefree divisors prime to an arbitrary modulus -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

def transformed (q N s : ℕ) := (μ s:ℝ) * (s.totient:ℝ)⁻¹ / mass q N

def weight (q N : ℕ) := lift (support q N) (transformed q N)

theorem mobius_sq (hs : s ∈ support q N) : (μ s:ℝ)^2 = 1 := by
  have he := ArithmeticFunction.moebius_sq (n := s)
  rw [ite_eq_left (mem_support.mp hs).2.1] at he
  exact_mod_cast he

theorem mass_pos (q : ℕ) (hn : 1 ≤ N) : 0 < mass q N :=
  zero_lt_one.trans_le (mass_ge_one q hn)

theorem weight_one (q : ℕ) (hn : 1 ≤ N) : weight q N 1 = 1 := by
  simp only [weight,lift,inverse, Nat.cast_one,one_mul,one_dvd, filter_true,
    Nat.div_one]
  calc
    _ = ∑ n ∈ support q N, (n.totient:ℝ)⁻¹ / mass q N := by
      refine sum_congr rfl fun n h => ?_
      rw [transformed, ← mul_div_assoc, ← mul_assoc, ← sq, mobius_sq h,one_mul]
    _ = 1 := by rw [← sum_div]; exact div_self (mass_pos q hn).ne'

theorem transform_eq (q N : ℕ) (hs : s ∈ support q N) :
    ∑ d ∈ support q N with s ∣ d, weight q N d / d = transformed q N s := by
  refine Eq.trans ?_ ((closed q N).invert (transformed q N) hs)
  refine sum_congr rfl fun d hd => ?_
  have h := pos (mem_filter.mp hd).1
  exact mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)

theorem exact_cost (q : ℕ) (hn : 1 ≤ N) :
    gram (support q N) (weight q N) (weight q N) = (mass q N)⁻¹ := by
  rw [weight,(closed q N).diagonalize]
  calc
    _ = ∑ s ∈ support q N, (s.totient:ℝ)⁻¹ / mass q N ^ 2 := by
      refine sum_congr rfl fun s hs => ?_
      have ht := pos_phi hs
      rw [mul_assoc, ← sq, transformed, div_pow,mul_pow, mobius_sq hs, one_mul]
      field_simp
    _ = _ := by
      rw [← sum_div]
      change mass q N / mass q N ^ 2 = _
      have h := mass_pos q hn
      field_simp


end Sieve

end
end
end Residues
