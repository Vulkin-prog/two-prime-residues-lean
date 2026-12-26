module

public import PrimeResidues.FiniteInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diagonalizing the least common multiple kernel on finite downsets -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

def gram (S : Finset ℕ) (a b : ℕ → ℝ) :=
  ∑ d ∈ S, ∑ e ∈ S, a d * b e / (d.lcm e:ℝ)

def lift (S : Finset ℕ) (y : ℕ → ℝ) (d : ℕ) := (d:ℝ) * inverse S y d

theorem Closed.gcd_form (hs : Closed S) (y z : ℕ → ℝ) :
    gram S (lift S y) (lift S z) =
      ∑ d ∈ S, ∑ e ∈ S, (d.gcd e:ℝ) * inverse S y d * inverse S z e := by
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  have h := Nat.lcm_pos (hs.positive hd) (hs.positive he)
  have heq : (d.gcd e:ℝ) * (d.lcm e:ℝ) = d * (e:ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  rw [div_eq_iff (by positivity)]
  unfold lift
  calc
    _ = ((d:ℝ)*e) * inverse S y d * inverse S z e := by ring
    _ = _ := by rw [← heq]; ring

theorem Closed.gcd_expand (hs : Closed S) (hd : d ∈ S) (_he : e ∈ S) (u v : ℝ) :
    (d.gcd e:ℝ)*u*v = ∑ n ∈ S, (n.totient:ℝ) *
      (if n ∣ d then u else 0) * (if n ∣ e then v else 0) := by
  have hh := hs.divisors hd (Nat.gcd_dvd_left d e)
  have hc : (d.gcd e:ℝ) = ∑ n ∈ S with n ∣ d.gcd e, (n.totient:ℝ) := by
    rw [hs.filter hh, ← Nat.cast_sum,Nat.sum_totient]
  rw [hc, sum_filter,sum_mul,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n ∣ d <;> by_cases he' : n ∣ e <;> simp [Nat.dvd_gcd_iff,hn,he']

theorem Closed.diagonalize (hs : Closed S) (y z : ℕ → ℝ) :
    gram S (lift S y) (lift S z) = ∑ t ∈ S, (t.totient:ℝ) * y t * z t := by
  rw [hs.gcd_form]
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ t ∈ S, (t.totient:ℝ) *
        (if t ∣ d then inverse S y d else 0) * (if t ∣ e then inverse S z e else 0) :=
      sum_congr rfl fun d hd => sum_congr rfl fun e he => hs.gcd_expand hd he _ _
    _ = _ := by
      conv_lhs => enter [2,d]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      simp only [← mul_sum, ← sum_filter, hs.invert z ht]
      rw [← sum_mul,← mul_sum, ← sum_filter,hs.invert y ht]


end Sieve

end
end
end Residues
