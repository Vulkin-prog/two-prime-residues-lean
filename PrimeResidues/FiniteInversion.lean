module

public import PrimeResidues.SieveSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Möbius inversion on arbitrary finite divisor-closed sets -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

/-- This shape condition suffices for both inversion and diagonalization. -/
structure Closed (S : Finset ℕ) : Prop where
  positive : ∀ ⦃d⦄, d ∈ S → 0 < d
  divisors : ∀ ⦃d⦄, d ∈ S → ∀ ⦃e⦄, e ∣ d → e ∈ S

theorem closed (q N : ℕ) : Closed (support q N) :=
  ⟨fun _ h => pos h,fun _ h _ he => down he h⟩

theorem selector (k : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors with k ∣ d, (μ (n/d):ℝ)) = if n = k then 1 else 0 := by
  have he := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => if m = k then (1:ℝ) else 0)
    (g := fun m => if k ∣ m then (1:ℝ) else 0)
  rw [sum_filter]
  rw [← Nat.sum_divisorsAntidiagonal' (fun d j => if k ∣ j then (μ d:ℝ) else 0)]
  simpa only [mul_ite, mul_one, mul_zero] using
    he.mp (fun m hm => by simp [Nat.mem_divisors,hm.ne']) n hn

theorem Closed.filter (hs : Closed S) (hn : n ∈ S) :
    S.filter (fun d => d ∣ n) = n.divisors := by
  ext d
  rw [mem_filter,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,(hs.positive hn).ne'⟩,fun h => ⟨hs.divisors hn h.1,h.1⟩⟩

/-- Inverse transform on the poset of divisors, before the final factor d. -/
def inverse (S : Finset ℕ) (y : ℕ → ℝ) (d : ℕ) :=
  ∑ n ∈ S with d ∣ n, (μ (n/d):ℝ) * y n

theorem Closed.invert (hs : Closed S) (y : ℕ → ℝ) (ht : t ∈ S) :
    ∑ d ∈ S with t ∣ d, inverse S y d = y t := by
  unfold inverse
  conv_lhs => enter [2,d]; rw [sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ S, (if n = t then 1 else 0) * y n := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← sum_mul, ← selector t (hs.positive hn), ← hs.filter hn]
      congr 2
      ext d
      simp only [mem_filter,and_right_comm]
    _ = y t := by simp [ite_mul,ht]


end Sieve

end
end
end Residues
