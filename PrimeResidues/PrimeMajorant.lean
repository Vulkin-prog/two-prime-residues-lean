module

public import PrimeResidues.DoubleSieve
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform upper bound for prime pairs in one reduced class -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z R A B : ℝ}

variable [NeZero q]

def primes (X : ℝ) := Nat.primesLE ⌊X⌋₊

def primePairs (X Y : ℝ) (a : (ZMod q)ˣ) :=
  ∑ p ∈ primes X, ∑ r ∈ primes Y, indicator a p r

theorem mem_primes (hx : 0 ≤ X) :
    p ∈ primes X ↔ p.Prime ∧ (p:ℝ) ≤ X := by
  rw [primes,Nat.mem_primesLE,Nat.le_floor_iff hx,and_comm]

theorem prime_box (X : ℝ) : primes X ⊆ Icc 1 ⌊X⌋₊ :=
  fun _ hp => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩

omit [NeZero q] in
theorem prime_majorization (a : (ZMod q)ˣ) (hn : 1 ≤ N) (hm : m.Prime) (hp : p.Prime) :
    indicator a m p ≤ major q N m * (major q N p * indicator a m p) +
      (if m ≤ N then indicator a m p else 0) + (if p ≤ N then indicator a m p else 0) := by
  have ha := indicator_nonneg a m p
  have hb := mul_nonneg (major_nonneg q N m) (mul_nonneg (major_nonneg q N p) ha)
  split_ifs with h h₁ h' <;> try linarith
  rw [major_prime q hn hm (lt_of_not_ge h),major_prime q hn hp (lt_of_not_ge h')]
  simp

omit [NeZero q] in
theorem major_sum (a : (ZMod q)ˣ) (hn : 1 ≤ N) (X Y : ℝ) :
    primePairs X Y a ≤ sieved N X Y a + count N ⌊Y⌋₊ a + count ⌊X⌋₊ N a := by
  refine (sum_le_sum fun m hm => sum_le_sum fun p hp =>
    prime_majorization a hn (Nat.mem_primesLE.mp hm).2 (Nat.mem_primesLE.mp hp).2).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hlo (m : ℕ) := sum_nonneg (s := Icc 1 ⌊Y⌋₊) fun p _ =>
      mul_nonneg (major_nonneg q N p) (indicator_nonneg a m p)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (prime_box X)
      (fun m _ _ => mul_nonneg (major_nonneg q N m) (hlo m)))
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (prime_box Y)
        (fun p _ _ => mul_nonneg (major_nonneg q N p) (indicator_nonneg a m p)))
      (major_nonneg q N m)
  · simp only [sum_ite_irrel,sum_const_zero]
    rw [← sum_filter]
    have hs : (primes X).filter (· ≤ N) ⊆ Icc 1 N :=
      fun m hm => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hm).1).2.pos,
        (mem_filter.mp hm).2⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun m _ _ => sum_nonneg fun p _ => indicator_nonneg a m p))
    exact sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (prime_box Y)
      fun p _ _ => indicator_nonneg a m p
  · simp only [← sum_filter]
    have hs : (primes Y).filter (· ≤ N) ⊆ Icc 1 N :=
      fun m hm => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hm).1).2.pos,
        (mem_filter.mp hm).2⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (prime_box X)
      (fun m _ _ => sum_nonneg fun p _ => indicator_nonneg a m p))
    exact sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg hs fun p _ _ => indicator_nonneg a m p


end Hyperbola

end
end
end Residues
