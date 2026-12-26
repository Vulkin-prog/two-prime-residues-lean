module

public import PrimeResidues.Seed
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary upper bound for the logarithmic weights of primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def PrimesTo (S : Finset ℕ) (X : ℝ) := ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ X

theorem PrimesTo.subset (hs : PrimesTo S X) (ht : T ⊆ S) : PrimesTo T X :=
  fun _ h ↦ hs _ (ht h)

theorem PrimesTo.pos (hs : PrimesTo S X) (hp : p ∈ S) : 0 < (p:ℝ) :=
  Nat.cast_pos.mpr (hs p hp).1.pos

theorem PrimesTo.prod_pos (hs : PrimesTo S X) :
    0 < (∏ p ∈ S, (p:ℝ)) := Finset.prod_pos fun _ h ↦ hs.pos h

theorem PrimesTo.log_prod (hs : PrimesTo S X) :
    log (∏ p ∈ S, (p:ℝ)) = ∑ p ∈ S, log p := by
  exact Real.log_prod fun _ h ↦ (hs.pos h).ne'

theorem prime_log_sum (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log (p:ℝ) ≤ log n := by
  have hs : PrimesTo n.primeFactors n := fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
    by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
  rw [←hs.log_prod]
  exact log_le_log hs.prod_pos (by
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

theorem log_multiples (hp : p.Prime) (hle : p ≤ N) :
    (N:ℝ) * (log p / p) ≤ 2*∑ n ∈ Icc 1 N, if p ∣ n then log (p:ℝ) else 0 := by
  have hp₀ := hp.pos
  have hl := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp₀)
  have he : N ≤ 2*(N/p)*p := by
    have hu := Nat.mod_add_div N p
    have hv := Nat.mod_lt N hp₀
    have hh := Nat.le_mul_of_pos_right p (Nat.div_pos hle hp₀)
    linarith
  have hc : N/p ≤ ((Icc 1 N).filter (fun n ↦ p ∣ n)).card := by
    have hh := card_le_card_of_injOn (fun i ↦ p*i) (s:=Icc 1 (N/p))
      (t:=(Icc 1 N).filter (fun n ↦ p ∣ n))
      (fun i hi ↦ mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hp₀ (mem_Icc.mp hi).1,
          (Nat.mul_le_mul_left p (mem_Icc.mp hi).2).trans (Nat.mul_div_le N p)⟩,
        dvd_mul_right p i⟩) (fun _ _ _ _ e ↦ Nat.eq_of_mul_eq_mul_left hp₀ e)
    rwa [Nat.card_Icc,Nat.add_sub_cancel] at hh
  let d := ((Icc 1 N).filter (fun n ↦ p ∣ n)).card
  have ht : (N:ℝ) ≤ 2*d*(p:ℝ) := by
    exact_mod_cast he.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hc))
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right ht hl).trans_eq (by unfold d;ring)

theorem log_divisors (hs : PrimesTo S X) (hn : 0 < n) :
    (∑ p ∈ S, if p ∣ n then log (p:ℝ) else 0) ≤ log n := by
  rw [←sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ log_natCast_nonneg _))
    (prime_log_sum hn)
  intro p hp
  obtain ⟨hp',hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(hs _ hp').1,hd,hn.ne'⟩

theorem log_weights (hx : 1 ≤ X) (hs : PrimesTo S X) :
    ∑ p ∈ S, log (p:ℝ)/p ≤ 2 * log X := by
  let N := ⌊X⌋₊
  have hn : 0 < N := Nat.floor_pos.mpr hx
  have hN : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [mul_sum]
  refine (sum_le_sum (fun p hp ↦ log_multiples (hs p hp).1
    (show p ≤ N from Nat.le_floor (hs p hp).2))).trans ?_
  rw [←mul_sum,sum_comm]
  have hi (n) (h : n ∈ Icc 1 N) : log (n:ℝ) ≤ log X :=
    log_le_log (Nat.cast_pos.mpr (mem_Icc.mp h).1)
      ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans hN)
  have hh := sum_le_sum (fun n h ↦ (log_divisors hs (mem_Icc.mp h).1).trans (hi n h))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  ring

end Omitted

end
end
end Residues
