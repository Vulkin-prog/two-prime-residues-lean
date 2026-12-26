module

public import PrimeResidues.RowInequality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Double sum of the gcd over an arbitrary set of positive integers -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v x y a b c d : ℕ} {S T : Finset ℕ}

def divisible (S : Finset ℕ) (d : ℕ) := S.filter fun x ↦ d ∣ x

theorem divisible_bound (hs : ∀ i ∈ S, 0 < i ∧ i ≤ M) (hd : 0 < d) :
    (d:ℝ) * (divisible S d).card ≤ M := by
  have ht (x) (hx : x ∈ divisible S d) : x/d ∈ Icc 1 (M/d) := by
    obtain ⟨hl,hu⟩ := hs _ (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (mem_filter.mp hx).2) hd,
      Nat.div_le_div_right hu⟩
  have he (x) (hx : x ∈ divisible S d) : d*(x/d) = x :=
    Nat.mul_div_cancel' (mem_filter.mp hx).2
  have hi : Set.InjOn (fun x ↦ x/d) (divisible S d) := by
    intro x hx y hy hh
    exact (he _ hx).symm.trans ((congrArg (d * ·) hh).trans (he _ hy))
  have hc := card_le_card_of_injOn _ ht hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact_mod_cast (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le M d)

def dividesBoth (d u v : ℕ) : ℝ := if d ∣ u ∧ d ∣ v then (d:ℝ) else 0

theorem divisor_row (hs : ∀ i ∈ S, 0 < i ∧ i ≤ M) (hd : 0 < d) :
    (∑ u ∈ S, ∑ v ∈ S, dividesBoth d u v) ≤ (M:ℝ)^2 * (d:ℝ)⁻¹ := by
  have he (u) : ∑ v ∈ S, dividesBoth d u v =
      if d ∣ u then ∑ _v ∈ divisible S d, (d:ℝ) else 0 := by
    by_cases h : d ∣ u
    · simp only [dividesBoth,h,true_and,ite_true,divisible,sum_filter]
    simp [dividesBoth,h]
  simp_rw [he]
  rw [←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) (divisible_bound hs hd) 2
  unfold divisible at *
  linear_combination hh

theorem mean_gcd (hM : 0 < M) (hs : ∀ i ∈ S, 0 < i ∧ i ≤ M) :
    (∑ u ∈ S, ∑ v ∈ S, (u.gcd v:ℝ)) ≤ (M:ℝ)^2 * (1+log M) := by
  have he (u) (hu : u ∈ S) (v : ℕ) :
      (u.gcd v:ℝ) ≤ ∑ d ∈ Icc 1 M, dividesBoth d u v := by
    obtain ⟨hl,hh⟩ := hs _ hu
    have hg : u.gcd v ∈ Icc 1 M :=
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hl,(Nat.gcd_le_left v hl).trans hh⟩
    refine le_trans ?_ (single_le_sum (f:=fun d ↦ dividesBoth d u v)
      (fun _ _ ↦ by unfold dividesBoth;split <;> positivity) hg)
    simp [dividesBoth,Nat.gcd_dvd_left,Nat.gcd_dvd_right]
  refine (sum_le_sum (fun u hu ↦ sum_le_sum (fun v _ ↦ he u hu v))).trans ?_
  have hi (u) : (∑ v ∈ S, ∑ d ∈ Icc 1 M, dividesBoth d u v) =
      ∑ d ∈ Icc 1 M, ∑ v ∈ S, dividesBoth d u v := sum_comm
  simp_rw [hi]
  rw [sum_comm]
  refine (sum_le_sum (fun d hd ↦ divisor_row hs (mem_Icc.mp hd).1)).trans ?_
  rw [←mul_sum]
  have ha := harmonic_le_one_add_log M
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  exact mul_le_mul_of_nonneg_left ha (by positivity)


end Moving

end
end
end Residues
