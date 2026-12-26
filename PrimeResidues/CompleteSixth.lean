module

public import PrimeResidues.TripleExpansion
public import PrimeResidues.TwoPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit complete sixth moment over the two independent residues -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable [NeZero D]

omit [NeZero D] in
theorem ordered_sum {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J] (f : ι → κ → J → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

def moment (D n : ℕ) [NeZero D] :=
  ∑ b : ZMod D, ∑ y : ZMod D, ‖partialSum n b y‖^6

theorem at_origin (n : ℕ) (y : ZMod D) :
    (∑ b : ZMod D, ((‖partialSum n b y‖^6:ℝ):ℂ)) =
    ∑ s : Triple n, ∑ t : Triple n, if y ∈ solutions D s t then (D:ℂ) else 0 := by
  simp_rw [expanded]
  rw [ordered_sum]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ collect s t y

theorem moment_eq (D n : ℕ) [NeZero D] :
    moment D n = (D:ℝ)*∑ s : Triple n, ∑ t : Triple n, ((solutions D s t).card:ℝ) := by
  apply Complex.ofReal_injective
  simp only [moment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  simp_rw [at_origin]
  rw [ordered_sum,mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp

theorem row_solutions [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hp : n ≤ p)
    (hr : n ≤ r) (hp' : 3 < p) (hr' : 3 < r) (s : Triple n) :
    ∑ t : Triple n, ((solutions (p*r) s t).card:ℝ) ≤
      (n:ℝ)^3 * 25 + 27 * ((p*r:ℕ):ℝ) := by
  have he (t : Triple n) : ((solutions (p*r) s t).card:ℝ) ≤
      25 + if t ∈ repeats s then ((p*r:ℕ):ℝ) else 0 := by
    by_cases h : t ∈ repeats s
    · rw [ite_eq_left h]
      have ht : (solutions (p*r) s t).card ≤ p*r :=
        (card_le_univ _).trans_eq (ZMod.card _)
      exact (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_left (by norm_num))
    rw [ite_eq_right h,add_zero]
    exact_mod_cast twenty_five hpr hp hr hp' hr' h
  refine (sum_le_sum (fun t _ ↦ he t)).trans ?_
  rw [sum_add_distrib,←sum_filter (fun t ↦ t ∈ repeats s)
    (fun _ ↦ ((p*r:ℕ):ℝ)),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    triple_count,Nat.cast_pow]
  simp only [show univ.filter (fun t ↦ t ∈ repeats s) = repeats s by ext; simp]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast repeated_count s) (by positivity)) _

theorem complete_six [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hp : n ≤ p)
    (hr : n ≤ r) (hp' : 3 < p) (hr' : 3 < r) :
    moment (p*r) n ≤ 25*(p*r:ℕ)*(n:ℝ)^6 + 27*((p*r:ℕ):ℝ)^2*(n:ℝ)^3 := by
  rw [moment_eq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun s _ ↦ row_solutions hpr hp hr hp' hr' s)) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,triple_count,Nat.cast_pow]
  ring


end Moving

end
end
end Residues
