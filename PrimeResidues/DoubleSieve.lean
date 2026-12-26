module

public import PrimeResidues.ScaledProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact main term in a two-dimensional Selberg majorant -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z R A B : ℝ}

variable [NeZero q]

omit [NeZero q] in
theorem insert_major (q N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ S, major q N m * f m) =
      ∑ i ∈ pairs q N, coefficient q N i * ∑ m ∈ S with scale i ∣ m, f m := by
  simp only [major_expand,sum_mul,ite_mul,zero_mul,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

def sieved (N : ℕ) (X Y : ℝ) (a : (ZMod q)ˣ) :=
  ∑ m ∈ Icc 1 ⌊X⌋₊, major q N m * ∑ n ∈ Icc 1 ⌊Y⌋₊, major q N n * indicator a m n

omit [NeZero q] in
theorem expand_sieve (N : ℕ) (X Y : ℝ) (a : (ZMod q)ˣ) :
    sieved N X Y a =
      ∑ i ∈ pairs q N, ∑ j ∈ pairs q N, coefficient q N i * coefficient q N j *
        multiple (scale i) (scale j) X Y a := by
  rw [sieved,insert_major]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => enter [2,2,m]; rw [insert_major]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← mul_assoc, multiple]

def center (q N : ℕ) (X Y : ℝ) := density q * X * Y * ((mass q N)⁻¹)^2

omit [NeZero q] in
theorem center_eq (q : ℕ) (hn : 1 ≤ N) (X Y : ℝ) :
    center q N X Y =
      ∑ i ∈ pairs q N, ∑ j ∈ pairs q N, coefficient q N i * coefficient q N j *
        (density q * (X/scale i) * (Y/scale j)) := by
  rw [center,← pairs_mean q hn,sq,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem sieved_error (a : (ZMod q)ˣ) (hn : 1 ≤ N) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    |sieved N X Y a - center q N X Y| ≤ (4*(N:ℝ))^4 * allowance q X Y := by
  rw [expand_sieve,center_eq q hn, ← sum_sub_distrib]
  have hw := pairs_absolute q N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((mul_self_le_mul_self (sum_nonneg (fun _ _ => abs_nonneg _)) hw).trans_eq
      (show (4*(N:ℝ))^2 * (4*(N:ℝ))^2 = (4*(N:ℝ))^4 by ring)) (allowance_nonneg q hx hy))
  rw [sum_mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (multiple_error hx hy (scale_pos hi) (scale_pos hj)
    (scale_coprime hi) (scale_coprime hj) a) (by positivity)


end Hyperbola

end
end
end Residues
