module

public import PrimeResidues.AbsoluteWeight
public import PrimeResidues.IndividualPlate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A harmonic bound for the weight of all multiples of a conductor -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

theorem harmonic_log (hx : 1 ≤ X) (hn : (n:ℝ) ≤ X) :
    ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ ≤ 1 + log X := by
  have he := harmonic_floor_le_one_add_log X hx
  rw [harmonic_eq_sum_Icc] at he
  push_cast at he
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.le_floor hn)) fun _ _ _ => by positivity) he

theorem phi_log (hx : 1 ≤ X) (hn : (n:ℝ) ≤ X) :
    ∑ d ∈ Icc 1 n, (d.totient:ℝ)⁻¹ ≤ 4 * (1 + log X) := by
  calc
    _ ≤ ∑ d ∈ Icc 1 n, ∑ e ∈ d.divisors, (e.totient:ℝ)⁻¹ * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv]
      exact Sieve.phi_le_sum hd'
    _ ≤ _ := by
      rw [Sieve.divisors_swap]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sieve.totient_series n)
        (by linarith [log_nonneg hx]))
      rw [sum_mul]
      refine sum_le_sum fun d _ => ?_
      simp only [Nat.cast_mul,mul_inv,mul_assoc]
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (harmonic_log hx ((Nat.cast_le.mpr (Nat.div_le_self n d)).trans hn))
        (by positivity)) (by positivity)

theorem inv_totient (hx : 1 ≤ X) (hn : (n:ℝ) ≤ X) (hp : 0 < n) :
    (n.totient:ℝ)⁻¹ ≤ (4 * (1 + log X)) * (n:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv]
  refine (Sieve.phi_le_sum hp).trans (le_trans ?_ (phi_log hx hn))
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)⟩

theorem multiple_weight (hx : 1 ≤ X) (hn : (n:ℝ) ≤ X) (hd : d ∈ Icc 1 n) :
    ∑ m ∈ Icc 1 (n/d), ((d*m).totient:ℝ)⁻¹ ≤ (4*(1+log X)^2) / d := by
  have h := log_nonneg hx
  have dp : 0 < d := (mem_Icc.mp hd).1
  calc
    _ ≤ ∑ m ∈ Icc 1 (n/d), (4*(1+log X)) * (d:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
      refine sum_le_sum fun m hm => ?_
      have mp : 0 < m := (mem_Icc.mp hm).1
      have hw : d*m ≤ n := (Nat.mul_le_mul_left d (mem_Icc.mp hm).2).trans
        (Nat.mul_div_le n d)
      simpa only [Nat.cast_mul,mul_inv,mul_assoc] using
        inv_totient hx ((Nat.cast_le.mpr hw).trans hn) (Nat.mul_pos dp mp)
    _ ≤ _ := by
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left
        (harmonic_log hx ((Nat.cast_le.mpr (Nat.div_le_self n d)).trans hn))
        (by positivity)) ?_
      exact le_of_eq (by ring)


end Distribution

end
end
end Residues
