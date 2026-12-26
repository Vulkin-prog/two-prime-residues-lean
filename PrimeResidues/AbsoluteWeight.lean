module

public import PrimeResidues.AverageDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolute bound of four times the length for both arithmetic weights -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

theorem phi_le_sum (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ ∑ d ∈ n.divisors, (d.totient:ℝ)⁻¹ := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [← PrimeVariance.local_mass,PrimeVariance.bandMass]
  simp only [one_div]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem phi_total (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n:ℝ) / n.totient) ≤ 4 * (N:ℝ) := by
  refine (sum_le_sum (fun n hn => phi_le_sum (mem_Icc.mp hn).1)).trans ?_
  rw [divisors_swap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (totient_series N) (Nat.cast_nonneg N))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm (↑(N/d):ℝ),
    mul_assoc,mul_comm ((d:ℝ)⁻¹),← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : 0 < d := (mem_Icc.mp hd).1
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self N d

theorem total (q N : ℕ) : ∑ d ∈ support q N, |weight q N d| ≤ 4 * (N:ℝ) := by
  exact (sum_le_sum fun _ hd => weight_bound hd).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (phi_total N))

/-- The diagonal sum has bounded mass on every dyadic interval of moduli. -/
theorem dyadic_phi (hx : 0 < X) :
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (n.totient:ℝ)⁻¹ ≤ 8 := by
  rw [← mul_le_mul_iff_right₀ hx, mul_sum]
  have sub : Ioc ⌊X⌋₊ ⌊2*X⌋₊ ⊆ Icc 1 ⌊2*X⌋₊ :=
    fun n hn => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (n:ℝ) / n.totient := by
      refine sum_le_sum fun n hn => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((Nat.floor_lt hx.le).mp (mem_Ioc.mp hn).1).le
        (by positivity)
    _ ≤ _ := ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
      (phi_total _)).trans (by linarith [Nat.floor_le (by positivity : 0 ≤ 2*X)])


end Sieve

end
end
end Residues
