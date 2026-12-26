module

public import PrimeResidues.PowerChebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reciprocal-totient cost of all prime powers on any dyad -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def dyad (Q : ℝ) := Ioc ⌊Q⌋₊ ⌊2*Q⌋₊

theorem mem_dyad (hq : 0 ≤ Q) :
    n ∈ dyad Q ↔ Q < (n:ℝ) ∧ (n:ℝ) ≤ 2*Q := by
  rw [dyad,mem_Ioc,Nat.floor_lt hq,Nat.le_floor_iff (by positivity)]

theorem dyad_pos (hn : n ∈ dyad Q) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1

theorem power_le_twice (hm : IsPrimePow m) : m ≤ 2*m.totient := by
  obtain ⟨p,_|k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  · omega
  rw [Nat.totient_prime_pow_succ hp,pow_succ,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

theorem weighted_log (hq : 0 ≤ Q) (hm : m ∈ dyad Q) :
    Q * (powerLog m * invPhi m) ≤ 2*powerLog m := by
  by_cases h : IsPrimePow m
  · have he : Q ≤ 2*(m.totient:ℝ) :=
      (mem_dyad hq |>.mp hm).1.le.trans (by exact_mod_cast power_le_twice h)
    have h0 : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h.pos)
    rw [invPhi,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ h0]
    exact (mul_le_mul_of_nonneg_right he (powerLog_nonneg _)).trans_eq (by ring)
  · simp [powerLog,h]

theorem power_dyad (hq : 1 ≤ 2*Q) :
    ∑ m ∈ dyad Q, powerLog m * invPhi m ≤ 4*chebC := by
  have hp : 0 < Q := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun m h ↦ weighted_log hp.le h)).trans ?_
  rw [←mul_sum]
  have hs : dyad Q ⊆ Ioc 0 ⌊2*Q⌋₊ :=
    fun m h ↦ mem_Ioc.mpr ⟨dyad_pos h,(mem_Ioc.mp h).2⟩
  have he := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ powerLog_nonneg _)).trans
    (powers_le hq)
  linarith


end Omitted

end
end
end Residues
