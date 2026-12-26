module

public import PrimeResidues.AbsoluteWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime majorization and the grouped square coefficients -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

def major (q N m : ℕ) := (∑ d ∈ support q N with d ∣ m, weight q N d)^2

theorem major_nonneg (q N m : ℕ) : 0 ≤ major q N m := sq_nonneg _

theorem major_prime (q : ℕ) (hn : 1 ≤ N) (hp : p.Prime) (hb : N < p) :
    major q N p = 1 := by
  have he : (support q N).filter (fun d => d ∣ p) = {1} := by
    ext d
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => (hp.eq_one_or_self_of_dvd _ h.2).resolve_right ?_,?_⟩
    · exact ((mem_support.mp h.1).1.2.trans_lt hb).ne
    · exact fun h => h.symm ▸ ⟨one_mem q hn,one_dvd _⟩
  rw [major,he,sum_singleton,weight_one _ hn,one_pow]

def pairs (q N : ℕ) := support q N ×ˢ support q N

def scale (i : ℕ × ℕ) := i.1.lcm i.2

def coefficient (q N : ℕ) (i : ℕ × ℕ) := weight q N i.1 * weight q N i.2

theorem scale_pos {i : ℕ × ℕ} (hi : i ∈ pairs q N) : 0 < scale i :=
  Nat.lcm_pos (pos (mem_product.mp hi).1) (pos (mem_product.mp hi).2)

theorem scale_coprime {i : ℕ × ℕ} (hi : i ∈ pairs q N) : (scale i).Coprime q := by
  obtain ⟨hd,he⟩ := mem_product.mp hi
  exact Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right i.1 i.2) (dvd_mul_left _ _))
    (((mem_support.mp hd).2.2).mul_left (mem_support.mp he).2.2)

theorem major_expand (q N m : ℕ) :
    major q N m = ∑ i ∈ pairs q N, if scale i ∣ m then coefficient q N i else 0 := by
  rw [major,sq,sum_filter,sum_mul_sum,pairs,sum_product]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;>
    simp [scale,Nat.lcm_dvd_iff,coefficient,hd,he]

theorem pairs_mean (q : ℕ) (hn : 1 ≤ N) :
    ∑ i ∈ pairs q N, coefficient q N i / scale i = (mass q N)⁻¹ := by
  rw [pairs,sum_product]
  exact exact_cost q hn

theorem pairs_absolute (q N : ℕ) :
    ∑ i ∈ pairs q N, |coefficient q N i| ≤ (4 * (N:ℝ))^2 := by
  rw [pairs,sum_product]
  simp only [coefficient,abs_mul, ← sum_mul_sum]
  rw [← sq]
  exact pow_le_pow_left₀ (by positivity) (total q N) 2


end Sieve

end
end
end Residues
