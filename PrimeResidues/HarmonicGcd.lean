module

public import PrimeResidues.SquaredWeights
public import FreeNumerator.Intervals
public import FreeNumerator.Estermann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite estimate for the mean greatest common divisor in Fourier completion -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

theorem divisors_capped (q : ℕ) :
    (Icc 1 q).filter (fun d => d ∣ q) = q.divisors := by
  ext d
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  refine ⟨fun h => ⟨h.2,Nat.ne_of_gt (h.1.1.trans h.1.2)⟩,fun h => ?_⟩
  have hp := Nat.pos_of_ne_zero h.2
  exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,Nat.le_of_dvd hp h.1⟩,h.1⟩

theorem harmonic_gcd (q : ℕ) :
    ∑ n ∈ Icc 1 q, (q.gcd n:ℝ) / n ≤ (q.divisors.card:ℝ) * (1 + log q) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 q, ∑ d ∈ n.divisors, if d ∣ q then (d:ℝ)/n else 0 := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter]
      exact single_le_sum (f := fun d : ℕ => (d:ℝ)/n) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right q n,Nat.ne_of_gt (mem_Icc.mp hn).1⟩,Nat.gcd_dvd_left q n⟩)
    _ = ∑ d ∈ q.divisors, ∑ m ∈ Icc 1 (q/d), (m:ℝ)⁻¹ := by
      rw [divisors_swap, ← divisors_capped,sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have he : 0 < d := (mem_Icc.mp hd).1
      by_cases h : d ∣ q
      · simp only [ite_eq_left h,Nat.cast_mul]
        exact sum_congr rfl fun m _ => by field_simp
      · simp [h]
    _ ≤ _ := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun d _ => ?_
      have he := harmonic_le_one_add_log q
      rw [harmonic_eq_sum_Icc] at he
      push_cast at he
      exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self q d))
        (fun _ _ _ => by positivity)).trans he


end Hyperbola

end
end
end Residues
