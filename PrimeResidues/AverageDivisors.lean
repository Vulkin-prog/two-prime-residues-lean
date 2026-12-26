module

public import PrimeResidues.WeightBounds
public import PrimeVariance.Subpower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite hyperbola identity and the summable divisor majorant -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

theorem divisors_swap {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → ℕ → A) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f n d) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), f (d*m) d := by
  have he (n : ℕ) (hn : n ∈ Icc 1 N) :
      ∑ d ∈ n.divisors, f n d = ∑ d ∈ Icc 1 N, if d ∣ n then f n d else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩,
      fun h => ⟨h.2,Nat.ne_of_gt hl⟩⟩
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => d*m) ?_ (fun _ _ _ _ he => mul_left_cancel₀ h.ne' he)
    ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h hl,(mul_comm d m).le.trans
      ((Nat.le_div_iff_mul_le h).mp hu)⟩,dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    exact ⟨m,mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_left (show 0 < d*m from hl)),
      (Nat.le_div_iff_mul_le h).mpr ((mul_comm m d).le.trans hu)⟩,rfl⟩

theorem divisor_series (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ) / (n:ℝ)^2 ≤ 4 := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, ((n:ℝ)^2)⁻¹ := by
      simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ (∑ d ∈ Icc 1 N, ((d:ℝ)^2)⁻¹) * 2 := by
      rw [divisors_swap, sum_mul]
      refine sum_le_sum fun d _ => ?_
      simp only [Nat.cast_mul,mul_pow,mul_inv,←mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_squares _) (by positivity)
    _ ≤ 4 := by linarith [reciprocal_squares N]

theorem totient_series (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.totient:ℝ)⁻¹ * (n:ℝ)⁻¹ ≤ 4 := by
  refine le_trans (sum_le_sum fun n hn => ?_) (divisor_series N)
  have he : 0 < n := (mem_Icc.mp hn).1
  have hf := Nat.totient_pos.mpr he
  rw [le_div_iff₀ (by positivity)]
  convert PrimeVariance.totient_ratio he using 1
  field_simp


end Sieve

end
end
end Residues
