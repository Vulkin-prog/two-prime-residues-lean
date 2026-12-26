module

public import PrimeResidues.SelbergWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sharp pointwise and an absolute total bound on Selberg coefficients -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

theorem phi_factor (hs : s ∈ support q N) (he : d ∣ s) :
    s.totient = d.totient * (s/d).totient := by
  have ha := Nat.mul_div_cancel' he
  have hc : d.Coprime (s/d) :=
    Nat.coprime_of_squarefree_mul (ha.symm ▸ (mem_support.mp hs).2.1)
  exact (congrArg Nat.totient ha.symm).trans (Nat.totient_mul hc)

theorem multiple_mass (q N d : ℕ) :
    ∑ s ∈ support q N with d ∣ s, (s.totient:ℝ)⁻¹ ≤
      (d.totient:ℝ)⁻¹ * mass q N := by
  rw [mass, mul_sum]
  refine sum_le_sum_of_injOn (fun s => s/d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  · intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    exact down (Nat.div_dvd_of_dvd (mem_filter.mp he).2) (mem_filter.mp he).1
  · intro s hs
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    rw [phi_factor ha hb,Nat.cast_mul,mul_inv]

theorem mu_bound (n : ℕ) : |(μ n:ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem weight_bound (hd : d ∈ support q N) : |weight q N d| ≤ (d:ℝ) / d.totient := by
  have hm := mass_pos q ((pos hd).trans_le (mem_support.mp hd).1.2)
  rw [weight,lift,abs_mul, Nat.abs_cast, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ support q N with d ∣ s, (s.totient:ℝ)⁻¹ / mass q N := by
      refine sum_le_sum fun s _ => ?_
      rw [transformed,abs_mul,abs_div,abs_mul,abs_of_pos hm,abs_of_nonneg (by positivity :
        0 ≤ (s.totient:ℝ)⁻¹)]
      exact (mul_le_of_le_one_left (by positivity) (mu_bound _)).trans
        (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (mu_bound _)) hm.le)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ hm]
      exact multiple_mass _ _ _

theorem crude_total (q N : ℕ) :
    ∑ d ∈ support q N, |weight q N d| ≤ (N:ℝ)^2 := by
  have hn : (support q N).card ≤ N := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      (card_le_card (filter_subset _ _ ) : (support q N).card ≤ (Icc 1 N).card)
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity : 0 ≤ (N:ℝ)))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ (fun d hd => (weight_bound hd).trans ?_)
  exact (div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (pos hd))).trans
    (Nat.cast_le.mpr (mem_support.mp hd).1.2)


end Sieve

end
end
end Residues
