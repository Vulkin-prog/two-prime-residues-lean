module

public import PrimeResidues.ConductorWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Character expansion with exact cancellation of the principal term -/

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

theorem principal_value (q p : ℕ) :
    (1 : DC q) (p:ZMod q) = if p.Coprime q then (1:ℂ) else 0 := by
  split
  next h => exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr h)
  next h => exact (1 : DC q).map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp h)

theorem delta_character [NeZero q] (a : (ZMod q)ˣ) (z : ℕ × ℕ) :
    (delta a z:ℂ) = (q.totient:ℂ)⁻¹ *
      ∑ χ : DC q with χ ≠ 1, χ a.val⁻¹ * χ z.1 * χ z.2 := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have he : (univ.filter (fun χ : DC q => χ ≠ 1)) = univ.erase 1 := by
    ext; simp
  have hi : IsUnit a.val⁻¹ := by rw [ZMod.inv_coe_unit]; exact (a⁻¹).isUnit
  have hc : ∑ χ : DC q, χ a.val⁻¹ * χ z.1 * χ z.2 =
      if a.val = (z.1:ZMod q) * z.2 then (q.totient:ℂ) else 0 := by
    simpa only [map_mul,mul_assoc] using sum_char_inv_mul_char_eq ℂ a.isUnit
      ((z.1:ZMod q) * z.2)
  rw [he,sum_erase_eq_sub (mem_univ _),hc,MulChar.one_apply hi,one_mul,
    ← map_mul,← Nat.cast_mul,principal_value,delta,indicator]
  push_cast
  simp only [eq_comm (a:=a.val)]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem rectangle_identity [NeZero q] (a : (ZMod q)ˣ) (S T : Finset ℕ) :
    (sumOn a (S ×ˢ T):ℂ) = (q.totient:ℂ)⁻¹ *
      ∑ χ : DC q with χ ≠ 1, χ a.val⁻¹ * (∑ p ∈ S, χ p) * ∑ r ∈ T, χ r := by
  rw [sumOn,Complex.ofReal_sum]
  simp only [delta_character,← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_product, sum_comm]
  simp only [mul_sum,sum_mul]


theorem rectangle_norm [NeZero q] (a : (ZMod q)ˣ) (S T : Finset ℕ) :
    |sumOn a (S ×ˢ T)| ≤ (q.totient:ℝ)⁻¹ *
      ∑ χ : DC q with χ ≠ 1, primeNorm χ S * primeNorm χ T := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,rectangle_identity,norm_mul,norm_inv,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun χ _ => ?_)) (by positivity)
  rw [norm_mul,norm_mul,primeNorm,primeNorm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _)

end Distribution

end
end
end Residues
