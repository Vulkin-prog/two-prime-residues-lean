module

public import PrimeResidues.MovingMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product shift is available from the two-thirds scale onwards -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

def length (C S : ℝ) := ⌊2*C*S⌋₊+1

structure Parameters (C R S : ℝ) (p r : ℕ) : Prop where
  primes : p.Prime ∧ r.Prime
  distinct : p ≠ r
  left : R < p ∧ (p:ℝ) ≤ 2*R
  right : R < r ∧ (r:ℝ) ≤ 2*R
  large : 4 ≤ R
  constant : 1 ≤ C
  threshold : 8*(2*C+3) ≤ R^(2/3:ℝ)
  lower : R^(2/3:ℝ) ≤ S
  upper : S ≤ R

namespace Parameters

variable (h : Parameters C R S p r)
include h

theorem base : 1 ≤ R := by linarith [h.large]

theorem power : 1 ≤ R^(2/3:ℝ) := one_le_rpow h.base (by norm_num)

theorem one : 1 ≤ S := h.power.trans h.lower

theorem denom : R^2 < ((p*r:ℕ):ℝ) ∧ ((p*r:ℕ):ℝ) ≤ 4*R^2 := by
  rw [Nat.cast_mul]
  have hr : 0 < R := by linarith [h.large]
  constructor
  · rw [sq]
    exact mul_lt_mul h.left.1 h.right.1.le hr (by positivity)
  have he := mul_le_mul h.left.2 h.right.2 (by positivity) (by positivity)
  linarith

theorem cube (hw : R^(2/3:ℝ) ≤ 2*W) : ((p*r:ℕ):ℝ) ≤ 32*(W:ℝ)^3 := by
  have hr : 0 ≤ R := by linarith [h.large]
  have he := pow_le_pow_left₀ (by positivity) hw 3
  rw [←rpow_mul_natCast hr,show (2/3:ℝ)*(↑(3:ℕ):ℝ) = 2 by norm_num,rpow_two] at he
  linarith only [h.denom.2,he]

theorem unit_range (hu : 2*(U:ℝ) ≤ R) (hU : 0 < U) : admissible (p*r) U := by
  intro u hmem
  obtain ⟨hl,hh⟩ := mem_Ico.mp hmem
  have he : (u:ℝ) < R := lt_of_lt_of_le (by exact_mod_cast hh) hu
  have hu₀ := hU.trans_le hl
  have hp : u < p := by exact_mod_cast he.trans h.left.1
  have hr : u < r := by exact_mod_cast he.trans h.right.1
  rw [ZMod.isUnit_iff_coprime]
  exact ((h.primes.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu₀ hp)).symm).mul_right
    ((h.primes.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu₀ hr)).symm)

theorem shift_range (hu : (U:ℝ)*R^(2/3:ℝ) ≤ 2*S) :
    2*(U:ℝ) ≤ R ∧ 4*(2*C+3)*U ≤ R := by
  have hh := h.constant
  have he := h.threshold
  have hx := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U)
  have hy : 4*(2*C+3)*U ≤ R := by linarith only [hx,hu,h.upper]
  have hi := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) U)
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) U],hy⟩

theorem no_wrap (hu : 4*(2*C+3)*U ≤ R) (hm : (M:ℝ) ≤ (2*C+3)*S) : 4*M*U < p*r := by
  have hr : 0 ≤ R := by linarith [h.large]
  have hc : 0 ≤ 2*C+3 := by linarith [h.constant]
  have hi := hm.trans (mul_le_mul_of_nonneg_left h.upper hc)
  have he := mul_le_mul_of_nonneg_right hi (show 0 ≤ 4*(U:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_right hu hr
  have h₀ : 4*(M:ℝ)*U ≤ R^2 := by linarith
  exact_mod_cast h₀.trans_lt h.denom.1

end Parameters

end Moving

end
end
end Residues
