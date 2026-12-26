module

public import PrimeResidues.PrimeMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating the main term and the pairs with a small prime -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z R A B : ℝ}

variable [NeZero q]

theorem center_bound (q : ℕ) [NeZero q] (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 1 < Z) :
    center q ⌊Z⌋₊ X Y ≤ 4 * X * Y / (q.totient * (log Z)^2) := by
  have hp := NeZero.pos q
  have hf := Nat.totient_pos.mpr hp
  have hl := log_pos hz
  have hm := mass_lower hp (zero_le_one.trans hz.le)
  have he : (0:ℝ) < (q.totient:ℝ) / q * log Z / 2 := by positivity
  have ht := density_nonneg q
  rw [center]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (mass_pos q (N := ⌊Z⌋₊) (Nat.le_floor (by simpa using hz.le))).le)
    (inv_anti₀ he (show (q.totient:ℝ) / q * log Z / 2 ≤ mass q ⌊Z⌋₊ by linarith)) 2)
      (by positivity : 0 ≤ density q * X * Y)).trans_eq ?_
  unfold density
  field_simp
  ring

omit [NeZero q] in
theorem cost_le_allowance (q : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    cost q X Y ≤ allowance q X Y :=
  le_add_of_nonneg_right (by positivity)

theorem easy_strip (a : (ZMod q)ˣ) (hz : 1 ≤ Z) (hu : (U:ℝ) ≤ X) (hv : (V:ℝ) ≤ Y)
    (h : (U:ℝ) ≤ Z ∨ (V:ℝ) ≤ Z) :
    count U V a ≤ 2 * Z^4 * allowance q X Y := by
  have hx := (Nat.cast_nonneg _).trans hu
  have hy := (Nat.cast_nonneg _).trans hv
  have hz0 := zero_le_one.trans hz
  have hp := allowance_nonneg q hx hy
  have h₁ : density q * U * V ≤ Z^4 * allowance q X Y := by
    calc
      _ = density q * ((U:ℝ) * V) := mul_assoc _ _ _
      _ ≤ (q:ℝ)⁻¹ * (Z * (X+Y)) := by
        refine mul_le_mul (density_le q) ?_ (by positivity) (by positivity)
        rcases h with hu' | hv'
        · exact mul_le_mul hu' (hv.trans (le_add_of_nonneg_left hx)) (by positivity) hz0
        · rw [mul_comm (U:ℝ)]
          exact mul_le_mul hv' (hu.trans (le_add_of_nonneg_right hy)) (by positivity) hz0
      _ = Z * ((X+Y)/q) := by ring
      _ ≤ _ := mul_le_mul (le_self_pow₀ hz (by decide))
        (le_add_of_nonneg_left (cost_nonneg q hx hy)) (by positivity) (by positivity)
  have h₂ : cost q X Y ≤ Z^4 * allowance q X Y :=
    (cost_le_allowance q hx hy).trans (le_mul_of_one_le_left hp (one_le_pow₀ hz))
  linarith [(abs_le.mp (count_error a hu hv)).2]


/-- Explicit prime hyperbola estimate for any real cutoff between 1 and both side lengths. -/
theorem effective (a : (ZMod q)ˣ) (hz : 1 < Z) (hx : Z ≤ X) (hy : Z ≤ Y) :
    primePairs X Y a ≤ 4 * X * Y / (q.totient * (log Z)^2) +
      260 * Z^4 * allowance q X Y := by
  have hn := (show 1 ≤ ⌊Z⌋₊ from Nat.le_floor (by simpa using hz.le))
  have hz0 := zero_le_one.trans hz.le
  have hx0 := hz0.trans hx
  have hy0 := hz0.trans hy
  have h₁ := Nat.floor_le hz0
  have h₂ := easy_strip a hz.le (h₁.trans hx) (Nat.floor_le hy0) (Or.inl h₁)
  have h₃ := easy_strip a hz.le (Nat.floor_le hx0) (h₁.trans hy) (Or.inr h₁)
  have hw : (4* (⌊Z⌋₊:ℝ))^4 * allowance q X Y ≤ (4*Z)^4 * allowance q X Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)) 4) (allowance_nonneg q hx0 hy0)
  refine (major_sum a hn X Y).trans ?_
  linarith [(abs_le.mp (sieved_error a hn hx0 hy0)).2, center_bound q hx0 hy0 hz]

end Hyperbola

end
end
end Residues
