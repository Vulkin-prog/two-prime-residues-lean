module

public import PrimeResidues.GridTransfer
public import PrimeResidues.PrimeTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic precision with a prescribed mass of the moduli -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

variable {i j k l u v w : ℕ} {a₁ a₂ a₃ z b : ℕ × ℕ} {y : ℝ}

theorem power_scale (hl : 1 ≤ L) (ha : 0 ≤ A) (h : L^A ≤ M) :
    0 < ⌊L^A⌋₊ ∧ (⌊L^A⌋₊:ℝ) ≤ M ∧ L^A ≤ 2*(⌊L^A⌋₊:ℝ) := by
  have he := Real.one_le_rpow hl ha
  have hk : 1 ≤ ⌊L^A⌋₊ := Nat.le_floor (by simpa using he)
  have hp : ((1:ℕ):ℝ) ≤ (⌊L^A⌋₊:ℝ) := Nat.cast_le.mpr hk
  rw [Nat.cast_one] at hp
  exact ⟨hk,(Nat.floor_le (zero_le_one.trans he)).trans h,
    by linarith [Nat.lt_floor_add_one (L^A)]⟩

theorem grid_power (hl : 1 ≤ L) (ha : 0 ≤ A+B)
    (hm : L^(A+B) ≤ M) (hn : L^(A+B) ≤ N) (he : M*N=X^2)
    (hs : ∀ q ∈ S, 0 < q) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hw : ∑ q ∈ S, (q.totient:ℝ)⁻¹ ≤ D*L^B)
    (hr : RectBound S M N (K*X^2/L^(3*A+2*B))) :
    ∑ q ∈ S, E q M N ≤ (K+200*D)*X^2/L^A := by
  obtain ⟨hp,hp₁,hp₂⟩ := power_scale hl ha hm
  have hp₃ := (power_scale hl ha hn).2.1
  have hL := zero_lt_one.trans_le hl
  have he' := grid_transfer hp hp₁ hp₃ hs hr
  rw [he] at he'
  refine he'.trans ?_
  have h₁ : (⌊L^(A+B)⌋₊:ℝ)^2 * (K*X^2/L^(3*A+2*B)) ≤ K*X^2/L^A := by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.floor_le (Real.rpow_nonneg hL.le (A+B))) 2) (by positivity)) ?_
    rw [show 3*A+2*B=A+(A+B)*2 by ring,Real.rpow_add hL A ((A+B)*2),Real.rpow_mul hL.le,
      Real.rpow_two]
    exact le_of_eq (by field_simp)
  have h₂ : (100*X^2/⌊L^(A+B)⌋₊) * ∑ q ∈ S, (q.totient:ℝ)⁻¹ ≤ 200*D*X^2/L^A := by
    refine le_trans (mul_le_mul_of_nonneg_left hw (by positivity)) ?_
    have ht : 100*X^2/(⌊L^(A+B)⌋₊:ℝ) ≤ 200*X^2/L^(A+B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hp₂ (sq_nonneg X)]
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ D*L^B)).trans ?_
    rw [Real.rpow_add hL]
    exact le_of_eq (by field_simp)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))


end PrimePairs

end
end
end Residues
