module

public import PrimeResidues.ProductError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete product estimate uniformly in the two side lengths -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z R A B : ℝ}

variable [NeZero q]

def loss (q : ℕ) := 12 * (q.divisors.card:ℝ)^2 * (1 + log q)^2

def cost (q : ℕ) (X Y : ℝ) := loss q * √q * (1 + (X+Y)/q)

theorem log_q (q : ℕ) [NeZero q] : 0 ≤ log (q:ℝ) :=
  log_nonneg (by exact_mod_cast NeZero.pos q)

omit [NeZero q] in
theorem loss_nonneg (q : ℕ) : 0 ≤ loss q := by unfold loss; positivity

omit [NeZero q] in
theorem cost_nonneg (q : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ cost q X Y := by
  have := loss_nonneg q
  unfold cost; positivity

theorem coeff_price (U V : ℕ) (hu : (U:ℝ) ≤ X) (hv : (V:ℝ) ≤ Y) :
    (∑ k : ZMod q, ‖coeff V k‖) + (∑ h : ZMod q, ‖coeff U h‖) ≤
      6 * (1+log q) * (1+(X+Y)/q) := by
  refine (add_le_add (coeff_total V) (coeff_total U)).trans ?_
  have hl := log_q q
  have hu' := div_le_div_of_nonneg_right hu (Nat.cast_nonneg q)
  have hv' := div_le_div_of_nonneg_right hv (Nat.cast_nonneg q)
  have hp := mul_nonneg hl (div_nonneg (add_nonneg ((Nat.cast_nonneg _).trans hu)
    ((Nat.cast_nonneg _).trans hv)) (Nat.cast_nonneg q))
  rw [add_div] at hp ⊢
  unfold budget
  linarith [show 0 ≤ (U:ℝ) / q by positivity, show 0 ≤ (V:ℝ)/q by positivity]

theorem count_error (a : (ZMod q)ˣ) (hu : (U:ℝ) ≤ X) (hv : (V:ℝ) ≤ Y) :
    |count U V a - density q * U * V| ≤ cost q X Y := by
  have ht := sum_nonneg (s := (univ:Finset (ZMod q))) (fun h _ => fee_nonneg h)
  have hw : 0 ≤ weil q := by unfold weil; positivity
  refine (completion U V a).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (fee_sum q) (coeff_price U V hu hv) (by positivity)
      (ht.trans (fee_sum q))) hw).trans_eq ?_)
  rw [cost,loss,weil]
  ring

omit [NeZero q] in
theorem density_nonneg (q : ℕ) : 0 ≤ density q := by unfold density; positivity

omit [NeZero q] in
theorem density_le (q : ℕ) : density q ≤ (q:ℝ)⁻¹ := by
  by_cases he : q = 0
  · simp [he,density]
  rw [density, div_le_iff₀ (by positivity), sq, ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact_mod_cast Nat.totient_le q

/-- A common majorant across every pair of divisors, keeping the exact continuous main term. -/
theorem real_error (a : (ZMod q)ˣ) (hu : 0 ≤ A) (hv : 0 ≤ B)
    (hx : A ≤ X) (hy : B ≤ Y) :
    |count ⌊A⌋₊ ⌊B⌋₊ a - density q * A * B| ≤ cost q X Y + (X+Y)/q := by
  have ha := Nat.floor_le hu
  have hb := Nat.floor_le hv
  have h₀ := density_nonneg q
  have h₁ : 0 ≤ A - ⌊A⌋₊ := by linarith
  have h₂ : 0 ≤ B - ⌊B⌋₊ := by linarith
  have he : |density q * ⌊A⌋₊ * ⌊B⌋₊ - density q * A * B| ≤ (X+Y)/q := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by gcongr)),div_eq_mul_inv,mul_comm (X+Y)]
    calc
      _ = density q * ((A - ⌊A⌋₊)*B + (B-⌊B⌋₊)*⌊A⌋₊) := by ring
      _ ≤ _ := by
        have h₃ : A - ⌊A⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one A]
        have h₄ : B - ⌊B⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one B]
        refine mul_le_mul (density_le q) ?_ (by positivity) (by positivity)
        linarith [mul_le_of_le_one_left hv h₃, mul_le_of_le_one_left (Nat.cast_nonneg ⌊A⌋₊) h₄]
  exact (abs_sub_le _ _ _).trans (add_le_add (count_error a (ha.trans hx) (hb.trans hy)) he)


end Hyperbola

end
end
end Residues
