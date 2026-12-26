module

public import PrimeResidues.FourierDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interval multiplicities with no restriction on the number of periods -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

variable [NeZero q]

def coeff (U : ℕ) (h : ZMod q) := Cut.kernel (Icc 1 U) h

def hits (U : ℕ) (x : ZMod q) : ℂ :=
  ∑ n ∈ Icc 1 U, if (n:ZMod q) = x then 1 else 0

def phase (h x : ZMod q) := stdAddChar (-(h*x))

theorem inversion (U : ℕ) (x : ZMod q) :
    hits U x = ∑ h : ZMod q, coeff U h * phase h x := by
  have he (h : ZMod q) (n : ℕ) :
      stdAddChar (h*(n:ZMod q)) * phase h x = stdAddChar (h*((n:ZMod q)-x)) := by
    rw [phase,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [coeff, Cut.kernel,mul_assoc,sum_mul,he,← mul_sum _ _ (q:ℂ)⁻¹]
  rw [sum_comm, mul_sum,hits]
  refine sum_congr rfl fun n _ => ?_
  have hq := NeZero.pos q
  rw [char_orthogonal]
  simp only [sub_eq_zero]
  split <;> simp [hq.ne']

theorem coeff_zero (U : ℕ) :
    coeff U (0:ZMod q) = (q:ℂ)⁻¹ * U := by
  simp [coeff,Cut.kernel,AddChar.map_zero_eq_one,Nat.card_Icc]

theorem coeff_nonzero (U : ℕ) {h : ZMod q} (hh : h ≠ 0) : ‖coeff U h‖ ≤ Cut.weight h := by
  have hp := NeZero.pos q
  rw [coeff,Cut.kernel,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  rw [show Icc 1 U = Ico 1 (U+1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [Cut.weight,ite_eq_right hh]
  refine (intervalCharacterKernel_norm_le hh (1:ZMod q) U).trans ?_
  have := zmodFrequencyDistance_pos hh
  rw [← div_eq_mul_inv]
  gcongr; linarith

def budget (q : ℕ) := 1 + 2 * (1 + log q)

theorem coeff_total (U : ℕ) :
    ∑ h : ZMod q, ‖coeff U h‖ ≤ (U:ℝ)/q + budget q := by
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),coeff_zero,norm_mul,norm_inv,
    Complex.norm_natCast,Complex.norm_natCast,inv_mul_eq_div,add_comm]
  refine add_le_add le_rfl (le_trans ?_ (Cut.weight_sum q))
  exact (sum_le_sum fun h hh => coeff_nonzero U (ne_of_mem_erase hh)).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun h _ _ => (Cut.weight_pos h).le)


end Hyperbola

end
end
end Residues
