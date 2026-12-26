module

public import PrimeResidues.ProductExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completion away from the origin with unbalanced or overlapping intervals -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

variable [NeZero q]

def density (q : ℕ) := (q.totient:ℝ) / q^2

def origin (U V : ℕ) (h k : ZMod q) : ℂ :=
  if h = 0 ∧ k = 0 then ↑(density q * U * V) else 0

theorem origin_sum (U V : ℕ) :
    ∑ h : ZMod q, ∑ k : ZMod q, origin U V h k = (↑(density q * U * V):ℂ) := by
  have he (h : ZMod q) : (∑ k : ZMod q, origin U V h k) =
      if h = 0 then (↑(density q * U * V):ℂ) else 0 := by
    by_cases hh : h = 0 <;> simp [origin,hh]
  simp [he]

theorem origin_mode (U V : ℕ) (a : (ZMod q)ˣ) :
    mode U V a 0 0 = (↑(density q * U * V):ℂ) := by
  rw [mode,coeff_zero,coeff_zero,complete_zero,density]
  push_cast
  ring

theorem mode_error (U V : ℕ) (a : (ZMod q)ˣ) (h k : ZMod q) :
    ‖mode U V a h k - origin U V h k‖ ≤
      fee h * ‖coeff V k‖ * weil q + fee k * ‖coeff U h‖ * weil q := by
  have hh := fee_nonneg h
  have hk := fee_nonneg k
  have hw : 0 ≤ weil q := by unfold weil; positivity
  by_cases he : h = 0 ∧ k = 0
  · obtain ⟨rfl,rfl⟩ := he
    rw [origin_mode,origin,ite_eq_left ⟨rfl,rfl⟩,sub_self,norm_zero]
    positivity
  rw [origin,ite_eq_right he,sub_zero]
  by_cases hm : h = 0
  · rw [mode_swap]
    exact le_add_of_nonneg_of_le (by positivity)
      (mode_nonzero V U a (fun h' => he ⟨hm,h'⟩) _)
  · exact le_add_of_le_of_nonneg (mode_nonzero U V a hm k) (by positivity)

theorem completion (U V : ℕ) (a : (ZMod q)ˣ) :
    |count U V a - density q * U * V| ≤
      (∑ h : ZMod q, fee h) * ((∑ k : ZMod q, ‖coeff V k‖) + (∑ h : ZMod q, ‖coeff U h‖)) *
        weil q := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,count_expand,
    ← origin_sum (q := q) U V, ← sum_sub_distrib]
  calc
    _ ≤ ∑ h : ZMod q, ∑ k : ZMod q,
        (fee h * ‖coeff V k‖ * weil q + fee k * ‖coeff U h‖ * weil q) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => mode_error _ _ _ _ _)
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
      ring


end Hyperbola

end
end
end Residues
