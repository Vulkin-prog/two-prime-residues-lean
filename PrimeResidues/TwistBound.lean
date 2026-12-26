module

public import PrimeResidues.ReciprocalTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction at nonzero residues costs at most one reciprocal prime gap -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving

theorem g_le [NeZero d] (a b : ZMod d) : ‖g a b‖ ≤ 1 := by
  unfold g
  split <;> simp [AddChar.norm_apply]

variable [Fact p.Prime]

theorem two : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem twist_error (c z : ZMod p) : ‖twist c z - g c z‖ ≤ 1/((p:ℝ)-1) := by
  have hp := two (p:=p)
  by_cases hz : z = 0
  · have he := one_div_nonneg.mpr (show 0 ≤ (p:ℝ)-1 by linarith)
    simpa [hz,twist,g] using he
  rw [twist,ite_eq_right hz,g,ite_eq_left (isUnit_iff_ne_zero.mpr hz),add_sub_cancel_left]
  rw [norm_div,norm_one,show (p:ℂ)-1 = (((p:ℝ)-1:ℝ):ℂ) by simp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < (p:ℝ)-1)]

theorem twist_le (c z : ZMod p) : ‖twist c z‖ ≤ 2 := by
  have hp := two (p:=p)
  refine (norm_le_norm_sub_add (twist c z) (g c z)).trans ?_
  have hi : 1/((p:ℝ)-1) ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
  linarith [twist_error c z,g_le c z]

theorem twist_bound {c : ZMod p} (hc : c ≠ 0) (v : ZMod p) :
    ‖hat (twist c) v‖ ≤ 4*√(p:ℝ) := by
  have hp := two (p:=p)
  have he := complete_g_bound v (isUnit_iff_ne_zero.mpr hc)
  rw [(Fact.out : p.Prime).divisors,card_pair (Fact.out : p.Prime).ne_one.symm] at he
  push_cast at he
  have hi : (p:ℝ)*(1/((p:ℝ)-1)) ≤ 2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith
  have hr : 1 ≤ √(p:ℝ) := by
    exact Real.one_le_sqrt.mpr (by linarith)
  exact (norm_le_norm_sub_add _ (hat (g c) v)).trans (by
    linarith [compare_hat (twist_error c) v])

end Smooth

end
end
end Residues
