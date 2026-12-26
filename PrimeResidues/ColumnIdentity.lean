module

public import PrimeResidues.HalfEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two transformed tests at one column, including excluded frequencies -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] {c : ZMod p} {e : ZMod r}

variable (hc : p.Coprime r) (u : (ZMod p)ˣ) (v : (ZMod r)ˣ)

def column (x y : ℤ) := pair hc (center u x) (center v y)

theorem column_at (x y z : ℤ) :
    column hc u v x y z = (Repeats.kernel u x z:ℂ) * (Repeats.kernel v y z:ℂ) := by
  rw [column,pair_int,center_cast,center_cast]

omit [Fact r.Prime] in
theorem center_le (z t : ZMod p) : ‖hat (center u z) t‖ ≤ 2 := by
  rw [hat_center]
  split
  · simp
  · exact twist_le _ _

theorem column_bound (x y : ℤ) (t : ZMod (p*r)) :
    ‖hat (column hc u v x y) t‖ ≤ 4 := by
  rw [column,hat_pair,norm_mul]
  exact (mul_le_mul (center_le _ _ _) (center_le _ _ _) (norm_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

theorem column_identity (hq : q.Coprime (p*r)) (x y h : ℤ) :
    hat (column hc u v x y) ((h:ZMod (p*r))*(q:ZMod (p*r))⁻¹) =
      leg u q r h x * leg v q p h y := by
  rw [column,hat_pair,reduced hc hq]
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp hq
  exact congrArg₂ (· * ·) (transform_leg hl hc.symm _ _ _) (transform_leg hr hc _ _ _)

end Smooth

end
end
end Residues
