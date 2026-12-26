module

public import PrimeResidues.TwistProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Attach the surviving prime frequency to the adjacent middle variable -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod
variable [Fact p.Prime] {u : (ZMod p)ˣ} {c t v : ZMod p}

def coefficient (u : (ZMod p)ˣ) (q r : ℕ) (h : ℤ) :=
  (u:ZMod p) * ((h:ZMod p)*(q:ZMod p)⁻¹*(r:ZMod p)⁻¹)

def leg (u : (ZMod p)ˣ) (q r : ℕ) (h : ℤ) (z : ZMod p) :=
  if (h:ZMod p) = 0 then (0:ℂ) else twist (coefficient u q r h) z

theorem leg_le (u : (ZMod p)ˣ) (q r : ℕ) (h : ℤ) (z : ZMod p) :
    ‖leg u q r h z‖ ≤ 2 := by
  unfold leg
  split
  · simp
  · exact twist_le _ _

theorem cast_ne (hq : q.Coprime p) : (q:ZMod p) ≠ 0 :=
  ((isUnit_iff_coprime _ _).mpr hq).ne_zero

theorem coefficient_ne (hq : q.Coprime p) (hr : r.Coprime p)
    (hh : (h:ZMod p) ≠ 0) : coefficient u q r h ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (mul_ne_zero
    (mul_ne_zero hh (inv_ne_zero (cast_ne hq))) (inv_ne_zero (cast_ne hr)))

theorem coefficient_inj (hq : q.Coprime p) (hr : r.Coprime p) {h h' : ℤ} :
    coefficient u q r h = coefficient u q r h' ↔ (h:ZMod p) = (h':ZMod p) := by
  simp only [coefficient,mul_right_inj' (Units.ne_zero u),
    mul_left_inj' (inv_ne_zero (cast_ne hr)),mul_left_inj' (inv_ne_zero (cast_ne hq))]

theorem hat_leg (hq : q.Coprime p) (hr : r.Coprime p) (u : (ZMod p)ˣ)
    (h : ℤ) (v : ZMod p) : ‖hat (leg u q r h) v‖ ≤ 4*√(p:ℝ) := by
  by_cases hh : (h:ZMod p) = 0
  · simp only [leg,hh,ite_true,hat,zero_mul,sum_const_zero,norm_zero]
    positivity
  · rw [show leg u q r h = twist (coefficient u q r h) by funext z; simp [leg,hh]]
    exact twist_bound (coefficient_ne (u:=u) hq hr hh) v

theorem transform_leg (hq : q.Coprime p) (hr : r.Coprime p)
    (u : (ZMod p)ˣ) (z : ZMod p) (h : ℤ) :
    hat (center u z) ((h:ZMod p)*(q:ZMod p)⁻¹*(r:ZMod p)⁻¹) = leg u q r h z := by
  rw [hat_center,leg,coefficient]
  simp [mul_eq_zero,cast_ne hq,cast_ne hr]

end Smooth

end
end
end Residues
