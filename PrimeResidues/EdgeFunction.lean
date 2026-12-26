module

public import PrimeResidues.ColumnIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reattach the two surviving characters, in crossed order, on one edge -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

structure Edge (q p r : ℕ) where
  left : (ZMod p)ˣ
  right : (ZMod r)ˣ
  next : ℕ
  prev : ℕ
  left_ok : next.Coprime p
  right_ok : prev.Coprime r
  distinct : p.Coprime r
  base : q.Coprime (p*r)

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] (E : Edge q p r) {h' : ℤ}

namespace Edge

def fn (h h' : ℤ) := pair E.distinct
  (leg E.left q E.next h') (leg E.right q E.prev h)

def arg (h h' : ℤ) := multiplier E.distinct
  (coefficient E.left q E.next h') (coefficient E.right q E.prev h)

def adjusted (h h' : ℤ) := E.arg h h' * (q:ZMod (p*r))⁻¹

theorem at_int (h h' m : ℤ) : E.fn h h' m =
    leg E.left q E.next h' m * leg E.right q E.prev h m :=
  pair_int ..

theorem fn_le (h h' : ℤ) (z : ZMod (p*r)) : ‖E.fn h h' z‖ ≤ 4 := by
  rw [fn,pair,norm_mul]
  exact (mul_le_mul (leg_le ..) (leg_le ..)
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem hat_le (h h' : ℤ) (v : ZMod (p*r)) :
    ‖hat (E.fn h h') v‖ ≤ 16 * √((p*r:ℕ):ℝ) := by
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp E.base
  rw [fn,hat_pair,norm_mul,Nat.cast_mul,sqrt_mul (by positivity)]
  exact (mul_le_mul (hat_leg hl E.left_ok _ _ _) (hat_leg hr E.right_ok _ _ _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem alternative (hr : 2 ≤ R) (hp : R < p) (ht : R < r) (h h' : ℤ) :
    E.fn h h' = 0 ∨
    ∀ z, ‖E.fn h h' z - g (E.arg h h') z‖ ≤ 6/R := by
  by_cases h₁ : (h':ZMod p) = 0
  · left; funext z; simp [fn,pair,leg,h₁]
  by_cases h₂ : (h:ZMod r) = 0
  · left; funext z; simp [fn,pair,leg,h₂]
  right
  intro z
  exact (show E.fn h h' = pair E.distinct (twist (coefficient E.left q E.next h'))
      (twist (coefficient E.right q E.prev h)) by
        funext x; simp [fn,pair,leg,h₁,h₂]) ▸
    pair_error hr hp ht E.distinct (coefficient E.left q E.next h')
      (coefficient E.right q E.prev h) z

theorem fibres (h h' x y : ℤ) :
    E.adjusted h h' = E.adjusted x y ↔
      (h:ZMod r) = (x:ZMod r) ∧ (h':ZMod p) = (y:ZMod p) := by
  have hc : IsUnit (q:ZMod (p*r)) := (isUnit_iff_coprime _ _).mpr E.base
  have he (u v : ZMod (p*r)) : u * (q:ZMod (p*r))⁻¹ = v * (q:ZMod (p*r))⁻¹ ↔ u = v := by
    refine ⟨fun h ↦ ?_,by rintro rfl; rfl⟩
    simpa only [mul_assoc,inv_mul_of_unit _ hc,mul_one] using
      congrArg (· * (q:ZMod (p*r))) h
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp E.base
  rw [adjusted,adjusted,he,arg,arg,multiplier,multiplier,
    (chineseRemainder E.distinct).symm.injective.eq_iff,Prod.mk.injEq,
    mul_right_inj' (cast_ne E.distinct.symm),mul_right_inj' (cast_ne E.distinct),
    coefficient_inj hl E.left_ok,coefficient_inj hr E.right_ok,and_comm]

end Edge

end Smooth

end
end
end Residues
