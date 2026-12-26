module

public import PrimeResidues.CoprimeFourier
public import PrimeResidues.TripleExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The centred prime test and its exact finite transform -/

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

def center (u : (ZMod p)ˣ) (z x : ZMod p) : ℂ :=
  (if z*x = u then 1 else 0) - (if z*x ≠ 0 then 1/((p:ℂ)-1) else 0)

def twist (c z : ZMod p) : ℂ :=
  if z = 0 then 0 else stdAddChar (c*z⁻¹) + 1/((p:ℂ)-1)

theorem center_cast (u : (ZMod p)ˣ) (z x : ℤ) :
    center u z x = ((Repeats.kernel u z x:ℝ):ℂ) := by
  simp [center,Repeats.kernel,apply_ite Complex.ofReal]

theorem nz_sum (v : ZMod p) :
    (∑ e : ZMod p, if e ≠ 0 then stdAddChar (v*e) else 0) =
    (if v = 0 then (p:ℂ) else 0) - 1 := by
  have he := Moving.orthogonal v
  rw [←he]
  have key (e : ZMod p) :
      (if e ≠ 0 then stdAddChar (v*e) else 0) =
        stdAddChar (e*v) - (if e = 0 then (1:ℂ) else 0) := by
    by_cases h : e=0 <;> simp [h,mul_comm v]
  simp_rw [key,sum_sub_distrib]
  simp

theorem denom_ne : (p:ℂ)-1 ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (Fact.out : p.Prime).ne_one

theorem hat_center (u : (ZMod p)ˣ) (z v : ZMod p) :
    hat (center u z) v = if v = 0 then 0 else twist ((u:ZMod p)*v) z := by
  by_cases hz : z = 0
  · simp [hat,center,hz,Ne.symm (Units.ne_zero u),twist]
  have hc (e : ZMod p) : z*e = u ↔ z⁻¹*(u:ZMod p) = e := by
    constructor
    · intro he
      rw [←he,inv_mul_cancel_left₀ hz]
    · rintro rfl
      rw [mul_inv_cancel_left₀ hz]
  have he (e : ZMod p) :
      center u z e * stdAddChar (v*e) =
        (if z⁻¹*(u:ZMod p) = e then stdAddChar (v*e) else 0) -
        (if e ≠ 0 then stdAddChar (v*e) else 0)/((p:ℂ)-1) := by
    simp [center,hc,hz,sub_mul,ite_mul,div_eq_mul_inv,mul_comm]
  unfold hat
  simp_rw [he,sum_sub_distrib,←sum_div,nz_sum]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  split
  · subst v
    simp [div_self denom_ne]
  · simp [twist,hz,show v*(z⁻¹*(u:ZMod p)) = (u:ZMod p)*v*z⁻¹ by ring,neg_div]

end Smooth

end
end
end Residues
