module

public import PrimeResidues.CoprimeFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factoring a complete transform into two local transforms -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod


def pair (hc : p.Coprime r) (f : ZMod p → ℂ) (g : ZMod r → ℂ) (z : ZMod (p*r)) :=
  f (chineseRemainder hc z).1 * g (chineseRemainder hc z).2

theorem pair_int (hc : p.Coprime r) (f : ZMod p → ℂ) (g : ZMod r → ℂ) (z : ℤ) :
    pair hc f g z = f z * g z := by
  simp only [pair,map_intCast,Prod.fst_intCast,Prod.snd_intCast]

theorem hat_pair [NeZero p] [NeZero r] [NeZero (p*r)] (hc : p.Coprime r) (f : ZMod p → ℂ) (g : ZMod r → ℂ)
    (z : ZMod (p*r)) :
    hat (pair hc f g) z =
    hat f ((chineseRemainder hc z).1 * (r:ZMod p)⁻¹) *
    hat g ((chineseRemainder hc z).2 * (p:ZMod r)⁻¹) := by
  unfold hat
  rw [sum_mul_sum,← Fintype.sum_prod_type' ]
  refine Fintype.sum_equiv (chineseRemainder hc).toEquiv _ _ fun w ↦ ?_
  rw [pair,std_crt hc,map_mul (chineseRemainder hc)]
  simp only [RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv,Prod.fst_mul,Prod.snd_mul]
  rw [mul_right_comm _ (chineseRemainder hc w).1,
    mul_right_comm _ (chineseRemainder hc w).2]
  ring

theorem project_inverse {n m : ℕ} (e : ZMod n →+* ZMod m)
    {t : ZMod n} (ht : IsUnit t) : e t⁻¹ = (e t)⁻¹ := by
  calc
    _ = e t⁻¹ * (e t * (e t)⁻¹) := by rw [mul_inv_of_unit _ (ht.map e),mul_one]
    _ = _ := by rw [←mul_assoc,← map_mul,inv_mul_of_unit _ ht,map_one,one_mul]

theorem reduced (hc : p.Coprime r) (hq : q.Coprime (p*r)) (h : ℤ) :
    chineseRemainder hc ((h:ZMod (p*r)) * (q:ZMod (p*r))⁻¹) =
      ((h:ZMod p)*(q:ZMod p)⁻¹,(h:ZMod r)*(q:ZMod r)⁻¹) := by
  have ht := (isUnit_iff_coprime _ _).mpr hq
  have he {t : ℕ} (e : ZMod (p*r) →+* ZMod t) :
      e ((h:ZMod (p*r)) * (q:ZMod (p*r))⁻¹) = (h:ZMod t)*(q:ZMod t)⁻¹ := by
    rw [map_mul,project_inverse e ht,map_intCast,map_natCast]
  exact Prod.ext (he ((RingHom.fst _ _).comp (chineseRemainder hc).toRingHom))
    (he ((RingHom.snd _ _).comp (chineseRemainder hc).toRingHom))

end Smooth

end
end
end Residues
