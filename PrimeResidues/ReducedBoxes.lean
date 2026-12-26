module

public import PrimeResidues.BoxFibre
public import PrimeResidues.ConductorSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of the two linear forms modulo a working divisor -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

theorem inverse_unit {x : ZMod d} (h : IsUnit x) : IsUnit x⁻¹ := by
  obtain ⟨u,rfl⟩ := h
  rw [inv_coe_unit]
  exact Units.isUnit _

def smaller (hd : d ∣ q) (c : Pos → ZMod q) (i : Pos) := castHom hd (ZMod d) (c i)

theorem reduce_linear (hd : d ∣ q) (c : Pos → ZMod q) (h : Octet) :
    vanishes d (linear c h) ↔ linear (smaller hd c) h = 0 := by
  rw [vanishes_iff hd]
  simp only [linear,smaller,map_sum,map_mul,map_intCast]

variable (W : Walk q) (hd : d ∣ q)

include hd

theorem aSet_eq (H : ℝ) :
    aSet W H d = subbox (smaller hd W.coeffA) H := by
  ext h
  simp only [aSet,subbox,A,mem_filter,reduce_linear hd]

theorem bCount_eq (H : ℝ) :
    bCount W H d = (subbox (smaller hd W.coeffB) H).card := by
  unfold bCount
  congr 1
  ext h
  simp only [subbox,B,mem_filter,reduce_linear hd]

theorem unitB (i : Pos) : IsUnit (smaller hd W.coeffB i) := by
  apply IsUnit.map
  exact (W.target i).isUnit.mul (inverse_unit ((isUnit_iff_coprime _ _).mpr
    (W.edge i).base.symm))

theorem coeffA_eq (i : Pos) :
    smaller hd W.coeffA i =
    (castHom hd (ZMod d) (W.b i).val * (W.p (i-1):ZMod d))⁻¹ *
    (W.p (i+1):ZMod d)⁻¹ := by
  have hp (j) : IsUnit (W.p j:ZMod d) := by
    exact (isUnit_iff_coprime _ _).mpr ((W.base j).symm.of_dvd_right hd)
  have he := (W.b i).isUnit
  have hu : IsUnit (W.modulus i:ZMod q) :=
    (isUnit_iff_coprime _ _).mpr (W.mod_base i).symm
  rw [smaller,coeffA,←inv_coe_unit,map_mul,project_inverse _ he,project_inverse _ hu,
    map_natCast,modulus,Nat.cast_mul,Moving.unit_inverse_mul (hp _) (hp _),
    Moving.unit_inverse_mul (he.map _) (hp _),mul_assoc]

end Conductors

end
end
end Residues
