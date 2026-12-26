module

public import PrimeResidues.ShortColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the two linear forms that enter the complete inverse sum -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Repeats Frequencies

namespace Walk

variable (W : Walk q)

theorem std_product [NeZero q] {ι : Type*} (T : Finset ι) (c : ι → ZMod q) :
    ∏ i ∈ T, stdAddChar (c i) = stdAddChar (∑ i ∈ T, c i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [prod_insert ha,sum_insert ha,ih,AddChar.map_add_eq_mul]

def coeffA (i : Pos) := (↑((W.b i)⁻¹):ZMod q)*(W.modulus i:ZMod q)⁻¹

def coeffB (i : Pos) :=
  (↑(W.target i):ZMod q)*((W.p i*W.p (i+1):ℕ):ZMod q)⁻¹

def linear (c : Pos → ZMod q) (h : Octet) := ∑ i, (h i:ZMod q)*c i

def A (h : Octet) := linear W.coeffA h

def B (h : Octet) := linear W.coeffB h

variable [NeZero q]

theorem product_A (w : (ZMod q)ˣ) (h : Octet) :
    (∏ i : Pos, carry (W.modulus i) (h i) (W.loc w i)) = stdAddChar (W.A h*w.val) := by
  simp only [carry,std_product,A,linear,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [loc,div_eq_mul_inv,Units.val_mul,coeffA]
  ring

theorem product_B (w : (ZMod q)ˣ) (h : Octet) :
    (∏ i : Pos, carry (W.p i * W.p (i+1)) (h i) (W.mid w i)) =
      stdAddChar (W.B h*(↑w⁻¹:ZMod q)) := by
  simp only [carry,std_product,B,linear,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mid,div_eq_mul_inv,Units.val_mul,coeffB]
  ring

end Walk

end Smooth

end
end
end Residues
