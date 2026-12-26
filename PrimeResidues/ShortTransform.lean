module

public import PrimeResidues.Cutoff
public import FreeNumerator.Circular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact finite transform of a repeated interval average -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open FreeNumerator

def wave (D : ℕ) (h z : ℤ) := e D (-h*z)

theorem wave_std [NeZero D] (h z : ℤ) :
    wave D h z = ZMod.stdAddChar (-(h:ZMod D) * (z:ZMod D)) := by
  rw [wave,e_std (NeZero.pos _),Int.cast_mul,Int.cast_neg]

theorem wave_norm (D : ℕ) (h z : ℤ) : ‖wave D h z‖ = 1 := norm_e ..

theorem wave_add (D : ℕ) (h x y : ℤ) :
    wave D h (x+y) = wave D h x * wave D h y := by
  simp only [wave,mul_add,e_add]

theorem wave_nat (D : ℕ) (h : ℤ) (n : ℕ) :
    wave D h n = (e D (-h))^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [Nat.cast_succ,wave_add,ih,pow_succ]
    simp [wave]

def box (L D : ℕ) (h : ℤ) := ∑ i : Fin L, wave D h i.val

theorem box_eq (L D : ℕ) (h : ℤ) :
    box L D h = ∑ n ∈ range L, (e D (-h))^n := by
  simp only [box,wave_nat]
  exact Fin.sum_univ_eq_sum_range _ _

theorem wave_offset (s : Shifts k L) (D : ℕ) (h : ℤ) :
    wave D h (offset s) = ∏ i, wave D h (s i).val := by
  unfold offset
  induction (univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp [wave]
  | insert i t hi ih => rw [sum_insert hi,prod_insert hi,wave_add,ih]

theorem offsets (k L D : ℕ) (h : ℤ) :
    ∑ s : Shifts k L, wave D h (offset s) = box L D h ^ k := by
  simp_rw [wave_offset]
  have he := Fintype.prod_sum (κ:=fun _ : Fin k ↦ Fin L)
    (fun _ i ↦ wave D h i.val)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  exact he.symm

def transform (k L D : ℕ) (a h : ℤ) :=
  ∑ z ∈ cover k L a, ((cutoff k L a z ^ 2:ℝ):ℂ) * wave D h z

theorem transform_eq (k L D : ℕ) (a h : ℤ) :
    transform k L D a h =
      (∑ x ∈ base k L a, wave D h x) * (box L D h / L)^k := by
  rw [transform,shift_avg]
  simp_rw [wave_add,←sum_mul,←mul_sum,offsets]
  rw [div_pow,mul_div_assoc]


theorem base_norm (k L D : ℕ) (a h : ℤ) :
    ‖∑ x ∈ base k L a, wave D h x‖ ≤ ((k:ℝ)+5)*L := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [wave_norm,base_count]

theorem box_norm (L D : ℕ) (h : ℤ) : ‖box L D h‖ ≤ L := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [wave_norm]

theorem transform_norm (k L D : ℕ) (a h : ℤ) :
    ‖transform k L D a h‖ ≤ ((k:ℝ)+5)*L * (‖box L D h‖ / L)^k := by
  rw [transform_eq,norm_mul,norm_pow,norm_div,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (base_norm ..) (by positivity)

theorem transform_crude (k L D : ℕ) (a h : ℤ) :
    ‖transform k L D a h‖ ≤ ((k:ℝ)+5)*L := by
  exact (transform_norm ..).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (box_norm ..) (by positivity))))

end Smooth

end
end
end Residues
