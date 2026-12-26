module

public import PrimeResidues.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonality for a pair of reciprocal triples over a residue ring -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable [NeZero D]

def g (b y : ZMod D) := if IsUnit y then ZMod.stdAddChar (b*y⁻¹) else 0

def partialSum (n : ℕ) (b y : ZMod D) := ∑ x ∈ range n, g b (y+x)

def factor (b y : ZMod D) (s : Triple n) :=
  if simple y s then ZMod.stdAddChar (b*value y s) else 0

theorem triple_product (b y : ZMod D) (s : Triple n) :
    (∏ i, g b (y+address D s i)) = factor b y s := by
  rw [factor]
  by_cases h : simple y s
  · rw [ite_eq_left h]
    have he (i) : g b (y+address D s i) = ZMod.stdAddChar (b*(y+address D s i)⁻¹) :=
      ite_eq_left (h i)
    simp_rw [he]
    rw [value,Fin.prod_univ_three,Fin.sum_univ_three]
    simp only [mul_add,AddChar.map_add_eq_mul]
  rw [ite_eq_right h]
  unfold simple at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem cubed (n : ℕ) (b y : ZMod D) :
    partialSum n b y ^ 3 = ∑ s : Triple n, factor b y s := by
  have he := Fintype.prod_sum (κ:=fun _ : Fin 3 ↦ Fin n)
    (fun _ x ↦ g b (y+(x.val:ZMod D)))
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [partialSum,←Fin.sum_univ_eq_sum_range (fun x ↦ g b (y+x)),he]
  exact sum_congr rfl fun s _ ↦ triple_product _ _ _

theorem expanded (n : ℕ) (b y : ZMod D) :
    ((‖partialSum n b y‖^6:ℝ):ℂ) =
      ∑ s : Triple n, ∑ t : Triple n, factor b y s * conj (factor b y t) := by
  have he : ‖partialSum n b y‖^6 = ‖partialSum n b y^3‖^2 := by rw [norm_pow,←pow_mul]
  rw [he,Complex.ofReal_pow,←Complex.mul_conj',cubed,map_sum,sum_mul_sum]

theorem orthogonal (z : ZMod D) :
    ∑ b : ZMod D, ZMod.stdAddChar (b*z) = if z = 0 then (D:ℂ) else 0 := by
  by_cases hz : z = 0
  · simp [hz,ZMod.card]
  rw [ite_eq_right hz]
  simp_rw [mul_comm _ z]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D hz)

theorem collect (s t : Triple n) (y : ZMod D) :
    ∑ b : ZMod D, factor b y s * conj (factor b y t) =
      if y ∈ solutions D s t then (D:ℂ) else 0 := by
  by_cases hs : simple y s
  · by_cases ht : simple y t
    · simp only [factor,hs,ht,ite_true,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,
        ←mul_neg,←mul_add]
      rw [orthogonal]
      simp [solutions,hs,ht,←sub_eq_add_neg,sub_eq_zero]
    simp [solutions,factor,ht]
  simp [solutions,factor,hs]

end Moving

end
end
end Residues
