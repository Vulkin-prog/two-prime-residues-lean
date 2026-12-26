module

public import PrimeResidues.Seed
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Triple shifts, their supports and an exceptional set of size at most 27 per row -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

abbrev Triple (n : ℕ) := Fin 3 → Fin n

def address (D : ℕ) (s : Triple n) (i : Fin 3) : ZMod D := ((s i).val:ZMod D)

def simple (y : ZMod D) (s : Triple n) := ∀ i, IsUnit (y + address D s i)

def value (y : ZMod D) (s : Triple n) := ∑ i, (y + address D s i)⁻¹

def solutions (D : ℕ) [NeZero D] (s t : Triple n) :=
  univ.filter fun y : ZMod D ↦ simple y s ∧ simple y t ∧ value y s = value y t

def repeats (s : Triple n) := univ.image (fun f : Fin 3 → Fin 3 ↦ s ∘ f)

theorem triple_count (n : ℕ) : Fintype.card (Triple n) = n^3 := by
  unfold Triple
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem repeated_count (s : Triple n) : (repeats s).card ≤ 27 := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  decide

theorem unused_shift {s t : Triple n} (h : t ∉ repeats s) :
    ∃ i, ∀ j, t i ≠ s j := by
  by_contra! h'
  choose f hf using h'
  exact h (mem_image.mpr ⟨f,mem_univ _,funext fun i ↦ (hf i).symm⟩)

def support (D : ℕ) (s : Triple n) := univ.image (address D s)

def poles (D : ℕ) (s t : Triple n) := support D s ∪ support D t

theorem at_most_three (D : ℕ) (s : Triple n) : (support D s).card ≤ 3 := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fin]

theorem at_most_six (D : ℕ) (s t : Triple n) : (poles D s t).card ≤ 6 :=
  (card_union_le ..).trans (Nat.add_le_add (at_most_three ..) (at_most_three ..))

theorem addresses_ne (hp : n ≤ p) {s t : Triple n} {i j : Fin 3} (h : t i ≠ s j) :
    address p t i ≠ address p s j := by
  intro he
  rw [address,address,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
    Nat.mod_eq_of_lt ((t i).isLt.trans_le hp),Nat.mod_eq_of_lt ((s j).isLt.trans_le hp)] at he
  exact h (Fin.ext he)

def multiplicity (s : Triple n) (a : ZMod p) :=
  (univ.filter fun i : Fin 3 ↦ address p s i = a).card

def residue (s t : Triple n) (a : ZMod p) : ZMod p :=
  (multiplicity s a:ZMod p) - multiplicity t a

theorem survives (hp : n ≤ p) (hp' : 3 < p) {s t : Triple n} (h : t ∉ repeats s) :
    ∃ a ∈ poles p s t, residue s t a ≠ 0 := by
  obtain ⟨i,hi⟩ := unused_shift h
  let a := address p t i
  have ha : a ∈ support p t := mem_image_of_mem _ (mem_univ i)
  have he : multiplicity s a = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun j hj ↦ ?_)
    exact addresses_ne hp (hi j) (mem_filter.mp hj).2.symm
  have ht : 0 < multiplicity t a := card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hb : multiplicity t a ≤ 3 := (card_filter_le ..).trans (by rw [card_univ,Fintype.card_fin])
  refine ⟨a,mem_union_right _ ha,?_⟩
  rw [residue,he,Nat.cast_zero,zero_sub,neg_ne_zero,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ht (hb.trans_lt hp')


end Moving

end
end
end Residues
