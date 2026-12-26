module

public import PrimeResidues.SparseLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short representatives and maximum multiplicity in a linear congruence -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

theorem class_count (h : 0 < R) (hh : R ≤ H) (ht : R ≤ t) (F : Finset ℤ)
    (hf : ∀ a ∈ F, |(a:ℝ)| ≤ H)
    (hd : ∀ a ∈ F, ∀ b ∈ F, (t:ℤ) ∣ a-b) :
    (F.card:ℝ) ≤ 3*H/R := by
  let f (z : ℤ) := ⌊((z:ℝ)+H)/R⌋₊
  have hm (z) (hz : z ∈ F) : f z ∈ range (⌊2*H/R⌋₊+1) := by
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf _ hz)).2]) h.le)))
  have hb (a b) (ha : b ∈ F) (he : f a = f b) : (a:ℝ)-b < R := by
    have hu := Nat.lt_floor_add_one (((a:ℝ)+H)/R)
    rw [show ⌊((a:ℝ)+H)/R⌋₊ = f b from he] at hu
    have hv := Nat.floor_le (show 0 ≤ ((b:ℝ)+H)/R by
      exact div_nonneg (by linarith [(abs_le.mp (hf _ ha)).1]) h.le)
    change (f b:ℝ) ≤ _ at hv
    have he' : ((a:ℝ)+H)/R - ((b:ℝ)+H)/R < 1 := by linarith
    rw [←sub_div,div_lt_iff₀ h] at he'
    linarith
  have hi : Set.InjOn f ↑F := by
    intro a ha b hb' he
    by_contra hn
    have hj := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
      ((dvd_abs _ _).mpr (hd a ha b hb'))
    have hl : (t:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast hj
    exact (not_le.mpr (abs_lt.mpr ⟨by linarith [hb b a ha he.symm],hb a b hb' he⟩))
      (ht.trans hl)
  have he := card_le_card_of_injOn f hm hi
  rw [card_range] at he
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  have h0 := h.trans_le hh
  have hi' := Nat.floor_le (show 0 ≤ 2*H/R by positivity)
  have hu : 1 ≤ H/R := (le_div_iff₀ h).mpr (by linarith)
  rw [mul_div_assoc] at hi' ⊢
  rw [mul_div_assoc (3:ℝ)]
  linarith

def interval (H : ℝ) := Icc (-⌊H⌋₊:ℤ) (⌊H⌋₊:ℤ)

def fiber (H : ℝ) (c : Fin d → ZMod q) (y : ZMod q) :=
  (Fintype.piFinset (fun _ : Fin d ↦ interval H)).filter
    (fun z ↦ ∑ i, (z i : ZMod q) * c i = y)

theorem mem_interval (hh : 0 ≤ H) (z : ℤ) : z ∈ interval H ↔ |(z:ℝ)| ≤ H := by
  rw [interval,mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le,Nat.le_floor_iff hh,
    Nat.cast_natAbs,Int.cast_abs]

theorem mem_fiber (hh : 0 ≤ H) {c : Fin d → ZMod q} {y : ZMod q} {z : Fin d → ℤ} :
    z ∈ fiber H c y ↔
      (∀ i, |(z i:ℝ)| ≤ H) ∧ ∑ i, (z i:ZMod q) * c i = y := by
  simp only [fiber,mem_filter,Fintype.mem_piFinset,mem_interval hh]

def peak [NeZero q] (H : ℝ) (c : Fin d → ZMod q) :=
  univ.sup (fun y ↦ (fiber H c y).card)

theorem count_le [NeZero q] (H : ℝ) (c : Fin d → ZMod q) (y : ZMod q) :
    (fiber H c y).card ≤ peak H c := le_sup (f:=fun a ↦ (fiber H c a).card) (mem_univ y)


end Frequencies

end
end
end Residues
