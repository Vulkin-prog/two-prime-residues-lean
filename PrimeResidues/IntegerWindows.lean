module

public import PrimeResidues.MovingBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximum over all intervals in the original symmetric window -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

def intervals (C S : ℝ) :=
  (Icc ⌈-(C*S)⌉ ⌊C*S⌋).powerset.filter fun J : Finset ℤ ↦ Set.OrdConnected (J : Set ℤ)

theorem interval_mem {J : Finset ℤ} :
    J ∈ intervals C S ↔ Set.OrdConnected (J : Set ℤ) ∧
      ∀ k ∈ J, -(C*S) ≤ (k:ℝ) ∧ (k:ℝ) ≤ C*S := by
  rw [intervals,mem_filter,mem_powerset,and_comm]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦
    by rw [mem_Icc,Int.ceil_le,Int.le_floor]

theorem intervals_nonempty (C S : ℝ) : (intervals C S).Nonempty := by
  refine ⟨∅,interval_mem.mpr ⟨?_,by simp⟩⟩
  rw [coe_empty]
  exact Set.ordConnected_empty

theorem endpoints {J : Finset ℤ} (hj : J ∈ intervals C S) (hne : J.Nonempty) :
    ∃ a b : ℤ, a ≤ b ∧ J = Icc a b ∧ (b-a).toNat+1 ≤ length C S := by
  obtain ⟨hc,hs⟩ := interval_mem.mp hj
  let a := J.min' hne
  let b := J.max' hne
  have ha : a ∈ J := min'_mem J hne
  have hb : b ∈ J := max'_mem J hne
  have he : a ≤ b := J.min'_le b hb
  refine ⟨a,b,he,?_,?_⟩
  · ext x
    rw [mem_Icc]
    exact ⟨fun hx ↦ ⟨J.min'_le x hx,J.le_max' x hx⟩,fun hx ↦ hc.out ha hb hx⟩
  refine Nat.add_le_add_right (Nat.le_floor ?_) _
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  linarith [(hs a ha).1,(hs b hb).2]

variable [NeZero D]

theorem integer_sum {a b : ℤ} (hab : a ≤ b) (x A : ZMod D) :
    (∑ k ∈ Icc a b, g x (A+k)) = partialSum ((b-a).toNat+1) x (A+a) := by
  unfold partialSum
  refine sum_bij' (fun k _ ↦ (k-a).toNat) (fun i _ ↦ a+(i:ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro k hk
    rw [mem_Icc] at hk
    omega
  · intro i _
    omega
  intro k hk
  rw [mem_Icc] at hk
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  congr 1
  abel

def peak (C S : ℝ) (x : ZMod D) :=
  (univ ×ˢ intervals C S).sup' (univ_nonempty.product (intervals_nonempty C S))
    (fun p : ZMod D × Finset ℤ ↦ ‖∑ k ∈ p.2, g x (p.1+k)‖) / S

theorem peak_nonneg (hS : 0 < S) (C : ℝ) (x : ZMod D) : 0 ≤ peak C S x := by
  apply div_nonneg _ hS.le
  let f (p : ZMod D × Finset ℤ) := ‖∑ k ∈ p.2, g x (p.1+k)‖
  obtain ⟨p,hp⟩ := (univ_nonempty (α:=ZMod D)).product (intervals_nonempty C S)
  exact (norm_nonneg _).trans (le_sup' f hp)

theorem peak_le (hS : 0 < S) (C : ℝ) (x : ZMod D) :
    peak C S x ≤ normalized C S x := by
  apply div_le_div_of_nonneg_right _ hS.le
  refine sup'_le _ _ fun p hp ↦ ?_
  rcases p with ⟨y,J⟩
  obtain ⟨_,hj⟩ := mem_product.mp hp
  by_cases hn : J.Nonempty
  · obtain ⟨a,b,he,rfl,hl⟩ := endpoints hj hn
    rw [integer_sum he]
    exact le_largest hl _ _
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,norm_zero]
  exact largest_nonneg ..

end Moving

end
end
end Residues
