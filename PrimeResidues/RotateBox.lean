module

public import PrimeResidues.SingleSaving
public import PrimeResidues.ReverseLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local path coefficients in any cyclic orientation -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def rotateBox (hm : m ≤ 6) (i : Pos) : Fin m ⊕ Fin (8-m) ≃ Pos :=
  (finSumFinEquiv.trans (finCongr (show m+(8-m)=8 by omega))).trans
    (Equiv.addRight (i+1+1))

theorem at_zero (i : Pos) :
    rotateBox (by decide : 6 ≤ 6) i (Sum.inr 0) = i := by revert i; decide

theorem at_one (i : Pos) :
    rotateBox (by decide : 6 ≤ 6) i (Sum.inr 1) = i+1 := by revert i; decide

theorem at_first (hm : m ≤ 6) (i : Pos) (j : Fin m) :
    rotateBox hm i (Sum.inl j) = (⟨j.val,by omega⟩:Pos)+(i+1+1) := by
  change finCongr (show m+(8-m)=8 by omega) (finSumFinEquiv (Sum.inl j)) + (i+1+1) = _
  rw [finSumFinEquiv_apply_left]
  rfl

theorem one_later {j : ℕ} (hj : j+1 < 8) :
    (⟨j,by omega⟩:Pos)+1 = ⟨j+1,hj⟩ := by
  ext
  exact Fin.val_add_one_of_lt (by exact Nat.lt_of_succ_lt_succ hj)

theorem rotated (hm : m ≤ 6) (i : Pos) (j : Fin m) :
    (rotateBox hm i (Sum.inl j) - 1 = (⟨j.val,by omega⟩:Pos)+(i+1)) ∧
    (rotateBox hm i (Sum.inl j) = (⟨j.val+1,by omega⟩:Pos)+(i+1)) ∧
    (rotateBox hm i (Sum.inl j) + 1 = (⟨j.val+2,by omega⟩:Pos)+(i+1)) := by
  rw [at_first]
  simp only [←one_later (j:=j.val+1) (by omega),←one_later (j:=j.val) (by omega)]
  constructor
  · rw [←add_assoc,add_sub_cancel_right]
  constructor <;> ac_rfl

variable (D₀ : Data q) (hl : Labels D₀.primes R q) (hd : d ∣ q)

def reducedB (t : D₀.Label) := castHom hd (ZMod d) (D₀.b t).val

def segment (hm : m ≤ 6) (i : Pos) (t : ListOf D₀) :=
  path (by omega : m+2 ≤ 8) (reducedB D₀ hd) (shift (i+1) t)

theorem segment_eq (hm : m ≤ 6) (i : Pos) (t : Lists D₀) :
    project (rotateBox hm i) (smaller hd (walkOf D₀ hl t).coeffA) =
      segment D₀ hd hm i t.val := by
  funext j
  obtain ⟨h₁,h₂,h₃⟩ := rotated hm i j
  rw [project,coeffA_eq,h₁,h₃,h₂]
  rfl

theorem pair_cube (H : ℝ) (f : ℤ → ℤ → ℝ) :
    (∑ y ∈ cube 2 H, f (y 0) (y 1)) = ∑ x ∈ interval H, ∑ y ∈ interval H, f x y := by
  rw [←sum_product']
  refine sum_bij (fun y _ ↦ (y 0,y 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hy _,Fintype.mem_piFinset.mp hy _⟩
  · intro y hy z hz he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    funext j
    fin_cases j
    · exact h₁
    · exact h₂
  · rintro ⟨x,y⟩ hxy
    refine ⟨![x,y],Fintype.mem_piFinset.mpr ?_,rfl⟩
    intro i
    fin_cases i
    · exact (mem_product.mp hxy).1
    · exact (mem_product.mp hxy).2

variable [NeZero d]

theorem internal (hm : m ≤ 6) (i : Pos) (t : Lists D₀) (hH : 1 ≤ H) :
    ((aSet (walkOf D₀ hl t) H d).card:ℝ) ≤
      peak H (segment D₀ hd hm i t.val) * (3*H)^(8-m) := by
  rw [aSet_eq _ hd,←segment_eq D₀ hl hd hm i t]
  exact subbox_card _ _ hH

theorem six_internal (i : Pos) (t : Lists D₀) (H : ℝ) (f : ℤ → ℤ → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) :
    (∑ h ∈ aSet (walkOf D₀ hl t) H d, f (h i) (h (i+1))) ≤
      peak H (segment D₀ hd (by decide : 6 ≤ 6) i t.val) *
        ∑ x ∈ interval H, ∑ y ∈ interval H, f x y := by
  have he := weighted_fibre (rotateBox (by decide : 6 ≤ 6) i)
    (smaller hd (walkOf D₀ hl t).coeffA) H
    (fun z : Fin 2 → ℤ ↦ f (z 0) (z 1)) (fun _ ↦ hf ..)
  rw [aSet_eq _ hd,←pair_cube]
  simpa only [last,at_zero,at_one,segment_eq] using he

end Conductors

end
end
end Residues
