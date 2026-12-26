module

public import PrimeResidues.FreshPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Triangular families of coefficients over the residue ring -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

/-- The factor beside 1/tᵢ may depend arbitrarily on the labels strictly
to its right. We enumerate the active labels in reverse article order. -/
structure Future (C : (Fin n → ↥S) → Fin m → ZMod q) : Prop where
  unit : ∀ t i, IsUnit (C t i)
  later : ∀ t t' i, (∀ j : Fin n, i.val < j.val → t j = t' j) → C t i = C t' i

def weights (hm : m ≤ n) (C : (Fin n → ↥S) → Fin m → ZMod q)
    (t : Fin n → ↥S) (i : Fin m) :=
  C t i * ((t (Fin.castLE hm i)).val:ZMod q)⁻¹

def push (p : ↥S) (t : Fin n → ↥S) : Fin (n+1) → ↥S :=
  Fin.cons (α:=fun _ ↦ ↥S) p t

def previous (p : ↥S) (C : (Fin (n+1) → ↥S) → Fin (m+1) → ZMod q)
    (t : Fin n → ↥S) (i : Fin m) := C (push p t) i.succ

variable {W : (Fin (n+1) → ↥S) → Fin (m+1) → ZMod q}

theorem Future.previous (hw : Future W) (p : ↥S) :
    Future (Frequencies.previous p W) where
  unit _ _ := hw.unit _ _
  later t t' i h := by
    refine hw.later _ _ _ (fun j hj ↦ ?_)
    cases j using Fin.cases with
    | zero => simp at hj
    | succ k =>
      simp only [push,Fin.cons_succ]
      exact h k (by simpa using hj)

theorem Future.head_irrel (hw : Future W) (a b : ↥S) (t : Fin n → ↥S) (i) :
    W (push a t) i = W (push b t) i := by
  refine hw.later _ _ _ (fun j hj ↦ ?_)
  cases j using Fin.cases <;> simp [push] at *

theorem Future.extension (hw : Future W) (hm : m ≤ n) (a b : ↥S) (t : Fin n → ↥S) :
    weights (Nat.succ_le_succ hm) W (push a t) =
      extend a.val (W (push b t) 0) (weights hm (Frequencies.previous b W) t) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [weights,extend,Fin.cons_zero,hw.head_irrel a b]
    rfl
  | succ i =>
    simp only [weights,extend,Fin.cons_succ,Frequencies.previous,hw.head_irrel a b]
    rfl

theorem cons_sum (f : (Fin (n+1) → ↥S) → ℝ) :
    ∑ t, f t = ∑ t : Fin n → ↥S, ∑ p : ↥S, f (push p t) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ ↥S)) f,
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem Future.fresh_sum [NeZero q] (hw : Future W) (hm : m ≤ n)
    (hs : Scale R H (m+1) q) (hl : Labels S R q) (b : ↥S) (t : Fin n → ↥S) :
    (∑ p : ↥S, (peak H (weights (Nat.succ_le_succ hm) W (push p t)):ℝ)) ≤
      (peak H (weights hm (Frequencies.previous b W) t):ℝ) * step (m+1) H := by
  simp_rw [fun a ↦ hw.extension hm a b t]
  rw [sum_coe_sort S (fun p ↦ (peak H (extend p (W (push b t) 0)
    (weights hm (Frequencies.previous b W) t)):ℝ))]
  exact fresh hs hl (hw.unit _ _) _


end Frequencies

end
end
end Residues
