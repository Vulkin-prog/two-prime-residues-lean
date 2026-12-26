module

public import PrimeResidues.CrossedRows
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 5.1 for the crossed arithmetic matrix with arbitrary bounded cutoffs -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

open Frequencies
variable {q : ℕ} {C : ℝ}

variable {D : Data q} {w : (ZMod q)ˣ}

theorem scale_cost (hc : 1 ≤ C) : 3*C ≤ blockCost C := by
  have he : C ≤ C^6 := le_self_pow₀ hc (by decide)
  unfold blockCost; linarith

theorem control [NeZero q] (h : Bounded D C R) (w : (ZMod q)ˣ) :
    Control (D.label w) (D.deleted w R) (blockCost C) R := by
  have hc := h.base
  have hr := zero_lt_one.trans_le h.scale
  have he := scale_cost hc
  refine ⟨h.scale,by linarith,deleted_symm _ _ _,?_,?_,?_,?_⟩
  · intro i j hh
    exact ite_eq_left hh
  · change (Fintype.card ↥D.primes:ℝ) ≤ _
    rw [Fintype.card_coe]
    exact (h.labels.card hr.le).trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  · intro l
    exact (column_size h w l).trans (mul_le_mul_of_nonneg_right he hr.le)
  · intro i l
    refine le_trans (sum_le_sum ?_) (local_crossed h w i l)
    intro j _
    simp only [Data.deleted,Matrix.of_apply]
    split
    · simp
    · exact le_rfl

def traceMean [NeZero q] (D : Data q) (R : ℝ) :=
  (∑ w : (ZMod q)ˣ, ((D.deleted w R)^8).trace)/(q:ℝ)

def distinctMean [NeZero q] (D : Data q) (R : ℝ) :=
  (∑ w : (ZMod q)ˣ, distinct (D.label w) (D.deleted w R))/(q:ℝ)

/-- No differentiability or positivity of the real cutoffs is needed.
A common bound and two diameter bounds are sufficient. -/
theorem lemma_5_1 [NeZero q] (h : Bounded D C R) (hR : (16*(blockCost C)^4)^2 ≤ R) :
    traceMean D R ≤ 2 * |distinctMean D R| + errorC (blockCost C)/√R := by
  refine average D.label (fun w ↦ D.deleted w R) (control h) hR ?_ ?_ ?_
  · unfold blockCost; positivity
  · exact Nat.cast_pos.mpr (NeZero.pos _)
  · rw [ZMod.card_units_eq_totient]; exact Nat.cast_le.mpr (Nat.totient_le _)


end Repeats

end
end
end Residues
