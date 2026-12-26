module

public import PrimeResidues.ComplexForm
public import PrimeResidues.RepeatedLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoring the diagonal and using the actual fibre dimensions -/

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

variable {S Y : ℝ} {α β : ℤ → ℂ}
open scoped ComplexConjugate

structure Short (D : Data q) (C R S : ℝ) : Prop extends Bounded D C R where
  length : 1 ≤ S
  nSize : Width D.N (C*q*S)
  mSize : Width D.M (C*q*S)

theorem Short.dim [NeZero q] (h : Short D C R S) (w : (ZMod q)ˣ) :
    (Fintype.card (D.Coord w):ℝ) ≤ 6*C*R*S := by
  have hc := zero_lt_one.trans_le h.base
  have hs := zero_lt_one.trans_le h.length
  have hr := zero_lt_one.trans_le h.scale
  change (Fintype.card (Σ t : D.Label, ↥(D.columns w t)):ℝ) ≤ _
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  refine (sum_le_sum (fun t _ ↦
    progression_count h.length h.base h.nSize (↑(w/D.b t):ZMod q))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card ↥D.primes:ℝ) * _ ≤ _
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right (h.labels.card hr.le) (by positivity)).trans_eq (by ring)

theorem Short.count [NeZero q] (h : Short D C R S) :
    (D.M.card:ℝ) ≤ 3*C*q*S := by
  have he : 1 ≤ C*q*S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h.base
      (by exact_mod_cast (NeZero.one_le (n:=q)))) h.length
  exact (spaced h.mSize zero_lt_one he (q:=1) (by norm_num)
    (fun _ _ _ _ ↦ by simp)).trans_eq (by ring)

theorem diagonal_cost [NeZero q] (h : Bounded D C R) (w : (ZMod q)ˣ) :
    Rows (D.crossed w R - D.deleted w R) (blockCost C/R) := by
  intro i
  refine le_trans (le_of_eq ?_) (local_crossed h w i i.1)
  unfold block
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases he : i.1 = j.1
  · simp [Matrix.sub_apply,Data.deleted,Data.label,he]
  · simp [Matrix.sub_apply,Data.deleted,Data.label,he,Ne.symm he]

theorem units_count (q : ℕ) [NeZero q] : (Fintype.card (ZMod q)ˣ:ℝ) ≤ q := by
  rw [ZMod.card_units_eq_totient]; exact Nat.cast_le.mpr (Nat.totient_le _)

theorem crossed_mean [NeZero q] (h : Short D C R S) (hy : 0 ≤ Y)
    (htrace : traceMean D R ≤ Y^8)
    {g : ∀ w, D.Coord w → ℂ} (hg : ∀ w i, ‖g w i‖ ≤ 1) :
    (∑ w, form (D.crossed w R) (g w)) ≤ (q:ℝ) * (6*C*R*S) * (2*Y+blockCost C/R) := by
  have hc := zero_lt_one.trans_le h.base
  have hs := zero_lt_one.trans_le h.length
  have hr := zero_lt_one.trans_le h.scale
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he := form_mean (M:=fun w ↦ D.deleted w R) (units_count q) hq
    (by positivity : 0 ≤ 6*C*R*S) hy (fun w ↦ deleted_symm D w R) h.dim htrace hg
  have hi : 0 ≤ blockCost C/R := by unfold blockCost; positivity
  refine (sum_le_sum (fun w _ ↦ form_diff (diagonal_cost h.toBounded w) hi
    (hg w) (h.dim w))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact (add_le_add he (mul_le_mul_of_nonneg_right (units_count _) (by positivity))).trans_eq
    (by ring)


end Repeats

end
end
end Residues
