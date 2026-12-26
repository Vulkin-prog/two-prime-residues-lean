module

public import PrimeResidues.ShortProgressions
public import PrimeResidues.RepeatBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real arithmetic matrix after crossing and deleting its diagonal blocks -/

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

structure Data (q : ℕ) where
  primes : Finset ℕ
  a : ∀ t : ↥primes, (ZMod t.val)ˣ
  b : ↥primes → (ZMod q)ˣ
  N : Finset ℤ
  M : Finset ℤ
  chi : ℤ → ℝ
  psi : ℤ → ℝ

abbrev Data.Label (D : Data q) := ↥D.primes

def Data.columns (D : Data q) (w : (ZMod q)ˣ) (t : D.Label) :=
  progression D.N (↑(w / D.b t) : ZMod q)

def Data.mids (D : Data q) (w : (ZMod q)ˣ) (t t' : D.Label) :=
  progression D.M (↑(D.b t * D.b t' / w) : ZMod q)

abbrev Data.Coord (D : Data q) (w : (ZMod q)ˣ) :=
  Σ t : D.Label, ↥(D.columns w t)

def Data.label (D : Data q) (w : (ZMod q)ˣ) (i : D.Coord w) := i.1

def Data.entries (D : Data q) (w : (ZMod q)ˣ) (R : ℝ)
    (t t' : D.Label) (n n' : ℤ) :=
  D.chi n * D.chi n' / R * ∑ m ∈ D.mids w t t',
    D.psi m ^ 2 * kernel (D.a t') m n * kernel (D.a t) m n'

def Data.crossed (D : Data q) (w : (ZMod q)ˣ) (R : ℝ) :
    Matrix (D.Coord w) (D.Coord w) ℝ :=
  Matrix.of (fun i j ↦ D.entries w R i.1 j.1 i.2.val j.2.val)

def Data.deleted (D : Data q) (w : (ZMod q)ˣ) (R : ℝ) :
    Matrix (D.Coord w) (D.Coord w) ℝ :=
  Matrix.of (fun i j ↦ if i.1 = j.1 then 0 else D.crossed w R i j)

structure Bounded (D : Data q) (C R : ℝ) : Prop where
  scale : 1 ≤ R
  base : 1 ≤ C
  labels : Labels D.primes R q
  column : Width D.N (C*q*R)
  middle : Width D.M (C*q*R)
  chi : ∀ n ∈ D.N, |D.chi n| ≤ C
  psi : ∀ m ∈ D.M, |D.psi m| ≤ C

variable {D : Data q} {w : (ZMod q)ˣ}

theorem deleted_symm (D : Data q) (w : (ZMod q)ˣ) (R : ℝ) :
    (D.deleted w R)ᵀ = D.deleted w R := by
  ext i j
  simp only [Matrix.transpose_apply,Data.deleted,Matrix.of_apply]
  by_cases he : i.1 = j.1
  · rw [ite_eq_left he,ite_eq_left he.symm]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
  simp only [Data.crossed,Matrix.of_apply,Data.entries,Data.mids]
  rw [mul_comm (D.b j.1) (D.b i.1),mul_comm (D.chi j.2.val)]
  refine congrArg (_ * ·) (sum_congr rfl fun m _ ↦ ?_)
  ring

theorem block_sum (D : Data q) (w : (ZMod q)ˣ) (l : D.Label) (f : D.Coord w → ℝ) :
    ∑ i ∈ block (D.label w) l, f i = ∑ n : ↥(D.columns w l), f ⟨l,n⟩ := by
  unfold block
  rw [sum_filter,Fintype.sum_sigma]
  simp only [Data.label]
  rw [sum_eq_single l]
  · simp
  · intro l' _ h
    simp [h]
  · simp


end Repeats

end
end
end Residues
