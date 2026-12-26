module

public import PrimeResidues.RowExpansion
public import PrimeResidues.FreeEighth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The crossed local data carried by an injective list of eight primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats Frequencies

structure Walk (q : ℕ) where
  p : Pos → ℕ
  a : ∀ i, (ZMod (p i))ˣ
  b : Pos → (ZMod q)ˣ
  prime : ∀ i, (p i).Prime
  different : Function.Injective p
  base : ∀ i, q.Coprime (p i)

def toWalk (D₀ : Data q) (hl : Labels D₀.primes R q)
    (t : ListOf D₀) (ht : Function.Injective t) : Walk q where
  p i := (t i).val
  a i := D₀.a (t i)
  b i := D₀.b (t i)
  prime i := (hl _ (t i).property).1
  different _ _ he := ht (Subtype.ext he)
  base i := ((ZMod.isUnit_iff_coprime _ _).mp (hl _ (t i).property).2.2.2).symm

namespace Walk

variable (W : Walk q) {i j : Pos}

instance fact_prime (i : Pos) : Fact (W.p i).Prime := ⟨W.prime i⟩

def good (R : ℝ) := ∀ i, R < W.p i ∧ (W.p i:ℝ) ≤ 2*R

theorem in_range (D₀ : Data q) (hl : Labels D₀.primes R q)
    (t : ListOf D₀) (ht : Function.Injective t) :
    (toWalk D₀ hl t ht).good R :=
  fun i ↦ ⟨(hl _ (t i).property).2.1,(hl _ (t i).property).2.2.1⟩

theorem coprime (h : i ≠ j) : (W.p i).Coprime (W.p j) :=
  (Nat.coprime_primes (W.prime _) (W.prime _)).mpr fun he ↦ h (W.different he)

theorem skip (i : Pos) : i-1 ≠ i+1 := by revert i; decide

def edge (i : Pos) : Edge q (W.p i) (W.p (i+1)) where
  left := W.a i
  right := W.a (i+1)
  next := W.p (i+1+1)
  prev := W.p (i-1)
  left_ok := W.coprime (by revert i; decide)
  right_ok := W.coprime (skip i)
  distinct := W.coprime (no_self i)
  base := (W.base i).mul_right (W.base (i+1))

abbrev modulus (i : Pos) := W.p (i-1) * W.p (i+1)

theorem mod_base (i : Pos) : q.Coprime (W.modulus i) :=
  (W.base _).mul_right (W.base _)

def test (i : Pos) (m : Octet) :=
  column (W.coprime (skip i)) (W.a (i-1)) (W.a (i+1)) (m (i-1)) (m i)

def loc (w : (ZMod q)ˣ) (i : Pos) : ZMod q := ↑(w / W.b i)

def target (i : Pos) := W.b i * W.b (i+1)

def mid (w : (ZMod q)ˣ) (i : Pos) : ZMod q := ↑(W.target i / w)

theorem dyad (h : W.good R) (i j : Pos) : Dyad R (W.p i) (W.p j) :=
  ⟨(h i).1,(h i).2,(h j).1,(h j).2⟩

end Walk

end Smooth

end
end
end Residues
