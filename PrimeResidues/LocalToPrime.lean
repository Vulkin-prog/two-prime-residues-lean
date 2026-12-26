module

public import PrimeResidues.SplitPrime
public import PrimeResidues.LocalPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An arbitrary set of prime labels and the original signed quantity -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B U V M N L Q D H K ε η C W : ℝ} {I J : Set ℝ}

abbrev Classes := ∀ n : ℕ, (ZMod n)ˣ

def integerSet (S : Finset ℕ) := S.image (Nat.cast : ℕ → ℤ)

def localData (a : Classes) (q : ℕ) (F S T : Finset ℕ) : Data q :=
  ⟨F,fun t => tClass q t (a (q*t)),fun t => qClass q t (a (q*t)),
    integerSet T,integerSet S,0,0⟩

theorem first_agrees (a : Classes) (q : ℕ) (F S T : Finset ℕ) (t : ↥F) :
    ‖bilinear (localData a q F S T) (fun _ => 1) (fun _ => 1) t‖ =
      firstCost q t (a (q*t)) S T := by
  have hi : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  rw [firstCost,← Real.norm_eq_abs,← Complex.norm_real]
  congr 1
  simp only [bilinear,localData,integerSet,sum_image hi.injOn,Int.cast_natCast,one_mul,
    firstPiece,oscillation,sum_product,Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  split <;> simp

def firstSum (a : Classes) (q : ℕ) (F S T : Finset ℕ) :=
  ∑ t ∈ F, firstCost q t (a (q*t)) S T

def LocalEstimate (η C : ℝ) :=
  ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → required R V ≤ q → 1 ≤ V → V ≤ R^(1/33:ℝ) →
    ∀ (F S T : Finset ℕ), Frequencies.Labels F R q →
      Width (integerSet S) (4*q*(R/V)) → Width (integerSet T) (4*q*(R/V)) →
      ∀ a : Classes, firstSum a q F S T ≤ C*q*(R/V)^2*saving R V η

theorem local_estimate (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ LocalEstimate η C := by
  obtain ⟨C,hC,h⟩ := local_strong hη
  refine ⟨C,hC,?_⟩
  intro R V q hr hq hv hu F S T hf hs ht a
  have hw : Problem (localData a q F S T) (fun _ => 1) (fun _ => 1) R (R/V) :=
    ⟨hf,ht,hs,fun _ _ => by simp,fun _ _ => by simp⟩
  refine le_trans (le_of_eq ?_) (h R V q hr hq hv hu _ _ _ hw)
  rw [firstSum,← sum_coe_sort F (fun t => firstCost q t (a (q*t)) S T)]
  exact sum_congr rfl fun t _ => (first_agrees a q F S T t).symm


end Transfer

end
end
end Residues
