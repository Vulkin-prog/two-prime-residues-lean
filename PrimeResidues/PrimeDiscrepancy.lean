module

public import PrimeResidues.PlateMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The published uniform error for ordered products of primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

def admissible (X : ℝ) (I : Set ℝ) := I ⊆ Set.Icc 0 (4*X) ∧ I.OrdConnected

def slice (M : ℝ) (I : Set ℝ) := (primes (4*M)).filter (fun p : ℕ => (p:ℝ) ∈ I)

def region (M N : ℝ) (I J : Set ℝ) (y : ℝ) :=
  (slice M I ×ˢ slice N J).filter (fun z : ℕ × ℕ => (z.1:ℝ) * z.2 ≤ y)

def delta (a : (ZMod q)ˣ) (z : ℕ × ℕ) :=
  indicator a z.1 z.2 - (if (z.1*z.2).Coprime q then (q.totient:ℝ)⁻¹ else 0)

def sumOn (a : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)) := ∑ z ∈ P, delta a z

def values (q : ℕ) (M N : ℝ) : Set ℝ :=
  {e | ∃ (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ), admissible M I ∧ admissible N J ∧
        e = |sumOn a (region M N I J y)|}

/-- §1. Supremum over reduced classes, both intervals and the real cutoff on the product. -/
def E (q : ℕ) (M N : ℝ) := sSup (values q M N)

theorem region_subset (M N : ℝ) (I J : Set ℝ) (y : ℝ) :
    region M N I J y ⊆ primes (4*M) ×ˢ primes (4*N) := by
  intro z hz
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
  exact mem_product.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hr).1⟩

theorem zero_mem (q : ℕ) (M N : ℝ) : 0 ∈ values q M N := by
  refine ⟨1,∅,∅,0,⟨Set.empty_subset _,inferInstance⟩,⟨Set.empty_subset _,inferInstance⟩,?_⟩
  simp [region,slice,sumOn]

theorem values_finite (q : ℕ) [NeZero q] (M N : ℝ) : (values q M N).Finite := by
  let f (z : (ZMod q)ˣ × Finset (ℕ × ℕ)) := |sumOn z.1 z.2|
  refine ((univ ×ˢ (primes (4*M) ×ˢ primes (4*N)).powerset).image f).finite_toSet.subset ?_
  rintro x ⟨a,I,J,y,_,_,rfl⟩
  exact mem_image.mpr ⟨(a,region M N I J y),mem_product.mpr
    ⟨mem_univ _,mem_powerset.mpr (region_subset _ _ _ _ _)⟩,rfl⟩

theorem E_le {K : ℝ} (h : ∀ (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ),
    admissible M I → admissible N J → |sumOn a (region M N I J y)| ≤ K) :
    E q M N ≤ K := by
  refine csSup_le ⟨_,zero_mem _ _ _⟩ ?_
  rintro x ⟨a,I,J,y,hi,hj,rfl⟩
  exact h a I J y hi hj

theorem le_E [NeZero q] (a : (ZMod q)ˣ) (hi : admissible M I) (hj : admissible N J) (y : ℝ) :
    |sumOn a (region M N I J y)| ≤ E q M N :=
  le_csSup (values_finite q M N).bddAbove ⟨a,I,J,y,hi,hj,rfl⟩

theorem E_nonneg (q : ℕ) [NeZero q] (M N : ℝ) : 0 ≤ E q M N :=
  le_csSup (values_finite q M N).bddAbove (zero_mem q M N)

theorem E_one (M N : ℝ) : E 1 M N = 0 := by
  refine le_antisymm (E_le fun a I J y _ _ => ?_) (E_nonneg _ _ _)
  have he (z : ℕ × ℕ) : delta a z = 0 := by
    simp [delta,indicator,Subsingleton.elim ((z.1:ZMod 1) * z.2) a.val]
  simp [sumOn,he]


end PrimePairs

end
end
end Residues
