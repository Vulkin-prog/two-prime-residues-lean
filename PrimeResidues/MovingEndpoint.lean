module

public import PrimeResidues.StripProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving-endpoint discrepancy of a finite set of integers -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Strip

open PrimePairs Hyperbola Transfer Distribution Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ y : ℝ} {I J : Set ℝ}

def signed (a : (ZMod q)ˣ) (S : Finset ℕ) (y : ℝ) :=
  ∑ n ∈ S.filter (fun n : ℕ => (n:ℝ) ≤ y), delta a (n,1)

def spectrum (q : ℕ) (S : Finset ℕ) : Set ℝ :=
  {u | ∃ (a : (ZMod q)ˣ) (y : ℝ), u = |signed a S y|}

def discrepancy (q : ℕ) (S : Finset ℕ) := sSup (spectrum q S)

def cumulative (Z : ℝ) (S : Finset ℕ) :=
  ∑ n ∈ Icc 1 ⌊Z⌋₊, discrepancy n S

theorem standard_delta (a : (ZMod q)ˣ) (n : ℕ) :
    delta a (n,1) =
      (if (n:ZMod q) = a.val then (1:ℝ) else 0) -
        (if n.Coprime q then (q.totient:ℝ)⁻¹ else 0) := by
  simp [delta,indicator]

theorem spectrum_finite (q : ℕ) [NeZero q] (S : Finset ℕ) :
    (spectrum q S).Finite := by
  let f (z : (ZMod q)ˣ × Finset ℕ) := |∑ n ∈ z.2, delta z.1 (n,1)|
  refine ((univ ×ˢ S.powerset).image f).finite_toSet.subset ?_
  rintro x ⟨a,y,rfl⟩
  exact mem_image.mpr ⟨(a,S.filter (fun n : ℕ => (n:ℝ) ≤ y)),mem_product.mpr
    ⟨mem_univ _,mem_powerset.mpr (filter_subset _ _)⟩,rfl⟩

theorem spectrum_nonempty (q : ℕ) (S : Finset ℕ) : (spectrum q S).Nonempty :=
  ⟨_,1,0,rfl⟩

theorem le_discrepancy [NeZero q] (a : (ZMod q)ˣ) (S : Finset ℕ) (y : ℝ) :
    |signed a S y| ≤ discrepancy q S :=
  le_csSup (spectrum_finite q S).bddAbove ⟨a,y,rfl⟩

theorem discrepancy_le (h : ∀ (a : (ZMod q)ˣ) (y : ℝ), |signed a S y| ≤ K) :
    discrepancy q S ≤ K := by
  refine csSup_le (spectrum_nonempty q S) ?_
  rintro x ⟨a,y,rfl⟩
  exact h a y

theorem cumulative_empty (Z : ℝ) : cumulative Z ∅ = 0 := by
  refine sum_eq_zero fun n hn => ?_
  let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp hn).1).ne'⟩
  exact le_antisymm (discrepancy_le (by simp [signed]))
    ((abs_nonneg _).trans (le_discrepancy (1 : (ZMod n)ˣ) ∅ 0))

theorem cumulative_subadd (Z : ℝ) (S T : Finset ℕ) (he : Disjoint S T) :
    cumulative Z (S ∪ T) ≤ cumulative Z S + cumulative Z T := by
  unfold cumulative
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => discrepancy_le ?_
  let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp hn).1).ne'⟩
  intro a y
  have hw : signed a (S ∪ T) y = signed a S y + signed a T y := by
    simp only [signed,sum_filter,sum_union he]
  rw [hw]
  exact (abs_add_le _ _).trans (add_le_add (le_discrepancy a S y) (le_discrepancy a T y))


end Strip

end
end
end Residues
