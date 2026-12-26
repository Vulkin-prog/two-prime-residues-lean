module

public import PrimeResidues.AbelPrimes
public import PrimeResidues.PrimeTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing from weighted prefixes to all interval conventions -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

theorem slice_as_difference (hm : 0 ≤ M) (hi : I.OrdConnected) :
    ∃ a b : ℕ, a ≤ b ∧ (b:ℝ) ≤ 4*M ∧ slice M I = b.primesLE \ a.primesLE := by
  let S := slice M I
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,0,le_rfl,by simp; positivity,by rw [sdiff_self]; exact h⟩
  let u := S.min' h
  let v := S.max' h
  obtain ⟨hu,hu'⟩ := mem_filter.mp (show u ∈ slice M I from S.min'_mem h)
  obtain ⟨hv,hv'⟩ := mem_filter.mp (show v ∈ slice M I from S.max'_mem h)
  have he := Nat.mem_primesLE.mp hu
  have hf := Nat.mem_primesLE.mp hv
  have hu₀ := he.2.pos
  have huv : u ≤ v := S.min'_le _ (S.max'_mem h)
  refine ⟨u-1,v,by omega, (Nat.le_floor_iff (by positivity)).mp hf.1,?_⟩
  ext p
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  constructor
  · intro hp
    have hl : u ≤ p := S.min'_le p hp
    have hr : p ≤ v := S.le_max' p hp
    exact ⟨⟨hr,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩,fun h => by omega⟩
  · rintro ⟨⟨hp,hp'⟩,hn⟩
    have h' : ¬p ≤ u-1 := fun h => hn ⟨h,hp'⟩
    have hl : u ≤ p := by omega
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp.trans hf.1,hp'⟩,
      hi.out hu' hv' ⟨Nat.cast_le.mpr hl,Nat.cast_le.mpr hp⟩⟩

def primeNorm (χ : DC q) (S : Finset ℕ) := ‖∑ p ∈ S, χ p‖

theorem interval_prefix (χ : DC q) (hm : 0 ≤ M) (hi : I.OrdConnected)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 4*M → ‖theta χ t‖ ≤ K) :
    primeNorm χ (slice M I) ≤ 2 * (log 2)⁻¹ * K := by
  obtain ⟨a,b,h₁,h₂,he⟩ := slice_as_difference hm hi
  rw [primeNorm,he,eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => χ p)
    (Nat.primesLE_mono h₁)),← prefix_eq,← prefix_eq]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (prefix_le χ h₂ h)
    (prefix_le χ ((Nat.cast_le.mpr h₁).trans h₂) h)).trans_eq (by ring)


end Distribution

end
end
end Residues
