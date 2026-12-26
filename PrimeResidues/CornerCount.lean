module

public import PrimeResidues.PrimeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # At most two boundary layers along each grid diagonal -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

variable {i j k l u v w : ℕ} {a₁ a₂ a₃ z b : ℕ × ℕ} {y : ℝ}

def before (a b : ℕ × ℕ) := a.1 < b.1 ∧ a.2 < b.2

def startCells (W : Finset (ℕ × ℕ)) :=
  W.filter (fun b => ¬ ∃ a ∈ W, before a b)

def endCells (W : Finset (ℕ × ℕ)) :=
  W.filter (fun b => ¬ ∃ a ∈ W, before b a)

def rim (W : Finset (ℕ × ℕ)) := startCells W ∪ endCells W

theorem bins_iff : b ∈ bins k ↔ b.1 < k ∧ b.2 < k := by
  simp only [bins,mem_product,mem_range]

theorem diagonal_injection (hp : P ⊆ bins k) (h : ∀ a ∈ P, ∀ b ∈ P, ¬ before a b) :
    P.card ≤ 2*k := by
  let f (z : ℕ × ℕ) := z.1+k-z.2
  rw [← card_range (2*k)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro a ha
    obtain ⟨hl,hr⟩ := bins_iff.mp (hp ha)
    apply mem_range.mpr
    dsimp [f]
    omega
  · intro a ha b hb he
    obtain ⟨hl,hr⟩ := bins_iff.mp (hp ha)
    obtain ⟨hl',hr'⟩ := bins_iff.mp (hp hb)
    have h₁ := h a ha b hb
    have h₂ := h b hb a ha
    unfold before at h₁ h₂
    dsimp [f] at he
    exact Prod.ext (by omega) (by omega)

theorem rim_card (hp : P ⊆ bins k) : (rim P).card ≤ 4*k := by
  have hl : (startCells P).card ≤ 2*k := by
    refine diagonal_injection ((filter_subset _ _).trans hp) fun a ha b hb he => ?_
    exact (mem_filter.mp hb).2 ⟨a,(mem_filter.mp ha).1,he⟩
  have hr : (endCells P).card ≤ 2*k := by
    refine diagonal_injection ((filter_subset _ _).trans hp) fun a ha b hb he => ?_
    exact (mem_filter.mp ha).2 ⟨b,(mem_filter.mp hb).1,he⟩
  exact (card_union_le _ _).trans (by omega)

theorem inside_rim (hz : z ∈ P) (h : z ∉ rim P) :
    (∃ a ∈ P, before a z) ∧ (∃ b ∈ P, before z b) := by
  constructor
  · by_contra ht
    exact h (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,ht⟩)))
  · by_contra ht
    exact h (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,ht⟩)))

theorem tile_order (ha : a₁ ∈ tile M N k a₂) (hb : z ∈ tile M N k b)
    (he : before a₂ b) : a₁ ≤ z := by
  obtain ⟨hl,hr⟩ := mem_product.mp ha
  obtain ⟨hl',hr'⟩ := mem_product.mp hb
  exact ⟨(ordered_band hl hl' he.1).le,(ordered_band hr hr' he.2).le⟩


theorem region_sandwich (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hu : a₁ ∈ region M N I J y) (hv : a₂ ∈ region M N I J y)
    (hz : z ∈ tile M N k b) (h₁ : a₁ ≤ z) (h₂ : z ≤ a₂) :
    z ∈ region M N I J y := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hu).1
  obtain ⟨hl',hr'⟩ := mem_product.mp (mem_filter.mp hv).1
  obtain ⟨hf,hg⟩ := mem_product.mp hz
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hf).1,?_⟩,
    mem_filter.mpr ⟨(mem_filter.mp hg).1,?_⟩⟩,?_⟩
  · exact hi.out (mem_filter.mp hl).2 (mem_filter.mp hl').2
      ⟨Nat.cast_le.mpr h₁.1,Nat.cast_le.mpr h₂.1⟩
  · exact hj.out (mem_filter.mp hr).2 (mem_filter.mp hr').2
      ⟨Nat.cast_le.mpr h₁.2,Nat.cast_le.mpr h₂.2⟩
  · exact le_trans (mul_le_mul (Nat.cast_le.mpr h₂.1) (Nat.cast_le.mpr h₂.2)
      (by positivity) (by positivity)) (mem_filter.mp hv).2

def occupied (M N : ℝ) (k : ℕ) (P : Finset (ℕ × ℕ)) :=
  (bins k).filter (fun b => (P ∩ tile M N k b).Nonempty)

theorem tile_full (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hb : b ∈ occupied M N k (region M N I J y))
    (he : b ∉ rim (occupied M N k (region M N I J y))) :
    tile M N k b ⊆ region M N I J y := by
  obtain ⟨⟨c,hc,hl⟩,⟨d,hd,hr⟩⟩ := inside_rim hb he
  obtain ⟨u,hu⟩ := (mem_filter.mp hc).2
  obtain ⟨v,hv⟩ := (mem_filter.mp hd).2
  obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
  intro z hz
  exact region_sandwich hi hj hu₁ hv₁ hz (tile_order hu₂ hz hl) (tile_order hz hv₂ hr)

end PrimePairs

end
end
end Residues
