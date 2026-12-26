module

public import PrimeResidues.MovingEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact difference of two product cutoffs at every real endpoint -/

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

def box (M N Y y : ℝ) := region M N (Set.Ioc Y M) (Set.Icc 0 (4*N)) y
def cap (X y : ℝ) := max (X^2) (min y (2*X^2))
def clipped (X M N Y y : ℝ) := box M N Y (cap X y) \ box M N Y (X^2)

theorem box_subset (X M N Y y : ℝ) :
    box M N Y (X^2) ⊆ box M N Y (cap X y) := by
  intro z hz
  obtain ⟨hl,hr⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hl,hr.trans (le_max_left _ _)⟩

theorem mem_clipped (hm : 0 < M) (hn : 0 < N) (he : M*N=X^2)
    (hy : M/2 ≤ Y) {z : ℕ × ℕ} :
    z ∈ clipped X M N Y y ↔ z.1.Prime ∧ z.2.Prime ∧ Y < z.1 ∧ (z.1:ℝ) ≤ M ∧
      X^2 < (↑(z.1*z.2):ℝ) ∧ (↑(z.1*z.2):ℝ) ≤ 2*X^2 ∧ (↑(z.1*z.2):ℝ) ≤ y := by
  rw [clipped,Finset.mem_sdiff]
  simp only [box,region,mem_filter,mem_product,slice,mem_primes
    (by positivity : 0 ≤ 4*M),mem_primes (by positivity : 0 ≤ 4*N),Set.mem_Ioc,Set.mem_Icc,
    cap,le_max_iff,le_min_iff,Nat.cast_mul]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp,_⟩,hl,hr⟩,⟨hq,hv⟩,hw⟩,hg⟩,hh⟩
    have hu : X^2 < (z.1:ℝ)*z.2 := by
      by_contra! h
      exact hh ⟨⟨⟨⟨hp,by linarith⟩,hl,hr⟩,⟨hq,hv⟩,hw⟩,h⟩
    obtain ⟨ht,hc⟩ := hg.resolve_left hu.not_ge
    exact ⟨hp,hq,hl,hr,hu,hc,ht⟩
  · rintro ⟨hp,hq,hl,hr,hu,hc,ht⟩
    have hv : (z.2:ℝ) ≤ 4*N := by
      apply le_of_mul_le_mul_left _ hm
      nlinarith [mul_le_mul_of_nonneg_right (hy.trans hl.le) (Nat.cast_nonneg (α:=ℝ) z.2)]
    exact ⟨⟨⟨⟨⟨hp,by linarith⟩,hl,hr⟩,⟨hq,hv⟩,by positivity,hv⟩,
      Or.inr ⟨ht,hc⟩⟩,fun h => hu.not_ge h.2⟩


theorem signed_eq (hx : 0 < X) (hm : 0 < M) (hn : 0 < N) (he : M*N=X^2)
    (hu : M ≤ X) (hy : M/2 ≤ Y) (a : (ZMod q)ˣ) (y : ℝ) :
    signed a (products X Y M) y = sumOn a (box M N Y (cap X y)) -
      sumOn a (box M N Y (X^2)) := by
  have hp : 0 ≤ Y := by linarith
  rw [sumOn,sumOn,← sum_sdiff_eq_sub (box_subset X M N Y y)]
  symm
  change sumOn a (clipped X M N Y y) = _
  refine sum_bij (fun z _ => z.1*z.2) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hl,hr,h₁,h₂,h₃,h₄,h₅⟩ := (mem_clipped hm hn he hy).mp hz
    exact mem_filter.mpr ⟨(mem_products hp hm.le).mpr
      ⟨h₃,h₄,z.1,z.2,hl,hr,h₁,h₂,rfl⟩,h₅⟩
  · intro z hz z' hz' hd
    obtain ⟨h₁,_,_,hp₁,_⟩ := (mem_clipped hm hn he hy).mp hz
    obtain ⟨h₂,h₃,_,hp₂,hw,_⟩ := (mem_clipped hm hn he hy).mp hz'
    have hh := unique_first hx h₁ h₂ h₃ (hp₁.trans hu) (hp₂.trans hu) hw hd
    exact Prod.ext hh (Nat.eq_of_mul_eq_mul_left h₁.pos (by rwa [← hh] at hd))
  · intro n hn'
    obtain ⟨hf,hg⟩ := mem_filter.mp hn'
    obtain ⟨hl,hr,p,r,h₁,h₂,h₃,h₄,rfl⟩ := (mem_products hp hm.le).mp hf
    exact ⟨(p,r),(mem_clipped hm hn he hy).mpr ⟨h₁,h₂,h₃,h₄,hl,hr,hg⟩,rfl⟩
  · intro z _
    simp [delta,indicator]

theorem box_bound [NeZero q] (N : ℝ)
    (hy : M/2 ≤ Y) (a : (ZMod q)ˣ) (y : ℝ) : |sumOn a (box M N Y y)| ≤ E q M N := by
  have h₁ : admissible M (Set.Ioc Y M) := by
    refine ⟨?_,inferInstance⟩
    intro x h
    obtain ⟨hl,hr⟩ := Set.mem_Ioc.mp h
    exact ⟨by linarith, by linarith⟩
  have h₂ : admissible N (Set.Icc 0 (4*N)) := ⟨Set.Subset.rfl,inferInstance⟩
  exact le_E a h₁ h₂ y

theorem strip_block [NeZero q] (hx : 0 < X) (hm : 0 < M) (hn : 0 < N)
    (he : M*N=X^2) (hu : M ≤ X) (hy : M/2 ≤ Y) :
    discrepancy q (products X Y M) ≤ 2*E q M N := by
  refine discrepancy_le fun a y => ?_
  rw [signed_eq hx hm hn he hu hy,two_mul]
  exact (abs_sub _ _).trans (add_le_add (box_bound N hy a _) (box_bound N hy a _))

end Strip

end
end
end Residues
