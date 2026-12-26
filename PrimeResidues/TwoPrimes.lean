module

public import PrimeResidues.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting a surviving simple pole at each prime and combining the projections -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {s t : Triple n} {y : ZMod D}

theorem grouped (y : ZMod p) (s : Triple n) (S : Finset (ZMod p)) (h : support p s ⊆ S) :
    ∑ a ∈ S, (multiplicity s a:ZMod p) * (y+a)⁻¹ = value y s := by
  have hh (i : Fin 3) (_ : i ∈ univ) : address p s i ∈ S :=
    h (mem_image_of_mem _ (mem_univ i))
  rw [value,←sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [multiplicity,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem projected_simple (f : ZMod D →+* ZMod p) (h : simple y s) : simple (f y) s := by
  intro i
  simpa only [address,map_add,map_natCast] using (h i).map f

theorem projected_value (f : ZMod D →+* ZMod p) (h : simple y s) :
    f (value y s) = value (f y) s := by
  rw [value,value,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  apply (projected_simple f h i).mul_right_cancel
  have he := congrArg f (ZMod.inv_mul_of_unit _ (h i))
  rw [map_mul,map_add,map_one] at he
  rw [ZMod.inv_mul_of_unit _ (projected_simple f h i)]
  simpa only [address,map_natCast] using he

theorem projected_solution [NeZero D] [NeZero p] (f : ZMod D →+* ZMod p)
    (h : y ∈ solutions D s t) : f y ∈ solutions p s t := by
  obtain ⟨_,hs,ht,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_univ _,projected_simple f hs,projected_simple f ht,?_⟩
  rw [←projected_value f hs,←projected_value f ht,he]

theorem five [Fact p.Prime] (hp : n ≤ p) (hp' : 3 < p) (h : t ∉ repeats s) :
    (solutions p s t).card ≤ 5 := by
  apply six_shifts (poles p s t) _ (residue s t) (at_most_six ..) (survives hp hp' h)
  · intro y hy z hz
    obtain ⟨_,hs,ht,_⟩ := mem_filter.mp hy
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
      exact (hs i).ne_zero
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₂
    exact (ht i).ne_zero
  intro y hy
  obtain ⟨_,_,_,he⟩ := mem_filter.mp hy
  simp only [residue,div_eq_mul_inv,sub_mul,sum_sub_distrib]
  rw [poles,grouped y s _ subset_union_left,grouped y t _ subset_union_right,he,sub_self]

theorem twenty_five [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hp : n ≤ p) (hr : n ≤ r)
    (hp' : 3 < p) (hr' : 3 < r) (h : t ∉ repeats s) :
    (solutions (p*r) s t).card ≤ 25 := by
  let e := ZMod.chineseRemainder ((Nat.coprime_primes (Fact.out) (Fact.out)).mpr hpr)
  refine two_components _ _ _ e (five hp hp' h) (five hr hr' h) ?_ e.injective.injOn
  intro y hy
  exact mem_product.mpr ⟨projected_solution ((RingHom.fst _ _).comp e.toRingHom) hy,
    projected_solution ((RingHom.snd _ _).comp e.toRingHom) hy⟩


end Moving

end
end
end Residues
