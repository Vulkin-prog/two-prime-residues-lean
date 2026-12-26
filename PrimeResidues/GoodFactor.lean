module

public import PrimeResidues.RecoveredRectangle
public import PrimeResidues.DyadicCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covering every good modulus by a cofactor and a prime of multiplicity one -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ : ℝ} {I J : Set ℝ}

def good (U P Q : ℝ) := (Omitted.dyad Q).filter (fun l => ¬ Omitted.Bad U P l)

theorem mem_good :
    l ∈ good U P Q ↔ l ∈ Omitted.dyad Q ∧
      ∃ t : ℕ, t.Prime ∧ U < t ∧ (t:ℝ) ≤ P ∧ l.factorization t = 1 := by
  simp only [good,mem_filter,Omitted.bad_iff,not_not]

theorem simple_factor (hl : 0 < l) (ht : t.Prime) (he : l.factorization t = 1) :
    ∃ q : ℕ, l = q*t ∧ q.Coprime t := by
  have hd : t ∣ l := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨q,rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hl
  rw [Nat.factorization_mul ht.ne_zero hq.ne', add_apply,ht.factorization_self] at he
  have hz : q.factorization t = 0 := by omega
  have hh := (Nat.factorization_eq_zero_iff q t).mp hz
  exact ⟨q,mul_comm _ _,(ht.coprime_iff_not_dvd.mpr
    ((hh.resolve_left (not_not.mpr ht)).resolve_right hq.ne')).symm⟩

theorem product_block (hp : 0 < Q) (hr : 0 < R)
    (ht : t.Prime) (hc : q.Coprime t)
    (he : q*t ∈ Omitted.dyad Q) (h₁ : R < t) (h₂ : (t:ℝ) ≤ 2*R) :
    q ∈ cofactors Q R ∧ t ∈ labels q R := by
  obtain ⟨hl,hu⟩ := (Omitted.mem_dyad hp.le).mp he
  rw [Nat.cast_mul] at hl hu
  have hq : 0 < q := Nat.pos_of_mul_pos_right (Omitted.dyad_pos he)
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, Nat.le_floor ?_⟩,?_⟩,
    mem_filter.mpr ⟨(Omitted.mem_dyad hr.le).mpr ⟨h₁,h₂⟩,ht,hc⟩⟩
  · rw [le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg q)).trans hu
  · rw [div_lt_iff₀ (by positivity)]
    exact hl.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg q))

def indices (U P X : ℝ) :=
  (range (depth X)).filter (fun i => scale U i ≤ P)

theorem cover_good (hp : 0 < Q) (hu : 1 ≤ U) (hx : 1 ≤ X) (hw : P ≤ X)
    (he : l ∈ good U P Q) :
    ∃ i ∈ indices U P X, ∃ q ∈ cofactors Q (scale U i), ∃ t ∈ labels q (scale U i),
      q*t=l := by
  obtain ⟨hd,t,ht,h₁,h₂,h₃⟩ := mem_good.mp he
  obtain ⟨q,rfl,hc⟩ := simple_factor (Omitted.dyad_pos hd) ht h₃
  have hc' : (t:ℝ) ≤ scale U (depth X) :=
    ((h₂.trans hw).trans (depth_covers (zero_lt_one.trans_le hx))).trans
      (le_mul_of_one_le_left (by positivity) hu)
  obtain ⟨i,hi,hl,hr⟩ := in_scale h₁ hc'
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨hq,ht'⟩ := product_block hp (hu'.trans_le (scale_lower hu'.le i)) ht hc hd hl hr
  exact ⟨i,mem_filter.mpr ⟨hi,hl.le.trans h₂⟩,q,hq,t,ht',rfl⟩


theorem linked_sum (hp : 0 < Q) (hu : 1 ≤ U) (hx : 1 ≤ X) (hw : P ≤ X)
    (a : Classes) (S T : Finset ℕ) :
    ∑ l ∈ good U P Q, |sumOn (a l) (S ×ˢ T)| ≤
      ∑ i ∈ indices U P X, blockCost a Q (scale U i) S T := by
  let block (i : ℕ) := (cofactors Q (scale U i)).sigma
    (fun q => labels q (scale U i))
  let g (z : Σ _ : ℕ, Σ _ : ℕ, ℕ) := z.2.1 * z.2.2
  have he (l) (hl : l ∈ good U P Q) :
      ∃ j ∈ (indices U P X).sigma block, g j = l := by
    obtain ⟨i,hi,q,hq,t,ht,h⟩ := cover_good hp hu hx hw hl
    exact ⟨⟨i,q,t⟩,mem_sigma.mpr ⟨hi,mem_sigma.mpr ⟨hq,ht⟩⟩,h⟩
  refine le_trans (cover_sum (fun l => |sumOn (a l) (S ×ˢ T)|)
    g (fun _ => abs_nonneg _) he) ?_
  simp only [block,sum_sigma,g,blockCost,labelCost,le_refl]

theorem linked_cost (hp : 0 < Q) (hu : 1 ≤ U) (hx : 1 ≤ X) (hw : P ≤ X)
    (a : Classes) (S T : Finset ℕ) (hk : 0 ≤ K)
    (h : ∀ R : ℝ, U ≤ R → R ≤ P → blockCost a Q R S T ≤ K) :
    ∑ l ∈ good U P Q, |sumOn (a l) (S ×ˢ T)| ≤ (2*log X+1)*K := by
  refine (linked_sum hp hu hx hw a S T).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ K fun i hi => h _
    (scale_lower (zero_le_one.trans hu) i) (mem_filter.mp hi).2) ?_
  rw [nsmul_eq_mul]
  have hc : (indices U P X).card ≤ (range (depth X)).card := card_le_card (filter_subset _ _)
  rw [card_range] at hc
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (depth_count hx)) hk

end Transfer

end
end
end Residues
