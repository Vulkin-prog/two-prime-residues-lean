module

public import PrimeResidues.CommonPartition
public import PrimeResidues.PowerDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed dyadic interval of extracted prime divisors -/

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

def cofactors (Q R : ℝ) :=
  (Icc 1 ⌊2*Q/R⌋₊).filter (fun q : ℕ => Q/(2*R) < q)

def labels (q : ℕ) (R : ℝ) :=
  (Omitted.dyad R).filter (fun t => t.Prime ∧ q.Coprime t)

def labelCost (a : Classes) (q : ℕ) (R : ℝ) (S T : Finset ℕ) :=
  ∑ t ∈ labels q R, |sumOn (a (q*t)) (S ×ˢ T)|

def blockCost (a : Classes) (Q R : ℝ) (S T : Finset ℕ) :=
  ∑ q ∈ cofactors Q R, labelCost a q R S T

theorem labels_ok (hr : 0 ≤ R) (q : ℕ) : Frequencies.Labels (labels q R) R q := by
  intro t ht
  obtain ⟨hl,hp,hc⟩ := mem_filter.mp ht
  obtain ⟨ht₁,ht₂⟩ := (Omitted.mem_dyad hr).mp hl
  exact ⟨hp,ht₁,ht₂,(ZMod.isUnit_iff_coprime t q).mpr hc.symm⟩

theorem cofactor_ok (hp : 0 < Q) (hr : 0 < R) (hq : q ∈ cofactors Q R) :
    0 < q ∧ Q/(2*R) < q ∧ (q:ℝ) ≤ 2*Q/R := by
  obtain ⟨hw,hl⟩ := mem_filter.mp hq
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hw
  exact ⟨hq₁,hl,(Nat.le_floor_iff (by positivity)).mp hq₂⟩

theorem cofactor_count (hp : 0 < Q) (hr : 0 < R) :
    ((cofactors Q R).card:ℝ) ≤ 2*Q/R := by
  have he : (cofactors Q R).card ≤ (Icc 1 ⌊2*Q/R⌋₊).card := card_le_card (filter_subset _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem labelWeight (hr : 2 ≤ R) (q : ℕ) :
    ∑ t ∈ labels q R, 1/((t:ℝ)-1) ≤ 4 := by
  have hp : 0 < R := by linarith
  have hf := labels_ok hp.le q
  refine le_trans (sum_le_card_nsmul _ _ (2/R) fun t ht => ?_) ?_
  · have he := (hf _ ht).2.1
    rw [div_le_div_iff₀ (by linarith) hp]
    linarith
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hf.card hp.le) (by positivity : 0 ≤ 2/R)).trans
      (le_of_eq (by field_simp; ring))

theorem second_nonneg (hl : 0 ≤ L) (q : ℕ) (S T : Finset ℕ) :
    0 ≤ secondCost L q S T := by
  have he : 0 ≤ twist L S T q :=
    sum_nonneg fun χ _ => mul_nonneg (enlarged_nonneg hl _ _) (enlarged_nonneg hl _ _)
  unfold secondCost
  positivity

theorem label_split (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2)
    (hr : 2 ≤ R) (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime) (a : Classes) :
    labelCost a q R S T ≤ firstSum a q (labels q R) S T +
      4 * secondCost (log X) q S T := by
  refine (sum_le_sum (s:=labels q R) (fun t he => split_bound hl hq hu
    (mem_filter.mp he).2.1 (mem_filter.mp he).2.2 hs ht (a (q*t)))).trans ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (labelWeight hr q)
    (second_nonneg (zero_le_one.trans hl) _ _ _))


end Transfer

end
end
end Residues
