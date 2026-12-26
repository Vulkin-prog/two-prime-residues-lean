module

public import PrimeResidues.DensityConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counts of representations and their exact reduced average -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Density Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

def hits (a : (ZMod q)ˣ) (S T : Finset ℕ) :=
  (S ×ˢ T).filter (fun z : ℕ × ℕ => (z.1:ZMod q)*z.2 = a.val)

def pairs (a : (ZMod q)ˣ) (S T : Finset ℕ) (distinct : Bool) :=
  (hits a S T).filter (fun z => distinct = true → z.1 ≠ z.2)

def units (q : ℕ) (S : Finset ℕ) := S.filter (fun p => p.Coprime q)

theorem mem_pairs (a : (ZMod q)ˣ) :
    (p,n) ∈ pairs a S T D₀ ↔ p ∈ S ∧ n ∈ T ∧ (p:ZMod q)*n = a.val ∧
        (D₀ = true → p ≠ n) := by
  simp only [pairs,hits,mem_filter,mem_product,and_assoc]

theorem reduced_eq (a : (ZMod q)ˣ) (S T : Finset ℕ) :
    sumOn a (S ×ˢ T) = ((hits a S T).card:ℝ) -
      ((units q S).card:ℝ) * (units q T).card * (q.totient:ℝ)⁻¹ := by
  have he : (S ×ˢ T).filter (fun z : ℕ × ℕ => (z.1*z.2).Coprime q) =
      units q S ×ˢ units q T := by
    ext z
    simp only [units,mem_filter,mem_product,Nat.coprime_mul_iff_left]
    tauto
  unfold sumOn delta indicator
  rw [sum_sub_distrib,← sum_filter,← sum_filter,he,sum_const,sum_const,
    card_product,nsmul_eq_mul,nsmul_eq_mul,mul_one,Nat.cast_mul]
  rfl

theorem square_region (hm : 0 < X) (I J : Set ℝ) :
    region X X I J ((4*X)^2) = slice X I ×ˢ slice X J := by
  apply filter_true_of_mem
  intro z hz
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  rw [sq]
  exact mul_le_mul ((mem_primes (by positivity)).mp (mem_filter.mp hl).1).2
    ((mem_primes (by positivity)).mp (mem_filter.mp hr).1).2 (by positivity) (by positivity)

theorem ordered_error (hq : 0 < q) (hx : 0 < X) (hi : admissible X I)
    (hj : admissible X J) (a : (ZMod q)ˣ) :
    |(q.totient:ℝ) * (hits a (slice X I) (slice X J)).card -
     ((units q (slice X I)).card:ℝ) * (units q (slice X J)).card| ≤
      q.totient * E q X X := by
  let : NeZero q := ⟨hq.ne'⟩
  have ht := le_E a hi hj ((4*X)^2)
  rw [square_region hx,reduced_eq] at ht
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr hq)
  have he := mul_le_mul_of_nonneg_left ht hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_comm (q.totient:ℝ)
    (_ * (q.totient:ℝ)⁻¹),mul_assoc _ (q.totient:ℝ)⁻¹,
    inv_mul_cancel₀ hp.ne',mul_one] at he
  exact he

theorem unit_le (q : ℕ) (S : Finset ℕ) :
    ((units q S).card:ℝ) ≤ S.card :=
  Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem labels (hq : 0 < q) (X : ℝ) (I : Set ℝ) :
    ((slice X I).card:ℝ) ≤ (units q (slice X I)).card + (q.primeFactors.card:ℝ) := by
  have h : slice X I ⊆ units q (slice X I) ∪ q.primeFactors := by
    intro n hn
    by_cases hc : n.Coprime q
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hc⟩))
    have hp := Distribution.slice_prime hn
    exact mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr
      ⟨hp,not_not.mp (mt hp.coprime_iff_not_dvd.mpr hc),hq.ne'⟩))
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

end Products

end
end
end Residues
