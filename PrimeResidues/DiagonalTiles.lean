module

public import PrimeResidues.PrimeAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discarding equal factors using only interval discrepancy -/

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

def single (a : (ZMod q)ˣ) (X : ℝ) (k i : ℕ) :=
  hits a (slice X (band X k i)) (slice X (band X k i))

theorem diagonal_cover (hx : 0 < X) (hk : 0 < k) (a : (ZMod q)ˣ)
    (I J : Set ℝ) (D₀ : Bool) :
    hits a (slice X I) (slice X J) ⊆ pairs a (slice X I) (slice X J) D₀ ∪
      (range k).biUnion (single a X k) := by
  rintro ⟨p,r⟩ h
  by_cases he : p = r
  · subst r
    obtain ⟨hm,hc⟩ := mem_filter.mp h
    have hp := (mem_filter.mp (mem_product.mp hm).1).1
    have hl := (band_mem hp hx hk).mpr rfl
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨row X k p,mem_range.mpr (row_lt hx hk hp),mem_filter.mpr ⟨mem_product.mpr ⟨hl,hl⟩,hc⟩⟩))
  exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,fun _ => he⟩))

theorem single_bound (hq : 0 < q) (hk : 0 < k) (hw : (k:ℝ) ≤ X) (a : (ZMod q)ˣ)
    (i : ℕ) :
    (q.totient:ℝ) * (single a X k i).card ≤ (5*X/k)^2 + q.totient * E q X X := by
  have hx := (Nat.cast_pos.mpr hk).trans_le hw
  have ht := hit_upper hq hx (band_ok X k i) (band_ok X k i) a
  refine ht.trans (add_le_add_left ?_ _)
  rw [← sq]
  exact pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr (slice_band_le X k i)).trans (width_le hk hw)) _

theorem diagonal_bound (hq : 0 < q) (hk : 0 < k) (hw : (k:ℝ) ≤ X) (a : (ZMod q)ˣ)
    (I J : Set ℝ) (D₀ : Bool) :
    (q.totient:ℝ) * (hits a (slice X I) (slice X J)).card ≤
    (q.totient:ℝ) * (pairs a (slice X I) (slice X J) D₀).card +
      (25*X^2/k + (k:ℝ)*(q.totient * E q X X)) := by
  have hx := (Nat.cast_pos.mpr hk).trans_le hw
  have ht : ((hits a (slice X I) (slice X J)).card:ℝ) ≤
      ((pairs a (slice X I) (slice X J) D₀).card:ℝ) +
      ∑ i ∈ range k, ((single a X k i).card:ℝ) := by
    exact_mod_cast ((card_le_card (diagonal_cover hx hk a I J D₀)).trans
      (card_union_le _ _)).trans (Nat.add_le_add_left card_biUnion_le _)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (q.totient:ℝ))).trans ?_
  rw [mul_add,mul_sum]
  apply add_le_add_right
  refine (sum_le_sum (fun i _ => single_bound hq hk hw a i)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

/-- This bound uses only the interval estimates defining E. The diagonal
can be omitted without counting square roots modulo composite moduli. -/
theorem finite_accuracy (hq : 0 < q) (hk : 0 < k) (hw : (k:ℝ) ≤ X)
    (hi : admissible X I) (hj : admissible X J) (a : (ZMod q)ˣ) (D₀ : Bool) :
    |(q.totient:ℝ) * (pairs a (slice X I) (slice X J) D₀).card -
      ((slice X I).card:ℝ) * (slice X J).card| ≤
      ((k:ℝ)+1) * (q.totient * E q X X) + 25*X^2/k + 8*X*q.primeFactors.card := by
  have hx := (Nat.cast_pos.mpr hk).trans_le hw
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [hit_lower hq hx hi hj a,diagonal_bound hq hk hw a I J D₀]
  let : NeZero q := ⟨hq.ne'⟩
  have he := E_nonneg q X X
  have hh : ((pairs a (slice X I) (slice X J) D₀).card:ℝ) ≤
      (hits a (slice X I) (slice X J)).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q.totient),
    hit_upper hq hx hi hj a,show 0 ≤ (k:ℝ)*(q.totient * E q X X) by positivity,
    show 0 ≤ 25*X^2/k by positivity,show 0 ≤ 8*X*q.primeFactors.card by positivity]

end Products

end
end
end Residues
