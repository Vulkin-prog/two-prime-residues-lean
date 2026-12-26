module

public import PrimeResidues.OrderedCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replacing the counts of coprime primes in the main term -/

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

theorem slice_bound (hx : 0 < X) (I : Set ℝ) :
    ((slice X I).card:ℝ) ≤ 4*X := by
  have he : slice X I ⊆ window 0 (4*X) := by
    intro p hp
    obtain ⟨hl,hr⟩ := (mem_primes (by positivity)).mp (mem_filter.mp hp).1
    exact (mem_window le_rfl (by positivity)).mpr ⟨hl,Nat.cast_pos.mpr hl.pos,hr⟩
  exact (Nat.cast_le.mpr (card_le_card he)).trans (window_upper le_rfl (by positivity))

theorem main_term (hq : 0 < q) (hx : 0 < X) (I J : Set ℝ) :
    ((slice X I).card:ℝ) * (slice X J).card ≤
    ((units q (slice X I)).card:ℝ) * (units q (slice X J)).card + 8*X*q.primeFactors.card := by
  have hi := mul_le_mul_of_nonneg_right (labels hq X I) (Nat.cast_nonneg
    (α:=ℝ) (slice X J).card)
  have hj := mul_le_mul_of_nonneg_left (labels hq X J) (Nat.cast_nonneg
    (α:=ℝ) (units q (slice X I)).card)
  have h := Nat.cast_nonneg (α:=ℝ) q.primeFactors.card
  linarith [mul_le_mul_of_nonneg_left (slice_bound hx J) h,
    mul_le_mul_of_nonneg_left ((unit_le q _).trans (slice_bound hx I)) h]

theorem hit_upper (hq : 0 < q) (hx : 0 < X) (hi : admissible X I)
    (hj : admissible X J) (a : (ZMod q)ˣ) :
    (q.totient:ℝ) * (hits a (slice X I) (slice X J)).card ≤
     ((slice X I).card:ℝ) * (slice X J).card + q.totient * E q X X := by
  have he := (abs_le.mp (ordered_error hq hx hi hj a)).2
  linarith [mul_le_mul (unit_le q (slice X I)) (unit_le q (slice X J))
    (by positivity) (by positivity)]

theorem hit_lower (hq : 0 < q) (hx : 0 < X) (hi : admissible X I)
    (hj : admissible X J) (a : (ZMod q)ˣ) :
    ((slice X I).card:ℝ) * (slice X J).card ≤
      (q.totient:ℝ) * (hits a (slice X I) (slice X J)).card +
      q.totient * E q X X + 8*X*q.primeFactors.card := by
  linarith [(abs_le.mp (ordered_error hq hx hi hj a)).1,main_term hq hx I J]

end Products

end
end
end Residues
