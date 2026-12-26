module

public import PrimeResidues.DiagonalTiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic cost of removing equal factors -/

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

theorem price_first (hq : 0 < Q) (hl : 1 ≤ L) (hb : 0 < B) (hw : (k:ℝ) ≤ L^B)
    (ht : (q.totient:ℝ) ≤ 2*Q) (he : E q X X ≤ X^2/(Q*L^(2*B))) :
    ((k:ℝ)+1)*(q.totient * E q X X) ≤ 4 * (X^2/L^B) := by
  have hp := zero_lt_one.trans_le hl
  have hk : (k:ℝ)+1 ≤ 2*L^B := by linarith [Real.one_le_rpow hl hb.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α:=ℝ) q.totient)) (by positivity : 0 ≤ (k:ℝ)+1)).trans ?_
  refine (mul_le_mul hk (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ X^2/(Q*L^(2*B)))) (by positivity) (by positivity)).trans_eq ?_
  rw [two_mul B,Real.rpow_add hp B B]
  field_simp
  ring

theorem price_second (hk : 0 < k) (hm : 0 < M) (hw : M ≤ 2*k) (X : ℝ) :
    25*X^2/k ≤ 50 * (X^2/M) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hm]
  linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg X)]

theorem price_third (hx : 0 < X) (hl : 1 ≤ L) (hw : L^(B+1) ≤ X)
    (h : (q.primeFactors.card:ℝ)+1 ≤ 5*L) :
    8*X*q.primeFactors.card ≤ 40 * (X^2/L^B) := by
  have hp := zero_lt_one.trans_le hl
  have hm := Real.rpow_pos_of_pos hp B
  rw [Real.rpow_add hp,Real.rpow_one] at hw
  rw [← mul_div_assoc,le_div_iff₀ hm]
  have ht := mul_le_mul_of_nonneg_right (show (q.primeFactors.card:ℝ) ≤ 5*L by
    linarith) hm.le
  linarith [mul_le_mul_of_nonneg_left ht hx.le,mul_le_mul_of_nonneg_left hw hx.le]

theorem precision (hq : 2 ≤ Q) (hl : 1 ≤ log Q) (hb : 0 < B)
    (hw : (log Q)^(B+1) ≤ X) (hn : q ∈ dyad Q)
    (he : E q X X ≤ X^2/(Q*(log Q)^(2*B))) (hi : admissible X I)
    (hj : admissible X J) (a : (ZMod q)ˣ) (D₀ : Bool) :
    |(q.totient:ℝ) * (pairs a (slice X I) (slice X J) D₀).card -
      ((slice X I).card:ℝ) * (slice X J).card| ≤ 94*(X^2/(log Q)^B) := by
  have hp : 0 < Q := by linarith
  have hg := zero_lt_one.trans_le hl
  have hw' := (Real.rpow_le_rpow_of_exponent_le hl
    (show B ≤ B+1 by linarith)).trans hw
  have hx := (Real.rpow_pos_of_pos hg B).trans_le hw'
  have hu := ((mem_dyad hp.le).mp hn).2
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le q)).trans hu
  obtain ⟨hk,hm,hk'⟩ := power_scale hl hb.le hw'
  have h₁ := price_first hp hl hb (Nat.floor_le (Real.rpow_nonneg hg.le B)) ht he
  have h₂ := price_second hk (Real.rpow_pos_of_pos hg B) hk' X
  have h₃ := price_third hx hl hw (Distribution.price_labels hl (dyad_pos hn)
    (hu.trans (by nlinarith)))
  refine (finite_accuracy (dyad_pos hn) hk hm hi hj a D₀).trans ?_
  linarith

end Products

end
end
end Residues
