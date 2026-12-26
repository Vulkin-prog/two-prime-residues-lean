module

public import PrimeResidues.RelativePrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative accuracy for arbitrary intervals of sufficient prime mass -/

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

def correct (A : ℝ) (q : ℕ) (S T : Finset ℕ) :=
  ∀ (a : (ZMod q)ˣ) (D₀ : Bool),
    |((pairs a S T D₀).card:ℝ) - ((S.card:ℝ) * T.card / q.totient)| ≤
      ((S.card:ℝ) * T.card / q.totient) / (log q)^A

theorem relative_budget (ha : 0 < A) (hl : 1 ≤ L) (hx : 0 < X)
    (hu : 0 < U) (hu' : U ≤ 2*L) (hb : 94*(2:ℝ)^A ≤ L)
    (hs : X/L^2 ≤ y) (ht : X/L^2 ≤ z) :
    94*(X^2/L^(A+5)) ≤ (y*z) / U^A := by
  have hp := zero_lt_one.trans_le hl
  have hy := (by positivity : 0 < X/L^2).trans_le hs
  have hw := Real.rpow_le_rpow hu.le hu' ha.le
  rw [Real.mul_rpow (by norm_num) hp.le] at hw
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 94*(X^2/L^(A+5)))).trans ?_
  refine le_trans ?_ (mul_le_mul hs ht (by positivity) hy.le)
  rw [Real.rpow_add hp,show L^(5:ℝ) = L^(5:ℕ) by norm_cast]
  field_simp
  exact hb

theorem relative_error (ha : 0 < A) (hq : 2 ≤ Q) (hl : 1 ≤ log Q)
    (hb : 94*(2:ℝ)^A ≤ log Q) (hw : (log Q)^(A+5+1) ≤ X) (hn : q ∈ dyad Q)
    (he : E q X X ≤ X^2/(Q*(log Q)^(2*(A+5)))) (hi : admissible X I)
    (hj : admissible X J) (hs : X/(log Q)^2 ≤ ((slice X I).card:ℝ))
    (ht : X/(log Q)^2 ≤ ((slice X J).card:ℝ)) :
    correct A q (slice X I) (slice X J) := by
  have hp : 0 < Q := by linarith
  have hx := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) (A+5+1)).trans_le hw
  obtain ⟨hl',hu⟩ := (mem_dyad hp.le).mp hn
  have hg := log_pos (show (1:ℝ) < q by linarith)
  have hc := log_le_log (hp.trans hl') (hu.trans (show 2*Q ≤ Q^2 by nlinarith))
  rw [log_pow] at hc
  norm_num at hc
  have hφ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (dyad_pos hn))
  intro a D₀
  apply le_of_mul_le_mul_left _ hφ
  rw [← abs_of_pos hφ,← abs_mul,abs_of_pos hφ,mul_sub,mul_div_cancel₀ _ hφ.ne',
    ← mul_div_assoc,mul_div_cancel₀ _ hφ.ne']
  exact (precision hq hl (by linarith : 0 < A+5) hw hn he hi hj a D₀).trans
    (relative_budget ha hl hx hg hc hb hs ht)

end Products

end
end
end Residues
