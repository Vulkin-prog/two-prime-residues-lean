module

public import PrimeResidues.SquareError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A limiting bound at every even truncation order -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

open Strip

def budget (k : ℕ) (ρ γ : ℝ) := ρ/γ + tailRate k (log (γ/ρ))

def upper (k : ℕ) (ρ γ Q : ℝ) :=
  let m := mass (window (Q^ρ) (Q^γ))
  (exp (-m) + tailRate k m) + (2:ℝ)^k * Q^(-(1-γ*k)) + (m/Q^ρ + Q^(-(1-γ)))

theorem upper_limit (hr : 0 < ρ) (hg : ρ ≤ γ) (hu : γ < 1) (hk : γ*k < 1) :
    Tendsto (upper k ρ γ) atTop (𝓝 (budget k ρ γ)) := by
  have hm := mass_limit hr hg
  have ht := (hm.neg.rexp.add ((hm.pow (k+1)).div_const ((k+1).factorial:ℝ))).add
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul ((2:ℝ)^k))
  have he := ht.add ((hm.div_atTop (tendsto_rpow_atTop hr)).add
    (tendsto_rpow_neg_atTop (sub_pos.mpr hu)))
  have hp := hr.trans_le hg
  rw [exp_neg,exp_log (by positivity),inv_div,mul_zero,add_zero,zero_add,add_zero] at he
  exact he

theorem upper_bound (hq : 1 < Q) (hg : 0 < γ) (ρ : ℝ) (hk : Even k) :
    ((badDyad (Q^ρ) (Q^γ) Q).card:ℝ) ≤ Q * upper k ρ γ Q := by
  have hp := zero_lt_one.trans hq
  have hw := Real.one_lt_rpow hq hg
  have he (a : ℝ) : Q^(-(1-a)) = Q^a/Q := by
    rw [neg_sub,Real.rpow_sub hp,Real.rpow_one]
  refine (finite_bad (Real.rpow_pos_of_pos hp ρ) hw.le hp hk).trans_eq ?_
  unfold upper
  dsimp only
  rw [he,he,Real.rpow_mul_natCast hp.le,mul_pow]
  field_simp

end Density

end
end
end Residues
