module

public import PrimeResidues.Linearized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the sum of absolute bilinear forms to the signed distinct-label trace -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

open Frequencies
variable {q : ℕ} {C : ℝ}

variable {D : Data q} {w : (ZMod q)ˣ}

variable {S Y : ℝ} {α β : ℤ → ℂ}
open scoped ComplexConjugate

variable {c : D.Label → ℂ}

theorem cauchy [NeZero q] (ha : Supported D α β) (hr : 0 < R) :
    (∑ t, ‖bilinear D α β t‖)^2 ≤ (∑ m ∈ D.M, ‖β m‖^2) *
      (R * ∑ w, form (D.crossed w R) (vector D (polar D α β) α w)) := by
  rw [←ha.linearize,←crossing_identity D _ _ hr]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem bilinear_sq [NeZero q] (h : Short D C R S) (ha : Supported D α β)
    (hy : 0 ≤ Y) (ht : traceMean D R ≤ Y^8) :
    (∑ t, ‖bilinear D α β t‖)^2 ≤ 18*C^2*((q:ℝ)*S*R)^2*(2*Y+blockCost C/R) := by
  have hc := zero_lt_one.trans_le h.base
  have hs := zero_lt_one.trans_le h.length
  have hr := zero_lt_one.trans_le h.scale
  have he : (∑ m ∈ D.M, ‖β m‖^2) ≤ 3*C*q*S := by
    refine le_trans ?_ h.count
    exact (sum_le_sum (fun m hm ↦ pow_le_one₀ (norm_nonneg _) (ha.right m hm) (n:=2))).trans_eq
      (by simp)
  have hf := crossed_mean h hy ht ha.vector_le
  have hg := mul_le_mul_of_nonneg_left hf hr.le
  refine (cauchy ha hr).trans ?_
  refine (mul_le_mul he hg ?_ (by positivity)).trans_eq (by ring)
  rw [←crossing_identity D _ _ hr]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

def cauchyCost (C : ℝ) := √(18*C^2*(2+blockCost C))

theorem reduction [NeZero q] (h : Short D C R S) (ha : Supported D α β)
    (hR : (16*(blockCost C)^4)^2 ≤ R) (hy : 0 ≤ Y) (hdiag : 1/R ≤ Y^2)
    (ht : 2*|distinctMean D R| + errorC (blockCost C)/√R ≤ Y^16) :
    ∑ t, ‖bilinear D α β t‖ ≤ cauchyCost C * q * S * R * Y := by
  have hc := zero_lt_one.trans_le h.base
  have hs := zero_lt_one.trans_le h.length
  have hr := zero_lt_one.trans_le h.scale
  have hk : 0 ≤ blockCost C := by unfold blockCost; positivity
  have htrace : traceMean D R ≤ (Y^2)^8 := by
    rw [←pow_mul]
    exact (lemma_5_1 h.toBounded hR).trans ht
  have he : 2*Y^2+blockCost C/R ≤ (2+blockCost C)*Y^2 := by
    rw [add_mul,←mul_one_div (blockCost C)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiag hk)
  unfold cauchyCost
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  refine (bilinear_sq h ha (sq_nonneg _) htrace).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  simp only [mul_pow]
  rw [sq_sqrt (by positivity)]
  ring


end Repeats

end
end
end Residues
