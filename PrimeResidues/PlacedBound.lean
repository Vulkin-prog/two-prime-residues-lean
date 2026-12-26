module

public import PrimeResidues.SixteenthRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact power saving for every placement of the two convolution windows -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable {D₀ : Data q} {α β : ℤ → ℂ} {η : ℝ}

def largeFactor (k : ℕ) (C ξ : ℝ) :=
  cauchyCost (width (k+2)) * traceFactor k C ξ

theorem largeFactor_pos (hc : 1 ≤ C) (ht : 0 < ξ) (k : ℕ) :
    0 < largeFactor k C ξ := by
  have hh : 0 < width (k+2) := by linarith [width_one (k+2)]
  have he := zero_lt_one.trans_le (factor_one hc ht k)
  unfold largeFactor cauchyCost blockCost
  positivity

theorem short_placed (U : Fitted k L q R S V H ξ) (hl : Labels D₀.primes R q)
    (h : Placed D₀ k L a b) : Short D₀ (width (k+2)) R S := by
  have hw : 0 < width (k+2) := by linarith [width_one (k+2)]
  have he (z : ℤ) : Width (cover (k+2) L z) (width (k+2)*q*R) := by
    exact fun x hx y hy ↦ (U.toSizes.width_bound z x hx y hy).trans
      (mul_le_mul_of_nonneg_left U.smax (by positivity))
  exact ⟨⟨U.one,width_one _,hl,h.cols.symm ▸ he a,h.mids.symm ▸ he b,
    fun x _ ↦ by rw [h.first]; exact (cutoff_le ..).trans (width_one _),
    fun y _ ↦ by rw [h.second]; exact (cutoff_le ..).trans (width_one _)⟩,
    U.sone,h.cols.symm ▸ U.toSizes.width_bound a,h.mids.symm ▸ U.toSizes.width_bound b⟩

theorem placed_bound [NeZero q] (U : Fitted k L q R S V H ξ)
    (hT : 8*(2*span k+3) ≤ R^(2/3:ℝ)) (hR : threshold 6 < R)
    (hr : (16*(blockCost (width (k+2)))^4)^2 ≤ R)
    (P : Selection q R V ξ C T) (ha : 38*ξ ≤ 16*η)
    (hl : Labels D₀.primes R q) (h : Placed D₀ k L a b) (hs : Supported D₀ α β) :
    ∑ t, ‖bilinear D₀ α β t‖ ≤ largeFactor k C ξ * q * S^2 * saving R V η := by
  have hh := zero_lt_one.trans_le (factor_one P.cost U.small k)
  have he := root_pos U.pos U.vp η
  refine (reduction (short_placed U hl h) hs hr (mul_pos hh he).le
    (diagonal U P.cost ha) ?_).trans_eq ?_
  · refine le_trans ?_ (sixteen U P.cost ha)
    exact add_le_add (mul_le_mul_of_nonneg_left (estimate D₀ hl U hT hR P h)
      (by norm_num)) le_rfl
  · rw [U.step,rootRate,largeFactor]
    have hv := U.vp
    field_simp

end Conductors

end
end
end Residues
