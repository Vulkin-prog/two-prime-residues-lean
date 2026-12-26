module

public import PrimeResidues.Enlargement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removal of the auxiliary windows from the estimate at large scales -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable {D₀ : Data q} {α β : ℤ → ℂ} {η : ℝ} {M N : Finset ℤ}

structure Problem (D₀ : Data q) (α β : ℤ → ℂ) (R S : ℝ) : Prop where
  primes : Labels D₀.primes R q
  nSize : Width D₀.N (4*q*S)
  mSize : Width D₀.M (4*q*S)
  left : ∀ n ∈ D₀.N, ‖α n‖ ≤ 1
  right : ∀ m ∈ D₀.M, ‖β m‖ ≤ 1

theorem full_bound [NeZero q] (U : Fitted k L q R S V H ξ)
    (hT : 8*(2*span k+3) ≤ R^(2/3:ℝ)) (hR : threshold 6 < R)
    (hr : (16*(blockCost (width (k+2)))^4)^2 ≤ R)
    (P : Selection q R V ξ C T) (ha : 38*ξ ≤ 16*η)
    (h : Problem D₀ α β R S) :
    ∑ t, ‖bilinear D₀ α β t‖ ≤ largeFactor k C ξ * q * S^2 * saving R V η := by
  have he : 1 ≤ (q:ℝ)*S := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast U.qp) U.sone
  obtain ⟨a,h₁,h₂⟩ := place h.nSize he U.below k
  obtain ⟨b,h₃,h₄⟩ := place h.mSize he U.below k
  have hv : Placed (enlarge D₀ k L a b) k L a b := ⟨rfl,rfl,rfl,rfl⟩
  refine le_trans (le_of_eq ?_) (placed_bound (D₀:=enlarge D₀ k L a b) U hT hR hr P ha h.primes hv
    (supported_mask h₂ h₄ h.left h.right))
  exact sum_congr rfl fun t _ ↦ congrArg norm (mask_bilinear h₁ h₃ α β t).symm

theorem steps (hr : 1 ≤ R) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ)) :
    1 ≤ R/V ∧ R/V ≤ R := by
  have ht := hu.trans (rpow_le_self_of_one_le hr (by norm_num))
  exact ⟨(one_le_div (zero_lt_one.trans_le hv)).mpr ht,
    div_le_self (zero_le_one.trans hr) hv⟩

theorem make_fitted (hr : 10 ≤ R) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ))
    (hq : required R V ≤ q) (hx : 0 < ξ) (ht : ξ ≤ 1/1000) (hk : 64 ≤ ξ*k)
    (hw : width (k+2) < R) (hc : 16*tailCost k ≤ R) :
    Fitted k ⌈(q:ℝ)*(R/V)⌉₊ q R (R/V) V (R^(1+ξ)*V) ξ := by
  have hp : 0 < (q:ℝ) := (required_pos (by linarith) hv).trans_le hq
  have hp' : 0 < q := by exact_mod_cast hp
  have he : 1 ≤ (q:ℝ)*(R/V) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hp') (steps (by linarith) hv hu).1
  exact ⟨⟨hr,hx,ht,hk,hv,hu,rfl,rfl,(required_three (by linarith) hv).trans hq,Nat.le_ceil _,by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans he)]⟩,hw,hc⟩

end Conductors

end
end
end Residues
