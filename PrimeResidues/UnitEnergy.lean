module

public import PrimeResidues.BandEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parseval on the short band sampled on inverse units -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Frequencies
variable {B : ℝ} {f : ZMod d → ℂ}

variable [NeZero q]

theorem restrict_units (f : ZMod q → ℝ) (hf : ∀ t, 0 ≤ f t) (b : (ZMod q)ˣ) :
    ∑ w : (ZMod q)ˣ, f (↑(b/w)) ≤ ∑ t : ZMod q, f t := by
  let e (w : (ZMod q)ˣ) := (↑(b/w):ZMod q)
  have he : Function.Injective e := fun _ _ h ↦
    div_right_injective (Units.val_injective h)
  refine le_trans (le_of_eq (sum_image (f:=f) (s:=univ) he.injOn).symm) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ ↦ hf x)

variable [NeZero d]

theorem band_energy (hc : d.Coprime q) (hh : 0 ≤ H) (hu : 2*H < q)
    (b : (ZMod q)ˣ) (a : ℤ) (k L : ℕ) (S : ℝ) (f : ZMod d → ℂ) :
    ∑ w : (ZMod q)ˣ, ‖band k L S H a (↑(b/w):ZMod q) f‖^2 ≤
      (q:ℝ) * ∑ h ∈ interval H, ‖beta k L q S a f h‖^2 := by
  let c (h : ℤ) := (h:ZMod q) * (d:ZMod q)⁻¹
  have he : Set.InjOn c ↑(interval H) := by
    intro x hx y hy he
    have hu' := (isUnit_iff_coprime _ _).mpr hc
    have he' : (x:ZMod q) = (y:ZMod q) := by
      simpa only [c,mul_assoc,inv_mul_of_unit _ hu',mul_one] using
        congrArg (· * (d:ZMod q)) he
    exact close_int he' (by linarith [(mem_interval hh _).mp hx,(mem_interval hh _).mp hy])
  refine (restrict_units (fun z ↦ ‖band k L S H a z f‖^2) (fun _ ↦ sq_nonneg _) b).trans_eq ?_
  rw [←finite_energy _ _ _ he]
  refine sum_congr rfl fun z _ ↦ ?_
  have eq (h : ℤ) : carry d h z = stdAddChar (z*c h) := by
    unfold c
    rw [carry, ←mul_assoc,mul_comm z]
  simp only [band,eq,series]

theorem mean_band (U : Sizes k L q R S V H ξ) [NeZero (q*d)]
    (hw : width (k+2) < R) (hd : R^2 ≤ d) (hc : d.Coprime q)
    (b : (ZMod q)ˣ) (a : ℤ) (hf : ∀ v, ‖hat f v‖ ≤ 16 * √(d:ℝ)) :
    ∑ w : (ZMod q)ˣ, ‖band k L S H a (↑(b/w):ZMod q) f‖^2 ≤
      (q:ℝ) * (256*width (k+2)/S) :=
  (band_energy hc U.hp.le U.short b a k L S f).trans
    (mul_le_mul_of_nonneg_left (U.beta_energy hw hd a hf) (Nat.cast_nonneg _))

end Smooth

end
end
end Residues
