module

public import PrimeResidues.RotateBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotate first, then sum maximum multiplicities over the actual injective lists -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def pathCost (m : ℕ) : ℝ := 2^(8-m)*(6+9*(m:ℝ))^m

theorem pathCost_pos (m : ℕ) : 0 < pathCost m := by unfold pathCost; positivity

variable (D₀ : Data q) (hl : Labels D₀.primes R q) (hd : d ∣ q)

include hl hd

theorem reduced_labels : Labels D₀.primes R d := by
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hl p hp
  exact ⟨h₁,h₂,h₃,(isUnit_iff_coprime _ _).mpr
    (((isUnit_iff_coprime _ _).mp h₄).of_dvd_right hd)⟩

theorem average_peak [NeZero d] (hm : m ≤ 6) (i : Pos) (hs : Scale R H m d) :
    (∑ t : Lists D₀, (peak H (segment D₀ hd hm i t.val):ℝ)) ≤
      pathCost m * (H/R)^m * R^8 := by
  let e (t : Lists D₀) := shift (i+1) t.val
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext ((shift (i+1)).injective h)
  let f (z : ListOf D₀) := (peak H (path (by omega : m+2 ≤ 8) (reducedB D₀ hd) z):ℝ)
  have heq : (∑ t : Lists D₀, (peak H (segment D₀ hd hm i t.val):ℝ)) =
      ∑ z ∈ univ.image e, f z := (sum_image (s:=univ) (f:=f) he.injOn).symm
  rw [heq]
  apply (div_le_iff₀ (pow_pos hs.rpos 8)).mp
  have hu (t : D₀.Label) : IsUnit (reducedB D₀ hd t) :=
    (D₀.b t).isUnit.map (castHom hd (ZMod d))
  exact path_strong (by omega : m+2 ≤ 8) hs (reduced_labels D₀ hl hd) hu _

theorem countA [NeZero d] (hm : m ≤ 6) (hs : Scale R H m d) :
    (∑ t : Lists D₀, ((aSet (walkOf D₀ hl t) H d).card:ℝ)) ≤
      pathCost m * (3*H)^8 / R^m * R^8 := by
  have hr := hs.rpos
  have hh := hs.hpos
  refine (sum_le_sum (fun t _ ↦ internal D₀ hl hd hm 0 t
    (hs.one.le.trans hs.low))).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (average_peak D₀ hl hd hm 0 hs)
    (by positivity)).trans ?_
  have hw := pathCost_pos m
  rw [div_pow]
  have hu : H^m * (3*H)^(8-m) ≤ (3*H)^8 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le
      (show H ≤ 3*H by linarith) m) (by positivity)).trans_eq ?_
    rw [←pow_add,Nat.add_sub_of_le (by omega : m ≤ 8)]
  field_simp
  exact hu.trans_eq (mul_pow ..)

end Conductors

end
end
end Residues
