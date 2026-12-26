module

public import PrimeResidues.ReducedBoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second frequency saves the full smaller of R and the working divisor -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

theorem one_fibre [NeZero d] {c : Fin 1 → ZMod d} (hc : IsUnit (c 0))
    (hr : 0 < R) (hh : R ≤ H) (y : ZMod d) :
    ((fiber H c y).card:ℝ) ≤ 3*H/min R d := by
  let f (z : Fin 1 → ℤ) := z 0
  have he : Function.Injective f := by
    intro z z' h
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  have hm (z : Fin 1 → ℤ) (hz : z ∈ fiber H c y) :
      |(f z:ℝ)| ≤ H ∧ (f z:ZMod d)*c 0 = y := by
    obtain ⟨hl,hu⟩ := (mem_fiber (hr.le.trans hh)).mp hz
    rw [Fin.sum_univ_one] at hu
    exact ⟨hl 0,hu⟩
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [←card_image_of_injective (fiber H c y) he]
  apply class_count (lt_min hr hd) ((min_le_left _ _).trans hh) (min_le_right _ _)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (hm i hi).1
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      (hc.mul_right_cancel ((hm j hj).2.trans (hm i hi).2.symm))

theorem one_peak [NeZero d] {c : Fin 1 → ZMod d} (hc : IsUnit (c 0))
    (hr : 0 < R) (hh : R ≤ H) :
    (peak H c:ℝ) ≤ 3*H/min R d := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have := hr.trans_le hh
  rw [←Nat.le_floor_iff (by positivity),peak,Finset.sup_le_iff]
  exact fun y _ ↦ Nat.le_floor (one_fibre hc hr hh y)

variable (W : Walk q) (hd : d ∣ q)

theorem countB [NeZero d] (hr : 1 ≤ R) (hh : R ≤ H) (hdiv : d ∣ q) :
    (bCount W H d:ℝ) ≤ (3*H)^8/min R d := by
  let e : Fin 1 ⊕ Fin 7 ≃ Pos := finSumFinEquiv
  have hp := zero_lt_one.trans_le hr
  have := hp.trans_le hh
  have hu : IsUnit (project e (smaller hdiv W.coeffB) 0) := unitB W hdiv _
  rw [bCount_eq W hdiv]
  refine (subbox_card e _ (hr.trans hh)).trans ?_
  exact (mul_le_mul_of_nonneg_right (one_peak hu hp hh) (by positivity)).trans_eq (by ring)

end Conductors

end
end
end Residues
