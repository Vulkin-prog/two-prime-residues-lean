module

public import PrimeResidues.CrossedMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The crossed progression parameter, including all nonunit inputs -/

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

def tripleTest (w b b' : (ZMod q)ˣ) (m x y : ZMod q) : Prop :=
  x = ↑(w/b) ∧ m = ↑(b*b'/w) ∧ y = ↑(w/b')

theorem match_units (m x : ZMod q) (b : (ZMod q)ˣ) (h : m*x = b) :
    IsUnit m ∧ IsUnit x := by
  refine ⟨IsUnit.of_mul_eq_one (x*↑b⁻¹) ?_,IsUnit.of_mul_eq_one (m*↑b⁻¹) ?_⟩
  · rw [←mul_assoc,h,Units.mul_inv]
  · rw [←mul_assoc,mul_comm x m,h,Units.mul_inv]

theorem unique_cross (m x y : ZMod q) (b b' : (ZMod q)ˣ)
    (h : m*x = b' ∧ m*y = b) : ∃! w, tripleTest w b b' m x y := by
  obtain ⟨⟨a,rfl⟩,⟨s,rfl⟩⟩ := match_units _ _ _ h.1
  obtain ⟨t,rfl⟩ := (match_units _ _ _ h.2).2
  have he : a*s = b' := Units.ext h.1
  have hf : a*t = b := Units.ext h.2
  obtain ⟨w,⟨hs,ha,ht⟩,hu⟩ := (crossing a s t b b').mp ⟨he,hf⟩
  refine ⟨w,⟨congrArg Units.val hs,congrArg Units.val ha,congrArg Units.val ht⟩,?_⟩
  intro u h
  exact hu u ⟨Units.ext h.1,Units.ext h.2.1,Units.ext h.2.2⟩

theorem tripleTest.matches {b b' : (ZMod q)ˣ} {m x y : ZMod q}
    (h : tripleTest w b b' m x y) : m*x = b' ∧ m*y = b := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  have he : b*b'/w * (w/b) = b' := by
    rw [div_mul_div_comm,div_eq_iff_eq_mul];ac_rfl
  have hf : b*b'/w * (w/b') = b := by
    rw [div_mul_div_comm,div_eq_iff_eq_mul];ac_rfl
  exact ⟨congrArg Units.val he,congrArg Units.val hf⟩

theorem cross_sum [NeZero q] (m x y : ZMod q) (b b' : (ZMod q)ˣ) (v : ℝ) :
    (∑ w, if tripleTest w b b' m x y then v else 0) =
      if m*x = b' ∧ m*y = b then v else 0 := by
  split
  · rename_i h
    obtain ⟨w,hw,hu⟩ := unique_cross _ _ _ _ _ h
    rw [sum_eq_single w,ite_eq_left hw]
    · exact fun a _ ha ↦ ite_eq_right (fun h ↦ ha (hu a h))
    · simp
  · rename_i h
    exact sum_eq_zero fun w _ ↦ ite_eq_right (fun hh ↦ h (tripleTest.matches hh))


theorem triple_sum (D : Data q) (w : (ZMod q)ˣ) (t t' : D.Label)
    (f : ℤ → ℤ → ℤ → ℝ) :
    (∑ x ∈ D.columns w t, ∑ y ∈ D.columns w t', ∑ m ∈ D.mids w t t', f x y m) =
      ∑ x ∈ D.N, ∑ y ∈ D.N, ∑ m ∈ D.M,
        if tripleTest w (D.b t) (D.b t') m x y then f x y m else 0 := by
  simp only [Data.columns,Data.mids,progression,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split
  · rename_i hx
    refine sum_congr rfl fun y _ ↦ ?_
    split
    · rename_i hy
      exact sum_congr rfl fun m _ ↦ by simp [tripleTest,hx,hy]
    · rename_i hy
      simp [tripleTest,hy]
  · rename_i hx
    simp [tripleTest,hx]

theorem cross_box [NeZero q] (D : Data q) (t t' : D.Label) (f : ℤ → ℤ → ℤ → ℝ) :
    (∑ w, ∑ x ∈ D.columns w t, ∑ y ∈ D.columns w t', ∑ m ∈ D.mids w t t', f x y m) =
      ∑ x ∈ D.N, ∑ y ∈ D.N, ∑ m ∈ D.M, if (m:ZMod q)*x = D.b t' ∧
        (m:ZMod q)*y = D.b t then f x y m else 0 := by
  simp_rw [triple_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ ↦ cross_sum ..

end Repeats

end
end
end Residues
