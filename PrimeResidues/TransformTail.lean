module

public import PrimeResidues.Representatives
public import PrimeResidues.TransformDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the discarded frequencies independently of the size of q -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Frequencies

theorem inv_tail (D : ℕ) : ∑ i ∈ range D, 1/((i:ℝ)+1)^2 ≤ 2 := by
  let f (i : ℕ) := 2/((i:ℝ)+1)
  have he (i : ℕ) : 1/((i:ℝ)+1)^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  refine (sum_le_sum (fun i _ ↦ he i)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f;positivity)).trans_eq (by simp [f])

theorem one_sign [NeZero D] (hf : F ⊆ reps D) (hn : ∀ h ∈ F, h ≠ 0)
    (hi : Set.InjOn Int.natAbs ↑F) :
    ∑ h ∈ F, 1/|(h:ℝ)|^2 ≤ 2 := by
  refine le_trans ?_ (inv_tail D)
  refine sum_le_sum_of_injOn (fun h : ℤ ↦ h.natAbs-1) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
  · intro a ha b hb he
    have := hn a ha
    have := hn b hb
    dsimp at he
    exact hi ha hb (by omega)
  · intro n hn'
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hn'
    obtain ⟨z,_,he⟩ := mem_image.mp (hf hh)
    have ht := ZMod.natAbs_valMinAbs_le z
    have := hn h hh
    exact mem_range.mpr (by omega)
  · intro h hh
    have : 1 ≤ h.natAbs := by have := hn h hh;omega
    rw [Nat.cast_sub this,Nat.cast_one,sub_add_cancel,Nat.cast_natAbs,Int.cast_abs]

theorem square_sum [NeZero D] (hf : F ⊆ reps D) (hn : ∀ h ∈ F, h ≠ 0) :
    ∑ h ∈ F, 1/|(h:ℝ)|^2 ≤ 4 := by
  rw [←sum_filter_add_sum_filter_not F (fun h ↦ 0 ≤ h)]
  have he (T : Finset ℤ) (ht : T ⊆ F) :=
    one_sign (ht.trans hf) (fun h hh ↦ hn _ (ht hh))
  refine le_trans (add_le_add (he _ (filter_subset _ _) ?_)
    (he _ (filter_subset _ _) ?_)) (by norm_num)
  all_goals
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega

def discarded (D : ℕ) [NeZero D] (H : ℝ) := reps D \ interval H

theorem tail_sum (k : ℕ) (a : ℤ) [NeZero q] [NeZero d] [NeZero (q*d)]
    (hl : 0 < L) (hs : 0 < S) (hs' : (q:ℝ)*S ≤ L) (hH : 0 < H) :
    ∑ h ∈ discarded (q*d) H, ‖transform (k+2) L (q*d) a h‖ ≤
      (((k:ℝ)+7)*L * ((d:ℝ)/S/H)^k * ((d:ℝ)/S)^2) * 4 := by
  have he (h) (hh : h ∈ discarded (q*d) H) : H < |(h:ℝ)| :=
    lt_of_not_ge (fun ht ↦ (mem_sdiff.mp hh).2 ((mem_interval hH.le _).mpr ht))
  have hi := square_sum (F:=discarded (q*d) H) (D:=q*d) sdiff_subset
    (fun h hh ↦ by
      have := he h hh
      intro hx; rw [hx,Int.cast_zero,abs_zero] at this; linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun h hh ↦ tail_point k a hl (NeZero.pos _) (NeZero.pos _) hs hs'
    (small_rep (mem_sdiff.mp hh).1) hH (he h hh)


end Smooth

end
end
end Residues
