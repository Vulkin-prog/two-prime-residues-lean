module

public import PrimeResidues.TriangularCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reversing the active frequencies and their neighbouring labels -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

def flipIndex (a : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val < min n a then min n a - (i.val+1) else i.val,by split <;> omega⟩

theorem flip_involutive (a : ℕ) : Function.Involutive (flipIndex (n:=n) a) := by
  intro i
  ext
  simp only [flipIndex]
  split_ifs <;> omega

def reorder (S : Finset ℕ) (n m : ℕ) : Equiv.Perm (Fin n → ↥S) where
  toFun t := t ∘ flipIndex (m+2)
  invFun t := t ∘ flipIndex (m+2)
  left_inv t := by funext i; simp only [Function.comp_apply,flip_involutive (m+2) i]
  right_inv t := by funext i; simp only [Function.comp_apply,flip_involutive (m+2) i]

theorem reverse_mem {z : Fin d → ℤ} {c : Fin d → ZMod q} {y : ZMod q}
    (hh : 0 ≤ H) (hz : z ∈ fiber H c y) : z ∘ Fin.rev ∈ fiber H (c ∘ Fin.rev) y := by
  obtain ⟨h0,h1⟩ := (mem_fiber hh).mp hz
  exact (mem_fiber hh).mpr ⟨fun i ↦ h0 _,(Equiv.sum_comp Fin.revPerm
    (fun i ↦ (z i : ZMod q)*c i)).trans h1⟩

theorem reverse_peak [NeZero q] (hh : 0 ≤ H) (c : Fin d → ZMod q) :
    peak H c = peak H (c ∘ Fin.rev) := by
  unfold peak
  apply congrArg (Finset.sup univ)
  funext y
  refine card_bij (fun z _ ↦ z ∘ Fin.rev) (fun _ hz ↦ reverse_mem hh hz) ?_ ?_
  · intro a _ b _ he
    funext i
    simpa using congrFun he i.rev
  · intro z hz
    refine ⟨z ∘ Fin.rev,?_,?_⟩
    · simpa [Function.comp_def] using reverse_mem hh hz
    · funext i; simp

def path (hm : m+2 ≤ n) (b : ↥S → ZMod q) (t : Fin n → ↥S) (i : Fin m) :=
  ((b (t ⟨i.val+1,by omega⟩)) * (t ⟨i.val,by omega⟩).val)⁻¹ *
    ((t ⟨i.val+2,by omega⟩).val:ZMod q)⁻¹

def behind (hm : m+2 ≤ n) (b : ↥S → ZMod q) (t : Fin n → ↥S) (i : Fin m) :=
  ((b (t ⟨i.val+1,by omega⟩)) * (t ⟨i.val+2,by omega⟩).val)⁻¹

theorem reverse_path (hm : m+2 ≤ n) (b : ↥S → ZMod q) (t : Fin n → ↥S) :
    path hm b (reorder S n m t) ∘ Fin.rev =
      weights (by omega : m ≤ n) (behind hm b) t := by
  funext i
  have he (k : ℕ) (hk : k ≤ 2) :
      flipIndex (m+2) (⟨i.rev.val+k,by rw [Fin.val_rev];omega⟩ : Fin n) =
        ⟨i.val+(2-k),by omega⟩ := by
    ext; simp only [flipIndex,Fin.val_rev];split <;> omega
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  simp only [Function.comp_apply,path,reorder,Equiv.coe_fn_mk,weights,behind]
  rw [h1,h2]
  simp only [Nat.add_zero] at h0
  rw [h0]
  rfl


variable {b : ↥S → ZMod q}

theorem behind_future (hm : m+2 ≤ n) (hl : Labels S R q) (hb : ∀ t, IsUnit (b t)) :
    Future (behind hm b) where
  unit t i := by
    unfold behind
    exact IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _
      ((hb _).mul (hl _ (t ⟨i.val+2,by omega⟩).property).2.2.2))
  later t t' i h := by
    unfold behind
    rw [h ⟨i.val+1,by omega⟩ (by simp),h ⟨i.val+2,by omega⟩ (by simp)]

theorem path_strong [NeZero q] (hm : m+2 ≤ n)
    (hs : Scale R H m q) (hl : Labels S R q) (hb : ∀ t, IsUnit (b t))
    (T : Finset (Fin n → ↥S)) :
    (∑ t ∈ T, (peak H (path hm b t):ℝ)) / R^n ≤
      2^(n-m) * (6+9*(m:ℝ))^m * (H/R)^m := by
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ ↦ Nat.cast_nonneg _))
    (pow_nonneg hs.rpos.le _)) ?_
  rw [←Equiv.sum_comp (reorder S n m) (fun t ↦ (peak H (path hm b t):ℝ))]
  have he (t : Fin n → ↥S) :
      peak H (path hm b (reorder S n m t)) =
      peak H (weights (by omega : m ≤ n) (behind hm b) t) := by
    rw [reverse_peak hs.hpos.le,reverse_path]
  simp_rw [he]
  exact normalized hs hl (behind_future hm hl hb) (by omega) _

end Frequencies

end
end
end Residues
