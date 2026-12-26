module

public import PrimeResidues.FrequencyBox
public import PrimeResidues.Cutoff
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centred residue representatives and the retained frequency interval -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Frequencies

def reps (D : ℕ) [NeZero D] := (univ : Finset (ZMod D)).image ZMod.valMinAbs

theorem represented [NeZero D] {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ h ∈ reps D, f h = ∑ t : ZMod D, f t.valMinAbs := by
  apply sum_image
  intro t _ u _ h
  have he := congrArg (fun z : ℤ ↦ (z : ZMod D)) h
  simpa only [ZMod.coe_valMinAbs] using he

theorem small_rep [NeZero D] (hh : h ∈ reps D) : |(h:ℝ)| ≤ D/2 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hh
  have he : (t.valMinAbs.natAbs:ℝ)*2 ≤ D :=
    by exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (ZMod.natAbs_valMinAbs_le t)
  rw [Nat.cast_natAbs,Int.cast_abs] at he
  linarith

theorem close_int {a b : ℤ} (he : (a:ZMod D) = (b:ZMod D))
    (hd : |(a:ℝ)|+|(b:ℝ)| < D) : a = b := by
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have ht : |(b:ℝ)-a| < D := (abs_sub _ _).trans_lt ((add_comm _ _).trans_lt hd)
  exact (sub_eq_zero.mp (integer_lift h (by exact_mod_cast ht))).symm

theorem retained [NeZero D] (hh : 0 ≤ H) (hd : 2*H < D) :
    interval H ⊆ reps D := by
  intro h hm
  let a := (h:ZMod D)
  have he : a.valMinAbs ∈ reps D := mem_image_of_mem _ (mem_univ a)
  have ht := small_rep he
  have hi := (mem_interval hh _).mp hm
  have hf : a.valMinAbs = h := close_int (D:=D) (ZMod.coe_valMinAbs a) (by linarith)
  rwa [←hf]

theorem retained_count (hh : 1 ≤ H) : ((interval H).card:ℝ) ≤ 3*H := by
  have h0 := zero_lt_one.trans_le hh
  have he := class_count (t:=1) zero_lt_one hh (by norm_num) (interval H)
    (fun z hz ↦ (mem_interval h0.le _).mp hz) (fun _ _ _ _ ↦ by simp)
  rwa [div_one] at he


end Smooth

end
end
end Residues
