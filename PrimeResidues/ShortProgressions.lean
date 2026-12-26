module

public import PrimeResidues.FrequencyBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform multiplicity in translated arithmetic progressions -/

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

variable {q p : ℕ} {S : Finset ℕ} {C X : ℝ} {M N F : Finset ℤ}

def Width (F : Finset ℤ) (X : ℝ) :=
  ∀ x ∈ F, ∀ y ∈ F, |(x:ℝ)-y| ≤ X

def progression (F : Finset ℤ) (a : ZMod q) :=
  F.filter (fun z : ℤ ↦ (z : ZMod q) = a)

theorem Width.subset (hf : Width F X) (hm : M ⊆ F) : Width M X :=
  fun _ h _ h' ↦ hf _ (hm h) _ (hm h')

theorem spaced (hf : Width F X) (hr : 0 < R) (hx : R ≤ X) (hq : R ≤ q)
    (hd : ∀ x ∈ F, ∀ y ∈ F, (q:ℤ) ∣ x-y) :
    (F.card:ℝ) ≤ 3*X/R := by
  rcases F.eq_empty_or_nonempty with h | ⟨o,ho⟩
  · have := hr.trans_le hx
    rw [h,card_empty,Nat.cast_zero]; positivity
  let f (z : ℤ) := z-o
  rw [←card_image_of_injective F (show Function.Injective f from fun _ _ h ↦ sub_left_inj.mp h)]
  refine class_count hr hx hq _ ?_ ?_
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    simpa [f] using hf x hx o ho
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    simpa [f] using hd x hx y hy

theorem same {a : ZMod q} {x y : ℤ} (hx : x ∈ progression F a) (hy : y ∈ progression F a) :
    (q:ℤ) ∣ x-y :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub y x q).mp
    ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)

theorem progression_count [NeZero q] (hr : 1 ≤ R) (hc : 1 ≤ C)
    (hf : Width F (C*q*R)) (a : ZMod q) :
    ((progression F a).card:ℝ) ≤ 3*C*R := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (q:ℝ) ≤ C*q*R :=
    (le_mul_of_one_le_left hq.le hc).trans
      (le_mul_of_one_le_right (by have := zero_lt_one.trans_le hc; positivity) hr)
  exact (spaced (F:=progression F a) (q:=q) (hf.subset (filter_subset _ _)) hq he le_rfl
    (fun _ hx _ hy ↦ same hx hy)).trans_eq (by field_simp)


theorem match_same (u : (ZMod p)ˣ) (z : ℤ) {x y : ℤ}
    (hx : (z:ZMod p)*x = u) (hy : (z:ZMod p)*y = u) : (p:ℤ) ∣ x-y := by
  have hz : IsUnit (z:ZMod p) := IsUnit.of_mul_eq_one ((x:ZMod p)*↑u⁻¹) (by
    rw [←mul_assoc,hx,Units.mul_inv])
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hz.mul_left_cancel (hy.trans hx.symm))

theorem match_count [NeZero q] (hr : 1 ≤ R) (hc : 1 ≤ C) (hf : Width F (C*q*R))
    (a : ZMod q) (u : (ZMod p)ˣ) (hp : R ≤ p) (hu : IsUnit (p:ZMod q)) (z : ℤ) :
    (((progression F a).filter (fun x : ℤ ↦ (z:ZMod p)*x = u)).card:ℝ) ≤ 3*C := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (q:ℝ)*R ≤ C*q*R := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hq.le hc) (by linarith)
  have hi : (q:ℝ)*R ≤ ((q*p:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hp hq.le
  have hr' := zero_lt_one.trans_le hr
  refine (spaced (hf.subset ((filter_subset _ _).trans (filter_subset _ _)))
    (by positivity) he hi ?_).trans_eq (by field_simp)
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact Int.natCast_dvd.mpr (((ZMod.isUnit_iff_coprime p q).mp hu).symm.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp (same hx hy)) (Int.natCast_dvd.mp (match_same u z hx' hy')))

def kernel (u : (ZMod p)ˣ) (z x : ℤ) : ℝ :=
  (if (z:ZMod p)*x = u then 1 else 0) -
    (if (z:ZMod p)*x ≠ 0 then 1 / ((p:ℝ)-1) else 0)

theorem kernel_comm (u : (ZMod p)ˣ) (z x : ℤ) : kernel u z x = kernel u x z := by
  simp only [kernel,mul_comm (z : ZMod p)]

theorem kernel_le (u : (ZMod p)ˣ) (hp : p.Prime) (z x : ℤ) :
    |kernel u z x| ≤ (if (z:ZMod p)*x = u then 1 else 0) + 2/(p:ℝ) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hi : 0 < (p:ℝ)-1 := by linarith
  have he : 1/((p:ℝ)-1) ≤ 2/(p:ℝ) := by field_simp; linarith
  unfold kernel
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  · split
    · rw [abs_of_nonneg (by positivity)]; exact he
    · rw [abs_zero]; positivity

theorem kernel_row [NeZero q] (hr : 1 ≤ R) (hc : 1 ≤ C) (hf : Width F (C*q*R))
    (a : ZMod q) (u : (ZMod p)ˣ) (hp : R ≤ p) (hu : IsUnit (p:ZMod q))
    (hprime : p.Prime) (z : ℤ) :
    ∑ x ∈ progression F a, |kernel u z x| ≤ 9*C := by
  have hr' := zero_lt_one.trans_le hr
  have hc' := zero_lt_one.trans_le hc
  refine (sum_le_sum (fun x _ ↦ kernel_le u hprime z x)).trans ?_
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul]
  have hi := mul_le_mul (progression_count hr hc hf a)
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hr' hp)
    (by positivity) (by positivity)
  have he : 3*C*R*(2/R) = 6*C := by field_simp;ring
  rw [he] at hi
  linarith [match_count hr hc hf a u hp hu z]

end Repeats

end
end
end Residues
