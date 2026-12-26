module

public import PrimeResidues.FrequencyBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixing a new coordinate, then subtracting two solutions -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {c : Fin d → ZMod q} {y v : ZMod q} {z z' : Fin (d+1) → ℤ}

def extend (p : ℕ) (v : ZMod q) (c : Fin d → ZMod q) :=
  Fin.cons (α:=fun _ ↦ ZMod q) (v*(p:ZMod q)⁻¹) c

theorem mem_extension (hh : 0 ≤ H) :
    z ∈ fiber H (extend p v c) y ↔
      (∀ i, |(z i:ℝ)| ≤ H) ∧ (z 0:ZMod q) * (v*(p:ZMod q)⁻¹) +
      (∑ i : Fin d, (z i.succ:ZMod q) * c i) = y := by
  rw [mem_fiber hh,Fin.sum_univ_succ]
  simp only [extend,Fin.cons_zero,Fin.cons_succ]

def first (p : ℕ) (H : ℝ) (v : ZMod q) (c : Fin d → ZMod q) (y : ZMod q) :=
  (fiber H (extend p v c) y).image (fun z ↦ z 0)

theorem tail_inj {F : Finset (Fin (d+1) → ℤ)} {a : ℤ} :
    Set.InjOn (fun z : Fin (d+1) → ℤ ↦ z ∘ Fin.succ)
      ↑(F.filter (fun z ↦ z 0 = a)) := by
  intro u hu v hv he
  funext i
  cases i using Fin.cases with
  | zero => exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  | succ i => exact congrFun he i

theorem fiber_step [NeZero q] (hh : 0 ≤ H) (p : ℕ) (v y : ZMod q) (c : Fin d → ZMod q) :
    (fiber H (extend p v c) y).card ≤ peak H c * (first p H v c y).card := by
  refine card_le_mul_card_image_of_maps_to (f:=fun z : Fin (d+1) → ℤ ↦ z 0)
    (fun z hz ↦ mem_image_of_mem _ hz) _ ?_
  intro a _
  refine le_trans (card_le_card_of_injOn _ ?_ tail_inj)
    (count_le H c (y - (a:ZMod q)*(v*(p:ZMod q)⁻¹)))
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨h0,h1⟩ := (mem_extension hh).mp hz
  rw [he] at h1
  exact (mem_fiber hh).mpr ⟨fun i ↦ h0 i.succ,eq_sub_of_add_eq' h1⟩

theorem diff_eq (hh : 0 ≤ H) (hp : IsUnit (p:ZMod q)) (hv : IsUnit v)
    (hz : z ∈ fiber H (extend p v c) y) (hz' : z' ∈ fiber H (extend p v c) y) :
    ((z 0 - z' 0:ℤ):ZMod q) = (p:ZMod q) *
      ∑ i : Fin d, ((z' i.succ - z i.succ:ℤ):ZMod q) * (c i * v⁻¹) := by
  have he := ((mem_extension hh).mp hz).2.trans ((mem_extension hh).mp hz').2.symm
  have hf : (∑ i : Fin d, ((z' i.succ - z i.succ:ℤ):ZMod q) * (c i * v⁻¹)) =
      (((z 0:ZMod q) - z' 0)*(v*(p:ZMod q)⁻¹)) * v⁻¹ := by
    have hr (i : Fin d) : ((z' i.succ - z i.succ:ℤ):ZMod q) * (c i * v⁻¹) =
        ((z' i.succ:ZMod q)*c i - (z i.succ:ZMod q)*c i) * v⁻¹ := by
      rw [Int.cast_sub,←mul_assoc,sub_mul]
    simp_rw [hr]
    rw [←sum_mul,sum_sub_distrib]
    apply congrArg (· * v⁻¹)
    linear_combination -he
  rw [hf,Int.cast_sub]
  symm
  calc
    _ = ((z 0:ZMod q)-z' 0)*(v*v⁻¹)*((p:ZMod q)*(p:ZMod q)⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ hp,ZMod.mul_inv_of_unit _ hv,mul_one,mul_one]


theorem difference {a b : ℤ} (ha : |(a:ℝ)| ≤ H) (hb : |(b:ℝ)| ≤ H) :
    |((a-b:ℤ):ℝ)| ≤ 2*H := by
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (by linarith)

theorem first_rare (hs : Scale R H (d+1) q) (hl : Labels S R q)
    (hv : IsUnit v) (c : Fin d → ZMod q) :
    ∃ T ⊆ S, T.card ≤ 3*(d+1) ∧ ∀ p ∈ S, p ∉ T → ∀ y, ∀ a ∈ first p H v c y,
      ∀ b ∈ first p H v c y, (p:ℤ) ∣ a-b := by
  let u (i : Fin d) := c i * v⁻¹
  obtain ⟨T,ht,hc,h⟩ := sparse hs hl u
  refine ⟨T,ht,hc,?_⟩
  intro p hp hx y a ha b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hb
  have hn := ((mem_extension hs.hpos.le).mp hz).1
  have hn' := ((mem_extension hs.hpos.le).mp hz').1
  exact h ⟨p,z 0 - z' 0,fun i ↦ z' i.succ - z i.succ,hp,
    difference (hn 0) (hn' 0),fun i ↦ difference (hn' _) (hn _),
    diff_eq hs.hpos.le (hl _ hp).2.2.2 hv hz hz'⟩ hx

theorem first_bound (hh : 0 ≤ H) {a : ℤ} (ha : a ∈ first p H v c y) : |(a:ℝ)| ≤ H := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact ((mem_extension hh).mp hz).1 _

end Frequencies

end
end
end Residues
