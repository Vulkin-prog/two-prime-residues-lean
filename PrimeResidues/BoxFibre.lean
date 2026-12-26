module

public import PrimeResidues.DistinctPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Split any specified subset of the eight frequency coordinates -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable (e : Fin m ⊕ Fin n ≃ Pos) (c : Pos → ZMod d)

def cube (n : ℕ) (H : ℝ) := Fintype.piFinset fun _ : Fin n ↦ interval H

def subbox (c : Pos → ZMod d) (H : ℝ) :=
  (freqBox H).filter fun z ↦ linear c z = 0

def first (h : Octet) (i : Fin m) := h (e (Sum.inl i))

def last (h : Octet) (i : Fin n) := h (e (Sum.inr i))

def project (i : Fin m) := c (e (Sum.inl i))

theorem cube_size (n : ℕ) (hh : 1 ≤ H) : ((cube n H).card:ℝ) ≤ (3*H)^n := by
  rw [cube,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (retained_count hh) n

theorem linear_split (h : Octet) :
    linear c h =
    ∑ i, (first e h i : ZMod d)*project e c i +
    ∑ i, (last e h i : ZMod d)*c (e (Sum.inr i)) := by
  rw [linear,←Equiv.sum_comp e,Fintype.sum_sum_type]
  rfl

theorem last_in {h : Octet} (hh : h ∈ subbox c H) : last e h ∈ cube n H :=
  Fintype.mem_piFinset.mpr fun i ↦
    Fintype.mem_piFinset.mp (mem_filter.mp hh).1 (e (Sum.inr i))

theorem sub_count [NeZero d] (H : ℝ) (y : Fin n → ℤ) :
    ((subbox c H).filter (fun h ↦ last e h = y)).card ≤ peak H (project e c) := by
  refine le_trans ?_ (count_le _ _ (-∑ i, (y i:ZMod d)*c (e (Sum.inr i))))
  apply card_le_card_of_injOn (first e)
  · intro h hh
    obtain ⟨hu,hv⟩ := mem_filter.mp hh
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    rw [linear_split e,hv] at hb
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦
      Fintype.mem_piFinset.mp ha (e (Sum.inl i))),eq_neg_of_add_eq_zero_left hb⟩
  · intro h hh z hz he
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rcases i with i|i
    · exact congrFun he i
    · exact congrFun ((mem_filter.mp hh).2.trans (mem_filter.mp hz).2.symm) i

theorem weighted_fibre [NeZero d] (H : ℝ) (f : (Fin n → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ h ∈ subbox c H, f (last e h) ≤
      peak H (project e c) * ∑ y ∈ cube n H, f y := by
  rw [←sum_fiberwise_of_maps_to' (g:=last e) (t:=cube n H) (fun _ ↦ last_in e c) f,
    mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sub_count e c H y)) (hf y)

theorem subbox_card [NeZero d] (hh : 1 ≤ H) :
    ((subbox c H).card:ℝ) ≤ peak H (project e c) * (3*H)^n := by
  have he := weighted_fibre e c H (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (cube_size n hh) (Nat.cast_nonneg _))

end Conductors

end
end
end Residues
