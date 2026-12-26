module

public import PrimeResidues.LocalToPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The support partition is independent of the prime label -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B U V M N L Q D H K ε η C W : ℝ} {I J : Set ℝ}

def sections (M H : ℝ) := range (⌊4*M/H⌋₊+1)
def sectionNo (H : ℝ) (p : ℕ) := ⌊(p:ℝ)/H⌋₊
def part (S : Finset ℕ) (H : ℝ) (i : ℕ) := S.filter (fun p => sectionNo H p = i)

theorem sections_count (hh : 0 < H) (hm : H ≤ M) :
    ((sections M H).card:ℝ) ≤ 5*M/H := by
  have hp := hh.trans_le hm
  rw [sections,card_range,Nat.cast_add,Nat.cast_one]
  refine (add_le_add (Nat.floor_le (by positivity : 0 ≤ 4*M/H)) le_rfl).trans ?_
  rw [add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ hh]
  linarith

theorem section_mem (hh : 0 < H) (hm : 0 < M) (hp : p ∈ slice M I) :
    sectionNo H p ∈ sections M H := by
  have he := ((mem_primes (by positivity)).mp (mem_filter.mp hp).1).2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right he hh.le)))

theorem part_loc (hh : 0 < H) {x : ℤ} (hx : x ∈ integerSet (part S H i)) :
    i * H ≤ (x:ℝ) ∧ (x:ℝ) < i * H + H := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨_,rfl⟩ := mem_filter.mp hp
  rw [Int.cast_natCast,sectionNo, ← le_div_iff₀ hh,← add_one_mul,← div_lt_iff₀ hh]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem part_width (hh : 0 < H) (hw : H ≤ W) (S : Finset ℕ) (i : ℕ) :
    Width (integerSet (part S H i)) W := by
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := part_loc hh hx
  obtain ⟨hy₁,hy₂⟩ := part_loc hh hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem first_partition (hh : 0 < H) (hm : 0 < M) (hn : 0 < N)
    (u : (ZMod t)ˣ) (v : (ZMod q)ˣ) (I J : Set ℝ) :
    firstPiece u v (slice M I) (slice N J) =
      ∑ i ∈ sections M H, ∑ j ∈ sections N H,
        firstPiece u v (part (slice M I) H i) (part (slice N J) H j) := by
  simp only [firstPiece, sum_product]
  have hs : ∀ p ∈ slice M I, sectionNo H p ∈ sections M H := fun _ h => section_mem hh hm h
  have ht : ∀ p ∈ slice N J, sectionNo H p ∈ sections N H := fun _ h => section_mem hh hn h
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=sections N H)]
  exact sum_congr rfl fun m _ => (sum_fiberwise_of_maps_to ht
    (fun n => oscillation u v (m,n))).symm


theorem partition_price (hh : 0 < H) (hm : H ≤ M) (hn : H ≤ N)
    (a : Classes) (q : ℕ) (F : Finset ℕ) (I J : Set ℝ)
    (hk : 0 ≤ K) (h : ∀ i j, firstSum a q F
      (part (slice M I) H i) (part (slice N J) H j) ≤ K) :
    firstSum a q F (slice M I) (slice N J) ≤
      (5*M/H)*(5*N/H)*K := by
  calc
    _ ≤ ∑ t ∈ F, ∑ i ∈ sections M H, ∑ j ∈ sections N H,
        firstCost q t (a (q*t)) (part (slice M I) H i) (part (slice N J) H j) := by
      refine sum_le_sum fun t _ => ?_
      unfold firstCost
      rw [first_partition hh (hh.trans_le hm) (hh.trans_le hn)]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ sections M H, ∑ j ∈ sections N H,
        firstSum a q F (part (slice M I) H i) (part (slice N J) H j) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _ ∈ sections M H, ∑ _ ∈ sections N H, K := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ ≤ _ := by
      have hp := hh.trans_le hm
      simp only [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (sections_count hh hm)
        (sections_count hh hn) (by positivity) (by positivity)) hk

theorem first_estimate (hC : 0 < C) (h : LocalEstimate η C)
    (hr : 2 ≤ R) (hq : required R V ≤ q) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ))
    (hf : Frequencies.Labels F R q) (hh : 0 < H) (hw : H ≤ 4*q*(R/V))
    (hm : H ≤ M) (hn : H ≤ N) (a : Classes) (I J : Set ℝ) :
    firstSum a q F (slice M I) (slice N J) ≤
      (5*M/H)*(5*N/H) * (C*q*(R/V)^2*saving R V η) := by
  have he := saving_pos (by linarith : 0 < R) (by linarith : 0 < V) η
  exact partition_price hh hm hn a q F I J (by positivity)
    (fun i j => h R V q hr hq hv hu F _ _ hf
      (part_width hh hw _ i) (part_width hh hw _ j) a)

end Transfer

end
end
end Residues
