module

public import PrimeResidues.PrimeDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A partition into intervals with consistent endpoints -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

variable {i j k l u v w : ℕ} {a₁ a₂ a₃ z b : ℕ × ℕ} {y : ℝ}

def bins (k : ℕ) := range k ×ˢ range k

def width (M : ℝ) (k : ℕ) := ⌈4*M/k⌉₊

def band (M : ℝ) (k i : ℕ) :=
  Set.Icc (0:ℝ) (4*M) ∩ Set.Ioc (↑(i*width M k):ℝ) ↑((i+1)*width M k)

def row (M : ℝ) (k p : ℕ) := (p-1)/width M k

def tile (M N : ℝ) (k : ℕ) (b : ℕ × ℕ) :=
  slice M (band M k b.1) ×ˢ slice N (band N k b.2)

def label (M N : ℝ) (k : ℕ) (z : ℕ × ℕ) :=
  (row M k z.1, row N k z.2)

theorem band_ok (M : ℝ) (k i : ℕ) : admissible M (band M k i) :=
  ⟨Set.inter_subset_left, by unfold band; infer_instance⟩

theorem width_pos (hm : 0 < M) (hk : 0 < k) : 0 < width M k :=
  Nat.ceil_pos.mpr (by positivity)

theorem width_le (hk : 0 < k) (hm : (k:ℝ) ≤ M) :
    (width M k:ℝ) ≤ 5*M/k := by
  have hp := (Nat.cast_pos.mpr hk).trans_le hm
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*M/k)).le.trans ?_
  rw [add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
  linarith

theorem row_lt (hm : 0 < M) (hk : 0 < k) (hp : p ∈ primes (4*M)) : row M k p < k := by
  obtain ⟨ht,hp⟩ := (mem_primes (by positivity)).mp hp
  have he := Nat.le_ceil (4*M/k)
  rw [div_le_iff₀ (by positivity),mul_comm _ (k:ℝ)] at he
  change 4*M ≤ (k:ℝ) * (width M k:ℝ) at he
  have hu : p ≤ k*width M k := by exact_mod_cast hp.trans he
  rw [row,Nat.div_lt_iff_lt_mul (width_pos hm hk)]
  have := ht.pos
  omega

theorem band_mem (hp : p ∈ primes (4*M)) (hm : 0 < M) (hk : 0 < k) :
    p ∈ slice M (band M k i) ↔ row M k p = i := by
  obtain ⟨ht,hu⟩ := (mem_primes (by positivity)).mp hp
  have he : (p:ℝ) ∈ Set.Icc 0 (4*M) := ⟨by positivity,hu⟩
  rw [slice,mem_filter,band,Set.mem_inter_iff,Set.mem_Ioc,and_iff_right hp,
    and_iff_right he,Nat.cast_lt,Nat.cast_le,row]
  have hw := width_pos hm hk
  have hl := Nat.le_div_iff_mul_le (x:=i) (y:=p-1) hw
  have hr := Nat.div_lt_iff_lt_mul (x:=p-1) (y:=i+1) hw
  have := ht.pos
  omega

theorem slice_band_le (M : ℝ) (k i : ℕ) :
    (slice M (band M k i)).card ≤ width M k := by
  have sub : slice M (band M k i) ⊆ Ioc (i*width M k) ((i+1)*width M k) := by
    intro p hp
    have he := (mem_filter.mp hp).2.2
    exact mem_Ioc.mpr ⟨Nat.cast_lt.mp he.1,Nat.cast_le.mp he.2⟩
  simpa only [Nat.card_Ioc,add_mul,one_mul,Nat.add_sub_cancel_left] using card_le_card sub

theorem tile_le (M N : ℝ) (k : ℕ) (b : ℕ × ℕ) :
    (tile M N k b).card ≤ width M k * width N k := by
  rw [tile,card_product]
  exact Nat.mul_le_mul (slice_band_le _ _ _) (slice_band_le _ _ _)


theorem ordered_band (hp : p ∈ slice M (band M k i)) (hn : n ∈ slice M (band M k j))
    (h : i < j) : p < n := by
  have he : (i+1) * width M k ≤ j * width M k := Nat.mul_le_mul_right _ h
  exact lt_of_le_of_lt ((Nat.cast_le.mp (mem_filter.mp hp).2.2.2).trans he)
    (Nat.cast_lt.mp (mem_filter.mp hn).2.2.1)

theorem label_mem (hm : 0 < M) (hn : 0 < N) (hk : 0 < k)
    (hz : z ∈ region M N I J y) : label M N k z ∈ bins k := by
  obtain ⟨hl,hr⟩ := mem_product.mp (region_subset _ _ _ _ _ hz)
  exact mem_product.mpr ⟨mem_range.mpr (row_lt hm hk hl), mem_range.mpr (row_lt hn hk hr)⟩

theorem fiber_tile (hm : 0 < M) (hn : 0 < N) (hk : 0 < k) (b : ℕ × ℕ) :
    (region M N I J y).filter (fun z => label M N k z = b) =
      region M N I J y ∩ tile M N k b := by
  ext z
  rw [mem_filter,mem_inter]
  refine and_congr_right fun hz => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp (region_subset _ _ _ _ _ hz)
  rw [tile,mem_product,band_mem hl hm hk,band_mem hr hn hk,Prod.ext_iff]
  rfl

end PrimePairs

end
end
end Residues
