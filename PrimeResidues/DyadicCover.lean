module

public import PrimeResidues.InitialRange
public import PrimeResidues.LocalPower
public import PrimeResidues.BadMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite dyadic cover with an explicit number of blocks -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ : ℝ} {I J : Set ℝ}

theorem cover_sum {α β : Type*} [Nonempty β] {s : Finset α} {t : Finset β}
    (f : α → ℝ) (g : β → α) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ s, ∃ j ∈ t, g j = i) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, f (g j) := by
  choose! e he he' using h
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => hf _)
  · intro i hi j hj hij
    exact (he' i hi).symm.trans ((congrArg g hij).trans (he' j hj))
  · rintro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact he i hi
  · intro i hi
    rw [he' i hi]

def scale (U : ℝ) (i : ℕ) := U*2^i

def depth (X : ℝ) := ⌈log X / log 2⌉₊

theorem depth_covers (hx : 0 < X) : X ≤ (2:ℝ)^(depth X) := by
  rw [← log_le_log_iff hx (by positivity),Real.log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)

theorem depth_count (hx : 1 ≤ X) : (depth X:ℝ) ≤ 2*log X+1 := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at he
  refine (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) ht.le)).le.trans ?_
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ log 2) (log_nonneg hx)]

theorem in_scale (hu : U < Y) (hy : Y ≤ scale U n) :
    ∃ i ∈ range n, scale U i < Y ∧ Y ≤ 2 * scale U i := by
  induction n with
  | zero => simp [scale] at hy; exact (hu.not_ge hy).elim
  | succ n ih =>
    rcases lt_or_ge (scale U n) Y with he | he
    · exact ⟨n,mem_range.mpr (by omega),he,hy.trans (le_of_eq
        (by unfold scale; ring))⟩
    · obtain ⟨i,hi,h⟩ := ih he
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),h⟩

theorem scale_lower (hu : 0 ≤ U) (i : ℕ) : U ≤ scale U i :=
  le_mul_of_one_le_right hu (one_le_pow₀ (by norm_num))


end Transfer

end
end
end Residues
