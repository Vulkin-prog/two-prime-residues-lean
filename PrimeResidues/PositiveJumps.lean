module

public import PrimeResidues.SmallLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive interval increments for the logarithmic weights -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Density Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

def jumps (X : ℝ) := Ico 1 (⌊4*X⌋₊+1)

def step (i : ℕ) := log (↑(i+1):ℝ) - log (i:ℝ)

theorem step_nn (hi : i ∈ jumps X) : 0 ≤ step i := by
  have ht := (mem_Ico.mp hi).1
  exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr ht)
    (Nat.cast_le.mpr (Nat.le_succ i)))

theorem jump_sum (X : ℝ) :
    ∑ i ∈ jumps X, step i = log (↑(⌊4*X⌋₊+1):ℝ) := by
  simpa only [step,jumps,Nat.cast_one,log_one,sub_zero] using
    sum_Ico_sub (fun n : ℕ => log (n:ℝ)) (by omega : 1 ≤ ⌊4*X⌋₊+1)

theorem log_expand (hx : 0 < X) (hp : p ∈ primes (4*X)) :
    log p = ∑ i ∈ jumps X, if i < p then step i else 0 := by
  obtain ⟨hl,hu⟩ := (mem_primes (by positivity)).mp hp
  have hw := Nat.le_floor hu
  have he : (jumps X).filter (fun i => i < p) = Ico 1 p := by
    ext i
    simp only [mem_filter,jumps,mem_Ico]
    omega
  rw [← sum_filter,he]
  simpa only [step,Nat.cast_one,log_one,sub_zero] using
    (sum_Ico_sub (fun n : ℕ => log (n:ℝ)) (show 1 ≤ p from hl.pos)).symm

def raised (I : Set ℝ) (i : ℕ) := I ∩ Set.Ioi (i:ℝ)

theorem raise_ok (hi : admissible X I) (i : ℕ) : admissible X (raised I i) := by
  have := hi.2
  exact ⟨Set.inter_subset_left.trans hi.1,by unfold raised; infer_instance⟩

theorem raised_region (X : ℝ) (I J : Set ℝ) (y : ℝ) (i j : ℕ) :
    region X X (raised I i) (raised J j) y =
      (region X X I J y).filter (fun z => i < z.1 ∧ j < z.2) := by
  ext z
  simp only [region,slice,mem_filter,mem_product,raised,Set.mem_inter_iff,
    Set.mem_Ioi,Nat.cast_lt]
  tauto

end Products

end
end
end Residues
