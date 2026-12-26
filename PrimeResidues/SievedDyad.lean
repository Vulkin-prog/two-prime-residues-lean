module

public import PrimeResidues.ExceptionCount
public import PrimeResidues.PrimeMassLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rounding a dyad of multiples before sieving -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

def survived (Q : ℝ) (d : ℕ) (S : Finset ℕ) :=
  (dyad Q).filter (fun n => d ∣ n ∧ ∀ p ∈ S, ¬p ∣ n)

def sift (Q : ℝ) (d : ℕ) (S : Finset ℕ) : ℝ := (survived Q d S).card

theorem mem_survived : n ∈ survived Q d S ↔
    n ∈ dyad Q ∧ d ∣ n ∧ ∀ p ∈ S, ¬p ∣ n := mem_filter

theorem sift_empty (hq : 0 < Q) (hd : 0 < d) :
    sift Q d ∅ = ((dyad (Q/d)).card:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh (n : ℕ) : n ∈ dyad (Q/d) ↔ d*n ∈ dyad Q := by
    rw [mem_dyad (by positivity),mem_dyad hq.le,Nat.cast_mul,div_lt_iff₀ hd',
      ← mul_div_assoc,le_div_iff₀ hd',mul_comm (d:ℝ)]
  unfold sift
  congr 1
  symm
  apply card_bij (fun n _ => d*n)
  · intro n hn
    simp [mem_survived,(hh n).mp hn]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩,_⟩ := mem_survived.mp hn
    exact ⟨m,(hh m).mpr hn,rfl⟩

theorem multiples (hq : 0 < Q) (hd : 0 < d) :
    Q/d-1 ≤ sift Q d ∅ ∧ sift Q d ∅ ≤ Q/d+1 := by
  rw [sift_empty hq hd]
  exact dyad_card (by positivity)

theorem sift_mono (Q : ℝ) (d : ℕ) (S : Finset ℕ) : sift Q d S ≤ sift Q d ∅ := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h,h',_⟩ := mem_survived.mp hn
  exact mem_survived.mpr ⟨h,h',by simp⟩

theorem sift_insert (Q : ℝ) (S : Finset ℕ) (h : d.Coprime p) :
    sift Q d (insert p S) + sift Q (d*p) S = sift Q d S := by
  have he : survived Q d (insert p S) = (survived Q d S).filter (fun n => ¬p ∣ n) := by
    ext n
    simp only [mem_filter,mem_survived,Finset.forall_mem_insert]
    tauto
  have he' : survived Q (d*p) S = (survived Q d S).filter (fun n => p ∣ n) := by
    ext n
    simp only [mem_survived,mem_filter]
    constructor
    · exact fun ⟨h₁,h₂,h₃⟩ => ⟨⟨h₁,dvd_of_mul_right_dvd h₂,h₃⟩,dvd_of_mul_left_dvd h₂⟩
    · exact fun ⟨⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨h₁,h.mul_dvd_of_dvd_of_dvd h₂ h₄,h₃⟩
  unfold sift
  rw [he,he',add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

end Density

end
end
end Residues
