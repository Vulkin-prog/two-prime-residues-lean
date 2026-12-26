module

public import PrimeResidues.PositiveJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing an interval family against logarithmic weights -/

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

def weightedSum (a : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)) :=
  ∑ z ∈ P, log z.1 * log z.2 * delta a z

theorem weighted_eq (hx : 0 < X) (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ) :
    weightedSum a (region X X I J y) = ∑ i ∈ jumps X, ∑ j ∈ jumps X,
      step i * step j * sumOn a (region X X (raised I i) (raised J j) y) := by
  simp only [sumOn,raised_region,sum_filter,mul_sum,weightedSum]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm (s:=jumps X) (t:=region X X I J y)]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp (region_subset _ _ _ _ _ hz)
  rw [log_expand hx hl,log_expand hx hr]
  rw [sum_mul_sum,sum_mul]
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i < z.1 <;> by_cases hj : j < z.2 <;> simp [hi,hj]

theorem weighted_bound [NeZero q] (hx : 0 < X) (a : (ZMod q)ˣ)
    (hi : admissible X I) (hj : admissible X J) (y : ℝ) :
    |weightedSum a (region X X I J y)| ≤ log (↑(⌊4*X⌋₊+1):ℝ)^2 * E q X X := by
  rw [weighted_eq hx,← jump_sum,sq,sum_mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi' => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj' => ?_)
  have hp := mul_nonneg (step_nn hi') (step_nn hj')
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (le_E a (raise_ok hi i) (raise_ok hj j) y) hp

def weightedValues (q : ℕ) (X : ℝ) : Set ℝ :=
  {u | ∃ (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ), admissible X I ∧ admissible X J ∧
        u = |weightedSum a (region X X I J y)|}

def weightedE (q : ℕ) (X : ℝ) := sSup (weightedValues q X)

theorem weighted_nonempty (q : ℕ) (X : ℝ) : (weightedValues q X).Nonempty :=
  ⟨_,1,∅,∅,0,⟨Set.empty_subset _,inferInstance⟩,⟨Set.empty_subset _,inferInstance⟩,rfl⟩

theorem weighted_max [NeZero q] (hx : 0 < X) :
    weightedE q X ≤ log (↑(⌊4*X⌋₊+1):ℝ)^2 * E q X X := by
  apply csSup_le (weighted_nonempty q X)
  rintro u ⟨a,I,J,y,hi,hj,rfl⟩
  exact weighted_bound hx a hi hj y

theorem le_weighted [NeZero q] (hx : 0 < X) (a : (ZMod q)ˣ)
    (hi : admissible X I) (hj : admissible X J) (y : ℝ) :
    |weightedSum a (region X X I J y)| ≤ weightedE q X := by
  refine le_csSup ⟨log (↑(⌊4*X⌋₊+1):ℝ)^2 * E q X X,?_⟩
    (show _ ∈ weightedValues q X from ⟨a,I,J,y,hi,hj,rfl⟩)
  rintro u ⟨a,I,J,y,hi,hj,rfl⟩
  exact weighted_bound hx a hi hj y

end Products

end
end
end Residues
