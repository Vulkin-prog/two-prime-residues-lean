module

public import PrimeResidues.PrimeDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform error on every subset of an ordered prime rectangle -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

def fullMean (q : ℕ) (X Y : ℝ) :=
  ((primes X).card:ℝ) * (primes Y).card / q.totient

theorem deviations (a : (ZMod q)ˣ) (hp : P ⊆ primes X ×ˢ primes Y) :
    -fullMean q X Y ≤ sumOn a P ∧ sumOn a P ≤ primePairs X Y a := by
  let f (z : ℕ × ℕ) := indicator a z.1 z.2
  let g (z : ℕ × ℕ) := if (z.1*z.2).Coprime q then (q.totient:ℝ)⁻¹ else 0
  have he : sumOn a P = ∑ z ∈ P, f z - ∑ z ∈ P, g z := sum_sub_distrib f g
  have hf (z : ℕ × ℕ) : 0 ≤ f z := indicator_nonneg a _ _
  have hg (z : ℕ × ℕ) : 0 ≤ g z := by unfold g; split <;> positivity
  have h₁ : ∑ z ∈ P, f z ≤ primePairs X Y a := by
    refine (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => hf _)).trans_eq ?_
    exact sum_product _ _ _
  have h₂ : ∑ z ∈ P, g z ≤ fullMean q X Y := by
    calc
      _ ≤ ∑ _z ∈ P, (q.totient:ℝ)⁻¹ := by
        refine sum_le_sum fun z _ => ?_
        unfold g; split <;> first | exact le_rfl | positivity
      _ ≤ ∑ _z ∈ primes X ×ˢ primes Y, (q.totient:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,fullMean,div_eq_mul_inv]
  rw [he]
  exact ⟨neg_le_sub_iff_le_add.mpr (h₂.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => hf _))),
    (sub_le_self _ (sum_nonneg fun _ _ => hg _)).trans h₁⟩

def majorant (q : ℕ) (X Y Z : ℝ) :=
  4 * X * Y / (q.totient * (log Z)^2) + 260 * Z^4 * allowance q X Y

theorem on_subset [NeZero q] (a : (ZMod q)ˣ) (hp : P ⊆ primes X ×ˢ primes Y)
    (hz : 1 < Z) (hx : Z ≤ X) (hy : Z ≤ Y) :
    |sumOn a P| ≤ max (fullMean q X Y) (majorant q X Y Z) :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (deviations a hp).1,
    (deviations a hp).2.trans ((effective a hz hx hy).trans (le_max_right _ _))⟩

theorem effective_plate (q : ℕ) [NeZero q] (hz : 1 < Z) (hx : Z ≤ 4*M) (hy : Z ≤ 4*N) :
    E q M N ≤ max (fullMean q (4*M) (4*N)) (majorant q (4*M) (4*N) Z) :=
  E_le fun a I J y _ _ => on_subset a (region_subset M N I J y) hz hx hy


end PrimePairs

end
end
end Residues
