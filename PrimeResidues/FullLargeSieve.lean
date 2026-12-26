module

public import PrimeResidues.IndividualPlate
public import PrimeVariance.LargeSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The multiplicative large sieve retaining the full conductor weight -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

/-- Keep the ratio from orthogonality instead of bounding it by one. -/
theorem weighted_transfer (q : ℕ) [NeZero q] (t : Finset ℤ) (z : ℤ → ℂ) :
    ((q:ℝ) / q.totient) * ∑ χ ∈ primitive q, ‖∑ m ∈ t, z m * χ m‖ ^ 2 ≤
      ∑ a : (ZMod q)ˣ, ‖additiveSum t z a‖ ^ 2 := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (q.totient:ℝ),
    ← energy_units, mul_sum]
  exact sum_le_sum_of_injOn Inv.inv inv_injective.injOn (subset_univ _)
    (fun χ hχ => (primitive_transfer χ ((mem_primitive χ).mp hχ) t z).le)
    (fun _ _ _ => sq_nonneg _)

/-- The coefficients can be complex, supported in an arbitrary translated interval. -/
theorem weighted_sieve (n : ℕ) (hM : 1 ≤ M) (t : Finset ℤ) (b : ℤ)
    (ht : ∀ m ∈ t, b ≤ m ∧ (m:ℝ) ≤ b+M) (z : ℤ → ℂ) :
    ∑ d ∈ Icc 1 n, ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, ‖∑ m ∈ t, z m * χ m‖ ^ 2 ≤
      (28 * M + 4 * (n:ℝ)^2) * ∑ m ∈ t, ‖z m‖^2 := by
  let v : ↥(Icc 1 n) → ℕ := Subtype.val
  have hp (i) : 0 < v i := (mem_Icc.mp i.property).1
  let : ∀ i, NeZero (v i) := fun i => ⟨(hp i).ne'⟩
  have hc : Farey.CommonBound v ((n:ℝ)^2) := by
    intro i j
    refine ⟨v i * v j, Nat.mul_pos (hp i) (hp j),?_,dvd_mul_right _ _,dvd_mul_left _ _⟩
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (mem_Icc.mp i.property).2 (mem_Icc.mp j.property).2
  have h := Farey.sieve v Subtype.val_injective hc (sq_nonneg _) hM t b ht z
  refine le_trans ?_ h
  rw [Fintype.sum_sigma,← sum_coe_sort (Icc 1 n)
    (fun d => ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, ‖∑ m ∈ t, z m * χ m‖ ^ 2)]
  exact sum_le_sum fun i _ => weighted_transfer (v i) t z


end Distribution

end
end
end Residues
