module

public import PrimeResidues.SmallTwists
public import PrimeResidues.PhiLog
public import PrimeVariance.Conductors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact reindexing at the primitive conductor, with the principal character removed -/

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

theorem primitive_eval (χ : DC d) (hχ : χ ∈ primitive d) (a : ℕ) :
    χ.primitiveCharacter a = χ a := by
  suffices ∀ (f : ℕ) (hd : f ∣ d) (ψ : DC f), f = d → changeLevel hd ψ = χ →
      ψ a = χ a from this _ _ _ ((mem_primitive χ).mp hχ) χ.changeLevel_primitiveCharacter
  intro f hd ψ he ht
  subst f
  rw [changeLevel_self] at ht
  rw [ht]

theorem enlarged_lift [NeZero q] (hd : d ∣ q) (ψ : DC d) (hψ : ψ ∈ primitive d) :
    enlarged L S (changeLevel hd ψ).primitiveCharacter = enlarged L S ψ := by
  unfold enlarged primeNorm
  congr 2
  refine sum_congr rfl fun p _ => ?_
  simpa only [Int.cast_natCast,primitive_eval ψ hψ] using
    primitiveCharacter_changeLevel_apply hd ψ (p:ℤ)

/-- The term at modulus q in (ls), before multiplication by 1/φ(q). -/
def twist (L : ℝ) (S T : Finset ℕ) (q : ℕ) :=
  ∑ χ : DC q with χ ≠ 1, enlarged L S χ.primitiveCharacter * enlarged L T χ.primitiveCharacter

def component (L : ℝ) (S T : Finset ℕ) (d : ℕ) :=
  ∑ ψ ∈ primitive d, if ψ ≠ 1 then enlarged L S ψ * enlarged L T ψ else 0

def twistSum (L : ℝ) (S T : Finset ℕ) (Z : ℝ) :=
  ∑ q ∈ Icc 1 ⌊Z⌋₊, (q.totient:ℝ)⁻¹ * twist L S T q

theorem comp_nonneg (hl : 0 ≤ L) (S T : Finset ℕ) (d : ℕ) : 0 ≤ component L S T d := by
  refine sum_nonneg fun ψ _ => ?_
  split
  · exact mul_nonneg (enlarged_nonneg hl _ _) (enlarged_nonneg hl _ _)
  · exact le_rfl

theorem by_conductor (L : ℝ) (S T : Finset ℕ) (q : ℕ) [NeZero q] :
    twist L S T q = ∑ d ∈ q.divisors, component L S T d := by
  rw [twist,sum_filter]
  refine sum_conductors _ (fun d ψ =>
    if ψ ≠ 1 then enlarged L S ψ * enlarged L T ψ else 0) ?_
  intro d hd ψ hψ
  have he : changeLevel hd ψ = 1 ↔ ψ = 1 := by
    rw [← changeLevel_one hd, (changeLevel_injective hd).eq_iff]
  simp only [ne_eq, he, enlarged_lift hd ψ hψ]

theorem twistSum_le (hx : 1 ≤ X) (hz : Z ≤ X) (hl : 0 ≤ L) (S T : Finset ℕ) :
    twistSum L S T Z ≤ (4*(1+log X)^2) *
      ∑ d ∈ Icc 1 ⌊Z⌋₊, component L S T d / d := by
  have hz' : (⌊Z⌋₊ : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (by linarith))
  calc
    _ = ∑ q ∈ Icc 1 ⌊Z⌋₊, ∑ d ∈ q.divisors,
        (q.totient:ℝ)⁻¹ * component L S T d := by
      refine sum_congr rfl fun q hq => ?_
      let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      rw [by_conductor,mul_sum]
    _ ≤ _ := by
      rw [Sieve.divisors_swap,mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (multiple_weight hx hz' hd)
        (comp_nonneg hl S T d)).trans (le_of_eq (by ring))


end Distribution

end
end
end Residues
