module

public import PrimeResidues.CornerPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a fixed rectangle to the simultaneous supremum over all cuts -/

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

/-- The order of quantifiers is crucial. The two intervals are common to all moduli. -/
def RectBound (S : Finset ℕ) (M N A : ℝ) :=
  ∀ (I J : Set ℝ), admissible M I → admissible N J →
    ∀ a : ∀ q : ℕ, (ZMod q)ˣ,
      ∑ q ∈ S, |sumOn (a q) (slice M I ×ˢ slice N J)| ≤ A

theorem E_realized (q : ℕ) [NeZero q] (M N : ℝ) : E q M N ∈ values q M N :=
  Set.Nonempty.csSup_mem ⟨_,zero_mem q M N⟩ (values_finite q M N)

theorem tile_witness (hk : 0 < k) (hm : (k:ℝ) ≤ M) (hn : (k:ℝ) ≤ N) (q : ℕ) :
    ∃ a : (ZMod q)ˣ, 0 < q → E q M N ≤
      (∑ b ∈ bins k, |sumOn a (tile M N k b)|) +
        (100 * (M*N)/k) * (q.totient:ℝ)⁻¹ := by
  by_cases hp : 0 < q
  · let : NeZero q := ⟨hp.ne'⟩
    obtain ⟨a,I,J,y,hi,hj,he⟩ := E_realized q M N
    exact ⟨a,fun _ => he.le.trans (tiled_estimate hk hm hn hi.2 hj.2 a y)⟩
  · exact ⟨1,fun e => (hp e).elim⟩

theorem grid_transfer (hk : 0 < k) (hm : (k:ℝ) ≤ M) (hn : (k:ℝ) ≤ N)
    (hs : ∀ q ∈ S, 0 < q) (hr : RectBound S M N A) :
    ∑ q ∈ S, E q M N ≤ (k:ℝ)^2 * A +
      (100 * (M*N)/k) * ∑ q ∈ S, (q.totient:ℝ)⁻¹ := by
  choose a ha using tile_witness hk hm hn
  refine (sum_le_sum fun q hq => ha q (hs q hq)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_comm]
  refine add_le_add ?_ le_rfl
  have he (b : ℕ × ℕ) (_ : b ∈ bins k) : ∑ q ∈ S, |sumOn (a q) (tile M N k b)| ≤ A :=
    hr _ _ (band_ok M k b.1) (band_ok N k b.2) a
  simpa only [sum_const,nsmul_eq_mul,bins,card_product,card_range,Nat.cast_mul,sq]
    using sum_le_sum he


end PrimePairs

end
end
end Residues
