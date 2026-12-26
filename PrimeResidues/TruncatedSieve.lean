module

public import PrimeResidues.EulerResidue
public import PrimeResidues.TruncationCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided finite truncation by adjoining one prime at a time -/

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

theorem signed_empty (hq : 0 < Q) (hd : 0 < d) (k : ℕ) :
    (-1:ℝ)^k * residual Q d ∅ ≤ 1 := by
  have he : |residual Q d ∅| ≤ 1 := by
    obtain ⟨hl,hu⟩ := multiples hq hd
    simp only [residual,ratio,prod_empty,mul_one,abs_le]
    constructor <;> linarith
  apply le_trans (le_abs_self _)
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
    (show |(-1:ℝ)^k| * |residual Q d ∅| ≤ 1 by simpa using he)

theorem signed_step (Q : ℝ) (hp : p ∉ S) (h : d.Coprime p) (k : ℕ) :
    (-1:ℝ)^(k+1) * residual Q d (insert p S) =
      (-1:ℝ)^(k+1) * residual Q d S + (-1:ℝ)^k * residual Q (d*p) S := by
  rw [residual_insert Q hp h,pow_succ]
  ring

theorem cost_step (hq : 0 < Q) (hp : p ∉ S) (d k : ℕ) :
    Q/d * tailRate (k+1) (mass S) + ((S.card:ℝ)+1)^(k+1) +
    (Q/((d*p:ℕ):ℝ) * tailRate k (mass S) + ((S.card:ℝ)+1)^k) ≤
    Q/d * tailRate (k+1) (mass (insert p S)) + (((insert p S).card:ℝ)+1)^(k+1) := by
  have ht := mul_le_mul_of_nonneg_left
    (rate_increment (mass_nn S) (by positivity : 0 ≤ (p:ℝ)⁻¹) k) (by positivity : 0 ≤ Q/d)
  have he : mass (insert p S) = mass S + (p:ℝ)⁻¹ := by
    rw [mass,sum_insert hp,add_comm,mass]
  rw [he,card_insert_of_notMem hp,Nat.cast_succ,Nat.cast_mul,← div_div,
    div_eq_mul_inv (Q/d)]
  linarith [round_increment (by positivity : 0 ≤ (S.card:ℝ)+1) k]

/-- The order counts inclusions and exclusions. At order zero one simply
forgets the condition of avoiding the primes. Each step retains the same
rounding constant, including for a one-point dyad. -/
theorem signed_truncation (hq : 0 < Q) (hd : 0 < d) (hs : primeSet S)
    (hu : ∀ p ∈ S, d.Coprime p) (k : ℕ) :
    (-1:ℝ)^k * residual Q d S ≤ Q/d * tailRate k (mass S) + ((S.card:ℝ)+1)^k := by
  induction k generalizing d S with
  | zero => simpa [tailRate] using residual_upper hq hd hs
  | succ k ih =>
    induction S using Finset.induction_on with
    | empty => simpa [tailRate,mass] using signed_empty hq hd (k+1)
    | @insert p S hp ihS =>
      have hp' := hs p (mem_insert_self ..)
      have hd' := hu p (mem_insert_self ..)
      have hs' : primeSet S := fun q hq => hs q (mem_insert_of_mem hq)
      have hu' : ∀ q ∈ S, d.Coprime q := fun q hq => hu q (mem_insert_of_mem hq)
      have hm : ∀ q ∈ S, (d*p).Coprime q := by
        intro q hq
        exact Nat.coprime_mul_iff_left.mpr ⟨hu' q hq,
          (Nat.coprime_primes hp' (hs' q hq)).mpr (by rintro rfl; contradiction)⟩
      rw [signed_step Q hp hd']
      exact (add_le_add (ihS hs' hu') (ih (Nat.mul_pos hd hp'.pos) hs' hm)).trans
        (cost_step hq hp d k)

theorem avoid (hq : 0 < Q) (hs : primeSet S) (hk : Even k) :
    sift Q 1 S ≤ Q * (exp (-mass S) + tailRate k (mass S)) + ((S.card:ℝ)+1)^k := by
  have he := signed_truncation hq Nat.one_pos hs (by simp) k
  rw [hk.neg_one_pow,one_mul,residual,Nat.cast_one,div_one] at he
  linarith [mul_le_mul_of_nonneg_left (ratio_high hs) hq.le]

end Density

end
end
end Residues
