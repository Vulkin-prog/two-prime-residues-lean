module

public import PrimeResidues.SievedPair
public import PrimeResidues.PrefixComparison
public import PrimeResidues.ConductorCofactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching the small conductor input with the weighted large sieve -/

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

def Small (L U : ℝ) (S : Finset ℕ) (A : ℝ) :=
  ∀ d : ℕ, [NeZero d] → ∀ ψ : DC d, ψ ≠ 1 → (d:ℝ) ≤ U → enlarged L S ψ ≤ A

theorem small_price (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : Small L U S A) (ht : Small L U T B) (hd : 0 < d) (hu : (d:ℝ) ≤ U) :
    (d.totient:ℝ)⁻¹ * component L S T d ≤ A * B := by
  let : NeZero d := ⟨hd.ne'⟩
  have hp := Nat.totient_pos.mpr hd
  rw [inv_mul_le_iff₀ (by positivity)]
  refine le_trans (sum_le_card_nsmul _ _ (A*B) fun ψ _ => ?_) ?_
  · split
    next he => exact mul_le_mul (hs d ψ he hu) (ht d ψ he hu)
                  (enlarged_nonneg hl _ _) ha
    · positivity
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (primitive_size hd) (by positivity)

theorem split_cost (hl : 0 ≤ L) (hu : 0 < U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : Small L U S A) (ht : Small L U T B) (n : ℕ) :
    cost L S T n ≤ U * (A*B) +
      ∑ d ∈ Icc 1 n, clip U d * weighted L S T d := by
  calc
    _ ≤ ∑ d ∈ Icc 1 n, ((if (d:ℝ) ≤ U then A*B else 0) +
        clip U d * weighted L S T d) := by
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < d := (mem_Icc.mp hd).1
      split
      next he =>
        have hc : 0 ≤ clip U d := by unfold clip; positivity
        exact (small_price hl ha hb hs ht hp he).trans
          (le_add_of_nonneg_right (mul_nonneg hc (weighted_nonneg hl S T d)))
      next he =>
        rw [zero_add,clip,max_eq_right (not_le.mp he).le,weighted,← mul_assoc,
          ← mul_div_assoc,inv_mul_cancel₀ (by positivity),one_div]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
      have sub : (Icc 1 n).filter (fun d : ℕ => (d:ℝ) ≤ U) ⊆ Icc 1 ⌊U⌋₊ := by
        intro d hd
        obtain ⟨hd,he⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,Nat.le_floor he⟩
      have hc := card_le_card sub
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hu.le)

def intercept (X Y L M N U A B : ℝ) :=
  U * (A*B) + 7200 * (X/L) * (X/U + (√M+√N)*(1+log Y))

theorem sieve_estimate (hs : Side L M S) (ht : Side L N T)
    (hx : 0 ≤ X) (h : M*N=X^2) (hu : 0 < U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs' : Small L U S A) (ht' : Small L U T B) (hy : 1 ≤ Y) (hz : Z ≤ Y) :
    twistSum L S T Z ≤ 4*(1+log Y) * intercept X Y L M N U A B +
      4*(14400*(X/L))*⌊Z⌋₊ := by
  have hl := zero_lt_one.trans_le hs.logarithm
  have hy' := log_nonneg hy
  have he : 0 ≤ intercept X Y L M N U A B := by unfold intercept; positivity
  refine affine_lift hl.le he (by positivity) hy hz fun n hn => ?_
  refine (split_cost hl.le hu ha hb hs' ht' n).trans ?_
  have hw := clip_bound hu (show 0 ≤ 7200 * (X/L) by positivity)
    hx (by positivity : 0 ≤ √M + √N) hy hn (weighted_prefix hs ht hx h)
  exact (add_le_add le_rfl hw).trans (le_of_eq (by unfold intercept; ring))


end Distribution

end
end
end Residues
