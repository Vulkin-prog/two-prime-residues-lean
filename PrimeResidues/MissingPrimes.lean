module

public import PrimeResidues.PrimeOrthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact support of the error from changing level and removing a label -/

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

def removed (t : ℕ) (χ : DC q) (p : ℕ) := if p = t then 0 else χ p

theorem agree_away (hq : 0 < q) (hp : p.Prime) (he : p ∉ insert t q.primeFactors)
    (χ : DC q) : removed t χ p = χ.primitiveCharacter p := by
  rw [mem_insert,not_or] at he
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun hd =>
    he.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩)
  rw [removed,ite_eq_right he.1]
  simpa only [Int.cast_natCast] using
    (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)).symm

theorem difference_prime (p : ℕ) (χ : DC q) (t : ℕ) :
    ‖removed t χ p - χ.primitiveCharacter p‖ ≤ 1 := by
  by_cases ht : p = t
  · rw [removed,ite_eq_left ht,zero_sub,norm_neg]
    exact norm_le_one _ _
  rw [removed,ite_eq_right ht]
  by_cases hc : p.Coprime q
  · have he := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    rw [Int.cast_natCast,Int.cast_natCast] at he
    rw [he,sub_self,norm_zero]
    norm_num
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp hc),zero_sub,norm_neg]
    exact norm_le_one _ _

theorem removed_error (hq : 0 < q) (hs : ∀ p ∈ S, p.Prime) (t : ℕ) (χ : DC q) :
    primeNorm χ (S.erase t) ≤ primeNorm χ.primitiveCharacter S +
      ((q.primeFactors.card:ℝ) + 1) := by
  let f (p : ℕ) := removed t χ p - χ.primitiveCharacter p
  let W := insert t q.primeFactors
  have he : ∑ p ∈ S.erase t, χ p = ∑ p ∈ S, removed t χ p := by
    have hu : S.erase t = S.filter (fun p => p ≠ t) := by ext; simp [and_comm]
    rw [hu,sum_filter]
    simp only [removed,ne_eq,ite_not]
  have hc : ‖∑ p ∈ S, f p‖ ≤ (q.primeFactors.card:ℝ) + 1 := by
    rw [← sum_filter_of_ne (p:=fun p => p ∈ W) (fun p h₁ h₂ =>
      Classical.byContradiction fun hp => h₂ (sub_eq_zero.mpr (agree_away hq (hs p h₁) hp χ)))]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
      (fun p _ => difference_prime p χ t)).trans ?_)
    rw [nsmul_eq_mul,mul_one]
    have hsub : S.filter (fun p => p ∈ W) ⊆ W := fun _ h => (mem_filter.mp h).2
    exact_mod_cast (card_le_card hsub).trans (card_insert_le t q.primeFactors)
  rw [primeNorm,he,primeNorm]
  dsimp only [f] at hc
  rw [sum_sub_distrib] at hc
  exact (norm_le_norm_sub_add _ _).trans (by linarith)


theorem price_labels (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2) :
    (q.primeFactors.card:ℝ)+1 ≤ 5*log X := by
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at he
  have ht := log_le_log (Nat.cast_pos.mpr hq) hu
  rw [Real.log_pow] at ht
  norm_num at ht
  linarith [prime_count_cost hq,
    mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ log 2)
      (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)]

theorem norm_removed (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2)
    (hs : ∀ p ∈ S, p.Prime) (t : ℕ) (χ : DC q) :
    primeNorm χ (S.erase t) ≤ 5 * enlarged (log X) S χ.primitiveCharacter := by
  refine (removed_error hq hs t χ).trans ?_
  have hp : 0 ≤ primeNorm χ.primitiveCharacter S := norm_nonneg _
  unfold enlarged
  linarith [price_labels hl hq hu]

theorem removed_rectangle (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2)
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (a : (ZMod q)ˣ) (t : ℕ) :
    |sumOn a (S.erase t ×ˢ T.erase t)| ≤
      25 * ((q.totient:ℝ)⁻¹ * twist (log X) S T q) := by
  let : NeZero q := ⟨hq.ne'⟩
  refine (rectangle_norm a _ _).trans ?_
  rw [mul_left_comm 25,twist,mul_sum _ _ (25:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (by positivity)
  exact (mul_le_mul (norm_removed hl hq hu hs t χ) (norm_removed hl hq hu ht t χ)
    (norm_nonneg _) (mul_nonneg (by norm_num) (enlarged_nonneg
      (zero_le_one.trans hl) _ _))).trans (le_of_eq (by ring))

theorem slice_prime (hp : p ∈ slice M I) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

theorem plain_rectangle (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2)
    (a : (ZMod q)ˣ) (I J : Set ℝ) (M N : ℝ) :
    |sumOn a (slice M I ×ˢ slice N J)| ≤
      25 * ((q.totient:ℝ)⁻¹ * twist (log X) (slice M I) (slice N J) q) := by
  have he (M : ℝ) (I : Set ℝ) : (slice M I).erase 0 = slice M I :=
    erase_eq_of_notMem fun h => (slice_prime h).ne_zero rfl
  simpa only [he] using removed_rectangle hl hq hu
    (S:=slice M I) (T:=slice N J) (fun _ hp => slice_prime hp)
    (fun _ hp => slice_prime hp) a 0

end Distribution

end
end
end Residues
