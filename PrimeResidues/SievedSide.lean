module

public import PrimeResidues.FullLargeSieve
public import PrimeResidues.ConductorWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using the sparseness of each prime interval in the enlarged mean square -/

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

structure Side (L M : ℝ) (S : Finset ℕ) : Prop where
  logarithm : 1 ≤ L
  size : L^3 ≤ M
  length : ∀ p ∈ S, (p:ℝ) ≤ 4*M
  count : (S.card:ℝ) ≤ 32 * (M/L)

theorem Side.one (h : Side L M S) : 1 ≤ M :=
  (one_le_pow₀ h.logarithm).trans h.size

theorem Side.logs (h : Side L M S) : L^2 ≤ M / L := by
  rw [le_div_iff₀ (by linarith [h.logarithm])]
  simpa only [pow_succ] using h.size

theorem side_slice : ∀ᶠ X : ℝ in atTop, ∀ M : ℝ, X^(1/2:ℝ) ≤ M →
    ∀ I : Set ℝ, Side (log X) M (slice M I) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually (eventually_ge_atTop Y),
    polylog 3 (by norm_num : (0:ℝ)<1/2)] with X hx hl hy hp
  intro M hm I
  have hx' := zero_lt_one.trans hx
  have hm' := (Real.rpow_pos_of_pos hx' _).trans_le hm
  have hw : X^(1/2:ℝ) ≤ 4*M := by linarith
  refine ⟨hl, ?_, ?_, ?_⟩
  · norm_cast at hp
    exact hp.trans hm
  · exact fun p hp => ((mem_primes (by positivity)).mp (mem_filter.mp hp).1).2
  · have hc : ((slice M I).card:ℝ) ≤ (⌊4*M⌋₊.primeCounting:ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    refine hc.trans ((hY (4*M) (hy.trans hw)).trans ?_)
    have he := log_le_log (Real.rpow_pos_of_pos hx' _) hw
    rw [log_rpow hx'] at he
    have hg : 0 < log X := by linarith
    have hg' : 0 < log (4*M) := by linarith
    rw [← mul_div_assoc,div_le_div_iff₀ hg' hg]
    nlinarith [mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num))
      (show 0 ≤ M * log X by positivity)]

theorem Side.large (h : Side L M S) (n : ℕ) :
    ∑ d ∈ Icc 1 n, ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, (primeNorm χ S)^2 ≤
      (28 * (4*M) + 4*(n:ℝ)^2) * (S.card:ℝ) := by
  let t := S.image (Nat.cast : ℕ → ℤ)
  have ht : ∀ m ∈ t, 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+4*M := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    simp only [Int.cast_zero,Int.cast_natCast,zero_add]
    exact ⟨by positivity,h.length p hp⟩
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) S := Nat.cast_injective.injOn
  simpa only [t,sum_image hi,Int.cast_natCast,one_mul,primeNorm,norm_one,one_pow,
    sum_const,nsmul_eq_mul,mul_one] using weighted_sieve n (by linarith [h.one]) t 0 ht
      (fun _ => 1)


theorem primitive_size (hd : 0 < d) : ((primitive d).card : ℝ) ≤ d.totient := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d,
    Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (card_le_univ _)

theorem one_square (hd : 0 < d) (L : ℝ) (S : Finset ℕ) :
    ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, (enlarged L S χ)^2 ≤
      2 * (((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, (primeNorm χ S)^2) + 2 * d * L^2 := by
  have ht := Nat.totient_pos.mpr hd
  calc
    _ ≤ ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, (2 * (primeNorm χ S)^2 + 2 * L^2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (by positivity)
      unfold enlarged
      nlinarith [sq_nonneg (primeNorm χ S - L)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_add]
      refine add_le_add (le_of_eq (by ring)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (primitive_size hd) (by positivity)) (by positivity)) ?_
      exact le_of_eq (by field_simp)

def squareSum (L : ℝ) (S : Finset ℕ) (n : ℕ) :=
  ∑ d ∈ Icc 1 n, ((d:ℝ) / d.totient) * ∑ χ ∈ primitive d, (enlarged L S χ)^2

theorem Side.mean_square (h : Side L M S) (n : ℕ) :
    squareSum L S n ≤ 7200 * (M/L) * (M+(n:ℝ)^2) := by
  have hm := zero_lt_one.trans_le h.one
  have hl := zero_lt_one.trans_le h.logarithm
  refine (sum_le_sum fun d hd => one_square (show 0 < d from (mem_Icc.mp hd).1) L S).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hc : ∑ d ∈ Icc 1 n, 2 * (d:ℝ) * L^2 ≤
      (n:ℝ) * (2 * n * (M/L)) := by
    refine le_trans (sum_le_card_nsmul _ _ (2*(n:ℝ)*(M/L)) fun d hd => ?_) ?_
    · exact mul_le_mul (by gcongr; exact (mem_Icc.mp hd).2) h.logs (by positivity)
        (by positivity)
    · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    ((h.large n).trans (mul_le_mul_of_nonneg_left h.count (by positivity)))
    (by norm_num)) hc) ?_
  nlinarith [show 0 ≤ M/L * M by positivity, show 0 ≤ M/L * (n:ℝ)^2 by positivity]

end Distribution

end
end
end Residues
