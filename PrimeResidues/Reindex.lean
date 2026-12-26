module

public import PrimeResidues.PowerDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic logarithmic weights from the prime powers and their coprime complements -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

theorem val_ne (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
  Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])

theorem is_block (hp : p ∈ n.primeFactors) : IsPrimePow (block p n) :=
  (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (val_ne hp)

theorem log_blocks (hn : 0 < n) :
    log n * invPhi n = ∑ p ∈ n.primeFactors,
      invPhi (rest p n) * (powerLog (block p n) * invPhi (block p n)) := by
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (block p n:ℝ) := by
    rw [←Nat.cast_prod]
    exact congrArg Nat.cast (Nat.prod_primeFactors_pow_factorization hn.ne')
  have hf (p) (_ : p ∈ n.primeFactors) : (block p n:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.ordProj_pos n p)).ne'
  rw [he,Real.log_prod hf,sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [powerLog,ite_eq_left (is_block hp),invPhi_split (Nat.prime_of_mem_primeFactors hp) hn]
  ring

def peel (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨rest z.2 z.1,block z.2 z.1⟩

theorem peel_inj (S : Finset ℕ) : Set.InjOn peel ↑(S.sigma Nat.primeFactors) := by
  let f (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨z.2*z.1,z.2.minFac⟩
  have inv (z) (hz : z ∈ S.sigma Nat.primeFactors) : f (peel z) = z := by
    obtain ⟨n,p⟩ := z
    have hp : p ∈ n.primeFactors := (mem_sigma.mp hz).2
    have he : (block p n).minFac = p :=
      (Nat.prime_of_mem_primeFactors hp).pow_minFac (val_ne hp)
    simp only [f,peel,block_rest,he]
  intro a ha b hb h
  exact (inv a ha).symm.trans ((congrArg f h).trans (inv b hb))

def badDyad (U P Q : ℝ) := (dyad Q).filter (Bad U P)

def band (U P Q : ℝ) := (Icc 1 ⌊2*Q⌋₊).filter (Bad U P)

theorem peel_maps (U P : ℝ) (hq : 0 ≤ Q) :
    ((badDyad U P Q).sigma Nat.primeFactors).image peel ⊆
      (band U P Q).sigma (fun d ↦ dyad (Q/d)) := by
  intro z hz
  obtain ⟨⟨n,p⟩,hn,rfl⟩ := mem_image.mp hz
  obtain ⟨hn,hb⟩ := mem_filter.mp (mem_sigma.mp hn).1
  have h0 := dyad_pos hn
  have hd : 0 < (rest p n:ℝ) := Nat.cast_pos.mpr (rest_pos p h0)
  rw [mem_sigma]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨rest_pos p h0,(rest_le p _).trans (mem_Ioc.mp hn).2⟩,
    hb.remove _⟩,?_⟩
  change block p n ∈ dyad (Q / rest p n)
  rw [mem_dyad (by positivity),div_lt_iff₀ hd,←mul_div_assoc,le_div_iff₀ hd,
    ←Nat.cast_mul,block_rest]
  exact (mem_dyad hq).mp hn


theorem reindex (U P : ℝ) (hq : 0 < Q) :
    log Q * (∑ n ∈ badDyad U P Q, invPhi n) ≤
      (∑ d ∈ band U P Q, invPhi d) * (4*chebC) := by
  let f (d m : ℕ) := invPhi d * (powerLog m * invPhi m)
  calc
    _ ≤ ∑ n ∈ badDyad U P Q, ∑ p ∈ n.primeFactors, f (rest p n) (block p n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have hh := (mem_filter.mp hn).1
      refine le_trans ?_ (log_blocks (dyad_pos hh)).le
      exact mul_le_mul_of_nonneg_right (log_le_log hq ((mem_dyad hq.le).mp hh).1.le)
        (invPhi_nonneg _)
    _ ≤ ∑ d ∈ band U P Q, ∑ m ∈ dyad (Q/d), f d m := by
      rw [sum_sigma',sum_sigma']
      exact sum_le_sum_of_injOn peel (peel_inj _) (peel_maps U P hq.le)
        (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ mul_nonneg (invPhi_nonneg _)
          (mul_nonneg (powerLog_nonneg _) (invPhi_nonneg _)))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have h0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hl
      have hh : 1 ≤ 2*(Q/d) := by
        rw [←mul_div_assoc,le_div_iff₀ h0,one_mul]
        exact (Nat.le_floor_iff (by positivity)).mp hu
      unfold f
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (power_dyad hh) (invPhi_nonneg _)

end Omitted

end
end
end Residues
