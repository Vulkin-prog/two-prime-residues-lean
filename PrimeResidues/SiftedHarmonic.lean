module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A harmonic lower bound uniform in every omitted set of primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

def sift (T : Finset ℕ) (N : ℕ) :=
  (Icc 1 N).filter (fun n => ∀ p ∈ T, ¬p ∣ n)

def reciprocal (T : Finset ℕ) : ℝ := ∑ d ∈ T, (d:ℝ)⁻¹

theorem sift_multiples (T : Finset ℕ) (N : ℕ) (hp : 0 < p) :
    (∑ n ∈ sift T N with p ∣ n, (n:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * reciprocal (sift T N) := by
  rw [reciprocal,mul_sum]
  refine sum_le_sum_of_injOn (fun n => n/p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * p) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  · intro d hd
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
    obtain ⟨he,hp'⟩ := mem_filter.mp hn
    obtain ⟨he',ht⟩ := mem_filter.mp he
    obtain ⟨hl,hu⟩ := mem_Icc.mp he'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hp') hp,
      (Nat.div_le_self _ _).trans hu⟩,fun x hx h => ht x hx (h.trans (Nat.div_dvd_of_dvd hp'))⟩
  · intro n hn
    exact le_of_eq (by
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hn).2])

theorem sift_step (T : Finset ℕ) (N : ℕ) (hp : 0 < p) :
    (1-(p:ℝ)⁻¹) * reciprocal (sift T N) ≤ reciprocal (sift (insert p T) N) := by
  have he : sift (insert p T) N = (sift T N).filter (fun n => ¬p ∣ n) := by
    ext n
    simp [sift, and_assoc, and_left_comm, and_comm]
  have h := sift_multiples T N hp
  unfold reciprocal at *
  rw [he]
  linarith [sum_filter_add_sum_filter_not (sift T N) (fun n => p ∣ n) (fun n => (n:ℝ)⁻¹)]

theorem sift_lower (N : ℕ) (ht : ∀ p ∈ T, 0 < p) :
    (∏ p ∈ T, (1 - (p:ℝ)⁻¹)) * reciprocal (Icc 1 N) ≤ reciprocal (sift T N) := by
  induction T using Finset.induction_on with
  | empty => simp [sift]
  | @insert p T hp ih =>
    have h := ht p (mem_insert_self _ _)
    rw [prod_insert hp,mul_assoc]
    have h' : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h)
    exact (mul_le_mul_of_nonneg_left (ih fun _ he => ht _ (mem_insert_of_mem he))
      (sub_nonneg.mpr h')).trans (sift_step T N h)

theorem product_density (hq : 0 < q) :
    (q.totient:ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have he := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at he
  rw [he, mul_div_cancel_left₀ _ (by positivity : (q:ℝ) ≠ 0)]

theorem harmonic_sift (hq : 0 < q) (hz : 0 ≤ Z) :
    (q.totient:ℝ) / q * log Z ≤ reciprocal (sift q.primeFactors ⌊Z⌋₊) := by
  have he := log_le_harmonic_floor Z hz
  rw [harmonic_eq_sum_Icc] at he
  push_cast at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (q.totient:ℝ) / q)).trans ?_
  rw [product_density hq]
  exact sift_lower _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos


end Sieve

end
end
end Residues
