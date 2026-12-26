module

public import PrimeResidues.EulerUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A ratio estimate without a prime number theorem or a fixed cutoff exponent -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def upTo (X : ℝ) := Nat.primesLE ⌊X⌋₊

theorem mem_upTo (hx : 0 ≤ X) : p ∈ upTo X ↔ p.Prime ∧ (p:ℝ) ≤ X := by
  rw [upTo,Nat.mem_primesLE,Nat.le_floor_iff hx,and_comm]

theorem upTo_primes (hx : 0 ≤ X) : PrimesTo (upTo X) X :=
  fun _ ↦ (mem_upTo hx).mp

theorem supported_upTo (U P X : ℝ) :
    supported U P (upTo X) ⌊X⌋₊ = (Icc 1 ⌊X⌋₊).filter (Bad U P) := by
  ext n
  rw [mem_supported,mem_filter,mem_Icc]
  refine ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,?_⟩⟩
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_primeFactors hp)).trans
    h.1.2,Nat.prime_of_mem_primeFactors hp⟩

theorem support_mass (U P : ℝ) (hx : 0 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊ with Bad U P n, invPhi n ≤ exp 6 * ∏ p ∈ upTo X, simple U P p := by
  rw [←supported_upTo]
  exact (supported_le U P _ (upTo_primes hx)).trans (euler_upper (upTo_primes hx) _ _)

theorem invPhi_lower (hn : 0 < n) : (n:ℝ)⁻¹ ≤ invPhi n := by
  unfold invPhi
  rw [←one_div,←one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn))
    (Nat.cast_le.mpr (Nat.totient_le n))

theorem lower (hx : 0 ≤ X) : log X ≤ exp 6 * small (upTo X) := by
  have he := support_mass 0 0 hx
  have hb (n : ℕ) : Bad 0 0 n := fun p _ h ↦ False.elim (not_lt.mpr h.2 h.1)
  have hc (p : ℕ) : simple 0 0 p = 1 + (p:ℝ)⁻¹ := by
    exact ite_eq_right (fun h ↦ not_lt.mpr h.2 h.1)
  rw [filter_true_of_mem (fun n _ ↦ hb n)] at he
  simp only [hc] at he
  refine (log_le_harmonic_floor X hx).trans (le_trans ?_ he)
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact sum_le_sum (fun n hn ↦ invPhi_lower (mem_Icc.mp hn).1)

theorem upTo_filter (hy : 0 ≤ Y) (hle : Y ≤ X) :
    upTo Y = (upTo X).filter (fun p : ℕ ↦ (p:ℝ) ≤ Y) := by
  ext p
  rw [mem_upTo hy,mem_filter,mem_upTo (hy.trans hle)]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.trans hle⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem ratio (hu : 0 ≤ U) (hp : U ≤ P) (hx : P ≤ X) :
    (∏ p ∈ upTo X, simple U P p) * small (upTo P) = small (upTo X) * small (upTo U) := by
  unfold small
  rw [upTo_filter (hu.trans hp) hx,upTo_filter hu (hp.trans hx),
    prod_filter,prod_filter,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  unfold simple
  by_cases h : (p:ℝ) ≤ U
  · simp [h,h.trans hp,not_lt.mpr h]
  · simp only [lt_of_not_ge h,true_and,ite_eq_right h]
    split <;> simp


def smallC := 2 * ((log 2)⁻¹ + 4)
def massC := exp 6 * exp 6 * smallC * smallC

theorem l2 : 0 < log 2 := log_pos (by norm_num)
theorem smallC_pos : 0 < smallC := by have := l2; unfold smallC; positivity
theorem massC_pos : 0 < massC := by have := smallC_pos; unfold massC; positivity

theorem small_log_bound (hx : 2 ≤ X) :
    small (upTo X) ≤ smallC * log X := by
  refine (small_bound (by linarith : 1 < X) (upTo_primes (by linarith))).trans ?_
  have h := mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 2) hx)
    (inv_nonneg.mpr l2.le)
  rw [inv_mul_cancel₀ l2.ne'] at h
  unfold smallC; linarith

theorem mass_with_log (hu : 2 ≤ U) (hp : U ≤ P) (hx : P ≤ X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊ with Bad U P n, invPhi n) * log P ≤ massC * log X * log U := by
  have hp0 : 0 ≤ P := by linarith
  have hx0 : 0 ≤ X := by linarith
  have he := mul_le_mul (support_mass U P hx0) (lower hp0)
    (log_nonneg (by linarith)) (mul_nonneg (exp_pos _).le
      (prod_nonneg (fun _ _ ↦ simple_nonneg _ _ _)))
  rw [mul_mul_mul_comm,ratio (by linarith) hp hx] at he
  refine he.trans (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (small_log_bound (hu.trans (hp.trans hx))) (small_log_bound hu)
      (small_nonneg _) ((small_nonneg _).trans (small_log_bound (hu.trans (hp.trans hx)))))
    (by positivity)) ?_)
  unfold massC
  exact le_of_eq (by ring)

end Omitted

end
end
end Residues
