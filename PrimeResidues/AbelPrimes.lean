module

public import PrimeResidues.PrimePowersError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing logarithmic weights with one uniform prefix estimate -/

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

theorem abel_identity (f : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (w i:ℂ) * f i =
      (w (n+1):ℂ) * (∑ i ∈ Icc 1 n, f i) +
      ∑ j ∈ Icc 1 n, (↑(w j - w (j+1)):ℂ) * (∑ i ∈ Icc 1 j, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih,sum_Icc_succ_top (by omega : 1 ≤ n+1),
      sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Complex.ofReal_sub]
    ring

theorem abel_total (w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, (w j - w (j+1)) = w 1 - w (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih]; ring

theorem abel_bound {f : ℕ → ℂ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : Antitone w) (h : ∀ k ≤ n, ‖∑ i ∈ Icc 1 k, f i‖ ≤ K) :
    ‖∑ i ∈ Icc 1 n, (w i:ℂ) * f i‖ ≤ w 1 * K := by
  rw [abel_identity]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ w (n+1) * K + ∑ j ∈ Icc 1 n, (w j - w (j+1))*K := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (h n le_rfl) (hw _)
      · have hp := sub_nonneg.mpr (ha (Nat.le_succ j))
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (h j (mem_Icc.mp hj).2) hp
    _ = _ := by rw [← sum_mul,abel_total]; ring

def removeLog (n : ℕ) := (log (max 2 (n:ℝ)))⁻¹

theorem removeLog_pos (n : ℕ) : 0 < removeLog n :=
  inv_pos.mpr (log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)))

theorem removeLog_anti : Antitone removeLog := by
  intro i j h
  have he : 1 < max 2 (i:ℝ) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  exact inv_anti₀ (log_pos he) (Real.log_le_log (zero_lt_one.trans he)
    (max_le_max le_rfl (Nat.cast_le.mpr h)))


def primeTerm (χ : DC q) (m : ℕ) := if m.Prime then χ m else 0

def primePrefix (χ : DC q) (n : ℕ) := ∑ m ∈ Icc 1 n, primeTerm χ m

theorem prefix_eq (χ : DC q) (n : ℕ) :
    primePrefix χ n = ∑ m ∈ Nat.primesLE n, χ m := by
  rw [primePrefix,show n.primesLE = primes n by simp [primes],prime_filter, Nat.floor_natCast,
    sum_filter]
  rfl

theorem prefix_le (χ : DC q) (hn : (n:ℝ) ≤ Y)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ Y → ‖theta χ t‖ ≤ K) :
    ‖primePrefix χ n‖ ≤ (log 2)⁻¹ * K := by
  let f (m : ℕ) := (log (m:ℝ) : ℂ) * primeTerm χ m
  have he (m : ℕ) : (removeLog m:ℂ) * f m = primeTerm χ m := by
    by_cases hm : m.Prime
    · have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm.two_le
      have hl := log_pos (show (1:ℝ) < m by linarith)
      rw [removeLog,max_eq_right h₂,Complex.ofReal_inv]
      exact inv_mul_cancel_left₀ (by exact_mod_cast hl.ne' : (log (m:ℝ):ℂ) ≠ 0) _
    · simp [f,primeTerm,hm]
  have hw (k : ℕ) (hk : k ≤ n) : ‖∑ i ∈ Icc 1 k, f i‖ ≤ K := by
    have hg := h k (Nat.cast_nonneg _) ((Nat.cast_le.mpr hk).trans hn)
    simpa only [theta,prime_filter, Nat.floor_natCast,sum_filter,f,primeTerm,mul_ite,mul_zero]
      using hg
  have ht := abel_bound (fun i => (removeLog_pos i).le) removeLog_anti hw
  simp only [he] at ht
  simpa only [primePrefix,removeLog,Nat.cast_one,max_eq_left (show (1:ℝ) ≤ 2 by norm_num)] using ht

end Distribution

end
end
end Residues
