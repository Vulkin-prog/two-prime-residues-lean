module

public import PrimeResidues.LogWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local factors with the first power removed on the selection interval -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def invPhi (n : ℕ) := (n.totient:ℝ)⁻¹

theorem invPhi_nonneg (n : ℕ) : 0 ≤ invPhi n := by unfold invPhi; positivity

theorem invPhi_mul (h : n.Coprime m) : invPhi (n*m) = invPhi n * invPhi m := by
  simp only [invPhi,Nat.totient_mul h,Nat.cast_mul,mul_inv]

theorem invPhi_succ (hp : p.Prime) (k : ℕ) :
    invPhi (p^(k+1)) = 1 / ((p:ℝ)^k * (p-1:ℝ)) := by
  rw [invPhi,Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub hp.pos,Nat.cast_one,one_div]

theorem invPhi_tail (hp : p.Prime) (N : ℕ) :
    ∑ k ∈ range N, invPhi (p^(k+1+1)) ≤ 4 / (p:ℝ)^2 := by
  have ht : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp₁ : 0 < (p:ℝ) - 1 := by linarith
  let f (k : ℕ) := 1 / ((p:ℝ)^k * ((p:ℝ)-1)^2)
  have he (k : ℕ) : invPhi (p^(k+1+1)) = f k - f (k+1) := by
    rw [invPhi_succ hp]
    unfold f
    rw [pow_succ]
    field_simp
  simp_rw [he]
  rw [sum_range_sub']
  refine (sub_le_self _ (by unfold f; positivity)).trans ?_
  unfold f
  rw [pow_zero,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3*(p:ℝ)-2 by linarith)]

theorem invPhi_prime (hp : p.Prime) :
    invPhi p ≤ (p:ℝ)⁻¹ + 2/(p:ℝ)^2 := by
  have ht : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp₁ : 0 < (p:ℝ) - 1 := by linarith
  have he := invPhi_succ hp 0
  rw [pow_zero,one_mul,zero_add,pow_one] at he
  rw [he]
  field_simp
  linarith

def allowed (U P : ℝ) (p k : ℕ) : Prop := (U < p ∧ (p:ℝ) ≤ P) → k ≠ 1

def factor (U P : ℝ) (p : ℕ) : ℝ :=
  1 + (if U < p ∧ (p:ℝ) ≤ P then 0 else (p:ℝ)⁻¹) + 6/(p:ℝ)^2

theorem factor_nonneg (U P : ℝ) (p : ℕ) : 0 ≤ factor U P p := by
  unfold factor; split <;> positivity

def powers (U P : ℝ) (p N : ℕ) := (range (N+2)).filter (allowed U P p)


theorem power_mass (U P : ℝ) (hp : p.Prime) (N : ℕ) :
    ∑ k ∈ powers U P p N, invPhi (p^k) ≤ factor U P p := by
  rw [powers,sum_filter,sum_range_succ',sum_range_succ']
  have ht (k : ℕ) : allowed U P p (k+1+1) := fun _ ↦ by omega
  have hz : allowed U P p 0 := fun _ ↦ by decide
  have ho : allowed U P p 1 ↔ ¬ (U < p ∧ (p:ℝ) ≤ P) := by simp [allowed]
  have hi : invPhi 1 = 1 := by simp [invPhi]
  simp only [ht,hz,↓reduceIte,pow_zero,hi,zero_add,pow_one,ho,factor]
  by_cases h : U < p ∧ (p:ℝ) ≤ P
  · rw [ite_eq_right (not_not.mpr h),ite_eq_left h]
    have he := invPhi_tail hp N
    simp only [div_eq_mul_inv] at he ⊢
    linarith [show 0 ≤ ((p:ℝ)^2)⁻¹ by positivity]
  · rw [ite_eq_left h,ite_eq_right h]
    have he := invPhi_tail hp N
    have hm := invPhi_prime hp
    simp only [div_eq_mul_inv] at he hm ⊢
    linarith

end Omitted

end
end
end Residues
