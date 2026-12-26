module

public import PrimeResidues.Seed
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sixth-power inequality from a uniform collision bound for each row -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {ι κ J : Type*} {T : Finset ι} {I : Finset κ}
variable {ψ : ι → κ → J} {F : J → ℝ} {K : ℝ}

theorem power_mean_three {f : κ → ℝ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, f i)^3 ≤ (I.card:ℝ)^2 * ∑ i ∈ I, f i ^ 3 := by
  have he : (∑ i ∈ I, f i)^2 ≤ (I.card:ℝ) * ∑ i ∈ I, (f i)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1:ℝ)) f
  have hu := sum_sq_le_sum_mul_sum_of_sq_le_mul I (r:=fun i ↦ f i ^ 2)
    (g:=fun i ↦ f i ^ 3) hf (fun i hi ↦ pow_nonneg (hf i hi) _)
    (fun _ _ ↦ le_of_eq (by ring))
  rcases (sum_nonneg hf).eq_or_lt with h|h
  · rw [←h,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i hi ↦ pow_nonneg (hf i hi) 3)
  apply le_of_mul_le_mul_left _ h
  have hm := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow] at hm
  have hl := hm.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  linear_combination hl

theorem weighted_six {f v : κ → ℝ} (hf : ∀ i ∈ I, 0 ≤ f i)
    (hv : ∀ i ∈ I, 0 < v i) (h : ∑ i ∈ I, v i ≤ K) :
    (∑ i ∈ I, f i)^6 ≤ (I.card:ℝ)^4 * K * ∑ i ∈ I, (f i)^6/v i := by
  have h₀ (i) (hi : i ∈ I) : 0 ≤ f i ^ 6 / v i :=
    div_nonneg (by positivity) (hv i hi).le
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul I (r:=fun i ↦ f i ^ 3)
    (fun i hi ↦ (hv i hi).le) h₀ (fun i hi ↦ le_of_eq (by
      rw [mul_div_cancel₀ _ (hv i hi).ne',←pow_mul]))
  have hk := hh.trans (mul_le_mul_of_nonneg_right h (sum_nonneg h₀))
  have hp := pow_le_pow_left₀ (pow_nonneg (sum_nonneg hf) _)
    (power_mean_three hf) 2
  rw [←pow_mul,mul_pow,←pow_mul] at hp
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hk (by positivity))

variable [DecidableEq J]

def multiplicities (T : Finset ι) (I : Finset κ) (ψ : ι → κ → J) (z : J) : ℝ :=
  ((T ×ˢ I).filter fun p ↦ ψ p.1 p.2 = z).card

theorem weight_pos {x : ι} {i : κ} (hx : x ∈ T) (hi : i ∈ I) :
    0 < multiplicities T I ψ (ψ x i) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨(x,i),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hi⟩,rfl⟩⟩)


variable [Fintype J]

theorem total_weight (T : Finset ι) (I : Finset κ) (ψ : ι → κ → J) (F : J → ℝ) :
    ∑ x ∈ T, ∑ i ∈ I, F (ψ x i)^6 / multiplicities T I ψ (ψ x i) ≤
      ∑ z : J, F z^6 := by
  rw [←sum_product' (f:=fun x i ↦ F (ψ x i)^6 / multiplicities T I ψ (ψ x i))]
  rw [←sum_fiberwise (T ×ˢ I) (fun p ↦ ψ p.1 p.2)]
  refine sum_le_sum fun z _ ↦ ?_
  have he (p) (hp : p ∈ (T ×ˢ I).filter fun p ↦ ψ p.1 p.2 = z) :
      F (ψ p.1 p.2)^6 / multiplicities T I ψ (ψ p.1 p.2) =
        F z^6 / multiplicities T I ψ z := by rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  change multiplicities T I ψ z * _ ≤ _
  by_cases h : multiplicities T I ψ z = 0
  · rw [h,zero_mul]
    positivity
  rw [mul_div_cancel₀ _ h]

theorem row_six (hF : ∀ z, 0 ≤ F z) (hK : 0 ≤ K)
    (h : ∀ x ∈ T, ∑ i ∈ I, multiplicities T I ψ (ψ x i) ≤ K) :
    ∑ x ∈ T, (∑ i ∈ I, F (ψ x i))^6 ≤ (I.card:ℝ)^4*K*∑ z : J, F z^6 := by
  have he (x) (hx : x ∈ T) := weighted_six (I:=I)
    (f:=fun i ↦ F (ψ x i)) (fun _ _ ↦ hF _)
    (v:=fun i ↦ multiplicities T I ψ (ψ x i))
    (fun _ hi ↦ weight_pos hx hi) (h x hx)
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (total_weight T I ψ F) (by positivity)

end Moving

end
end
end Residues
