module

public import PrimeResidues.DiagonalProduct
public import PrimeResidues.TraceSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using absolute row bounds on the short side of a repeated cycle -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

omit [DecidableEq I] [Fintype L] in
theorem block_swap (τ : I → L) (f : I → I → ℝ) :
    ∑ i, ∑ j ∈ block τ (τ i), f i j = ∑ i, ∑ j ∈ block τ (τ i), f j i := by
  simp only [block,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [eq_comm]

omit [DecidableEq I] [Fintype L] in
theorem short_side (ha : LocalRows τ A a) (hs : Aᵀ = A)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hd : ∀ i j, |D j i| ≤ f i + f j) :
    meet τ A D ≤ 2*a*(∑ i, f i) := by
  have he (i j : I) : A i j * D j i ≤ |A i j| * f i + |A i j| * f j := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,←mul_add]
    exact mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _)
  have he' : (∑ i, ∑ j ∈ block τ (τ i), |A i j| * f i) ≤ a * (∑ i, f i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (ha _ _) (hf i)
  have hh (i j : I) : A j i = A i j := by rw [←Matrix.transpose_apply A i j,hs]
  unfold meet
  refine (sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ he i j))).trans ?_
  simp only [sum_add_distrib]
  rw [block_swap τ (fun i j ↦ |A i j| * f j)]
  have he'' : (∑ i, ∑ j ∈ block τ (τ i), |A j i| * f i) ≤ a * (∑ i, f i) := by
    refine le_trans (le_of_eq ?_) he'
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hh i j]
  linarith

def budget (B : Matrix I I ℝ) (i : I) := (B^4) i i + (B^6) i i

theorem long_side (hb : Bᵀ = B) (hk : k = 4 ∨ k = 5 ∨ k = 6) (i j : I) :
    |(B^k) j i| ≤ budget B i + budget B j := by
  have h4 (x : I) : (B^4) x x ≤ budget B x :=
    le_add_of_nonneg_right (even_nonneg hb 3 x)
  have h6 (x : I) : (B^6) x x ≤ budget B x :=
    le_add_of_nonneg_left (even_nonneg hb 2 x)
  rw [add_comm (budget B i)]
  rcases hk with rfl | rfl | rfl
  · exact (gram_bound hb 2 2 j i).trans (add_le_add (h4 j) (h4 i))
  · exact (gram_bound hb 2 3 j i).trans (add_le_add (h4 j) (h6 i))
  · exact (gram_bound hb 3 3 j i).trans (add_le_add (h6 j) (h6 i))

theorem signed_le (h : Control τ B K R) (p : Pair) :
    signed p τ B ≤ 2*(K^7/R)*((B^4).trace + (B^6).trace) := by
  obtain ⟨k,hk,he⟩ := meet_gap τ B p
  have hr := h.rpos
  have hc := h.kpos
  rw [he]
  rcases k with _ | k
  · omega
  by_cases hk' : k = 0
  · subst k
    rw [Nat.zero_add,pow_one,meet]
    have hz (i) (j) (hj : j ∈ block τ (τ i)) : B i j * (B^(8-1)) j i = 0 := by
      rw [h.vanish i j (mem_filter.mp hj).2.symm,zero_mul]
    rw [sum_eq_zero (fun i _ ↦ sum_eq_zero (hz i))]
    have h4 : 0 ≤ (B^4).trace := trace_nonneg h.symm 2
    have h6 : 0 ≤ (B^6).trace := trace_nonneg h.symm 3
    positivity
  have hy : (B^(k+1))ᵀ = B^(k+1) := by rw [Matrix.transpose_pow,h.symm]
  have hf (i : I) : 0 ≤ budget B i :=
    add_nonneg (even_nonneg h.symm 2 i) (even_nonneg h.symm 3 i)
  have hh : 8-(k+1) = 4 ∨ 8-(k+1) = 5 ∨ 8-(k+1) = 6 := by omega
  refine (short_side (h.short (by omega)) hy hf (long_side h.symm hh)).trans_eq ?_
  rw [show (∑ i, budget B i) = (B^4).trace + (B^6).trace from sum_add_distrib]


end Repeats

end
end
end Residues
