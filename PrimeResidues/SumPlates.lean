module

public import PrimeResidues.AllDyads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic summation with a truncated last plate -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Aggregate

open PrimePairs Hyperbola Transfer Distribution Omitted Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ : ℝ} {I J : Set ℝ}

theorem doubling_sum (f : ℕ → ℝ) (hu : 0 ≤ U) :
    ∑ n ∈ Icc 1 ⌊2*U⌋₊, f n = (∑ n ∈ Icc 1 ⌊U⌋₊, f n) +
      ∑ n ∈ dyad U, f n := by
  have he (k : ℕ) : Icc 1 k = Ioc 0 k := Icc_succ_left_eq_Ioc 0 k
  rw [he,he,dyad,sum_Ioc_consecutive f (Nat.zero_le _)
    (Nat.floor_mono (by linarith : U ≤ 2*U))]

theorem prefix_mono {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n) (hw : U ≤ W) :
    ∑ n ∈ Icc 1 ⌊U⌋₊, f n ≤ ∑ n ∈ Icc 1 ⌊W⌋₊, f n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hw))
    (fun n hn _ => hf n (mem_Icc.mp hn).1)

theorem sum_plates {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (hu : 0 < U) (hk : 0 ≤ K) (hw : W ≤ scale U n)
    (h : ∀ Q : ℝ, U ≤ Q → Q < W → ∑ m ∈ dyad Q, f m ≤ K) :
    ∑ m ∈ Icc 1 ⌊W⌋₊, f m ≤ (∑ m ∈ Icc 1 ⌊U⌋₊, f m) + n*K := by
  induction n generalizing W with
  | zero =>
    simp only [scale,pow_zero,mul_one] at hw
    simpa only [Nat.cast_zero,zero_mul,add_zero] using prefix_mono hf hw
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    rcases le_or_gt W (scale U n) with he | he
    · exact (ih he h).trans (le_add_of_nonneg_right hk)
    · have he' : W ≤ 2*scale U n := hw.trans_eq (by unfold scale; ring)
      refine (prefix_mono hf he').trans ?_
      have hl := scale_lower hu.le n
      rw [doubling_sum f (hu.le.trans hl)]
      exact add_le_add (ih le_rfl (fun Q hl' hr => h Q hl' (hr.trans he))) (h _ hl he)

def steps (X B : ℝ) := depth (exp B * (log X)^10)

theorem steps_cover (hx : 1 < X) (B : ℝ) : X * exp B ≤ scale (initial X) (steps X B) := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  unfold scale steps initial
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (depth_covers (by positivity : 0 < exp B * (log X)^10)) (by positivity))
  field_simp

theorem steps_le (hl : 1 ≤ log X) (he : 1 ≤ log (log X)) (hb : 0 ≤ B) :
    (steps X B:ℝ) ≤ 21*(B+log (log X)) := by
  have hp := zero_lt_one.trans_le hl
  have hw := depth_count (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hb)
    (one_le_pow₀ (n:=10) hl))
  rw [log_mul (by positivity) (by positivity),log_exp,Real.log_pow] at hw
  norm_num at hw
  unfold steps
  linarith


end Aggregate

end
end
end Residues
