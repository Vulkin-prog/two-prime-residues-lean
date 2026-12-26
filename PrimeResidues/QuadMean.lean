module

public import PrimeResidues.QuadSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eighth-power averaging for quadratic forms of varying dimension -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

variable {f : I → ℝ} {z : I → ℂ} {X Y : ℝ}
open scoped ComplexConjugate

variable {W : Type*} [Fintype W] {J : W → Type*} [∀ w, Fintype (J w)] [∀ w, DecidableEq (J w)]
variable {M : ∀ w, Matrix (J w) (J w) ℝ} {Q : ℝ}

theorem cs_sum (hc : (Fintype.card W:ℝ) ≤ Q) (g : W → ℝ) :
    (∑ w, g w)^2 ≤ Q * ∑ w, g w ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : W ↦ (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem eighth_sum (hc : (Fintype.card W:ℝ) ≤ Q) (g : W → ℝ) :
    (∑ w, g w)^8 ≤ Q^7 * ∑ w, g w ^ 8 := by
  have h0 := (Nat.cast_nonneg _).trans hc
  have h4 : (∑ w, g w)^4 ≤ Q^3 * ∑ w, g w ^ 4 := by
    have hh := cs_sum hc (fun w ↦ g w ^ 2)
    simp only [←pow_mul] at hh
    rw [show (∑ w, g w)^4 = ((∑ w, g w)^2)^2 by ring]
    refine (pow_le_pow_left₀ (sq_nonneg _) (cs_sum hc g) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by norm_num;ring)
  have hh := cs_sum hc (fun w ↦ g w ^ 4)
  simp only [←pow_mul] at hh
  rw [show (∑ w, g w)^8 = ((∑ w, g w)^4)^2 by ring]
  refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by norm_num;ring)

theorem quad_mean (hc : (Fintype.card W:ℝ) ≤ Q) (hq : 0 < Q)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hm : ∀ w, (M w)ᵀ = M w)
    (hsize : ∀ w, (Fintype.card (J w):ℝ) ≤ X)
    (htrace : (∑ w, ((M w)^8).trace)/Q ≤ Y^8)
    {g : ∀ w, J w → ℝ} (hg : ∀ w i, |g w i| ≤ 1) :
    (∑ w, |quad (M w) (g w)|) ≤ Q * X * Y := by
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by positivity)
  refine (eighth_sum hc _).trans ?_
  have he := sum_le_sum (s:=univ) (fun w _ ↦ quad_uniform (hm w) (hg w) (hsize w))
  rw [←mul_sum] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mp htrace)
    (by positivity))
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)


end Repeats

end
end
end Residues
