module

public import PrimeResidues.ShortSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The repeated-list inequality at each fibre, without spectral calculus -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

def errorC (K : ℝ) := 4096*K^17 + 8192*K^15

theorem errorC_nonneg (hk : 0 ≤ K) : 0 ≤ errorC K := by unfold errorC; positivity

theorem budget_numeric (hk : 1 ≤ K) (hr : 1 ≤ R) :
    128*K^7/R ≤ (16*K^4/√R)^2 / 2 := by
  have hr' := zero_lt_one.trans_le hr
  rw [div_pow,sq_sqrt hr'.le]
  have h := pow_le_pow_right₀ hk (show 7 ≤ 8 by decide)
  field_simp
  linarith

theorem trace_cost (hk : 1 ≤ K) (hr : 1 ≤ R) :
    (16*K^4/√R)^3*(K^5*R) + 8192*(K^15/R) ≤ errorC K/√R := by
  have hr' := zero_lt_one.trans_le hr
  have hk' := zero_lt_one.trans_le hk
  have he : (16*K^4/√R)^3*(K^5*R) = 4096*K^17/√R := by
    rw [div_pow,show (√R)^3 = R*√R by rw [pow_succ,sq_sqrt hr'.le]]
    field_simp
    norm_num
  unfold errorC
  rw [he,add_div]
  refine add_le_add le_rfl ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (sqrt_pos_of_pos hr')
    ((sqrt_le_iff).mpr ⟨hr'.le,by nlinarith⟩)

theorem at_point (h : Control τ B K R) (hR : (16*K^4)^2 ≤ R) :
    (B^8).trace ≤ 2*distinct τ B + errorC K/√R := by
  let a := 16*K^4/√R
  let u := (B^4).trace + (B^6).trace
  have hr := h.rpos
  have hk := h.kpos
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_one (by positivity)]
    exact le_sqrt_of_sq_le hR
  have hu : 0 ≤ u := add_nonneg (trace_nonneg h.symm 2) (trace_nonneg h.symm 3)
  have he := trace_budget h (by positivity : 0 ≤ 2*(K^7/R)*u) (signed_le h)
  have hh : 64*(2*(K^7/R)*u) ≤ a^2/2*u := by
    rw [show 64*(2*(K^7/R)*u) = (128*K^7/R)*u by ring]
    exact mul_le_mul_of_nonneg_right (budget_numeric h.base h.scale) hu
  have hi : a^2*u ≤ a^3*(K^5*R) + (B^8).trace :=
    (combined h.symm ha ha').trans (add_le_add (mul_le_mul_of_nonneg_left
      (trace_two h) (by positivity)) le_rfl)
  have ht : a^3*(K^5*R) + 8192*(K^15/R) ≤ errorC K/√R := trace_cost h.base h.scale
  linarith


theorem average {W : Type*} [Fintype W] {J : W → Type*}
    [∀ w, Fintype (J w)] [∀ w, DecidableEq (J w)]
    (t : ∀ w, J w → L) (M : ∀ w, Matrix (J w) (J w) ℝ)
    (h : ∀ w, Control (t w) (M w) K R) (hR : (16*K^4)^2 ≤ R)
    (hk : 0 ≤ K) {Q : ℝ} (hq : 0 < Q) (hc : (Fintype.card W:ℝ) ≤ Q) :
    (∑ w, ((M w)^8).trace) / Q ≤
      2 * |(∑ w, distinct (t w) (M w)) / Q| + errorC K/√R := by
  have he := sum_le_sum (s:=univ) (fun w _ ↦ at_point (h w) hR)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  refine (div_le_div_of_nonneg_right he hq.le).trans ?_
  rw [add_div,mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) ?_
  rw [div_le_iff₀ hq,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (div_nonneg (errorC_nonneg hk) (sqrt_nonneg _))

end Repeats

end
end
end Residues
