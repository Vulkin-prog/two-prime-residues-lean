module

public import PrimeResidues.QuadMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real parts and the cost of the block diagonal -/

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

def form (B : Matrix I I ℝ) (z : I → ℂ) :=
  ∑ i, ∑ j, B i j * (conj (z i) * z j).re

omit [DecidableEq I] in
theorem split_form (B : Matrix I I ℝ) (z : I → ℂ) :
    form B z = quad B (fun i ↦ (z i).re) + quad B (fun i ↦ (z i).im) := by
  simp only [form,quad,act,mul_sum,←sum_add_distrib,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq I] in
theorem form_diff (h : Rows (A-B) a) (ha : 0 ≤ a)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hx : (Fintype.card I:ℝ) ≤ X) :
    form A z ≤ form B z + X*a := by
  rw [←sub_le_iff_le_add',form,form,←sum_sub_distrib]
  have hi (i j : I) : A i j * (conj (z i) * z j).re - B i j * (conj (z i) * z j).re ≤
      |(A-B) i j| := by
    rw [←sub_mul,Matrix.sub_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hz _)
  have he (i : I) := (sum_le_sum (s:=univ) (fun j _ ↦ hi i j)).trans (h i)
  simp_rw [←sum_sub_distrib]
  refine (sum_le_sum (fun i _ ↦ he i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hx ha

theorem form_mean (hc : (Fintype.card W:ℝ) ≤ Q) (hq : 0 < Q)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hm : ∀ w, (M w)ᵀ = M w)
    (hsize : ∀ w, (Fintype.card (J w):ℝ) ≤ X)
    (htrace : (∑ w, ((M w)^8).trace)/Q ≤ Y^8)
    {g : ∀ w, J w → ℂ} (hg : ∀ w i, ‖g w i‖ ≤ 1) :
    (∑ w, form (M w) (g w)) ≤ 2*Q*X*Y := by
  have he {f : ∀ w, J w → ℝ} (hf : ∀ w i, |f w i| ≤ 1) :
      ∑ w, quad (M w) (f w) ≤ Q*X*Y :=
    (sum_le_sum (fun _ _ ↦ le_abs_self _)).trans (quad_mean hc hq hx hy hm hsize htrace hf)
  simp_rw [split_form,sum_add_distrib]
  exact (add_le_add (he (f:=fun w i ↦ (g w i).re)
    (fun w i ↦ (Complex.abs_re_le_norm _).trans (hg w i)))
    (he (f:=fun w i ↦ (g w i).im)
    (fun w i ↦ (Complex.abs_im_le_norm _).trans (hg w i)))).trans_eq (by ring)


end Repeats

end
end
end Residues
