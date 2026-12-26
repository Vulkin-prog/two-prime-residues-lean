module

public import PrimeResidues.EightEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symmetric block matrices with absolute row estimates -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

def block (τ : I → L) (l : L) := univ.filter (fun i ↦ τ i = l)

def Rows (A : Matrix I I ℝ) (b : ℝ) := ∀ i, ∑ j, |A i j| ≤ b

def LocalRows (τ : I → L) (A : Matrix I I ℝ) (a : ℝ) :=
  ∀ i l, ∑ j ∈ block τ l, |A i j| ≤ a

structure Control (τ : I → L) (B : Matrix I I ℝ) (K R : ℝ) : Prop where
  scale : 1 ≤ R
  base : 1 ≤ K
  symm : Bᵀ = B
  vanish : ∀ i j, τ i = τ j → B i j = 0
  many : (Fintype.card L:ℝ) ≤ K*R
  size : ∀ l, ((block τ l).card:ℝ) ≤ K*R
  localBound : LocalRows τ B (K/R)

omit [DecidableEq I] [Fintype L] in
theorem LocalRows.entry (ha : LocalRows τ A a) (i j : I) : |A i j| ≤ a := by
  refine le_trans ?_ (ha i (τ j))
  exact single_le_sum (f:=fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
    (show j ∈ block τ (τ j) by simp [block])

omit [DecidableEq I] in
theorem grouped (τ : I → L) (f : I → ℝ) :
    ∑ i, f i = ∑ l, ∑ i ∈ block τ l, f i :=
  (sum_fiberwise_of_maps_to (g:=τ) (t:=univ) (fun i _ ↦ mem_univ (τ i)) f).symm

omit [DecidableEq I] in
theorem Control.rpos (h : Control τ B K R) : 0 < R := zero_lt_one.trans_le h.scale
omit [DecidableEq I] in
theorem Control.kpos (h : Control τ B K R) : 0 < K := zero_lt_one.trans_le h.base

omit [DecidableEq I] in
theorem Control.total (h : Control τ B K R) : Rows B (K^2) := by
  intro i
  have hr := h.rpos
  have hk := h.kpos
  rw [grouped τ]
  refine (sum_le_sum (fun l _ ↦ h.localBound i l)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.many (by positivity)).trans_eq (by field_simp)

omit [DecidableEq I] in
theorem Control.dimension (h : Control τ B K R) :
    (Fintype.card I:ℝ) ≤ (K*R)^2 := by
  have hk := h.kpos
  have hr := h.rpos
  have he := grouped τ (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at he
  rw [he,pow_two]
  refine (sum_le_sum (fun l _ ↦ h.size l)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.many (by positivity)


omit [DecidableEq I] in
theorem Rows.entry (ha : Rows A a) (i j : I) : |A i j| ≤ a :=
  (single_le_sum (f:=fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans (ha i)

omit [DecidableEq I] in
theorem Rows.restrict (ha : Rows A a) (hb : 0 ≤ b) (F : Finset I)
    (hd : ∀ i, ∑ j ∈ F, |D i j| ≤ b) (i : I) :
    ∑ j ∈ F, |(A*D) i j| ≤ a*b := by
  simp only [Matrix.mul_apply]
  refine (sum_le_sum (fun j _ ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hb)
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  simp only [abs_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)

omit [DecidableEq I] in
theorem Rows.mul (ha : Rows A a) (hb : 0 ≤ b) (hd : Rows D b) : Rows (A*D) (a*b) :=
  ha.restrict hb univ hd

omit [DecidableEq I] [Fintype L] in
theorem Rows.group (ha : Rows A a) (hb : 0 ≤ b) (hd : LocalRows τ D b) :
    LocalRows τ (A*D) (a*b) :=
  fun i l ↦ ha.restrict hb (block τ l) (fun j ↦ hd j l) i

theorem Control.short (h : Control τ B K R) (hk : k ≤ 3) :
    LocalRows τ (B^(k+1)) (K^7/R) := by
  have hp := h.kpos
  have hr := h.rpos
  have he (m : ℕ) : LocalRows τ (B^(m+1)) (K^(2*m+1)/R) := by
    induction m with
    | zero => simpa using h.localBound
    | succ m ih =>
      rw [pow_succ',show 2*(m+1)+1 = 2+(2*m+1) by omega,pow_add K,mul_div_assoc]
      exact h.total.group (by positivity) ih
  intro i l
  exact (he k i l).trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ h.base (by omega)) hr.le)

end Repeats

end
end
end Residues
