module

public import PrimeResidues.RowControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute path cost with eight fixed labels -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

def tagged (τ : I → L) (B : Matrix I I ℝ) (t : Pos → L) (j : Pos) :=
  Matrix.of (fun a b ↦ if τ b = t (j+1) then |B a b| else 0)

omit [Fintype L] [Fintype I] [DecidableEq I] in
theorem tagged_cycle (τ : I → L) (B : Matrix I I ℝ) (t : Pos → L) (v : Pos → I) :
    cycle (tagged τ B t) v = if τ ∘ v = t then |weight B v| else 0 := by
  by_cases h : τ ∘ v = t
  · rw [ite_eq_left h]
    unfold weight cycle
    rw [Finset.abs_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    exact ite_eq_left (congrFun h (j+1))
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    unfold cycle
    apply prod_eq_zero (mem_univ (i-1))
    simp [tagged,show τ (v i) ≠ t i from hi]

omit [DecidableEq I] [Fintype L] in
theorem tagged_rows (h : LocalRows τ B a) (t : Pos → L) (j : Pos) :
    Rows (tagged τ B t j) a := by
  intro i
  simp only [tagged,Matrix.of_apply,apply_ite abs,abs_abs,abs_zero,←sum_filter]
  exact h i _

omit [DecidableEq I] in
theorem product_rows {M : Pos → Matrix I I ℝ} (ha : 0 ≤ a) (h : ∀ i, Rows (M i) a) :
    Rows (product8 M) (a^8) := by
  have he := (h 0).mul (by positivity : 0 ≤ a^7) (D:=M 1 *
    (M 2 * (M 3 * (M 4 * (M 5 * (M 6 * M 7))))))
  unfold product8
  suffices hh : Rows (M 1 * (M 2 * (M 3 * (M 4 * (M 5 * (M 6 * M 7)))))) (a^7) by
    rw [pow_succ' a 7]; exact he hh
  rw [pow_succ' a 6,pow_succ' a 5,pow_succ' a 4,pow_succ' a 3,
    pow_succ' a 2,pow_succ' a 1,pow_one]
  exact (h 1).mul (by positivity) ((h 2).mul (by positivity) ((h 3).mul (by positivity)
    ((h 4).mul (by positivity) ((h 5).mul (by positivity) ((h 6).mul ha (h 7))))))

omit [DecidableEq I] [Fintype L] in
theorem tagged_zero (t : Pos → L) {i : I} (hi : τ i ≠ t 0) :
    product8 (tagged τ B t) i i = 0 := by
  have he (j) : tagged τ B t 7 j i = 0 :=
    ite_eq_right (show τ i ≠ t (7+1) from hi)
  unfold product8
  simp only [Matrix.mul_apply,he,mul_zero,sum_const_zero]

omit [DecidableEq I] in
theorem fixed_list (h : Control τ B K R) (t : Pos → L) :
    (∑ v with τ ∘ v = t, |weight B v|) ≤ K*R*(K/R)^8 := by
  have hr := h.rpos
  have hk := h.kpos
  have he := eight (tagged τ B t)
  simp_rw [tagged_cycle,←sum_filter] at he
  rw [←he,trace]
  let M := product8 (tagged τ B t)
  have he' : (∑ i, M i i) = ∑ i ∈ block τ (t 0), M i i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi hx
    exact tagged_zero t (fun h ↦ hx (mem_filter.mpr ⟨hi,h⟩))
  have hm : Rows M ((K/R)^8) := product_rows (by positivity) (tagged_rows h.localBound t)
  change ∑ i, M i i ≤ _
  rw [he']
  refine (sum_le_sum (fun i _ ↦ (le_abs_self _).trans (hm.entry i i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.size _) (by positivity)


end Repeats

end
end
end Residues
