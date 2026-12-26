module

public import PrimeResidues.CompleteSixth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the maximal prefix without a logarithmic loss -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

theorem power_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^6 ≤ 16^6*a^6 + 2*b^6 := by
  by_cases h : b ≤ 15*a
  · have he := pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 16*a by linarith) 6
    rw [mul_pow] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have he := pow_le_pow_left₀ (add_nonneg ha hb)
    (show a+b ≤ 16/15*b by linarith) 6
  rw [mul_pow] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (by norm_num : (16/15:ℝ)^6 ≤ 2)
    (by positivity)).trans (le_add_of_nonneg_left (by positivity)))

variable [NeZero D]

def pref (n : ℕ) (b y : ZMod D) := (Iic n).sup' nonempty_Iic fun k ↦ ‖partialSum k b y‖

theorem pref_exists (n : ℕ) (b y : ZMod D) :
    ∃ k ≤ n, pref n b y = ‖partialSum k b y‖ := by
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup' (s:=Iic n) nonempty_Iic
    (fun k ↦ ‖partialSum k b y‖)
  exact ⟨k,mem_Iic.mp hk,he⟩

theorem le_pref (hk : k ≤ n) (b y : ZMod D) :
    ‖partialSum k b y‖ ≤ pref n b y :=
  le_sup' (s:=Iic n) (fun k ↦ ‖partialSum k b y‖) (mem_Iic.mpr hk)

theorem pref_nonneg (n : ℕ) (b y : ZMod D) : 0 ≤ pref n b y :=
  (norm_nonneg _).trans (le_pref le_rfl _ _)

theorem partial_add (n m : ℕ) (b y : ZMod D) :
    partialSum (n+m) b y = partialSum n b y + partialSum m b (y+n) := by
  simp only [partialSum,sum_range_add,Nat.cast_add,add_assoc]

theorem pref_interval (b y : ZMod D) (hm : m ≤ n) (hk : k ≤ n) :
    ‖∑ x ∈ Ico m k, g b (y+x)‖ ≤ 2*pref n b y := by
  by_cases he : m ≤ k
  · rw [sum_Ico_eq_sub _ he,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (le_pref hk b y) (le_pref hm b y))
  rw [Ico_eq_empty_of_le (not_le.mp he).le,sum_empty,norm_zero]
  exact mul_nonneg (by norm_num) (pref_nonneg ..)

theorem prefix_six (m k : ℕ) (b y : ZMod D) :
    pref (m+k) b y ^ 6 ≤ pref m b y ^ 6 +
      16^6 * ‖partialSum m b y‖^6 + 2*pref k b (y+m)^6 := by
  obtain ⟨j,hj,he⟩ := pref_exists (m+k) b y
  rw [he]
  by_cases h : j ≤ m
  · have hh := pow_le_pow_left₀ (norm_nonneg _) (le_pref h b y) 6
    exact (hh.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  rw [show j = m+(j-m) by omega,partial_add,add_assoc]
  have hi := (norm_add_le ..).trans (add_le_add_right
    (le_pref (show j-m ≤ k by omega) b (y+m)) ‖partialSum m b y‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 6).trans
    ((power_split (norm_nonneg _) (pref_nonneg ..)).trans
      (le_add_of_nonneg_left (by positivity)))

def maximal (D n : ℕ) [NeZero D] :=
  ∑ b : ZMod D, ∑ y : ZMod D, pref n b y ^ 6

theorem maximal_step (D m k : ℕ) [NeZero D] :
    maximal D (m+k) ≤ maximal D m + 16^6*moment D m + 2*maximal D k := by
  unfold maximal moment
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  have hi : ∑ y : ZMod D, pref k b (y+m)^6 = ∑ y : ZMod D, pref k b y^6 :=
    Equiv.sum_comp (Equiv.addRight (m:ZMod D)) (fun y ↦ pref k b y^6)
  rw [←hi,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun y _ ↦ prefix_six m k b y

theorem maximal_small (D : ℕ) [NeZero D] (hn : n ≤ 1) : maximal D n ≤ moment D n := by
  refine sum_le_sum fun b _ ↦ sum_le_sum fun y _ ↦ ?_
  obtain ⟨k,hk,he⟩ := pref_exists n b y
  rw [he]
  by_cases h : k = n
  · rw [h]
  rw [show k = 0 by omega,partialSum,range_zero,sum_empty,norm_zero,zero_pow (by decide : 6 ≠ 0)]
  positivity

end Moving

end
end
end Residues
