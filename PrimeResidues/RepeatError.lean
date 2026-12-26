module

public import PrimeResidues.FixedList
public import PrimeResidues.TwoEqualities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The excess from counting repeated cycles more than once -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

variable {p r : Pair}

def twice (p r : Pair) (t : Pos → L) := p ≠ r ∧ hit p t ∧ hit r t

def signed (p : Pair) (τ : I → L) (B : Matrix I I ℝ) :=
  ∑ v : Pos → I, if hit p (τ ∘ v) then weight B v else 0

def overlap (p r : Pair) (τ : I → L) (B : Matrix I I ℝ) :=
  ∑ v : Pos → I, if twice p r (τ ∘ v) then |weight B v| else 0

def distinct (τ : I → L) (B : Matrix I I ℝ) :=
  ∑ v : Pos → I, if Function.Injective (τ ∘ v) then weight B v else 0

omit [DecidableEq I] in
theorem overlap_le (h : Control τ B K R) (p r : Pair) :
    overlap p r τ B ≤ K^15 / R := by
  have hr := h.rpos
  have hk := h.kpos
  by_cases hp : p = r
  · subst r
    simp only [overlap,twice,ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero]
    positivity
  have he : overlap p r τ B = ∑ t ∈ double L p r,
      ∑ v with τ ∘ v = t, |weight B v| := by
    unfold overlap
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_ite_eq]
    simp [double,twice,hp]
  rw [he]
  refine (sum_le_sum (fun t _ ↦ fixed_list h t)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((double L p r).card:ℝ) ≤ (K*R)^6 :=
    le_trans (by exact_mod_cast double_count L hp :
      ((double L p r).card:ℝ) ≤ (Fintype.card L:ℝ)^6)
      (pow_le_pow_left₀ (by positivity) h.many 6)
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

omit [Fintype L] [DecidableEq L] in
theorem some_hit (t : Pos → L) (ht : ¬ Function.Injective t) : ∃ p, hit p t := by
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i,j,he,hn⟩ := ht
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨⟨(i,j),h⟩,he⟩
  · exact ⟨⟨(j,i),h⟩,he.symm⟩

omit [Fintype L] in
theorem account (w : ℝ) (t : Pos → L) :
    w ≤ (if Function.Injective t then w else 0) +
      (∑ p : Pair, if hit p t then w else 0) +
      ∑ p : Pair, ∑ r : Pair, if twice p r t then |w| else 0 := by
  rw [add_assoc,←sum_add_distrib]
  let term (p : Pair) := (if hit p t then w else 0) +
    ∑ r : Pair, if twice p r t then |w| else 0
  have hn (p : Pair) : 0 ≤ ∑ r : Pair, if twice p r t then |w| else 0 :=
    sum_nonneg (fun _ _ ↦ by split <;> simp)
  split
  · rename_i h
    apply le_add_of_nonneg_right
    refine sum_nonneg fun p _ ↦ ?_
    have he : ¬ hit p t := fun ht ↦ p.property.ne (h ht)
    rw [ite_eq_right he,zero_add]
    exact hn p
  · rename_i h
    rw [zero_add]
    obtain ⟨r,hr⟩ := some_hit t h
    have hl : w ≤ term r := by
      unfold term; rw [ite_eq_left hr]; exact le_add_of_nonneg_right (hn _)
    change w ≤ ∑ p, term p
    rw [←add_sum_erase _ term (mem_univ r)]
    refine hl.trans (le_add_of_nonneg_right (sum_nonneg ?_))
    intro p hm
    have hp := (mem_erase.mp hm).1
    unfold term
    split
    · rename_i ht
      have hh := single_le_sum (s:=univ) (f:=fun a ↦ if twice p a t then |w| else 0)
        (fun _ _ ↦ by split <;> simp) (mem_univ r)
      rw [ite_eq_left (show twice p r t from ⟨hp,ht,hr⟩)] at hh
      linarith [neg_le_abs w]
    · rw [zero_add]; exact hn _


omit [Fintype L] in
theorem accounting (τ : I → L) (B : Matrix I I ℝ) :
    (B^8).trace ≤ distinct τ B + (∑ p, signed p τ B) + ∑ p, ∑ r, overlap p r τ B := by
  rw [trace_eight]
  refine (sum_le_sum (fun v _ ↦ account (weight B v) (τ ∘ v))).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib]
  unfold distinct signed overlap
  congr 1
  · rw [sum_comm (s:=univ) (t:=univ (α:=Pair))]
  · rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_comm

theorem trace_budget (h : Control τ B K R) (ha : 0 ≤ a)
    (hs : ∀ p : Pair, signed p τ B ≤ a) :
    (B^8).trace ≤ distinct τ B + 64*a + 4096*(K^15/R) := by
  have hr := h.rpos
  have hk := h.kpos
  have hp : (Fintype.card Pair:ℝ) ≤ 64 := by exact_mod_cast pairs_le
  refine (accounting τ B).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine (sum_le_sum (fun p _ ↦ hs p)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hp ha
  · refine (sum_le_sum (fun p _ ↦ sum_le_sum (fun r _ ↦ overlap_le h p r))).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_self_le_mul_self (by positivity) hp).trans_eq
      (by norm_num)) (by positivity)

end Repeats

end
end
end Residues
