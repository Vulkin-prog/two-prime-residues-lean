module

public import PrimeResidues.StripCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partition of a logarithmic strip with one truncated interval -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Strip

open PrimePairs Hyperbola Transfer Distribution Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ y : ℝ} {I J : Set ℝ}

theorem upper_partition {f : Finset ℕ → ℝ} (hf : f ∅ = 0)
    (hg : ∀ S T : Finset ℕ, Disjoint S T → f (S ∪ T) ≤ f S + f T)
    (hx : 0 < X) (hy : 0 < Y) (hm : 0 < M) (hu : M ≤ X) (hk : 0 ≤ K)
    (hb : ∀ U V : ℝ, Y ≤ U → U ≤ V → V ≤ X → V/2 ≤ U → f (products X U V) ≤ K)
    (hn : M ≤ Y * 2^n) : f (products X Y M) ≤ n * K := by
  induction n generalizing M with
  | zero =>
    simp only [pow_zero,mul_one] at hn
    rw [products_empty hy.le hm.le hn,hf]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases le_or_gt M Y with he | he
    · rw [products_empty hy.le hm.le he,hf]
      positivity
    rcases le_total (M/2) Y with hl | hl
    · exact (hb Y M le_rfl he.le hu hl).trans (le_add_of_nonneg_left (by positivity))
    · have hp : 0 < M/2 := by positivity
      have h₁ : M/2 ≤ M := by linarith
      have h₂ : M/2 ≤ Y * 2^n := by rw [pow_succ] at hn; linarith
      rw [products_split hy.le hp.le hl h₁]
      exact (hg _ _ (products_disjoint hx hy.le hp.le h₁ hu)).trans (add_le_add
        (ih hp (h₁.trans hu) h₂) (hb _ _ hl h₁ hu le_rfl))

theorem lower_partition (h : Ready X) (hy : X^(1/2:ℝ) ≤ Y)
    (hu : M ≤ X) (hn : Y * 2^n ≤ M) :
    n * (X^2/(128*(log X)^2)) ≤ ((products X Y M).card:ℝ) := by
  have hx := zero_lt_one.trans h.large
  have hp := (Real.rpow_pos_of_pos hx _).trans_le hy
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rw [pow_succ] at hn
    have h₁ : Y * 2^n ≤ M/2 := by linarith
    have h₂ : Y ≤ M/2 := (le_mul_of_one_le_right hp.le
      (one_le_pow₀ (by norm_num))).trans h₁
    have h₃ : M/2 ≤ M := by linarith
    have he := hp.le.trans h₂
    rw [products_split hp.le he h₂ h₃,card_union_of_disjoint
      (products_disjoint hx hp.le he h₃ hu),Nat.cast_add]
    exact add_le_add (ih (h₃.trans hu) h₁) (h.full (hy.trans (by linarith)) hu).1

theorem upper_card (h : Ready X) (hy : X^(1/2:ℝ) ≤ Y) (ht : Y ≤ M)
    (hu : M ≤ X) (he : M/2 ≤ Y) :
    ((products X Y M).card:ℝ) ≤ 144*X^2/(log X)^2 := by
  have hx := zero_lt_one.trans h.large
  have hp := (Real.rpow_pos_of_pos hx _).trans_le hy
  have hm := hp.trans_le ht
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.full (hy.trans ht) hu).2
  intro n hn
  obtain ⟨hl,hr,p,r,hp',hr',hp₁,hp₂,hq⟩ := (mem_products hp.le hm.le).mp hn
  exact (mem_products (by positivity) hm.le).mpr
    ⟨hl,hr,p,r,hp',hr',he.trans_lt hp₁,hp₂,hq⟩


theorem number_intervals (hx : 0 < X) (hw : 1 ≤ W) :
    (depth (exp W):ℝ) ≤ 3*W ∧ X ≤ X*exp (-W)*2^depth (exp W) ∧
    X*exp (-W)*2^⌊W⌋₊ ≤ X ∧ W ≤ 2*(⌊W⌋₊:ℝ) := by
  have hw' := zero_le_one.trans hw
  have ht := depth_count (one_le_exp hw')
  rw [log_exp] at ht
  have he : X*exp (-W)*exp W = X := by rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hc : (2:ℝ)^⌊W⌋₊ ≤ exp W := by
    rw [← log_le_log_iff (by positivity) (by positivity),Real.log_pow,log_exp]
    have he' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact (mul_le_of_le_one_right (by positivity) (by linarith : log 2 ≤ 1)).trans
      (Nat.floor_le hw')
  have hh : (1:ℝ) ≤ ⌊W⌋₊ := by
    exact_mod_cast (show 1 ≤ ⌊W⌋₊ from Nat.le_floor (by simpa using hw))
  exact ⟨by linarith,he.ge.trans (mul_le_mul_of_nonneg_left (depth_covers (exp_pos W))
    (by positivity)),(mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq he,
    by linarith [Nat.lt_floor_add_one W]⟩

theorem strip_card (h : Ready X) (hw : 1 ≤ W) (hy : X^(1/2:ℝ) ≤ X*exp (-W)) :
    X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
      ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 := by
  have hx := zero_lt_one.trans h.large
  have hl := log_pos h.large
  obtain ⟨ha,hb,hc,hd⟩ := number_intervals hx hw
  constructor
  · refine le_trans ?_ (lower_partition h hy le_rfl hc)
    field_simp
    linarith
  · have hs : ∀ S T : Finset ℕ, Disjoint S T →
        ((S ∪ T).card:ℝ) ≤ (S.card:ℝ)+(T.card:ℝ) := by
      intro S T he
      rw [card_union_of_disjoint he,Nat.cast_add]
    refine le_trans (upper_partition (f:=fun T => (T.card:ℝ)) (by simp) hs hx
      (by positivity) hx le_rfl (by positivity : 0 ≤ 144*X^2/(log X)^2)
      (fun U V h₁ h₂ h₃ h₄ => upper_card h (hy.trans h₁) h₂ h₃ h₄) hb) ?_
    exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 144*X^2/(log X)^2)).trans
      (le_of_eq (by ring))

end Strip

end
end
end Residues
