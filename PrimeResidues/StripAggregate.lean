module

public import PrimeResidues.StripCut
public import PrimeResidues.StripDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using the aggregate theorem on every piece of the strip -/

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

def costFactor (X W B : ℝ) :=
  X^2/(log X)^3 * (B+log (log X)) * (B+W+log (log X))

def densityFactor (X W B : ℝ) :=
  (B+log (log X)) * (B+W+log (log X)) / log X

theorem band_start (hx : 0 < X) (hw : W ≤ (a-1)*log X) :
    X^(2-a) ≤ X*exp (-W) := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hx,log_mul hx.ne'
    (by positivity),log_exp]
  linarith

theorem compare_bill (hx : 1 < X) (hl : 1 ≤ log (log X))
    (hm : X * exp (-W) ≤ M) (hb : 0 ≤ B) :
    bill X M B ≤ costFactor X W B := by
  have hp := zero_lt_one.trans hx
  have hg := log_pos hx
  have ht := zero_lt_one.trans_le hl
  have hm' := lt_of_lt_of_le (by positivity : 0 < X*exp (-W)) hm
  have he := log_le_log (by positivity : 0 < X * exp (-W)) hm
  rw [log_mul hp.ne' (by positivity),log_exp] at he
  rw [bill,costFactor,log_div hp.ne' hm'.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def Plate (X a C : ℝ) :=
  ∀ M N B : ℝ, M*N=X^2 → X^(1/2:ℝ) ≤ M → M ≤ N → N ≤ X^a →
    0 ≤ B → B ≤ (a-1)*log X →
    ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ C * bill X M B

theorem one_piece (ha : a < 4/3) (hx : 1 < X) (hl : 1 ≤ log (log X))
    (hc : 0 < C) (h : Plate X a C) (hw : W ≤ (a-1)*log X)
    (hb : 0 ≤ B) (hB : B ≤ (a-1)*log X)
    (h₁ : X*exp (-W) ≤ Y) (h₂ : Y ≤ M) (h₃ : M ≤ X) (h₄ : M/2 ≤ Y) :
    cumulative (X*exp B) (products X Y M) ≤ 2*C*costFactor X W B := by
  let N := X^2/M
  have hp := zero_lt_one.trans hx
  have hm := h₁.trans h₂
  have hm' := lt_of_lt_of_le (by positivity : 0 < X*exp (-W)) hm
  have hn : 0 < N := by unfold N; positivity
  have he : M*N=X^2 := mul_div_cancel₀ _ hm'.ne'
  have hu : M ≤ N := by
    apply le_of_mul_le_mul_left _ hm'
    rw [he]
    nlinarith
  have ht := (band_start hp hw).trans hm
  have hM := (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1/2 ≤ 2-a)).trans ht
  have hd := (h M N B he hM hu (power_side hx he ht hu) hb hB).trans
    (mul_le_mul_of_nonneg_left (compare_bill hx hl hm hb) hc.le)
  rw [mul_assoc 2, cumulative]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun n he' => ?_
  let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp he').1).ne'⟩
  exact strip_block hp hm' hn he h₃ h₄


theorem combined (ha : a < 4/3) (hr : Ready X) (hl : 1 ≤ log (log X))
    (hc : 0 < C) (h : Plate X a C) (hw₀ : 1 ≤ W) (hw : W ≤ (a-1)*log X)
    (hb : 0 ≤ B) (hB : B ≤ (a-1)*log X) :
    X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
    ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 ∧
    cumulative (X*exp B) (strip X W) ≤ 1536*C*(strip X W).card * densityFactor X W B := by
  have hx := hr.large
  have hp := zero_lt_one.trans hx
  have hg := log_pos hx
  have ht := zero_lt_one.trans_le hl
  have hw' := zero_lt_one.trans_le hw₀
  have he := (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1/2 ≤ 2-a)).trans
    (band_start hp hw)
  obtain ⟨hlow,hhigh⟩ := strip_card hr hw₀ he
  refine ⟨hlow,hhigh,?_⟩
  have hf : 0 ≤ costFactor X W B := by unfold costFactor; positivity
  have hd : 0 ≤ densityFactor X W B := by unfold densityFactor; positivity
  obtain ⟨hd₁,hd₂,_⟩ := number_intervals hp hw₀
  have he' := upper_partition (cumulative_empty (X*exp B)) (cumulative_subadd _)
    hp (by positivity) hp le_rfl (by positivity : 0 ≤ 2*C*costFactor X W B)
    (fun Y M h₁ h₂ h₃ h₄ => one_piece ha hx hl hc h hw hb hB h₁ h₂ h₃ h₄) hd₂
  refine he'.trans ((mul_le_mul_of_nonneg_right hd₁ (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1536*C)) hd)
  unfold costFactor densityFactor
  ring

theorem strip_strong (ha : a < 4/3) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ W B : ℝ,
      1 ≤ W → W ≤ (a-1)*log X → 0 ≤ B → B ≤ (a-1)*log X →
      X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
      ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 ∧
      cumulative (X*exp B) (strip X W) ≤ G*(strip X W).card * densityFactor X W B := by
  obtain ⟨C,hC,h⟩ := all_levels ha
  refine ⟨1536*C,by positivity,?_⟩
  filter_upwards [h,ready,loglog_large] with X he hr hl W B h₁ h₂ h₃ h₄
  exact combined ha hr hl hC he h₁ h₂ h₃ h₄

/-- Both the size estimate and the maximal discrepancy of the set of integers in (strip). -/
theorem corollary_1_3 :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ W B : ℝ,
      1 ≤ W → W ≤ log X/10 → 0 ≤ B → B ≤ log X/10 →
      X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
      ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 ∧
      cumulative (X*exp B) (strip X W) ≤ G*(strip X W).card * densityFactor X W B := by
  obtain ⟨G,hG,h⟩ := strip_strong (by norm_num : (11/10:ℝ)<4/3)
  refine ⟨G,hG,?_⟩
  filter_upwards [h] with X he W B h₁ h₂ h₃ h₄
  exact he W B h₁ (by linarith) h₃ (by linarith)

end Strip

end
end
end Residues
