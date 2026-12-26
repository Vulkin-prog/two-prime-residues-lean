module

public import PrimeResidues.AggregateTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting moduli that miss the simultaneous error tolerance -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

def target (A Q V : ℝ) := (Q/V)^2 / (Q * (log Q)^A)

def misses (A Q V : ℝ) (S : Finset ℕ) :=
  S.filter (fun l => target A Q V < E l (Q/V) (Q/V))

def exceptional (A Q V : ℝ) := misses A Q V (dyad Q)

def majority (A Q V : ℝ) :=
  (dyad Q).filter (fun l => E l (Q/V) (Q/V) ≤ target A Q V)

theorem dichotomy (A Q V : ℝ) :
    (exceptional A Q V).card + (majority A Q V).card = (dyad Q).card := by
  simpa only [exceptional,misses,majority,not_lt] using card_filter_add_card_filter_not
    (s:=dyad Q) (fun l => target A Q V < E l (Q/V) (Q/V))

theorem dyad_card (hq : 0 < Q) :
    Q-1 ≤ ((dyad Q).card:ℝ) ∧ ((dyad Q).card:ℝ) ≤ Q+1 := by
  rw [dyad,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : Q ≤ 2*Q))]
  constructor <;> linarith [Nat.floor_le hq.le,Nat.floor_le (by positivity : 0 ≤ 2*Q),
    Nat.lt_floor_add_one Q,Nat.lt_floor_add_one (2*Q)]

theorem count_split (A Q V U P : ℝ) :
    ((exceptional A Q V).card:ℝ) ≤ ((misses A Q V (good U P Q)).card:ℝ) +
      ((badDyad U P Q).card:ℝ) := by
  have he : exceptional A Q V ⊆ misses A Q V (good U P Q) ∪ badDyad U P Q := by
    intro l hl
    obtain ⟨hl,ht⟩ := mem_filter.mp hl
    by_cases h : Bad U P l
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hl,h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,h⟩,ht⟩))
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

theorem markov (A Q V : ℝ) (hs : S ⊆ dyad Q) :
    ((misses A Q V S).card:ℝ) * target A Q V ≤ ∑ l ∈ S, E l (Q/V) (Q/V) := by
  calc
    _ = ∑ _ ∈ misses A Q V S, target A Q V := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ l ∈ misses A Q V S, E l (Q/V) (Q/V) :=
      sum_le_sum fun l hl => (mem_filter.mp hl).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hl _ => E_pos_dyad _ _ (hs hl))

theorem ratio_low (hq : 1 < Q) (hv : 1 ≤ V) (hu : V ≤ Q^(1/2:ℝ)) :
    Q^(1/2:ℝ) ≤ Q/V ∧ Q/V ≤ Q ∧ log Q / 2 ≤ log (Q/V) := by
  have hp := zero_lt_one.trans hq
  have hv' := zero_lt_one.trans_le hv
  have he : Q^(1/2:ℝ) ≤ Q/V := by
    rw [le_div_iff₀ hv']
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Q^(1/2:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hp,show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  have hw := log_le_log (Real.rpow_pos_of_pos hp _) he
  rw [Real.log_rpow hp] at hw
  exact ⟨he,div_le_self hp.le hv,by linarith⟩


theorem scale_markov (ha : 0 < A) (hq : 1 < Q) (hv : 1 ≤ V)
    (hu : V ≤ Q^(1/2:ℝ)) (hs : S ⊆ dyad Q) (hk : 0 < K)
    (h : ∑ l ∈ S, E l (Q/V) (Q/V) ≤ K*(Q/V)^2/(log (Q/V))^(A+3)) :
    ((misses A Q V S).card:ℝ) ≤ K*(2:ℝ)^(A+3) * Q/(log Q)^3 := by
  have hp := zero_lt_one.trans hq
  have hv' := zero_lt_one.trans_le hv
  have hl := log_pos hq
  have hg := (ratio_low hq hv hu).2.2
  have ht : 0 < target A Q V := by unfold target; positivity
  apply le_of_mul_le_mul_right _ ht
  refine ((markov A Q V hs).trans h).trans ?_
  have hw := Real.rpow_le_rpow (by positivity) hg (show 0 ≤ A+3 by linarith)
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ K*(Q/V)^2)
    (by positivity) hw).trans (le_of_eq ?_)
  rw [Real.div_rpow hl.le (by norm_num),Real.rpow_add hl]
  norm_cast
  unfold target
  field_simp

def cutoff (A : ℝ) := 144*(A+3)+1
def bottom (A ε Q V : ℝ) := threshold V (log (Q/V)) ε (cutoff A)

theorem good_misses (ha : 0 < A) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ V γ : ℝ, 1 ≤ V → V ≤ Q^(1/2:ℝ) →
      0 < γ → γ ≤ 33/599 →
      ((misses A Q V (good (bottom A ε Q V) (endpoint Q γ) Q)).card:ℝ) ≤
        C * Q / (log Q)^3 := by
  have hc : 144*(A+3) < cutoff A := by unfold cutoff; linarith
  obtain ⟨K,hK,h⟩ := power_good (show 0 < A+3 by linarith) he hc
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  refine ⟨K*(2:ℝ)^(A+3),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/2)).eventually (eventually_ge_atTop X)] with
    Q hq hw V γ hv hu hg ht
  have hm := (ratio_low hq hv hu).1
  have hm' := (Real.one_lt_rpow hq (by norm_num : (0:ℝ)<1/2)).le.trans hm
  have hh : (Q/V)^(1/2:ℝ) ≤ Q/V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm'
      (by norm_num : (1/2:ℝ) ≤ 1)
  exact scale_markov ha hq hv hu (filter_subset _ _) hK
    (hX _ (hw.trans hm) _ _ Q V γ (sq _).symm hh hh (zero_lt_one.trans hq)
      hv le_rfl le_rfl hg ht)

end Density

end
end
end Residues
