module

public import PrimeResidues.FutureWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mean multiplicity in arbitrary fixed dimension -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {C : (Fin n → ↥S) → Fin m → ZMod q}

theorem peak_zero [NeZero q] (H : ℝ) (c : Fin 0 → ZMod q) : peak H c ≤ 1 := by
  rw [peak,Finset.sup_le_iff]
  intro y _
  exact card_le_one.mpr (fun x _ y _ ↦ Subsingleton.elim _ _)

theorem triangular [NeZero q] (hs : Scale R H m q) (hl : Labels S R q)
    (hc : Future C) (hm : m ≤ n) :
    ∑ t, (peak H (weights hm C t):ℝ) ≤ (S.card:ℝ)^(n-m) * step m H ^ m := by
  induction m generalizing n with
  | zero =>
    have he (t : Fin n → ↥S) : (peak H (weights hm C t):ℝ) ≤ 1 := by
      exact_mod_cast peak_zero H (weights hm C t)
    refine (sum_le_sum (fun t _ ↦ he t)).trans_eq ?_
    simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hm' : m ≤ n := by omega
      rw [cons_sum]
      by_cases h : S.Nonempty
      · obtain ⟨p,hp⟩ := h
        let b : ↥S := ⟨p,hp⟩
        refine (sum_le_sum (fun t _ ↦ hc.fresh_sum hm' hs hl b t)).trans ?_
        rw [←sum_mul]
        have he := ih (hs.down (Nat.le_succ m)) (hc.previous b) hm'
        have ht := step_nonneg (m+1) hs.hpos.le
        refine (mul_le_mul_of_nonneg_right he ht).trans ?_
        rw [Nat.succ_sub_succ_eq_sub,pow_succ,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (step_nonneg m hs.hpos.le) (step_le (Nat.le_succ m) hs.hpos.le) m)
          (by positivity)) ht
      · have : IsEmpty ↥S := ⟨fun p ↦ h ⟨p.val,p.property⟩⟩
        simp only [univ_eq_empty,sum_empty,sum_const_zero]
        have := step_nonneg (m+1) hs.hpos.le
        positivity

theorem normalized [NeZero q] (hs : Scale R H m q) (hl : Labels S R q)
    (hc : Future C) (hm : m ≤ n) (T : Finset (Fin n → ↥S)) :
    (∑ t ∈ T, (peak H (weights hm C t):ℝ)) / R^n ≤
      2^(n-m) * (6+9*(m:ℝ))^m * (H/R)^m := by
  have hr := hs.rpos
  have hh := hs.hpos
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ ↦ Nat.cast_nonneg _)).trans
    ((triangular hs hl hc hm).trans ?_)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hl.card hr.le) (n-m))
      (pow_nonneg (step_nonneg m hh.le) m)).trans_eq ?_
  unfold step
  rw [div_pow,mul_pow,mul_pow,show R^n = R^(n-m)*R^m by rw [←pow_add,Nat.sub_add_cancel hm]]
  field_simp


end Frequencies

end
end
end Residues
