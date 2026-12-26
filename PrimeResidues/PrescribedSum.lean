module

public import PrimeResidues.ReverseLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 7.1 with constant loss and a weaker modulus condition -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {b : ↥S → ZMod q}

theorem Labels.reduce {q' : ℕ} (hl : Labels S R q) (hd : q' ∣ q) : Labels S R q' := by
  intro p hp
  obtain ⟨h0,h1,h2,h3⟩ := hl p hp
  exact ⟨h0,h1,h2,(ZMod.isUnit_iff_coprime p q').mpr (Nat.Coprime.of_dvd_right hd
    ((ZMod.isUnit_iff_coprime p q).mp h3))⟩

theorem article_scale (hR : threshold 6 < R) (hm : m ≤ 6)
    (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hu : ν+ξ ≤ 1) (hh : H = R^(1+ν+ξ))
    (hq : R^((2+ν+ξ)*(m:ℝ)) ≤ q) :
    Scale R H m q := by
  have hr := (one_lt_threshold _).trans hR
  have hr' := zero_lt_one.trans hr
  refine ⟨(threshold_le hm).trans_lt hR,?_,?_,?_⟩
  · rw [hh]
    exact self_le_rpow_of_one_le hr.le (by linarith)
  · rw [hh,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hr.le (by push_cast; linarith)
  · rw [Real.rpow_mul_natCast hr'.le] at hq
    rw [hh,show R*R^(1+ν+ξ) = R^(2+ν+ξ) by
      rw [show (2:ℝ)+ν+ξ = 1+(1+ν+ξ) by ring,Real.rpow_add hr' 1,Real.rpow_one]]
    exact hq

/-- Labels are numbered from zero in `path`. Index i in the fibre has
denominator b(t[i+1]) t[i] t[i+2], i.e. the (i+2)-nd article summand.
The target can be maximised independently on every row. -/
theorem lemma_7_1 {q' : ℕ} [NeZero q'] (hd : q' ∣ q)
    (hR : threshold 6 < R) (hm : m ≤ 6) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hu : ν+ξ ≤ 1)
    (hh : H = R^(1+ν+ξ)) (hq : R^((2+ν+2*ξ)*(m:ℝ)) ≤ q')
    (hl : Labels S R q) (hb : ∀ t, IsUnit (b t)) (T : Finset (Fin 8 → ↥S)) :
    (∑ t ∈ T, (peak H (path (by omega : m+2 ≤ 8) ((ZMod.castHom hd (ZMod q')) ∘ b) t):ℝ))
      / R^8 ≤ 2^(8-m) * (6+9*(m:ℝ))^m * (H/R)^m := by
  have hr := (one_lt_threshold _).trans hR
  have hq' := (Real.rpow_le_rpow_of_exponent_le hr.le
    (mul_le_mul_of_nonneg_right (show 2+ν+ξ ≤ 2+ν+2*ξ by linarith)
      (Nat.cast_nonneg (α:=ℝ) m))).trans hq
  exact path_strong _ (article_scale hR hm hν hξ hu hh hq') (hl.reduce hd)
    (fun p ↦ (hb p).map _) T


end Frequencies

end
end
end Residues
