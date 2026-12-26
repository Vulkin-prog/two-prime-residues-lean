module

public import PrimeResidues.IntegerWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 4.1 and extensions to all multipliers and shorter intervals -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

open Filter

theorem reduced_six [Fact p.Prime] [Fact r.Prime] (h : Parameters C R S p r) :
    (∑ x : ZMod (p*r) with IsUnit x, peak C S x ^ 6) ≤
      cost C*(p*r:ℕ)*R^(2/3:ℝ)*(1+log R)/S^2 := by
  have hs : 0 < S := by linarith [h.one]
  have hi (x : ZMod (p*r)) :
      peak C S x ^ 6 ≤ normalized C S x ^ 6 :=
    pow_le_pow_left₀ (peak_nonneg hs C x) (peak_le hs C x) 6
  exact (sum_le_sum (fun x _ ↦ hi x)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
      (moving_six h))

/-- The extension is uniform even if each multiplier chooses its own origin. -/
theorem six_strong (hc : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ (p r : ℕ) [Fact p.Prime] [Fact r.Prime],
      p ≠ r → R < p → (p:ℝ) ≤ 2*R → R < r → (r:ℝ) ≤ 2*R →
      ∀ S : ℝ, R^(2/3:ℝ) ≤ S → S ≤ R →
        (∑ x : ZMod (p*r), normalized C S x ^ 6) ≤
          cost C*(p*r:ℕ)*R^(2/3:ℝ)*(1+log R)/S^2 := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).eventually
      (eventually_ge_atTop (8*(2*C+3)))] with R hR he p r _ _ hpr hp hp' hr hr' S hl hu
  exact moving_six ⟨⟨Fact.out,Fact.out⟩,hpr,⟨hp,hp'⟩,⟨hr,hr'⟩,hR,hc,he,hl,hu⟩

theorem log_absorb (hε : 0 < ε) (hc : 1 ≤ C) (hR : 1 ≤ R) (D : ℕ) (S : ℝ) :
    cost C*D*R^(2/3:ℝ)*(1+log R)/S^2 ≤
      (cost C*(1+1/ε))*D*R^(2/3+ε)/S^2 := by
  have hr : 0 < R := by linarith
  have hi := one_le_rpow hR hε.le
  have he := log_le_rpow_div hr.le hε
  have hc' := cost_pos hc
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [rpow_add hr]
  have hu := mul_le_mul_of_nonneg_left (add_le_add hi he)
    (show 0 ≤ cost C*(D:ℝ)*R^(2/3:ℝ) by positivity)
  linear_combination hu

/-- Lemma 4.1 with the o(1) written as an arbitrary positive exponent. -/
theorem lemma_4_1 (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ (p r : ℕ) [Fact p.Prime] [Fact r.Prime],
      p ≠ r → R < p → (p:ℝ) ≤ 2*R → R < r → (r:ℝ) ≤ 2*R →
      ∀ S : ℝ, R^(32/33:ℝ) ≤ S → S ≤ R →
        (∑ x : ZMod (p*r) with IsUnit x, peak C S x ^ 6) ≤
          K*(p*r:ℕ)*R^(2/3+ε)/S^2 := by
  have hp := cost_pos hc
  refine ⟨cost C*(1+1/ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).eventually
      (eventually_ge_atTop (8*(2*C+3)))] with R hR he p r _ _ hpr hp hp' hr hr' S hl hu
  have hi : 1 ≤ R := by linarith
  have hs := (rpow_le_rpow_of_exponent_le hi (by norm_num : (2/3:ℝ) ≤ 32/33)).trans hl
  have h : Parameters C R S p r :=
    ⟨⟨Fact.out,Fact.out⟩,hpr,⟨hp,hp'⟩,⟨hr,hr'⟩,hR,hc,he,hs,hu⟩
  exact (reduced_six h).trans (log_absorb hε hc hi _ _)

end Moving

end
end
end Residues
