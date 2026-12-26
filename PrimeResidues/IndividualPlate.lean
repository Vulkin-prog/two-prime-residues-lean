module

public import PrimeResidues.PlateRange
public import PrimeResidues.BadMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The individual bound of Lemma 3.2 and its extension -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

theorem plate_strong (ha : a < 4/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → M*N = X^2 →
      M ≤ X^a → N ≤ X^a → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^a →
      E q M N ≤ K * X^2 / (q.totient * (log X)^2) := by
  let ε := (4-3*a)/20
  exact ⟨C ε,C_pos _,plate_broad (by unfold ε; linarith) (by unfold ε; linarith)⟩

theorem upper_side (hx : 1 < X) (hmn : M*N = X^2) (hm : X^(9/10:ℝ) ≤ M) (hn : M ≤ N) :
    N ≤ X^(11/10:ℝ) := by
  have hp := zero_lt_one.trans hx
  have hm' := (Real.rpow_pos_of_pos hp _).trans_le hm
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (9/10))
  rw [← Real.rpow_add hp,show (9/10:ℝ)+11/10 = 2 by norm_num,Real.rpow_two,←hmn]
  exact mul_le_mul_of_nonneg_right hm (hm'.le.trans hn)

theorem enlarge : ∀ᶠ X : ℝ in atTop, 2 * X^(11/10:ℝ) ≤ X^(6/5:ℝ) := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually (eventually_ge_atTop 2)]
    with X hx h
  have hp := zero_lt_one.trans hx
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (11/10))).trans_eq ?_
  rw [←Real.rpow_add hp]
  norm_num

/-- Lemma 3.2, uniformly for the full initial segment of the moduli. -/
theorem individual :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N →
      ∀ l : ℕ, 0 < l → (l:ℝ) ≤ 2*X^(11/10:ℝ) →
      E l M N ≤ K * X^2 / (l.totient * (log X)^2) := by
  obtain ⟨K,hK,h⟩ := plate_strong (by norm_num : (6/5:ℝ) < 4/3)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,enlarge,eventually_gt_atTop 1] with X hb he hx M N hm h₁ h₂ l hl hl'
  have hp := zero_lt_one.trans hx
  have hn := (Real.rpow_nonneg hp.le _).trans h₁
  have heq := (Real.sqrt_eq_iff_eq_sq (mul_nonneg hn (hn.trans h₂)) hp.le).mp hm.symm
  have hv := (upper_side hx heq h₁ h₂).trans (Real.rpow_le_rpow_of_exponent_le hx.le
    (by norm_num : (11/10:ℝ) ≤ 6/5))
  exact hb M N hn (hn.trans h₂) heq (h₂.trans hv) hv l hl (hl'.trans he)

/-- In particular the constant and the threshold are independent of D. -/
theorem lemma_3_2 (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
      ∀ l ∈ Omitted.dyad Q, E l M N ≤ K * X^2 / (l.totient * (log X)^2) := by
  obtain ⟨K,hK,h⟩ := individual
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X hb hx M N Q hm h₁ h₂ h₃ h₄ l hl
  have hp := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hq : 0 ≤ Q := le_trans (by positivity) h₃
  have hv := ((Omitted.mem_dyad hq).mp hl).2
  exact hb M N hm h₁ h₂ l (Omitted.dyad_pos hl) (by linarith)


end PrimePairs

end
end
end Residues
