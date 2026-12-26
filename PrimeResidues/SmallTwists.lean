module

public import PrimeResidues.PrimeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common Siegel–Walfisz bound on all subintervals, including short ones -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

theorem compare_logs (hx : 1 < X) (hl : 16 ≤ log X) (hy : X^(1/4:ℝ) ≤ Y) (ha : 0 ≤ A) :
    (log X)^A ≤ (log Y)^(2*A) := by
  have hp := zero_lt_one.trans hx
  have he := Real.log_le_log (Real.rpow_pos_of_pos hp _) hy
  rw [Real.log_rpow hp] at he
  rw [Real.rpow_mul (by linarith : 0 ≤ log Y),Real.rpow_two]
  exact Real.rpow_le_rpow (log_pos hx).le (by nlinarith) ha

theorem short_prefix (χ : DC q) (hx : 1 < X) (hy : 0 ≤ Y) (hu : Y ≤ X^(1/4:ℝ))
    (hm : X^(1/2:ℝ) ≤ M) (he : (log X)^A ≤ X^(1/4:ℝ)) :
    ‖theta χ Y‖ ≤ log 4 * (M / (log X)^A) := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  refine (theta_le χ hy).trans (mul_le_mul_of_nonneg_left ?_
    (log_nonneg (by norm_num : (1:ℝ) ≤ 4)))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hu he (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hp, show (1/4:ℝ)+1/4=1/2 by norm_num]
  exact hm

theorem all_prefixes (hD : 0 < D) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M : ℝ, X^(1/2:ℝ) ≤ M →
      ∀ q : ℕ, [NeZero q] → ∀ χ : DC q, χ ≠ 1 → (q:ℝ) ≤ (log X)^D →
        ∀ Y : ℝ, 0 ≤ Y → Y ≤ 4*M → ‖theta χ Y‖ ≤ C * (M/(log X)^A) := by
  obtain ⟨K,hK,h⟩ := theta_saving (show 0 < 2*D by positivity) (2*A)
  refine ⟨max (log 4) (K*4), lt_max_of_lt_right (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    polylog A (by norm_num : (0:ℝ) < 1/4),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually (eventually_ge_atTop 2)]
    with X hx hl he h₂ M hm q _ χ hχ hq Y hy hu
  have hp := zero_lt_one.trans hx
  have hm₀ := (Real.rpow_pos_of_pos hp _).trans_le hm
  have hl₀ := log_pos hx
  rcases le_total Y (X^(1/4:ℝ)) with hs | hs
  · exact (short_prefix χ hx hy hs hm he).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (h Y (h₂.trans hs) q χ hχ (hq.trans (compare_logs hx hl hs hD.le))).trans ?_
    calc
      _ ≤ K*(4*M) / (log X)^A := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hu hK.le) (by positivity) (compare_logs hx hl hs hA.le)
      _ = K*4 * (M/(log X)^A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


/-- The extra logarithm in §2 pays for primes lost upon induction to a multiple. -/
def enlarged (L : ℝ) (S : Finset ℕ) (χ : DC q) := primeNorm χ S + L

theorem enlarged_nonneg (hL : 0 ≤ L) (S : Finset ℕ) (χ : DC q) :
    0 ≤ enlarged L S χ := add_nonneg (norm_nonneg _) hL

theorem small_twists (hD : 0 < D) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M : ℝ, X^(1/2:ℝ) ≤ M →
      ∀ I : Set ℝ, I.OrdConnected → ∀ q : ℕ, [NeZero q] →
      ∀ χ : DC q, χ ≠ 1 → (q:ℝ) ≤ (log X)^D →
        enlarged (log X) (slice M I) χ ≤ C * (M/(log X)^A) := by
  obtain ⟨K,hK,h⟩ := all_prefixes hD hA
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*(log 2)⁻¹*K+1,by positivity,?_⟩
  filter_upwards [h,polylog (A+1) (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 1]
    with X hs hp hx M hm I hi q _ χ hχ hq
  have hx₀ := zero_lt_one.trans hx
  have hm₀ := (Real.rpow_pos_of_pos hx₀ _).trans_le hm
  have hl := log_pos hx
  have hl' : log X ≤ M/(log X)^A := by
    rw [le_div_iff₀ (by positivity),mul_comm,←Real.rpow_add_one hl.ne']
    exact hp.trans hm
  rw [enlarged,add_mul,one_mul,mul_assoc (2*(log 2)⁻¹)]
  exact add_le_add (interval_prefix χ hm₀.le hi (hs M hm q χ hχ hq)) hl'

end Distribution

end
end
end Residues
