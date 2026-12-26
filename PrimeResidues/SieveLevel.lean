module

public import PrimeResidues.SieveIntercept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-term bound for the full multiplicative-character average -/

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

/-- For every positive exponent the first term is negligible to that power.
The coefficient of the linear term in the level is absolute. -/
theorem twists_strong (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X^2 →
      ∀ I J : Set ℝ, I.OrdConnected → J.OrdConnected →
        twistSum (log X) (slice M I) (slice N J) Z ≤
          C * (X^2/(log X)^A) + 57600 * (X/log X)*⌊Z⌋₊ := by
  obtain ⟨K,hK,hs⟩ := small_twists ha (show 0 < A + 1 by linarith)
  refine ⟨12*(K^2+50400),by positivity,?_⟩
  filter_upwards [hs,side_slice,polylog (A+1) (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop 1] with X hw hb hu hx M N Z h hM hN hz I J hi hj
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have hm := (Real.rpow_pos_of_pos hp _).trans_le hM
  have hn := (Real.rpow_pos_of_pos hp _).trans_le hN
  have hU := Real.rpow_pos_of_pos hl A
  have hY := one_le_pow₀ (n:=2) hx.le
  have hL := (hb M hM I).logarithm
  have hg : 1 + log (X^2) ≤ 3 * log X := by rw [Real.log_pow]; norm_num; linarith
  simp only [Real.rpow_add hl,Real.rpow_one] at hw hu
  have he := sieve_estimate (hb M hM I) (hb N hN J) hp.le h hU
    (by positivity : 0 ≤ K*(M/((log X)^A * log X)))
    (by positivity : 0 ≤ K*(N/((log X)^A * log X))) (hw M hM I hi) (hw N hN J hj)
    hY hz
  have hc := intercept_bound hm.le hp.le hU h (scale_root hp hM hu)
    (scale_root hp hN hu) hg hY hL K
  exact he.trans (add_le_add hc (le_of_eq (by ring)))

theorem level_limit (ha : 0 < A) (hx : 1 < X) (hl : 1 ≤ log X)
    (hz : Z ≤ X/(log X)^(A-1)) :
    Z ≤ X^2 ∧ X/log X * ⌊Z⌋₊ ≤ X^2/(log X)^A := by
  have hp := zero_lt_one.trans hx
  have hl' := log_pos hx
  have he : X/(log X)^(A-1) = X*log X/(log X)^A := by
    rw [Real.rpow_sub hl',Real.rpow_one]
    field_simp
  rw [he] at hz
  have hw : (⌊Z⌋₊:ℝ) ≤ X*log X/(log X)^A :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (by positivity))
  constructor
  · refine hz.trans ((div_le_self (by positivity)
      (Real.one_le_rpow hl ha.le)).trans ?_)
    nlinarith [Real.log_le_sub_one_of_pos hp]
  · refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ X/log X)).trans ?_
    exact le_of_eq (by field_simp)


/-- The assertion of Lemma 2.3 holds on the larger range D ≥ A−1. -/
theorem lemma_2_3 (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z D : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → A-1 ≤ D → Z ≤ X/(log X)^D →
      ∀ I J : Set ℝ, admissible M I → admissible N J →
        twistSum (log X) (slice M I) (slice N J) Z ≤ C * X^2/(log X)^A := by
  obtain ⟨K,hK,hs⟩ := twists_strong ha
  refine ⟨K+57600,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hw hx hl M N Z D h hm hn hd hz I J hi hj
  have hp := zero_lt_one.trans hx
  have hM := (Real.rpow_le_rpow_of_exponent_le hx.le
    (by norm_num : (1/2:ℝ) ≤ 9/10)).trans hm
  have hm' := (Real.rpow_pos_of_pos hp _).le.trans hm
  have he := (Real.sqrt_eq_iff_eq_sq (mul_nonneg hm' (hm'.trans hn)) hp.le).mp h.symm
  have hL := log_pos hx
  obtain ⟨hy,hz'⟩ := level_limit ha hx hl (hz.trans (div_le_div_of_nonneg_left hp.le
    (by positivity) (Real.rpow_le_rpow_of_exponent_le hl hd)))
  refine (hw M N Z he hM (hM.trans hn) hy I J hi.2 hj.2).trans ?_
  rw [mul_assoc 57600]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by norm_num :
    (0:ℝ) ≤ 57600))).trans (le_of_eq (by ring))

end Distribution

end
end
end Residues
