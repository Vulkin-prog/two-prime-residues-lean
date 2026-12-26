module

public import PrimeResidues.SieveLevel
public import PrimeResidues.GridPower
public import PrimeResidues.MissingPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full supremum through an initial interval of moduli -/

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

theorem twist_limit (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X/(log X)^(A-1) →
      ∀ I J : Set ℝ, I.OrdConnected → J.OrdConnected →
        twistSum (log X) (slice M I) (slice N J) Z ≤ C * X^2/(log X)^A := by
  obtain ⟨K,hK,hs⟩ := twists_strong ha
  refine ⟨K+57600,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hw hx hl M N Z h hm hn hz I J hi hj
  obtain ⟨hy,hz'⟩ := level_limit ha hx hl hz
  refine (hw M N Z h hm hn hy I J hi hj).trans ?_
  rw [mul_assoc 57600]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by norm_num :
    (0:ℝ) ≤ 57600))).trans (le_of_eq (by ring))

theorem fixed_initial (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X/(log X)^(A-1) →
        RectBound (Icc 1 ⌊Z⌋₊) M N (C*X^2/(log X)^A) := by
  obtain ⟨K,hK,hs⟩ := twist_limit ha
  refine ⟨25*K,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hw hx hl M N Z h hm hn hz I J hi hj a
  have hy := (level_limit ha hx hl hz).1
  have hb (q : ℕ) (hq : q ∈ Icc 1 ⌊Z⌋₊) : (q:ℝ) ≤ X^2 :=
    (Nat.cast_le.mpr ((mem_Icc.mp hq).2.trans (Nat.floor_mono hy))).trans
      (Nat.floor_le (sq_nonneg _))
  refine (sum_le_sum (fun q hq => plain_rectangle hl (mem_Icc.mp hq).1 (hb q hq)
    (a q) I J M N)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hw M N Z h hm hn hz I J hi.2 hj.2)
    (by norm_num : (0:ℝ) ≤ 25)).trans (le_of_eq (by ring))

/-- Equation (small) with an explicit exponent and no condition M ≤ N. -/
theorem small_moduli (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X/(log X)^(3*A+1) →
        ∑ q ∈ Icc 1 ⌊Z⌋₊, E q M N ≤ C*X^2/(log X)^A := by
  obtain ⟨K,hK,hs⟩ := fixed_initial (show 0 < 3*A+2*1 by linarith)
  refine ⟨K+200*8,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),polylog (A+1) (show (0:ℝ) < 1/2 by norm_num)]
    with X hw hx hl hu M N Z h hm hn hz
  have hp := zero_lt_one.trans hx
  have hy := hz.trans (div_le_self hp.le (Real.one_le_rpow hl (by linarith)))
  have he : (⌊Z⌋₊:ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.floor_mono hy)).trans (Nat.floor_le hp.le)
  refine grid_power (A:=A) (B:=1) hl (by linarith) (hu.trans hm) (hu.trans hn) h
    (fun q hq => (mem_Icc.mp hq).1) hK.le (by norm_num) ?_
    (hw M N Z h hm hn (by rwa [show 3*A+2*1-1=3*A+1 by ring]))
  rw [Real.rpow_one]
  exact (phi_log hx.le he).trans (by linarith)


end Distribution

end
end
end Residues
