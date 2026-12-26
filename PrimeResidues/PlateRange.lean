module

public import PrimeResidues.UniformPrimeCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A pointwise bound on every subset for all exponents below four thirds -/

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

def C (ε : ℝ) := 256/ε^2 + 260000

theorem C_pos (ε : ℝ) : 0 < C ε := by unfold C; positivity

/-- A common cutoff, uniform in every subset of the full rectangle and every modulus. -/
theorem subset_range (he : 0 < ε) (ha : 3*a + 20*ε ≤ 4) :
    ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, M*N = X^2 →
      X^ε ≤ 4*M → X^ε ≤ 4*N → M ≤ X^a → N ≤ X^a →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^a →
        ∀ (b : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)), P ⊆ primes (4*M) ×ˢ primes (4*N) →
        |sumOn b P| ≤ C ε * X^2 / (q.totient * (log X)^2) := by
  filter_upwards [eventually_gt_atTop 1,eventually_hyp he,log_eventually he,
    PrimeVariance.divisor_range he] with X hx hh hl hd M N hmn hm hn hu hv q hq hq' b P hP
  let : NeZero q := ⟨hq.ne'⟩
  have hp := zero_lt_one.trans hx
  have hr := Real.one_lt_rpow hx he
  have he' : (q:ℝ) ≤ X^2 := by
    refine hq'.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  refine (on_subset b hP hr hm hn).trans (max_le ?_ ?_)
  · refine (prime_mean q hx he hh hmn hm hn).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)) (by positivity)
  · refine (majorant_scaled q hx he ha (by linarith) (by linarith) hmn hu hv hq'
      (hd hq he') hl).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (by gcongr; norm_num) le_rfl) (sq_nonneg _))
      (by positivity)

theorem side_lower (hx : 1 < X) (hmn : M*N = X^2) (hm : 0 ≤ M) (hn : N ≤ X^a)
    (ha : ε+a ≤ 2) : X^ε ≤ M := by
  have hp := zero_lt_one.trans hx
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp a)
  rw [← Real.rpow_add hp]
  exact le_trans (show X^(ε+a) ≤ X^2 by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by simpa using ha))
    (hmn ▸ mul_le_mul_of_nonneg_left hn hm)

theorem plate_broad (he : 0 < ε) (ha : 3*a + 20*ε ≤ 4) :
    ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → M*N = X^2 →
      M ≤ X^a → N ≤ X^a → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^a →
      E q M N ≤ C ε * X^2 / (q.totient * (log X)^2) := by
  filter_upwards [eventually_gt_atTop 1,subset_range he ha]
    with X hx hs M N hm hn hmn hu hv q hq hq'
  have hl := side_lower (ε := ε) hx hmn hm hv (by linarith)
  have hr := side_lower (ε := ε) hx ((mul_comm N M).trans hmn) hn hu (by linarith)
  exact E_le fun b I J y _ _ => hs M N hmn (by linarith) (by linarith)
    hu hv q hq hq' b _ (region_subset M N I J y)


end PrimePairs

end
end
end Residues
