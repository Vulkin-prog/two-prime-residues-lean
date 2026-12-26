module

public import PrimeResidues.SumPlates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summation of the discrepancy up to an exponential level -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Aggregate

open PrimePairs Hyperbola Transfer Distribution Omitted Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ : ℝ} {I J : Set ℝ}

def bill (X M B : ℝ) :=
  X^2/(log X)^3 * (B+log (log X)) * (B+log (log X)+log (X/M))

theorem center_left (hx : 0 < X) (hm : 0 < M) (hn : M ≤ N) (he : M*N=X^2) :
    M ≤ X := by nlinarith

theorem height_le (hx : 0 < X) (hm : 0 < M) (hn : M ≤ X)
    (hb : 0 ≤ B) (hq : 0 < Q) (hw : Q ≤ X*exp B) :
    height X M Q ≤ B + log (log X) + log (X/M) := by
  have he := log_nonneg ((one_le_div hm).mpr hn)
  have ht := log_le_log hq hw
  rw [log_mul hx.ne' (by positivity),log_exp] at ht
  rw [height,log_div hq.ne' hm.ne',log_div hx.ne' hm.ne']
  rw [log_div hx.ne' hm.ne'] at he
  rw [add_comm,← le_sub_iff_add_le]
  exact max_le (by linarith) (by linarith)

theorem bound_level (hx : 0 < X) (hb : B ≤ (a-1)*log X) :
    X * exp B ≤ X^a := by
  rw [Real.le_rpow_iff_log_le (by positivity) hx,log_mul hx.ne' (by positivity),log_exp]
  linarith

theorem level_bill (hx : 1 < X) (hl : 1 ≤ log X) (he : 1 ≤ log (log X))
    (hm : 0 < M) (hn : M ≤ X) (hb : 0 ≤ B) (hk : 0 < K) (hc : 0 < C) :
    K*X^2/(log X)^3 + (steps X B:ℝ)*(C*X^2/(log X)^3 *
      (B+log (log X)+log (X/M))) ≤ (K+21*C)*bill X M B := by
  have hg := log_pos hx
  have hh := log_nonneg ((one_le_div hm).mpr hn)
  have hp := zero_lt_one.trans_le he
  have hw : K*X^2/(log X)^3 ≤ K*bill X M B := by
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ B+log (log X))
        (by linarith : 1 ≤ B+log (log X)+log (X/M)))) (le_of_eq ?_)
    unfold bill
    ring
  exact (add_le_add hw (mul_le_mul_of_nonneg_right (steps_le hl he hb)
    (by positivity))).trans (le_of_eq (by unfold bill; ring))

theorem all_levels (ha : a < 4/3) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N B : ℝ, M*N=X^2 →
      X^(1/2:ℝ) ≤ M → M ≤ N → N ≤ X^a → 0 ≤ B → B ≤ (a-1)*log X →
      ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ G * bill X M B := by
  obtain ⟨K,hK,hs⟩ := initial_bound
  obtain ⟨C,hC,h⟩ := any_dyad ha
  refine ⟨K+21*C,by positivity,?_⟩
  filter_upwards [h,hs,loglog_large,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    X hw hu he hx hl M N B hmn hm hn hN hb hB
  have hx' := zero_lt_one.trans hx
  have hg := log_pos hx
  have hm' := (Real.rpow_pos_of_pos hx' _).trans_le hm
  have h₁ := center_left hx' hm' hn hmn
  have h₂ := log_nonneg ((one_le_div hm').mpr h₁)
  have hp := zero_lt_one.trans_le he
  have hi : 0 < initial X := by unfold initial; positivity
  have hf (n : ℕ) (hn : 0 < n) : 0 ≤ E n M N := by
    let : NeZero n := ⟨hn.ne'⟩
    exact E_nonneg n _ _
  refine le_trans (sum_plates hf hi
    (by positivity : 0 ≤ C*X^2/(log X)^3 * (B+log (log X)+log (X/M)))
    (steps_cover hx B) ?_) ?_
  · intro Q hQ he'
    exact (hw M N Q hmn hm hn hN (he'.le.trans (bound_level hx' hB))).trans
      (mul_le_mul_of_nonneg_left (height_le hx' hm' h₁ hb (hi.trans_le hQ) he'.le)
        (by positivity))
  · exact (add_le_add (hu M N hmn hm hn) le_rfl).trans
      (level_bill hx hl he hm' h₁ hb hK hC)


end Aggregate

end
end
end Residues
