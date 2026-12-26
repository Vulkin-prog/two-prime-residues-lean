module

public import PrimeResidues.GoodSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A larger range of eligible moduli for the simultaneous discrepancy -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Conductors Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ : ℝ} {I J : Set ℝ}

theorem full_good (ha : 0 < A) (he : 0 < ε) (hc : 144*A < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q V P : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → 0 < Q → 1 ≤ V → Q/V ≤ M → Q/V ≤ N →
      (threshold V (log X) ε C < P → P * required P V ≤ Q/2) →
      ∑ l ∈ good (threshold V (log X) ε C) P Q, E l M N ≤ G*X^2/(log X)^A := by
  obtain ⟨K,hK,h⟩ := fixed_good (show 0 < 3*A by linarith) he (by linarith : 48*(3*A) < C)
  refine ⟨K+200*8,by positivity,?_⟩
  filter_upwards [h,polylog A (by norm_num : (0:ℝ)<1/2),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    X hX hu hl M N Q V P hmn hM hN hq hv hm hn ht
  have hw : ∑ l ∈ good (threshold V (log X) ε C) P Q, (l.totient:ℝ)⁻¹ ≤ 8*(log X)^(0:ℝ) := by
    rw [Real.rpow_zero,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (Sieve.dyadic_phi hq)
  refine grid_power (A:=A) (B:=0) hl (by linarith) (by rw [add_zero]; exact hu.trans hM)
    (by rw [add_zero]; exact hu.trans hN) hmn
    (fun q hq => Omitted.dyad_pos (mem_filter.mp hq).1) hK.le (by norm_num) hw ?_
  rw [mul_zero,add_zero]
  exact hX M N Q V P hmn hM hN hq hv hm hn ht

def endpoint (Q γ : ℝ) := Q^γ/2

theorem endpoint_bound (he : 0 < ε) (hc : 0 < C) (hl : 1 ≤ L) (hv : 1 ≤ V)
    (hq : 0 < Q) (hg : 0 < γ) (ht : γ ≤ 33/599)
    (hp : threshold V L ε C < endpoint Q γ) :
    endpoint Q γ * required (endpoint Q γ) V ≤ Q/2 := by
  have h₁ := (one_le_pow₀ (n:=33) hv).trans ((threshold_lower hv hl he hc).trans hp.le)
  have hq' : 1 ≤ Q := by
    by_contra! h
    have hh := Real.rpow_le_one hq.le h.le hg.le
    unfold endpoint at h₁
    linarith
  have hu := label_parameter hv hl he hc hp.le
  have hh : endpoint Q γ ≤ Q^γ := by unfold endpoint; linarith [Real.rpow_pos_of_pos hq γ]
  have hw := (required_max h₁ hv hu).trans
    (Real.rpow_le_rpow (zero_le_one.trans h₁) hh (by norm_num : (0:ℝ) ≤ 566/33))
  refine (mul_le_mul_of_nonneg_left hw (zero_le_one.trans h₁)).trans ?_
  rw [endpoint,div_mul_eq_mul_div,← Real.rpow_mul hq.le,← Real.rpow_add hq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq'
    (show γ+γ*(566/33) ≤ 1 by linarith)


theorem power_good (ha : 0 < A) (he : 0 < ε) (hc : 144*A < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q V γ : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → 0 < Q → 1 ≤ V → Q/V ≤ M → Q/V ≤ N →
      0 < γ → γ ≤ 33/599 →
      ∑ l ∈ good (threshold V (log X) ε C) (endpoint Q γ) Q, E l M N ≤
        G*X^2/(log X)^A := by
  obtain ⟨K,hK,h⟩ := full_good ha he hc
  refine ⟨K,hK,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    X hX hl M N Q V γ hmn hM hN hq hv hm hn hg ht
  exact hX M N Q V _ hmn hM hN hq hv hm hn
    (endpoint_bound he (by linarith : 0 < C) hl hv hq hg ht)

theorem chosen_V (hm : 0 < M) (Q : ℝ) :
    1 ≤ max 1 (Q/M) ∧ Q/max 1 (Q/M) ≤ M := by
  have he := le_max_left (1:ℝ) (Q/M)
  refine ⟨he,?_⟩
  rw [div_le_iff₀ (by linarith),mul_comm]
  exact (div_le_iff₀ hm).mp (le_max_right _ _)

/-- The published proposition, with an explicit admissible choice of C. -/
theorem proposition_2_2 (ha : 0 < A) (he : 0 < ε) (D : ℝ) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
      ∑ l ∈ good (threshold (max 1 (Q/M)) (log X) ε C) (endpoint Q (1/19)) Q,
        E l M N ≤ G*X^2/(log X)^A := by
  obtain ⟨G,hG,h⟩ := power_good ha he (by linarith : 144*A < 144*A+1)
  refine ⟨144*A+1,G,by positivity,hG,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X hw hx M N Q hmn hm hn hq _
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  have hp := (Real.rpow_pos_of_pos hx' _).trans_le hm
  have hM := (Real.rpow_le_rpow_of_exponent_le hx.le
    (by norm_num : (1/2:ℝ) ≤ 9/10)).trans hm
  have h' := (Real.sqrt_eq_iff_eq_sq (mul_nonneg hp.le (hp.le.trans hn)) hx'.le).mp hmn.symm
  obtain ⟨hv,hv'⟩ := chosen_V hp Q
  exact hw M N Q _ _ h' hM (hM.trans hn) (lt_of_lt_of_le (by positivity) hq)
    hv hv' (hv'.trans hn) (by norm_num) (by norm_num)

end Transfer

end
end
end Residues
