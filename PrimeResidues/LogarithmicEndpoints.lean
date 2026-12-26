module

public import PrimeResidues.UniformProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a common scale to a shortening depending on each modulus -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Density Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

def endLog (K : ℝ) (q : ℕ) := (q:ℝ)/(log q)^K

theorem slowly_varying (hK : 0 ≤ K) :
    ∀ᶠ Q : ℝ in atTop, (log (2*Q))^K ≤ 2*(log Q)^K := by
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=log 2)).div_atTop tendsto_log_atTop)).rpow_const (Or.inr hK)
  rw [add_zero,one_rpow] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    eventually_gt_atTop 1] with Q h hq
  have hp := zero_lt_one.trans hq
  have hl := log_pos hq
  rw [log_mul (by norm_num) hp.ne',
    show log 2 + log Q = (1+log 2/log Q)*log Q by field_simp; ring,
    Real.mul_rpow (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) hl.le]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (by positivity)

theorem log_location (hK : 0 ≤ K) :
    ∀ᶠ Q : ℝ in atTop, ∀ q ∈ dyad Q,
      (Q/(log Q)^K)/2 ≤ endLog K q ∧ endLog K q ≤ 2*(Q/(log Q)^K) := by
  filter_upwards [slowly_varying hK,eventually_gt_atTop 1] with Q h hq q hn
  have hp := zero_lt_one.trans hq
  have hl := log_pos hq
  obtain ⟨hl',hu⟩ := (mem_dyad hp.le).mp hn
  have hw := log_le_log hp hl'.le
  have hg := hl.trans_le hw
  have he := (Real.rpow_le_rpow hg.le (log_le_log (hp.trans hl') hu) hK).trans h
  rw [endLog,div_div,mul_comm _ (2:ℝ),← mul_div_assoc]
  exact ⟨div_le_div₀ (by positivity) hl'.le (by positivity) he,
    div_le_div₀ (by positivity) hu (by positivity) (Real.rpow_le_rpow hl.le hw hK)⟩

theorem to_primes (h : 0 < X) : window (0*X) X = primes X := by
  ext p
  rw [zero_mul,mem_window le_rfl h.le,mem_primes h.le]
  exact ⟨fun ⟨hp,_,ht⟩ => ⟨hp,ht⟩,fun ⟨hp,ht⟩ => ⟨hp,Nat.cast_pos.mpr hp.pos,ht⟩⟩

end Products

end
end
end Residues
