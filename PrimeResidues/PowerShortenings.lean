module

public import PrimeResidues.EveryClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict proportions for actual representation by distinct primes -/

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

def powerGood (A δ Q : ℝ) :=
  (dyad Q).filter (fun q => asymptotic A q ((q:ℝ)^(1-δ)) ∧
    represented q ((q:ℝ)^(1-δ)))

theorem to_power (ha : 0 < A) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∀ᶠ Q : ℝ in atTop, majority (2*(A+5)) Q (Q^δ) ⊆ powerGood A δ Q := by
  filter_upwards [profiles ha (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
    enough (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with Q h h₀ hq hl q hn
  have hp := zero_lt_one.trans hq
  have hg := zero_lt_one.trans hl
  have hh := (mem_filter.mp hn).1
  have he := (mem_dyad hp.le).mp hh
  have hv := (Real.one_lt_rpow hq hd).le
  have hu := Real.rpow_le_rpow_of_exponent_le hq.le hd'
  have hx := (by positivity : 0 < Q / Q^δ)
  obtain ⟨hl',hu'⟩ := power_location hq hd (by linarith) hh
  have hm := (half_le_self hx.le).trans hl'
  have ht := h _ hv hu _ hn
  obtain ⟨hs,hb,_⟩ := ratio_low hq hv hu
  have hw := h₀ _ _ (1/2) hs hb hm hu' (by norm_num) le_rfl
  refine mem_filter.mpr ⟨hh,ht.full (by norm_num) hx hm hu',?_⟩
  exact represented_of_profile ht ha (dyad_pos hh) (hl.trans_le (log_le_log hp he.1.le))
    (hx.trans_le hl') hm hu' (lt_of_lt_of_le (by positivity) hw)

theorem power_result (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hb : b ≤ 1) (h : 599*δ + log (1/(599*δ))^19 / (Nat.factorial 19:ℝ) < 1-b) :
    ∀ᶠ Q : ℝ in atTop, b * ((dyad Q).card:ℝ) < ((powerGood A δ Q).card:ℝ) := by
  have he := power_proportion (by positivity : 0 < 2*(A+5)) hd hd' hb h
  unfold proportion at he
  filter_upwards [to_power ha hd (by linarith),he] with Q h₁ h₂
  exact h₂.trans_le (Nat.cast_le.mpr (card_le_card h₁))

theorem abstract_powers (ha : 0 < A) :
    ∀ᶠ Q : ℝ in atTop,
      9913/10000 * ((dyad Q).card:ℝ) < ((powerGood A (1/70000) Q).card:ℝ) ∧
      4009/10000 * ((dyad Q).card:ℝ) < ((powerGood A (1/1000) Q).card:ℝ) := by
  obtain ⟨h₁,h₂⟩ := numerical (by positivity : 0 < 2*(A+5))
  unfold proportion at h₁ h₂
  filter_upwards [to_power ha (by norm_num : (0:ℝ)<1/70000) (by norm_num),
    to_power ha (by norm_num : (0:ℝ)<1/1000) (by norm_num),h₁,h₂]
    with Q hs ht he he'
  exact ⟨he.trans_le (Nat.cast_le.mpr (card_le_card hs)),
    he'.trans_le (Nat.cast_le.mpr (card_le_card ht))⟩

end Products

end
end
end Residues
