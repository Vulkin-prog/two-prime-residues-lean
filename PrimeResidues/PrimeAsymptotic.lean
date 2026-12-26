module

public import PrimeResidues.LogarithmicEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime-pair asymptotic in the abstract including fixed log shortenings -/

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

def asymptotic (A : ℝ) (q : ℕ) (Y : ℝ) :=
  ∀ (a : (ZMod q)ˣ) (D₀ : Bool),
    |((pairs a (primes Y) (primes Y) D₀).card:ℝ) - (piCount Y)^2/q.totient| ≤
      ((piCount Y)^2/q.totient) / (log q)^A

theorem profile.full (h : profile A z X q) (hz : 0 ≤ z)
    (hx : 0 < X) (hl : X/2 ≤ Y) (hu : Y ≤ 2*X) : asymptotic A q Y := by
  have he := h Y Y 0 0 hl hu hl hu le_rfl hz le_rfl hz
  rw [to_primes (show 0 < Y by linarith)] at he
  intro a D₀
  simpa only [primes,piCount,Nat.primesLE_card_eq_primeCounting,sq] using he a D₀

theorem both (ha : 0 < A) (hK : 0 ≤ K) (hz : 0 ≤ z) (hu : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q (endLog K q) ∧
        profile A z (Q/(log Q)^K) q := by
  obtain ⟨C,hC,h⟩ := exceptions (by positivity : 0 < 2*(A+5))
  refine ⟨C*(K+1),by positivity,?_⟩
  filter_upwards [h,profiles ha hz hu,log_location hK,
    Distribution.polylog K (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with Q he hp hl hw hq h₁
  have hv := Real.one_le_rpow h₁ hK
  refine ⟨exceptional (2*(A+5)) Q ((log Q)^K),filter_subset _ _,?_,?_⟩
  · refine (he _ hv).trans_eq ?_
    rw [Density.loss,log_rpow (log_pos hq)]
    ring
  · intro q hn
    obtain ⟨hn,hs⟩ := mem_sdiff.mp hn
    have hm := hp _ hv hw q (mem_filter.mpr ⟨hn,le_of_not_gt fun h' =>
      hs (mem_filter.mpr ⟨hn,h'⟩)⟩)
    have hq' := zero_lt_one.trans hq
    have hv' := zero_lt_one.trans_le hv
    exact ⟨hm.full hz (by positivity) (hl q hn).1 (hl q hn).2,hm⟩

/-- Both choices of interval in the abstract, with the same bound for ordered
representations by distinct primes. The constant may depend on A and K. -/
theorem abstract_log (ha : 0 < A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q ((q:ℝ)/(log q)^K) := by
  obtain ⟨C,hC,h⟩ := both ha hK le_rfl zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Q hq
  obtain ⟨S,hs,hh,ht⟩ := hq
  exact ⟨S,hs,hh,fun q hq => (ht q hq).1⟩

theorem abstract_full (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q q := by
  simpa only [Real.rpow_zero,div_one] using abstract_log ha (le_refl (0:ℝ))

end Products

end
end
end Residues
