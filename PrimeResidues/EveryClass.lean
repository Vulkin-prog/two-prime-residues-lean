module

public import PrimeResidues.PrimeAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning relative accuracy into distinct prime factors in every reduced class -/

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

def represented (q : ℕ) (Y : ℝ) :=
  ∀ a : (ZMod q)ˣ, ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p ≠ r ∧
    Y/2 < (p:ℝ) ∧ (p:ℝ) ≤ Y ∧ Y/2 < (r:ℝ) ∧ (r:ℝ) ≤ Y ∧
    (p:ZMod q) * (r:ZMod q) = a.val

theorem correct.nonempty (h : correct A q S T) (hq : 0 < q)
    (hl : 1 < log q) (ha : 0 < A) (hs : 0 < S.card) (ht : 0 < T.card)
    (a : (ZMod q)ˣ) : (pairs a S T true).Nonempty := by
  have he := (abs_le.mp (h a true)).1
  have hp := Nat.totient_pos.mpr hq
  have hw := div_lt_self (by positivity : 0 < (S.card:ℝ)*T.card/q.totient)
    (Real.one_lt_rpow hl ha)
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith))

theorem represented_of_profile (h : profile A (1/2) X q) (ha : 0 < A)
    (hq : 0 < q) (hl : 1 < log q) (hy : 0 < Y) (h₁ : X/2 ≤ Y) (h₂ : Y ≤ 2*X)
    (hs : 0 < ((window (1/2*Y) Y).card:ℝ)) : represented q Y := by
  have hh := h Y Y (1/2) (1/2) h₁ h₂ h₁ h₂ (by norm_num) le_rfl (by norm_num) le_rfl
  intro a
  obtain ⟨⟨p,r⟩,hp⟩ := hh.nonempty hq hl ha (Nat.cast_pos.mp hs) (Nat.cast_pos.mp hs) a
  obtain ⟨hp,hr,he,hn⟩ := (mem_pairs a).mp hp
  rw [mem_window (by positivity) hy.le] at hp hr
  exact ⟨p,r,hp.1,hr.1,hn rfl,by linarith [hp.2.1],hp.2.2,by linarith [hr.2.1],
    hr.2.2,he⟩

theorem power_location (hq : 1 < Q) (hd : 0 < δ) (hd' : δ ≤ 1) (hn : q ∈ dyad Q) :
    Q/Q^δ ≤ (q:ℝ)^(1-δ) ∧ (q:ℝ)^(1-δ) ≤ 2*(Q/Q^δ) := by
  have hp := zero_lt_one.trans hq
  obtain ⟨hl,hu⟩ := (mem_dyad hp.le).mp hn
  constructor
  · have he := Real.rpow_le_rpow hp.le hl.le (sub_nonneg.mpr hd')
    rw [Real.rpow_sub hp,Real.rpow_one] at he
    exact he
  rw [Real.rpow_sub (hp.trans hl),Real.rpow_one,← mul_div_assoc]
  exact div_le_div₀ (by positivity) hu (by positivity) (Real.rpow_le_rpow hp.le hl.le hd.le)

end Products

end
end
end Residues
