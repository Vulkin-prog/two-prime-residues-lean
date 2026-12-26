module

public import PrimeResidues.StripProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided count for a full half-open interval of first primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Strip

open PrimePairs Hyperbola Transfer Distribution Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ y : ℝ} {I J : Set ℝ}

structure Ready (X : ℝ) : Prop where
  large : 1 < X
  room : 2*X^(1/4:ℝ) ≤ X^(1/2:ℝ)
  pnt : WindowBounds X

theorem ready : ∀ᶠ X : ℝ in atTop, Ready X := by
  filter_upwards [eventually_gt_atTop 1,prime_room,window_bounds] with X hx hr hw
  exact ⟨hx,hr,hw⟩

theorem Ready.first (h : Ready X) (hm : X^(1/2:ℝ) ≤ M) (hu : M ≤ X) :
    M/(16*log X) ≤ ((window (M/2) M).card:ℝ) ∧
      ((window (M/2) M).card:ℝ) ≤ 6*M/log X := by
  have hx := h.large
  have he := h.pnt (M/2) (by linarith [h.room]) (by nlinarith)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  constructor
  · exact (le_of_eq (by ring)).trans he.1
  · exact he.2.trans_eq (by ring)

theorem Ready.partner (h : Ready X) (hm : X^(1/2:ℝ) ≤ M) (hu : M ≤ X)
    (hp : p ∈ window (M/2) M) :
    (X^2/M)/(8*log X) ≤ ((partners X p).card:ℝ) ∧
      ((partners X p).card:ℝ) ≤ 24*(X^2/M)/log X := by
  have hx := zero_lt_one.trans h.large
  have hl := log_pos h.large
  have hm' := (Real.rpow_pos_of_pos hx _).trans_le hm
  obtain ⟨ht,h₁,h₂⟩ := (mem_window (by positivity) hm'.le).mp hp
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr ht.pos
  have he : X ≤ X^2/M := by rw [le_div_iff₀ hm']; nlinarith
  have hf : X^2/M ≤ X^2/p := div_le_div_of_nonneg_left (sq_nonneg _) hp' h₂
  have hg : X^2/p ≤ 2*(X^2/M) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp' hm']
    linarith [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < X^2)]
  have hw : X^(1/4:ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h.large.le
      (by norm_num : (1/4:ℝ) ≤ 1)
  have hc := h.pnt (X^2/p) (hw.trans (he.trans hf)) (div_le_self (sq_nonneg _)
    (by exact_mod_cast ht.one_le))
  exact ⟨(div_le_div_of_nonneg_right hf (by positivity)).trans hc.1,
    hc.2.trans (div_le_div_of_nonneg_right (by linarith) hl.le)⟩

theorem Ready.full (h : Ready X) (hm : X^(1/2:ℝ) ≤ M) (hu : M ≤ X) :
    X^2/(128*(log X)^2) ≤ ((products X (M/2) M).card:ℝ) ∧
      ((products X (M/2) M).card:ℝ) ≤ 144*X^2/(log X)^2 := by
  have hx := zero_lt_one.trans h.large
  have hl := log_pos h.large
  have hp := (Real.rpow_pos_of_pos hx _).trans_le hm
  rw [products_card hx (by positivity) hp.le hu]
  obtain ⟨h₁,h₂⟩ := h.first hm hu
  constructor
  · refine le_trans ?_ (sum_le_sum (s:=window (M/2) M) fun p he => (h.partner hm hu he).1)
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ (by positivity))
    field_simp
    ring
  · refine le_trans (sum_le_sum (s:=window (M/2) M) fun p he => (h.partner hm hu he).2) ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq (by field_simp; ring))


end Strip

end
end
end Residues
