module

public import PrimeResidues.ConductorLift
public import PrimeResidues.SelectedDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smaller cofactor threshold adapted to the shortening ratio -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

def required (R V : ℝ) := R^(50/3:ℝ) * V^16

theorem required_min (hr : 1 ≤ R) (hv : 1 ≤ V) : R^16 ≤ required R V := by
  refine le_trans ?_ (le_mul_of_one_le_right
    (rpow_nonneg (zero_le_one.trans hr) _) (one_le_pow₀ hv))
  rw [←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hr (by norm_num)

theorem required_max (hr : 1 ≤ R) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ)) :
    required R V ≤ R^(566/33:ℝ) := by
  have hp := zero_lt_one.trans_le hr
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hv) hu 16)
    (rpow_nonneg hp.le (50/3))).trans_eq ?_
  rw [←rpow_mul_natCast hp.le,←rpow_add hp]
  congr 1
  norm_num

theorem required_original (hr : 1 ≤ R) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ)) :
    required R V ≤ R^18 := by
  refine (required_max hr hv hu).trans ?_
  rw [←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hr (by norm_num)

theorem required_three (hr : 1 ≤ R) (hv : 1 ≤ V) : R^3 ≤ required R V :=
  (pow_le_pow_right₀ hr (by decide : 3 ≤ 16)).trans (required_min hr hv)

theorem required_pos (hr : 1 ≤ R) (hv : 1 ≤ V) : 0 < required R V :=
  (pow_pos (zero_lt_one.trans_le hr) 3).trans_le (required_three hr hv)

theorem cover_for (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R V : ℝ, 1 < R → 1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ q : ℕ, required R V ≤ q →
        ∃ T : Finset ℕ, (T.card:ℝ) ≤ C*R^ε ∧ ∀ δ : ℕ, δ ∣ q →
          ∃ d ∈ T, d ∣ q/δ ∧ required R V ≤ (d:ℝ)*δ := by
  obtain ⟨C,hc,h⟩ := working_set 1 (by decide) (by positivity : 0 < ε/18)
  refine ⟨C,hc,?_⟩
  intro R V hr hv hu q hq
  have hp := zero_lt_one.trans hr
  have ht := (one_lt_pow₀ hr (by decide : 16 ≠ 0)).trans_le (required_min hr.le hv)
  obtain ⟨T,he',hc'⟩ := h (required R V) ht q (by simpa only [pow_one] using hq)
  simp only [pow_one] at hc'
  refine ⟨T,he'.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)),hc'⟩
  refine (rpow_le_rpow (zero_le_one.trans ht.le) (required_original hr.le hv hu)
    (by positivity : 0 ≤ ε/18)).trans_eq ?_
  rw [←rpow_natCast_mul hp.le]
  congr 1
  push_cast
  ring


end Conductors

end
end
end Residues
