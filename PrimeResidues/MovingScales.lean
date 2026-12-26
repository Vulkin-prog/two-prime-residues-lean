module

public import PrimeResidues.MovingParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Numerical choices of both averaging lengths -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

theorem brackets {X : ℝ} (h : 1 ≤ X) :
    0 < ⌊X⌋₊ ∧ (⌊X⌋₊:ℝ) ≤ X ∧ X ≤ 2*⌊X⌋₊ := by
  have hh := Nat.floor_pos.mpr h
  have ht : 1 ≤ (⌊X⌋₊:ℝ) := by exact_mod_cast hh
  exact ⟨hh,Nat.floor_le (by linarith),by linarith [Nat.lt_floor_add_one X]⟩

structure Scales (C R S : ℝ) (p r U W M : ℕ) : Prop where
  upos : 0 < U
  wpos : 0 < W
  small : U ≤ M
  enough : length C S + 2*U*W ≤ M
  window_size : (M:ℝ) ≤ (2*C+3)*S
  gain : S ≤ 2*(U:ℝ)*R^(2/3:ℝ)
  log_size : 2*(U:ℝ) ≤ R
  left : W ≤ p
  right : W ≤ r
  cube : ((p*r:ℕ):ℝ) ≤ 32*(W:ℝ)^3
  nowrap : 4*M*U < p*r
  units : admissible (p*r) U

theorem Parameters.scales (h : Parameters C R S p r) :
    ∃ U W M, Scales C R S p r U W M := by
  let W := ⌊R^(2/3:ℝ)⌋₊
  obtain ⟨hw,hl,hr⟩ := brackets h.power
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hw
  have hx : 1 ≤ S/W := (one_le_div hw').mpr (hl.trans h.lower)
  let U := ⌊S/W⌋₊
  obtain ⟨hu,hu',hs⟩ := brackets hx
  have hu₀ : (U:ℝ)*W ≤ S := (le_div_iff₀ hw').mp hu'
  have hs₀ : S ≤ 2*(U:ℝ)*W := (div_le_iff₀ hw').mp hs
  have hscale : (U:ℝ)*R^(2/3:ℝ) ≤ 2*S := by
    have he := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) U)
    change (U:ℝ) * R^(2/3:ℝ) ≤ U * (2*(W:ℝ)) at he
    linarith
  obtain ⟨he,hf⟩ := h.shift_range hscale
  have hm : U ≤ length C S + 2*U*W :=
    le_trans (le_trans (show U ≤ 2*U by omega)
      (Nat.le_mul_of_pos_right _ hw)) (Nat.le_add_left _ _)
  have hc : 0 < C := by linarith [h.constant]
  have hS : 0 < S := by linarith [h.one]
  have hn : ((length C S + 2*U*W:ℕ):ℝ) ≤ (2*C+3)*S := by
    unfold length
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*C*S),h.one]
  have hy : (W:ℝ) ≤ R := hl.trans (h.lower.trans h.upper)
  exact ⟨U,W,_,hu,hw,hm,le_rfl,hn,
    hs₀.trans (mul_le_mul_of_nonneg_left hl (by positivity)),he,
    by exact_mod_cast (hy.trans h.left.1.le), by exact_mod_cast (hy.trans h.right.1.le),
    h.cube hr,h.no_wrap hf hn,h.unit_range he hu⟩

end Moving

end
end
end Residues
