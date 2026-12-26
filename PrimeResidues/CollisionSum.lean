module

public import PrimeResidues.CollisionCells
public import PrimeResidues.MeanGCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row sums of representation multiplicities for arbitrarily moving origins -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v a b c d : ℕ} {x y z : ZMod D}
variable {A : ZMod D → ZMod D}


def indices (U M : ℕ) := window U ×ˢ range M

theorem indices_card (U M : ℕ) : (indices U M).card = U*M := by
  rw [indices,window,card_product,card_range,Nat.card_Ico,show 2*U-U = U by omega]

def admissible (D U : ℕ) := ∀ u ∈ window U, IsUnit (u:ZMod D)

variable [NeZero D]

theorem sum_over_second (A : ZMod D → ZMod D) (x : ZMod D)
    (u a b : ℕ) (hv : IsUnit (v:ZMod D)) :
    ∑ y : ZMod D, (if cell A y (v,b) = cell A x (u,a) then (1:ℝ) else 0) =
      if cell A (x * (u:ZMod D)⁻¹*v) (v,b) = cell A x (u,a) then 1 else 0 := by
  refine sum_eq_single_of_mem _ (mem_univ _) ?_
  exact fun y _ hy ↦ ite_eq_right (fun h ↦ hy (second_multiplier hv h))

theorem fibre_eq (hu : admissible D U) (A : ZMod D → ZMod D) (x : ZMod D)
    (u a M : ℕ) :
    multiplicities univ (indices U M) (cell A) (cell A x (u,a)) =
      ∑ v ∈ window U, ∑ b ∈ range M,
        if cell A (x * (u:ZMod D)⁻¹*v) (v,b) = cell A x (u,a) then (1:ℝ) else 0 := by
  rw [multiplicities,←sum_boole,sum_product,sum_comm,indices,sum_product]
  exact sum_congr rfl fun v hv ↦ sum_congr rfl fun b _ ↦ sum_over_second _ _ _ _ _ (hu v hv)

theorem row_eq (hu : admissible D U) (A : ZMod D → ZMod D) (x : ZMod D) (M : ℕ) :
    ∑ z ∈ indices U M, multiplicities univ (indices U M) (cell A) (cell A x z) =
    ∑ u ∈ window U, ∑ v ∈ window U,
      ((meetings A x (x * (u:ZMod D)⁻¹*v) M u v).card:ℝ) := by
  unfold indices
  rw [sum_product]
  refine sum_congr rfl fun u _ ↦ ?_
  have he (a : ℕ) := fibre_eq hu A x u a M
  unfold indices at he
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [meetings,←sum_boole,sum_product]

theorem row_bound (hU : 0 < U) (hm : U ≤ M) (hD : 4*M*U < D)
    (hu : admissible D U) (A : ZMod D → ZMod D) (x : ZMod D) :
    ∑ z ∈ indices U M, multiplicities univ (indices U M) (cell A) (cell A x z) ≤
      8*(M:ℝ)*U*(1+log (2*U)) := by
  rw [row_eq hu A x M]
  refine (sum_le_sum (fun u hu' ↦ sum_le_sum (fun v hv' ↦
    meetings_bound hU hm hD hu' hv' (hu u hu') (hu v hv') _ _ _))).trans ?_
  simp_rw [←mul_sum]
  have hg := mean_gcd (S:=window U) (show 0 < 2*U by omega)
    (fun i hi ↦ ⟨hU.trans_le (mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩)
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

end Moving

end
end
end Residues
