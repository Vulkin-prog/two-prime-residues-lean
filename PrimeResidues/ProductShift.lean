module

public import PrimeResidues.CollisionSum
public import PrimeResidues.ShiftTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact interval sums averaged over all shifts by a product -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v t L B : ℕ} {x y : ZMod D}

variable [NeZero D]

def move (x y : ZMod D) (u k v : ℕ) :=
  g (x * (u:ZMod D)⁻¹) ((y+k) * (u:ZMod D)⁻¹ + v)

theorem shifted_g (hu : IsUnit (u:ZMod D)) (x y : ZMod D) (k v : ℕ) :
    g x (y+((k+u*v:ℕ):ZMod D)) = move x y u k v := by
  rw [move,←change_unit hu]
  congr 1
  push_cast
  linear_combination -(y+(k:ZMod D))*ZMod.mul_inv_of_unit _ hu

theorem single_shift (hu : IsUnit (u:ZMod D)) (h : u*v ≤ B) (ht : t+B ≤ M)
    (x y : ZMod D) :
    partialSum t x (y+B) = ∑ k ∈ range M with inside B t k u v, move x y u k v := by
  have he := reindex_shift h ht (fun i ↦ g x (y+(i:ZMod D)))
  refine Eq.trans ?_ (he.trans (sum_congr rfl fun k _ ↦ shifted_g hu x y k v))
  simp only [partialSum,Nat.cast_add,add_assoc]

theorem single_average (hu : IsUnit (u:ZMod D)) (h : u ∈ window U)
    (ht : t + 2*U*W ≤ M) (x y : ZMod D) :
    (W:ℂ) * partialSum t x (y+((2*U*W:ℕ):ZMod D)) =
      ∑ k ∈ range M, ∑ v ∈ range W with inside (2*U*W) t k u v, move x y u k v := by
  rw [←nsmul_eq_mul,←card_range W,←sum_const,card_range]
  simp_rw [sum_filter]
  rw [sum_comm (s:=range M)]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [←sum_filter]
  exact single_shift hu (Nat.mul_le_mul (mem_Ico.mp h).2.le (mem_range.mp hv).le) ht x y

theorem shift_norm (hU : 0 < U) (hu : admissible D U) (ht : t + 2*U*W ≤ M)
    (x y : ZMod D) :
    (U:ℝ) * W * ‖partialSum t x (y+((2*U*W:ℕ):ZMod D))‖ ≤
       2 * ∑ z ∈ indices U M,
         pref W (x * (z.1:ZMod D)⁻¹) ((y+z.2) * (z.1:ZMod D)⁻¹) := by
  rw [indices,sum_product,mul_assoc,mul_sum]
  have hw : (window U).card = U := by rw [window,Nat.card_Ico]; omega
  rw [show (U:ℝ) * (W * ‖partialSum t x (y+((2*U*W:ℕ):ZMod D))‖) =
    ∑ _u ∈ window U, (W:ℝ) * ‖partialSum t x (y+((2*U*W:ℕ):ZMod D))‖ by
      rw [sum_const,nsmul_eq_mul,hw]]
  refine sum_le_sum fun u h ↦ ?_
  rw [←Complex.norm_natCast,←norm_mul,single_average (hu u h) h ht x y,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun k _ ↦ ?_)
  rw [interval_v (hU.trans_le (mem_Ico.mp h).1)]
  exact pref_interval _ _ (min_le_left ..) (min_le_left ..)


end Moving

end
end
end Residues
