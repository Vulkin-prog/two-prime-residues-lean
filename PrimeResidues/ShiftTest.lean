module

public import PrimeResidues.MaximalSixth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact interval restrictions for a shift by a product -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v t L B : ℕ} {x y : ZMod D}

def edge (W k u B : ℕ) := min W ((B+u-1-k)/u)

theorem edge_mem (hu : 0 < u) (k W B : ℕ) :
    (range W).filter (fun v ↦ k+u*v < B) = range (edge W k u B) := by
  ext v
  rw [mem_filter,mem_range,mem_range,edge,lt_min_iff,
    Nat.lt_iff_add_one_le (m:=v) (n:=((B+u-1-k)/u)),Nat.le_div_iff_mul_le hu,
    Nat.add_mul,one_mul,mul_comm v u]
  omega

def inside (B t k u v : ℕ) := B ≤ k+u*v ∧ k+u*v < B+t

theorem interval_v (hu : 0 < u) (B t k W : ℕ) :
    (range W).filter (inside B t k u) = Ico (edge W k u B) (edge W k u (B+t)) := by
  have he (v b : ℕ) : v < edge W k u b ↔ v < W ∧ k + u*v < b := by
    rw [←mem_range,←edge_mem hu,mem_filter,mem_range]
  ext v
  rw [mem_filter,mem_range,inside,mem_Ico,←(not_lt : ¬ v < edge W k u B ↔ _),he,he]
  omega

theorem reindex_shift (h : u*v ≤ B) (ht : t+B ≤ M) (F : ℕ → ℂ) :
    ∑ i ∈ range t, F (B+i) = ∑ k ∈ range M with inside B t k u v, F (k+u*v) := by
  refine sum_bij' (fun i _ ↦ B+i-u*v) (fun k _ ↦ k+u*v-B) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_filter,mem_range,inside]
    omega
  · intro k hk
    rw [mem_filter,mem_range,inside] at hk
    rw [mem_range]
    omega
  · intro i _
    omega
  · intro k hk
    rw [mem_filter,mem_range,inside] at hk
    omega
  intro i _
  exact congrArg F (by omega)

variable [NeZero D]

omit [NeZero D] in
theorem unit_inverse_mul {a b : ZMod D} (ha : IsUnit a) (hb : IsUnit b) :
    (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  apply (ha.mul hb).mul_right_cancel
  rw [ZMod.inv_mul_of_unit _ (ha.mul hb),mul_mul_mul_comm,
    ZMod.inv_mul_of_unit _ ha,ZMod.inv_mul_of_unit _ hb,one_mul]

theorem change_unit {a : ZMod D} (ha : IsUnit a) (x y : ZMod D) :
    g x (a*y) = g (x*a⁻¹) y := by
  by_cases hy : IsUnit y
  · rw [g,ite_eq_left (ha.mul hy),g,ite_eq_left hy,unit_inverse_mul ha hy,mul_assoc]
  have h : ¬IsUnit (a*y) := fun h ↦ hy (IsUnit.mul_iff.mp h).2
  rw [g,ite_eq_right h,g,ite_eq_right hy]

end Moving

end
end
end Residues
