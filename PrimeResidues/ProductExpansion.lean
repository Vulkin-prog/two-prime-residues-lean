module

public import PrimeResidues.FourierHyperbola
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact finite Fourier expansion of the modular hyperbola count -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z : ℝ}

variable [NeZero q]

def indicator (a : (ZMod q)ˣ) (m n : ℕ) : ℝ :=
  if (m:ZMod q) * (n:ZMod q) = a.val then 1 else 0

def count (U V : ℕ) (a : (ZMod q)ˣ) :=
  ∑ m ∈ Icc 1 U, ∑ n ∈ Icc 1 V, indicator a m n

omit [NeZero q] in
theorem indicator_nonneg (a : (ZMod q)ˣ) (m n : ℕ) : 0 ≤ indicator a m n := by
  unfold indicator
  split <;> norm_num

omit [NeZero q] in
theorem first_unit {x y : ZMod q} (a : (ZMod q)ˣ) (he : x*y = a.val) : IsUnit x :=
  IsUnit.of_mul_eq_one _ (show x * (y*(a⁻¹).val) = 1 by rw [← mul_assoc,he,Units.mul_inv])

theorem hyperbola_orthogonality (a : (ZMod q)ˣ) (m n : ℕ) :
    (indicator a m n:ℂ) = ∑ x : (ZMod q)ˣ,
      (if (m:ZMod q) = (x⁻¹).val then (1:ℂ) else 0) *
      (if (n:ZMod q) = (a*x).val then (1:ℂ) else 0) := by
  have good (x : (ZMod q)ˣ) (hx : (m:ZMod q) = (x⁻¹).val) :
      (n:ZMod q) = (a*x).val ↔ (m:ZMod q)*(n:ZMod q) = a.val := by
    rw [hx,← (x⁻¹).isUnit.mul_right_inj, ← Units.val_mul,
      show x⁻¹ * (a*x) = a by simp [mul_comm]]
  by_cases hu : IsUnit (m:ZMod q)
  · rw [sum_eq_single_of_mem hu.unit⁻¹ (mem_univ _) ?_]
    · have he : (m:ZMod q) = ((hu.unit⁻¹)⁻¹).val := by simp
      simp only [indicator,ite_eq_left he, one_mul, good _ he]
      split <;> simp
    · intro b _ hb
      have hh : (m:ZMod q) ≠ (b⁻¹).val := by
        intro he
        exact hb (by rw [show hu.unit = b⁻¹ from Units.ext (hu.unit_spec.trans he),inv_inv])
      rw [ite_eq_right hh,zero_mul]
  · have hh (b : (ZMod q)ˣ) : (m:ZMod q) ≠ (b⁻¹).val :=
      fun he => hu ⟨_,he.symm⟩
    simp [indicator,hh,show (m:ZMod q)*(n:ZMod q) ≠ a.val from fun he => hu (first_unit a he)]

theorem count_hits (U V : ℕ) (a : (ZMod q)ˣ) :
    (count U V a:ℂ) = ∑ x : (ZMod q)ˣ, hits U (x⁻¹).val * hits V (a*x).val := by
  simp only [count,Complex.ofReal_sum,hyperbola_orthogonality,hits,sum_mul_sum]
  conv_lhs => enter [2,m]; rw [sum_comm]
  rw [sum_comm]

theorem count_expand (U V : ℕ) (a : (ZMod q)ˣ) :
    (count U V a:ℂ) = ∑ h : ZMod q, ∑ k : ZMod q, mode U V a h k := by
  rw [count_hits]
  simp only [inversion,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mode,complete,mul_sum]
  exact sum_congr rfl fun x _ => by ring


end Hyperbola

end
end
end Residues
