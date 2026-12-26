module

public import PrimeResidues.UniformTail
public import PrimeResidues.TripleExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parseval for any finite list of distinct residues -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod

variable {ι : Type*} [NeZero D]

def series (T : Finset ι) (c : ι → ZMod D) (f : ι → ℂ) (z : ZMod D) :=
  ∑ i ∈ T, f i * stdAddChar (z*c i)

theorem cross_sum (u v : ZMod D) (a b : ℂ) :
    (∑ z : ZMod D, a * stdAddChar (z*u) * conj (b * stdAddChar (z*v))) =
    if u = v then (D:ℂ)*a*conj b else 0 := by
  have he (z : ZMod D) :
      a * stdAddChar (z*u) * conj (b * stdAddChar (z*v)) =
      (a * conj b) * stdAddChar (z*(u-v)) := by
    rw [map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [he]
  rw [← mul_sum,Moving.orthogonal]
  simp only [sub_eq_zero]
  split <;> ring

theorem finite_energy (T : Finset ι) (c : ι → ZMod D) (f : ι → ℂ)
    (hc : Set.InjOn c ↑T) :
    ∑ z : ZMod D, ‖series T c f z‖^2 = (D:ℝ)*∑ i ∈ T, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,←Complex.mul_conj',series,map_sum,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  simp_rw [cross_sum]
  rw [sum_eq_single_of_mem i hi]
  · rw [ite_eq_left rfl,mul_assoc]
  · intro j hj hn
    rw [ite_eq_right (mt (hc hi hj) (Ne.symm hn))]

omit [NeZero D] in
theorem width_inj (hF : Repeats.Width F X) (hx : X < D) :
    Set.InjOn (fun z : ℤ ↦ -(z:ZMod D)) ↑F := by
  intro x h y hy he
  have hz : (x:ZMod D) = (y:ZMod D) := neg_injective he
  have hd := (intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  have ht := (hF y hy x h).trans_lt hx
  exact (sub_eq_zero.mp (integer_lift hd (by exact_mod_cast ht))).symm

theorem transform_energy (hF : Repeats.Width (cover k L a) X) (hx : X < D) :
    (∑ h ∈ reps D, ‖transform k L D a h‖^2) ≤ (D:ℝ)*(cover k L a).card := by
  have he (z : ZMod D) :
      transform k L D a z.valMinAbs =
      series (cover k L a) (fun u : ℤ ↦ -(u:ZMod D))
        (fun u ↦ ((cutoff k L a u ^ 2:ℝ):ℂ)) z := by
    simp only [transform,series,wave_std,coe_valMinAbs,neg_mul,mul_neg]
  rw [represented]
  simp_rw [he]
  rw [finite_energy _ _ _ (width_inj hF hx)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ht (x : ℤ) : ‖((cutoff k L a x ^ 2:ℝ):ℂ)‖^2 ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow,←one_pow 2]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_one₀ (abs_nonneg _) (cutoff_le ..)) _
  simpa using sum_le_sum (s:=cover k L a) (fun x _ ↦ ht x)

end Smooth

end
end
end Residues
