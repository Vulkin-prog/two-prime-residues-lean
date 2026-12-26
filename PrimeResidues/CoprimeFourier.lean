module

public import PrimeResidues.TransformTail
public import FreeNumerator.CRT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact finite progression identity for two coprime moduli -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod

variable [NeZero q] [NeZero d] [NeZero (q*d)]

theorem std_crt (hc : q.Coprime d) (u : ZMod (q*d)) :
    stdAddChar u =
      stdAddChar ((ZMod.chineseRemainder hc u).1 * (d:ZMod q)⁻¹) *
      stdAddChar ((ZMod.chineseRemainder hc u).2 * (q:ZMod d)⁻¹) := by
  have he := FreeNumerator.crt_ch (NeZero.pos _) (NeZero.pos _) hc u
  rw [FreeNumerator.ch_std,FreeNumerator.ch_std,FreeNumerator.ch_std] at he
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective u
  simpa only [map_intCast,Prod.fst_intCast,Prod.snd_intCast] using he

def carry (d : ℕ) (h : ℤ) (w : ZMod q) :=
  stdAddChar ((h:ZMod q) * w * (d:ZMod q)⁻¹)

theorem lift_phase (hc : q.Coprime d) (w : ZMod q) (u : ZMod d) (h z : ℤ) :
    wave (q*d) h z * carry d h w * carry q h u =
      stdAddChar ((h:ZMod (q*d)) * ((ZMod.chineseRemainder hc).symm (w,u) - (z:ZMod (q*d)))) := by
  have he := std_crt hc ((h:ZMod (q*d)) * (ZMod.chineseRemainder hc).symm (w,u))
  rw [map_mul (ZMod.chineseRemainder hc),map_intCast (ZMod.chineseRemainder hc),RingEquiv.apply_symm_apply,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_intCast,Prod.snd_intCast] at he
  rw [wave_std,mul_assoc,carry,carry,←he,←AddChar.map_add_eq_mul]
  congr 1
  ring

theorem test_two (hc : q.Coprime d) (w : ZMod q) (u : ZMod d) (z : ℤ) :
    (∑ h ∈ reps (q*d), wave (q*d) h z * carry d h w * carry q h u) =
      if (z:ZMod q) = w ∧ (z:ZMod d) = u then ((q*d:ℕ):ℂ) else 0 := by
  let e := ZMod.chineseRemainder hc
  have he : e.symm (w,u) - (z:ZMod (q*d)) = 0 ↔
      (z:ZMod q) = w ∧ (z:ZMod d) = u := by
    rw [sub_eq_zero,eq_comm,←e.injective.eq_iff,e.apply_symm_apply,map_intCast,Prod.ext_iff]
    rfl
  rw [represented]
  simp_rw [lift_phase hc,ZMod.coe_valMinAbs]
  rw [FreeNumerator.char_orthogonal]
  exact if_congr he rfl rfl


def hat (f : ZMod d → ℂ) (v : ZMod d) :=
  ∑ z : ZMod d, f z * stdAddChar (v*z)

def samples (k L : ℕ) (a : ℤ) (w : ZMod q) (f : ZMod d → ℂ) :=
  ∑ z ∈ Repeats.progression (cover k L a) w, ((cutoff k L a z ^ 2:ℝ):ℂ) * f z

theorem point_test (hc : q.Coprime d) (w : ZMod q) (f : ZMod d → ℂ) (z : ℤ) :
    (∑ h ∈ reps (q*d), wave (q*d) h z * carry d h w *
      hat f ((h:ZMod d)*(q:ZMod d)⁻¹)) =
      if (z:ZMod q) = w then ((q*d:ℕ):ℂ) * f z else 0 := by
  unfold hat
  simp only [mul_sum]
  rw [sum_comm]
  have he (u : ZMod d) : (∑ h ∈ reps (q*d),
      wave (q*d) h z * carry d h w * (f u * stdAddChar ((h:ZMod d)*(q:ZMod d)⁻¹ * u))) =
      (if (z:ZMod q) = w ∧ (z:ZMod d) = u then ((q*d:ℕ):ℂ) else 0) * f u := by
    rw [←test_two hc,sum_mul]
    exact sum_congr rfl fun h _ ↦ by
      rw [mul_right_comm (h:ZMod d) (q:ZMod d)⁻¹ u]
      unfold carry
      ring
  simp_rw [he]
  by_cases h : (z:ZMod q) = w
  · simp [h,ite_mul]
  · simp [h]

theorem finite_poisson (hc : q.Coprime d) (k L : ℕ) (a : ℤ)
    (w : ZMod q) (f : ZMod d → ℂ) :
    samples k L a w f =
      (∑ h ∈ reps (q*d), transform k L (q*d) a h * carry d h w *
        hat f ((h:ZMod d)*(q:ZMod d)⁻¹)) / ((q*d:ℕ):ℂ) := by
  have hn : ((q*d:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [eq_div_iff hn,samples,Repeats.progression,sum_filter,sum_mul]
  simp only [transform,sum_mul]
  rw [sum_comm (t:=cover k L a)]
  refine sum_congr rfl fun z _ ↦ ?_
  have he := congrArg (fun c : ℂ ↦ ((cutoff k L a z ^ 2:ℝ):ℂ)*c) (point_test hc w f z)
  simp only [mul_sum,←mul_assoc] at he
  rw [he]; split <;> ring

end Smooth

end
end
end Residues
