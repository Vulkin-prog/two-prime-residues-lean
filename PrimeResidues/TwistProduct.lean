module

public import PrimeResidues.PairedTransform
public import PrimeResidues.TwistBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two factors on an edge form a single ordinary reciprocal phase up to a small error -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] {c : ZMod p} {e : ZMod r}

def multiplier (hc : p.Coprime r) (c : ZMod p) (e : ZMod r) :=
  (chineseRemainder hc).symm ((r:ZMod p)*c,(p:ZMod r)*e)

theorem multiplier_unit (hc : p.Coprime r) (hc₁ : c ≠ 0) (hc₂ : e ≠ 0) :
    IsUnit (multiplier hc c e) := by
  apply IsUnit.map
  exact Prod.isUnit_iff.mpr ⟨((isUnit_iff_coprime _ _).mpr hc.symm).mul
    (isUnit_iff_ne_zero.mpr hc₁),((isUnit_iff_coprime _ _).mpr hc).mul
      (isUnit_iff_ne_zero.mpr hc₂)⟩

theorem project_unit (hc : p.Coprime r) {z : ZMod (p*r)} (hz : IsUnit z) :
    chineseRemainder hc z⁻¹ =
    ((chineseRemainder hc z).1⁻¹,(chineseRemainder hc z).2⁻¹) :=
  Prod.ext (project_inverse ((RingHom.fst _ _).comp (chineseRemainder hc).toRingHom) hz)
    (project_inverse ((RingHom.snd _ _).comp (chineseRemainder hc).toRingHom) hz)

theorem g_pair (hc : p.Coprime r) (c : ZMod p) (e : ZMod r) (z : ZMod (p*r)) :
    g (multiplier hc c e) z = pair hc (g c) (g e) z := by
  have he : IsUnit z ↔ IsUnit (chineseRemainder hc z).1 ∧ IsUnit (chineseRemainder hc z).2 := by
    rw [← Prod.isUnit_iff]
    exact (isUnit_map_iff (chineseRemainder hc) z).symm
  by_cases hu : IsUnit z
  · obtain ⟨hu₁,hu₂⟩ := he.mp hu
    simp only [g,hu,pair,hu₁,hu₂,ite_true]
    rw [std_crt hc,map_mul (chineseRemainder hc),multiplier,
      RingEquiv.apply_symm_apply, project_unit hc hu]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [mul_assoc (r:ZMod p),mul_assoc (p:ZMod r),
      mul_right_comm (r:ZMod p),mul_right_comm (p:ZMod r),
      mul_inv_of_unit _ ((isUnit_iff_coprime _ _).mpr hc.symm),
      mul_inv_of_unit _ ((isUnit_iff_coprime _ _).mpr hc),one_mul,one_mul]
  · have hn := mt he.mpr hu
    simp only [pair,g,hu,ite_false]
    by_cases h : IsUnit (chineseRemainder hc z).1
    · simp only [ite_eq_right (show ¬ IsUnit (chineseRemainder hc z).2 from fun h' ↦ hn ⟨h,h'⟩),mul_zero]
    · simp only [ite_eq_right h,zero_mul]

theorem hat_twist_pair (hc : p.Coprime r) (hc₁ : c ≠ 0) (hc₂ : e ≠ 0)
    (v : ZMod (p*r)) :
    ‖hat (pair hc (twist c) (twist e)) v‖ ≤ 16 * √((p*r:ℕ):ℝ) := by
  rw [hat_pair,norm_mul,Nat.cast_mul,sqrt_mul (by positivity)]
  exact (mul_le_mul (twist_bound hc₁ _) (twist_bound hc₂ _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [Fact r.Prime] in
theorem error_at_scale (hr : 2 ≤ R) (hp : R < p) (c z : ZMod p) :
    ‖twist c z - g c z‖ ≤ 2/R := by
  refine (twist_error c z).trans ?_
  rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : 0 < R)]
  linarith

theorem pair_error (hr : 2 ≤ R) (hp : R < p) (ht : R < r)
    (hc : p.Coprime r) (c : ZMod p) (e : ZMod r) (z : ZMod (p*r)) :
    ‖pair hc (twist c) (twist e) z - g (multiplier hc c e) z‖ ≤ 6/R := by
  rw [g_pair,pair,pair]
  generalize (chineseRemainder hc z).1 = a
  generalize (chineseRemainder hc z).2 = b
  rw [show twist c a * twist e b - g c a * g e b =
    (twist c a-g c a)*twist e b + g c a*(twist e b-g e b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h : 0 < R := by linarith
  exact (add_le_add (mul_le_mul (error_at_scale hr hp _ _) (twist_le _ _)
      (norm_nonneg _) (by positivity))
    (mul_le_mul (g_le _ _) (error_at_scale hr ht _ _)
      (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem pair_le (hc : p.Coprime r) (c : ZMod p) (e : ZMod r) (z : ZMod (p*r)) :
    ‖pair hc (twist c) (twist e) z‖ ≤ 4 := by
  rw [pair,norm_mul]
  exact (mul_le_mul (twist_le _ _) (twist_le _ _) (norm_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

end Smooth

end
end
end Residues
