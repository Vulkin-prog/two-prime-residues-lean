module

public import PrimeResidues.PrimeTransform
public import FreeNumerator.Estermann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ordinary complete transform of a reciprocal phase -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving FreeNumerator.Kl

variable [NeZero d]

theorem sum_over_units (f : ZMod d → ℂ) :
    (∑ e : ZMod d, if IsUnit e then f e else 0) = ∑ e : (ZMod d)ˣ, f e := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun u _ ↦ u.val) (by intro u _; simp)
    (fun _ _ _ _ h ↦ Units.ext h) ?_ (fun _ _ ↦ rfl)
  intro x hx
  obtain ⟨u,rfl⟩ := (mem_filter.mp hx).2
  exact ⟨u,mem_univ _,rfl⟩

theorem complete_g (a b : ℤ) :
    hat (g (a:ZMod d)) (b:ZMod d) = K d a b := by
  unfold hat
  simp only [g,ite_mul,zero_mul]
  rw [sum_over_units]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [inv_coe_unit,←AddChar.map_add_eq_mul,add_comm]

theorem complete_g_bound (b : ZMod d) {a : ZMod d} (ha : IsUnit a) :
    ‖hat (g a) b‖ ≤ (d.divisors.card:ℝ)*√(d:ℝ) := by
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective b
  rw [complete_g]
  exact unit_estimate d u v ha

theorem compare_hat {f g : ZMod d → ℂ} (h : ∀ z, ‖f z - g z‖ ≤ C) (v : ZMod d) :
    ‖hat f v - hat g v‖ ≤ (d:ℝ)*C := by
  rw [hat,hat,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have eq : (d:ℝ)*C = ∑ _ : ZMod d, C := by simp [ZMod.card]
  rw [eq]
  refine sum_le_sum fun z _ ↦ ?_
  rw [←sub_mul,norm_mul,AddChar.norm_apply,mul_one]
  exact h z

end Smooth

end
end
end Residues
