module

public import PrimeResidues.CollisionSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness of the second multiplier and lifting a small congruence -/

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


def window (U : ℕ) := Ico U (2*U)

def cell (A : ZMod D → ZMod D) (x : ZMod D) (p : ℕ × ℕ) :=
  (x * (p.1:ZMod D)⁻¹,(A x + p.2) * (p.1:ZMod D)⁻¹)

theorem second_multiplier (hv : IsUnit (v:ZMod D)) (h : cell A y (v,b) = cell A x (u,a)) :
    y = x * (u:ZMod D)⁻¹ * v := by
  have he : y * (v:ZMod D)⁻¹ = x * (u:ZMod D)⁻¹ := congrArg Prod.fst h
  rw [←he,mul_assoc,ZMod.inv_mul_of_unit _ hv,mul_one]

theorem origin_eq (hu : IsUnit (u:ZMod D)) (hv : IsUnit (v:ZMod D))
    (h : cell A y (v,b) = cell A x (u,a)) :
    (a:ZMod D) * v - (b:ZMod D) * u = u * A y - v * A x := by
  have he : (A y + b) * (v:ZMod D)⁻¹ = (A x + a) * (u:ZMod D)⁻¹ :=
    congrArg Prod.snd h
  apply origin_collision
  have e := ZMod.inv_mul_of_unit _ hu
  have e' := ZMod.inv_mul_of_unit _ hv
  linear_combination -(u:ZMod D)*(v:ZMod D)*he -
    (A x+a)*(v:ZMod D)*e + (A y+b)*(u:ZMod D)*e'

theorem size_product (hu : u ∈ window U) (ha : a < M) :
    a*u ≤ M*(2*U) := Nat.mul_le_mul ha.le (mem_Ico.mp hu).2.le

theorem lift_eq (hD : 4*M*U < D) (hu : u ∈ window U) (hv : v ∈ window U)
    (ha : a < M) (hb : b < M) (hc : c < M) (hd : d < M)
    (h : (a:ZMod D) * v - (b:ZMod D)*u = (c:ZMod D)*v - (d:ZMod D)*u) :
    a*v+d*u = c*v+b*u := by
  have h₁ : a*v+d*u < D := by linarith [size_product hv ha,size_product hu hd]
  have h₂ : c*v+b*u < D := by linarith [size_product hv hc,size_product hu hb]
  have he : ((a*v+d*u:ℕ):ZMod D) = ((c*v+b*u:ℕ):ZMod D) := by
    push_cast
    linear_combination h
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at he
  exact he

def meetings (A : ZMod D → ZMod D) (x y : ZMod D) (M u v : ℕ) :=
  ((range M) ×ˢ (range M)).filter fun z ↦ cell A y (v,z.2) = cell A x (u,z.1)

theorem meetings_bound (hU : 0 < U) (hm : U ≤ M) (hD : 4*M*U < D)
    (hu : u ∈ window U) (hv : v ∈ window U)
    (hu' : IsUnit (u:ZMod D)) (hv' : IsUnit (v:ZMod D))
    (A : ZMod D → ZMod D) (x y : ZMod D) :
    ((meetings A x y M u v).card:ℝ) ≤ 2*(M:ℝ)/U * (u.gcd v:ℝ) := by
  refine pair_count hU (mem_Ico.mp hu).1 hm _ (fun _ h ↦
    mem_range.mp (mem_product.mp (mem_filter.mp h).1).1) ?_
  intro r hr s hs
  obtain ⟨hl,he⟩ := mem_filter.mp hr
  obtain ⟨hl',he'⟩ := mem_filter.mp hs
  simp only [mem_product,mem_range] at hl hl'
  exact lift_eq hD hu hv hl.1 hl.2 hl'.1 hl'.2
    ((origin_eq hu' hv' he).trans (origin_eq hu' hv' he').symm)


end Moving

end
end
end Residues
