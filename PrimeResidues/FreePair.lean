module

public import PrimeResidues.EdgeFunction
public import PrimeResidues.UniformTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit multiplicity of the adjusted multiplier from the two free frequencies -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Frequencies

theorem fiber_bound {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Finset ι) (g : ι → κ) (f : κ → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hc : ∀ y, ((T.filter fun x ↦ g x = y).card:ℝ) ≤ C) :
    ∑ x ∈ T, f (g x) ≤ C * ∑ y, f y := by
  rw [←sum_fiberwise' T g f,mul_sum]
  exact sum_le_sum (fun y _ ↦ by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc y) (hf y))

theorem class_cap (hr : 0 < R) (hh : R ≤ H) (hp : R ≤ p) (x : ℤ) :
    (((interval H).filter fun z : ℤ ↦ (z:ZMod p) = (x:ZMod p)).card:ℝ) ≤ 3*H/R := by
  apply class_count hr hh hp
  · exact fun a ha ↦ (mem_interval (hr.le.trans hh) _).mp (mem_filter.mp ha).1
  · intro a ha b hb
    exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      ((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm)

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] (E : Edge q p r) {h' : ℤ}

namespace Edge

theorem free_pair (hr : 0 < R) (hh : R ≤ H) (hp : R ≤ p) (ht : R ≤ r)
    (f : ZMod (p*r) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ h ∈ interval H, ∑ h' ∈ interval H, f (E.adjusted h h') ≤
      (3*H/R)^2 * ∑ z, f z := by
  let T := interval H ×ˢ interval H
  let φ (x : ℤ × ℤ) := E.adjusted x.1 x.2
  rw [←sum_product']
  apply fiber_bound T φ f hf
  intro z
  rcases (T.filter fun x ↦ φ x = z).eq_empty_or_nonempty with h|⟨⟨a,b⟩,h⟩
  · rw [h,card_empty,Nat.cast_zero]; exact sq_nonneg _
  have he : z = E.adjusted a b := (mem_filter.mp h).2.symm
  have ht' : (T.filter fun x ↦ φ x = z) ⊆
      ((interval H).filter fun x : ℤ ↦ (x:ZMod r) = (a:ZMod r)) ×ˢ
      ((interval H).filter fun x : ℤ ↦ (x:ZMod p) = (b:ZMod p)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hu,hv⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := (E.fibres x y a b).mp (hv.trans he)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hu).1,hx⟩,
      mem_filter.mpr ⟨(mem_product.mp hu).2,hy⟩⟩
  refine (Nat.cast_le.mpr (card_le_card ht')).trans ?_
  rw [card_product,Nat.cast_mul,sq]
  have := hr.trans_le hh
  exact mul_le_mul (class_cap hr hh ht a) (class_cap hr hh hp b)
    (Nat.cast_nonneg _) (by positivity)

end Edge

end Smooth

end
end
end Residues
