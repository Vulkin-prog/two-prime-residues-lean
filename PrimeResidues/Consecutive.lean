module

public import PrimeResidues.Cutoff
public import PrimeResidues.SixthMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact parametrization of any translated integer progression -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Repeats Moving

theorem progresses [NeZero q] (a b : ℤ) (w : ZMod q) :
    ∃ z : ℤ, ∀ f : ℤ → ℂ,
    (∑ x ∈ progression (Ico a b) w, f x) =
    ∑ i ∈ range (progression (Ico a b) w).card, f (z+(q:ℤ)*i) := by
  let T := progression (Ico a b) w
  change ∃ z : ℤ, ∀ f : ℤ → ℂ, (∑ x ∈ T, f x) =
    ∑ i ∈ range T.card, f (z+(q:ℤ)*i)
  rcases T.eq_empty_or_nonempty with h|h
  · exact ⟨0,fun _ ↦ by simp [h]⟩
  let m := T.min' h
  let n := T.max' h
  let φ (i : ℕ) := m+(q:ℤ)*i
  have hm : m ∈ T := min'_mem _ _
  have hn : n ∈ T := max'_mem _ _
  have hq : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
  have hi : StrictMono φ := by
    intro x y he
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr he) hq) _
  have aux (x) (hx : x ∈ T) : ∃ i : ℕ, φ i = x := by
    obtain ⟨i,hi⟩ := same hx hm
    have hpos : 0 ≤ i := nonneg_of_mul_nonneg_right
      (hi ▸ sub_nonneg.mpr (show m ≤ x from min'_le _ _ hx) : 0 ≤ (q:ℤ)*i) hq
    refine ⟨i.toNat,?_⟩
    rw [show φ i.toNat = m+(q:ℤ)*(i.toNat:ℤ) from rfl,Int.toNat_of_nonneg hpos,←hi]
    omega
  obtain ⟨j,hj⟩ := aux n hn
  have he : T = (range (j+1)).image φ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := aux x hx
      have hle : φ i ≤ φ j := hj.symm ▸ (show φ i ≤ n from le_max' _ _ hx)
      exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr (hi.le_iff_le.mp hle)),rfl⟩
    · intro hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      obtain ⟨hma,hmw⟩ := mem_filter.mp hm
      have hle : φ i ≤ n := (hi.monotone (Nat.le_of_lt_succ (mem_range.mp hi'))).trans_eq hj
      have hge : m ≤ φ i := le_add_of_nonneg_right (by positivity)
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hma).1.trans hge,
        hle.trans_lt (mem_Ico.mp (mem_filter.mp hn).1).2⟩,?_⟩
      simp [φ,hmw]
  refine ⟨m,fun f ↦ ?_⟩
  rw [he,card_image_of_injective _ hi.injective,card_range,sum_image hi.injective.injOn]

theorem progression_g [NeZero q] [NeZero d] (a b t : ℤ)
    (w : ZMod q) (x : ZMod d) (hc : q.Coprime d)
    (hl : (progression (Ico a b) w).card ≤ L) :
    ‖∑ z ∈ progression (Ico a b) w, g x ((z+t:ℤ):ZMod d)‖ ≤
      largest L (x*(q:ZMod d)⁻¹) := by
  obtain ⟨z,hz⟩ := progresses a b w
  rw [hz]
  let y := ((z+t:ℤ):ZMod d)*(q:ZMod d)⁻¹
  have he (i : ℕ) :
      g x ((z+(q:ℤ)*i + t:ℤ):ZMod d) = g (x*(q:ZMod d)⁻¹) (y+i) := by
    have hu := (isUnit_iff_coprime _ _).mpr hc
    rw [←change_unit hu]
    congr 1
    unfold y
    push_cast
    rw [mul_add,mul_left_comm,mul_inv_of_unit _ hu,mul_one]
    ring
  simp_rw [he]
  exact le_largest hl _ _

end Smooth

end
end
end Residues
