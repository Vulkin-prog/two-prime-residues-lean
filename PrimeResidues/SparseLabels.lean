module

public import PrimeResidues.MinorScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded number of exceptional primes for all the relations at once -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

def Labels (S : Finset ℕ) (R : ℝ) (q : ℕ) := ∀ p ∈ S,
  p.Prime ∧ R < p ∧ (p:ℝ) ≤ 2*R ∧ IsUnit (p:ZMod q)

theorem Labels.card (hl : Labels S R q) (hr : 0 ≤ R) : (S.card:ℝ) ≤ 2*R := by
  have he : S ⊆ Icc 1 ⌊2*R⌋₊ := fun p hp ↦
    mem_Icc.mpr ⟨(hl _ hp).1.pos,Nat.le_floor (hl _ hp).2.2.1⟩
  have hm := card_le_card he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hm
  exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))

theorem Labels.rare (hl : Labels S R q) (hr : 1 < R)
    {E : ℤ} (he : E ≠ 0) (hh : |(E:ℝ)| ≤ R^k) :
    (S.filter (fun p : ℕ ↦ (p:ℤ) ∣ E)).card ≤ k := by
  let T := S.filter (fun p : ℕ ↦ (p:ℤ) ∣ E)
  have he' : E.natAbs ≠ 0 := by omega
  have hs : T ⊆ E.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hl _ hp).1,by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd,he'⟩
  have hd : (∏ p ∈ T, p) ∣ E.natAbs :=
    (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  have hx : (∏ p ∈ T, (p:ℝ)) ≤ E.natAbs := by
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hd)
  rw [Nat.cast_natAbs,Int.cast_abs] at hx
  apply (pow_le_pow_iff_right₀ hr).mp
  have hp := prod_le_prod₀ (s:=T) (fun _ _ ↦ zero_le_one.trans hr.le)
    (fun p h ↦ (hl p (mem_filter.mp h).1).2.1.le)
  rw [prod_const] at hp
  exact hp.trans (hx.trans hh)

structure Relation (S : Finset ℕ) (H : ℝ) (u : Fin d → ZMod q) where
  p : ℕ
  z : ℤ
  a : Fin d → ℤ
  mem : p ∈ S
  num : |(z:ℝ)| ≤ 2*H
  coeff : ∀ i, |(a i:ℝ)| ≤ 2*H
  eq : (z : ZMod q) = (p:ZMod q) * ∑ i, (a i:ZMod q) * u i


theorem cancel_label (hp : p.Prime) {z E : ℤ}
    (h : (p:ℤ) ∣ z * E) (he : ¬ (p:ℤ) ∣ E) : (p:ℤ) ∣ z := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at h
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at he ⊢
  exact (hp.dvd_mul.mp h).resolve_right he

/-- Apart from at most 3(d+1) primes, the new numerator is a multiple of
its denominator for every relation, independently of the target. -/
theorem sparse (hs : Scale R H (d+1) q) (hl : Labels S R q) (u : Fin d → ZMod q) :
    ∃ T ⊆ S, T.card ≤ 3*(d+1) ∧ ∀ x : Relation S H u, x.p ∉ T → (x.p:ℤ) ∣ x.z := by
  let A (x : Relation S H u) (l : Fin d) : ℤ := x.p * x.a l
  have hh := hs.hpos
  have ha (x : Relation S H u) (l) : |(A x l:ℝ)| ≤ 4*R*H := by
    unfold A
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hl _ x.mem).2.2.1 (x.coeff l) (abs_nonneg _)
      (by have := hs.rpos; positivity)).trans_eq (by ring)
  have hc (x : Relation S H u) : (x.z : ZMod q) = ∑ l, (A x l:ZMod q) * u l := by
    rw [x.eq,mul_sum]
    simp only [A,Int.cast_mul,Int.cast_natCast,mul_assoc]
  obtain ⟨r,hr,E,he,he',hh'⟩ :=
    obstruction (A:=A) (v:=Relation.z) u Relation.p (by positivity) ha Relation.num
      (fun r hr ↦ hs.lift hr) hc (fun _ _ ↦ dvd_mul_right _ _)
  have he'' := he'.trans (hs.minor hr)
  refine ⟨_,filter_subset _ _,hl.rare hs.one he he'',?_⟩
  intro x hx
  exact cancel_label (hl _ x.mem).1 (hh' x) fun h ↦ hx (mem_filter.mpr ⟨x.mem,h⟩)

end Frequencies

end
end
end Residues
