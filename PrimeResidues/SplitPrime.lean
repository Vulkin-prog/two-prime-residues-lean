module

public import PrimeResidues.MissingPrimes
public import PrimeResidues.ShortProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chinese remaindering of the signed prime discrepancy -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Transfer

open PrimePairs Hyperbola Repeats Distribution Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B U V M N L Q D H K ε η C W : ℝ} {I J : Set ℝ}

def projQ (h : q.Coprime t) (a : (ZMod (q*t))ˣ) :=
  Units.map ((RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom).toMonoidHom a

def projT (h : q.Coprime t) (a : (ZMod (q*t))ˣ) :=
  Units.map ((RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom).toMonoidHom a

theorem product_iff (h : q.Coprime t) (a : (ZMod (q*t))ˣ) (m n : ℕ) :
    (m:ZMod (q*t))*n = a.val ↔
      (m:ZMod q)*n = (projQ h a).val ∧ (m:ZMod t)*n = (projT h a).val := by
  rw [← (ZMod.chineseRemainder h).injective.eq_iff,map_mul,map_natCast,map_natCast,Prod.ext_iff]
  rfl

def oscillation (u : (ZMod t)ˣ) (v : (ZMod q)ˣ) (z : ℕ × ℕ) :=
  if (z.1:ZMod q)*z.2 = v.val then kernel u z.1 z.2 else 0

def firstPiece (u : (ZMod t)ˣ) (v : (ZMod q)ˣ) (S T : Finset ℕ) :=
  ∑ z ∈ S ×ˢ T, oscillation u v z

theorem simple_iff (ht : t.Prime) (m n : ℕ) :
    (m*n).Coprime t ↔ (m:ZMod t)*n ≠ 0 := by
  rw [Nat.coprime_comm,ht.coprime_iff_not_dvd,← Nat.cast_mul,ne_eq,
    ZMod.natCast_eq_zero_iff]

theorem split_delta (ht : t.Prime) (h : q.Coprime t) (a : (ZMod (q*t))ˣ) (z : ℕ × ℕ) :
    delta a z = oscillation (projT h a) (projQ h a) z +
      1/((t:ℝ)-1) * (if (z.1*z.2).Coprime t then delta (projQ h a) z else 0) := by
  unfold delta indicator oscillation kernel
  rw [Nat.totient_mul h,Nat.totient_prime ht,Nat.cast_mul,Nat.cast_sub ht.one_le,
    Nat.cast_one,mul_inv,Int.cast_natCast,Int.cast_natCast]
  simp only [product_iff h, Nat.coprime_mul_iff_right, simple_iff ht,ite_and]
  split_ifs <;> ring


theorem slice_erase (ht : t.Prime) (hs : ∀ p ∈ S, p.Prime) (hr : ∀ p ∈ T, p.Prime) :
    (S ×ˢ T).filter (fun z => (z.1*z.2).Coprime t) = S.erase t ×ˢ T.erase t := by
  ext z
  rw [mem_filter,mem_product,mem_product,mem_erase,mem_erase,Nat.coprime_mul_iff_left]
  by_cases hl : z.1 ∈ S
  · by_cases hv : z.2 ∈ T
    · rw [Nat.coprime_primes (hs _ hl) ht,Nat.coprime_primes (hr _ hv) ht]
      simp only [hl,hv,true_and,and_true]
    · simp [hv]
  · simp [hl]

theorem split_rectangle (ht : t.Prime) (h : q.Coprime t) (hs : ∀ p ∈ S, p.Prime)
    (hr : ∀ p ∈ T, p.Prime) (a : (ZMod (q*t))ˣ) :
    sumOn a (S ×ˢ T) = firstPiece (projT h a) (projQ h a) S T +
      1/((t:ℝ)-1) * sumOn (projQ h a) (S.erase t ×ˢ T.erase t) := by
  unfold sumOn firstPiece
  simp only [split_delta ht h a, sum_add_distrib,← mul_sum]
  rw [← sum_filter,slice_erase ht hs hr]

def qClass (q t : ℕ) (a : (ZMod (q*t))ˣ) : (ZMod q)ˣ :=
  if h : q.Coprime t then projQ h a else 1

def tClass (q t : ℕ) (a : (ZMod (q*t))ˣ) : (ZMod t)ˣ :=
  if h : q.Coprime t then projT h a else 1

def firstCost (q t : ℕ) (a : (ZMod (q*t))ˣ) (S T : Finset ℕ) :=
  |firstPiece (tClass q t a) (qClass q t a) S T|

def secondCost (L : ℝ) (q : ℕ) (S T : Finset ℕ) :=
  25 * ((q.totient:ℝ)⁻¹ * twist L S T q)

theorem split_bound (hl : 1 ≤ log X) (hq : 0 < q) (hu : (q:ℝ) ≤ X^2)
    (ht : t.Prime) (h : q.Coprime t) (hs : ∀ p ∈ S, p.Prime)
    (hr : ∀ p ∈ T, p.Prime) (a : (ZMod (q*t))ˣ) :
    |sumOn a (S ×ˢ T)| ≤ firstCost q t a S T +
      1/((t:ℝ)-1) * secondCost (log X) q S T := by
  have hp : (1:ℝ) < t := by exact_mod_cast ht.one_lt
  have hw : 0 ≤ 1/((t:ℝ)-1) := by positivity
  rw [split_rectangle ht h hs hr a]
  refine (abs_add_le _ _).trans ?_
  simp only [firstCost,tClass,qClass,dite_eq_left h,abs_mul,abs_of_nonneg hw]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (removed_rectangle hl hq hu hs hr (projQ h a) t) hw)

end Transfer

end
end
end Residues
