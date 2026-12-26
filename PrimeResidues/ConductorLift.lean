module

public import PrimeResidues.DistinctPaths
public import FreeNumerator.Estermann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting the Weil estimate at the actual common conductor -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

open FreeNumerator.Kl

theorem totient_upper (hd : 0 < d) (hq : 0 < q) :
    (d*q).totient ≤ d*q.totient := by
  have he : (((d*q).totient:ℕ):ℚ) ≤ (d:ℚ)*q.totient := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors,
      Nat.cast_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply prod_le_prod_of_subset_of_le_one₀
      (Nat.primeFactors_mono (dvd_mul_left q d) (mul_ne_zero hd.ne' hq.ne'))
    · intro p hp
      have h : (1:ℚ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  exact_mod_cast he

theorem lift_base [NeZero q] [NeZero d] [NeZero (d*q)] (a b : ℤ) :
    ‖K (d*q) (d*a) (d*b)‖ ≤ (d:ℝ)*‖K q a b‖ := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have he := congrArg (fun z : ℂ ↦ ‖z‖) (inflate (d:=d) (q:=q) a b)
  simp only [norm_mul,Complex.norm_natCast] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
  rw [he,←mul_assoc,mul_comm (q.totient:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast totient_upper (NeZero.pos d) (NeZero.pos q)

theorem primitive [NeZero q] (ha : common q a b = 1) :
    ‖K q a b‖ / q ≤ (q.divisors.card:ℝ) / √(q:ℝ) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he := estermann q a b
  rw [bound,ha,Nat.cast_one,sqrt_one,mul_one] at he
  refine (div_le_div_of_nonneg_right he hq.le).trans_eq ?_
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,Real.mul_self_sqrt hq.le]

theorem scale_down (q : ℕ) [NeZero q] (a b : ℤ)
    (he : d = common q a b) :
    ‖K q a b‖ / q ≤ ((q/d).divisors.card:ℝ) / √((q/d:ℕ):ℝ) := by
  have hp : 0 < d := he.symm ▸ (common_pos (NeZero.pos q) a b)
  have hd : d ∣ q := he.symm ▸ Nat.gcd_dvd_left q (a.gcd b)
  have hdiv : (d:ℤ) ∣ a.gcd b := by
    exact_mod_cast (show d ∣ a.gcd b from he.symm ▸ Nat.gcd_dvd_right q (a.gcd b))
  obtain ⟨x,hx⟩ := hdiv.trans (Int.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ := hdiv.trans (Int.gcd_dvd_right _ _)
  obtain ⟨t,ht⟩ := hd
  subst a b q
  have hp' : 0 < d*t := NeZero.pos _
  have ht' : 0 < t := Nat.pos_of_mul_pos_left hp'
  have : NeZero t := ⟨ht'.ne'⟩
  have : NeZero d := ⟨hp.ne'⟩
  rw [common_factor] at he
  have hi : common t x y = 1 := Nat.mul_left_cancel hp (he.symm.trans (mul_one _).symm)
  rw [Nat.mul_div_cancel_left _ hp]
  refine le_trans ?_ (primitive hi)
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr hp
  rw [Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (lift_base x y) (by positivity)).trans_eq ?_
  exact mul_div_mul_left _ _ h.ne'

def complete [NeZero q] (A B : ZMod q) :=
  (∑ w : (ZMod q)ˣ, stdAddChar (A*w.val + B*(↑w⁻¹:ZMod q))) / (q:ℂ)

def vanishes (d : ℕ) (u : ZMod q) := ∀ hd : d ∣ q, castHom hd (ZMod d) u = 0

theorem vanishes_iff {u : ZMod q} (hd : d ∣ q) :
    vanishes d u ↔ castHom hd (ZMod d) u = 0 := ⟨fun h ↦ h hd,fun h _ ↦ h⟩

theorem lift_vanish {a : ℤ} (ha : (d:ℤ) ∣ a) : vanishes d (a:ZMod q) := by
  intro hd
  obtain ⟨t,rfl⟩ := ha
  rw [map_intCast,Int.cast_mul,Int.cast_natCast,natCast_self,zero_mul]

theorem weil [NeZero q] (A B : ZMod q) :
    ∃ δ : ℕ, δ ∣ q ∧ (∀ d : ℕ, d ∣ q/δ → vanishes d A ∧ vanishes d B) ∧
      ‖complete A B‖ ≤ (δ.divisors.card:ℝ) / √(δ:ℝ) := by
  obtain ⟨a,rfl⟩ := intCast_surjective A
  obtain ⟨b,rfl⟩ := intCast_surjective B
  have hd : common q b a ∣ q := Nat.gcd_dvd_left q (b.gcd a)
  refine ⟨q / common q b a,Nat.div_dvd_of_dvd hd,?_,?_⟩
  · intro d hx
    have hu := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (NeZero.pos _)
    have he : q / (q / common q b a) = common q b a :=
      Nat.div_eq_of_eq_mul_right hu (Nat.div_mul_cancel hd).symm
    rw [he] at hx
    have hz : (d:ℤ) ∣ (b.gcd a:ℤ) := by
      exact_mod_cast hx.trans (Nat.gcd_dvd_right _ _)
    exact ⟨lift_vanish (hz.trans (Int.gcd_dvd_right b a)),
      lift_vanish (hz.trans (Int.gcd_dvd_left b a))⟩
  · rw [complete,norm_div,Complex.norm_natCast]
    exact scale_down q b a rfl

end Conductors

end
end
end Residues
