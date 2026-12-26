module

public import PrimeResidues.Seed
public import PrimeVariance.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selecting a large divisor with uniformly few divisors, even for an unbounded cofactor -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

theorem minimal_divisor (hx : 1 < X) (hq : X ≤ q) :
    ∃ k : ℕ, k ∣ q ∧ X ≤ k ∧ (k.Prime ∨ (k:ℝ) ≤ X^2) := by
  have he : ∃ k : ℕ, k ∣ q ∧ X ≤ k := ⟨q,dvd_refl q,hq⟩
  let k := Nat.find he
  obtain ⟨hd,hk⟩ := Nat.find_spec he
  change k ∣ q at hd
  change X ≤ k at hk
  have ht : 1 < k := by exact_mod_cast hx.trans_le hk
  refine ⟨k,hd,hk,?_⟩
  by_cases hp : k.Prime
  · exact Or.inl hp
  right
  have lo (d : ℕ) (hd' : d ∣ k) (hlt : d < k) : (d:ℝ) < X := by
    by_contra! h
    exact (not_le.mpr hlt) (Nat.find_min' he ⟨hd'.trans hd,h⟩)
  obtain ⟨d,h1,h2,h3⟩ := Nat.exists_dvd_of_not_prime ht hp
  have hk0 : 0 < k := by omega
  have hd0 := Nat.pos_of_dvd_of_pos h1 hk0
  have h4 := lo _ h1 ((Nat.le_of_dvd hk0 h1).lt_of_ne h3)
  have h5 := lo _ (Nat.div_dvd_of_dvd h1) (Nat.div_lt_self hk0 (by omega))
  nth_rw 1 [←Nat.mul_div_cancel' h1]
  rw [Nat.cast_mul,pow_two]
  exact mul_le_mul h4.le h5.le (by positivity) (by linarith)

theorem select (a : ℕ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 < R → ∀ q : ℕ, R^a ≤ q →
      ∃ k : ℕ, k ∣ q ∧ R^a ≤ k ∧ (k.divisors.card:ℝ) ≤ C*R^ε := by
  have ha' : 0 < (a:ℝ) := by positivity
  obtain ⟨B,hb,ht⟩ := PrimeVariance.divisor_bound
    (by positivity : 0 < ε/(2*(a:ℝ)))
  refine ⟨B+2,by linarith,?_⟩
  intro R hr q hq
  have hr' := zero_lt_one.trans hr
  have hx := one_lt_pow₀ hr ha.ne'
  obtain ⟨k,hd,hk,h⟩ := minimal_divisor hx hq
  refine ⟨k,hd,hk,?_⟩
  have hb' : 0 ≤ B := by linarith
  rcases h with hp | hk'
  · rw [hp.divisors,card_pair hp.ne_one.symm]
    push_cast
    exact le_trans (by linarith : (2:ℝ) ≤ B+2)
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hr.le hε.le))
  · have hk0 : 0 < (k:ℝ) := (zero_lt_one.trans hx).trans_le hk
    have hu := rpow_le_rpow hk0.le hk' (by positivity : 0 ≤ ε/(2*(a:ℝ)))
    rw [←pow_mul,←Real.rpow_natCast,←Real.rpow_mul hr'.le,Nat.cast_mul,Nat.cast_ofNat,
      show (a:ℝ)*2*(ε/(2*a)) = ε by field_simp] at hu
    exact (ht k (by exact_mod_cast hk0.ne')).trans (mul_le_mul (by linarith) hu
      (by positivity) (by positivity))


def reduced (k δ : ℕ) := k / k.gcd δ

theorem reduced_mem (hk : k ≠ 0) (δ : ℕ) : reduced k δ ∈ k.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k δ),hk⟩

theorem reduced_bound {δ : ℕ} (hδ : 0 < δ) (hx : X ≤ k) :
    X ≤ (reduced k δ:ℝ) * δ := by
  refine hx.trans ?_
  have he : k ≤ reduced k δ * δ := calc
    _ = reduced k δ * k.gcd δ := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hδ (Nat.gcd_dvd_right _ _))
  exact_mod_cast he

theorem working_set (a : ℕ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 < R → ∀ q : ℕ, R^a ≤ q →
      ∃ T : Finset ℕ, (T.card:ℝ) ≤ C*R^ε ∧ ∀ δ : ℕ, δ ∣ q →
        ∃ d ∈ T, d ∣ q/δ ∧ R^a ≤ (d:ℝ)*δ := by
  obtain ⟨C,hc,h⟩ := select a ha hε
  refine ⟨C,hc,fun R hr q hq ↦ ?_⟩
  obtain ⟨k,hd,hk,ht⟩ := h R hr q hq
  have hp := zero_lt_one.trans (one_lt_pow₀ hr ha.ne')
  have hk' : 0 < k := by exact_mod_cast hp.trans_le hk
  have hq' : 0 < q := by exact_mod_cast hp.trans_le hq
  refine ⟨k.divisors,ht,fun δ hδ ↦ ⟨reduced k δ,reduced_mem hk'.ne' _,
    working_divisor q k δ hd hδ hk',reduced_bound (Nat.pos_of_dvd_of_pos hδ hq') hk⟩⟩

end Frequencies

end
end
end Residues
