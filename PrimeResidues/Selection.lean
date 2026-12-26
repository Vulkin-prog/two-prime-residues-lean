module

public import PrimeResidues.ConductorLift
public import PrimeResidues.SelectedDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common finite set of working divisors and a uniform conductor loss -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

structure Selection (q : ℕ) (R ε C : ℝ) (T : Finset ℕ) : Prop where
  scale : 1 < R
  modulus : R^18 ≤ q
  small : 0 < ε
  upper : ε ≤ 1/2
  cost : 1 ≤ C
  bound : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε
  length : (T.card:ℝ) ≤ C*R^ε
  divides : ∀ d ∈ T, d ∣ q
  covers : ∀ δ : ℕ, δ ∣ q → ∃ d ∈ T, d ∣ q/δ ∧ R^18 ≤ (d:ℝ)*δ

theorem selection_exists (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 < R → ∀ q : ℕ, R^18 ≤ q →
      ∃ T : Finset ℕ, Selection q R ε C T := by
  obtain ⟨A,hA,h⟩ := working_set 18 (by decide) he
  obtain ⟨B,hB,hb⟩ := PrimeVariance.divisor_bound he
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  intro R hR q hq
  obtain ⟨D,hD,hd⟩ := h R hR q hq
  have hr := zero_lt_one.trans hR
  refine ⟨D.filter (· ∣ q),hR,hq,he,hu,le_max_of_le_right hB,
    fun n hn ↦ (hb n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    ?_,fun d h ↦ (mem_filter.mp h).2,?_⟩
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hD.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro δ hδ
    obtain ⟨d,h₁,h₂,h₃⟩ := hd δ hδ
    exact ⟨d,mem_filter.mpr ⟨h₁,h₂.trans (Nat.div_dvd_of_dvd hδ)⟩,h₂,h₃⟩

def low (R : ℝ) (d : ℕ) := max (R^3) (R^18 / d)

def loss (R ε C : ℝ) (d : ℕ) := C*R^(18*ε)/√(low R d)

theorem low_pos (hr : 0 < R) (d : ℕ) : 0 < low R d :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem loss_nonneg (hr : 0 < R) (hc : 1 ≤ C) (ε : ℝ) (d : ℕ) : 0 ≤ loss R ε C d :=
  div_nonneg (mul_nonneg (zero_le_one.trans hc) (rpow_nonneg hr.le _)) (sqrt_nonneg _)

namespace Selection

variable (P : Selection q R ε C T)
include P

theorem pos : 0 < R := zero_lt_one.trans P.scale
theorem qp : 0 < q := by exact_mod_cast (pow_pos P.pos 18).trans_le P.modulus
theorem dp (hd : d ∈ T) : 0 < d := Nat.pos_of_dvd_of_pos (P.divides _ hd) P.qp
theorem hp (hd : d ∈ T) : 1 ≤ (d:ℝ) := by exact_mod_cast P.dp hd

theorem cap (hd : d ∈ T) : low R d ≤ R^18 :=
  max_le (pow_le_pow_right₀ P.scale.le (by decide)) (div_le_self (pow_nonneg P.pos.le _) (P.hp hd))

theorem tau_loss (hd : d ∈ T) (hu : low R d ≤ (δ:ℝ)) :
    (δ.divisors.card:ℝ)/√(δ:ℝ) ≤ loss R ε C d := by
  have hr := P.pos
  have hc := zero_lt_one.trans_le P.cost
  have ht := low_pos hr d
  have hδ := ht.trans_le hu
  have ha := rpow_le_rpow_of_nonpos ht hu (sub_nonpos.mpr P.upper)
  rw [rpow_sub hδ,rpow_sub ht,←sqrt_eq_rpow,←sqrt_eq_rpow] at ha
  have he : (low R d)^ε ≤ R^(18*ε) := by
    refine (rpow_le_rpow ht.le (P.cap hd) P.small.le).trans_eq ?_
    simpa using (rpow_natCast_mul hr.le 18 ε).symm
  unfold loss
  refine (div_le_div_of_nonneg_right (P.bound δ (by exact_mod_cast hδ.ne'))
    (sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ha.trans (div_le_div_of_nonneg_right he
    (sqrt_nonneg _))) hc.le

end Selection

def exception (R : ℝ) (T : Finset ℕ) (u : ZMod q) :=
  ∃ d ∈ T, R^15 ≤ d ∧ vanishes d u

theorem Selection.complete_cover (P : Selection q R ε C T) [NeZero q]
    {u : ZMod q} (hu : ¬ exception R T u) (v : ZMod q) :
    ‖complete u v‖ ≤
      ∑ d ∈ T, if vanishes d u ∧ vanishes d v then loss R ε C d else 0 := by
  obtain ⟨δ,hd,hz,hk⟩ := weil u v
  obtain ⟨d,hT,h₁,h₂⟩ := P.covers δ hd
  have hr := P.pos
  have ht := hz d h₁
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (P.dp hT)
  have he : low R d ≤ δ := by
    refine max_le ?_ ((div_le_iff₀ hp).mpr (by rwa [mul_comm]))
    by_contra! h
    apply hu
    refine ⟨d,hT,?_,ht.1⟩
    refine le_of_mul_le_mul_right ?_ (pow_pos hr 3)
    rw [←pow_add]
    exact h₂.trans (mul_le_mul_of_nonneg_left h.le hp.le)
  refine (hk.trans (P.tau_loss hT he)).trans ?_
  have hn (n) (_ : n ∈ T) :
      0 ≤ if vanishes n u ∧ vanishes n v then loss R ε C n else 0 := by
    split
    · exact loss_nonneg hr P.cost _ _
    · exact le_rfl
  simpa only [ite_eq_left ht] using single_le_sum hn hT

end Conductors

end
end
end Residues
