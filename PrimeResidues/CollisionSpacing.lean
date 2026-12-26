module

public import PrimeResidues.RowInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing of the first coordinate in an integer equation -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

variable {u v x y a b c d : ℕ} {S T : Finset ℕ}

def gap (u v : ℕ) := u / u.gcd v

theorem gap_eq (u v : ℕ) : u.gcd v * gap u v = u :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem gap_pos (hu : 0 < u) (v : ℕ) : 0 < gap u v :=
  Nat.div_pos (Nat.gcd_le_left v hu) (Nat.gcd_pos_of_pos_left v hu)

theorem step_divides (hu : 0 < u)
    (h : a*v + d*u = c*v + b*u) : gap u v ∣ a-c := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  have hv : u.gcd v * (v / u.gcd v) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc : (gap u v).Coprime (v / u.gcd v) := Nat.coprime_div_gcd_div_gcd hg
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [gap_eq,mul_left_comm,hv,Nat.sub_mul]
  have he : a*v-c*v = (b-d)*u := by rw [Nat.sub_mul];omega
  rw [he]
  exact dvd_mul_left _ _

theorem common_block (hu : 0 < u) (h : a*v + d*u = c*v + b*u)
    (he : a / gap u v = c / gap u v) : a = c ∧ b = d := by
  have hp := gap_pos hu v
  have hd := step_divides hu h
  have hd' := step_divides hu h.symm
  have hx := Nat.div_add_mod a (gap u v)
  have hy := Nat.div_add_mod c (gap u v)
  have hm := Nat.mod_lt a hp
  have hn := Nat.mod_lt c hp
  rw [he] at hx
  have he' : a = c := by
    rcases lt_trichotomy a c with h'|h'|h'
    · have := Nat.le_of_dvd (show 0 < c-a by omega) hd'
      omega
    · exact h'
    have := Nat.le_of_dvd (show 0 < a-c by omega) hd
    omega
  rw [he'] at h
  exact ⟨he',Nat.eq_of_mul_eq_mul_right hu (Nat.add_left_cancel h.symm)⟩

theorem pair_count (hU : 0 < U) (hu : U ≤ u) (hm : U ≤ M)
    (T : Finset (ℕ × ℕ)) (hx : ∀ a ∈ T, a.1 < M)
    (hh : ∀ a ∈ T, ∀ b ∈ T, a.1*v+b.2*u = b.1*v+a.2*u) :
    (T.card:ℝ) ≤ (2*(M:ℝ)/U) * (u.gcd v:ℝ) := by
  have hp := hU.trans_le hu
  have hi : Set.InjOn (fun a : ℕ × ℕ ↦ a.1/gap u v) T := by
    intro a ha b hb he
    exact Prod.ext_iff.mpr (common_block hp (hh a ha b hb) he)
  have hc := card_le_card_of_injOn _ (t:=Iic (M/gap u v))
    (fun a ha ↦ mem_Iic.mpr (Nat.div_le_div_right (hx a ha).le)) hi
  rw [Nat.card_Iic] at hc
  have hg := Nat.gcd_pos_of_pos_left v hp
  have h₁ : M/gap u v * U ≤ M * u.gcd v := by
    refine le_trans (Nat.mul_le_mul_left _ hu) ?_
    have he := Nat.mul_le_mul_left (u.gcd v) (Nat.mul_div_le M (gap u v))
    rw [←mul_assoc,gap_eq,mul_comm,mul_comm (u.gcd v)] at he
    exact he
  have h₂ : U ≤ M * u.gcd v := hm.trans (Nat.le_mul_of_pos_right _ hg)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := Nat.mul_le_mul_right U hc
  rw [Nat.add_mul,one_mul] at he
  exact_mod_cast (show T.card*U ≤ 2*M*u.gcd v by linarith)


end Moving

end
end
end Residues
