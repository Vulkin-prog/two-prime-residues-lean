module

public import PrimeResidues.LogWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite Mertens upper bound by truncation at the fourth power -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def raw (T : Finset ℕ) := ∏ p ∈ T, (p:ℝ)
def small (S : Finset ℕ) := ∏ p ∈ S, (1+(p:ℝ)⁻¹)

theorem raw_nonneg (T : Finset ℕ) : 0 ≤ raw T := by unfold raw; positivity

theorem small_eq (S : Finset ℕ) :
    small S = ∑ T ∈ S.powerset, (raw T)⁻¹ := by
  unfold small raw
  rw [prod_one_add]
  exact sum_congr rfl fun _ _ ↦ prod_inv_distrib _

theorem small_nonneg (S : Finset ℕ) : 0 ≤ small S := by unfold small; positivity

theorem small_at (S : Finset ℕ) (p : ℕ) :
    ∑ T ∈ S.powerset, (if p ∈ T then log (p:ℝ) else 0) * (raw T)⁻¹ ≤
      log (p:ℝ) / p * small S := by
  simp_rw [ite_mul,zero_mul]
  rw [←sum_filter,small_eq,mul_sum]
  have h := log_natCast_nonneg p
  apply sum_le_sum_of_injOn (fun T : Finset ℕ ↦ T.erase p)
  · intro a ha b hb he
    change a.erase p = b.erase p at he
    rw [← insert_erase (mem_filter.mp ha).2,← insert_erase (mem_filter.mp hb).2,he]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr ((erase_subset p b).trans (mem_powerset.mp (mem_filter.mp hb).1))
  · intro a ha
    unfold raw
    rw [←prod_erase_mul a (fun k ↦ (k:ℝ)) (mem_filter.mp ha).2,mul_inv,div_eq_mul_inv]
    exact le_of_eq (by ring)
  · intro a _ _
    have := raw_nonneg a
    positivity

theorem small_log (hx : 1 ≤ X) (hs : PrimesTo S X) :
    ∑ T ∈ S.powerset, log (raw T) * (raw T)⁻¹ ≤ 2*log X * small S := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (log_weights hx hs) (small_nonneg S))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum (fun p _ ↦ small_at S p))
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl (fun T ht ↦ ?_)
  have he := mem_powerset.mp ht
  rw [←sum_mul,←sum_filter,show S.filter (· ∈ T) = T by
    ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h ↦ he h)]
  exact congrArg (· * (raw T)⁻¹) (hs.subset he).log_prod


theorem small_cut (hx : 1 ≤ X) (hs : PrimesTo S Y) :
    ∑ T ∈ S.powerset, (if raw T ≤ X then (raw T)⁻¹ else 0) ≤ 1 + log X := by
  refine le_trans ?_ (harmonic_floor_le_one_add_log X hx)
  rw [←sum_filter,harmonic_eq_sum_Icc]
  push_cast
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  have inv (T) (ht : T ∈ S.powerset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp ↦ (hs p (mem_powerset.mp ht hp)).1)
  apply sum_le_sum_of_injOn f
  · intro a ha b hb he
    exact (inv a (mem_filter.mp ha).1).symm.trans
      ((congrArg Nat.primeFactors he).trans (inv b (mem_filter.mp hb).1))
  · intro n hn
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨hh,ht⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨Finset.prod_pos (fun p hp ↦ (hs _ (mem_powerset.mp hh hp)).1.pos),
      Nat.le_floor (by rwa [show (f T:ℝ) = raw T from Nat.cast_prod _ _])⟩
  · intro a _
    exact le_of_eq (congrArg Inv.inv (Nat.cast_prod _ _).symm)
  · intros; positivity

theorem small_bound (hx : 1 < X) (hs : PrimesTo S X) :
    small S ≤ 2*(1+4*log X) := by
  have hl := log_pos hx
  have hc := small_cut (one_le_pow₀ hx.le (n:=4)) hs
  rw [log_pow] at hc
  norm_num at hc
  have ht : 4*log X * small S ≤
      4*log X*(∑ T ∈ S.powerset, (if raw T ≤ X^4 then (raw T)⁻¹ else 0)) +
      ∑ T ∈ S.powerset, log (raw T) * (raw T)⁻¹ := by
    rw [small_eq,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum (fun T hh ↦ ?_)
    have hn := raw_nonneg T
    split
    · have h1 : 0 ≤ log (raw T) := by
        unfold raw
        rw [←Nat.cast_prod]
        exact log_natCast_nonneg _
      exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [mul_zero,zero_add]
      have he := log_le_log (by positivity : 0 < X^4) (le_of_not_ge h)
      rw [log_pow] at he
      norm_num at he
      exact mul_le_mul_of_nonneg_right he (by positivity)
  apply le_of_mul_le_mul_left _ hl
  linarith [small_log hx.le hs,mul_le_mul_of_nonneg_left hc hl.le]

end Omitted

end
end
end Residues
