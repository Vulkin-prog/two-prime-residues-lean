module

public import PrimeResidues.UniformBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform elementary bound, including singleton and empty supports -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable {D₀ : Data q} {α β : ℤ → ℂ} {η : ℝ} {M N : Finset ℤ}

theorem row_classes [NeZero q] (hs : 1 ≤ S) (hw : Width N (4*q*S))
    (m : ℤ) (b : (ZMod q)ˣ) :
    ((N.filter fun n : ℤ ↦ (m:ZMod q)*n = b).card:ℝ) ≤ 12*S := by
  let F := N.filter fun n : ℤ ↦ (m:ZMod q)*n = b
  have hh (x) (hx : x ∈ F) (y) (hy : y ∈ F) : (q:ℤ) ∣ x-y := by
    have hu := (match_units _ _ _ (mem_filter.mp hx).2).1
    exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      (hu.mul_left_cancel ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm))
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (q:ℝ) ≤ 4*q*S :=
    (show (q:ℝ) ≤ 4*q by linarith).trans (le_mul_of_one_le_right (by positivity) hs)
  refine (spaced (hw.subset (filter_subset _ _)) hq he le_rfl hh).trans_eq ?_
  field_simp
  ring

theorem triv_count [NeZero q] (hs : 1 ≤ S) (hw : Width N (4*q*S)) :
    (N.card:ℝ) ≤ 12*q*S := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he : 1 ≤ 4*(q:ℝ)*S := one_le_mul_of_one_le_of_one_le (by linarith) hs
  have hz (x : ℤ) (_ : x ∈ N) (y : ℤ) (_ : y ∈ N) : ((1:ℕ):ℤ) ∣ x-y := by simp
  exact (spaced hw zero_lt_one he (by simp) hz).trans_eq (by ring)

theorem one_bilinear [NeZero q] (hs : 1 ≤ S) (h : Problem D₀ α β R S)
    (t : D₀.Label) : ‖bilinear D₀ α β t‖ ≤ 288*q*S^2 := by
  have hp := zero_lt_one.trans_le hs
  have : Fact (t.val.Prime) := ⟨(h.primes _ t.property).1⟩
  have he (m) (hm : m ∈ D₀.M) :
      ‖∑ n ∈ D₀.N, if (m:ZMod q)*n = D₀.b t then
        β m * α n * (kernel (D₀.a t) m n:ℂ) else 0‖ ≤ 12*S*2 := by
    rw [←sum_filter]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ ↦ (2:ℝ))
      (fun n hn ↦ ?_)).trans ?_)
    · rw [norm_mul,norm_mul,←center_cast]
      exact (mul_le_mul (mul_le_mul (h.right m hm) (h.left n (mem_filter.mp hn).1)
        (norm_nonneg _) zero_le_one) (center_crude ..) (norm_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (row_classes hs h.nSize m _) (by norm_num)
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (triv_count hs h.mSize) (by positivity)).trans_eq (by ring)

theorem crude_bilinear [NeZero q] (hr : 0 ≤ R) (hs : 1 ≤ S)
    (h : Problem D₀ α β R S) :
    (∑ t, ‖bilinear D₀ α β t‖) ≤ 576*R*q*S^2 := by
  refine (sum_le_sum (fun t _ ↦ one_bilinear hs h t)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right (h.primes.card hr) (by positivity)).trans_eq (by ring)

theorem saving_floor (hr : 1 ≤ R) (hv : 1 ≤ V) (he : 0 ≤ η) :
    1/R ≤ saving R V η := by
  have hp := zero_lt_one.trans_le hr
  have ht := zero_lt_one.trans_le hv
  rw [saving,div_rpow (by positivity) hp.le]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_rpow hr he))
  refine le_trans (one_div_le_one_div_of_le (rpow_pos_of_pos hp (1/48:ℝ))
    (rpow_le_self_of_one_le hr (by norm_num))) ?_
  exact div_le_div_of_nonneg_right (one_le_rpow (one_le_pow₀ hv) (by norm_num)) (by positivity)

theorem bounded [NeZero q] (hr : 1 ≤ R) (hv : 1 ≤ V) (hu : V ≤ R^(1/33:ℝ))
    (he : 0 ≤ η) (hb : R ≤ X) (h : Problem D₀ α β R (R/V)) :
    ∑ t, ‖bilinear D₀ α β t‖ ≤ 576*X^2*q*(R/V)^2*saving R V η := by
  have hp := zero_lt_one.trans_le hr
  have hvp := zero_lt_one.trans_le hv
  refine (crude_bilinear hp.le (steps hr hv hu).1 h).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le hb 2) (by norm_num : (0:ℝ) ≤ 576)) (Nat.cast_nonneg q))
    (sq_nonneg (R/V))) (saving_floor hr hv he) (by positivity) (by positivity))
  exact le_of_eq (by field_simp)

end Conductors

end
end
end Residues
