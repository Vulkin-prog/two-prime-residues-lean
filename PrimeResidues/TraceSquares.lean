module

public import PrimeResidues.RowControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Even powers and interpolation by sums of squares -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

theorem power_symm (hb : Bᵀ = B) (k : ℕ) (i j : I) : (B^k) j i = (B^k) i j := by
  rw [←Matrix.transpose_apply (B^k) i j,Matrix.transpose_pow,hb]

theorem gram (hb : Bᵀ = B) (m n : ℕ) (i j : I) :
    (B^(m+n)) i j = ∑ x, (B^m) i x * (B^n) j x := by
  rw [pow_add,Matrix.mul_apply]
  exact sum_congr rfl fun x _ ↦ by rw [power_symm hb n j x]

theorem squares (hb : Bᵀ = B) (m : ℕ) (i : I) :
    (B^(m+m)) i i = ∑ x, ((B^m) i x)^2 := by
  simp only [gram hb m m,pow_two]

theorem even_nonneg (hb : Bᵀ = B) (m : ℕ) (i : I) : 0 ≤ (B^(m+m)) i i := by
  rw [squares hb]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem trace_nonneg (hb : Bᵀ = B) (m : ℕ) : 0 ≤ (B^(m+m)).trace :=
  sum_nonneg fun i _ ↦ even_nonneg hb m i

theorem gram_bound (hb : Bᵀ = B) (m n : ℕ) (i j : I) :
    |(B^(m+n)) i j| ≤ (B^(m+m)) i i + (B^(n+n)) j j := by
  rw [gram hb m n,squares hb,squares hb,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ ↦ ?_))
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ((B^m) i x + (B^n) j x),
    sq_nonneg ((B^m) i x - (B^n) j x)]

theorem interpolate (hb : Bᵀ = B) (a : ℝ) (m n : ℕ) :
    2*a*(B^(m+n)).trace ≤ a^2*(B^(m+m)).trace + (B^(n+n)).trace := by
  simp only [trace,diag_apply,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [gram hb m n,squares hb,squares hb,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (a*(B^m) i x - (B^n) i x)]

theorem trace_two (h : Control τ B K R) : (B^2).trace ≤ K^5*R := by
  have hr := h.rpos
  have hk := h.kpos
  have he (i : I) : (B^2) i i ≤ K/R * K^2 := by
    rw [squares h.symm 1,pow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total i) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [←sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (h.localBound.entry i j) (abs_nonneg _)
  refine (sum_le_sum (s:=univ) (fun i _ ↦ he i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.dimension (by positivity)).trans_eq (by field_simp)


theorem combined (hb : Bᵀ = B) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a^2*((B^4).trace + (B^6).trace) ≤ a^3*(B^2).trace + (B^8).trace := by
  have he : 2*a*(B^4).trace ≤ a^2*(B^2).trace + (B^6).trace := interpolate hb a 1 3
  have hf : 2*a*(B^6).trace ≤ a^2*(B^4).trace + (B^8).trace := interpolate hb a 2 4
  have h4 : 3*a^2*(B^4).trace ≤ 2*a^3*(B^2).trace + (B^8).trace := by
    linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*a)]
  have h6 : 3*a^2*(B^6).trace ≤ a^4*(B^2).trace + 2*a*(B^8).trace := by
    linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*a),
      mul_le_mul_of_nonneg_left he (sq_nonneg a)]
  have h2 : 0 ≤ (B^2).trace := trace_nonneg hb 1
  have h8 : 0 ≤ (B^8).trace := trace_nonneg hb 4
  linarith [mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ a^3*(B^2).trace),
    mul_le_mul_of_nonneg_right ha' h8]

end Repeats

end
end
end Residues
