module

public import PrimeResidues.TraceSquares
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two Cauchy steps for a real symmetric quadratic form -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

variable {f : I → ℝ} {z : I → ℂ} {X Y : ℝ}
open scoped ComplexConjugate

def act (B : Matrix I I ℝ) (f : I → ℝ) (i : I) := ∑ j, B i j * f j

def quad (B : Matrix I I ℝ) (f : I → ℝ) := ∑ i, f i * act B f i

def len (f : I → ℝ) := ∑ i, f i ^ 2

omit [DecidableEq I] in
theorem len_nonneg (f : I → ℝ) : 0 ≤ len f := sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq I] in
theorem len_le (hf : ∀ i, |f i| ≤ 1) : len f ≤ (Fintype.card I:ℝ) := by
  have he (i : I) : f i ^ 2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf i)
  exact (sum_le_sum (s:=univ) (fun i _ ↦ he i)).trans_eq (by simp)

omit [DecidableEq I] in
theorem act_mul (A B : Matrix I I ℝ) (f : I → ℝ) : act (A*B) f = act A (act B f) := by
  funext i
  simp only [act,Matrix.mul_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

omit [DecidableEq I] in
theorem act_sum (hb : Bᵀ = B) (f g : I → ℝ) :
    ∑ i, f i * act B g i = ∑ i, act B f i * g i := by
  simp only [act,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [←Matrix.transpose_apply B i j,hb]; ring

omit [DecidableEq I] in
theorem gram_quad (hb : Bᵀ = B) (f : I → ℝ) : quad (B*B) f = len (act B f) := by
  rw [quad,act_mul,act_sum hb]
  simp only [len,pow_two]

omit [DecidableEq I] in
theorem quad_sq (hb : Bᵀ = B) (f : I → ℝ) :
    quad B f ^ 2 ≤ len f * quad (B*B) f := by
  rw [gram_quad hb]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq I] in
theorem len_act (hb : Bᵀ = B) (f : I → ℝ) :
    len (act B f) ≤ (B*B).trace * len f := by
  rw [trace,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [diag_apply,Matrix.mul_apply]
  refine congrArg (· * len f) (sum_congr rfl fun j _ ↦ ?_)
  rw [pow_two,←Matrix.transpose_apply B i j,hb]


theorem quad_double (hb : Bᵀ = B) (f : I → ℝ) (k : ℕ) :
    quad (B^k) f ^ 2 ≤ len f * quad (B^(k+k)) f := by
  rw [pow_add]
  exact quad_sq (by rw [Matrix.transpose_pow,hb]) _

theorem quad_eighth (hb : Bᵀ = B) (f : I → ℝ) :
    quad B f ^ 8 ≤ len f ^ 8 * (B^8).trace := by
  have hn := len_nonneg f
  have he : quad (B^8) f ≤ (B^8).trace * len f := by
    have hh : (B^4)ᵀ = B^4 := by rw [Matrix.transpose_pow,hb]
    rw [show B^8 = B^4 * B^4 by rw [←pow_add],gram_quad hh]
    exact len_act hh _
  have h1 : quad B f ^ 2 ≤ len f * quad (B^2) f := by
    simpa only [pow_one] using quad_double hb f 1
  have h2 : quad (B^2) f ^ 2 ≤ len f * quad (B^4) f := quad_double hb f 2
  have h3 : quad (B^4) f ^ 2 ≤ len f * quad (B^8) f := quad_double hb f 4
  have h4 : quad B f ^ 4 ≤ len f ^ 3 * quad (B^4) f := by
    refine le_trans (le_of_eq (show _ = (quad B f ^ 2)^2 by ring)) ?_
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
  rw [show quad B f ^ 8 = (quad B f ^ 4)^2 by ring]
  refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (h3.trans (mul_le_mul_of_nonneg_left he hn)) (sq_nonneg _)).trans_eq (by ring)

theorem quad_uniform (hb : Bᵀ = B) (hf : ∀ i, |f i| ≤ 1) (hx : (Fintype.card I:ℝ) ≤ X) :
    |quad B f| ^ 8 ≤ X ^ 8 * (B^8).trace := by
  rw [Even.pow_abs (by decide : Even 8)]
  exact (quad_eighth hb _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (len_nonneg f) ((len_le hf).trans hx) _) (trace_nonneg hb 4))

end Repeats

end
end
end Residues
