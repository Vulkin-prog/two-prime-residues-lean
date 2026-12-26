module

public import PrimeResidues.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full inverse sum appears after the second finite expansion -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable (W : Walk q)

def weightB (k L : ℕ) (S : ℝ) (b : ℤ) (h t : Octet) :=
  ∏ i : Pos, beta k L q S b ((W.edge i).fn (h i) (h (i+1))) (t i)

variable [NeZero q]

theorem factors_eq (k L : ℕ) (S H : ℝ) (b : ℤ) (h : Octet) (w : (ZMod q)ˣ) :
    (∏ i : Pos, W.factors k L S H b w h i) =
    ∑ t ∈ freqBox H, weightB W k L S b h t * stdAddChar (W.B t * (↑w⁻¹:ZMod q)) := by
  simp only [factors,Edge.G,band]
  rw [prod_univ_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_mul_distrib,←W.product_B]
  rfl

theorem correlation_eq (k L : ℕ) (S H : ℝ) (b : ℤ) (h : Octet) :
    W.correlation k L S H b h =
    ∑ t ∈ freqBox H, weightB W k L S b h t * complete (W.A h) (W.B t) := by
  simp only [correlation,phase,factors_eq,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [complete,←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun w _ ↦ ?_
  rw [AddChar.map_add_eq_mul]
  ring

def secondWeight (k : ℕ) (R : ℝ) := (16*peakCost k / R)^8

omit [NeZero q] in
theorem weight_bound (U : Fitted k L q R S V H ξ) (J : W.good R) (b : ℤ) (h t : Octet) :
    ‖weightB W k L S b h t‖ ≤ secondWeight k R := by
  refine (Finset.norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ U.beta_estimate b (t i) ((W.edge i).hat_le (h i) (h (i+1)))
      ((W.dyad J i (i+1)).lower U.pos))).trans_eq ?_)
  rw [prod_const,card_univ]
  rfl

def bCount (H : ℝ) (d : ℕ) :=
  ((freqBox H).filter fun t ↦ vanishes d (W.B t)).card

def aSet (H : ℝ) (d : ℕ) :=
  (freqBox H).filter fun h ↦ vanishes d (W.A h)

def largeTerm (k : ℕ) (R V H ε C : ℝ) (d : ℕ) :=
  (aSet W H d).card * (secondWeight k R * (bCount W H d * loss R V ε C d))

theorem large_h (U : Fitted k L q R S V H ξ) (J : W.good R)
    (P : Selection q R V ε C T) (b : ℤ) {h : Octet} (hu : ¬ exception R T (W.A h)) :
    ‖W.correlation k L S H b h‖ ≤
    ∑ d ∈ T, if vanishes d (W.A h) then secondWeight k R *
      (bCount W H d * loss R V ε C d) else 0 := by
  rw [correlation_eq]
  have he (t : Octet) : ‖weightB W k L S b h t * complete (W.A h) (W.B t)‖ ≤
      ∑ d ∈ T, secondWeight k R *
        (if vanishes d (W.A h) ∧ vanishes d (W.B t) then loss R V ε C d else 0) := by
    rw [norm_mul,←mul_sum]
    exact mul_le_mul (weight_bound W U J b h t) (P.complete_cover hu (W.B t))
      (norm_nonneg _) (by unfold secondWeight; positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ ↦ he t)).trans_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases hd : vanishes d (W.A h)
  · simp only [hd,true_and,ite_true,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,bCount]
  · simp [hd]

omit [NeZero q] in
theorem large_nonneg (hr : 0 < R) (hc : 1 ≤ C) (k : ℕ) (H ε : ℝ) (d : ℕ) :
    0 ≤ largeTerm W k R V H ε C d := by
  have he := loss_nonneg V hr hc ε d
  unfold largeTerm secondWeight
  positivity

end Conductors

end
end
end Residues
