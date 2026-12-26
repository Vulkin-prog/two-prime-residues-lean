module

public import PrimeResidues.SeparateLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regroup the eight tests at each column before transformation -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats

variable (D₀ : Data q) (w : (ZMod q)ˣ) (t : ListOf D₀)

abbrev Octet := Pos → ℤ

def middles (i : Pos) := D₀.mids w (t i) (t (i+1))

def middleBox := Fintype.piFinset (middles D₀ w t)

def localTest (i : Pos) (m n : Octet) :=
  D₀.psi (m i) ^ 2 * kernel (D₀.a (t (i+1))) (m i) (n i) *
    kernel (D₀.a (t i)) (m i) (n (i+1))

def stepTest (m : Octet) (i : Pos) (x : ℤ) :=
  D₀.chi x ^ 2 * (kernel (D₀.a (t (i-1))) (m (i-1)) x *
    kernel (D₀.a (t (i+1))) (m i) x)

def squareWeight (m : Octet) := ∏ i : Pos, D₀.psi (m i) ^ 2

theorem forward {M : Type*} [CommMonoid M] (f : Pos → M) :
    ∏ i : Pos, f (i+1) = ∏ i : Pos, f i :=
  Equiv.prod_comp (Equiv.addRight (1:Pos)) f

theorem backward {M : Type*} [CommMonoid M] (f : Pos → M) :
    ∏ i : Pos, f (i-1) = ∏ i : Pos, f i := by
  simp only [sub_eq_add_neg]
  exact Equiv.prod_comp (Equiv.addRight (-(1:Pos))) f

theorem regroup (m n : Octet) :
    (∏ i : Pos, D₀.chi (n i) * D₀.chi (n (i+1)) / R) *
      (∏ i, localTest D₀ t i m n) =
    (squareWeight D₀ m / R^8) * ∏ i, stepTest D₀ t m i (n i) := by
  have he := backward (fun i ↦ kernel (D₀.a (t i)) (m i) (n (i+1)))
  simp only [sub_add_cancel] at he
  simp only [localTest,stepTest,squareWeight,prod_div_distrib,prod_mul_distrib,
    prod_const,card_univ,show Fintype.card Pos = 8 from rfl,prod_pow,he,
    forward (fun i ↦ D₀.chi (n i))]
  ring

theorem row_fixed (R : ℝ) :
    fixed D₀ w R t =
    ∑ m ∈ middleBox D₀ w t, (squareWeight D₀ m / R^8) *
      ∏ i : Pos, ∑ x ∈ D₀.columns w (t i), stepTest D₀ t m i x := by
  unfold fixed
  have he (n : Octet) :
      ∏ i, D₀.entries w R (t i) (t (i+1)) (n i) (n (i+1)) =
      ∑ m ∈ middleBox D₀ w t,
        (squareWeight D₀ m / R^8) * ∏ i, stepTest D₀ t m i (n i) := by
    unfold Data.entries
    rw [prod_mul_distrib,prod_univ_sum, mul_sum]
    exact sum_congr rfl fun m _ ↦ regroup D₀ t m n
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun m _ ↦ by rw [←mul_sum,prod_univ_sum]; rfl

end Smooth

end
end
end Residues
