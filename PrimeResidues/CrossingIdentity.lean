module

public import PrimeResidues.CrossedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact equality of the centred second moment with the crossed quadratic forms -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

open Frequencies
variable {q : ℕ} {C : ℝ}

variable {D : Data q} {w : (ZMod q)ˣ}

variable {S Y : ℝ} {α β : ℤ → ℂ}
open scoped ComplexConjugate

variable {c : D.Label → ℂ}

def incident (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ)
    (m : ℤ) (t : D.Label) (x : ℤ) : ℂ :=
  if (m:ZMod q)*x = D.b t then
    (c t * α x) * ((D.psi m * D.chi x * kernel (D.a t) m x:ℝ):ℂ)
  else 0

def rowSum (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ) (m : ℤ) :=
  ∑ t, ∑ n ∈ D.N, incident D c α m t n

theorem point_pair (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ)
    (t t' : D.Label) (x y m : ℤ) :
    (incident D c α m t y * conj (incident D c α m t' x)).re =
    if (m:ZMod q)*x = D.b t' ∧ (m:ZMod q)*y = D.b t then pair D c α t t' x y m else 0 := by
  by_cases hx : (m:ZMod q)*x = D.b t'
  · by_cases hy : (m:ZMod q)*y = D.b t
    · simp only [incident,hy,hx,true_and,↓reduceIte,pair,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
      rw [show (c t * α y * ((D.psi m * D.chi y * kernel (D.a t) m y:ℝ):ℂ)) *
          (conj (c t') * conj (α x) * ((D.psi m * D.chi x * kernel (D.a t') m x:ℝ):ℂ)) =
          ((D.chi x * D.chi y * (D.psi m ^ 2 * kernel (D.a t') m x *
            kernel (D.a t) m y):ℝ):ℂ) * (c t * conj (α x) * (conj (c t') * α y))
          by push_cast; ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    · simp [incident,hy]
  · simp [incident,hx]

theorem row_square (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ) (m : ℤ) :
    ‖rowSum D c α m‖^2 =
    ∑ t, ∑ t', ∑ x ∈ D.N, ∑ y ∈ D.N,
      if (m:ZMod q)*x = D.b t' ∧ (m:ZMod q)*y = D.b t then pair D c α t t' x y m else 0 := by
  rw [Complex.sq_norm,←Complex.ofReal_re (Complex.normSq _),←Complex.mul_conj]
  unfold rowSum
  rw [map_sum,sum_mul_sum,Complex.re_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun t' _ ↦ ?_
  rw [map_sum,sum_mul_sum,sum_comm,Complex.re_sum]
  exact sum_congr rfl fun x _ ↦ by rw [Complex.re_sum]; simp only [point_pair]

theorem crossing_identity [NeZero q] (D : Data q) (c : D.Label → ℂ) (α : ℤ → ℂ)
    (hr : 0 < R) :
    (∑ m ∈ D.M, ‖rowSum D c α m‖^2) = R * ∑ w, form (D.crossed w R) (vector D c α w) := by
  rw [quadratic_pairs D c α hr]
  simp_rw [row_square,sum_comm (s:=D.N) (t:=D.M),
    sum_comm (s:=univ (α:=D.Label)) (t:=D.M)]


end Repeats

end
end
end Residues
