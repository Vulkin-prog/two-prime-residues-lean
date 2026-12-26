module

public import PrimeResidues.CrossingIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linearising the absolute values without an exceptional zero case -/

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

def turn (z : ℂ) := conj z / (‖z‖:ℂ)

theorem turn_le (z : ℂ) : ‖turn z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [turn,hz]
  simp [turn,hz]

theorem turn_mul (z : ℂ) : turn z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [turn,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two]
  exact mul_div_cancel_right₀ _ (by simp [hz])

def bilinear (D : Data q) (α β : ℤ → ℂ) (t : D.Label) :=
  ∑ m ∈ D.M, ∑ n ∈ D.N, if (m:ZMod q)*n = D.b t then
    β m * α n * (kernel (D.a t) m n:ℂ) else 0

def polar (D : Data q) (α β : ℤ → ℂ) (t : D.Label) := turn (bilinear D α β t)

structure Supported (D : Data q) (α β : ℤ → ℂ) : Prop where
  left : ∀ n ∈ D.N, ‖α n‖ ≤ 1
  right : ∀ m ∈ D.M, ‖β m‖ ≤ 1
  cutoffN : ∀ n ∈ D.N, α n ≠ 0 → D.chi n = 1
  cutoffM : ∀ m ∈ D.M, β m ≠ 0 → D.psi m = 1

theorem Supported.vector_le (h : Supported D α β) (w : (ZMod q)ˣ) (i : D.Coord w) :
    ‖vector D (polar D α β) α w i‖ ≤ 1 := by
  rw [vector,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (turn_le _)).trans
    (h.left _ (mem_filter.mp i.2.property).1)

theorem Supported.linear (h : Supported D α β) (c : D.Label → ℂ) :
    (∑ m ∈ D.M, β m * rowSum D c α m) = ∑ t, c t * bilinear D α β t := by
  simp only [rowSum,bilinear,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
  unfold incident
  split
  · by_cases ha : α n = 0
    · simp [ha]
    by_cases hb : β m = 0
    · simp [hb]
    rw [h.cutoffN _ hn ha,h.cutoffM _ hm hb,one_mul,one_mul]
    ring
  · simp

theorem Supported.linearize (h : Supported D α β) :
    ‖∑ m ∈ D.M, β m * rowSum D (polar D α β) α m‖ = ∑ t, ‖bilinear D α β t‖ := by
  rw [h.linear]
  simp_rw [polar,turn_mul]
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]


end Repeats

end
end
end Residues
