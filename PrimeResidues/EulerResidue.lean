module

public import PrimeResidues.SievedDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact removal of a prime and the zeroth order estimate -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

def primeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def ratio (S : Finset ℕ) := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)

theorem mass_nn (S : Finset ℕ) : 0 ≤ mass S :=
  sum_nonneg fun _ _ => by positivity

theorem ratio_lower (hs : primeSet S) : 1 - mass S ≤ ratio S := by
  induction S using Finset.induction_on with
  | empty => simp [ratio,mass]
  | @insert p S hp ih =>
    have h : Nat.Prime p := hs _ (mem_insert_self ..)
    have h' := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have ht : 0 ≤ 1 - (p:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast h.pos))
    rw [mass,sum_insert hp,ratio,prod_insert hp]
    have hh := mul_nonneg (mass_nn S) (by positivity : 0 ≤ (p:ℝ)⁻¹)
    unfold mass at h' hh
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left h' ht)

theorem ratio_high (hs : primeSet S) : ratio S ≤ exp (- mass S) := by
  rw [mass,← sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos))
  · intro p _
    linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)]

def residual (Q : ℝ) (d : ℕ) (S : Finset ℕ) := sift Q d S - Q/d * ratio S

theorem residual_insert (Q : ℝ) (hp : p ∉ S) (h : d.Coprime p) :
    residual Q d (insert p S) = residual Q d S - residual Q (d*p) S := by
  unfold residual
  rw [ratio,prod_insert hp,Nat.cast_mul,eq_sub_iff_add_eq.mpr (sift_insert Q S h)]
  unfold ratio
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem residual_upper (hq : 0 < Q) (hd : 0 < d) (hs : primeSet S) :
    residual Q d S ≤ Q/d * mass S + 1 := by
  unfold residual
  have he := (sift_mono Q d S).trans (multiples hq hd).2
  linarith [mul_le_mul_of_nonneg_left (ratio_lower hs) (by positivity : 0 ≤ Q/d)]

end Density

end
end
end Residues
