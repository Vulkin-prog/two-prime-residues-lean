module

public import PrimeResidues.Peeling
public import PrimeResidues.SmallProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the effect of all exponents greater than one -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

theorem squares (hs : PrimesTo S X) :
    ∑ p ∈ S, 1/(p:ℝ)^2 ≤ 1 := by
  let f (k : ℕ) := 1 / ((k:ℝ)+1)
  have he : ∑ p ∈ S, 1 / (p:ℝ)^2 ≤ ∑ k ∈ range ⌊X⌋₊, (f k - f (k+1)) := by
    apply sum_le_sum_of_injOn (fun p ↦ p-2)
    · intro p hp q hq h
      have := (hs _ hp).1.two_le
      have := (hs _ hq).1.two_le
      dsimp at h
      omega
    · intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      have := (hs _ hp).1.two_le
      have := Nat.le_floor (hs _ hp).2
      exact mem_range.mpr (by omega)
    · intro p hp
      have hp₂ := (hs _ hp).1.two_le
      have hp₁ : 0 < (p:ℝ)-1 := by linarith [show 2 ≤ (p:ℝ) by exact_mod_cast hp₂]
      unfold f
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hp₂,Nat.cast_ofNat,
        show (p:ℝ)-2+1+1 = p by ring,show (p:ℝ)-2+1 = p-1 by ring]
      field_simp
      linarith
    · intro k _ _
      unfold f
      rw [Nat.cast_add,Nat.cast_one]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [sum_range_sub'] at he
  exact he.trans ((sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f]))

def simple (U P : ℝ) (p : ℕ) :=
  if U < p ∧ (p:ℝ) ≤ P then 1 else 1+(p:ℝ)⁻¹

theorem simple_nonneg (U P : ℝ) (p : ℕ) : 0 ≤ simple U P p := by
  unfold simple; split <;> positivity

theorem factor_le (U P : ℝ) (p : ℕ) :
    factor U P p ≤ exp (6 * (1/(p:ℝ)^2)) * simple U P p := by
  have hn : 0 ≤ 6/(p:ℝ)^2 := by positivity
  have h1 : 1 ≤ simple U P p := by
    unfold simple; split
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  have he : factor U P p = simple U P p + 6/(p:ℝ)^2 := by
    unfold factor simple; split <;> simp
  rw [he,←mul_div_assoc,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (simple_nonneg _ _ _))
  linarith [le_mul_of_one_le_right hn h1]

theorem euler_upper (hs : PrimesTo S X) (U P : ℝ) :
    ∏ p ∈ S, factor U P p ≤ exp 6 * ∏ p ∈ S, simple U P p := by
  have he := prod_le_prod₀ (s:=S) (fun p _ ↦ factor_nonneg U P p) (fun p _ ↦ factor_le U P p)
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [squares hs]))
    (prod_nonneg (fun _ _ ↦ simple_nonneg _ _ _)))


end Omitted

end
end
end Residues
