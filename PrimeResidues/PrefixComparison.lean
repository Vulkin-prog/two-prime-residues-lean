module

public import PrimeResidues.PhiLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite comparison with a quadratic prefix and a clipped reciprocal -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Distribution

open PrimePairs Hyperbola PrimeVariance Filter DirichletCharacter
open scoped Topology ArithmeticFunction ComplexConjugate

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D F H K ε η : ℝ} {I J : Set ℝ}

theorem compare_prefixes {a b w : ℕ → ℝ} (h : ∀ n : ℕ,
    ∑ d ∈ Icc 1 n, a d ≤ ∑ d ∈ Icc 1 n, b d)
    (hw : Antitone w) (hp : ∀ d, 0 ≤ w d) (n : ℕ) :
    ∑ d ∈ Icc 1 n, w d * a d ≤ ∑ d ∈ Icc 1 n, w d * b d := by
  suffices ∀ k : ℕ, (∑ d ∈ Icc 1 k, w d * a d) - (∑ d ∈ Icc 1 k, w d * b d) ≤
      w (k+1) * ((∑ d ∈ Icc 1 k, a d) - ∑ d ∈ Icc 1 k, b d) from
    sub_nonpos.mp ((this n).trans (mul_nonpos_of_nonneg_of_nonpos (hp _)
      (sub_nonpos.mpr (h n))))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_Icc_succ_top (show 1 ≤ k+1 by omega)]
    have he := mul_le_mul_of_nonpos_right
      (hw (show k+1 ≤ k+1+1 by omega)) (sub_nonpos.mpr (h (k+1)))
    simp only [sum_Icc_succ_top (show 1 ≤ k+1 by omega)] at he
    linarith

def majorant (X B : ℝ) (d : ℕ) := (if d = 1 then X else 0) + B + 2 * d

theorem majorant_total (X B : ℝ) (hn : 0 < n) :
    ∑ d ∈ Icc 1 n, majorant X B d = X + B*n + (n:ℝ)^2 + n := by
  induction n, hn using Nat.le_induction with
  | base => simp [majorant]; ring
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega),ih,majorant,ite_eq_right (by omega : n+1 ≠ 1)]
    push_cast
    ring

def clip (U : ℝ) (d : ℕ) := (max U (d:ℝ))⁻¹

theorem clipped_prefix {a : ℕ → ℝ} (hU : 0 < U) (hK : 0 ≤ K) (h : ∀ n : ℕ,
    ∑ d ∈ Icc 1 n, a d ≤ K * (X+B*n+(n:ℝ)^2)) (n : ℕ) :
    ∑ d ∈ Icc 1 n, clip U d * a d ≤ K *
      ∑ d ∈ Icc 1 n, clip U d * majorant X B d := by
  have hw : Antitone (clip U) := fun i j hij =>
    (inv_anti₀ (lt_of_lt_of_le hU (le_max_left _ _))
      (max_le_max le_rfl (Nat.cast_le.mpr hij)))
  have hp (d : ℕ) : 0 ≤ clip U d := by unfold clip; positivity
  simp only [mul_sum, mul_left_comm K (clip U _)]
  refine compare_prefixes (b:=fun d => K * majorant X B d) ?_ hw hp n
  intro j
  by_cases hj : j = 0
  · simp [hj]
  rw [← mul_sum,majorant_total X B (Nat.pos_of_ne_zero hj)]
  exact (h j).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK)


theorem majorant_price (hU : 0 < U) (hx : 0 ≤ X) (hb : 0 ≤ B)
    (hy : 1 ≤ Y) (hn : (n:ℝ) ≤ Y) :
    ∑ d ∈ Icc 1 n, clip U d * majorant X B d ≤
      X/U + B * (1+log Y) + 2 * n := by
  calc
    _ ≤ ∑ d ∈ Icc 1 n, ((if d = 1 then X/U else 0) + B * (d:ℝ)⁻¹ + 2) := by
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
      have he : clip U d ≤ (d:ℝ)⁻¹ := inv_anti₀ hp (le_max_right _ _)
      rw [majorant,mul_add,mul_add]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · split
        · rw [div_eq_mul_inv,mul_comm X]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hU (le_max_left _ _)) hx
        · exact le_of_eq (mul_zero _)
      · rw [mul_comm B]
        exact mul_le_mul_of_nonneg_right he hb
      · exact le_trans (mul_le_mul_of_nonneg_right he (by positivity))
          (le_of_eq (by field_simp))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',← mul_sum,sum_const,nsmul_eq_mul,
        Nat.card_Icc,Nat.add_sub_cancel,mul_comm (n:ℝ)]
      exact add_le_add (add_le_add (by split <;> first | exact le_rfl | positivity)
        (mul_le_mul_of_nonneg_left (harmonic_log hy hn) hb)) le_rfl

theorem clip_bound {a : ℕ → ℝ} (hU : 0 < U) (hK : 0 ≤ K) (hx : 0 ≤ X)
    (hb : 0 ≤ B) (hy : 1 ≤ Y) (hn : (n:ℝ) ≤ Y)
    (h : ∀ j : ℕ, ∑ d ∈ Icc 1 j, a d ≤ K * (X+B*j+(j:ℝ)^2)) :
    ∑ d ∈ Icc 1 n, clip U d * a d ≤ K *
      (X/U + B * (1+log Y) + 2 * n) :=
  (clipped_prefix hU hK h n).trans (mul_le_mul_of_nonneg_left
    (majorant_price hU hx hb hy hn) hK)

end Distribution

end
end
end Residues
