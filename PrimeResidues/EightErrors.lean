module

public import PrimeResidues.CycleSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Perturbation of two eightfold products with bounded complex entries -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats

theorem finite_product_error {ι : Type*} (T : Finset ι) {E : ℝ} (f g : ι → ℂ)
    (hc : 1 ≤ C) (he : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ C) (hg : ∀ i, ‖g i‖ ≤ C) (h : ∀ i, ‖f i-g i‖ ≤ E) :
    ‖(∏ i ∈ T, f i) - ∏ i ∈ T, g i‖ ≤ T.card * E * C^T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    have hn : 0 < C := by linarith
    have hu : ‖∏ i ∈ T, g i‖ ≤ C^T.card :=
      (Finset.norm_prod_le T g).trans ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ hg i)).trans_eq (prod_const _))
    rw [show f a * (∏ i ∈ T,f i) - g a * (∏ i ∈ T,g i) =
      f a * ((∏ i ∈ T,f i) - ∏ i ∈ T,g i) + (f a - g a) * ∏ i ∈ T,g i by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hf a) ih (norm_nonneg _) hn.le)
      (mul_le_mul (h a) hu (norm_nonneg _) he)).trans ?_
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ E*C^T.card)]

theorem eight_error {E : ℝ} (f g : Pos → ℂ) (hc : 1 ≤ C) (he : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ C) (hg : ∀ i, ‖g i‖ ≤ C) (h : ∀ i, ‖f i-g i‖ ≤ E) :
    ‖(∏ i, f i) - ∏ i, g i‖ ≤ 8 * E * C^8 := by
  simpa only [card_univ,show Fintype.card Pos = 8 from rfl,Nat.cast_ofNat] using
    finite_product_error univ f g hc he hf hg h

namespace Walk

theorem mass_le (k L : ℕ) (b : ℤ) (m : Octet) : ‖mass k L b m‖ ≤ 1 := by
  refine (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
  intro i _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (cutoff_le ..)

theorem box_card [NeZero q] (W : Walk q) (U : Sizes k L q R S V H ξ)
    (b : ℤ) (w : (ZMod q)ˣ) :
    ((W.box k L b w).card:ℝ) ≤ (span k * S)^8 := by
  rw [box,Fintype.card_piFinset,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ U.count b (W.mid w i))).trans_eq ?_
  rw [prod_const,card_univ]
  rfl

end Walk

end Smooth

end
end
end Residues
