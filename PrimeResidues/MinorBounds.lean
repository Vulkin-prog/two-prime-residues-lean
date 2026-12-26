module

public import PrimeResidues.MaximalMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding a minor with one short column -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

variable {α : Type*} {A : α → Fin d → ℤ} {v : α → ℤ}

theorem real_det (M : Matrix (Fin r) (Fin r) ℤ) (h : ∀ i j, |(M i j:ℝ)| ≤ B) :
    |(M.det:ℝ)| ≤ (r.factorial:ℝ)*B^r := by
  let f := Int.castRingHom ℝ
  have he := Matrix.det_le (A:=f.mapMatrix M) (abv:=AbsoluteValue.abs)
    (x:=B) (fun i j ↦ h i j)
  rw [←f.map_det,AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul] at he
  exact he

theorem square_bound (x : Fin r → α) (j : Fin r → Fin d)
    (ha : ∀ a l, |(A a l:ℝ)| ≤ B) :
    |((square A x j).det:ℝ)| ≤ (r.factorial:ℝ)*B^r :=
  real_det _ (fun i k ↦ ha (x i) (j k))

theorem augment_bound (x : Fin (r+1) → α) (j : Fin r → Fin d) (hh : 0 ≤ H)
    (ha : ∀ a l, |(A a l:ℝ)| ≤ B) (hv : ∀ a, |(v a:ℝ)| ≤ H) :
    |((augment A x j v).det:ℝ)| ≤ ((r+1).factorial:ℝ)*H*B^r := by
  rw [column_expansion]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : Fin (r+1)) :
      |(-1:ℝ)^i.val * v (x i) * (square A (x ∘ i.succAbove) j).det| ≤
        H*((r.factorial:ℝ)*B^r) := by
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact mul_le_mul (hv _) (square_bound _ _ ha) (abs_nonneg _) hh
  refine (sum_le_sum (fun i _ ↦ hi i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ]
  push_cast
  ring

/-- All the short integral relations force one common divisibility condition.
Only one minor is chosen and there is no division in the residue ring. -/
theorem obstruction (u : Fin d → ZMod q) (L : α → ℕ)
    (hh : 0 ≤ H) (ha : ∀ a l, |(A a l:ℝ)| ≤ B) (hv : ∀ a, |(v a:ℝ)| ≤ H)
    (hs : ∀ r ≤ d, ((r+1).factorial:ℝ)*H*B^r < q)
    (hc : ∀ a, (v a : ZMod q) = ∑ l, (A a l : ZMod q) * u l)
    (hl : ∀ a l, (L a:ℤ) ∣ A a l) :
    ∃ r ≤ d, ∃ E : ℤ, E ≠ 0 ∧ |(E:ℝ)| ≤ r.factorial*B^r ∧ ∀ a, (L a:ℤ) ∣ v a * E := by
  obtain ⟨r,hr,⟨x,j,hE⟩,hn⟩ := maximal A
  refine ⟨r,hr,_,hE,square_bound _ _ ha,fun a ↦ row_dvd a x j ?_ (hl a)⟩
  apply integer_lift (column_congruence _ _ hn u hc)
  have he := (augment_bound (Fin.cons a x) j hh ha hv).trans_lt (hs r hr)
  exact_mod_cast he


end Frequencies

end
end
end Residues
