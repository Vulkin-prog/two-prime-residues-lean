module

public import PrimeResidues.LocalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing a whole prime power preserves the exclusion of simple prime factors -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Omitted

open scoped ArithmeticFunction
variable {p n m d k N : ℕ} {S T : Finset ℕ} {X Y Q P U A C : ℝ}

def Bad (U P : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → allowed U P p (n.factorization p)

theorem bad_iff : Bad U P n ↔
    ¬ ∃ p : ℕ, p.Prime ∧ U < p ∧ (p:ℝ) ≤ P ∧ n.factorization p = 1 := by
  simp [Bad,allowed]

def block (p n : ℕ) := p ^ n.factorization p
def rest (p n : ℕ) := n / block p n

theorem block_rest (p n : ℕ) : block p n * rest p n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n p

theorem rest_pos (p : ℕ) (hn : 0 < n) : 0 < rest p n := Nat.ordCompl_pos p hn.ne'
theorem rest_le (p n : ℕ) : rest p n ≤ n := Nat.ordCompl_le n p

theorem Bad.remove (hb : Bad U P n) (p : ℕ) : Bad U P (rest p n) := by
  intro q hq
  unfold rest block
  rw [Nat.factorization_ordCompl]
  by_cases h : q = p
  · subst q; rw [Finsupp.erase_same]; exact fun _ ↦ by decide
  · rw [Finsupp.erase_ne h]
    exact hb q hq

theorem rest_factors (hs : n.primeFactors ⊆ insert p S) :
    (rest p n).primeFactors ⊆ S := by
  intro q hq
  unfold rest block at hq
  rw [←Nat.support_factorization, Nat.factorization_ordCompl,Finsupp.support_erase,
    Nat.support_factorization,mem_erase] at hq
  exact (mem_insert.mp (hs hq.2)).resolve_left hq.1

theorem invPhi_split (hp : p.Prime) (hn : 0 < n) :
    invPhi n = invPhi (block p n) * invPhi (rest p n) := by
  exact (congrArg invPhi (block_rest p n).symm).trans
    (invPhi_mul ((Nat.coprime_ordCompl hp hn.ne').pow_left _))

def supported (U P : ℝ) (S : Finset ℕ) (N : ℕ) :=
  (Icc 1 N).filter (fun n ↦ Bad U P n ∧ n.primeFactors ⊆ S)

theorem mem_supported : n ∈ supported U P S N ↔
    (1 ≤ n ∧ n ≤ N) ∧ Bad U P n ∧ n.primeFactors ⊆ S := by
  simp only [supported,mem_filter,mem_Icc]

theorem supported_step (U P : ℝ) (S : Finset ℕ) (N : ℕ) (hp : p.Prime) :
    ∑ n ∈ supported U P (insert p S) N, invPhi n ≤
      (∑ k ∈ powers U P p N, invPhi (p^k)) * ∑ d ∈ supported U P S N, invPhi d := by
  have he : (∑ k ∈ powers U P p N, invPhi (p^k)) * ∑ d ∈ supported U P S N, invPhi d =
      ∑ z ∈ powers U P p N ×ˢ supported U P S N, invPhi (p^z.1) * invPhi z.2 := by
    rw [sum_product,sum_mul]
    simp only [mul_sum]
  rw [he]
  let f (n : ℕ) := (n.factorization p,rest p n)
  apply sum_le_sum_of_injOn f
  · intro a _ b _ he
    exact (block_rest p a).symm.trans ((congrArg (fun z : ℕ × ℕ ↦ p^z.1*z.2) he).trans
      (block_rest p b))
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨h0,hN⟩,hb,hs⟩ := mem_supported.mp hn
    have := Nat.factorization_lt p (show n ≠ 0 by omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp [f];omega),hb _ hp⟩,
      mem_supported.mpr ⟨⟨rest_pos p h0,(rest_le p _).trans hN⟩,hb.remove _,rest_factors hs⟩⟩
  · intro n hn
    exact (invPhi_split hp (mem_supported.mp hn).1.1).le
  · exact fun _ _ _ ↦ mul_nonneg (invPhi_nonneg _) (invPhi_nonneg _)


theorem supported_le (U P : ℝ) (N : ℕ) (hs : PrimesTo S X) :
    ∑ n ∈ supported U P S N, invPhi n ≤ ∏ p ∈ S, factor U P p := by
  induction S using Finset.induction_on with
  | empty =>
    have he : supported U P ∅ N ⊆ {1} := by
      intro n hn
      obtain ⟨⟨h0,_⟩,_,hs⟩ := mem_supported.mp hn
      rw [mem_singleton]
      exact (Nat.primeFactors_eq_empty.mp (subset_empty.mp hs)).resolve_left (by omega)
    rw [prod_empty]
    refine (sum_le_sum_of_subset_of_nonneg he (fun n _ _ ↦ invPhi_nonneg n)).trans_eq ?_
    simp [invPhi]
  | @insert p S hp ih =>
    have h := (hs p (mem_insert_self _ _)).1
    rw [prod_insert hp]
    exact (supported_step U P S N h).trans (mul_le_mul (power_mass U P h N)
      (ih (hs.subset (subset_insert _ _))) (sum_nonneg (fun _ _ ↦ invPhi_nonneg _))
      (factor_nonneg _ _ _))

end Omitted

end
end
end Residues
