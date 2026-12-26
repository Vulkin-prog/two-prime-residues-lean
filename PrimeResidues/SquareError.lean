module

public import PrimeResidues.TruncatedSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discarding a prime when its square also divides the modulus -/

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

open Strip

theorem window_prime (hu : 0 ≤ U) (hp : 0 ≤ P) : primeSet (window U P) :=
  fun _ h => ((mem_window hu hp).mp h).1

theorem window_upper (hu : 0 ≤ U) (hp : 0 ≤ P) :
    ((window U P).card:ℝ) ≤ P := by
  have he : window U P ⊆ Icc 1 ⌊P⌋₊ := by
    intro p h
    obtain ⟨h₁,_,h₂⟩ := (mem_window hu hp).mp h
    exact mem_Icc.mpr ⟨h₁.pos,Nat.le_floor h₂⟩
  have h := card_le_card he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hp)

theorem square_split (hu : 0 ≤ U) (hp : 0 ≤ P) (Q : ℝ) :
    ((badDyad U P Q).card:ℝ) ≤ sift Q 1 (window U P) +
      ∑ p ∈ window U P, sift Q (p^2) ∅ := by
  have he : badDyad U P Q ⊆ survived Q 1 (window U P) ∪
      (window U P).biUnion (fun p => survived Q (p^2) ∅) := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    by_cases h : ∀ p ∈ window U P, ¬p ∣ n
    · exact mem_union.mpr (Or.inl (mem_survived.mpr ⟨hn,one_dvd n,h⟩))
    push Not at h
    obtain ⟨p,hp',hd⟩ := h
    obtain ⟨h₁,h₂,h₃⟩ := (mem_window hu hp).mp hp'
    have h₄ : n.factorization p ≠ 1 :=
      fun he => bad_iff.mp hb ⟨p,h₁,h₂,h₃,he⟩
    have h₅ := h₁.factorization_pos_of_dvd (dyad_pos hn).ne' hd
    have hm := (h₁.pow_dvd_iff_le_factorization (dyad_pos hn).ne' (k:=2)).mpr (by omega)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨p,hp',mem_survived.mpr ⟨hn,hm,by simp⟩⟩))
  have h := ((card_le_card he).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  unfold sift
  exact_mod_cast h

theorem square_sum (hu : 0 < U) (hp : 0 ≤ P) (hq : 0 < Q) :
    ∑ p ∈ window U P, sift Q (p^2) ∅ ≤ Q * mass (window U P) / U + P := by
  calc
    _ ≤ ∑ p ∈ window U P, (Q * (p:ℝ)⁻¹ / U + 1) := by
        apply sum_le_sum
        intro p h
        have h₁ := ((mem_window hu.le hp).mp h).2.1
        have h₂ := hu.trans h₁
        have h₃ : 0 < p := by exact_mod_cast h₂
        apply le_trans (multiples hq (pow_pos h₃ 2)).2
        rw [Nat.cast_pow]
        apply add_le_add_left _ _
        field_simp
        exact h₁.le
    _ ≤ _ := by
        rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul,mul_one,mass]
        exact add_le_add le_rfl (window_upper hu.le hp)

/-- Explicit cost, with no asymptotic treatment of repeated prime factors. -/
theorem finite_bad (hu : 0 < U) (hp : 1 ≤ P) (hq : 0 < Q) (hk : Even k) :
    ((badDyad U P Q).card:ℝ) ≤
    Q * (exp (-mass (window U P)) + tailRate k (mass (window U P))) +
      (2*P)^k + (Q * mass (window U P) / U + P) := by
  have hp' := zero_le_one.trans hp
  apply (square_split hu.le hp' Q).trans
  refine add_le_add ((avoid hq (window_prime hu.le hp') hk).trans ?_)
    (square_sum hu hp' hq)
  have he := window_upper hu.le hp'
  exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (by linarith) _)

end Density

end
end
end Residues
