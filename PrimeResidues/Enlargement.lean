module

public import PrimeResidues.PlacedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extend by zero from arbitrary finite supports of the stated diameters -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable {D₀ : Data q} {α β : ℤ → ℂ} {η : ℝ} {M N : Finset ℤ}

def restrictTo (M : Finset ℤ) (α : ℤ → ℂ) (z : ℤ) := if z ∈ M then α z else 0

def enlarge (D₀ : Data q) (k L : ℕ) (a b : ℤ) : Data q :=
  { D₀ with
    N := cover (k+2) L a
    M := cover (k+2) L b
    chi := cutoff (k+2) L a
    psi := cutoff (k+2) L b }

theorem anchor (h : Width N X) :
    ∃ a : ℤ, ∀ n ∈ N, (a:ℝ) ≤ n ∧ (n:ℝ) ≤ a + X := by
  rcases N.eq_empty_or_nonempty with he|he
  · exact ⟨0,fun _ hn ↦ by simp [he] at hn⟩
  refine ⟨N.min' he,fun n hn ↦ ⟨by exact_mod_cast min'_le N n hn,?_⟩⟩
  linarith [(abs_le.mp (h n hn _ (min'_mem _ he))).2]

theorem place (h : Width N (4*q*S)) (hs : 1 ≤ (q:ℝ)*S) (hl : (q:ℝ)*S ≤ L) (k : ℕ) :
    ∃ a : ℤ, N ⊆ cover (k+2) L a ∧ ∀ n ∈ N, cutoff (k+2) L a n = 1 := by
  obtain ⟨x,hx⟩ := anchor h
  have he (n) (hn : n ∈ N) := plateau_real (hx n hn).1
    (by rw [←mul_assoc]; exact (hx n hn).2) hs hl (k+2)
  exact ⟨⌊(x:ℝ)⌋,fun n hn ↦ (he n hn).1,fun n hn ↦ (he n hn).2⟩

theorem mask_bilinear (hN : D₀.N ⊆ cover (k+2) L a)
    (hM : D₀.M ⊆ cover (k+2) L b) (α β : ℤ → ℂ) (t : D₀.Label) :
    bilinear (enlarge D₀ k L a b) (restrictTo D₀.N α) (restrictTo D₀.M β) t =
    bilinear D₀ α β t := by
  simp only [bilinear,enlarge]
  symm
  refine sum_subset_zero_on_sdiff hM ?_ ?_
  · intro m hm
    simp [restrictTo,(mem_sdiff.mp hm).2]
  · intro m hm
    refine sum_subset_zero_on_sdiff hN ?_ ?_
    · intro n hn
      simp [restrictTo,(mem_sdiff.mp hn).2]
    · intro n hn
      simp [restrictTo,hm,hn]

theorem supported_mask (hN : ∀ n ∈ D₀.N, cutoff (k+2) L a n = 1)
    (hM : ∀ m ∈ D₀.M, cutoff (k+2) L b m = 1)
    (ha : ∀ n ∈ D₀.N, ‖α n‖ ≤ 1) (hb : ∀ m ∈ D₀.M, ‖β m‖ ≤ 1) :
    Supported (enlarge D₀ k L a b) (restrictTo D₀.N α) (restrictTo D₀.M β) := by
  constructor
  · intro n _
    by_cases hn : n ∈ D₀.N
    · simpa [restrictTo,hn] using ha n hn
    · simp [restrictTo,hn]
  · intro m _
    by_cases hm : m ∈ D₀.M
    · simpa [restrictTo,hm] using hb m hm
    · simp [restrictTo,hm]
  · intro n _ hn
    exact hN n (by by_contra ht; simp [restrictTo,ht] at hn)
  · intro m _ hm
    exact hM m (by by_contra ht; simp [restrictTo,ht] at hm)

end Conductors

end
end
end Residues
