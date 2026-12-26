module

public import PrimeResidues.BoundedScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 2.1 for any subset of labels and any finite supports of the stated diameters -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

open Filter

variable {η : ℝ}

theorem thresholds (k : ℕ) :
    ∃ X : ℝ, ∀ R : ℝ, X ≤ R →
      10 ≤ R ∧ width (k+2) < R ∧ 16*tailCost k ≤ R ∧
      8*(2*span k+3) ≤ R^(2/3:ℝ) ∧ threshold 6 < R ∧
      (16*(blockCost (width (k+2)))^4)^2 ≤ R := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_gt_atTop (width (k+2)),
    eventually_ge_atTop (16*tailCost k),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).eventually
      (eventually_ge_atTop (8*(2*span k+3))),eventually_gt_atTop (threshold 6),
    eventually_ge_atTop ((16*(blockCost (width (k+2)))^4)^2)]
    with R a b c d e f using ⟨a,b,c,d,e,f⟩

theorem choice (hη : 0 < η) :
    ∃ ξ : ℝ, ∃ k : ℕ, 0 < ξ ∧ ξ ≤ 1/1000 ∧ 64 ≤ ξ*k ∧ 38*ξ ≤ 16*η := by
  let ξ := min (1/1000:ℝ) (η/3)
  have he : 0 < ξ := by unfold ξ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (64/ξ)
  exact ⟨ξ,k,he,min_le_left _ _,(div_lt_iff₀' he).mp hk |>.le,
    by linarith [show ξ ≤ η/3 from min_le_right _ _]⟩

/-- Uniform in the modulus, prime labels, supports, translations and coefficients. -/
theorem local_strong (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → required R V ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by
  obtain ⟨ξ,k,hx,ht,hk,ha⟩ := choice hη
  obtain ⟨X,hX⟩ := thresholds k
  obtain ⟨C,hc,hC⟩ := selection_exists hx (by linarith)
  refine ⟨max (largeFactor k C ξ) (576*X^2),lt_max_of_lt_left
    (largeFactor_pos hc hx k),?_⟩
  intro R V q hr hq hv hu D₀ α β h
  have hr' : 1 < R := by linarith
  have hp := zero_lt_one.trans hr'
  have hvp := zero_lt_one.trans_le hv
  have hq' : 0 < q := by exact_mod_cast (required_pos hr'.le hv).trans_le hq
  have : NeZero q := ⟨hq'.ne'⟩
  have hs := saving_pos hp hvp η
  have mono {c c' : ℝ} (he : c ≤ c') :
      c*q*(R/V)^2*saving R V η ≤ c'*q*(R/V)^2*saving R V η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      he (Nat.cast_nonneg _)) (sq_nonneg _)) hs.le
  rcases le_total R X with he|he
  · exact (bounded hr'.le hv hu hη.le he h).trans (mono (le_max_right _ _))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hX R he
  obtain ⟨T,P⟩ := hC R V hr' hv hu q hq
  have U := make_fitted h₁ hv hu hq hx ht hk h₂ h₃
  exact (full_bound U h₄ h₅ h₆ P ha h).trans (mono (le_max_left _ _))

/-- Uniform simplified threshold for the full range of V. -/
theorem uniform_strong (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → R^(566/33:ℝ) ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by
  obtain ⟨K,hk,h⟩ := local_strong hη
  exact ⟨K,hk,fun R V q hr hq hv hu ↦ h R V q hr
    ((required_max (by linarith) hv hu).trans hq) hv hu⟩

/-- The published cofactor range. -/
theorem theorem_2_1 (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → R^18 ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by
  obtain ⟨K,hk,h⟩ := local_strong hη
  exact ⟨K,hk,fun R V q hr hq hv hu ↦ h R V q hr
    ((required_original (by linarith) hv hu).trans hq) hv hu⟩

theorem supported_intervals (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V S : ℝ) (q : ℕ), 2 ≤ R → R^18 ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) → S = R/V →
      ∀ (P : Finset ℕ), Labels P R q →
      ∀ (u : ∀ t : ↥P, (ZMod t.val)ˣ) (v : ↥P → (ZMod q)ˣ)
        (N M : Finset ℤ) (α β : ℤ → ℂ),
      Width N (4*q*S) → Width M (4*q*S) →
      (∀ n ∈ N, ‖α n‖ ≤ 1) → (∀ m ∈ M, ‖β m‖ ≤ 1) →
      (∑ t : ↥P, ‖∑ m ∈ M, ∑ n ∈ N, if (m:ZMod q)*n = v t then
        α n * β m * (kernel (u t) m n:ℂ) else 0‖) ≤
      K*q*S^2*(V^33/R)^(1/48:ℝ)*R^η := by
  obtain ⟨K,hk,h⟩ := theorem_2_1 hη
  refine ⟨K,hk,?_⟩
  rintro R V _ q hr hq hv hu rfl P hl u v N M α β hN hM ha hb
  let D₀ : Data q := ⟨P,u,v,N,M,0,0⟩
  have he := h R V q hr hq hv hu D₀ α β ⟨hl,hN,hM,ha,hb⟩
  rw [mul_assoc (K*q*(R/V)^2)]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun t _ ↦ ?_
  unfold bilinear
  simp only [D₀,mul_comm (α _)]

end Conductors

end
end
end Residues
