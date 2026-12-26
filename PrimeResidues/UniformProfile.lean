module

public import PrimeResidues.PrimeProportion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One relative error bound with independently moving endpoints -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open PrimePairs Hyperbola Transfer Omitted Aggregate Density Strip Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

variable {D₀ : Bool} {P₀ : Finset (ℕ × ℕ)} {α β : ℝ}

def profile (A z X : ℝ) (q : ℕ) :=
  ∀ T U α β : ℝ, X/2 ≤ T → T ≤ 2*X → X/2 ≤ U → U ≤ 2*X →
    0 ≤ α → α ≤ z → 0 ≤ β → β ≤ z →
    correct A q (window (α*T) T) (window (β*U) U)

theorem interval_eq (hx : 0 < X) (ht : 0 < Y) (hu : Y ≤ 2*X)
    (ha : 0 ≤ α) : admissible X (Set.Ioc (α*Y) Y) ∧
        slice X (Set.Ioc (α*Y) Y) = window (α*Y) Y := by
  refine ⟨⟨fun x h => ⟨(by positivity : 0 ≤ α*Y).trans h.1.le, h.2.trans
    (by linarith)⟩,inferInstance⟩,?_⟩
  ext p
  simp only [slice,mem_filter,mem_primes (by positivity : 0 ≤ 4*X),Set.mem_Ioc,
    mem_window (by positivity : 0 ≤ α*Y) ht.le]
  exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨hp,hl,hr⟩ =>
    ⟨⟨hp,hr.trans (by linarith)⟩,hl,hr⟩⟩

theorem profiles (ha : 0 < A) (hz : 0 ≤ z) (hu : z < 1) :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1/2:ℝ) →
      ∀ q ∈ majority (2*(A+5)) Q V, profile A z (Q/V) q := by
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),tendsto_log_atTop.eventually
    (eventually_ge_atTop (94*(2:ℝ)^A)),Distribution.polylog (A+5+1)
    (by norm_num : (0:ℝ)<1/2),enough hz hu] with
    Q hq hl hb hw ho V hv hv' q hn T U α β h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  obtain ⟨hx,hy,_⟩ := ratio_low (by linarith : 1 < Q) hv hv'
  have hp : 0 < Q := by linarith
  have hx' := (Real.rpow_pos_of_pos hp _).trans_le hx
  obtain ⟨hi,hT⟩ := interval_eq hx' (by linarith : 0 < T) h₂ h₅
  obtain ⟨hj,hU⟩ := interval_eq hx' (by linarith : 0 < U) h₄ h₇
  have hs := ho _ _ _ hx hy h₁ h₂ h₅ h₆
  have ht := ho _ _ _ hx hy h₃ h₄ h₇ h₈
  rw [← hT] at hs
  rw [← hU] at ht
  rw [← hT,← hU]
  exact relative_error ha hq hl hb (hw.trans hx) hn he hi hj hs ht

end Products

end
end
end Residues
