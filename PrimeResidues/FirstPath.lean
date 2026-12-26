module

public import PrimeResidues.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first transformed path sum with the remaining progressions kept exact -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Repeats Frequencies

namespace Walk

variable (W : Walk q)

def amplitude (k L : ℕ) (S : ℝ) (a : ℤ) (h : Octet) :=
  ∏ i : Pos, W.pref k L S a i (h i) * (S:ℂ)

variable [NeZero q]

def exactFactors (k L : ℕ) (S : ℝ) (b : ℤ) (w : (ZMod q)ˣ) (h : Octet) (i : Pos) :=
  (W.edge i).exactG k L S b (h i) (h (i+1)) (W.target i) w

def factors (k L : ℕ) (S H : ℝ) (b : ℤ) (w : (ZMod q)ˣ) (h : Octet) (i : Pos) :=
  (W.edge i).G k L S H b (h i) (h (i+1)) (W.target i) w

def paths (k L : ℕ) (R S H : ℝ) (a : ℤ) (w : (ZMod q)ˣ) (F : Octet → Pos → ℂ) :=
  (∑ h ∈ freqBox H, W.amplitude k L S a h * stdAddChar (W.A h*w.val) *
    ∏ i, F h i) / (R:ℂ)^8

omit [NeZero q] in
theorem gather (hs : 0 < S) (k L : ℕ) (b : ℤ) (w : (ZMod q)ˣ) (h : Octet) :
    (∑ m ∈ W.box k L b w, mass k L b m *
      ∏ i : Pos, (W.edge i).fn (h i) (h (i+1)) (m i)) =
    (S:ℂ)^8 * ∏ i, W.exactFactors k L S b w h i := by
  have he (i : Pos) : (S:ℂ)*W.exactFactors k L S b w h i =
      samples (k+2) L b (W.mid w i) ((W.edge i).fn (h i) (h (i+1))) := by
    rw [exactFactors,Edge.exactG,mul_div_cancel₀ _ (by exact_mod_cast hs.ne')]
    rfl
  have hc : (S:ℂ)^8 = ∏ _ : Pos, (S:ℂ) := by rw [prod_const,card_univ]; rfl
  rw [hc,←prod_mul_distrib]
  simp only [he,samples,prod_univ_sum,prod_mul_distrib,mass,box]

theorem first_path (hs : 0 < S) (k L : ℕ) (R H : ℝ) (a b : ℤ) (w : (ZMod q)ˣ) :
    W.value k L R b w (W.shortCol k L S H a w) =
    W.paths k L R S H a w (W.exactFactors k L S b w) := by
  rw [value,paths]
  congr 1
  simp_rw [short_product,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  simp_rw [mul_left_comm (mass _ _ _ _)]
  rw [←mul_sum,gather W hs,amplitude,prod_mul_distrib,prod_const,
    card_univ,show Fintype.card Pos = 8 from rfl]
  ring

end Walk

end Smooth

end
end
end Residues
