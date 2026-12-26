module

public import PrimeResidues.Fitted
public import PrimeResidues.FreePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The remaining progression and its retained expansion on every edge -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open ZMod Moving

variable [Fact p.Prime] [Fact r.Prime] (E : Edge q p r) {h' : ℤ}

namespace Edge

variable [NeZero q]
variable {w : (ZMod q)ˣ}

def exactG (k L : ℕ) (S : ℝ) (a h h' : ℤ) (b w : (ZMod q)ˣ) :=
  samples (k+2) L a (↑(b/w):ZMod q) (E.fn h h') / S

def G (k L : ℕ) (S H : ℝ) (a h h' : ℤ) (b w : (ZMod q)ˣ) :=
  band k L S H a (↑(b/w):ZMod q) (E.fn h h')

def budget (k : ℕ) (R S : ℝ) (h h' : ℤ) :=
  normalized (span k) S (E.adjusted h h') + 7 * span k / R

variable (U : Fitted k L q R S V H ξ) (J : Dyad R p r)
include U J

theorem accuracy (a h h' : ℤ) (b w : (ZMod q)ˣ) :
    ‖E.exactG k L S a h h' b w - E.G k L S H a h h' b w‖ ≤ 1/R^60 :=
  U.error E.base (J.lower U.pos) (J.upper U.pos) a _ (E.hat_le h h')

theorem average (a h h' : ℤ) (b : (ZMod q)ˣ) :
    ∑ w : (ZMod q)ˣ, ‖E.G k L S H a h h' b w‖^2 ≤
      (q:ℝ) * (256*width (k+2)/S) :=
  mean_band U.toSizes U.room (J.lower U.pos) E.base.symm b a (E.hat_le h h')

omit U J [Fact p.Prime] [Fact r.Prime] in
theorem max_near {d : ℕ} [NeZero d] {f : ZMod d → ℂ}
    (T : Sizes k L q R S V H ξ) (hc : q.Coprime d)
    (a : ℤ) (w : ZMod q) (x : ZMod d)
    (ha : f = 0 ∨ ∀ z, ‖f z - g x z‖ ≤ 6/R) :
    ‖samples (k+2) L a w f / S‖ ≤
      normalized (span k) S (x*(q:ZMod d)⁻¹) + span k * (6/R) := by
  have hr := T.pos
  have hs := T.sp
  have hw : 0 < span k := by linarith [span_one k]
  rcases ha with he | he
  · subst f
    simp only [samples,Pi.zero_apply,mul_zero,sum_const_zero,zero_div,norm_zero,normalized]
    exact add_nonneg (div_nonneg (largest_nonneg ..) hs.le) (by positivity)
  have hc' := compare_samples T (f:=f) (g:=g x) (by positivity : 0 ≤ 6/R) he a w
  rw [add_comm (normalized ..)]
  exact (norm_le_norm_sub_add (samples (k+2) L a w f / S)
    (samples (k+2) L a w (g x) / S)).trans (add_le_add hc' (T.samples_g hc a w x))

theorem pointwise (a h h' : ℤ) (b w : (ZMod q)ˣ) :
    ‖E.exactG k L S a h h' b w‖ ≤
      normalized (span k) S (E.adjusted h h') + span k * (6/R) := by
  exact max_near U.toSizes E.base a _ (E.arg h h')
    (E.alternative (by linarith [U.large]) J.left J.right h h')

theorem maximum (a h h' : ℤ) (b w : (ZMod q)ˣ) :
    ‖E.G k L S H a h h' b w‖ ≤ E.budget k R S h h' := by
  have hr := U.pos
  have h₁ := E.accuracy U J a h h' b w
  rw [norm_sub_rev] at h₁
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (h₁.trans U.unit_error)
    (E.pointwise U J a h h' b w)).trans ?_)
  unfold budget
  refine (add_le_add_left (div_le_div_of_nonneg_right (span_one k) hr.le) _).trans_eq ?_
  ring

theorem crude (a h h' : ℤ) (b w : (ZMod q)ˣ) :
    ‖E.G k L S H a h h' b w‖ ≤ 5*span k := by
  have h₁ := E.accuracy U J a h h' b w
  rw [norm_sub_rev] at h₁
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (h₁.trans U.unit_error)
    (crude_sample U.toSizes (by norm_num) (E.fn_le h h') a (↑(b/w):ZMod q))).trans ?_)
  linarith [one_div_le_one_div_of_le zero_lt_one U.one,span_one k]

end Edge

end Smooth

end
end
end Residues
