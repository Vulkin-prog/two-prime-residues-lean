module

public import PrimeResidues.UnitCorrelations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of the actual distinct trace to the two conductor estimates -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats Frequencies Walk

variable (D₀ : Data q) (hl : Labels D₀.primes R q)

abbrev Lists (D₀ : Data q) := ↥(distinctLists D₀)

def walkOf (t : Lists D₀) := toWalk D₀ hl t.val (mem_filter.mp t.property).2

theorem walk_good (t : Lists D₀) : (walkOf D₀ hl t).good R :=
  in_range D₀ hl t.val _

theorem list_count (hr : 0 ≤ R) (he : Labels D₀.primes R q) :
    (Fintype.card (Lists D₀):ℝ) ≤ (2*R)^8 := by
  unfold Lists
  rw [Fintype.card_coe]
  refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
  unfold Data.Label
  rw [Fintype.card_fun,Fintype.card_coe,
    show Fintype.card Pos = 8 from rfl,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (he.card hr) _

variable [NeZero q]

theorem trace_exact (ha : Placed D₀ k L a b) :
    (distinctMean D₀ R:ℂ) =
    ∑ t : Lists D₀, (∑ w : (ZMod q)ˣ, (walkOf D₀ hl t).value k L R b w
        ((walkOf D₀ hl t).raw k L a w))/(q:ℂ) := by
  rw [fixed_mean,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,
    ←sum_attach,←sum_div]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun w _ ↦
    at_walk hl t.val (mem_filter.mp t.property).2 ha w

theorem trace_bound (U : Fitted k L q R S V H ξ) (ha : Placed D₀ k L a b) :
    |distinctMean D₀ R| ≤ 2^8*totalCost k / R^43 + ampCost k / V^16 *
      ((∑ t : Lists D₀, (walkOf D₀ hl t).total k L S H b) / R^8) := by
  have hr := U.pos
  have ht := total_pos k
  rw [←Real.norm_eq_abs,←Complex.norm_real,trace_exact D₀ hl ha]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun t _ ↦ (walkOf D₀ hl t).exact_mean U (walk_good D₀ hl t) a b)).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_div,←mul_sum,mul_div_assoc]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_right (list_count D₀ hr.le hl) (by positivity)).trans ?_
  field_simp
  exact le_rfl

end Smooth

end
end
end Residues
