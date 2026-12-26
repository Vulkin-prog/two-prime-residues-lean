module

public import PrimeResidues.MaximalPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A maximal inequality with an absolute constant for every prefix length -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moving

open scoped ComplexConjugate

variable {p r D n m k i j U W M : ℕ} {R S C ε δ : ℝ}

theorem contraction (hn : 2 ≤ n) (hm : m = n-n/2) (hk : k = n/2) :
    (m:ℝ)^3 + 2*(k:ℝ)^3 ≤ (3/4:ℝ)*n^3 := by
  have hm' : 3*(m:ℝ) ≤ 2*n := by exact_mod_cast (show 3*m ≤ 2*n by omega)
  have hk' : 2*(k:ℝ) ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
  have hu := pow_le_pow_left₀ (by positivity) hm' 3
  have hv := pow_le_pow_left₀ (by positivity) hk' 3
  linarith only [hu,hv,show 0 ≤ (n:ℝ)^3 by positivity]

theorem maximal_induction [NeZero D] (hC : 0 ≤ C)
    (h : ∀ n ≤ W, moment D n ≤ C*(n:ℝ)^3) (hn : n ≤ W) :
    maximal D n ≤ 4*16^6*C*(n:ℝ)^3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n ≤ 1
    · exact ((maximal_small D h₀).trans (h n hn)).trans (by
        linarith only [show 0 ≤ C*(n:ℝ)^3 by positivity])
    let k := n/2
    let m := n-k
    have hk : k < n := by unfold k;omega
    have hm : m < n := by unfold m k;omega
    have hmn : m+k = n := by omega
    have hi := maximal_step D m k
    rw [hmn] at hi
    have he := mul_le_mul_of_nonneg_left (contraction (by omega : 2 ≤ n)
      (show m = n-n/2 from rfl) (show k = n/2 from rfl))
      (show 0 ≤ 4*16^6*C by positivity)
    have hfull := (h m (hm.le.trans hn)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le (α:=ℝ) |>.mpr hm.le) 3) hC)
    have hlu := ih m hm (hm.le.trans hn)
    have hlv := ih k hk (hk.le.trans hn)
    linear_combination hi + hlu + 2 * hlv + 16^6 * hfull + he

theorem maximal_six [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hp : W ≤ p)
    (hr : W ≤ r) (hp' : 3 < p) (hr' : 3 < r) :
    maximal (p*r) W ≤
      4*16^6*(25*((p*r:ℕ):ℝ)*W^3 + 27*((p*r:ℕ):ℝ)^2)*(W:ℝ)^3 := by
  refine maximal_induction (by positivity) ?_ le_rfl
  intro n hn
  apply (complete_six hpr (hn.trans hp) (hn.trans hr) hp' hr').trans
  have he := pow_le_pow_left₀ (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hn) 3
  have hh := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 25*((p*r:ℕ):ℝ)*(n:ℝ)^3 by positivity)
  linear_combination hh

def sixthConstant : ℝ := 4*16^6*(25+27*32)

theorem maximal_uniform [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hp : W ≤ p)
    (hr : W ≤ r) (hp' : 3 < p) (hr' : 3 < r)
    (hW : ((p*r:ℕ):ℝ) ≤ 32*(W:ℝ)^3) :
    maximal (p*r) W ≤ sixthConstant * (p*r:ℕ)*(W:ℝ)^6 := by
  refine (maximal_six hpr hp hr hp' hr').trans ?_
  have hi := mul_le_mul_of_nonneg_right hW
    (show 0 ≤ 4*16^6*27*((p*r:ℕ):ℝ)*(W:ℝ)^3 by positivity)
  unfold sixthConstant
  linear_combination hi

end Moving

end
end
end Residues
