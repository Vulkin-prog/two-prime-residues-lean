module

public import PrimeResidues.CyclicPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact sum on the middle box with one sampled column per vertex -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open Repeats

structure Placed (D₀ : Data q) (k L : ℕ) (a b : ℤ) : Prop where
  cols : D₀.N = cover (k+2) L a
  mids : D₀.M = cover (k+2) L b
  first : D₀.chi = cutoff (k+2) L a
  second : D₀.psi = cutoff (k+2) L b

namespace Walk
variable (W : Walk q)

def box (k L : ℕ) (b : ℤ) (w : (ZMod q)ˣ) :=
  Fintype.piFinset (fun i ↦ progression (cover (k+2) L b) (W.mid w i))

def mass (k L : ℕ) (b : ℤ) (m : Octet) : ℂ :=
  ∏ i : Pos, ((cutoff (k+2) L b (m i) ^ 2:ℝ):ℂ)

def value (k L : ℕ) (R : ℝ) (b : ℤ) (w : (ZMod q)ˣ)
    (F : Octet → Pos → ℂ) :=
  (∑ m ∈ W.box k L b w, mass k L b m * ∏ i, F m i) / (R:ℂ)^8

def raw (k L : ℕ) (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :=
  samples (k+2) L a (W.loc w i) (W.test i m)

variable {D₀ : Data q} (hl : Frequencies.Labels D₀.primes R q)
    (t : ListOf D₀) (ht : Function.Injective t)

theorem at_step (ha : Placed D₀ k L a b) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :
    (toWalk D₀ hl t ht).raw k L a w m i =
      ↑(∑ x ∈ D₀.columns w (t i), stepTest D₀ t m i x) := by
  simp only [raw,samples,test,column_at,stepTest,Data.columns,ha.cols,ha.first,
    Complex.ofReal_sum,Complex.ofReal_mul]
  rfl

theorem at_walk (ha : Placed D₀ k L a b) (w : (ZMod q)ˣ) :
    (fixed D₀ w R t:ℂ) =
    (toWalk D₀ hl t ht).value k L R b w ((toWalk D₀ hl t ht).raw k L a w) := by
  have he : middleBox D₀ w t = (toWalk D₀ hl t ht).box k L b w := by
    apply congrArg Fintype.piFinset
    funext i
    rw [middles,Data.mids,ha.mids]
    rfl
  rw [row_fixed,Complex.ofReal_sum,he,value,sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [at_step hl t ht ha,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    squareWeight,Complex.ofReal_prod,ha.second,mass]
  rw [div_mul_eq_mul_div]

end Walk

end Smooth

end
end
end Residues
