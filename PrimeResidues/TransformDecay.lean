module

public import PrimeResidues.ShortTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric-series decay uniform in the period and in the translation -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

open FreeNumerator

theorem chord_bound (hd : 0 < D) (hh : |(h:ℝ)| ≤ D/2) :
    4*(|(h:ℝ)|/D) ≤ ‖e D (-h) - 1‖ := by
  have he : |((-h:ℤ):ℝ)/D - (0:ℤ)| = |(h:ℝ)|/D := by
    rw [Int.cast_zero,sub_zero,Int.cast_neg,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D)]
  have hs : |(h:ℝ)|/D ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc := circ_far (((-h:ℤ):ℝ)/D) 0 (he.trans_le hs)
  rw [he] at hc
  rw [←hc]
  exact chord _

theorem box_decay (L : ℕ) (hd : 0 < D) (hh : |(h:ℝ)| ≤ D/2) (hp : 0 < |(h:ℝ)|) :
    ‖box L D h‖ ≤ D / |(h:ℝ)| := by
  have he : ‖box L D h‖ * ‖e D (-h) - 1‖ ≤ 2 := by
    rw [←norm_mul,box_eq,geom_sum_mul]
    refine (norm_sub_le ..).trans ?_
    rw [norm_pow,norm_e,one_pow,norm_one]
    norm_num
  have ht := (mul_le_mul_of_nonneg_left (chord_bound hd hh)
    (norm_nonneg (box L D h))).trans he
  rw [le_div_iff₀ hp]
  field_simp at ht
  linarith

theorem box_unit (hl : 0 < L) (hq : 0 < q) (hd : 0 < d) (hs : 0 < S)
    (hs' : (q:ℝ)*S ≤ L) (hh : |(h:ℝ)| ≤ ((q*d:ℕ):ℝ)/2) (hp : 0 < |(h:ℝ)|) :
    ‖box L (q*d) h‖ / L ≤ ((d:ℝ)/S) / |(h:ℝ)| := by
  refine (div_le_div_of_nonneg_right (box_decay L (by positivity) hh hp) (by positivity)).trans ?_
  rw [Nat.cast_mul]
  field_simp
  exact hs'

theorem tail_point (k : ℕ) (a : ℤ)
    (hl : 0 < L) (hq : 0 < q) (hd : 0 < d) (hs : 0 < S)
    (hs' : (q:ℝ)*S ≤ L) (hh : |(h:ℝ)| ≤ ((q*d:ℕ):ℝ)/2)
    (hH : 0 < H) (hlt : H < |(h:ℝ)|) :
    ‖transform (k+2) L (q*d) a h‖ ≤
      (((k:ℝ)+7)*L * ((d:ℝ)/S/H)^k * ((d:ℝ)/S)^2) * (1/|(h:ℝ)|^2) := by
  refine (transform_norm ..).trans ?_
  have hi := box_unit hl hq hd hs hs' hh (hH.trans hlt)
  have he := hi.trans (div_le_div_of_nonneg_left (by positivity) hH hlt.le)
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) he k)
    (pow_le_pow_left₀ (by positivity) hi 2) (sq_nonneg _) (by positivity))
      (by positivity)).trans_eq ?_
  push_cast
  ring


end Smooth

end
end
end Residues
