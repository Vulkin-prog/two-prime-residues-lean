module

public import PrimeResidues.MinorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One fewer large column and the exceptional prime budget -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Frequencies

open Matrix

variable {d n m k q t p r : ℕ} {R H B X ν ξ : ℝ} {S : Finset ℕ}

def threshold (m : ℕ) : ℝ := 2 * m.factorial * (4:ℝ)^m

theorem threshold_le (h : r ≤ m) : threshold r ≤ threshold m :=
  mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le h)) (by norm_num))
    (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)

theorem one_lt_threshold (m : ℕ) : 1 < threshold m :=
  lt_of_lt_of_le (by norm_num [threshold] : (1:ℝ) < threshold 0) (threshold_le (Nat.zero_le m))

structure Scale (R H : ℝ) (m q : ℕ) : Prop where
  large : threshold m < R
  low : R ≤ H
  high : H ≤ R^2
  modulus : (R*H)^m ≤ q

theorem Scale.one (h : Scale R H m q) : 1 < R := (one_lt_threshold _).trans h.large
theorem Scale.rpos (h : Scale R H m q) : 0 < R := lt_trans zero_lt_one h.one
theorem Scale.hpos (h : Scale R H m q) : 0 < H := h.rpos.trans_le h.low

theorem Scale.down (h : Scale R H m q) (hk : k ≤ m) : Scale R H k q :=
  ⟨(threshold_le hk).trans_lt h.large,h.low,h.high,
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h.one.le (h.one.le.trans h.low)) hk).trans
      h.modulus⟩

theorem Scale.lift (hs : Scale R H (d+1) q) (hr : r ≤ d) :
    ((r+1).factorial:ℝ) * (2*H) * (4*R*H)^r < q := by
  have he := hs.down (Nat.succ_le_succ hr)
  have he' : ((r+1).factorial:ℝ) * 2 * 4^r < R := by
    refine lt_of_le_of_lt ?_ he.large
    rw [threshold,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (by positivity)
  have := hs.hpos
  have := hs.rpos
  calc
    _ = ((r+1).factorial:ℝ) * 2 * 4^r * (H * (R*H)^r) := by rw [mul_assoc (4:ℝ),mul_pow]; ring
    _ < R * (H*(R*H)^r) := mul_lt_mul_of_pos_right he' (by positivity)
    _ = (R*H)^(r+1) := by rw [pow_succ];ring
    _ ≤ _ := he.modulus

theorem Scale.minor (hs : Scale R H (d+1) q) (hr : r ≤ d) :
    (r.factorial:ℝ) * (4*R*H)^r ≤ R^(3*(d+1)) := by
  have hp := hs.rpos
  have hh := hs.hpos
  have he : (r.factorial:ℝ)*4^r ≤ R := by
    refine le_trans ?_ ((threshold_le (Nat.le_succ_of_le hr)).trans hs.large.le)
    unfold threshold
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) r.factorial])
      (by positivity)
  calc
    _ = (r.factorial:ℝ)*4^r * (R*H)^r := by rw [mul_assoc (4:ℝ),mul_pow]; ring
    _ ≤ R * (R^3)^r := mul_le_mul he
      (pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hs.high hp.le).trans_eq (by ring)) _) (by positivity) hp.le
    _ = R^(3*r+1) := by rw [pow_add,pow_one,pow_mul,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hs.one.le (by omega)


end Frequencies

end
end
end Residues
