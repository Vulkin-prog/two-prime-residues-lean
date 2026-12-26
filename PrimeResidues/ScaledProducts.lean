module

public import PrimeResidues.RealCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaling the two coordinates independently inside the class test -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Hyperbola

open Sieve FreeNumerator ZMod RML.ExpSum.Weil

variable {q d e p n m c s t N M U V : ℕ} {S T : Finset ℕ} {X Y Z R A B : ℝ}

variable [NeZero q]

theorem scale_interval {E : Type*} [AddCommMonoid E] (hx : 0 ≤ X) (hd : 0 < d) (f : ℕ → E) :
    ∑ m ∈ Icc 1 ⌊X⌋₊ with d ∣ m, f m = ∑ n ∈ Icc 1 ⌊X/d⌋₊, f (d*n) := by
  have he (n : ℕ) : d*n ∈ Icc 1 ⌊X⌋₊ ↔ n ∈ Icc 1 ⌊X/d⌋₊ := by
    rw [mem_Icc,mem_Icc,Nat.le_floor_iff hx,Nat.le_floor_iff (by positivity),Nat.cast_mul,
      le_div_iff₀ (by positivity),mul_comm (n:ℝ)]
    exact and_congr_left' (show 0 < d*n ↔ 0 < n from Nat.mul_pos_iff_of_pos_left hd)
  symm
  refine sum_bij (fun n _ => d*n)
    (fun n hn => mem_filter.mpr ⟨(he n).mpr hn,dvd_mul_right _ _⟩)
    (fun _ _ _ _ h => mul_left_cancel₀ hd.ne' h) ?_ (fun _ _ => rfl)
  intro n hn
  obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
  exact ⟨m,(he m).mp hh,rfl⟩

omit [NeZero q] in
theorem indicator_mul (hd : d.Coprime q) (he : e.Coprime q) (a : (ZMod q)ˣ) (m n : ℕ) :
    indicator a (d*m) (e*n) =
      indicator ((ZMod.unitOfCoprime (d*e) (hd.mul_left he))⁻¹ * a) m n := by
  let z := ZMod.unitOfCoprime (d*e) (hd.mul_left he)
  have heq : z.val * ((m:ZMod q) * n) = ↑(d*m) * (↑(e*n):ZMod q) := by
    simp only [z, ZMod.coe_unitOfCoprime,Nat.cast_mul]
    ring
  unfold indicator
  rw [← heq]
  refine if_congr ?_ rfl rfl
  rw [← z.isUnit.mul_right_inj (b := (m:ZMod q) * n) (c := (z⁻¹*a).val),
    ← Units.val_mul, mul_inv_cancel_left]

def multiple (d e : ℕ) (X Y : ℝ) (a : (ZMod q)ˣ) :=
  ∑ m ∈ Icc 1 ⌊X⌋₊ with d ∣ m, ∑ n ∈ Icc 1 ⌊Y⌋₊ with e ∣ n, indicator a m n

def allowance (q : ℕ) (X Y : ℝ) := cost q X Y + (X+Y)/q

omit [NeZero q] in
theorem allowance_nonneg (q : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ allowance q X Y :=
  add_nonneg (cost_nonneg q hx hy) (by positivity)

theorem multiple_error (hx : 0 ≤ X) (hy : 0 ≤ Y) (hd : 0 < d) (he : 0 < e)
    (h₁ : d.Coprime q) (h₂ : e.Coprime q) (a : (ZMod q)ˣ) :
    |multiple d e X Y a - density q * (X/d) * (Y/e)| ≤ allowance q X Y := by
  rw [multiple,scale_interval hx hd]
  conv_lhs =>
    enter [1,1,2,m]
    rw [scale_interval hy he]
    enter [2,n]
    rw [indicator_mul h₁ h₂]
  exact real_error _ (by positivity) (by positivity)
    (div_le_self hx (by exact_mod_cast hd)) (div_le_self hy (by exact_mod_cast he))


end Hyperbola

end
end
end Residues
