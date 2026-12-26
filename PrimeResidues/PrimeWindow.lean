module

public import PrimeResidues.AggregateTheorem
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime number theorem on a variable interval of ratio two -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Strip

open PrimePairs Hyperbola Transfer Distribution Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ y : ℝ} {I J : Set ℝ}

def window (U V : ℝ) := primes V \ primes U

theorem mem_window (hu : 0 ≤ U) (hv : 0 ≤ V) :
    p ∈ window U V ↔ p.Prime ∧ U < p ∧ (p:ℝ) ≤ V := by
  rw [window,Finset.mem_sdiff,mem_primes hu,mem_primes hv]
  grind

theorem window_card (hu : U ≤ V) :
    ((window U V).card:ℝ) =
      (⌊V⌋₊.primeCounting:ℝ) - (⌊U⌋₊.primeCounting:ℝ) := by
  have he := Nat.primesLE_mono (Nat.floor_mono hu)
  rw [window,primes,primes,card_sdiff_of_subset he,Nat.cast_sub (card_le_card he),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

theorem pnt (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, (1-ε)*(Y/log Y) ≤ (⌊Y⌋₊.primeCounting:ℝ) ∧
      (⌊Y⌋₊.primeCounting:ℝ) ≤ (1+ε)*(Y/log Y) := by
  filter_upwards [Nat.isEquivalent_primeCounting.isLittleO.def he,
    eventually_gt_atTop 1] with Y h hy
  have hy' := zero_lt_one.trans hy
  have hl := log_pos hy
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < Y/log Y)] at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor <;> linarith

theorem prime_dyad :
    ∀ᶠ Y : ℝ in atTop, Y/(4*log Y) ≤ ((window Y (2*Y)).card:ℝ) ∧
      ((window Y (2*Y)).card:ℝ) ≤ 3*Y/log Y := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (pnt (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop Z,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 8)] with Y h hy hl
  have hp := zero_lt_one.trans hy
  have hg := log_pos hy
  have he : log (2*Y) ≤ 5/4 * log Y := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he' := log_le_log hp (by linarith : Y ≤ 2*Y)
  have he'' := hg.trans_le he'
  have hw : (8/5)*(Y/log Y) ≤ 2*Y/log (2*Y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hg he'']
    nlinarith
  have hw' : 2*Y/log (2*Y) ≤ 2*(Y/log Y) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hg he'
  rw [window_card (by linarith : Y ≤ 2*Y)]
  obtain ⟨h₁,h₂⟩ := hZ Y h
  obtain ⟨h₃,h₄⟩ := hZ (2*Y) (by linarith)
  rw [show Y/(4*log Y) = (1/4)*(Y/log Y) by ring,mul_div_assoc]
  constructor <;> linarith [show 0 ≤ Y / log Y by positivity]


def WindowBounds (X : ℝ) :=
  ∀ Y : ℝ, X^(1/4:ℝ) ≤ Y → Y ≤ X^2 →
    Y/(8*log X) ≤ ((window Y (2*Y)).card:ℝ) ∧
    ((window Y (2*Y)).card:ℝ) ≤ 12*Y/log X

theorem window_bounds : ∀ᶠ X : ℝ in atTop, WindowBounds X := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 prime_dyad
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
    (eventually_ge_atTop Z),eventually_gt_atTop 1] with X hz hx Y hy hu
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have hy' := (Real.rpow_pos_of_pos hp _).trans_le hy
  have he := log_le_log (Real.rpow_pos_of_pos hp _) hy
  have hg := log_le_log hy' hu
  rw [Real.log_rpow hp] at he
  rw [Real.log_pow] at hg
  norm_num at hg
  have hL : 0 < log Y := by linarith
  obtain ⟨hb,hc⟩ := hZ Y (hz.trans hy)
  refine ⟨le_trans ?_ hb,hc.trans ?_⟩
  · exact div_le_div_of_nonneg_left hy'.le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ hL hl]
    nlinarith

theorem prime_room : ∀ᶠ X : ℝ in atTop, 2 * X^(1/4:ℝ) ≤ X^(1/2:ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually
    (eventually_ge_atTop 2),eventually_gt_atTop 1] with X he hx
  have hp := zero_lt_one.trans hx
  exact (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.le (1/4))).trans_eq
    (by rw [← Real.rpow_add hp]; norm_num)

end Strip

end
end
end Residues
