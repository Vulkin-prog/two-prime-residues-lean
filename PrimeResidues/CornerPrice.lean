module

public import PrimeResidues.CornerCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of cutting a tile is bounded by the mass of its main term -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimePairs

open Hyperbola

variable {q d e p n m c s t N₀ M₀ : ℕ} {S T : Finset ℕ}
variable {X Y Z R A B U V M N L Q D : ℝ} {I J : Set ℝ} {P : Finset (ℕ × ℕ)}

open Filter
open scoped Topology
variable {ε η a K : ℝ}

variable {i j k l u v w : ℕ} {a₁ a₂ a₃ z b : ℕ × ℕ} {y : ℝ}

theorem signed_lower (a : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)) :
    -(P.card:ℝ) * (q.totient:ℝ)⁻¹ ≤ sumOn a P := by
  have he (z : ℕ × ℕ) : -(q.totient:ℝ)⁻¹ ≤ delta a z := by
    have := indicator_nonneg a z.1 z.2
    unfold delta
    split <;> linarith [show 0 ≤ (q.totient:ℝ)⁻¹ by positivity]
  simpa only [sum_const,nsmul_eq_mul,neg_mul,mul_neg,sumOn] using
    sum_le_sum (s:=P) (fun z _ => he z)

theorem subset_price {P' : Finset (ℕ × ℕ)} (a : (ZMod q)ˣ) (hp : P' ⊆ P) :
    |sumOn a P'| ≤ |sumOn a P| + (P.card:ℝ) * (q.totient:ℝ)⁻¹ := by
  have lower (D : Finset (ℕ × ℕ)) (hd : D ⊆ P) :
      -(P.card:ℝ) * (q.totient:ℝ)⁻¹ ≤ sumOn a D := by
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (card_le_card hd)))
      (by positivity)).trans (signed_lower a D)
  have he := lower (P \ P') sdiff_subset
  rw [sumOn,sum_sdiff_eq_sub hp] at he
  change _ ≤ sumOn a P - sumOn a P' at he
  rw [abs_le]
  constructor
  · linarith [lower P' hp,abs_nonneg (sumOn a P)]
  · linarith [le_abs_self (sumOn a P)]

def cellLoss (M N : ℝ) (k q : ℕ) :=
  (width M k:ℝ) * width N k * (q.totient:ℝ)⁻¹

theorem corner_price (hi : I.OrdConnected) (hj : J.OrdConnected)
    (a : (ZMod q)ˣ) (hb : b ∈ bins k) :
    |sumOn a (region M N I J y ∩ tile M N k b)| ≤
      |sumOn a (tile M N k b)| +
        if b ∈ rim (occupied M N k (region M N I J y)) then cellLoss M N k q else 0 := by
  split
  · refine (subset_price a inter_subset_right).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tile_le M N k b) (by positivity)
  next he =>
    rw [add_zero]
    by_cases hc : (region M N I J y ∩ tile M N k b).Nonempty
    · rw [inter_eq_right.mpr (tile_full hi hj (mem_filter.mpr ⟨hb,hc⟩) he)]
    · rw [not_nonempty_iff_eq_empty.mp hc]
      simp only [sumOn,sum_empty,abs_zero]
      exact abs_nonneg _

theorem total_corner (P : Finset (ℕ × ℕ)) (M N : ℝ) (k q : ℕ) :
    ∑ b ∈ bins k, (if b ∈ rim (occupied M N k P) then cellLoss M N k q else 0) ≤
      4 * (k:ℝ) * cellLoss M N k q := by
  rw [sum_ite_mem,sum_const,nsmul_eq_mul]
  have hc := (card_le_card (inter_subset_right (s₁:=bins k))).trans
    (rim_card (show occupied M N k P ⊆ bins k from filter_subset _ _))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold cellLoss; positivity)


theorem price_simple (hk : 0 < k) (hm : (k:ℝ) ≤ M) (hn : (k:ℝ) ≤ N) (q : ℕ) :
    4 * (k:ℝ) * cellLoss M N k q ≤ (100 * (M*N)/k) * (q.totient:ℝ)⁻¹ := by
  have hm' := (Nat.cast_pos.mpr hk).trans_le hm
  have hn' := (Nat.cast_pos.mpr hk).trans_le hn
  unfold cellLoss
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he := mul_le_mul (width_le hk hm) (width_le hk hn) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*(k:ℝ))).trans
    (le_of_eq (by field_simp; ring))

theorem tiled_estimate (hk : 0 < k) (hm : (k:ℝ) ≤ M) (hn : (k:ℝ) ≤ N)
    (hi : I.OrdConnected) (hj : J.OrdConnected) (a : (ZMod q)ˣ) (y : ℝ) :
    |sumOn a (region M N I J y)| ≤
      (∑ b ∈ bins k, |sumOn a (tile M N k b)|) +
        (100 * (M*N)/k) * (q.totient:ℝ)⁻¹ := by
  have hm' := (Nat.cast_pos.mpr hk).trans_le hm
  have hn' := (Nat.cast_pos.mpr hk).trans_le hn
  have hf : sumOn a (region M N I J y) =
      ∑ b ∈ bins k, sumOn a (region M N I J y ∩ tile M N k b) := by
    unfold sumOn
    rw [← sum_fiberwise_of_maps_to
      (fun z hz => label_mem (I:=I) (J:=J) (y:=y) hm' hn' hk (z:=z) hz) (delta a)]
    exact sum_congr rfl fun b _ => by rw [fiber_tile hm' hn' hk]
  rw [hf]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun b hb => corner_price (M:=M) (N:=N) (y:=y) hi hj a hb)).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add le_rfl ((total_corner _ _ _ _ _).trans (price_simple hk hm hn q))

end PrimePairs

end
end
end Residues
