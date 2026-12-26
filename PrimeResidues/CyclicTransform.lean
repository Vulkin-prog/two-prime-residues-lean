module

public import PrimeResidues.CyclicPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rearrange the column transforms into the eight edge functions -/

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

def freqBox (H : ℝ) : Finset Octet := Fintype.piFinset (fun _ ↦ interval H)

theorem freq_card (hh : 1 ≤ H) : ((freqBox H).card:ℝ) ≤ (3*H)^8 := by
  rw [freqBox,Fintype.card_piFinset,prod_const,card_univ,
    show Fintype.card Pos = 8 from rfl,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (retained_count hh) _

def leftLeg (m h : Octet) (i : Pos) :=
  leg (W.a (i-1)) q (W.p (i+1)) (h i) (m (i-1))

def rightLeg (m h : Octet) (i : Pos) :=
  leg (W.a (i+1)) q (W.p (i-1)) (h i) (m i)

theorem edge_split (m h : Octet) (i : Pos) :
    (W.edge i).fn (h i) (h (i+1)) (m i) =
    W.leftLeg m h (i+1) * W.rightLeg m h i := by
  rw [Edge.at_int]
  let f (j : Pos) := leg (W.a j) q (W.p (i+1+1)) (h (i+1)) (m j)
  exact congrArg (fun z ↦ z * W.rightLeg m h i)
    (congrArg f (add_sub_cancel_right i 1).symm)

theorem locals (m h : Octet) :
    (∏ i : Pos, hat (W.test i m)
      ((h i:ZMod (W.modulus i)) * (q:ZMod (W.modulus i))⁻¹)) =
    ∏ i : Pos, (W.edge i).fn (h i) (h (i+1)) (m i) := by
  have he (i : Pos) : hat (W.test i m)
      ((h i:ZMod (W.modulus i)) * (q:ZMod (W.modulus i))⁻¹) =
      W.leftLeg m h i * W.rightLeg m h i := column_identity _ _ _ (W.mod_base _) _ _ _
  simp only [he,edge_split,prod_mul_distrib,forward (W.leftLeg m h)]

def pref (k L : ℕ) (S : ℝ) (a : ℤ) (i : Pos) (h : ℤ) :=
  (S:ℂ)*gamma k L q (W.modulus i) S a h / W.modulus i

variable [NeZero q]

theorem one_term (a v : ℤ) (w : (ZMod q)ˣ) (m : Octet) (i : Pos) :
    (S:ℂ)*(beta k L q S a (W.test i m) v * carry (W.modulus i) v (W.loc w i)) =
    W.pref k L S a i v * carry (W.modulus i) v (W.loc w i) *
      hat (W.test i m) ((v:ZMod (W.modulus i)) * (q:ZMod (W.modulus i))⁻¹) := by
  unfold pref beta
  ring

theorem short_product (k L : ℕ) (S H : ℝ) (a : ℤ) (w : (ZMod q)ˣ) (m : Octet) :
    (∏ i, W.shortCol k L S H a w m i) =
      ∑ h ∈ freqBox H, ((∏ i, W.pref k L S a i (h i))*stdAddChar (W.A h*w.val)) *
        ∏ i : Pos, (W.edge i).fn (h i) (h (i+1)) (m i) := by
  simp only [shortCol,band,mul_sum,one_term]
  rw [prod_univ_sum]
  exact sum_congr rfl fun h _ ↦ by
    simp only [prod_mul_distrib,product_A,locals]

end Walk

end Smooth

end
end
end Residues
