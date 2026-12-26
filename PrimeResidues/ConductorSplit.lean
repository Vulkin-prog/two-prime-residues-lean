module

public import PrimeResidues.SecondExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct positive cover of the small and large conductor ranges -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Conductors

open Smooth Smooth.Walk Repeats Frequencies ZMod
open scoped ComplexConjugate

variable {q d D L k n m p r j δ : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ ε : ℝ} {T : Finset ℕ}

variable (W : Walk q)

variable [NeZero q]

theorem eight_prod (f : Pos → ℂ) : ‖∏ i, f i‖ ≤ ∑ i, ‖f i‖^8 := by
  obtain ⟨j,hj,h⟩ := exists_max_image univ (fun i ↦ ‖f i‖) univ_nonempty
  refine (Finset.norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    h).trans ?_)
  rw [prod_const,card_univ,show Fintype.card Pos = 8 from rfl]
  exact single_le_sum (f:=fun i ↦ ‖f i‖^8) (fun _ _ ↦ by positivity) hj

def localMoment (k L : ℕ) (S H : ℝ) (b : ℤ) (i : Pos) (x y : ℤ) :=
  (∑ w : (ZMod q)ˣ, ‖(W.edge i).G k L S H b x y (W.target i) w‖^8)/(q:ℝ)

theorem moment_nonneg (k L : ℕ) (S H : ℝ) (b : ℤ) (i : Pos) (x y : ℤ) :
    0 ≤ localMoment W k L S H b i x y :=
  div_nonneg (sum_nonneg (fun _ _ ↦ by positivity)) (by positivity)

theorem discard_phase (k L : ℕ) (S H : ℝ) (b : ℤ) (h : Octet) :
    ‖W.correlation k L S H b h‖ ≤
    ∑ i : Pos, localMoment W k L S H b i (h i) (h (i+1)) := by
  rw [correlation,norm_div,Complex.norm_natCast]
  simp only [localMoment,←sum_div]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (i : Pos) (w : (ZMod q)ˣ) ↦
    ‖(W.edge i).G k L S H b (h i) (h (i+1)) (W.target i) w‖^8)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum (fun w _ ↦ ?_))) (by positivity)
  rw [phase,norm_mul,AddChar.norm_apply,one_mul]
  exact eight_prod _

def smallTerm (k L : ℕ) (R S H : ℝ) (b : ℤ) (d : ℕ) :=
  if R^13 ≤ d then
    ∑ i : Pos, ∑ h ∈ aSet W H d, localMoment W k L S H b i (h i) (h (i+1))
  else 0

def smallH (k L : ℕ) (R S H : ℝ) (b : ℤ) (d : ℕ) (h : Octet) :=
  if R^13 ≤ d ∧ vanishes d (W.A h) then
    ∑ i : Pos, localMoment W k L S H b i (h i) (h (i+1))
  else 0

theorem small_nonneg (k L : ℕ) (R S H : ℝ) (b : ℤ) (d : ℕ) (h : Octet) :
    0 ≤ smallH W k L R S H b d h := by
  unfold smallH
  split
  · exact sum_nonneg fun _ _ ↦ moment_nonneg ..
  · exact le_rfl

theorem sum_small (k L : ℕ) (R S H : ℝ) (b : ℤ) (d : ℕ) :
    (∑ h ∈ freqBox H, smallH W k L R S H b d h) = smallTerm W k L R S H b d := by
  by_cases hd : R^13 ≤ d
  · simp only [smallH,smallTerm,hd,true_and,ite_true,aSet,←sum_filter]
    rw [sum_comm]
  · simp [smallH,smallTerm,hd]

theorem combined (U : Fitted k L q R S V H ξ) (J : W.good R)
    (P : Selection q R V ε C T) (b : ℤ) :
    W.total k L S H b ≤ ∑ d ∈ T, (smallTerm W k L R S H b d + largeTerm W k R V H ε C d) := by
  let Lg (d : ℕ) (h : Octet) :=
    if vanishes d (W.A h) then secondWeight k R * (bCount W H d * loss R V ε C d) else 0
  have he (h : Octet) : ‖W.correlation k L S H b h‖ ≤
      ∑ d ∈ T, (smallH W k L R S H b d h + Lg d h) := by
    rw [sum_add_distrib]
    by_cases hh : exception R T (W.A h)
    · apply le_add_of_le_of_nonneg
      · obtain ⟨d,hd,hd'⟩ := hh
        refine (discard_phase ..).trans ?_
        exact (show _ = smallH W k L R S H b d h from
          (ite_eq_left hd').symm).trans_le (single_le_sum
            (fun d _ ↦ small_nonneg W k L R S H b d h) hd)
      · apply sum_nonneg
        intro d _
        have := loss_nonneg V U.pos P.cost ε d
        unfold Lg secondWeight
        split <;> positivity
    · exact le_add_of_nonneg_of_le (sum_nonneg (fun d _ ↦
        small_nonneg W k L R S H b d h)) (large_h W U J P b hh)
  refine (sum_le_sum (s:=freqBox H) (fun h _ ↦ he h)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_add_distrib,sum_small]
  simp only [Lg,←sum_filter,sum_const,nsmul_eq_mul,largeTerm,aSet]

end Conductors

end
end
end Residues
