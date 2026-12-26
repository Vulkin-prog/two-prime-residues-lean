module

public import PrimeResidues.CrossedMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute row sums in each arithmetic block -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

open Frequencies
variable {q : ℕ} {C : ℝ}

variable {D : Data q} {w : (ZMod q)ˣ}

theorem column_size [NeZero q] (h : Bounded D C R) (w : (ZMod q)ˣ) (l : D.Label) :
    ((block (D.label w) l).card:ℝ) ≤ 3*C*R := by
  have he := block_sum D w l (fun _ ↦ 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe] at he
  rw [he]
  exact progression_count h.scale h.base h.column _

theorem Bounded.kernel [NeZero q] (h : Bounded D C R) (t : D.Label)
    {F : Finset ℤ} (hf : Width F (C*q*R)) (y : ZMod q) (z : ℤ) :
    ∑ x ∈ progression F y, |kernel (D.a t) z x| ≤ 9*C := by
  obtain ⟨hp,hr,_,hu⟩ := h.labels _ t.property
  exact kernel_row h.scale h.base hf y _ hr.le hu hp _

theorem entry_cost (h : Bounded D C R) (w : (ZMod q)ˣ) (t l : D.Label)
    (n n' : ℤ) (hn : n ∈ D.N) (hn' : n' ∈ D.N) :
    |D.entries w R t l n n'| ≤ C^4/R * ∑ m ∈ D.mids w t l,
      |kernel (D.a l) n m| * |kernel (D.a t) m n'| := by
  have hc := zero_lt_one.trans_le h.base
  have hr := zero_lt_one.trans_le h.scale
  have he := mul_le_mul (h.chi _ hn) (h.chi _ hn') (abs_nonneg _) hc.le
  rw [Data.entries,abs_mul,abs_div,abs_mul,abs_of_pos hr]
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right he hr.le)
    (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)) ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h.psi m (mem_filter.mp hm).1) 2
  rw [abs_mul,abs_mul,abs_pow,kernel_comm (D.a l) m n]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) (abs_nonneg _)) (by positivity)) ?_
  exact le_of_eq (by ring)

def blockCost (C : ℝ) := 81*C^6

theorem local_crossed [NeZero q] (h : Bounded D C R) (w : (ZMod q)ˣ) :
    LocalRows (D.label w) (D.crossed w R) (blockCost C/R) := by
  intro i l
  obtain ⟨t,⟨n,hn⟩⟩ := i
  have hc := zero_lt_one.trans_le h.base
  have hr := zero_lt_one.trans_le h.scale
  rw [block_sum]
  change ∑ n' : ↥(D.columns w l), |D.entries w R t l n n'.val| ≤ _
  rw [sum_coe_sort (D.columns w l) (fun z ↦ |D.entries w R t l n z|)]
  refine (sum_le_sum (fun n' hn' ↦ entry_cost h w t l n n'
    (mem_filter.mp hn).1 (mem_filter.mp hn').1)).trans ?_
  rw [←mul_sum,sum_comm]
  have hi (m : ℤ) : (∑ n' ∈ D.columns w l,
      |kernel (D.a l) n m| * |kernel (D.a t) m n'|) ≤ |kernel (D.a l) n m| * (9*C) := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (h.kernel t h.column _ m) (abs_nonneg _)
  have he := sum_le_sum (s:=D.mids w t l) (fun m _ ↦ hi m)
  rw [←sum_mul] at he
  refine (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right (h.kernel l h.middle _ n) (by positivity)))
    (by positivity)).trans_eq ?_
  unfold blockCost; ring


end Repeats

end
end
end Residues
