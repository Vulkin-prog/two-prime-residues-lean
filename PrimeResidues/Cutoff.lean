module

public import PrimeResidues.TraceReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite convolution windows with an arbitrary centre -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Smooth

open scoped ComplexConjugate

variable {q d D L k n m p r : ℕ} {a b h x y z : ℤ} {R S H X Y V C ξ : ℝ} {F : Finset ℤ}

abbrev Shifts (k L : ℕ) := Fin k → Fin L

def offset (s : Shifts k L) : ℤ := ∑ i, ((s i).val:ℤ)

def base (k L : ℕ) (a : ℤ) := Ico (a - (k:ℤ)*L) (a+5*L)

def cover (k L : ℕ) (a : ℤ) := Ico (a - (k:ℤ)*L) (a+5*L+(k:ℤ)*L)

def density (k L : ℕ) (a z : ℤ) :=
  (∑ s : Shifts k L, if z - offset s ∈ base k L a then (1:ℝ) else 0) / (L:ℝ)^k

def cutoff (k L : ℕ) (a z : ℤ) := √(density k L a z)

theorem offset_nonneg (s : Shifts k L) : 0 ≤ offset s := sum_nonneg fun _ _ ↦ by positivity

theorem offset_le (s : Shifts k L) : offset s ≤ (k:ℤ)*L := by
  refine (sum_le_sum (s:=univ) (fun i _ ↦ (Int.ofNat_le.mpr (s i).isLt.le))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem in_cover (s : Shifts k L) (hx : x ∈ base k L a) : x + offset s ∈ cover k L a := by
  rw [base,mem_Ico] at hx
  rw [cover,mem_Ico]
  have := offset_le s
  have := offset_nonneg s
  omega

theorem base_count (k L : ℕ) (a : ℤ) : (base k L a).card = (k+5)*L := by
  rw [base,Int.card_Ico,show a+5*(L:ℤ)-(a-(k:ℤ)*L) = (((k+5)*L:ℕ):ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

theorem density_pos (k L : ℕ) (a z : ℤ) : 0 ≤ density k L a z := by
  unfold density
  exact div_nonneg (sum_nonneg (fun _ _ ↦ by split <;> simp)) (by positivity)

theorem cutoff_sq (k L : ℕ) (a z : ℤ) : cutoff k L a z ^ 2 = density k L a z :=
  sq_sqrt (density_pos ..)

theorem cutoff_le (k L : ℕ) (a z : ℤ) : |cutoff k L a z| ≤ 1 := by
  unfold cutoff density
  rw [abs_of_nonneg (sqrt_nonneg _),Real.sqrt_le_one]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have he (s : Shifts k L) : (if z-offset s ∈ base k L a then (1:ℝ) else 0) ≤ 1 :=
    by split <;> simp
  refine (sum_le_sum (fun s _ ↦ he s)).trans_eq ?_
  simp [Shifts]

theorem plateau (hz : z ∈ Ico a (a+5*(L:ℤ))) (k : ℕ) :
    z ∈ cover k L a ∧ cutoff k L a z = 1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  have hl' : 0 < L := by omega
  have hi : 0 ≤ (k:ℤ)*L := by positivity
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  have hh (s : Shifts k L) : z-offset s ∈ base k L a := by
    have := offset_le s
    have := offset_nonneg s
    rw [base,mem_Ico]
    omega
  simp [cutoff,density,hh,Shifts,hl'.ne']

theorem plateau_real (hz : X ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ X+4*Y)
    (hy : 1 ≤ Y) (hle : Y ≤ L) (k : ℕ) :
    z ∈ cover k L ⌊X⌋ ∧ cutoff k L ⌊X⌋ z = 1 := by
  apply plateau
  rw [mem_Ico]
  exact ⟨Int.cast_le (R:=ℝ) |>.mp ((Int.floor_le X).trans hz),
    Int.cast_lt (R:=ℝ) |>.mp (by push_cast;linarith [Int.lt_floor_add_one X])⟩


def width (k : ℕ) : ℝ := 4*k+10

theorem width_one (k : ℕ) : 1 ≤ width k := by unfold width; linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem cover_width (a : ℤ) (hle : (L:ℝ) ≤ 2*Y) (k : ℕ) :
    Repeats.Width (cover k L a) (width k * Y) := by
  have he (z) (hz : z ∈ cover k L a) :
      (a:ℝ) - (k:ℝ)*L ≤ z ∧ (z:ℝ) < a + 5*(L:ℝ) + (k:ℝ)*L := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hz
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  intro x hx y hy
  unfold width
  have ht := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) k)
  exact abs_le.mpr ⟨by linarith [he x hx,he y hy],by linarith [he x hx,he y hy]⟩

theorem shift_avg (k L : ℕ) (a : ℤ) (f : ℤ → ℂ) :
    ∑ z ∈ cover k L a, ((cutoff k L a z ^ 2:ℝ):ℂ) * f z =
      (∑ s : Shifts k L, ∑ x ∈ base k L a, f (x + offset s))/(L:ℂ)^k := by
  simp only [cutoff_sq,density,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]
  simp only [div_eq_mul_inv,←sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [←sum_filter]
  refine sum_bij' (fun z _ ↦ z-offset s) (fun x _ ↦ x+offset s)
    (fun z hz ↦ (mem_filter.mp hz).2) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨in_cover s hx,by simpa using hx⟩
  · intro z _;simp
  · intro x _;simp
  · intro z _;simp

end Smooth

end
end
end Residues
