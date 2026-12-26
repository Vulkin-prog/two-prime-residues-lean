module

public import PrimeResidues.SiftedHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A squarefree sieve level and a uniform lower bound for its mass -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Sieve

open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {q d e p n m c s t N : ℕ} {S T : Finset ℕ} {X Y U V Z : ℝ}

/-- The sieving primes are exactly those not dividing the modulus. -/
def support (q N : ℕ) := (Icc 1 N).filter (fun d => Squarefree d ∧ d.Coprime q)

def mass (q N : ℕ) : ℝ := ∑ d ∈ support q N, (d.totient:ℝ)⁻¹

theorem mem_support : d ∈ support q N ↔ (1 ≤ d ∧ d ≤ N) ∧ Squarefree d ∧ d.Coprime q := by
  rw [support,mem_filter,mem_Icc]

theorem pos (hd : d ∈ support q N) : 0 < d := (mem_support.mp hd).1.1

theorem pos_phi (hd : d ∈ support q N) : 0 < (d.totient:ℝ) :=
  Nat.cast_pos.mpr (Nat.totient_pos.mpr (pos hd))

theorem down (he : e ∣ d) (hd : d ∈ support q N) : e ∈ support q N := by
  obtain ⟨⟨hl,hu⟩,hs,hq⟩ := mem_support.mp hd
  exact mem_support.mpr ⟨⟨Nat.pos_of_dvd_of_pos he hl,(Nat.le_of_dvd hl he).trans hu⟩,
    hs.squarefree_of_dvd he,hq.of_dvd_left he⟩

theorem one_mem (q : ℕ) (hn : 1 ≤ N) : 1 ∈ support q N :=
  mem_support.mpr ⟨⟨le_rfl, hn⟩,squarefree_one,Nat.coprime_one_left _⟩

theorem mass_ge_one (q : ℕ) (hn : 1 ≤ N) : 1 ≤ mass q N := by
  have he := single_le_sum (f := fun d : ℕ => (d.totient:ℝ)⁻¹)
    (fun _ _ => by positivity) (one_mem q hn)
  simpa only [mass,Nat.totient_one, Nat.cast_one, inv_one] using he

theorem square_cover (hq : 0 < q) (N : ℕ) :
    sift q.primeFactors N ⊆ ((Icc 1 N) ×ˢ support q N).image (fun x => x.1^2 * x.2) := by
  intro n hn
  obtain ⟨hr,hs⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have hc : n.Coprime q := Nat.coprime_of_dvd fun p hp ha hb =>
    hs p (Nat.mem_primeFactors.mpr ⟨hp,hb,hq.ne'⟩) ha
  obtain ⟨e,d,he,hd⟩ := exists_sq_mul_squarefree n
  have hx : e ∣ n := ⟨e*d, by rw [← he,sq,mul_assoc]⟩
  have hy : d ∣ n := ⟨e^2,by rw [← he,mul_comm]⟩
  exact mem_image.mpr ⟨(e,d),mem_product.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos hx hl,(Nat.le_of_dvd hl hx).trans hu⟩,mem_support.mpr
    ⟨⟨Nat.pos_of_dvd_of_pos hy hl,(Nat.le_of_dvd hl hy).trans hu⟩,hd,hc.of_dvd_left hy⟩⟩,he⟩

theorem reciprocal_squares (N : ℕ) : ∑ d ∈ Icc 1 N, ((d:ℝ)^2)⁻¹ ≤ 2 := by
  let f (k : ℕ) := ((k:ℝ)+1)⁻¹
  have ht : ∑ d ∈ Icc 2 N, ((d:ℝ)^2)⁻¹ ≤ f 0 - f (N+1-2) := by
    rw [show Icc 2 N = Ico 2 (N+1) by ext; simp, sum_Ico_eq_sum_range, ← sum_range_sub']
    refine sum_le_sum fun k _ => ?_
    unfold f
    push_cast
    field_simp
    nlinarith
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun d : ℕ => ((d:ℝ)^2)⁻¹)
    (show Icc 1 N ⊆ insert 1 (Icc 2 N) by intro k; simp; omega) (by intros; positivity)
  rw [sum_insert (by simp)] at he
  have hf : 0 ≤ f (N+1-2) := by unfold f; positivity
  norm_num [show f 0 = 1 by simp [f]] at ht he hf
  linarith


theorem compare (hq : 0 < q) (N : ℕ) :
    reciprocal (sift q.primeFactors N) ≤ 2 * mass q N := by
  refine (sum_le_sum_of_subset_of_nonneg (square_cover hq N)
    (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  rw [sum_product]
  have hm : 0 ≤ mass q N := by unfold mass; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocal_squares N) hm)
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [mass, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [Nat.cast_mul, Nat.cast_pow,mul_inv]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pos_phi hs)
    (Nat.cast_le.mpr (Nat.totient_le s)) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le) (by positivity)

/-- No prime asymptotic or restriction on q relative to Z is needed here. -/
theorem mass_lower (hq : 0 < q) (hz : 0 ≤ Z) :
    (q.totient:ℝ) / q * log Z ≤ 2 * mass q ⌊Z⌋₊ :=
  (harmonic_sift hq hz).trans (compare hq _)

end Sieve

end
end
end Residues
