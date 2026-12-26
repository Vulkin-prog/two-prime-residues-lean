module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Selected finite steps of "Products of two primes in every reduced class
for almost all moduli".

Brice Pouly. CC BY 4.0. Produced with substantial assistance from
OpenAI Codex (GPT-6). Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
This file proves the simple-pole count after the shifts and their net
residues have been collected over a field. It also checks some changes
of variables and exponent inequalities. It neither formalizes the
analytic estimates nor proves a distribution theorem for primes.
-/

@[expose] public section
namespace Residues
open Finset Polynomial
noncomputable section

section Poles

variable {K : Type*} [Field K] [DecidableEq K]

/-- The shifts are already collected into a finite set. The value
c a is the signed multiplicity of the shift a. -/
def cleared (s : Finset K) (c : K → K) : K[X] :=
  ∑ a ∈ s, C (c a) * ∏ b ∈ s.erase a, (X + C b)

theorem degree_bound (s : Finset K) (c : K → K) :
    (cleared s c).natDegree ≤ s.card - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simp [card_erase_of_mem ha]

theorem eval_pole (s : Finset K) (c : K → K) {a : K} (ha : a ∈ s) :
    (cleared s c).eval (-a) = c a * ∏ b ∈ s.erase a, (-a + b) := by
  rw [cleared, eval_finsetSum, Finset.sum_eq_single_of_mem a ha]
  · simp [eval_prod]
  intro b _ hb
  rw [eval_mul, eval_prod]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hb, ha⟩) (by simp)

theorem nonzero_at_pole (s : Finset K) (c : K → K) {a : K}
    (ha : a ∈ s) (hc : c a ≠ 0) : cleared s c ≠ 0 := by
  intro h
  have hn : (∏ b ∈ s.erase a, (-a + b)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb he
    have hh : b ≠ a := (Finset.mem_erase.mp hb).1
    apply hh
    linear_combination he
  have h0 := eval_pole s c ha
  rw [h, eval_zero] at h0
  exact mul_ne_zero hc hn h0.symm

theorem clear_denominators (s : Finset K) (c : K → K) (y : K)
    (hy : ∀ a ∈ s, y + a ≠ 0) :
    (cleared s c).eval y =
       (∑ a ∈ s, c a / (y+a)) * ∏ a ∈ s, (y+a) := by
  rw [cleared, eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase s (fun b => y+b) ha]
  simp only [eval_add, eval_X, eval_C]
  rw [← mul_assoc, div_mul_cancel₀ _ (hy a ha)]

/-- Cardinality bound for an arbitrary finite set of solutions over
a field. The condition on c is exactly the survival of a pole. -/
theorem off_diagonal (s sol : Finset K) (c : K → K)
    (hc : ∃ a ∈ s, c a ≠ 0)
    (hgood : ∀ y ∈ sol, ∀ a ∈ s, y + a ≠ 0)
    (hz : ∀ y ∈ sol, ∑ a ∈ s, c a / (y+a) = 0) :
    sol.card ≤ s.card - 1 := by
  obtain ⟨a, ha, hca⟩ := hc
  have hn := nonzero_at_pole s c ha hca
  have hs : sol ⊆ (cleared s c).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
    change (cleared s c).eval y = 0
    rw [clear_denominators s c y (hgood y hy), hz y hy, zero_mul]
  exact (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (degree_bound s c)))

theorem six_shifts (s sol : Finset K) (c : K → K) (hs : s.card ≤ 6)
    (hc : ∃ a ∈ s, c a ≠ 0)
    (hgood : ∀ y ∈ sol, ∀ a ∈ s, y + a ≠ 0)
    (hz : ∀ y ∈ sol, ∑ a ∈ s, c a / (y+a) = 0) : sol.card ≤ 5 :=
  (off_diagonal s sol c hc hgood hz).trans (Nat.sub_le_sub_right hs 1)

end Poles

theorem two_components {ι κ J : Type*} (sol : Finset J)
    (a : Finset ι) (b : Finset κ)
    (f : J → ι × κ) (ha : a.card ≤ 5) (hb : b.card ≤ 5)
    (hm : Set.MapsTo f ↑sol ↑(a ×ˢ b)) (hi : Set.InjOn f ↑sol) :
    sol.card ≤ 25 := by
  apply (Finset.card_le_card_of_injOn f hm hi).trans
  rw [Finset.card_product]
  exact Nat.mul_le_mul ha hb


section Changes

variable {G : Type*} [CommGroup G]

/-- The variables are in the group of units. m n = b' and m n' = b.
The equivalence includes uniqueness of the common parameter. -/
theorem crossing (m n n' b b' : G) :
    (m*n = b' ∧ m*n' = b) ↔
      ∃! w : G, n = w/b ∧ m = b*b'/w ∧ n' = w/b' := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨m*n*n', ?_, ?_⟩
    · constructor
      · rw [eq_div_iff_mul_eq']
        ac_rfl
      constructor
      · rw [eq_div_iff_mul_eq']
        ac_rfl
      · rw [eq_div_iff_mul_eq']
        ac_rfl
    intro w hw
    rw [← (eq_div_iff_mul_eq'.mp hw.1)]
    ac_rfl
  · rintro ⟨w, ⟨hn,hm,hn'⟩,_⟩
    rw [hm, hn, hn']
    constructor
    · rw [div_mul_div_comm, div_eq_iff_eq_mul]
      ac_rfl
    · rw [div_mul_div_comm, div_eq_iff_eq_mul]
      ac_rfl

theorem multiplier_collision (x x' u u' : G)
    (h : x/u = x'/u') : x' = x*u'/u := by
  exact eq_div_iff_mul_eq'.mpr (div_eq_div_iff_mul_eq_mul.mp h).symm

variable {R : Type*} [CommRing R]

theorem origin_collision (A A' k k' u u' : R)
    (h : (A+k)*u' = (A'+k')*u) :
    k*u'-k'*u = u*A'-u'*A := by
  linear_combination h

theorem multiplier_shift (x b A k y u v : R)
    (h1 : b*u = x) (h2 : y*u = A+k) :
    b*(A+k+u*v) = x*(y+v) := by
  linear_combination (y+v)*h1 - b*h2

end Changes

/-- A single working divisor qstar suffices even when q has
many more divisors. -/
theorem working_divisor (q qstar δ : ℕ) (hq : qstar ∣ q)
    (hd : δ ∣ q) (hs : 0 < qstar) :
    qstar / qstar.gcd δ ∣ q / δ := by
  apply (Nat.dvd_div_iff_mul_dvd hd).mpr
  have hc : δ * (qstar / qstar.gcd δ) = qstar.lcm δ := by
    have hg : 0 < qstar.gcd δ := Nat.gcd_pos_of_pos_left δ hs
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm (Nat.gcd qstar δ) δ, mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left qstar δ), mul_comm]
  rw [hc]
  exact Nat.lcm_dvd hq hd

/-- The cleared determinant relation vanishes integrally when
the modulus exceeds its absolute size. -/
theorem integer_lift {z m : ℤ} (h : m ∣ z) (hs : |z| < m) : z = 0 := by
  by_contra hn
  have hl := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs m z).mpr h)
  exact (not_le.mpr hs) hl


section Exponents

/-- Contributions after division by q S², expressed as exponents
in base R. nu is the exponent of V. -/
theorem local_gain (nu : ℝ) :
    nu + (-1/3-5*nu)/16 = (33*nu-1)/48 := by ring

theorem repeated_margin (nu : ℝ) (hv : nu ≤ 1/33) :
    (-1:ℝ)/2 + 1/66 ≤ -1/3-5*nu := by linarith

theorem small_cutoff (nu ξ : ℝ) (hv : nu ≤ 1/33) (hx : ξ ≤ 1/1000) :
    6*(2+nu+2*ξ) < 15 := by linarith

theorem six_and_two (nu ξ : ℝ) :
    -16*nu + 6*(nu+ξ) + 2*(1+nu+ξ) + 2/3 - 3*(1-nu) =
             -1/3-5*nu+8*ξ := by ring

theorem cost_high (theta y : ℝ) (ht : 3 ≤ theta) (hy : 1 ≤ y) :
    8 - theta/2 - 6 - min y 1 ≤ -1/2 := by
  rw [min_eq_right hy]
  linarith

theorem cost_low (theta y : ℝ) (ht : 18 ≤ theta+y) (hy : y ≤ 1) (h0 : 0 ≤ y) :
    8 - theta/2 - min y 1 ≤ -1 := by
  rw [min_eq_left hy]
  linarith

theorem cost_middle (theta y nu ξ m : ℝ) (ht : 18 ≤ theta+y) (hy : 1 ≤ y)
    (hy' : y ≤ (2+nu+2*ξ)*(m+1)) (hm : m ≤ 5) (hv : 0 ≤ nu) (hx : 0 ≤ ξ) :
    8 - theta/2 - m - min y 1 ≤ -1 + 3*nu + 6*ξ := by
  rw [min_eq_right hy]
  nlinarith [mul_nonneg (show 0 ≤ nu+2*ξ by linarith) (sub_nonneg.mpr hm)]

theorem cost_middle_margin (nu ξ : ℝ) (hv : nu ≤ 1/33) (hx : ξ ≤ 1/1000) :
    -1 + 3*nu + 6*ξ < -1/2 := by linarith

theorem sieve_error (Q : ℝ) (hQ : Q ≤ 11/10) :
    Q*(1/2+4/32) + 1/10 ≤ 63/80 ∧ (63:ℝ)/80 < 2-Q := by
  constructor <;> linarith

theorem shortening : ((33:ℚ)+1/20)/70000 < 1/2000 ∧
                    ((33:ℚ)+1/20)/1000 < 331/10000 := by
  constructor <;> norm_num

theorem Bonferroni : (19 : ℚ)/2000 + 5^19 / Nat.factorial 19 < 1/100 ∧
    (19 : ℚ) * (331/10000) + 5^19 / Nat.factorial 19 < 63/100 := by
  constructor <;> norm_num [Nat.factorial]

theorem band_gain : (1:ℝ)/4 + 2/3 - 1 = -1/12 := by norm_num

end Exponents
end
end Residues

end
