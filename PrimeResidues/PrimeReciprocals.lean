module

public import PrimeResidues.PrimeWindow
public import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Abel summation for the mass of a window of primes -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Density

open PrimePairs Hyperbola Transfer Omitted Aggregate Filter
open scoped Topology

variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V M N L Q D H K ε η C W γ κ θ ξ a b δ ρ μ₀ x y z : ℝ} {I J : Set ℝ}

open Strip MeasureTheory

def mass (S : Finset ℕ) := ∑ p ∈ S, (p:ℝ)⁻¹

def bit (p : ℕ) : ℝ := if p.Prime then 1 else 0

def piCount (x : ℝ) : ℝ := ⌊x⌋₊.primeCounting

theorem bit_sum (x : ℝ) : ∑ p ∈ Icc 0 ⌊x⌋₊, bit p = piCount x := by
  simp only [bit,← sum_filter,← Nat.primesLE_eq_filter_Icc_zero,sum_const,
    nsmul_eq_mul,mul_one,Nat.primesLE_card_eq_primeCounting,piCount]

theorem mass_eq (a b : ℝ) :
    mass (window a b) = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹ * bit n := by
  have he : window a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [window,Finset.mem_sdiff,primes,Nat.mem_primesLE,mem_filter,mem_Ioc]
    grind
  rw [mass,he,sum_filter]
  exact sum_congr rfl fun n _ => by simp [bit]

theorem deriv_inv : deriv (fun x : ℝ => x⁻¹) = fun x => -1 / x^2 := by
  ext x
  simp only [deriv_inv',neg_div,one_div]

theorem inv_integrable (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => 1/x^2) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div (continuousOn_id.pow 2)
    (fun x hx => pow_ne_zero _ (ha.trans_le hx.1).ne')

theorem pi_integrable (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => 1/x^2*piCount x) (Set.Ioc a b) := by
  have ht := integrableOn_mul_sum_Icc bit (m:=0) ha.le (inv_integrable ha b)
  simp only [bit_sum] at ht
  exact ht.mono_set Set.Ioc_subset_Icc_self

theorem abel_mass (ha : 0 < a) (hb : a ≤ b) :
    mass (window a b) = piCount b/b - piCount a/a +
      ∫ x in Set.Ioc a b, 1/x^2*piCount x := by
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t :=
    fun t ht => differentiableAt_inv (ha.trans_le ht.1).ne'
  have hg : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv]
    simp only [neg_div]
    exact (inv_integrable ha b).neg
  rw [mass_eq,sum_mul_eq_sub_sub_integral_mul bit ha.le hb hd hg,bit_sum,bit_sum,
    deriv_inv]
  simp only [bit_sum,neg_div,neg_mul,integral_neg,sub_neg_eq_add]
  rw [div_eq_inv_mul (piCount b),div_eq_inv_mul (piCount a)]


end Density

end
end
end Residues
