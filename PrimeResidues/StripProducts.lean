module

public import PrimeResidues.PrimeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Oriented factorizations count each integer of the strip once -/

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

abbrev Pair := Σ _ : ℕ, ℕ

def times (z : Pair) : ℕ := z.1*z.2

def partners (X : ℝ) (p : ℕ) := window (X^2/p) (2*(X^2/p))

def pairs (X Y M : ℝ) : Finset Pair := (window Y M).sigma (partners X)

def products (X Y M : ℝ) := (pairs X Y M).image times

def strip (X W : ℝ) := products X (X*exp (-W)) X

theorem mem_partners (hp : 0 < p) :
    n ∈ partners X p ↔ n.Prime ∧ X^2 < (p:ℝ)*n ∧ (p:ℝ)*n ≤ 2*X^2 := by
  rw [partners,mem_window (by positivity) (by positivity),
    div_lt_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (n:ℝ)]

theorem pair_iff (hy : 0 ≤ Y) (hm : 0 ≤ M) {z : Pair} :
    z ∈ pairs X Y M ↔ z.1.Prime ∧ z.2.Prime ∧ Y < z.1 ∧ (z.1:ℝ) ≤ M ∧
      X^2 < (times z:ℝ) ∧ (times z:ℝ) ≤ 2*X^2 := by
  rw [pairs,mem_sigma,mem_window hy hm,times,Nat.cast_mul]
  by_cases hp : z.1.Prime
  · rw [mem_partners hp.pos]
    tauto
  · simp [hp]

theorem mem_products (hy : 0 ≤ Y) (hm : 0 ≤ M) :
    n ∈ products X Y M ↔ X^2 < n ∧ (n:ℝ) ≤ 2*X^2 ∧
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Y < p ∧ (p:ℝ) ≤ M ∧ p*r=n := by
  rw [products,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hp,hr,hl,hu,hn,ht⟩ := (pair_iff hy hm).mp hz
    exact ⟨hn,ht,z.1,z.2,hp,hr,hl,hu,rfl⟩
  · rintro ⟨hn,ht,p,r,hp,hr,hl,hu,rfl⟩
    exact ⟨⟨p,r⟩,(pair_iff hy hm).mpr ⟨hp,hr,hl,hu,hn,ht⟩,rfl⟩

theorem mem_strip (hx : 0 < X) :
    n ∈ strip X W ↔ X^2 < n ∧ (n:ℝ) ≤ 2*X^2 ∧
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ X*exp (-W) < p ∧ (p:ℝ) ≤ X ∧ p*r=n :=
  mem_products (by positivity) hx.le

theorem orientation (hx : 0 < X) (hp : (p:ℝ) ≤ X)
    (hn : X^2 < (↑(p*n):ℝ)) : X < n := by
  rw [Nat.cast_mul] at hn
  by_contra! h
  exact hn.not_ge ((mul_le_mul hp h (by positivity) hx.le).trans_eq (sq X).symm)

theorem unique_first (hx : 0 < X) (hp : p.Prime) (hq : q.Prime) (hm : m.Prime)
    (h₁ : (p:ℝ) ≤ X) (h₂ : (q:ℝ) ≤ X) (hn : X^2 < (↑(q*m):ℝ)) (he : p*n=q*m) :
    p=q := by
  have hd : p ∣ q*m := he ▸ dvd_mul_right p n
  rcases hp.dvd_mul.mp hd with hl | hr
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hl
  · have hh := (Nat.prime_dvd_prime_iff_eq hp hm).mp hr
    exact ((orientation hx h₂ hn).not_ge (hh ▸ h₁)).elim

theorem times_inj (hx : 0 < X) (hy : 0 ≤ Y) (hm : 0 ≤ M) (hu : M ≤ X) :
    Set.InjOn times (pairs X Y M) := by
  rintro ⟨p,n⟩ ha ⟨q,m⟩ hb he
  obtain ⟨hp,_,_,hp',_⟩ := (pair_iff hy hm).mp ha
  obtain ⟨hq,hr,_,hq',hh,_⟩ := (pair_iff hy hm).mp hb
  have he' : p=q := unique_first hx hp hq hr (hp'.trans hu) (hq'.trans hu) hh he
  change p*n=q*m at he
  subst q
  exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hp.pos he))


theorem products_card (hx : 0 < X) (hy : 0 ≤ Y) (hm : 0 ≤ M) (hu : M ≤ X) :
    ((products X Y M).card:ℝ) = ∑ p ∈ window Y M, ((partners X p).card:ℝ) := by
  rw [products,card_image_iff.mpr (times_inj hx hy hm hu),pairs,card_sigma,Nat.cast_sum]

theorem products_empty (hy : 0 ≤ Y) (hm : 0 ≤ M) (he : M ≤ Y) (X : ℝ) :
    products X Y M = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
  obtain ⟨_,_,p,r,_,_,hp,hq,_⟩ := (mem_products hy hm).mp hn
  exact hp.not_ge (hq.trans he)

theorem products_split (hy : 0 ≤ Y) (hz : 0 ≤ Z) (he : Y ≤ Z) (hu : Z ≤ M) (X : ℝ) :
    products X Y M = products X Y Z ∪ products X Z M := by
  have hm := hz.trans hu
  ext n
  rw [mem_union,mem_products hy hm,mem_products hy hz,mem_products hz hm]
  constructor
  · rintro ⟨hl,hr,p,r,hp,hq,h₁,h₂,hn⟩
    rcases le_or_gt (p:ℝ) Z with h | h
    · exact Or.inl ⟨hl,hr,p,r,hp,hq,h₁,h,hn⟩
    · exact Or.inr ⟨hl,hr,p,r,hp,hq,h,h₂,hn⟩
  · rintro (⟨hl,hr,p,r,hp,hq,h₁,h₂,hn⟩|⟨hl,hr,p,r,hp,hq,h₁,h₂,hn⟩)
    · exact ⟨hl,hr,p,r,hp,hq,h₁,h₂.trans hu,hn⟩
    · exact ⟨hl,hr,p,r,hp,hq,he.trans_lt h₁,h₂,hn⟩

theorem products_disjoint (hx : 0 < X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hu : Z ≤ M) (hm : M ≤ X) :
    Disjoint (products X Y Z) (products X Z M) := by
  refine disjoint_left.mpr fun n ha hb => ?_
  obtain ⟨_,_,p,r,hp,_,_,hp',he⟩ := (mem_products hy hz).mp ha
  obtain ⟨hl,_,q,m,hq,hr,hq',hv,rfl⟩ := (mem_products hz (hz.trans hu)).mp hb
  have hh := unique_first hx hp hq hr (hp'.trans (hu.trans hm)) (hv.trans hm) hl he
  exact hq'.not_ge (hh ▸ hp')

end Strip

end
end
end Residues
