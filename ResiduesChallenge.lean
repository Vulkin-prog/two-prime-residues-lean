module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Duality

/-! # Products of two primes in every reduced class for almost all moduli

Brice Pouly. First edition, Zenodo 10.5281/zenodo.25660704.

The moduli in (Q, 2Q] are integers. The exceptional set is common to
all reduced classes, all intervals in the two prescribed boxes and all
real cutoffs on the product. Counts of prime pairs are ordered. The band
in Corollary 1.3 instead counts integers. The assertions include every
numbered result, the main consequences in the abstract, and strengthened
versions proved in the same development. Logarithms are natural.
-/

open Finset Filter Real
open scoped Classical Topology
@[expose] public section
noncomputable section

/-! ## Characters, congruences and data for the local bilinear estimate -/
namespace PrimeVariance
/-- Complex Dirichlet characters modulo q, extended by zero off the units. -/
abbrev DC (q : ℕ) := DirichletCharacter ℂ q
end PrimeVariance
namespace Residues.Repeats
variable {q p : ℕ}
/-- Diameter at most X for a finite set of integers. -/
def Width (F : Finset ℤ) (X : ℝ) :=
  ∀ x ∈ F, ∀ y ∈ F, |(x:ℝ)-y| ≤ X
/-- Points of F in the residue class a. -/
def progression (F : Finset ℤ) (a : ZMod q) :=
  F.filter (fun z : ℤ ↦ (z : ZMod q) = a)
/-- The congruence indicator modulo p minus its average on units, used for prime p. -/
def kernel (u : (ZMod p)ˣ) (z x : ℤ) : ℝ :=
  (if (z:ZMod p)*x = u then 1 else 0) -
    (if (z:ZMod p)*x ≠ 0 then 1 / ((p:ℝ)-1) else 0)
/-- Prime labels, prescribed unit classes, two integer supports and two real cutoffs. The local sum uses only the first five fields. -/
structure Data (q : ℕ) where
  primes : Finset ℕ
  a : ∀ t : ↥primes, (ZMod t.val)ˣ
  b : ↥primes → (ZMod q)ˣ
  N : Finset ℤ
  M : Finset ℤ
  chi : ℤ → ℝ
  psi : ℤ → ℝ
/-- One of the selected primes. -/
abbrev Data.Label (D : Data q) := ↥D.primes
/-- Column indices with residue w / b(t) modulo q. -/
def Data.columns (D : Data q) (w : (ZMod q)ˣ) (t : D.Label) :=
  progression D.N (↑(w / D.b t) : ZMod q)
/-- Middle indices in the prescribed class for the label pair. -/
def Data.mids (D : Data q) (w : (ZMod q)ˣ) (t t' : D.Label) :=
  progression D.M (↑(D.b t * D.b t' / w) : ZMod q)
/-- The disjoint union of the columns over the labels. -/
abbrev Data.Coord (D : Data q) (w : (ZMod q)ˣ) :=
  Σ t : D.Label, ↥(D.columns w t)
/-- The label of a column. -/
def Data.label (D : Data q) (w : (ZMod q)ˣ) (i : D.Coord w) := i.1
/-- Weighted matrix element, with the two prime labels interchanged. -/
def Data.entries (D : Data q) (w : (ZMod q)ˣ) (R : ℝ)
    (t t' : D.Label) (n n' : ℤ) :=
  D.chi n * D.chi n' / R * ∑ m ∈ D.mids w t t',
    D.psi m ^ 2 * kernel (D.a t') m n * kernel (D.a t) m n'
/-- The matrix at fixed w, including the diagonal label blocks. -/
def Data.crossed (D : Data q) (w : (ZMod q)ˣ) (R : ℝ) :
    Matrix (D.Coord w) (D.Coord w) ℝ :=
  Matrix.of (fun i j ↦ D.entries w R i.1 j.1 i.2.val j.2.val)
/-- The same matrix with all equal-label blocks set to zero. -/
def Data.deleted (D : Data q) (w : (ZMod q)ˣ) (R : ℝ) :
    Matrix (D.Coord w) (D.Coord w) ℝ :=
  Matrix.of (fun i j ↦ if i.1 = j.1 then 0 else D.crossed w R i j)
/-- Bilinear sum for one label on the two supports, with arbitrary complex coefficients. -/
def bilinear (D : Data q) (α β : ℤ → ℂ) (t : D.Label) :=
  ∑ m ∈ D.M, ∑ n ∈ D.N, if (m:ZMod q)*n = D.b t then
    β m * α n * (kernel (D.a t) m n:ℂ) else 0
end Residues.Repeats

namespace TwoPrimes
open PrimeVariance
open Residues.Repeats (Data Width kernel bilinear)
variable {q d e p n m c s t l k j i : ℕ} {S T F : Finset ℕ}
variable {X Y Z R A B P U V W M N L Q H K ε η a b δ ρ γ x y z : ℝ} {I J : Set ℝ}

/-! ## The discrepancy and the common exceptional set -/
namespace Hyperbola
/-- All primes at most X. -/
def primes (X : ℝ) := Nat.primesLE ⌊X⌋₊
/-- Indicator of the congruence mn = a modulo q. -/
def indicator (a : (ZMod q)ˣ) (m n : ℕ) : ℝ :=
  if (m:ZMod q) * (n:ZMod q) = a.val then 1 else 0
end Hyperbola
open Hyperbola
namespace PrimePairs
/-- Interval in [0,4X], with any endpoint convention. -/
def admissible (X : ℝ) (I : Set ℝ) := I ⊆ Set.Icc 0 (4*X) ∧ I.OrdConnected
/-- The primes belonging to I in the given box. -/
def slice (M : ℝ) (I : Set ℝ) := (primes (4*M)).filter (fun p : ℕ => (p:ℝ) ∈ I)
/-- Ordered prime pairs in the two intervals with product at most y. -/
def region (M N : ℝ) (I J : Set ℝ) (y : ℝ) :=
  (slice M I ×ˢ slice N J).filter (fun z : ℕ × ℕ => (z.1:ℝ) * z.2 ≤ y)
/-- Congruence indicator minus its mean over the reduced classes. -/
def delta (a : (ZMod q)ˣ) (z : ℕ × ℕ) :=
  indicator a z.1 z.2 - (if (z.1*z.2).Coprime q then (q.totient:ℝ)⁻¹ else 0)
/-- Signed discrepancy on any finite set of pairs. -/
def sumOn (a : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)) := ∑ z ∈ P, delta a z
/-- Absolute errors for all classes, intervals and product cutoffs. -/
def values (q : ℕ) (M N : ℝ) : Set ℝ :=
  {e | ∃ (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ), admissible M I ∧ admissible N J ∧
        e = |sumOn a (region M N I J y)|}
/-- Supremum of these errors, with class-dependent choices allowed. -/
def E (q : ℕ) (M N : ℝ) := sSup (values q M N)
/-- The discrepancy at modulus one vanishes. -/
theorem E_one (M N : ℝ) : E 1 M N = 0 := by sorry
end PrimePairs
open PrimePairs
namespace Omitted
/-- Integers l with Q < l ≤ 2Q. -/
def dyad (Q : ℝ) := Ioc ⌊Q⌋₊ ⌊2*Q⌋₊
/-- Primes in the indicated window must have multiplicity different from one. -/
def allowed (U P : ℝ) (p k : ℕ) : Prop := (U < p ∧ (p:ℝ) ≤ P) → k ≠ 1
/-- There is no prime of multiplicity one in the window (U,P]. -/
def Bad (U P : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → allowed U P p (n.factorization p)
/-- Moduli in the dyad with this property. -/
def badDyad (U P Q : ℝ) := (dyad Q).filter (Bad U P)
/-- Reciprocal of Euler's totient. -/
def invPhi (n : ℕ) := (n.totient:ℝ)⁻¹
/-- Absolute constant for the small-prime estimate. -/
def smallC := 2 * ((log 2)⁻¹ + 4)
/-- Constant for the sum with a logarithmic weight. -/
def massC := exp 6 * exp 6 * smallC * smallC
/-- Absolute constant in the dyadic bound on prime powers. -/
def chebC := log 4 + 32/log 2
/-- Combined constant for omitted moduli. -/
def cost := 8 * massC * chebC
end Omitted
open Omitted
namespace Density
/-- The number of primes up to the real endpoint x. -/
def piCount (x : ℝ) : ℝ := ⌊x⌋₊.primeCounting
/-- The error tolerance of Theorem 1.1 at X = Q/V. -/
def target (A Q V : ℝ) := (Q/V)^2 / (Q * (log Q)^A)
/-- Members of a given set that exceed the tolerance. -/
def misses (A Q V : ℝ) (S : Finset ℕ) :=
  S.filter (fun l => target A Q V < E l (Q/V) (Q/V))
/-- The common exceptional set in the dyad. -/
def exceptional (A Q V : ℝ) := misses A Q V (dyad Q)
/-- All remaining moduli in the dyad. -/
def majority (A Q V : ℝ) :=
  (dyad Q).filter (fun l => E l (Q/V) (Q/V) ≤ target A Q V)
/-- Numerator of the logarithmic factor in the exceptional set estimate. -/
def loss (Q V : ℝ) := log V + log (log Q)
/-- For all sufficiently large real Q a fraction strictly above b meets the target. -/
def proportion (A δ b : ℝ) :=
  ∀ᶠ Q : ℝ in atTop, b * ((dyad Q).card:ℝ) < ((majority A Q (Q^δ)).card:ℝ)
/-- Theorem 1.1, including both strict percentages, with one common threshold. -/
theorem theorem_1_1 (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      (∀ V : ℝ, 1 ≤ V → V ≤ Q^(1/10:ℝ) →
        ((exceptional A Q V).card:ℝ) ≤ C * (Q * (log V + log (log Q)) / log Q)) ∧
      99/100 * ((dyad Q).card:ℝ) < ((majority A Q (Q^(1/70000:ℝ))).card:ℝ) ∧
      37/100 * ((dyad Q).card:ℝ) < ((majority A Q (Q^(1/1000:ℝ))).card:ℝ) := by sorry
/-- The order bound holds for every V at least one. -/
theorem exceptions (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V →
      ((exceptional A Q V).card:ℝ) ≤ C * (Q * loss Q V / log Q) := by sorry
/-- Lower bound on the proportion at a general power shortening. -/
theorem power_proportion (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hb : b ≤ 1) (h : 599*δ + log (1/(599*δ))^19 / (Nat.factorial 19:ℝ) < 1-b) :
    proportion A δ b := by sorry
/-- More than 99.13% and 40.09% respectively at the two specified powers. -/
theorem numerical (ha : 0 < A) :
    proportion A (1/70000) (9913/10000) ∧ proportion A (1/1000) (4009/10000) := by sorry
end Density
/-! ## Relative asymptotics, the aggregate estimate and the band -/
namespace Strip
/-- Primes in the interval (U,V]. -/
def window (U V : ℝ) := primes V \ primes U
end Strip
namespace Products
open Density Strip
/-- Ordered pairs from the two sets in the specified reduced class. -/
def hits (a : (ZMod q)ˣ) (S T : Finset ℕ) :=
  (S ×ˢ T).filter (fun z : ℕ × ℕ => (z.1:ZMod q)*z.2 = a.val)
/-- The same pairs, with unequal components required when distinct is true. -/
def pairs (a : (ZMod q)ˣ) (S T : Finset ℕ) (distinct : Bool) :=
  (hits a S T).filter (fun z => distinct = true → z.1 ≠ z.2)
/-- Relative error at most (log q)⁻ᴬ in every reduced class, with or without equal primes. -/
def asymptotic (A : ℝ) (q : ℕ) (Y : ℝ) :=
  ∀ (a : (ZMod q)ˣ) (D₀ : Bool),
    |((pairs a (primes Y) (primes Y) D₀).card:ℝ) - (piCount Y)^2/q.totient| ≤
      ((piCount Y)^2/q.totient) / (log q)^A
/-- The analogous bound for arbitrary prime sets S and T. -/
def correct (A : ℝ) (q : ℕ) (S T : Finset ℕ) :=
  ∀ (a : (ZMod q)ˣ) (D₀ : Bool),
    |((pairs a S T D₀).card:ℝ) - ((S.card:ℝ) * T.card / q.totient)| ≤
      ((S.card:ℝ) * T.card / q.totient) / (log q)^A
/-- Simultaneous bound on two independently chosen upper intervals retaining a fraction at least 1−z. -/
def profile (A z X : ℝ) (q : ℕ) :=
  ∀ T U α β : ℝ, X/2 ≤ T → T ≤ 2*X → X/2 ≤ U → U ≤ 2*X →
    0 ≤ α → α ≤ z → 0 ≤ β → β ≤ z →
    correct A q (window (α*T) T) (window (β*U) U)
/-- The endpoint shortened by a power of the logarithm. -/
def endLog (K : ℝ) (q : ℕ) := (q:ℝ)/(log q)^K
/-- Every reduced class contains a product of distinct primes in the upper half of the interval. -/
def represented (q : ℕ) (Y : ℝ) :=
  ∀ a : (ZMod q)ˣ, ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p ≠ r ∧
    Y/2 < (p:ℝ) ∧ (p:ℝ) ≤ Y ∧ Y/2 < (r:ℝ) ∧ (r:ℝ) ≤ Y ∧
    (p:ZMod q) * (r:ZMod q) = a.val
/-- Moduli satisfying both the asymptotic and the representation property at q raised to 1−δ. -/
def powerGood (A δ Q : ℝ) :=
  (dyad Q).filter (fun q => asymptotic A q ((q:ℝ)^(1-δ)) ∧
    represented q ((q:ℝ)^(1-δ)))
/-- The relative estimate in the abstract for primes up to the modulus. -/
theorem abstract_full (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q q := by sorry
/-- The same estimate for every fixed logarithmic shortening. -/
theorem abstract_log (ha : 0 < A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q ((q:ℝ)/(log q)^K) := by sorry
/-- The common exceptional set also works for the upper intervals specified in profile. -/
theorem both (ha : 0 < A) (hK : 0 ≤ K) (hz : 0 ≤ z) (hu : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad Q ∧ (S.card:ℝ) ≤ C * (Q*log (log Q)/log Q) ∧
      ∀ q ∈ dyad Q \ S, asymptotic A q (endLog K q) ∧
        profile A z (Q/(log Q)^K) q := by sorry
/-- Relative asymptotic and distinct factors for more than 99.13% and 40.09% respectively. -/
theorem abstract_powers (ha : 0 < A) :
    ∀ᶠ Q : ℝ in atTop,
      9913/10000 * ((dyad Q).card:ℝ) < ((powerGood A (1/70000) Q).card:ℝ) ∧
      4009/10000 * ((dyad Q).card:ℝ) < ((powerGood A (1/1000) Q).card:ℝ) := by sorry
/-- The corresponding sufficient condition for any fixed power in (0,1/599). -/
theorem power_result (ha : 0 < A) (hd : 0 < δ) (hd' : δ < 1/599)
    (hb : b ≤ 1) (h : 599*δ + log (1/(599*δ))^19 / (Nat.factorial 19:ℝ) < 1-b) :
    ∀ᶠ Q : ℝ in atTop, b * ((dyad Q).card:ℝ) < ((powerGood A δ Q).card:ℝ) := by sorry
/-- Explicit loss for passing to ordinary prime counts and optionally removing the diagonal. -/
theorem finite_accuracy (hq : 0 < q) (hk : 0 < k) (hw : (k:ℝ) ≤ X)
    (hi : admissible X I) (hj : admissible X J) (a : (ZMod q)ˣ) (D₀ : Bool) :
    |(q.totient:ℝ) * (pairs a (slice X I) (slice X J) D₀).card -
      ((slice X I).card:ℝ) * (slice X J).card| ≤
      ((k:ℝ)+1) * (q.totient * E q X X) + 25*X^2/k + 8*X*q.primeFactors.card := by sorry
end Products
namespace Aggregate
/-- Main term on the right of the cumulative bound. -/
def bill (X M B : ℝ) :=
  X^2/(log X)^3 * (B+log (log X)) * (B+log (log X)+log (X/M))
/-- Factor involving the positive part of log(Q/M) in the dyadic bound. -/
def height (X M Q : ℝ) := log (log X) + max 0 (log (Q/M))
/-- Theorem 1.2, both cumulative and dyadic estimates in the original range. -/
theorem theorem_1_2 :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ,
      X = √(M*N) → X^(9/10:ℝ) ≤ M → M ≤ N →
      (∀ B : ℝ, 0 ≤ B → B ≤ log X/10 →
        ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ C * bill X M B) ∧
      (∀ D Q : ℝ, 0 < D → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
        ∑ n ∈ dyad Q, E n M N ≤ K*X^2/(log X)^3 * height X M Q) := by sorry
/-- Extension up to any fixed exponent below 4/3. There is no lower cutoff on Q. -/
theorem aggregate_strong (ha : a < 4/3) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ,
      X = √(M*N) → X^(2-a) ≤ M → M ≤ N →
      (∀ B : ℝ, 0 ≤ B → B ≤ (a-1)*log X →
        ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n M N ≤ C * bill X M B) ∧
      (∀ Q : ℝ, Q ≤ X^a →
        ∑ n ∈ dyad Q, E n M N ≤ K*X^2/(log X)^3 * height X M Q) := by sorry
end Aggregate
namespace Strip
/-- Ordered integer pair, written as a dependent pair for finite unions of fibers. -/
abbrev Pair := Σ _ : ℕ, ℕ
/-- Primes r such that X² < pr ≤ 2X². -/
def partners (X : ℝ) (p : ℕ) := window (X^2/p) (2*(X^2/p))
/-- Prime pairs with first coordinate in (Y,M] and second in the corresponding window. -/
def pairs (X Y M : ℝ) : Finset Pair := (window Y M).sigma (partners X)
/-- Product of the two coordinates. -/
def times (z : Pair) : ℕ := z.1*z.2
/-- Set of integer products of the pairs. -/
def products (X Y M : ℝ) := (pairs X Y M).image times
/-- Products with the first prime in (X exp(−W),X]. -/
def strip (X W : ℝ) := products X (X*exp (-W)) X
/-- Intrinsic characterization of the band. -/
theorem mem_strip (hx : 0 < X) :
    n ∈ strip X W ↔ X^2 < n ∧ (n:ℝ) ≤ 2*X^2 ∧
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ X*exp (-W) < p ∧ (p:ℝ) ≤ X ∧ p*r=n := by sorry
/-- The smaller prime is determined by the product when M ≤ X. -/
theorem times_inj (hx : 0 < X) (hy : 0 ≤ Y) (hm : 0 ≤ M) (hu : M ≤ X) :
    Set.InjOn times (pairs X Y M) := by sorry
/-- Signed error for integers up to the endpoint y. -/
def signed (a : (ZMod q)ˣ) (S : Finset ℕ) (y : ℝ) :=
  ∑ n ∈ S.filter (fun n : ℕ => (n:ℝ) ≤ y), delta a (n,1)
/-- The summand has the usual congruence and coprimality indicators. -/
theorem standard_delta (a : (ZMod q)ˣ) (n : ℕ) :
    delta a (n,1) =
      (if (n:ZMod q) = a.val then (1:ℝ) else 0) -
        (if n.Coprime q then (q.totient:ℝ)⁻¹ else 0) := by sorry
/-- Absolute errors over all reduced classes and endpoints. -/
def spectrum (q : ℕ) (S : Finset ℕ) : Set ℝ :=
  {u | ∃ (a : (ZMod q)ˣ) (y : ℝ), u = |signed a S y|}
/-- The maximum absolute error for a given modulus. -/
def discrepancy (q : ℕ) (S : Finset ℕ) := sSup (spectrum q S)
/-- Sum of these maxima through level Z. -/
def cumulative (Z : ℝ) (S : Finset ℕ) :=
  ∑ n ∈ Icc 1 ⌊Z⌋₊, discrepancy n S
/-- Relative error factor in Corollary 1.3. -/
def densityFactor (X W B : ℝ) :=
  (B+log (log X)) * (B+W+log (log X)) / log X
/-- Corollary 1.3, both size estimates and the aggregate discrepancy. -/
theorem corollary_1_3 :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ W B : ℝ,
      1 ≤ W → W ≤ log X/10 → 0 ≤ B → B ≤ log X/10 →
      X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
      ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 ∧
      cumulative (X*exp B) (strip X W) ≤ G*(strip X W).card * densityFactor X W B := by sorry
/-- Simultaneous extension in width W and level parameter B. -/
theorem strip_strong (ha : a < 4/3) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ W B : ℝ,
      1 ≤ W → W ≤ (a-1)*log X → 0 ≤ B → B ≤ (a-1)*log X →
      X^2*W/(256*(log X)^2) ≤ ((strip X W).card:ℝ) ∧
      ((strip X W).card:ℝ) ≤ 432*X^2*W/(log X)^2 ∧
      cumulative (X*exp B) (strip X W) ≤ G*(strip X W).card * densityFactor X W B := by sorry
end Strip
namespace Products
open Strip Density Asymptotics
variable {β : ℝ}
/-- Sum of the maximal prime-pair errors through X exp(B). -/
def total (X B : ℝ) := ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, E n X X
/-- Both the count and its average weighted by the two prime logarithms. -/
def weightedSum (a : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)) :=
  ∑ z ∈ P, log z.1 * log z.2 * delta a z
/-- Absolute weighted errors as the class, intervals and cutoff vary. -/
def weightedValues (q : ℕ) (X : ℝ) : Set ℝ :=
  {u | ∃ (a : (ZMod q)ˣ) (I J : Set ℝ) (y : ℝ), admissible X I ∧ admissible X J ∧
        u = |weightedSum a (region X X I J y)|}
/-- Supremum of the weighted errors. -/
def weightedE (q : ℕ) (X : ℝ) := sSup (weightedValues q X)
/-- Sum of all maximal errors at level X exp(o(√log X)), relative to X²/(log X)². -/
theorem abstract_aggregate {f : ℝ → ℝ} (hf : f =o[atTop] (fun X => √(log X))) :
    (fun X => total X (f X)) =o[atTop] (fun X => X^2/(log X)^2) := by sorry
/-- The same little-o estimate relative to the square of the prime count. -/
theorem aggregate_pi {f : ℝ → ℝ} (hf : f =o[atTop] (fun X => √(log X))) :
    (fun X => total X (f X)) =o[atTop] (fun X => (piCount X)^2) := by sorry
/-- The weighted estimate after Theorem 1.2, with extended level range. -/
theorem weighted (ha : 1 ≤ a) (ha' : a < 4/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ (a-1)*log X →
      ∑ n ∈ Icc 1 ⌊X*exp B⌋₊, weightedE n X ≤
      C * (X^2 * (B+log (log X))^2 / log X) := by sorry
/-- The saving (log X) to the power −1/12 from the example in Section 1. -/
theorem strip_example :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      cumulative (X*exp ((log X)^(1/4:ℝ))) (strip X ((log X)^(2/3:ℝ))) ≤
        C * (strip X ((log X)^(2/3:ℝ))).card * (log X)^(-1/12:ℝ) := by sorry
/-- The band estimate with level and width parameters given by powers of log X. -/
theorem strip_rates (hb : 0 < β) (hw : β ≤ γ) (hu : β+γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      cumulative (X*exp ((log X)^β)) (strip X ((log X)^γ)) ≤
        C * (strip X ((log X)^γ)).card * (log X)^(β+γ-1) := by sorry
end Products
/-! ## A varying prime factor, the exceptional moduli and the individual bound -/
namespace Frequencies
/-- Primes in (R,2R] that are units modulo q. -/
def Labels (S : Finset ℕ) (R : ℝ) (q : ℕ) := ∀ p ∈ S,
  p.Prime ∧ R < p ∧ (p:ℝ) ≤ 2*R ∧ IsUnit (p:ZMod q)
end Frequencies
namespace Conductors
open Frequencies
/-- Support widths and coefficient bounds in Theorem 2.1, with arbitrary choices of both unit classes. -/
structure Problem (D₀ : Data q) (α β : ℤ → ℂ) (R S : ℝ) : Prop where
  primes : Labels D₀.primes R q
  nSize : Width D₀.N (4*q*S)
  mSize : Width D₀.M (4*q*S)
  left : ∀ n ∈ D₀.N, ‖α n‖ ≤ 1
  right : ∀ m ∈ D₀.M, ‖β m‖ ≤ 1
/-- Improved threshold R^(50/3) times V^16 on the fixed cofactor. -/
def required (R V : ℝ) := R^(50/3:ℝ) * V^16
/-- Relative factor in the bilinear estimate, including the arbitrary loss R^η. -/
def saving (R V η : ℝ) :=
  (V^33 / R)^(1/48:ℝ) * R^η
/-- Theorem 2.1 in its original range, with no upper bound on q. -/
theorem theorem_2_1 (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → R^18 ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by sorry
/-- Theorem 2.1 with the two supports and both systems of classes written explicitly. -/
theorem supported_intervals (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V S : ℝ) (q : ℕ), 2 ≤ R → R^18 ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) → S = R/V →
      ∀ (P : Finset ℕ), Labels P R q →
      ∀ (u : ∀ t : ↥P, (ZMod t.val)ˣ) (v : ↥P → (ZMod q)ˣ)
        (N M : Finset ℤ) (α β : ℤ → ℂ),
      Width N (4*q*S) → Width M (4*q*S) →
      (∀ n ∈ N, ‖α n‖ ≤ 1) → (∀ m ∈ M, ‖β m‖ ≤ 1) →
      (∑ t : ↥P, ‖∑ m ∈ M, ∑ n ∈ N, if (m:ZMod q)*n = v t then
        α n * β m * (kernel (u t) m n:ℂ) else 0‖) ≤
      K*q*S^2*(V^33/R)^(1/48:ℝ)*R^η := by sorry
/-- The same estimate with the V-dependent cofactor threshold. -/
theorem local_strong (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → required R V ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by sorry
/-- The uniform sufficient threshold R^(566/33). -/
theorem uniform_strong (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R V : ℝ) (q : ℕ), 2 ≤ R → R^(566/33:ℝ) ≤ q →
      1 ≤ V → V ≤ R^(1/33:ℝ) →
      ∀ (D₀ : Data q) (α β : ℤ → ℂ), Problem D₀ α β R (R/V) →
      ∑ t, ‖bilinear D₀ α β t‖ ≤ K*q*(R/V)^2*saving R V η := by sorry
end Conductors
namespace Transfer
open Conductors
variable {C : ℝ}
/-- Moduli in the dyad with a prime of multiplicity one in the given window. -/
def good (U P Q : ℝ) := (Omitted.dyad Q).filter (fun l => ¬ Omitted.Bad U P l)
/-- The precise factorization condition for membership. -/
theorem mem_good :
    l ∈ good U P Q ↔ l ∈ Omitted.dyad Q ∧
      ∃ t : ℕ, t.Prime ∧ U < t ∧ (t:ℝ) ≤ P ∧ l.factorization t = 1 := by sorry
/-- Lower prime cutoff for the shortening V. -/
def threshold (V L ε C : ℝ) := V^(33+ε) * L^C
/-- Upper prime cutoff as a function of Q. -/
def endpoint (Q γ : ℝ) := Q^γ/2
/-- Proposition 2.2, with the original endpoints and size conditions. -/
theorem proposition_2_2 (ha : 0 < A) (he : 0 < ε) (D : ℝ) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
      ∑ l ∈ good (threshold (max 1 (Q/M)) (log X) ε C) (endpoint Q (1/19)) Q,
        E l M N ≤ G*X^2/(log X)^A := by sorry
/-- The bound with flexible upper cutoff, C greater than 144A and no ordering of the lengths. -/
theorem full_good (ha : 0 < A) (he : 0 < ε) (hc : 144*A < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q V P : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → 0 < Q → 1 ≤ V → Q/V ≤ M → Q/V ≤ N →
      (threshold V (log X) ε C < P → P * required P V ≤ Q/2) →
      ∑ l ∈ good (threshold V (log X) ε C) P Q, E l M N ≤ G*X^2/(log X)^A := by sorry
/-- A sufficient power cutoff with exponent up to 33/599. -/
theorem power_good (ha : 0 < A) (he : 0 < ε) (hc : 144*A < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q V γ : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → 0 < Q → 1 ≤ V → Q/V ≤ M → Q/V ≤ N →
      0 < γ → γ ≤ 33/599 →
      ∑ l ∈ good (threshold V (log X) ε C) (endpoint Q γ) Q, E l M N ≤
        G*X^2/(log X)^A := by sorry
end Transfer
namespace Distribution
/-- Absolute value of a character sum over a finite prime set. -/
def primeNorm (χ : DC q) (S : Finset ℕ) := ‖∑ p ∈ S, χ p‖
/-- The norm with additive allowance L. -/
def enlarged (L : ℝ) (S : Finset ℕ) (χ : DC q) := primeNorm χ S + L
/-- Sum of the two enlarged norms multiplied together over nonprincipal characters, using their primitive associates. -/
def twist (L : ℝ) (S T : Finset ℕ) (q : ℕ) :=
  ∑ χ : DC q with χ ≠ 1, enlarged L S χ.primitiveCharacter * enlarged L T χ.primitiveCharacter
/-- Sum of the twists divided by the totients for positive moduli through Z. -/
def twistSum (L : ℝ) (S T : Finset ℕ) (Z : ℝ) :=
  ∑ q ∈ Icc 1 ⌊Z⌋₊, (q.totient:ℝ)⁻¹ * twist L S T q
/-- Lemma 2.3 with explicit sufficient logarithmic loss. -/
theorem lemma_2_3 (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z D : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → A-1 ≤ D → Z ≤ X/(log X)^D →
      ∀ I J : Set ℝ, admissible M I → admissible N J →
        twistSum (log X) (slice M I) (slice N J) Z ≤ C * X^2/(log X)^A := by sorry
/-- Two-term version through Z = X². -/
theorem twists_strong (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X^2 →
      ∀ I J : Set ℝ, I.OrdConnected → J.OrdConnected →
        twistSum (log X) (slice M I) (slice N J) Z ≤
          C * (X^2/(log X)^A) + 57600 * (X/log X)*⌊Z⌋₊ := by sorry
/-- Arbitrary logarithmic saving for the full discrepancy in the initial interval of moduli. -/
theorem small_moduli (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Z : ℝ, M*N = X^2 →
      X^(1/2:ℝ) ≤ M → X^(1/2:ℝ) ≤ N → Z ≤ X/(log X)^(3*A+1) →
        ∑ q ∈ Icc 1 ⌊Z⌋₊, E q M N ≤ C*X^2/(log X)^A := by sorry
end Distribution
namespace Omitted
/-- Lemma 3.1, both inequalities for the omitted moduli. -/
theorem lemma_3_1 (hq : 0 ≤ Q) (hu : 2 ≤ U)
    (hp : P = Q ^ ((1:ℝ) / 19) / 2) (hup : U ≤ P) :
    ((badDyad U P Q).card:ℝ) / (2*Q) ≤ ∑ n ∈ badDyad U P Q, invPhi n ∧
    ∑ n ∈ badDyad U P Q, invPhi n ≤ 38 * cost * log U / log Q := by sorry
/-- General bound for the reciprocal-totient mass of omitted moduli. -/
theorem mass_bad (hq : 2 ≤ Q) (hu : 2 ≤ U) (hp : U ≤ P) (hx : P ≤ 2*Q) :
    ∑ n ∈ badDyad U P Q, invPhi n ≤ cost * log U / log P := by sorry
end Omitted
namespace Sieve
/-- An absolute bound for the sum of reciprocal totients over a dyad. -/
theorem dyadic_phi (hx : 0 < X) :
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (n.totient:ℝ)⁻¹ ≤ 8 := by sorry
end Sieve
namespace PrimePairs
/-- Constant in the individual estimate with a positive sieve exponent. -/
def C (ε : ℝ) := 256/ε^2 + 260000
/-- Effective majorant for the signed error on any subset of the prime rectangle. -/
theorem subset_range (he : 0 < ε) (ha : 3*a + 20*ε ≤ 4) :
    ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, M*N = X^2 →
      X^ε ≤ 4*M → X^ε ≤ 4*N → M ≤ X^a → N ≤ X^a →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^a →
        ∀ (b : (ZMod q)ˣ) (P : Finset (ℕ × ℕ)), P ⊆ primes (4*M) ×ˢ primes (4*N) →
        |sumOn b P| ≤ C ε * X^2 / (q.totient * (log X)^2) := by sorry
/-- Lemma 3.2, upper bound at each individual modulus in the paper. -/
theorem lemma_3_2 (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N Q : ℝ, X = √(M*N) →
      X^(9/10:ℝ) ≤ M → M ≤ N → X/(log X)^D ≤ Q → Q ≤ X^(11/10:ℝ) →
      ∀ l ∈ Omitted.dyad Q, E l M N ≤ K * X^2 / (l.totient * (log X)^2) := by sorry
/-- Extension to the full range where both lengths and the modulus are at most X^a for fixed a below 4/3. -/
theorem plate_strong (ha : a < 4/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → M*N = X^2 →
      M ≤ X^a → N ≤ X^a → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^a →
      E q M N ≤ K * X^2 / (q.totient * (log X)^2) := by sorry
end PrimePairs
namespace Density
open Strip
/-- Sum of reciprocals in the finite set of primes. -/
def mass (S : Finset ℕ) := ∑ p ∈ S, (p:ℝ)⁻¹
/-- Every member of the finite set is prime. -/
def primeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
/-- Euler product of the proportions avoiding each prime. -/
def ratio (S : Finset ℕ) := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)
/-- Multiples of d in the dyad avoiding the chosen primes. -/
def survived (Q : ℝ) (d : ℕ) (S : Finset ℕ) :=
  (dyad Q).filter (fun n => d ∣ n ∧ ∀ p ∈ S, ¬p ∣ n)
/-- Size of the surviving set, as a real number. -/
def sift (Q : ℝ) (d : ℕ) (S : Finset ℕ) : ℝ := (survived Q d S).card
/-- Difference between the count and the real Euler product prediction. -/
def residual (Q : ℝ) (d : ℕ) (S : Finset ℕ) := sift Q d S - Q/d * ratio S
/-- First power beyond the order of truncation divided by its factorial. -/
def tailRate (k : ℕ) (x : ℝ) : ℝ := x^(k+1) / (k+1).factorial
/-- Limit of the reciprocal sum of the primes in a fixed power window. -/
theorem mass_limit (hr : 0 < ρ) (hg : ρ ≤ γ) :
    Tendsto (fun Q : ℝ => mass (window (Q^ρ) (Q^γ))) atTop (𝓝 (log (γ/ρ))) := by sorry
/-- Finite signed truncation estimate with explicit rounding cost. -/
theorem signed_truncation (hq : 0 < Q) (hd : 0 < d) (hs : primeSet S)
    (hu : ∀ p ∈ S, d.Coprime p) (k : ℕ) :
    (-1:ℝ)^k * residual Q d S ≤ Q/d * tailRate k (mass S) + ((S.card:ℝ)+1)^k := by sorry
/-- Bound including repeated prime factors for every even truncation order. -/
theorem finite_bad (hu : 0 < U) (hp : 1 ≤ P) (hq : 0 < Q) (hk : Even k) :
    ((badDyad U P Q).card:ℝ) ≤
    Q * (exp (-mass (window U P)) + tailRate k (mass (window U P))) +
      (2*P)^k + (Q * mass (window U P) / U + P) := by sorry
end Density
/-! ## Moving origins, repeated labels and prescribed sums -/
namespace Moving
variable {C S : ℝ} {D : ℕ}
/-- All integer subintervals of [−CS,CS], including the empty interval. -/
def intervals (C S : ℝ) :=
  (Icc ⌈-(C*S)⌉ ⌊C*S⌋).powerset.filter fun J : Finset ℤ ↦ Set.OrdConnected (J : Set ℤ)
/-- Upper bound for the length of these intervals. -/
def length (C S : ℝ) := ⌊2*C*S⌋₊+1
section
variable [NeZero D]
/-- Reciprocal additive phase, extended by zero off the units. -/
def g (b y : ZMod D) := if IsUnit y then ZMod.stdAddChar (b*y⁻¹) else 0
/-- Sum of the phase on n successive residues beginning at y. -/
def partialSum (n : ℕ) (b y : ZMod D) := ∑ x ∈ range n, g b (y+x)
/-- Largest absolute prefix sum through length n at a fixed origin. -/
def pref (n : ℕ) (b y : ZMod D) := (Iic n).sup' nonempty_Iic fun k ↦ ‖partialSum k b y‖
/-- Maximum over all origins. -/
def largest (L : ℕ) (x : ZMod D) := univ.sup' univ_nonempty fun y ↦ pref L x y
/-- Maximum over origins and intervals from the paper, divided by S. -/
def peak (C S : ℝ) (x : ZMod D) :=
  (univ ×ˢ intervals C S).sup' (univ_nonempty.product (show (intervals C S).Nonempty from
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by rw [coe_empty]; exact Set.ordConnected_empty⟩⟩))
    (fun p : ZMod D × Finset ℤ ↦ ‖∑ k ∈ p.2, g x (p.1+k)‖) / S
end
/-- Maximum over origins and all prefixes of length at most floor(2CS)+1, divided by S. -/
def normalized (C S : ℝ) [NeZero D] (x : ZMod D) := largest (length C S) x / S
/-- Numerical constant from complete sixth moments. -/
def sixthConstant : ℝ := 4*16^6*(25+27*32)
/-- Constant in the strengthened short sum estimate. -/
def cost (C : ℝ) := 2^6*8*2*sixthConstant*(2*C+3)^5
section
variable [NeZero D]
/-- The prefix maximum also controls the intervals in the paper. -/
theorem peak_le (hS : 0 < S) (C : ℝ) (x : ZMod D) :
    peak C S x ≤ normalized C S x := by sorry
end
/-- Lemma 4.1 on the units for a product of two distinct primes. -/
theorem lemma_4_1 (hc : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ (p r : ℕ) [Fact p.Prime] [Fact r.Prime],
      p ≠ r → R < p → (p:ℝ) ≤ 2*R → R < r → (r:ℝ) ≤ 2*R →
      ∀ S : ℝ, R^(32/33:ℝ) ≤ S → S ≤ R →
        (∑ x : ZMod (p*r) with IsUnit x, peak C S x ^ 6) ≤
          K*(p*r:ℕ)*R^(2/3+ε)/S^2 := by sorry
/-- Extended range from R^(2/3), all residues, arbitrary origins and one logarithmic factor. -/
theorem six_strong (hc : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ (p r : ℕ) [Fact p.Prime] [Fact r.Prime],
      p ≠ r → R < p → (p:ℝ) ≤ 2*R → R < r → (r:ℝ) ≤ 2*R →
      ∀ S : ℝ, R^(2/3:ℝ) ≤ S → S ≤ R →
        (∑ x : ZMod (p*r), normalized C S x ^ 6) ≤
          cost C*(p*r:ℕ)*R^(2/3:ℝ)*(1+log R)/S^2 := by sorry
end Moving
namespace Repeats
open Frequencies Residues.Repeats
variable {C : ℝ} {D : Data q}
/-- Common control of both supports and the two real coefficient cutoffs. -/
structure Bounded (D : Data q) (C R : ℝ) : Prop where
  scale : 1 ≤ R
  base : 1 ≤ C
  labels : Labels D.primes R q
  column : Width D.N (C*q*R)
  middle : Width D.M (C*q*R)
  chi : ∀ n ∈ D.N, |D.chi n| ≤ C
  psi : ∀ m ∈ D.M, |D.psi m| ≤ C
/-- Positions along a closed walk of length eight. -/
abbrev Pos := Fin 8
section
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
/-- Product of eight entries on a cyclic list of vertices. -/
def cycle (M : Pos → Matrix I I ℝ) (v : Pos → I) :=
  ∏ i : Pos, M i (v i) (v (i+1))
/-- The cycle weight when all eight matrices coincide. -/
def weight (B : Matrix I I ℝ) (v : Pos → I) := cycle (fun _ ↦ B) v
/-- Sum of the weights with pairwise distinct labels. -/
def distinct (τ : I → L) (B : Matrix I I ℝ) :=
  ∑ v : Pos → I, if Function.Injective (τ ∘ v) then weight B v else 0
end
/-- Sum of eighth traces after deleting equal-label blocks, divided by q. -/
def traceMean [NeZero q] (D : Data q) (R : ℝ) :=
  (∑ w : (ZMod q)ˣ, ((D.deleted w R)^8).trace)/(q:ℝ)
/-- Contribution of walks with distinct prime labels, with the same denominator. -/
def distinctMean [NeZero q] (D : Data q) (R : ℝ) :=
  (∑ w : (ZMod q)ˣ, distinct (D.label w) (D.deleted w R))/(q:ℝ)
/-- Bound for the absolute block sums in terms of C. -/
def blockCost (C : ℝ) := 81*C^6
/-- Constant in the error from repeated labels. -/
def errorC (K : ℝ) := 4096*K^17 + 8192*K^15
/-- Lemma 5.1 for finite integer supports of bounded diameter and real cutoffs. -/
theorem lemma_5_1 [NeZero q] (h : Bounded D C R) (hR : (16*(blockCost C)^4)^2 ≤ R) :
    traceMean D R ≤ 2 * |distinctMean D R| + errorC (blockCost C)/√R := by sorry
end Repeats
namespace Frequencies
variable {ν ξ : ℝ} {b : ↥S → ZMod q}
variable {C : (Fin n → ↥S) → Fin m → ZMod q}
/-- Integer coefficients of absolute value at most H. -/
def interval (H : ℝ) := Icc (-⌊H⌋₊:ℤ) (⌊H⌋₊:ℤ)
/-- Vectors of coefficients yielding a given weighted sum y. -/
def fiber (H : ℝ) (c : Fin d → ZMod q) (y : ZMod q) :=
  (Fintype.piFinset (fun _ : Fin d ↦ interval H)).filter
    (fun z ↦ ∑ i, (z i : ZMod q) * c i = y)
/-- Largest size of a fiber over the residue ring. -/
def peak [NeZero q] (H : ℝ) (c : Fin d → ZMod q) :=
  univ.sup (fun y ↦ (fiber H c y).card)
/-- Explicit lower threshold for the prime scale depending only on the dimension. -/
def threshold (m : ℕ) : ℝ := 2 * m.factorial * (4:ℝ)^m
/-- Length, size and modulus assumptions for the minor argument. -/
structure Scale (R H : ℝ) (m q : ℕ) : Prop where
  large : threshold m < R
  low : R ≤ H
  high : H ≤ R^2
  modulus : (R*H)^m ≤ q
/-- The unit at each index depends only on later labels. -/
structure Future (C : (Fin n → ↥S) → Fin m → ZMod q) : Prop where
  unit : ∀ t i, IsUnit (C t i)
  later : ∀ t t' i, (∀ j : Fin n, i.val < j.val → t j = t' j) → C t i = C t' i
/-- The prescribed units divided by the current prime label modulo q. -/
def weights (hm : m ≤ n) (C : (Fin n → ↥S) → Fin m → ZMod q)
    (t : Fin n → ↥S) (i : Fin m) :=
  C t i * ((t (Fin.castLE hm i)).val:ZMod q)⁻¹
/-- Inverse product of the current prime, the second following prime and the residue of the next prime. -/
def path (hm : m+2 ≤ n) (b : ↥S → ZMod q) (t : Fin n → ↥S) (i : Fin m) :=
  ((b (t ⟨i.val+1,Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1)
    ((Nat.le_succ (m+1)).trans hm)⟩)) *
    (t ⟨i.val,Nat.lt_of_lt_of_le i.isLt ((Nat.le_add_right m 2).trans hm)⟩).val)⁻¹ *
    ((t ⟨i.val+2,Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 2) hm⟩).val:ZMod q)⁻¹
/-- Lemma 7.1 with the divisor of the original modulus and no subpower factor. -/
theorem lemma_7_1 {q' : ℕ} [NeZero q'] (hd : q' ∣ q)
    (hR : threshold 6 < R) (hm : m ≤ 6) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hu : ν+ξ ≤ 1)
    (hh : H = R^(1+ν+ξ)) (hq : R^((2+ν+2*ξ)*(m:ℝ)) ≤ q')
    (hl : Labels S R q) (hb : ∀ t, IsUnit (b t)) (T : Finset (Fin 8 → ↥S)) :
    (∑ t ∈ T, (peak H (path (Nat.add_le_add_right hm 2 : m+2 ≤ 8)
      ((ZMod.castHom hd (ZMod q')) ∘ b) t):ℝ))
      / R^8 ≤ 2^(8-m) * (6+9*(m:ℝ))^m * (H/R)^m := by sorry
/-- Arbitrary dimension and the modulus condition (RH)^m ≤ q. -/
theorem path_strong [NeZero q] (hm : m+2 ≤ n)
    (hs : Scale R H m q) (hl : Labels S R q) (hb : ∀ t, IsUnit (b t))
    (T : Finset (Fin n → ↥S)) :
    (∑ t ∈ T, (peak H (path hm b t):ℝ)) / R^n ≤
      2^(n-m) * (6+9*(m:ℝ))^m * (H/R)^m := by sorry
/-- Bound with arbitrary later-label dependence in the units. -/
theorem normalized [NeZero q] (hs : Scale R H m q) (hl : Labels S R q)
    (hc : Future C) (hm : m ≤ n) (T : Finset (Fin n → ↥S)) :
    (∑ t ∈ T, (peak H (weights hm C t):ℝ)) / R^n ≤
      2^(n-m) * (6+9*(m:ℝ))^m * (H/R)^m := by sorry
end Frequencies
end TwoPrimes
end
end
