# Mathematical and implementation changes

[Independent comparison](statements.md) · [Overview](../README.md)

## Source and scope

All eleven numbered results are proved in Lean 4.37.1. The proof of Theorem 1.1 gives strict proportions above 99.13% and 40.09% at the two published shortenings.

The proof gives the same exceptional set for all reduced classes and product cutoffs. The result permits all prime moduli to be exceptional. The pair is ordered. The two positive-proportion constants are strict.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/recherche/residues/Residues.lean) are now compiled as an exposed module under Lean 4.37.1. All 25 declarations were checked individually for axioms. The verification commands have been separated from the library. This port preserves the proofs and hypotheses of those 25 declarations.

The new proof library establishes the claims of the first edition and the following extensions. No revised manuscript is hosted here.

## Section 4 · completion and the maximum over intervals

The complete moment estimate in `Moving.complete_six` is at most `25 D n⁶ + 27 D² n³` for `D = p r` with distinct primes greater than three and `n ≤ min(p,r)`. For each first triple, the exceptional set is enlarged to the at most `3³` triples built from its entries, allowing any multiplicities. Every other triple has a shift missing on the first side. Its multiplicity is between one and three and hence survives at both primes. This avoids classifying the permutations. The paper's smaller diagonal constant of six applies to the actual equal multisets.

The maximum of the prefix sums can be taken without any logarithmic factor in the complete moment. Split a length `n` into a left half of length `m = ceil(n/2)` and a right half of length `k = floor(n/2)`. A prefix reaching the second half contributes the full first half and a translated prefix of the second. Use `(a+b)⁶ ≤ 16⁶ a⁶ + 2 b⁶` for nonnegative `a,b`, and sum over all origins. The two recursive terms cost at most `m³ + 2 k³ ≤ 3 n³ / 4` for `n ≥ 2`. This yields an absolute constant in `Moving.maximal_six`. An interval is a difference of two prefixes.

## Section 4 · an individual bound for each multiplier

For any finite family of maps `ψ(x,i)` denote by `ρ(z)` the total number of preimages of `z`. Suppose `Σ_i ρ(ψ(x,i)) ≤ K` for each `x`. Then for nonnegative `F`,

    Σ_x (Σ_i F(ψ(x,i)))⁶ ≤ (#I)⁴ K Σ_z F(z)⁶.

First bound the cube of the sum by `(#I)²` times the sum of cubes. Apply weighted Cauchy–Schwarz to the sum of cubes with factors `√ρ` and `F³/√ρ`. On summation each occupied cell contributes its sixth power exactly once. This directly controls a sixth moment and avoids a decomposition into levels of the multiplier.

For the product shift, take `u ∈ [U,2U)`, `0 ≤ k < M` and arbitrary origins `A(x)`. If all `u` are units, `1 ≤ U ≤ M` and `4MU < D`, every row has `K ≤ 8 M U (1 + log(2U))`. Only the shifts are inverted. The multiplier can be any residue, including zero.

## Section 4 · moving the origin

Let `p,r` be distinct primes in `(R,2R]` and `D = p r`. For each multiplier let the integer interval have at most `floor(2 C S) + 1` places. The maximum over origins absorbs arbitrary translations. For `R^(2/3) ≤ S ≤ R` and `R` sufficiently large in terms of `C ≥ 1`, `Moving.six_strong` bounds the sum of the sixth powers of these maxima divided by `S⁶` over **all** residues modulo `D` by

    cost(C) D R^(2/3) (1 + log R) / S².

In the paper the sum is over units and the lower endpoint is `R^(32/33)`. Only one logarithm remains, from the elementary sum of gcds. No change to the range of the main distribution theorem follows here.

The shift uses `W = floor(R^(2/3))`, `U = floor(S/W)`, `U ≤ u < 2U` and `0 ≤ v < W`. Translating the common index by `2 U W` makes all the indices nonnegative. For each fixed `u,k` the precise restriction on `v` is an interval. `Moving.Scales` records the no-wrap and invertibility conditions. `Moving.intervals` uses all order-convex subsets of the integral points in the symmetric real window, including the empty set. `Moving.peak` takes the two maxima in the paper. `Moving.lemma_4_1` restores its unit sum, original range and arbitrary positive exponent loss.

## Lemma 3.1 · uniformity in U

In the v1 proof the discarded multiples of squares of primes greater than U are charged O(1/U). For fixed U this error does not imply the claimed O(log U / log Q) estimate. The statement survives. The proof here keeps the square factors throughout, and works even when U = P.

For all 2 ≤ U ≤ P ≤ 2Q and Q ≥ 2 the exceptional mass is at most an absolute constant times log U / log P. First bound its cumulative analogue through 2Q by a finite product over prime powers. Only the exponent 1 is forbidden at primes in (U,P]. All higher exponents together change the product by a bounded factor. A comparison of the products up to U, P and 2Q gives the necessary ratio of logarithms. The Mertens upper bound follows by cutting the squarefree product at the fourth power of the prime cutoff and estimating the logarithmic mean.

To recover the dyadic bound, weight by log n and remove one whole prime power at a time. The complementary factor stays exceptional and the totient splits exactly. The sum of log m / φ(m) over all prime powers m in each dyad is bounded by Chebyshev's estimates, including the contribution of composite powers. Division by log Q finishes the proof. In particular P = Q^(1/A)/2 gives a bound linear in A for every real A ≥ 1, covering both A = 19 and A = 55. The published numerical proportion estimates still require a separate argument.

## Lemma 7.1 · multiplicity with an absolute constant

The full prescribed-sum estimate holds without the subpower loss. For each fixed m ≤ 6, R > 2·6!·4⁶, R ≤ H ≤ R² and q′ ≥ (RH)^m suffice. After division by R⁸ the bound is 2^(8−m) (6+9m)^m (H/R)^m. In particular no second copy of ξ is required in the exponent of the modulus. The proof permits any subfamily of lists, including repeated labels. The more general triangular count works in every fixed dimension, with each unit factor allowed to depend on all preceding choices.

The integer rows are the coefficient vectors multiplied by their own new prime denominator. Choose a maximal nonzero minor E, including the empty minor. Augment by the new row and the numerator column. Expansion down this column gives zero modulo q′ by maximality, even if E is a nonunit. The size estimate saves a factor R because the numerator column is short. The determinant therefore vanishes over the integers. Expansion along the new row forces the prime to divide the new numerator times E. At stage d+1, the bound |E| ≤ R^(3(d+1)) permits at most 3(d+1) exceptional primes greater than R. For all other primes the possible numerators occupy one residue class for each target. This saves the divisor-count loss in this lemma. The other steps in the article's argument are separate.

## The auxiliary modulus in §7

Choose the smallest divisor k of q at least R^a, for any positive integer a. If k is composite, both parts of a proper factorisation are smaller divisors of q, so k ≤ R^(2a). Otherwise k has two divisors. This avoids an ordered traversal of the prime factors. A single set of size O(R^ε) now works for every δ dividing q, including arbitrarily large q. The divisor estimate comes from the pinned PrimeVariance library.

## Repeated cycles in §5 · sums of squares

For real symmetric block matrices with zero diagonal blocks, at most KR labels, at most KR coordinates per label and absolute row sums at most K/R into each block, the trace at any one fibre is bounded above by twice the signed contribution of the distinct-label cycles plus (4096 K^17 + 8192 K^15)/√R when R ≥ (16 K⁴)². This gives the required order with an explicit constant and allows the absolute value to be taken only after averaging the signed terms. The absolute row assumption is useful for the arithmetic matrix and is stronger in general than an operator norm bound on the blocks.

The argument counts two different pair equalities by recovering two omitted coordinates of the label list. A single coincidence is kept signed, then expressed as a sum of traces of diagonal compressions. The longer segment has length four, five or six. Two applications of the nonnegativity of a sum of squares give a²(T₄ + T₆) ≤ a³ T₂ + T₈ for 0 ≤ a ≤ 1 and Tⱼ = tr(Bʲ). Taking a = 16 K⁴/√R absorbs the term in T₈. No spectral decomposition is needed.

## Lemma 5.1 · arithmetic specialisation

The two cutoffs can be arbitrary real weights of size at most C, supported on finite sets of diameter at most CqR for any fixed C ≥ 1. This includes the paper's weights, for which S ≤ R. In one progression modulo q the whole set has at most 3CR representatives and one matching residue modulo a label prime has at most 3C. The absolute row mass of the centred kernel is at most 9C, so K = 81 C⁶ suffices simultaneously for all the matrix bounds. The arithmetic result uses the actual crossed coefficients, the deleted diagonal, the trace divided by q and the signed sum over all lists with eight distinct labels. The smoothness used later for the transforms is separate.

## Section 5 · exact reduction to eight distinct labels

The crossing works directly in ℤ/qℤ, including nonunits and the one-element ring. The squared norm is expanded before summing over the common parameter. A real and imaginary decomposition and two finite Cauchy inequalities give the trace power bound for the quadratic forms. This proves the reduction (CS)–(need) without estimating individual signed cycles by their absolute values. In `Repeats.reduction` the parameter Y denotes the desired final dimensionless loss. It suffices that Y² ≥ 1/R and that Y¹⁶ dominate 2|𝒟| plus the explicit repeated-cycle error. The multiplier is then a constant times qSR. Proving the required estimate for 𝒟 is a separate task.

## Finite smoothing for §6

For sequences on the integers, take a cutoff whose square is an interval indicator convolved k times with a uniform discrete interval of length L = ⌈qS⌉. It equals one throughout any chosen translate of the original interval, even at both endpoints. Its transform is the product of the transform of the expanded interval and the kth power of a geometric average. The sum of the tails is independent of the size of the cofactor q after normalization. Two powers of the geometric average pay for summation over all discarded frequencies. This finite replacement is designed for the proof of Theorem 2.1 and does not assert equality with the smooth weights in v1. The proof uses the chord estimate in the pinned KloostermanNumerators library.

## §6. Uniform discrete Poisson approximation

The finite identity on a progression uses the Chinese remainder theorem on qd and
a complete orthogonality sum. It includes every lift of every residue in the
window. The convention for the local transform has positive sign, so it is
evaluated at h/q, corresponding to the paper’s negative argument. Normalising
by S, the error after truncation at H is at most
`128(k+7)4^k R^(-60) B/d` when the complete transform is bounded by B and
d ≤ 4R². It suffices to take kξ ≥ 64 with k+2 averaging operations.
The constant is uniform in q, both translations and the sampled class.
The two spare averages give a summable inverse square, avoiding a factor
depending on the number of frequencies qd.

## §6. The local transform and the crossed edge

The two centred kernels are transformed separately. A zero local frequency
kills a whole leg, so the subsequent sum can safely run over the entire
frequency box with those terms set to zero. On the surviving legs the
correction is bounded by 1/(p−1). The edge is either identically zero or
within 6/R of one reciprocal phase, with the multiplier given by CRT.
At every complete frequency, including zero, its transform has norm at
most 16√(pr). The proof uses the pinned Kloosterman estimate and a direct
comparison of the corrected and ordinary transforms. The map from the
two neighbouring frequencies to the shifted multiplier has exactly the
fibres given by equality of the two crossed residues, even for inactive
frequencies.

## §§6 and 8. Transfer to two unrestricted neighbouring frequencies

A second application of finite Parseval, this time to the original window,
removes a possible loss of R^ξ in the mean square. This uses injectivity of
the support modulo qd as soon as R exceeds the fixed window width.
The remaining maximum is controlled by averaging over literal translates
of a progression, so there is no partial summation loss. Both the exact
and the truncated factors satisfy the mean square bound at scale 1/S.
Combining these bounds with the strengthened sixth moment gives a total
eighth moment over both free frequencies and all units bounded by
`C(k) q H² R^(2/3) (1+log R)/S³`. There is no restriction on the two
frequencies other than their size. The subsequent steps reassemble the
eight edges and count the six constrained frequencies.

## §6. The complete path identity with errors

The expansion starts from the actual real entries of the crossed matrix.
An equivalence of finite types separates the eight prime labels from the
column choices. A cyclic change of index groups the two tests of each
column. It is reversed after the first finite transform. The resulting
edge functions use the neighbours in crossed order. The coefficient on
each path has norm at most `peakCost(k)^8 / V^16`. The errors in the first
and second expansions are at most `firstCost(k)/R^51` and
`secondCost(k)/R^52` per list and unit. Even after summing and averaging
with the original normalisation, the combined error is Oₖ(R⁻⁴³).
Both expansions are finite. They give a direct path to §8 without any
interchange of infinite sums.

## §8. One positive cover, without dyadic conductor ranges (initial proof at d167a1a)

Write D for the small set of working divisors from §7. Treat the first
frequency as exceptional if it vanishes modulo some d in D with d ≥ R¹⁵.
This exceptional set can be larger than the one in the paper. Its defining
test only depends on the first frequency, which preserves the eight factors
for the moment argument. Off the exceptional set, each second frequency
admits a divisor d in D annihilating both linear forms, and the actual
common conductor δ satisfies δ ≥ max(R³,R¹⁸/d). Monotonicity of
δ^(ε−1/2) therefore controls the Weil–Estermann loss with a factor
Oε(R^(18ε)), independently of q. This removes both the separate range
δ > R⁴⁰ and the dyadic grouping. The cover may overcount, with every term
nonnegative.

## §8. The budget as one squared inequality (initial proof at d167a1a)

The two free neighbours are separated by an explicit permutation on
eight positions. After projection onto the other positions, the exact
linear coefficients coincide with those of the path in §7. The rotation
is performed before the maximum multiplicity is averaged over the lists.
For the other conductor range choose the largest m ≤ 6 such that
(RH)^m ≤ d. Writing D = max(R³,R¹⁸/d), the whole exponent calculation
reduces to `D min(R,d)² R^(2m) ≥ R^17`. For d ≤ R or m = 6 this follows
directly. In the remaining case d < (RH)^(m+1) ≤ R^(2m+3).
The proof uses integer powers and no logarithms or endpoint slack.
The result is a bound for the actual distinct trace in terms of two
explicit expressions, before the final choice of the smoothing degree.

## Theorem 2.1. Complete local estimate

The exact saving `(V^33/R)^(1/48) R^η` follows for each η > 0.
The single constant is chosen before the scale, the modulus, the two
translations, all unit labels and both complex sequences. Any subset
of the eligible prime labels may be used. The supports may be any
finite subsets of the prescribed diameters, with coefficients bounded
only where used. Empty supports and small values of R are included.
The two threshold arguments, the absorption of the logarithm and the
passage through the sixteenth root are part of the proof.
No prime-distribution hypothesis is used in this theorem.

## Theorem 2.1. A smaller cofactor at the same saving

Replace R¹⁸ by T = R^(50/3) V^16 throughout the construction of the
working divisors. This is at most R^(566/33) on the entire admissible
range. For V = 1 it suffices to take q ≥ R^(50/3). All translations
remain arbitrary. There is no upper bound on q.

Move the exceptional cutoff from R¹⁵ to R¹³. This still dominates
(RH)^6 with H = R^(1+ξ) V and 0 < ξ ≤ 1/1000. Elsewhere the lower
bound for the conductor becomes D = max(R³,T/d). Keep the exact cost
of the shortening in the square inequality

    D min(R,d)² R^(2m) (R^ξ)^6 ≥ R^(50/3) V^10.

Here m is the largest integer at most 6 with (RH)^m ≤ d. For d ≤ R
use Dd ≥ T. For d ≥ R and m = 6 the left hand side is at least R^17,
which suffices because V^10 ≤ R^(10/33). For d ≥ R and m < 6,
maximality gives d ≤ R^(2m+2) (R^ξ)^6 V^6. The loss of V^6 cancels
exactly against the difference between the two powers of V.
The extra powers of R^ξ are absorbed before taking the sixteenth root.

This concerns the local estimate. No new density exponent or priority
claim is made. The comparisons in §2 of the paper use different
restrictions on the supports and on q. In particular 50/3 is still
larger than 16.54 in the cited bounded-cofactor result.

## §3. Exact sieve weights and a finite lower bound

The weights for Lemma 3.2 are the specified Selberg weights on the
squarefree integers d ≤ Z prime to the modulus q. Inversion and the
bilinear diagonalization of the least common multiple kernel hold on
every finite divisor-closed set of positive integers. Specializing gives
λ₁ = 1, |λd| ≤ d/φ(d) and the equality in (sweights).

The lower bound `2 G ≥ (φ(q)/q) log Z` holds for every q ≥ 1 and
Z ≥ 1. Removing the multiples of a prime p from a divisor-closed set
loses at most 1/p of its harmonic mass, by division by p. Starting from
the initial segment, remove the primes dividing q, then write each
remaining integer as e²d with d squarefree. The sum of 1/e² is at most 2
by telescoping and 1/d ≤ 1/φ(d). This dispenses with a further cutoff on
the primes and with an estimate of their mean logarithm.

The total absolute weight is at most 4Z. Indeed the squarefree divisor
expansion of d/φ(d) reduces the mean to the sum of 1/(n φ(n)), at most
the double sum of 1/(ab)². This also gives an absolute bound of 8 for
the sum of 1/φ over any dyadic interval of positive moduli.

## §3. Completing an unrestricted rectangle

For any positive modulus q, any unit a and any nonnegative integer
lengths U,V, the count of positive m ≤ U, n ≤ V with mn ≡ a modulo q
differs from φ(q)UV/q² by at most

    12 τ(q)² (1 + log q)² √q (1 + (U+V)/q).

For real endpoints, add (U+V)/q. In either version U and V in the
error may be replaced by upper bounds. The nonzero interval
coefficients do not depend on the number of complete periods.
At every pair of frequencies away from the origin, choose one
nonzero coordinate and use the gcd loss in that coordinate alone.
Exchanging the coordinates amounts to inverting and rescaling a
unit. This also covers both axes. It replaces the multiplicative
length loss in the displayed estimate of §3 by an additive one.
The arithmetic input is the full composite-modulus Weil–Estermann
bound from the pinned KloostermanNumerators library.

## §3. Effective majorization before taking limits

For side lengths X,Y and 1 < Z ≤ min(X,Y), the full count of ordered
prime pairs in every reduced class modulo q is at most

    4 X Y / (φ(q) log² Z) + 260 Z⁴ A(q,X,Y),

where A is the preceding completion error including the rounding term.
After applying one square weight in each variable, the main terms use
the exact mean twice and the errors cost at most (4Z)⁴ A. To account
for primes at most Z, apply the same completion estimate to two
unweighted strips. This does not require Z to be a function of q.
The absolute discrepancy on any subset of the prime rectangle is at
most the larger of this bound and π(X)π(Y)/φ(q). In particular all
endpoint conventions and the cutoff on the product are covered together.

## Lemma 3.2. An extended range for the individual upper bound

Fix a < 4/3. Let M,N be nonnegative with MN = X² and suppose
max(M,N,q) ≤ X^a, q ≥ 1. For all sufficiently large X, uniformly
in these parameters, the absolute discrepancy of any subset of the
ordered prime rectangle is at most

    (256/ε² + 260000) X² / (φ(q) log² X),

where ε > 0 can be any fixed number with 3a + 20ε ≤ 4. Indeed take
Z = X^ε. Both sides are large enough since X^(2−a) ≤ min(M,N).
After multiplying the error by φ(q), the additive length term in
completion gives a bound in terms of √q (q+4M+4N). Bounding τ(q),
log X and half of log q by Z, the error including log² X costs at
most 260000 Z^10 X^(3a/2). Chebyshev's upper bound suffices for the
subtracted term.

This proves the published bound without any lower bound on the modulus,
with both the constant and the threshold independent of D. The estimate
bounds absolute errors on the scale of the expected count. It does not
give an asymptotic formula on this enlarged range.

## Lemma 2.3. Small conductors

The proof of Siegel–Walfisz in the pinned Windows dependency suffices, without any zero-free hypothesis. We remove proper prime powers with an elementary count, then remove the logarithmic weights by a finite Abel identity. Splitting at a common threshold `X^(1/4)` works for both prime variables whenever each side is at least `X^(1/2)`. Differencing selects the actual primes in any order-connected set, so this estimate is uniform even at included endpoints or in very short intervals. The constants at this step need not be effective.

## Lemma 2.3. A bound with an explicit dependence on the level

Write L = log X. If MN = X² and both sides are at least √X, for each fixed A > 0 and uniformly for Z ≤ X², the entire left side of (ls) is at most

    C(A) X²/L^A + 57600 (X/L) floor₊(Z).

Thus the exponent C₁ = A − 1 suffices in the lemma. For instance A = 1 allows Z = X. The coefficient 57600 is explicit. The first constant and the threshold inherit the possible ineffectivity of Siegel–Walfisz.

* Retain the conductor weight d/φ(d) in the Gauss sum argument of PrimeVariance. The cardinality of each prime interval is O(M/L), even on this enlarged range of side lengths. The mean square for the norm plus L is at most 7200 (M/L)(M+n²) through conductor n.
* Apply Cauchy before removing the weight. The resulting prefix is bounded by 7200 (X/L) times X + (√M+√N)n + n². Compare prefixes against an atom X at 1 and the sequence √M+√N+2d. The decreasing test 1/max(L^A,d) gives a term linear in n with no extra logarithm. Cover d ≤ L^A separately by the previous estimate with exponent A+1.
* Sum over the complementary factor m = q/d using φ(md) ≥ φ(m)φ(d). Only the constant part of the affine bound pays the harmonic loss. The linear part uses the convergent sum of 1/(mφ(m)), bounded by 4. This proof concerns (ls) before maximizing over intervals. No sharpness is asserted.

## Proposition 2.2. A discrete boundary argument

The grid needs no regularity assumption at the endpoints. Partition the positive integer axes at multiples of ⌈4M/k⌉ and ⌈4N/k⌉. Along each grid diagonal only the first and last occupied cells can be cut. In fact every point in an intermediate tile lies coordinatewise between two points of the region. This puts both coordinates in the required intervals and the upper point certifies the product cutoff. There are at most 4k boundary cells in all. Positivity on a subset and its complement bounds each extra cost by the full cell cardinality divided by φ(q).

For 1 ≤ k ≤ min(M,N), a fixed-rectangle bound R on the sum of absolute errors, valid for every choice of classes depending on the modulus, therefore yields

    ∑ E_q(M,N) ≤ k² R + (100 MN/k) ∑ 1/φ(q).

On a dyadic interval k = floor(L^A) suffices for precision A, given fixed-rectangle precision 3A. For an initial interval use floor(L^(A+1)) and 3A+2. The maximum over all cuts is realized, since the finite set of pairs has only finitely many subsets.

## Equation (small). All product cuts and all initial moduli

Combining the last two estimates gives the initial-range conclusion with D = 3A+1 for any A > 0. Both sides need only exceed or equal √X. This time the class, the endpoints and the product cutoff can all vary with the modulus. The result uses exact cancellation of the principal character. Changing level and removing one prime costs at most 1 + ω(q) on either side, also when the removed prime divides the modulus.

## Proposition 2.2. Recovery for one block

The exact split by the Chinese remainder theorem takes place before any absolute values. The proof uses the actual signed kernel of Theorem 2.1 on prime indicators, extended by zero. A single partition at spacing Q/V works for every label t in (R,2R] and uses at most 5MV/Q pieces on the first side. This yields the published recovery estimate with the weaker cofactor restriction

    R · R^(50/3) · V^16 ≤ Q/2.

No compatibility between classes chosen at different moduli is needed. The second piece is bounded by 100 times the left side of (ls) at level 2Q/R.

## Proposition 2.2. A larger eligible range and an explicit logarithmic threshold

For every A, ε > 0 any C > 144 A works in U = V^(33+ε) (log X)^C. Both sides can be as short as √X, subject to MN = X². The fixed-power endpoint P = Q^γ/2 is allowed for every 0 < γ ≤ 33/599, including γ = 1/19. More generally the sufficient condition when U < P is

    P · P^(50/3) · V^16 ≤ Q/2.

Here Q can be any positive real and V any real at least one with Q/V ≤ min(M,N). The conclusion can be empty, particularly far outside the original range.

To see the logarithmic exponent, let B = 3A. Choose θ below 1/48 with (33+ε)θ ≥ 33/48 and Cθ ≥ B. Apply the local theorem with η = 1/48−θ. On R = 2^i U its saving is bounded by 2^(−iθ) (log X)^(−B). Summing this geometric progression avoids an extra logarithm. The cofactor term uses (ls) at precision B+1 on at most 3 log X blocks. The power 33/599 comes from adding one to the uniform cofactor exponent 566/33 and taking the reciprocal.

## Theorem 1.2. Both estimates up to any fixed exponent below 4/3

Fix 1 ≤ a < 4/3. With MN = X² the bounds in (all) and (one) hold with their stated right sides throughout

    X^(2−a) ≤ M ≤ N,     0 ≤ B ≤ (a−1)log X,     0 < Q ≤ X^a.

Constants and thresholds may depend on a. The exponent 4/3 is excluded. In (one) the lower restriction on Q can be dropped, so the estimate at a = 11/10 is uniform even in D.

Use the individual upper bound with an intermediate exponent between a and 4/3 to cover the full dyadic interval. Above √X the omitted set costs O((log V + log log X)/log X) in reciprocal totient mass, including when U ≥ P. On the good set precision 3 suffices. Below √X the whole dyadic interval is covered by (small) at the same precision. Finally start summing at X/(log X)^10 and count the last truncated interval only once.

## Corollary 1.3. A wider strip and a higher level

The extension of Theorem 1.2 allows both W and B up to (a−1) log X for any fixed 1 < a < 4/3. Both original right sides are retained. The proof gives the explicit size bounds

    X² W / (256 log² X) ≤ #S(X,W) ≤ 432 X² W / log² X

for all sufficiently large X. For the lower bound take floor(W) full half-open intervals with ratio two. For the upper bound and the error use at most 3W such intervals, with the final interval truncated. No asymptotic formula for a sum over a very short prime interval is needed. The map (p,r) ↦ pr is injective throughout the strip by p ≤ X < r. Clamping the moving endpoint to [X²,2X²] makes the difference of the two product cuts exact also when y ≤ X².

## Theorem 1.1. Order of the exceptional set

For 1 ≤ V ≤ √Q the good moduli that miss the simultaneous error tolerance number at most O_A(Q/(log Q)^3). The proof applies Proposition 2.2 at precision A+3 and compares the two logarithms directly. The omitted moduli give the stated exceptional set. Its order bound extends to all V ≥ 1 by the elementary count of the whole dyadic interval once V exceeds √Q. In that last range it need not give a positive proportion.

## §3 — An explicit finite sieve for the percentages

An upper bound at every even order `k` follows by inserting a prime into
the sifted count of multiples of `d`. The signed difference from the Euler
product satisfies an exact recursion. Its upper bound has two terms,
`(Q/d) m^(k+1)/(k+1)!` and `(1+π)^k`, with `m` the reciprocal mass
and `π` the number of primes in the window. The first is controlled by
the first-order increment of a power and the second by floor rounding.
There is no need to estimate repetitions in symmetric sums.
The extra cost of allowing squares in the interval `(U,P]` is at most
`Q m/U + P`. Partial summation of the prime number theorem supplies the
limit of `m` on a fixed power window.

## Theorem 1.1. Percentages for power shortenings

For `V = Q^δ` and `0 < δ < 1/599`, every fixed proportion strictly below

    1 − 599δ − log(1/(599δ))^19 / 19!

is attained for all sufficiently large Q. The limit follows by approaching
the exponents `33δ` and `33/599` from inside the window. At the latter
endpoint the rounding exponent is still below one, since `594 < 599`.
The count uses the actual number of integers in `(Q,2Q]`.
At `δ=1/70000` and `δ=1/1000` this proves, respectively, more than
99.13% and 40.09% with the error tolerance of the paper. Rational
upper bounds 24/5 and 1 on the two logarithms suffice.

## Abstract. Relative errors and unequal primes

There is a proof independent of any estimate for the number of roots of
a quadratic congruence. Partition both axes into k intervals. Every equal
pair belongs to one of the k diagonal tiles. After multiplication by φ(q)
the total cost of deleting them is at most
`25X²/k + k φ(q) E_q(X,X)`. This works even for a composite modulus, and
also for two independently chosen intervals. Passing from the coprime
prime counts to the ordinary ones costs at most `8X ω(q)` in this
normalization. A larger logarithmic precision in Theorem 1.1 absorbs
both errors.

For both power shortenings there is also a relative asymptotic with
the indicated proportions of moduli. Two distinct primes can be chosen
in the upper half of the interval ending at `q^(1−δ)`. For each fixed
logarithmic shortening the relative estimates hold on the same good
set for a family of independently moving upper intervals within the
scale of summation. The user-chosen minimum fraction is fixed before
taking the large-Q limit.

## Further consequences of Theorem 1.2 and Corollary 1.3

The little-o result from the abstract holds for any real level function
`B=o(√log X)`, including changes of sign. The weighted estimate follows
from a finite identity for the two logarithms using positive increments
and two upper intervals. This preserves the supremum over classes,
intervals and real product cutoffs. The band example works for all
`0 < β ≤ γ` with `β+γ < 1`, giving a factor `(log X)^(β+γ−1)`.
