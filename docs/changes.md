# Mathematical and implementation changes

## Source and scope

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

## Verification status

Lemma 4.1 is proved with extensions to all multipliers and shorter intervals. Ten of the eleven numbered statements remain open, including the prime-pair theorem.

Keep the same exceptional set for all reduced classes and product cutoffs. The result permits all prime moduli to be exceptional. The pair is ordered. The two positive-proportion constants are strict.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/recherche/residues/Residues.lean) are now compiled as an exposed module under Lean 4.37.1. All 25 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The port leaves the published claims unchanged. No revised manuscript is hosted here.
