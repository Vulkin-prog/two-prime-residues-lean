# Proof map for residues

[Independent comparison](statements.md) · [Overview](../README.md)

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25660704).
This map covers the original statements and their strengthened forms.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | How many moduli have a missing class? | `th:classes`, `th:all`, `cor:strip` | All three proved. |
| 2 | Separating one prime factor of the modulus | `th:local`, `prop:good`, `lem:sieve` | All three proved. |
| 3 | How much the other moduli cost | `lem:bad`, `lem:hyper` | Both proved. |
| 4 | A short sum of reciprocals with a moving origin | `lem:six` | Proved |
| 5 | An eighth power and the repeated indices | `lem:repeat` | Proved |
| 6 | Transforming one set of variables | Supporting argument | Proved by finite transforms |
| 7 | Counting frequencies with a prescribed sum | `lem:det` | Proved |
| 8 | Combining the two conductor ranges | Supporting argument | Proved by a single divisor cover |

## Preliminary verifications

[Seed.lean](../PrimeResidues/Seed.lean) keeps the original namespace `Residues`.

* §4 · `cleared` through `six_shifts` bound the number of roots after grouping coincident poles, assuming a surviving coefficient. The deduction for two prime moduli is supplied below.
* §§5–7 · `two_components`, `crossing`, the collision and shift identities, `working_divisor` and `integer_lift` isolate finite bookkeeping steps.
* §§1–3 and 8 · `local_gain` through `band_gain` check numerical inequalities. They do not prove the conductor estimates or the upper bounds for the exceptional set.

## Section 4 · full proof

[TwoPrimes.lean](../PrimeResidues/TwoPrimes.lean) · `Moving.twenty_five` includes both finite-field arguments and the projection by the Chinese remainder theorem. [CompleteSixth.lean](../PrimeResidues/CompleteSixth.lean) · `Moving.moment_eq` and `Moving.complete_six` give the complete character sum and its estimate. [MaximalSixth.lean](../PrimeResidues/MaximalSixth.lean) · `Moving.maximal_six` and `Moving.maximal_uniform` control the maximum over prefixes. `Moving.pref_interval` handles arbitrary subintervals.

[CollisionSum.lean](../PrimeResidues/CollisionSum.lean) · `Moving.row_eq` and `Moving.row_bound` count all collisions for a fixed first multiplier. The second multiplier is determined, and the spacing argument in `Moving.pair_count` applies after lifting. [RowInequality.lean](../PrimeResidues/RowInequality.lean) · `Moving.row_six` is the corresponding abstract sixth moment estimate.

[SixthMoment.lean](../PrimeResidues/SixthMoment.lean) · `Moving.lemma_4_1` treats the published maximum with `D = p r`. `Moving.six_strong` is the extension. `Moving.moving_six` includes an explicit threshold, with the constants in [MovingBound.lean](../PrimeResidues/MovingBound.lean). `Moving.largest_sum` combines the shift and the collision estimate for the actual maximizing choices, and `Moving.peak_le` covers every interval convention in the paper.

## Section 3 · omitted moduli

All names below belong to `Residues.Omitted`. [Peeling.lean](../PrimeResidues/Peeling.lean) · `bad_iff`, `Bad.remove` and `supported_le` retain arbitrary higher multiplicities. [MertensRatio.lean](../PrimeResidues/MertensRatio.lean) · `mass_with_log` is the cumulative form. [PowerDyad.lean](../PrimeResidues/PowerDyad.lean) · `power_dyad` and [Reindex.lean](../PrimeResidues/Reindex.lean) · `reindex` localize the estimate. [BadMass.lean](../PrimeResidues/BadMass.lean) · `mass_bad`, `power_cutoff` and `lemma_3_1` give the general bound, the family of power cutoffs and both inequalities of (massbad), respectively. `cost_pos` verifies positivity of the explicit absolute constant.

## Section 7 · prescribed sums

In `Residues.Frequencies`, [MinorBounds.lean](../PrimeResidues/MinorBounds.lean) · `obstruction` proves the common divisibility condition over an arbitrary residue ring. [SparseLabels.lean](../PrimeResidues/SparseLabels.lean) · `sparse` counts exceptional primes independently of the target. [FreshPrime.lean](../PrimeResidues/FreshPrime.lean) · `fresh` bounds one step. [TriangularCount.lean](../PrimeResidues/TriangularCount.lean) · `triangular` and `normalized` allow any fixed dimension and any later-label dependence. [ReverseLabels.lean](../PrimeResidues/ReverseLabels.lean) · `path_strong` restores the article order, with the maximum taken separately for every list. [PrescribedSum.lean](../PrimeResidues/PrescribedSum.lean) · `lemma_7_1` reduces the units from q to q′ and handles m = 0 through 6. The frequency box includes both endpoints and uses all integers.

For the separate auxiliary modulus in §7, [SelectedDivisor.lean](../PrimeResidues/SelectedDivisor.lean) · `Frequencies.select` proves (qstar) and `Frequencies.working_set` proves the simultaneous form of (qprime), using `working_divisor`. Set a = 18.

## Section 5 · matrix estimate

In `Residues.Repeats`, [EightEdges.lean](../PrimeResidues/EightEdges.lean) · `trace_eight` expands the trace. [RepeatError.lean](../PrimeResidues/RepeatError.lean) · `overlap_le` and `accounting` bound multiple repetitions. [DiagonalProduct.lean](../PrimeResidues/DiagonalProduct.lean) · `meet_gap` and [ShortSide.lean](../PrimeResidues/ShortSide.lean) · `signed_le` retain signs for the remaining coincidences. [TraceSquares.lean](../PrimeResidues/TraceSquares.lean) · `combined` interpolates the even traces. [RepeatBound.lean](../PrimeResidues/RepeatBound.lean) · `at_point` and `average` complete the estimate under `Control`.

For the matrix (B) itself, [ShortProgressions.lean](../PrimeResidues/ShortProgressions.lean) · `kernel_row` controls repetitions in one progression. [CrossedMatrix.lean](../PrimeResidues/CrossedMatrix.lean) · `Data.crossed` and `Data.deleted` are the two versions of the matrix. [CrossedRows.lean](../PrimeResidues/CrossedRows.lean) · `local_crossed` and [RepeatedLabels.lean](../PrimeResidues/RepeatedLabels.lean) · `control` verify all hypotheses. `lemma_5_1` compares `traceMean` to `distinctMean` over the actual units of the modulus.

For (CS), [UnitCrossing.lean](../PrimeResidues/UnitCrossing.lean) · `unique_cross` and `cross_box` implement the exact change of variables. [CrossingIdentity.lean](../PrimeResidues/CrossingIdentity.lean) · `crossing_identity` verifies the conjugations. [CrossedMean.lean](../PrimeResidues/CrossedMean.lean) · `crossed_mean` uses the actual fibre sizes and restores the diagonal. [TraceReduction.lean](../PrimeResidues/TraceReduction.lean) · `cauchy`, `bilinear_sq` and `reduction` supply the signed trace reduction for the full centred sum.

## Section 6 · translated cutoffs

[Cutoff.lean](../PrimeResidues/Cutoff.lean) · `Smooth.plateau_real` and `Smooth.shift_avg` describe the window. [ShortTransform.lean](../PrimeResidues/ShortTransform.lean) · `Smooth.transform_eq` evaluates its transform. [TransformTail.lean](../PrimeResidues/TransformTail.lean) · `Smooth.tail_sum` bounds the full discarded sum over centred representatives modulo qd.

§6, (poisson) and truncation in the discrete version. In `Smooth`,
`finite_poisson` in `CoprimeFourier.lean`,
`normalized_samples` and `error_band` handle any periodic function.
`Sizes` in `BandScale.lean` records the ranges and `Sizes.approximation` in
`UniformTail.lean` supplies the error term.

§6, (prime-ft), (fj) and (approx). In `Smooth`, see `hat_center`,
`hat_pair`, `complete_g_bound`, `twist_bound`, `multiplier_unit`,
`column_identity` and `Edge.at_int`. `Edge.alternative` and `Edge.hat_le`
give the pointwise error and complete transform bound.
`Edge.fibres` identifies equality of x/q on the full frequency box.

§6, (gjfourier), (ms), (max), and the free pair estimate in §8.
See `Smooth.Sizes.gamma_energy`, `mean_band`, `progresses` and
`Sizes.samples_g`. For each `Smooth.Edge`, `accuracy` bounds the
truncation error, `pointwise` and `maximum` cover the original and
truncated progression, `average_full` and `average` control their
respective second moments. `eighth` gives (eighth) for the retained band.
`free_pair`, `budget_six` and `free_eighth` finish the two-frequency sum
using `Moving.moving_six`. The numerical size condition in `free_eighth`
ensures the availability of the sixth moment.

§6, (path). `Smooth.distinct_fixed` and `row_fixed` open the actual
matrix. `Walk.at_walk`, `Walk.short_product` and `Walk.first_path` give
the exact identities. `Walk.amp_bound` controls the coefficient.
`Walk.path_error` and `trace_bound` (in `DistinctPaths.lean`) give the
quantitative reduction. The right side uses `Walk.total`, the sum of
the norms of the unit correlations on the retained band.

§8, (weil) and the split. `Conductors.weil` reduces the complete sum
to its actual conductor, including modulus one and vanishing coefficients,
by the exact unit lift in KloostermanNumerators. `selection_exists`,
`Selection.complete_cover`, `correlation_eq` and `combined` give the
positive cover by a single set of divisors for every list.

§8, (budget) and the two contributions. In `Conductors`, `weighted_fibre`,
`countB`, `segment_eq` and `six_internal` handle the individual boxes.
`average_peak`, `countA` and `small_sum` reconnect §§4, 6 and 7.
`budget_square`, `budget` and `large_sum` cover all seven choices of m.
`estimate` in `TraceEstimate.lean` combines the two bounds.

## Theorem 2.1

[LocalPower.lean](../PrimeResidues/LocalPower.lean) · `Conductors.supported_intervals`
gives the explicit statement with the two sums and no matrix or
auxiliary parameters in the conclusion. `Conductors.theorem_2_1`
packages the same result using `Repeats.Data`, `Problem` and
`saving`. See `trace_rate`, `sixteen`, `diagonal` and `placed_bound`
for the quantitative deduction, `full_bound` for the extension by
zero and `bounded` for all remaining R.

## Theorem 2.1 with a smaller cofactor

`Conductors.required`, `required_max` and `required_original` in
[RequiredScale.lean](../PrimeResidues/RequiredScale.lean) compare the
three scales. See `Conductors.budget_square` in
[ConductorBudget.lean](../PrimeResidues/ConductorBudget.lean) for the
sharper inequality. In [LocalPower.lean](../PrimeResidues/LocalPower.lean)
`Conductors.local_strong` uses the variable threshold and
`Conductors.uniform_strong` gives the uniform exponent 566/33.
`theorem_2_1` is now a corollary.

## §3, the sieve for Lemma 3.2

In the namespace `Sieve`, `harmonic_sift` and `mass_lower` control
the truncation. `Closed.invert` and `Closed.diagonalize` give
[the exact quadratic cost](../PrimeResidues/SelbergWeights.lean).
See `weight_bound` and `total` for the absolute estimates,
`major_prime` and `major_expand` for the majorant, and `pairs_mean`
and `pairs_absolute` for the two sums needed in the two coordinates.

## §3, the complete modular hyperbola

In `Hyperbola`, `harmonic_gcd` and `fee_sum` control the nonprimitive
frequencies. `inversion` counts with multiplicity across periods.
`complete_le` and `complete_swap` allow either nonzero coordinate.
The exact count `count_expand` leads through `mode_error` and
`completion` to [the bounds for integer and real endpoints](../PrimeResidues/RealCompletion.lean)
in `count_error` and `real_error`.

## §1 and §3, effective bounds

[PrimeDiscrepancy.lean](../PrimeResidues/PrimeDiscrepancy.lean) defines
`PrimePairs.E` by a supremum over actual real intervals, real cutoffs
and reduced classes, and proves that the range is finite and nonempty.
`E_one` checks the case q = 1. In `Hyperbola`, `multiple_error`,
`sieved_error` and `major_sum` give `effective`. See
[EffectivePlate.lean](../PrimeResidues/EffectivePlate.lean) for
`PrimePairs.on_subset` and `PrimePairs.effective_plate`.

## Lemma 3.2

In `PrimePairs`, `allowance_scaled`, `power_budget` and `prime_mean`
give the uniform estimates. [PlateRange.lean](../PrimeResidues/PlateRange.lean)
proves `subset_range` for arbitrary subsets. In
[IndividualPlate.lean](../PrimeResidues/IndividualPlate.lean), see
`plate_strong` for the extension, `individual` for the entire initial
segment and `lemma_3_2` for the printed dyadic range.

## Lemma 2.3. Small conductors

`Distribution.sw_input` uses `LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound`. The passage through `PrimePowersError` and `PrimeTheta` yields `theta_saving` for the log-weighted sum over primes. `AbelPrimes` and `PrimeIntervals` treat prefixes and their differences. `Distribution.small_twists` bounds the norm plus log X by a constant times `M/(log X)^A` for every fixed positive A, D, all sufficiently large X, every M at least `X^(1/2)` and every nonprincipal character with modulus at most `(log X)^D`.

## Lemma 2.3. Complete statement

`Distribution.twistSum` is the full sum with the primitive inducing characters in both factors and the principal term omitted. `ConductorWeight` regroups it exactly, including nonsquarefree moduli. `FullLargeSieve` keeps the conductor weight in the primitive transfer from PrimeVariance. `SievedSide` and `SievedPair` prove the weighted mean square and the two-sided prefix estimate. `PrefixComparison`, `ConductorCofactor` and `SievedConductor` yield the effective inequality `Distribution.sieve_estimate`. `SieveIntercept` and `SieveLevel` give `Distribution.twists_strong`, then `Distribution.lemma_2_3` for all D ≥ A−1.

## Proposition 2.2. Uniformity over intervals and product cutoffs

`PrimeGrid` and `CornerCount` define the tiles and prove `PrimePairs.rim_card` and `tile_full`. `CornerPrice` bounds the signed error on any subset using its complement. `GridTransfer` proves `PrimePairs.grid_transfer` for an arbitrary finite collection of positive moduli satisfying `RectBound`. `GridPower` quantifies the required precision as 3A+2B when the reciprocal totient mass is O(L^B). The fixed-rectangle hypothesis is explicit at this step.

## Equation (small). Complete bound for initial intervals

`Distribution.rectangle_identity` in `PrimeOrthogonality` expands the signed discrepancy. `MissingPrimes` proves `removed_error`, `removed_rectangle` with a factor 25, and the specialization `plain_rectangle`. `InitialRange` combines `fixed_initial` with the grid and the reciprocal totient mass. `Distribution.small_moduli` is the full estimate for every Z ≤ X/(log X)^(3A+1).

## Proposition 2.2. One block

`Transfer.split_rectangle` is the exact sum of (piece1) and (piece2), with both prime sets pruned at t only in the second term. `LocalToPrime` matches (piece1) to the bilinear operator over integers. `CommonPartition` splits the prime ranges, `PrimeBlock` handles the weight 1/(t−1), and `Transfer.recovered` and `Transfer.block_estimate` in `RecoveredRectangle` give the two bounds for all allowed cofactors.

## Proposition 2.2. Complete statement

`Transfer.good` is exactly the family defined by a prime of multiplicity one in the designated interval, as shown by `mem_good`. `DyadicCover` and `GoodFactor` use a positive cover of the sum over that family. `SavingExponent` and `ThresholdControl` check all parameter restrictions. `Transfer.fixed_good` in `GoodSum` supplies the bound for a common rectangle. `GoodRange` applies the grid to give `Transfer.full_good` and `Transfer.power_good`, then `Transfer.proposition_2_2` with the published parameters.

## Theorem 1.2. Complete statement

`MissingMass` and `AggregateScale` sum the omitted moduli. `Aggregate.large_dyad` and `Aggregate.any_dyad` combine this with the good moduli and the initial interval. `SumPlates` supplies a finite summation with a truncated last plate. `Aggregate.all_levels` in `LevelHeight` gives the cumulative estimate. `AggregateTheorem` packages both conclusions in `Aggregate.aggregate_strong` and specializes to `Aggregate.theorem_1_2`. The definitions `height` and `bill` expand to the logarithmic factors in (one) and the full right side of (all), respectively.

## Corollary 1.3. Complete statement

`PrimeWindow` uses the prime number theorem from Mathlib. `Strip.mem_strip` specifies the set of integers in (strip), and `Strip.times_inj` proves uniqueness. `StripCard` and `StripDivision` count it. `MovingEndpoint` defines the maximal discrepancy of an integer set, with the usual residue-class summand by `standard_delta`. `Strip.signed_eq` in `StripCut` is the identity with two cutoffs. `StripAggregate` proves `Strip.strip_strong` and `Strip.corollary_1_3`.

## Theorem 1.1. Exceptional set before the numerical proportions

`Density.target`, `Density.exceptional` and `Density.majority` encode the common tolerance and its complementary sets. `Density.good_misses` gives the power saving inside the eligible family and `Density.exceptions` gives (exceptions). Neither estimate alone establishes the numerical proportions.

### §3 — Truncation for the numerical clauses of Theorem 1.1

* `PrimeReciprocals`, `LogWindow` and `PrimeMassLimit` prove
  `Density.mass_limit` directly from the prime number theorem.
* `SievedDyad`, `EulerResidue`, `TruncationCost` and `TruncatedSieve`
  prove `Density.signed_truncation` at every order.
* `SquareError` gives `Density.finite_bad` for primes of multiplicity one.
  Counts are on the actual dyad of integers and all errors are explicit.

## Theorem 1.1. Common error bound and strict proportions

`Density.upper_limit` in `SieveLimit` gives the cost of the missing
prime in a power window. `IncludedWindow` puts this window inside
the permitted range and adds the error on the good family.
`Density.proportion_limit` in `StrictProportions` takes both exponents
to their boundaries. `DensityConstants` proves `Density.power_proportion`
at order 18, `Density.numerical` with the stronger percentages and
`Density.theorem_1_1` with all three original conclusions at a common threshold.

## Consequences after Theorem 1.1

* `Products.hits` counts ordered pairs in the given reduced class.
  `Products.pairs` has a Boolean parameter for excluding equality.
  `OrderedCounts`, `PrimeAverages` and `DiagonalTiles` prove
  `Products.finite_accuracy`, with the ordinary prime counts on the right.
* `RelativePrecision` and `RelativeCounts` give the relative bound
  whenever each interval contains at least `X/(log Q)^2` primes.
  `PrimeProportion`, `UniformProfile` and `LogarithmicEndpoints` control
  the intervals with moving endpoints.
* `PrimeAsymptotic` proves `Products.both`, `Products.abstract_log`
  and `Products.abstract_full`. Here `piCount` counts all primes up to
  the real endpoint, even those dividing the modulus.
* `EveryClass` and `PowerShortenings` prove `Products.abstract_powers`
  including the existence of unequal prime factors, with explicit
  quantification over every reduced class. `Products.power_result`
  is the general lower bound.

## Further consequences from §1

`Products.abstract_aggregate` and `Products.aggregate_pi` in
`SmallLevels` give both little-o conclusions. `PositiveJumps`,
`WeightedError` and `WeightedAggregate` prove `Products.weighted`
with the same moving intervals and product cutoff. `StripExample`
checks the specified exponents in `Products.strip_example` and the
generalization `Products.strip_rates`.

All eleven numbered results are proved in Lean 4.37.1. The proof of Theorem 1.1 gives strict proportions above 99.13% and 40.09% at the two published shortenings.
