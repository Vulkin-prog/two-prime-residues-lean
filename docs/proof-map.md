# Proof map for residues

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25660704).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | How many moduli have a missing class? | `th:classes`, `th:all`, `cor:strip` | Open |
| 2 | Separating one prime factor of the modulus | `th:local`, `prop:good`, `lem:sieve` | Open |
| 3 | How much the other moduli cost | `lem:bad`, `lem:hyper` | Open |
| 4 | A short sum of reciprocals with a moving origin | `lem:six` | Open |
| 5 | An eighth power and the repeated indices | `lem:repeat` | Open |
| 6 | Transforming one set of variables | Supporting argument | Open |
| 7 | Counting frequencies with a prescribed sum | `lem:det` | Open |
| 8 | Combining the two conductor ranges | Supporting argument | Open |

## Preliminary verifications

[Seed.lean](../PrimeResidues/Seed.lean) keeps the original namespace `Residues`.

* §4 · `cleared` through `six_shifts` bound the number of roots after grouping coincident poles, assuming a surviving coefficient. The use of these bounds for two prime moduli and the analytic sixth moment still require proof.
* §§5–7 · `two_components`, `crossing`, the collision and shift identities, `working_divisor` and `integer_lift` isolate finite bookkeeping steps.
* §§1–3 and 8 · `local_gain` through `band_gain` check numerical inequalities. They do not prove the conductor estimates or the upper bounds for the exceptional set.

The 25 preliminary checks in `PrimeResidues.Seed` have been ported. All 11 numbered statements are open, including the prime-pair theorem.
