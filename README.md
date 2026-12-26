# Products of two primes in every reduced class for almost all moduli

[Zenodo v1](https://doi.org/10.5281/zenodo.25660704) · [Hexagon](https://hexagonmath.org/2612.08499v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/publications/sources/residues-sources.zip)

PDF SHA-256 · `bec225a2661ea23779d0578c4e19fd26d4c71977de85cff01fd411ab0e317738`

## Formal results

For a fixed A > 0, the number of ordered pairs of primes up to l with
product in a given reduced class modulo l is π(l)²/φ(l) with relative
error at most (log l)^(−A), apart from O_A(Q log log Q/log Q) moduli
in Q < l ≤ 2Q. The exceptional set is common to all reduced classes.
One can exclude equal factors. The same conclusion holds for the
endpoint l/(log l)^K for fixed K ≥ 0, with π evaluated at that
endpoint and a constant also depending on K. The assertion concerns
integer moduli. The exceptions can include every prime modulus.

All eleven numbered results are proved in Lean 4.37.1. The proof of
Theorem 1.1 gives strict proportions above **99.13%** and **40.09%**
for the shortenings V = Q^(1/70000) and Q^(1/1000). At each exponent
δ the same proportion of moduli admits two distinct prime factors
in the upper half of the interval ending at l^(1−δ), in every
reduced class.

The aggregate bound concerns the sum over l of the largest error in
any reduced class, for two intervals and a real product cutoff chosen
separately for each modulus. On the common scale X the sum through
X exp(o(√log X)) is o(π(X)²). The formalization also gives weighted
bounds and the discrepancy for a thin band counted as a set of integers.

For any fixed 1 < a < 4/3 the extended range in Theorem 1.2 has
X^(2−a) ≤ M ≤ N, MN = X² and level at most X^a. In Corollary 1.3 the
logarithmic width and the level parameter may both reach (a−1)log X.
The local estimate in Theorem 2.1 holds with the same saving for
`q ≥ R^(50/3) V^16`, hence uniformly for `q ≥ R^(566/33)` in place of
`q ≥ R^18`. There is no upper bound on q. Lemma 3.2 extends to
`max(M,N,q) ≤ X^a` with `MN = X²` and to arbitrary subsets of
the prime rectangle.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Independent statements

One [configuration](comparator.json) covers all eleven numbered results,
the main consequences in the abstract and several extensions.
The [table of 50 declarations](docs/statements.md) links each statement
to its proof and the corresponding library theorem.
[ResiduesChallenge.lean](ResiduesChallenge.lean) imports only Mathlib.
It contains 50 deliberate proof placeholders, one for each comparison.
[ResiduesSolution.lean](ResiduesSolution.lean) imports the actual proof
library [PrimeResidues](PrimeResidues.lean). Neither the library nor the
solution imports the challenge. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The historical comparison in Section 3 discusses an alternative route
using a previous result of the author. All the main bounds here
use the local estimate proved directly in this project.

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

## Local checks

With Python 3 and the Lean toolchain installed, `bash scripts/check.sh`
compares the two sets of statements and follows all proof dependencies.
The deliberate placeholders in the challenge trigger warnings during
this separate check. The pinned Windows dependency can also emit
deprecation notices when Lake replays its builds.

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies the subpower bound for the divisor count and the squarefree divisor expansion of the totient ratio. These proofs are independent of the zero results in that repository.

The pinned dependency [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa) supplies the chord estimate, the additive character identities for the finite transforms and the Weil–Estermann estimate for complete Kloosterman sums.

The [EHWindows port of GoldbachLean](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/tree/4efb3b705af54850a096b06076dcd656c5898155/LeanLab/PNTPort/PsiChi/Final.lean) supplies the classical nonprincipal character estimate of Siegel–Walfisz for the von Mangoldt function. Its constant may be ineffective.
