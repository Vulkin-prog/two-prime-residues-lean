# Products of two primes in every reduced class for almost all moduli

[Zenodo v1](https://doi.org/10.5281/zenodo.25660704) · [Hexagon](https://hexagonmath.org/2612.08499v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/publications/sources/residues-sources.zip)

PDF SHA-256 · `bec225a2661ea23779d0578c4e19fd26d4c71977de85cff01fd411ab0e317738`

## Lean formalization in progress

The targets are the prime-pair asymptotic in every reduced class outside a common exceptional set of moduli, the aggregate error and the thin-strip consequence.

All eleven numbered results are proved in Lean 4.37.1. The proof of Theorem 1.1 gives strict proportions above 99.13% and 40.09% at the two published shortenings. No Palomar submission has been made for this work.

The local estimate in Theorem 2.1 holds with the same saving for `q ≥ R^(50/3) V^16`, hence uniformly for `q ≥ R^(566/33)` instead of `q ≥ R^18`. There is no upper bound on q.

The individual upper bound in Lemma 3.2 extends to `max(M,N,q) ≤ X^a` for any fixed `a < 4/3`, with `MN = X²`. It applies to arbitrary subsets of the prime rectangle.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies the subpower bound for the divisor count and the squarefree divisor expansion of the totient ratio. These proofs are independent of the zero results in that repository.

The pinned dependency [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa) supplies the chord estimate, the additive character identities for the finite transforms and the Weil–Estermann estimate for complete Kloosterman sums.

The [EHWindows port of GoldbachLean](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/tree/4efb3b705af54850a096b06076dcd656c5898155/LeanLab/PNTPort/PsiChi/Final.lean) supplies the classical nonprincipal character estimate of Siegel–Walfisz for the von Mangoldt function. Its constant may be ineffective.
