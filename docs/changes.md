# Mathematical and implementation changes

## Source and scope

The 25 preliminary checks in `PrimeResidues.Seed` have been ported. All 11 numbered statements are open, including the prime-pair theorem.

Keep the same exceptional set for all reduced classes and product cutoffs. The result permits all prime moduli to be exceptional. The pair is ordered. The two positive-proportion constants are strict.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/98efd94fde15ea2bfac64b18701710b222b46bd0/recherche/residues/Residues.lean) are now compiled as an exposed module under Lean 4.37.1. All 25 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The port leaves the published claims unchanged. No revised manuscript is hosted here.
