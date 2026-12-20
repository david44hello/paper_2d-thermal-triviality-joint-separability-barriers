# Gibbs States Pass Structured Joint Separability Tests; Ten Barriers Pinpoint What the 2D Reduction Still Needs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 18, 2026 UTC; This version: December 20, 2026 UTC; explicit LaTeX cross-references for cross-compiler portability; Lean 4 formalization unchanged at tag `v2`)  
**Series:** Part III of three companion papers sharing one numbering  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25436817](https://doi.org/10.5281/zenodo.25436817) · [Zenodo (`v2`): 10.5281/zenodo.25372816](https://doi.org/10.5281/zenodo.25372816) · [Zenodo (`v1`): 10.5281/zenodo.25371892](https://doi.org/10.5281/zenodo.25371892) · [latest version: 10.5281/zenodo.25371891](https://doi.org/10.5281/zenodo.25371891) · [Hexagon: 2612.04111](https://hexagonmath.org/2612.04111)  
**Lean 4 formalization (`v2`, unchanged at `v3`):** https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v2/lean

[Read the v3 paper](paper/2d_thermal_triviality_joint_separability_barriers_v3.pdf) · [v3 LaTeX source](paper/2d_thermal_triviality_joint_separability_barriers_v3.tex)

## Abstract

Hastings proved that every two-dimensional finite-range commuting quantum spin Hamiltonian has a thermally trivial Gibbs state at every nonzero temperature and raised the open question of what happens for arbitrary noncommuting two-dimensional Hamiltonians. A companion paper reduces this question to a local corner input, for instance the inequality d_{ρ_D}((Q_X + Q_Y)/2) ≤ poly(g + log H_side) e^{−cg} for the pre-weighting separable distance of pairs of transfer weights. Here we prove exponential joint multi-test separability d_ρ(Q) ≤ C e^{−cg} for every finite-range Hamiltonian at every T > 0, in any fixed dimension, for regions at mutual distance g ≥ C log n (or in the two-dimensional corner geometry), and for arbitrarily long line weights, noncommuting product pairs, and continuous mixtures of commuting relative logarithms, the last two within explicit canonical coefficient budgets (Theorem D), via sequential reference-copy Gaussian measurements and soft assignment. These structured families do not yet include all weights produced by the reduction. We then derive a dimension-free relative-entropy variational reduction of the remaining corner test and present a ten-item catalogue of structural barriers—centered on an explicit family of full-rank PPT states that pass every positive product test up to an exponentially small error, with one common separable comparison, while failing a two-term sum—showing that no black-box deduction from single-test separability can close the corner input, and isolating a microscopic Gibbs input that would suffice to close it. Selected results of this paper are formalized in Lean.

## Lean 4 Formalization

Selected finite-dimensional results of this paper are formalized in [`lean/`](lean/) in Lean 4 (18 unconditional theorems across 18 compared statements, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Propositions 9.10, 9.12, 9.13(b)(c), and 9.14, the closed form and swap test of Barrier B3 of Section 9.5, Lemma B.2, Proposition B.1 with its ball bound, Remark B.3(i), and the two-arm lower bound in display (2.4) of Part I are formalized; Theorem D, on Gibbs states of local Hamiltonians, is not formalized. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:24:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
