# Gibbs States Pass Structured Joint Separability Tests; Ten Barriers Pinpoint What the 2D Reduction Still Needs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/MFWOW.PIMXT  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25567728  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25371891  
**Hexagon Math:** https://hexagonmath.org/2612.04111

## Abstract

Hastings proved that every two-dimensional finite-range commuting quantum spin Hamiltonian has a thermally trivial Gibbs state at every nonzero temperature and raised the open question of what happens for arbitrary noncommuting two-dimensional Hamiltonians. A companion paper reduces this question to a local corner input, for instance the inequality d_{ρ_D}((Q_X + Q_Y)/2) ≤ poly(g + log H_side) e^{−cg} for the pre-weighting separable distance of pairs of transfer weights. Here we prove exponential joint multi-test separability d_ρ(Q) ≤ C e^{−cg} for every finite-range Hamiltonian at every T > 0, in any fixed dimension, for regions at mutual distance g ≥ C log n (or in the two-dimensional corner geometry), and for arbitrarily long line weights, noncommuting product pairs, and continuous mixtures of commuting relative logarithms, the last two within explicit canonical coefficient budgets (Theorem D), via sequential reference-copy Gaussian measurements and soft assignment. These structured families do not yet include all weights produced by the reduction. We then derive a dimension-free relative-entropy variational reduction of the remaining corner test and present a ten-item catalogue of structural barriers—centered on an explicit family of full-rank PPT states that pass every positive product test up to an exponentially small error, with one common separable comparison, while failing a two-term sum—showing that no black-box deduction from single-test separability can close the corner input, and isolating a microscopic Gibbs input that would suffice to close it.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-20-000117 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000117&version=1 registers 1 selected statement, Proposition B.1, on tag https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/v3.01/lean ). All 18 checked statements (Propositions 9.10, 9.12, and 9.14, Parts b and c of Proposition 9.13 without the remarks on Corollary 9.7, Lemma B.2, Proposition B.1, also as a deduction from Lemma B.2, the first item of Remark B.3, the last two equalities and the limit in the closed form of Barrier B3 in Section 9.5, its swap test, and the lower bound for two arms in Equation 2.4 of the first paper of this series) are proved unconditionally using only Lean's three standard axioms. Theorem D, Part a of Proposition 9.13, and the other numbered results of Sections 8 and 9 are not formalized as stated.

## Contents

- `paper/2d_thermal_triviality_joint_separability_barriers_v4.pdf`: the paper (v4, 21 pages).
- `paper/2d_thermal_triviality_joint_separability_barriers_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:24:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
