# Gibbs States Pass Structured Joint Separability Tests; Ten Barriers Pinpoint What the 2D Reduction Still Needs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/MFWOW.PIMXT  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25648073  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25371891  
**Hexagon Math:** https://hexagonmath.org/2612.04111

## Abstract

Hastings proved that every two-dimensional finite-range commuting quantum spin Hamiltonian has a thermally trivial Gibbs state at every nonzero temperature and raised the open question of what happens for arbitrary noncommuting two-dimensional Hamiltonians. A companion paper reduces this question to a local corner input, for instance the inequality d_{ρ_D}((Q_X + Q_Y)/2) ≤ poly(g + log H_side) e^{−cg} for the pre-weighting separable distance of pairs of transfer weights. Here we prove exponential joint multi-test separability d_ρ(Q) ≤ C e^{−cg} for every finite-range Hamiltonian at every T > 0, in any fixed dimension, for regions at mutual distance g ≥ C log n (or in the two-dimensional corner geometry), and for arbitrarily long line weights, noncommuting product pairs, and continuous mixtures of commuting relative logarithms, the last two within explicit canonical coefficient budgets (Theorem D), via sequential reference-copy Gaussian measurements and soft assignment. These structured families do not yet include all weights produced by the reduction. We then derive a dimension-free relative-entropy variational reduction of the remaining corner test and present a ten-item catalogue of structural barriers—centered on an explicit family of full-rank PPT states that pass every positive product test up to an exponentially small error, with one common separable comparison, while failing a two-term sum—showing that no black-box deduction from single-test separability can close the corner input, and isolating a microscopic Gibbs input that would suffice to close it.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/tree/main/lean (2 unconditional statements compared with lake comparator and nanoda 0.4.32, plus 38 additional library declarations across Section 8, Section 9, Appendix B, Barrier B3, and display (2.4) of Part I; no custom axioms; earlier Palomar entry PALOMAR-2026-12-20-000117 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000117&version=1 registers Proposition B.1 on tag v3.01). Theorem numbers as in version 5 of the paper (unchanged from version 4). Across the 40 Lean declarations in CLAIM_MAP.tsv covering 18 numbered results, Barrier B3, and the lower bound in display (2.4) of Part I (no custom axioms, no cited axioms, no native_decide, no sorry outside RegistryChallenge.lean): 29 declarations are proved without cited external theorems — including the 2 compared unconditional targets ThermalTriviality.lem_B_2 (Lemma B.2, display (B.1)) and ThermalTriviality.prop_B_1_full (Proposition B.1, items (i)–(iv) complete including the item (iii) ball-conjugation bound) in RegistryChallenge.lean and comparator.json, plus 27 additional library declarations: three partial forms of Proposition B.1 (prop_B_1, which takes the conclusion of Lemma B.2 as a hypothesis, prop_B_1_unconditional, and prop_B_1_iii_ball), Lemmas 9.1 and 9.4 (with monotonicity under Assumption 9.2), Remark 9.3's ratio-distance inequality (taking the ratio bounds, triangle inequalities, and the one-sentence arithmetic step (3/4) g ≤ b_i(x) as explicit hypotheses), Barrier B3's closed form and swap test (for the normalized antisymmetric projector, barrier_B3_swap), Propositions 9.10–9.14 (with 9.12(iii) for Q with strictly positive diagonal entries, and without the closing discussion remarks of 9.10, 9.11, and 9.14), Remark B.3(i) (the bound Tr(V† V)/D ≤ D ε / 10^6, rem_B_3_i), Remark B.3(ii) (the numerical bounds and D(X ρ X† ‖ ρ) ≤ 2 β J for a Gibbs state, taking the one-line energy bound ‖X† H X − H‖ ≤ 2 J as an explicit hypothesis), and the two-arm weak-duality lower bound of Part I display (2.4) — and 11 declarations are proved given cited external inputs from Part I and the literature passed as theorem parameters (not formalized in Lean, and not custom Lean axioms): 5 Section 8 declarations (Theorem D / Theorem 8.1 parts (D1)–(D3) and Lemmas 8.2–8.3, using a common on-site Hermitian orthonormal basis B : SiteBasis d across sites, localized Lemma 8.2 tail prefactor C_σ e^(-g) |s|, and in the planar widening geometry the two-contact site count C_geom (1 + r)² of Part I Lemma 2.6 as part of the hypotheses, from GoILocalityInputs, GoIDoubledGibbsInputs, and GoILemma318Input) and 6 Section 9 / Barrier B3 declarations (Theorem 9.6 under (P) and (P'), Corollary 9.7, and Proposition 9.8 from SeparateFieldComparison, StarMEDEstimate, and StrongSubadditivityInput [using partial-trace data processing for relative entropy]; Proposition 9.9 from the same inputs plus the one-sentence norm split LeafEnergySplit passed as an explicit hypothesis, near and far log-dimension bounds C_1 h² and C_1 n in TwoScaleSplit, and TwoScaleExternalInputs; and Barrier B3's entropy identity barrier_B3_cmi for a state ω supplied by CSW12Input, which assumes its antisymmetric MN marginal and marginal entropies as in Christandl–Schuch–Winter without asserting in Lean that ω is the k-particle antisymmetric-subspace projector). Not formalized: the cited external inputs from Part I and the literature listed above, the three one-sentence steps of this paper's own proofs passed as hypotheses (LeafEnergySplit in Proposition 9.9, (3/4) g ≤ b_i(x) in Remark 9.3, and ‖X† H X − H‖ ≤ 2 J in Remark B.3(ii)), the strong-duality equality in display (2.4) of Part I, the derivation of Assumption 9.2 in Remark 9.3, identifying the full state ω as the normalized k-particle antisymmetric-subspace projector in barrier_B3_cmi, the event probabilities p and q and the linking data-processing step D(X ρ X† ‖ ρ) ≥ d_2(q ‖ p) in Remark B.3(ii) and the closing conclusion of Remark B.3(i), the unnumbered paragraphs of Barriers B1, B2, and B8, and the closing discussion remarks of Propositions 9.10, 9.11, and 9.14.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-thermal-triviality-joint-separability-barriers/

## Contents

- `paper/2d_thermal_triviality_joint_separability_barriers_v5.pdf`: the paper (v5, 21 pages).
- `paper/2d_thermal_triviality_joint_separability_barriers_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:24:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981652** (`2026-12-26 06:31:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
