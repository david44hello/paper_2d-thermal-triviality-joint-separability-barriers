<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized results use no custom axioms: the two compared theorems (Lemma B.2 and Proposition B.1, items (i)–(iv) including the ball-conjugation bound of item (iii)) are proved with no external hypotheses, while additional Section 9 and Barrier B3 library theorems are proved given cited theorems from the literature (listed below; these external inputs are not formalized in Lean). Section 8 (Theorem D / Theorem 8.1 and Lemmas 8.2–8.3) is not formalized in this release.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof from Mathlib and the three standard axioms | passed |
| nanoda | an independent proof checker verified the exported proofs | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-thermal-triviality-joint-separability-barriers/
<!-- LIVE-LINKS-END -->

# Lean 4 proofs: hidden-coherence barrier and Section 9 results

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers).

This folder proves in Lean 4 (with no custom axioms) the hidden-coherence barrier (**Lemma B.2** and **Proposition B.1**, items (i)–(iv) including the ball-conjugation bound of item (iii), both compared unconditionally via `lake comparator` and `nanoda`) together with 33 additional Section 9 and Appendix B declarations in the `ThermalTriviality` library. Lemmas 9.1 and 9.4, Remark 9.3's numerical inequality, Barrier B3's closed form and swap test, Propositions 9.10–9.14, Remark B.3(i)–(ii), and the two-arm weak-duality lower bound of Part I display (2.4) are proved unconditionally; Theorem 9.6, Corollary 9.7, Propositions 9.8–9.9, and Barrier B3's entropy identity are proved from cited theorems from the literature (Lieb–Ruskai strong subadditivity, Uhlmann's theorem, Junge–Renner–Sutter–Wilde–Winter universal recovery, Winter's continuity bound, Christandl–Schuch–Winter antisymmetric-state entropies, and the Part I star estimate) passed as theorem inputs (these external inputs are not formalized in Lean). Section 8 (Theorem D / Theorem 8.1 and Lemmas 8.2–8.3) is not formalized in this release.

## What is proved and compared

Two unconditional theorems are compared with `lake comparator` (`RegistryChallenge.lean` against `RegistrySolution.lean`, using `comparator.json`, with no external hypotheses and no custom axioms):

- **Lemma B.2** (`ThermalTriviality.lem_B_2`): for all sufficiently large `m` (`d = 2^(3m)`, `D = d²`, `ε = e^(-m)`), there exists a matrix `V` on `ℂ^d ⊗ ℂ^d` satisfying display (B.1): `‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr(V† V) / D ≥ 1/200`, and `|⟨a ⊗ b | V | c ⊗ e⟩| ≤ √ε / 1000` for all unit vectors `a, b, c, e ∈ ℂ^d`.
- **Proposition B.1** (`ThermalTriviality.prop_B_1_full`, combining `prop_B_1_unconditional` and `prop_B_1_iii_ball`): for all sufficiently large `m`, there exist a full-rank state `ρ` with positive partial transpose on two arms of `m` flag qubits and `3m` register qubits each (`λ_min(ρ) ≥ e^(-c m)`) and one common separable state `S` such that: (ii) `ρ` passes every positive product test `P₁ ⊗ P₂` against `S` up to relative error `√ε / (1 - √ε)`, where `ε = e^(-m)`; (iii) `Tr(ρ Q₀) = Tr(ρ Q₁) = 1` for `Q₀ = I` and the flag tilt `Q₁`; (iv) `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`; and for every `m, x, r`, every operator `O` whose matrix elements vanish between basis words differing at any flag qubit `k` with `|k - x| > r` on either arm (with flag `k` of each arm at coordinate `k`), and every `Q ∈ {Q₀, Q₁, (Q₀ + Q₁)/2}`, `‖R^{±1} O R^{∓1}‖ ≤ e^(2(1 + r)) ‖O‖` where `R = √Q`.

## Additional library results

The library `ThermalTriviality` also proves 33 additional declarations covering Section 9 and Appendix B (all with no custom axioms; full scope in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [WHAT_TO_READ.md](WHAT_TO_READ.md)):

- **Unconditional (no cited external theorems):** the two-arm weak-duality lower bound in display (2.4) of Part I (`eq_2_4_lower`), Lemmas 9.1(a)–(c) and 9.4 (with monotonicity under Assumption 9.2), the numerical ratio-distance inequality `b_i/33 ≥ g/44` of Remark 9.3, the closed form and swap test of Barrier B3, Propositions 9.10(a)–(b), 9.11(a)–(b), 9.12(i)–(iii), 9.13(a)–(c) (with the Corollary 9.7 remark), and 9.14 (without their closing discussion remarks), Remark B.3(i), and the numerical and local-Gibbs unitary relative-entropy bounds (`2 β J`) of Remark B.3(ii).
- **Conditional on cited external results (passed as theorem inputs, no custom axioms; these external inputs are not formalized in Lean):**
  - **Theorem 9.6** (under `(P)` and `(P')`), **Corollary 9.7**, and **Proposition 9.8** are proved from Assumption 9.2 (`SeparateFieldComparison`), the star estimate of Part I (`StarMEDEstimate`), and cited theorems from the literature (`StrongSubadditivityInput`: Lieb–Ruskai strong subadditivity, CPTP data processing for relative entropy, and Löwner operator monotonicity of the logarithm) passed as theorem inputs.
  - **Proposition 9.9** (two-scale criterion) is proved from the same inputs together with `LeafEnergySplit` and cited theorems from the literature (`TwoScaleExternalInputs`: Uhlmann's extension theorem, Junge–Renner–Sutter–Wilde–Winter universal recovery, Winter's continuity bound for conditional entropy, and Pinsker/purified-distance bounds) passed as theorem inputs.
  - **Barrier B3 entropy identity** (`barrier_B3_cmi`) is proved from the cited Christandl–Schuch–Winter antisymmetric-state marginal entropies (`CSW12Input`) passed as a theorem input.

## What is not formalized

- **Section 8 (Theorem D / Theorem 8.1 and Lemmas 8.2–8.3):** not formalized in this release.
- The strong-duality equality in display (2.4) of Part I, the linking data-processing step `D(X ρ X† ‖ ρ) ≥ d₂(q ‖ p)` for the B.1 state `ρ` in Remark B.3(ii), the unnumbered paragraphs of Barriers B1, B2, and B8, and the closing discussion remarks of Propositions 9.10, 9.11, and 9.14.

Detailed definitions, scope notes, alternate proof routes, and checker descriptions: [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the hashes in [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS), scans all Lean files for forbidden constructs, builds the library from the pinned Mathlib release, and checks the reported kernel axioms for every mapped declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). It ends with:

       PASS Build, source scan and mapped declaration audit.

3. To run the statement-comparison check with `lake comparator` (including `nanoda`):

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config comparator.json

   This checks that `RegistrySolution` proves the exact statements of `ThermalTriviality.lem_B_2` and `ThermalTriviality.prop_B_1_full` in `RegistryChallenge.lean` using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
