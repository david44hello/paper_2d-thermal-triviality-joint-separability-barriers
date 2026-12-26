<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized results use no custom axioms: the two compared theorems (Lemma B.2 and Proposition B.1, items (i)–(iv) including the ball-conjugation bound of item (iii)) are proved with no external hypotheses, while the library `ThermalTriviality` also proves, from cited Part I theorems, **Theorem D (Theorem 8.1, parts (D1)–(D3))** and **Lemmas 8.2–8.3**, together with 33 further declarations (27 without cited theorems—including the lower bound in display (2.4) of Part I—and 6 given cited theorems from the literature and Part I, listed below; these external inputs are not formalized in Lean).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all 40 declarations using Mathlib and the three standard axioms (11 conditional on cited external theorems passed as hypotheses) | passed |
| nanoda | an independent proof checker verified the exported proofs of the two compared theorems | passed |
| Comparator | the two compared Lean declarations (`lem_B_2` and `prop_B_1_full`) match `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-thermal-triviality-joint-separability-barriers/
<!-- LIVE-LINKS-END -->

# Lean 4 proofs: Theorem D, hidden-coherence barrier, and Section 9 results

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers).

This folder proves in Lean 4 (with no custom axioms) 40 Lean declarations covering 18 numbered results across Section 8, Section 9, and Appendix B of the paper, Barrier B3, and the lower bound in display (2.4) of Part I. The hidden-coherence barrier (**Lemma B.2** and **Proposition B.1**, items (i)–(iv) including the ball-conjugation bound of item (iii)) is compared unconditionally via `lake comparator` and `nanoda`. In the accompanying `ThermalTriviality` library, three partial forms of Proposition B.1 (`prop_B_1`, which takes the conclusion of Lemma B.2 as a hypothesis, `prop_B_1_unconditional`, and `prop_B_1_iii_ball`), **Lemmas 9.1 and 9.4**, Remark 9.3's geometric ratio-distance inequality on `ℤ^D`, Barrier B3's closed form and swap test, Propositions 9.10–9.14 (Proposition 9.12(iii) for `Q` with strictly positive diagonal entries), Remark B.3(i)–(ii) (deriving `‖X† H X - H‖ ≤ 2 J` and `D(X ρ_β X† ‖ ρ_β) ≤ 2 β J` for any single-site unitary on a bounded-strength local lattice Hamiltonian), and the two-arm weak-duality lower bound of Part I display (2.4) are proved unconditionally (with no cited external theorems); **Theorem D (Theorem 8.1, parts (D1), (D2), (D3))**, **Lemmas 8.2 and 8.3**, **Theorem 9.6**, **Corollary 9.7**, **Propositions 9.8–9.9** (deriving the near/far leaf energy split and log-dimension bounds directly from bounded-strength local lattice Hamiltonians in Proposition 9.9), and Barrier B3's entropy identity (for a state `ω` supplied by `CSW12Input`, which assumes its antisymmetric `MN` marginal and its marginal entropies without asserting in Lean that `ω` is the `k`-particle antisymmetric-subspace projector) are proved from cited theorems from Part I and the literature (`GoILocalityInputs`, `GoIDoubledGibbsInputs`, `GoILemma318Input`, `StarMEDEstimate`, Lieb–Ruskai strong subadditivity, Uhlmann's theorem, Junge–Renner–Sutter–Wilde–Winter universal recovery, Winter's continuity bound, and Christandl–Schuch–Winter antisymmetric-state marginals and entropies) passed as theorem inputs (these external inputs are not formalized in Lean).

## What is proved and compared

Two unconditional theorems are compared with `lake comparator` (`RegistryChallenge.lean` against `RegistrySolution.lean`, using `comparator.json`, with no external hypotheses and no custom axioms):

- **Lemma B.2** (`ThermalTriviality.lem_B_2`): for all sufficiently large `m` (`d = 2^(3m)`, `D = d²`, `ε = e^(-m)`), there exists a matrix `V` on `ℂ^d ⊗ ℂ^d` satisfying display (B.1): `‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr(V† V) / D ≥ 1/200`, and `|⟨a ⊗ b | V | c ⊗ e⟩| ≤ √ε / 1000` for all unit vectors `a, b, c, e ∈ ℂ^d`.
- **Proposition B.1** (`ThermalTriviality.prop_B_1_full`, combining `prop_B_1_unconditional` and `prop_B_1_iii_ball`): for all sufficiently large `m`, there exist a full-rank state `ρ` with positive partial transpose on two arms of `m` flag qubits and `3m` register qubits each (`λ_min(ρ) ≥ e^(-c m)`) and one common separable state `S` such that: (ii) `ρ` passes every positive product test `P₁ ⊗ P₂` against `S` up to relative error `√ε / (1 - √ε)`, where `ε = e^(-m)`; (iii) `Tr(ρ Q₀) = Tr(ρ Q₁) = 1` for `Q₀ = I` and the flag tilt `Q₁`; (iv) `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`; and for every `m, x, r`, every operator `O` whose matrix elements vanish between basis words differing at any flag qubit `k` with `|k - x| > r` on either arm (with flag `k` of each arm at coordinate `k`), and every `Q ∈ {Q₀, Q₁, (Q₀ + Q₁)/2}`, `‖R^{±1} O R^{∓1}‖ ≤ e^(2(1 + r)) ‖O‖` where `R = √Q`.

## Additional library results

The library `ThermalTriviality` also proves 38 additional declarations covering Section 8, Section 9, and Appendix B (40 mapped declarations total, all with no custom axioms; full scope in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [WHAT_TO_READ.md](WHAT_TO_READ.md)):

- **Section 8 (Theorem D and Lemmas 8.2–8.3, conditional on cited Part I primitives passed as theorem inputs; these external inputs are not formalized in Lean; in the planar widening geometry the two-contact site count `C_geom (1 + r)²` of Part I, Lemma 2.6 is part of the hypotheses):**
  - **Lemma 8.2** (`lem_8_2`): uniform thermal-mirror exponential moment bound with enlarged-region localization `Uplus` (tail error `C_σ e^(-g) |s|`), proved from `GoILocalityInputs` (standard real-time Lieb–Robinson propagation and Part I Lemma 3.2) including the shell-commutator estimate display (8.1).
  - **Lemma 8.3** (`lem_8_3`): uniform decay-free variance floor `(log Z)''(t) = Var_{γ_t}(A) ≥ c₀ v`, proved from `GoILocalityInputs`.
  - **Theorem D(1), D(2), D(3)** (`thm_D_1`, `thm_D_2`, `thm_D_3`): uniform exponential joint multi-test separability `d_{ρ_U}(F† Q' F) ≤ C e^(-c g)` (with a common on-site Hermitian orthonormal basis `B : SiteBasis d` across sites) for unweighted two-term tilts `(D1)`, filtered two-term tilts `(D2)` across both variance regimes (`v > g` and `v ≤ g`), and general bounded probability mixtures of `k` per-arm commuting generators `(D3)` via Carathéodory finite-mixture reduction, simultaneous arm diagonalization, component-independent localized mirrors, sequential Gaussian Kraus measurements, and Grönwall conjugation bounds; proved from `GoILocalityInputs`, `GoIDoubledGibbsInputs`, and (for `(D1)`–`(D2)`) `GoILemma318Input` passed as theorem inputs.
- **Section 9 and Appendix B results proved without cited external theorems (27 additional library declarations):** three partial forms of Proposition B.1 (`prop_B_1`, which takes the conclusion of Lemma B.2 as a hypothesis, `prop_B_1_unconditional`, and `prop_B_1_iii_ball`), the two-arm weak-duality lower bound in display (2.4) of Part I (`eq_2_4_lower`), Lemmas 9.1(a)–(c) and 9.4 (with monotonicity under Assumption 9.2), the geometric ratio-cell distance inequalities `b_i/33 ≤ dist(x, y)`, `(3/4) g ≤ b_i`, and `g/44 ≤ dist(x, y)` of Remark 9.3 on `ℤ^D`, the closed form and swap test of Barrier B3, Propositions 9.10(a)–(b), 9.11(a)–(b), 9.12(i)–(iii) (item (iii) for `Q` with strictly positive diagonal entries), 9.13(a)–(c) (with the Corollary 9.7 remark), and 9.14 (without their closing discussion remarks), Remark B.3(i), and, for Remark B.3(ii), the numerical binary KL bounds together with `D(X ρ_β X† ‖ ρ_β) = β Tr[ρ_β(X† H X - H)] ≤ 2 β J` proved directly for any single-site unitary `X` on a bounded-strength local lattice Hamiltonian (`maxDegree * strength ≤ J`).
- **Conditional Section 9 and Barrier B3 results (passed as theorem inputs, no custom axioms; these external inputs are not formalized in Lean):**
  - **Theorem 9.6** (under `(P)` and `(P')`), **Corollary 9.7**, and **Proposition 9.8** are proved from Assumption 9.2 (`SeparateFieldComparison`), the star estimate of Part I (`StarMEDEstimate`), and cited theorems from the literature (`StrongSubadditivityInput`: Lieb–Ruskai strong subadditivity, partial-trace data processing for relative entropy, and Löwner operator monotonicity of the logarithm) passed as theorem inputs.
  - **Proposition 9.9** (two-scale criterion, display (9.10) from (9.9) and exponential specialization with `2 n⁻¹` under `e^(-c g) ≤ x₀`) is proved on local lattice leaf Hamiltonians (`LatticeTwoScaleSplit` with bounded-strength bounded-degree `LocalHamiltonian` leaves having nonempty term supports, proving the near/far energy split and both log-dimension bounds directly in Lean) from Assumption 9.2 (`SeparateFieldComparison`), `StarMEDEstimate`, `StrongSubadditivityInput`, and cited theorems from the literature (`TwoScaleExternalInputs`: Uhlmann's extension theorem, Junge–Renner–Sutter–Wilde–Winter universal recovery, Winter's continuity bound for conditional entropy, and Pinsker/purified-distance bounds) passed as theorem inputs.
  - **Barrier B3 entropy identity** (`barrier_B3_cmi`) is proved for a state `ω` supplied by `CSW12Input`, which assumes its antisymmetric `MN` marginal and its marginal entropies as in Christandl–Schuch–Winter (the Lean statement does not itself assert that `ω` is the projector onto the `k`-particle antisymmetric subspace).

## What is not formalized

- The cited external results from Part I and the literature passed as theorem inputs (`GoILocalityInputs`, `GoIDoubledGibbsInputs`, `GoILemma318Input`, `StarMEDEstimate`, `StrongSubadditivityInput`, `TwoScaleExternalInputs`, `CSW12Input`) are not formalized in Lean.
- The strong-duality equality in display (2.4) of Part I, the full localization derivation of Assumption 9.2 in Remark 9.3, identifying `ω` as the `k`-particle antisymmetric-subspace projector in `barrier_B3_cmi`, the event probabilities `p` and `q` and the linking data-processing step `D(X ρ X† ‖ ρ) ≥ d₂(q ‖ p)` for the B.1 state `ρ` in Remark B.3(ii), the unnumbered paragraphs of Barriers B1, B2, and B8, and the closing discussion remarks of Propositions 9.10, 9.11, and 9.14.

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
