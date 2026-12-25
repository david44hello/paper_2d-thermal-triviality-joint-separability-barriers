# What to read

Theorem numbers as in version 4 of the paper.

This folder formalizes in Lean 4 the hidden-coherence barrier (Lemma B.2 and Proposition B.1, items (i)–(iv) including the ball-conjugation bound of item (iii), both compared unconditionally via `RegistryChallenge.lean` and `comparator.json`) together with the Section 9 variational reduction and barrier catalogue results and Remark B.3. Section 8 (Theorem D / Theorem 8.1 and Lemmas 8.2–8.3) is not formalized in this release. No theorem uses a custom Lean axiom: every proved declaration uses only Lean's three standard axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every claim of the paper to its Lean declaration or notes that it is not formalized.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Definitions

- `ThermalTriviality/Defs/Basic.lean`: finite-dimensional complex matrices on bipartite index types `ι × κ`, Kronecker products `A ⊗ₖ B`, unhalved trace norm `traceNorm X = ‖X‖₁`, spectral norm `opNorm X`, Hermitian functional-calculus square root `psdSqrt Q`, density matrices `IsState`, product vectors `prodVec` and matrix elements `prodElem`, separable cone `SepCone ι κ` (`SEP₊(1:2)`) and separable states `SepState ι κ`, partial transpose `partialTranspose₂`, `BlockPositive`, pre-weighting separable distance `sepDist ρ Q`, single-block ratio `PR`, and the hidden-coherence objects `regDim`, `Reg`, `Arm`, `HiddenMatrixBounds`, `HiddenMatrixLemma`.
- `ThermalTriviality/Defs/Examples.lean`: the explicit barrier examples (two-qubit `G` of Proposition 9.10, swap operator `F` and antisymmetric state `ω` of Barrier B3, uniform vector `u` of Proposition 9.14, collider probabilities of Proposition 9.13(b), state `ρ` of Proposition 9.13(c), and flag tilt `Q₁ = flagTilt m` of Proposition B.1).
- `ThermalTriviality/Defs/QuantumInfo.lean`: partial traces `partialTraceLeft` / `partialTraceRight`, von Neumann entropy `vonNeumannEntropy`, quantum relative entropy `quantumRelativeEntropy`, quantum mutual information `mutualInfo`, conditional mutual information `condMutualInfo`, CPTP maps `CPTPMap`, purified distance `purifiedDistance`, and Gibbs states `gibbsState`.
- `ThermalTriviality/Defs/Variational.lean`: Section 9 variational geometry `VariationalGeometry`, `LabelledTrial`, `FlaggedLabelledTrial`, `HubLabelledTrial`, prefix conditions `(P)` (`SatisfiesPrefixP`) and `(P')` (`SatisfiesStrongPrefixP`), `TwoScaleSplit`, `LeafEnergySplit`, and the named hypothesis structures `SeparateFieldComparison` (Assumption 9.2), `StarMEDEstimate` (Part I star estimate), `StrongSubadditivityInput`, `TwoScaleExternalInputs`, and `CSW12Input`.
- `ThermalTriviality/Defs/Consistency.lean`: concrete non-empty finite-dimensional instances (including a nontrivial 2-collar qubit geometry `qubitVarGeom`) showing that the Section 9 geometry, trial, split, and comparison structures are jointly satisfiable.
- `RegistryChallenge.lean`: self-contained Mathlib-only statement file defining the objects needed for the two compared unconditional theorems `ThermalTriviality.lem_B_2` and `ThermalTriviality.prop_B_1_full`.

## Compared theorems (unconditional)

- **Lemma B.2** (`ThermalTriviality.lem_B_2`, proved in `Proofs/HiddenMatrix.lean`): for all sufficiently large `m` (`d = 2^(3m)`, `D = d²`, `ε = e^(-m)`), there exists `V` on `ℂ^d ⊗ ℂ^d` satisfying display (B.1): `‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr(V† V)/D ≥ 1/200`, and `|⟨a ⊗ b | V | c ⊗ e⟩| ≤ √ε / 1000` for all unit vectors `a, b, c, e`.
- **Proposition B.1** (`ThermalTriviality.prop_B_1_full`, combining `prop_B_1_unconditional` and `prop_B_1_iii_ball`, proved in `Proofs/Hidden.lean` and `Proofs/HiddenBall.lean`): for all sufficiently large `m`, there exist a full-rank PPT state `ρ` (`λ_min(ρ) ≥ e^(-c m)`) and a common separable state `S` on two arms of `m` flag qubits and `3m` register qubits each such that: (ii) `‖√P (ρ - S) √P‖₁ ≤ √ε / (1 - √ε) Tr(P ρ)` for every positive product operator `P = P₁ ⊗ P₂`; (iii) `Tr(ρ Q₀) = Tr(ρ Q₁) = 1` for `Q₀ = I` and `Q₁ = flagTilt m`; (iv) `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`; and for every `m, x, r`, every operator `O` whose entries vanish between basis words differing at any flag `k` with `|k - x| > r` on either arm (with flag `k` of each arm at coordinate `k`), and every `Q ∈ {Q₀, Q₁, (Q₀ + Q₁)/2}`, `‖R^{±1} O R^{∓1}‖ ≤ e^(2(1 + r)) ‖O‖` where `R = √Q`.

## Additional library theorems

### Unconditional

- **Display (2.4), lower bound** (`eq_2_4_lower`, `Proofs/Duality.lean`): for Hermitian `ρ`, positive definite `Q`, and block-positive `W` with `-Q ≤ W ≤ Q`, `d_ρ(Q) ≥ -Tr(ρ W)`.
- **Lemma 9.1(a)–(c)** (`lem_9_1_a`, `lem_9_1_bc`, `Proofs/WitnessAndDuality.lean`): witness insertion lower bound and exact dual characterization of `log Z(H_+) - log Z(H_-)`.
- **Remark 9.3, numerical inequality** (`rem_9_3_ratio_dist`, `Proofs/WitnessAndDuality.lean`): the real-number inequality `b_i / 33 ≥ g / 44` from the printed ratio bounds (plain real parameters; no lattice geometry encoded).
- **Lemma 9.4** (`lem_9_4`, `lem_9_4_mono`, `Proofs/WitnessAndDuality.lean`): marginal-constrained free entropy identity and monotonicity (under Assumption 9.2, `SeparateFieldComparison`, as printed in Lemma 9.4; no cited external theorem).
- **Barrier B3, closed form and swap test** (`barrier_B3_formula`, `barrier_B3_swap`, `Proofs/Arithmetic.lean`, `Proofs/SwapBranch.lean`): closed-form identity `2 log(1 + 2/d) → 0` for even `d ≥ 2`, `k = d/2 + 1`, and `‖ω - σ‖₁ ≥ 1` for every separable `σ`.
- **Proposition 9.10(a)–(b)** (`prop_9_10_a`, `prop_9_10_a_fails`, `prop_9_10_a_scalar`, `prop_9_10_b`, `Proofs/RelApprox.lean`): failure of two-sided relative approximation when `ε = o(η²)`, scalar regime, and upper bound `Tr J ≤ 3 M ε / η`.
- **Proposition 9.11(a)–(b)** (`prop_9_11_a`, `prop_9_11_b`, `Proofs/BarrierB5.lean`): rewriting a sum of product weights as a product weight with a GHZ/cat-state resource, and trace-norm distance `1` from the separable cone.
- **Proposition 9.12(i)–(iii)** (`prop_9_12_i`, `prop_9_12_ii`, `prop_9_12_iii`, `Proofs/SingleBlock.lean`): single-block ratio `PR ≤ 1` for separable operators, invariance under diagonal product congruences, and `d_ρ(Q) ≥ 2(√PR_ρ - 1) x`.
- **Proposition 9.13(a)–(c) and Corollary 9.7 remark** (`prop_9_13_a`, `prop_9_13_b`, `prop_9_13_c`, `prop_9_13_c_cor_9_7_remark`, `Proofs/BarrierFragments.lean`, `Proofs/Arithmetic.lean`, `Proofs/SwapBranch.lean`): recovered-label counterexample, collider law `(9, 11, 11, 9)/40` with Shannon entropy `1.9928 < 2` bits, trace-distance vs separable-weight bound `q ≤ 3δ/(4a²)`, and the Corollary 9.7 penalty calculation.
- **Proposition 9.14** (`prop_9_14`, `Proofs/Arithmetic.lean`): entrywise nonnegative `V` with `‖V‖ ≤ 1` satisfies `⟨u ⊗ u | V | u ⊗ u⟩ ≥ ‖V‖₂² / d²`.
- **Remark B.3(i)–(ii)** (`rem_B_3_i`, `rem_B_3_ii`, `Proofs/Hidden.lean`, `Proofs/BarrierFragments.lean`): `Tr(V† V)/D ≤ D ε / 10⁶`, numerical binary KL bounds, and the local-Gibbs unitary relative-entropy bound `D(U ρ U† ‖ ρ) ≤ 2 β J`.

### Conditional on named hypotheses (theorem parameters)

- **Theorem 9.6** (`thm_9_6_prefixP`, `thm_9_6_strongPrefixP`, `Proofs/Theorem96.lean`), **Corollary 9.7** (`cor_9_7`, `Proofs/VariationalComparison.lean`), and **Proposition 9.8** (`prop_9_8`, `Proofs/VariationalComparison.lean`): proved from `SeparateFieldComparison` (Assumption 9.2), `StarMEDEstimate` (Part I star estimate), and `StrongSubadditivityInput` (Lieb–Ruskai strong subadditivity, CPTP data processing for relative entropy, and Löwner operator monotonicity of `log`).
- **Proposition 9.9** (`prop_9_9`, `Proofs/TwoScale.lean`): proved from `SeparateFieldComparison`, `StarMEDEstimate`, `StrongSubadditivityInput`, `LeafEnergySplit` (decomposition of each leaf Hamiltonian into near and far bounded parts), and `TwoScaleExternalInputs` (Uhlmann extension, JRSWW universal recovery, Winter's continuity bound for conditional entropy, and Pinsker/purified-distance inequalities).
- **Barrier B3 entropy identity** (`barrier_B3_cmi`, `Proofs/BarrierFragments.lean`): proved from `CSW12Input` (the cited marginal entropies of the `k`-particle antisymmetric state).

## Not formalized

- **Section 8 (Theorem D / Theorem 8.1, display (8.1), Lemmas 8.2–8.3):** not formalized in this release.
- The strong-duality equality in display (2.4) of Part I; the linking data-processing step `D(X ρ X† ‖ ρ) ≥ d₂(q ‖ p)` for the B.1 state `ρ` in Remark B.3(ii); the unnumbered paragraphs of Barriers B1, B2, and B8; and the closing discussion remarks of Propositions 9.10, 9.11, and 9.14.

## Alternate proof routes

- **Lemma B.2:** the printed proof uses an independent complex Gaussian matrix; Lean constructs a matrix `V` of signs `±1/(14 d)` so that `Tr(V† V)/D = 1/196 ≥ 1/200` holds deterministically, and proves existence via `cosh` moment bounds and a union bound over `1/8`-nets of size at most `17^(2N)`. The statement proved is identical to display (B.1).
- **Proposition B.1(ii):** Lean bounds the cross term by completing the square instead of Hölder's inequality.
- **Proposition B.1(iii):** Lean fixes flag `k` of both arms at coordinate `k` along the line and proves the bound `e^(2(1+r))` for every matrix `O` whose entries vanish between basis words differing at a flag `k` with `|k - x| > r` on either arm (which contains every operator supported in the ball).

## Verification checks

- **Lean 4 (`lake build` and `scripts/check.sh`):** builds every module in Lean 4.35.0 against pinned Mathlib v4.35.0, verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean files for forbidden constructs (`sorry` permitted only in `RegistryChallenge.lean`), and verifies `#print axioms` against the mapped declarations in `CLAIM_MAP.tsv`.
- **`lake comparator`:** builds `RegistryChallenge` and `RegistrySolution` independently and verifies that `ThermalTriviality.lem_B_2` and `ThermalTriviality.prop_B_1_full` match the challenge statements with no unpermitted axioms.
- **`nanoda`:** independent proof checker verifying the exported proof terms of `lem_B_2` and `prop_B_1_full` (run both via `lake comparator` with `enable_nanoda: true` and standalone).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
