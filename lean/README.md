# Hidden-coherence barrier for two-arm product-test separability

The [single compared theorem](RegistryChallenge.lean) proves Proposition B.1 (barrier B6) on two arms of `m` flag qubits and `3m` register qubits: there exists a single `c > 0` such that for all sufficiently large `m` (`ε = e^{-m}`), there exist a full-rank PPT state `ρ` (`ρ ≥ e^{-c m} I`) and one common trace-one separable state `S` such that every positive product test `P₁ ⊗ P₂` passes with unhalved trace-norm error at most `(√ε / (1 − √ε)) Tr((P₁ ⊗ P₂) ρ)` and both weights `Q₀ = I` and flag tilt `Q₁` satisfy `Tr(Q₀ ρ) = Tr(Q₁ ρ) = 1`, yet the unnormalized-cone pre-weighting separable distance satisfies `d_ρ((Q₀ + Q₁) / 2) ≥ 1/2000`; and for every `m`, `x`, `r`, and operator `O` whose nonzero entries agree on every flag qubit with `|k − x| > r` on both arms, both conjugations `√Q O (√Q)⁻¹` and `(√Q)⁻¹ O √Q` have spectral operator norm at most `e^{2(1 + r)} ‖O‖` for `Q ∈ {I, Q₁, (I + Q₁) / 2}`, formalizing [Proposition B.1](https://doi.org/10.5281/zenodo.25371891) (public `v3` TeX lines 871–878, 1004–1016, and 1048–1095) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib, introduces zero top-level custom definitions (ten explicit theorem-local `let` bindings) and zero custom interface structures, and contains one intentional comparison placeholder. The [proof](RegistrySolution.lean) imports the same seven Mathlib modules publicly and privately imports only `ThermalTriviality.Proofs.Hidden`, `ThermalTriviality.Proofs.HiddenMatrix` (which proves Lemma B.2 internally via sign matrices), and `ThermalTriviality.Proofs.HiddenBall`, with zero open proofs and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [guide](WHAT_TO_READ.md) explains the sign-matrix proof architecture and verification checks, and links the [3 mapped declarations](CLAIM_MAP.tsv). Theorem D, all lattice Gibbs-state claims, all other barriers, and Remark B.3(ii) remain outside this comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3, and GNU coreutils. From this directory run

```bash
bash scripts/check.sh
```

The first run downloads pinned Mathlib artifacts if not already cached. The independent statement module has one intentional comparison placeholder warning; `RegistrySolution` and its B6 proof dependencies compile with zero warnings and zero open proofs (the full `ThermalTriviality` build has zero open proofs and two inherited unused-variable linter warnings in the non-compared `SingleBlock.lean`). The command checks frozen hashes, scans all Lean files, and verifies axiom dependencies for all 3 mapped declarations, ending with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` (and `lake comparator --paranoid`) in this directory to compare `RegistrySolution` against `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
