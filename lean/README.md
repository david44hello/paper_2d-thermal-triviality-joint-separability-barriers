# Lean proofs: finite-dimensional results on thermal triviality in two-dimensional quantum lattice systems

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-thermal-triviality-joint-separability-barriers).

Lean 4 proves, with Lean's three standard axioms only and no custom axioms, selected finite-dimensional results of the paper:

- **Proposition B.1** (hidden coherence, behind Barrier B6): a full-rank state with positive partial transpose on two arms that passes every positive product test against one common separable state, yet has pre-weighting separable distance at least `1/2000` for the two-term weight `(Q₀ + Q₁)/2`; with its ball bound, and **Lemma B.2**, the matrix with small product matrix elements on which it rests.
- **Propositions 9.10, 9.12, 9.13(b)(c) and 9.14** and the closed form and swap test of the antisymmetric-state barrier **B3** of the barrier catalogue in Section 9.5.
- The two-arm lower bound in **display (2.4)** of the companion paper (Part I) for the pre-weighting separable distance, and **Remark B.3(i)**.

The paper's main theorem, Theorem D, concerns Gibbs states of local Hamiltonians on lattices, which are outside the formalization, so Theorem D is not formalized. What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 18 distinct declarations across 18 mapped rows (6 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
