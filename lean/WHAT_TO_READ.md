# What to read

This folder proves in Lean 4 selected finite-dimensional results of the paper: the two-arm lower bound in display (2.4) of the companion paper (Part I) for the pre-weighting separable distance, the closed form and the swap test of the antisymmetric-state barrier B3 of Section 9.5, Propositions 9.10, 9.12, 9.13(b)(c) and 9.14 of the barrier catalogue, Remark B.3(i), Lemma B.2, and Proposition B.1 (hidden coherence, the construction behind Barrier B6), whose matrix clauses and ball bound are proved. The paper's main theorem, Theorem D, concerns Gibbs states of local Hamiltonians on lattices; these Gibbs states and quantum entropies are outside the formalization, and Theorem D is not formalized. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`ThermalTriviality/Defs/Basic.lean`. Operators on two arms with finite index types `ι` and `κ` are complex matrices indexed by `ι × κ`; `A ⊗ₖ B` is the Kronecker (tensor) product.

- `traceNorm X` is the unhalved trace norm `‖X‖₁ = Tr |X|`, the sum of the singular values of `X` (the square roots of the eigenvalues of `Xᴴ X`). `opNorm X` is the operator norm, the norm of `X` as a map between Euclidean spaces. `psdSqrt Q` is the square root of a positive semidefinite matrix by the functional calculus.
- `SepCone ι κ` is the cone of separable operators: finite sums of products `A ⊗ B` of positive semidefinite matrices. In finite dimensions this cone is closed, so it is the paper's `SEP₊(1 : 2)`. `SepState ι κ` are its elements of trace one.
- `partialTranspose₂ X` is the partial transpose on the second arm. `BlockPositive W` says that `W` is Hermitian and `Tr (W σ) ≥ 0` for every separable `σ`.
- `sepDist ρ Q` is the pre-weighting separable distance of Definition 2.4 of Part I, `d_ρ(Q) = inf_σ ‖√Q (ρ - σ) √Q‖₁` over the separable cone.
- `PR ρ s₁ s₁' s₂ s₂'` is the single-block ratio `|⟨s|ρ|s'⟩|² / (ρ(s₁s₂') ρ(s₁'s₂))` of Proposition 9.12.
- `HiddenMatrixBounds m V` is display (B.1), the conclusion of Lemma B.2 for `d = 2^(3m)`, `D = d²` and `ε = e^(-m)`: `‖V‖ ≤ 1`, `‖V^(T₂)‖ ≤ 1`, `Tr (V† V)/D ≥ 1/200`, and every matrix element `⟨a ⊗ b| V |c ⊗ e⟩` between unit product vectors has modulus at most `√ε/1000`. `HiddenMatrixLemma` says that such a `V` exists for all sufficiently large `m`.

`ThermalTriviality/Defs/Examples.lean` writes out the paper's explicit examples: the two-qubit operators `G` of Proposition 9.10 and the state `ρ = (1 - δ)|ψ⟩⟨ψ| + δ I/4` of Proposition 9.13(c); the swap operator `F` and the normalized antisymmetric projector `ω = (I - F)/(d² - d)` of Barrier B3; the uniform vector `u` of Proposition 9.14; the collider labels of Proposition 9.13(b); and the flag tilt `Q₁` of Proposition B.1, `diag(e^(-1/2), e^(1/2))` on each flag qubit and the identity on the registers.

## Proved

Each item names the theorem, what it assumes, and what it proves.

- **Display (2.4), lower bound** (`eq_2_4_lower`): for a Hermitian `ρ`, a positive definite `Q` and a block-positive `W` with `-Q ≤ W ≤ Q`, `d_ρ(Q) ≥ -Tr (ρ W)`. Stated for two arms, this is the half of (2.4) that the paper's two-arm lower bounds use.
- **Barrier B3, closed form** (`barrier_B3_formula`): for even `d ≥ 2` and `k = d/2 + 1`, `log (C(d,k-1)² / (C(d,k-2) C(d,k))) = log (k(d-k+2)/((k-1)(d-k+1))) = 2 log (1 + 2/d)`, which tends to `0`.
- **Barrier B3, swap test** (`barrier_B3_swap`): separable operators have nonnegative swap expectation; `ω` is a state with swap expectation `-1`; so the unhalved trace norm `‖ω - σ‖₁` is at least `1` for every separable state `σ`. That `ω` is the two-particle marginal of the `k`-particle antisymmetric state, and its entropy identity, are not formalized.
- **Proposition 9.10(a)** (`prop_9_10_a`): if a separable `J` satisfies `(1 - δ) G ≤ J ≤ (1 + δ) G` with `0 ≤ δ < 1`, then `(1 - δ) η/2 - δ ε ≤ √((1 + δ)² (1 + ε) ε)`, for `η, ε ≥ 0`. `prop_9_10_a_fails`: for fixed `0 ≤ δ < 1` there is `c > 0` such that no such `J` exists once `0 < η ≤ 1` and `0 ≤ ε ≤ c η²`. `prop_9_10_a_scalar`: if `1 - δ ≤ ε/(1 + ε)`, `0 ≤ η ≤ 1` and `ε, δ ≥ 0`, then `J = ε I` works.
- **Proposition 9.10(b)** (`prop_9_10_b`): for `0 < η ≤ 1/2` and `0 < ε ≤ 1/4`, every separable `J ≤ M G` has `Tr J ≤ 3 M ε/η`.
- **Proposition 9.12** (`prop_9_12_i`, `prop_9_12_ii`, `prop_9_12_iii`): for `s₁ ≠ s₁'`, `s₂ ≠ s₂'` and positive crossed diagonal entries `γ₁ = ρ(s₁s₂')`, `γ₂ = ρ(s₁'s₂)`: separable operators have `PR ≤ 1`; `PR` is invariant under invertible diagonal product congruences; and for a positive semidefinite `ρ` and `Q` diagonal with positive entries `q`, `d_ρ(Q) ≥ 2 (√PR_ρ - 1) x` for every `x` with `0 ≤ x ≤ min {q(s₁s₂') γ₁, q(s₁'s₂) γ₂, √(q(s) q(s') γ₁ γ₂)}`.
- **Proposition 9.13(b)** (`prop_9_13_b`): the product replacement gives the law `(9, 11, 11, 9)/40`, whose Shannon entropy is below 2 bits and equals `1.9928` to four decimal places.
- **Proposition 9.13(c)** (`prop_9_13_c`): for `0 < a < 1/√2` and `0 ≤ δ ≤ 1`, `‖ρ - |00⟩⟨00|‖₁ ≤ 2a + 2δ`, yet every separable state `σ` with `q σ ≤ ρ` has `q ≤ 3δ/(4a²)`.
- **Proposition 9.14** (`prop_9_14`): an entrywise nonnegative `V` with `‖V‖ ≤ 1` has `⟨u ⊗ u| V |u ⊗ u⟩ ≥ ‖V‖₂²/d²`.
- **Lemma B.2** (`lem_B_2`): for all sufficiently large `m`, a matrix `V` with the bounds (B.1) exists (`HiddenMatrixLemma`).
- **Proposition B.1** (`prop_B_1_unconditional`, no hypothesis; `prop_B_1` is the deduction from the conclusion of Lemma B.2). Proves: there is `c > 0` such that for every sufficiently large `m`, with `ε = e^(-m)`, there are a state `ρ` on two arms of `m` flag qubits and `3m` register qubits each and a separable state `S` with (i) `ρ ≥ e^(-cm) I` and positive partial transpose; (ii) `‖√P (ρ - S) √P‖₁ ≤ √ε/(1 - √ε) Tr (P ρ)` for every positive product operator `P = P₁ ⊗ P₂`; (iii) `Tr (ρ Q₀) = Tr (ρ Q₁) = 1` for `Q₀ = I` and the flag tilt `Q₁`; (iv) `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`.
- **Proposition B.1(iii), ball bound** (`prop_B_1_iii_ball`): place flag `k` of each arm at the point `k` of a line. For every center `x`, radius `r` and every `O` whose entries vanish between basis words that differ at a flag `k` with `|k - x| > r` on either line (in particular every `O` supported in the ball), each of `Q₀`, `Q₁` and `(Q₀ + Q₁)/2` gives `‖R^{±1} O R^{∓1}‖ ≤ e^(2(1 + r)) ‖O‖` with `R = √Q`, a bound independent of `m`.
- **Remark B.3(i)** (`rem_B_3_i`): the bound `√ε/1000` on product matrix elements forces `Tr (V† V)/D ≤ D ε/10⁶`.

## Taken as given

Nothing beyond Mathlib: no theorem takes a cited result or an unproved claim of the paper as a hypothesis.

## Not formalized

Theorem D (Theorem 8.1) and the lemmas of Section 8; the equality in display (2.4) of Part I; Lemma 9.1 to Proposition 9.9; the entropy identity of Barrier B3; Proposition 9.11; Proposition 9.13(a); Remark B.3(ii). CLAIM_MAP.tsv lists them with the reasons.

## Other routes

- Lemma B.2: the paper takes a matrix of independent complex Gaussian entries. Lean takes a matrix `V` of signs `±1/(14d)`, so that `Tr (V† V)/D = 1/196` exactly, and shows by counting sign matrices that some choice meets the other three bounds: each bilinear form in the signs is bounded through `cosh` moment bounds, and a union bound runs over `1/8`-nets of the unit spheres of size at most `17^(2N)` in complex dimension `N`. The net bound adapts Mathlib's `Besicovitch.card_le_of_separated`.
- Proposition B.1(ii): Lean bounds the cross term by completing a square in place of the Hölder inequality.
- Several statements hold with fewer hypotheses than they carry: `δ < 1` is not used in `prop_9_10_a` itself (`prop_9_10_a_fails` needs it); `ε ≤ 1/4` and `0 < ε` are not used in Proposition 9.10(b); `s₁ ≠ s₁'` and `s₂ ≠ s₂'` are not used in Proposition 9.12, first item; and in Barrier B3 the bound `‖ω - σ‖₁ ≥ 1` holds for every separable `σ`, not only for states.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 18 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed every module of the compiled library. All six checker runs on the full declaration export passed: Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron and the bundled NanoDa. The bundled NanoDa reported one diagnostic while printing the axioms and no type-checking error.

`lake comparator` accepted all 18 statements in standard and `--paranoid` modes, with NanoDa 0.4.32. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
