-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Hidden-coherence barrier: all product tests pass while a two-term sum fails

Zero-top-level-definition, Mathlib-only standalone statement of **Proposition B.1**
(barrier **B6**) of *Gibbs States Pass Structured Joint Separability Tests; Ten
Barriers Pinpoint What the 2D Reduction Still Needs*.

This statement module imports only Mathlib, introduces zero top-level custom
definitions or interface structures (using ten explicit theorem-local `let`
bindings), and contains one intentional comparison placeholder for Comparator
verification. The companion proof module (`RegistrySolution`) and proof library
(`ThermalTriviality`) discharge the theorem with zero open proofs and only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
proving Lemma B.2 internally via a finite sign-matrix construction rather than
the paper's complex Gaussian random matrix.

For `m : ℕ`, each of the two arms has Hilbert space index type
`arm m := (Fin m → Fin 2) × Fin (2 ^ (3 * m))` (`m` flag qubits and a `3m`-qubit
spectator register). On bipartite operators `Matrix (arm m × arm m) (arm m × arm m) ℂ`:

- `traceNorm X` is the unhalved trace norm `‖X‖₁ = Tr |X|`, defined as the sum
  of the square roots of the eigenvalues of `Xᴴ * X`.
- `‖X‖` (under `Matrix.Norms.L2Operator`) is the operator (spectral) norm.
- `psdSqrt Q := cfc Real.sqrt Q` is the positive semidefinite square root via
  Hermitian functional calculus.
- `sepCone m` is the unnormalized two-arm separable cone (`SEP₊(1 : 2)`): finite
  sums of Kronecker products `A ⊗ₖ B` of positive semidefinite arm operators;
  `sepState m` consists of its trace-one elements.
- `partialTranspose₂ X` is the partial transpose on the second arm,
  `fun p q => X (p.1, q.2) (q.1, p.2)`.
- `sepDist ρ Q := ⨅ σ : {σ // σ ∈ sepCone m}, traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)`
  is the pre-weighting separable distance, with infimum over the unnormalized
  separable cone.
- `flagTilt m` is the diagonal product weight `Q₁` applying
  `diag(e^{-1/2}, e^{1/2})` to each flag qubit of both arms and the identity to
  both registers.

The single compared theorem joins both clauses of Proposition B.1 with
independent quantifiers:

1. **Hidden-coherence counterexample (Proposition B.1(i)–(iv)):** there exists a
   constant `c > 0` such that for all sufficiently large `m`, setting `ε = e^{-m}`,
   there exist a density matrix `ρ` (`ρ ≥ 0`, `Tr ρ = 1`) and one trace-one
   separable state `S` such that:
   - `ρ` is full rank (`ρ ≥ e^{-c m} I`) and has positive partial transpose
     (`(partialTranspose₂ ρ).PosSemidef`);
   - for every pair of positive semidefinite arm operators `P₁, P₂`,
     `‖√(P₁ ⊗ P₂) (ρ - S) √(P₁ ⊗ P₂)‖₁ ≤ (√ε / (1 - √ε)) Tr((P₁ ⊗ P₂) ρ)`;
   - both weights `Q₀ = I` and `Q₁ = flagTilt m` satisfy `Tr(Q₀ ρ) = Tr(Q₁ ρ) = 1`;
   - yet their average `(Q₀ + Q₁) / 2` has pre-weighting separable distance
     `sepDist ρ ((1 / 2) • (I + Q₁)) ≥ 1 / 2000`.
2. **Uniform ball conjugation bound (Proposition B.1(iii)):** for every `m : ℕ`,
   every center `x : ℤ`, every radius `r : ℕ`, every operator `O` whose matrix
   entries vanish between basis words differing at any flag index `k` with
   `|k - x| > r` on either arm (in particular every `O` supported in the ball of
   radius `r` around `x` when flag qubits of each arm lie on a line), and every
   `Q ∈ {I, Q₁, (I + Q₁) / 2}`, setting `R = √Q`, both conjugation directions
   obey `‖R O R⁻¹‖ ≤ e^{2(1 + r)} ‖O‖` and `‖R⁻¹ O R‖ ≤ e^{2(1 + r)} ‖O‖`,
   independently of `m`.

This comparison covers only Proposition B.1 (barrier B6), with Lemma B.2 proved
and used internally. Theorem D, all lattice Gibbs-state claims, all other
barriers in the catalogue, and Remark B.3(ii) remain outside this comparison.
-/

@[expose] public section

namespace HiddenCoherence

open Matrix Filter
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-- Hidden-coherence barrier B6 (Proposition B.1):
1. Asymptotic existence (`c > 0`, `∀ᶠ m in atTop`) of a full-rank PPT state `ρ`
   (`ρ ≥ e^{-c m} I`) and one common trace-one separable state `S` on two arms
   of `m` flag qubits and `3m` register qubits such that every positive product
   test `P₁ ⊗ P₂` passes with relative unhalved trace-norm error
   `≤ √(e^{-m}) / (1 - √(e^{-m}))`, both weights `Q₀ = I` and `Q₁ = flagTilt m`
   are normalized (`Tr(Q₀ ρ) = Tr(Q₁ ρ) = 1`), and yet the pre-weighting
   separable distance (infimum over the unnormalized separable cone) for their
   average `(Q₀ + Q₁) / 2` is at least `1 / 2000`.
2. For all `m : ℕ`, `x : ℤ`, `r : ℕ`, every operator `O` whose nonzero entries
   agree on every flag qubit with `|k - x| > r` on both arms (in particular
   every `O` supported in the ball `|k - x| ≤ r`), and every
   `Q ∈ {I, Q₁, (I + Q₁) / 2}`, both conjugations `√Q O (√Q)⁻¹` and
   `(√Q)⁻¹ O √Q` have operator norm at most `e^{2(1 + r)} ‖O‖`, independently
   of `m`. -/
theorem hidden_coherence_barrier :
    let arm (m : ℕ) : Type := (Fin m → Fin 2) × Fin (2 ^ (3 * m))
    let traceNorm {m : ℕ} (X : Matrix (arm m × arm m) (arm m × arm m) ℂ) : ℝ :=
      ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)
    let psdSqrt {m : ℕ} (Q : Matrix (arm m × arm m) (arm m × arm m) ℂ) :
        Matrix (arm m × arm m) (arm m × arm m) ℂ :=
      cfc Real.sqrt Q
    let isState {m : ℕ} (ρ : Matrix (arm m × arm m) (arm m × arm m) ℂ) : Prop :=
      ρ.PosSemidef ∧ ρ.trace = 1
    let sepCone (m : ℕ) : Set (Matrix (arm m × arm m) (arm m × arm m) ℂ) :=
      (AddSubmonoid.closure
        {X : Matrix (arm m × arm m) (arm m × arm m) ℂ |
          ∃ (A B : Matrix (arm m) (arm m) ℂ),
            A.PosSemidef ∧ B.PosSemidef ∧ X = A ⊗ₖ B} :
        Set (Matrix (arm m × arm m) (arm m × arm m) ℂ))
    let sepState (m : ℕ) : Set (Matrix (arm m × arm m) (arm m × arm m) ℂ) :=
      {σ | σ ∈ sepCone m ∧ σ.trace = 1}
    let partialTranspose₂ {m : ℕ} (X : Matrix (arm m × arm m) (arm m × arm m) ℂ) :
        Matrix (arm m × arm m) (arm m × arm m) ℂ :=
      fun p q => X (p.1, q.2) (q.1, p.2)
    let sepDist {m : ℕ} (ρ Q : Matrix (arm m × arm m) (arm m × arm m) ℂ) : ℝ :=
      ⨅ σ : {σ : Matrix (arm m × arm m) (arm m × arm m) ℂ // σ ∈ sepCone m},
        traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)
    let qubitTilt : Fin 2 → ℝ := ![Real.exp (-(1 / 2)), Real.exp (1 / 2)]
    let flagTilt (m : ℕ) : Matrix (arm m × arm m) (arm m × arm m) ℂ :=
      Matrix.diagonal fun p =>
        (((∏ k : Fin m, qubitTilt (p.1.1 k)) * ∏ k : Fin m, qubitTilt (p.2.1 k) : ℝ) : ℂ)
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ ρ S : Matrix (arm m × arm m) (arm m × arm m) ℂ,
        isState ρ ∧ (ρ - ((Real.exp (-(c * m)) : ℝ) : ℂ) • 1).PosSemidef ∧
        (partialTranspose₂ ρ).PosSemidef ∧
        S ∈ sepState m ∧
        (∀ P₁ P₂ : Matrix (arm m) (arm m) ℂ, P₁.PosSemidef → P₂.PosSemidef →
          traceNorm (psdSqrt (P₁ ⊗ₖ P₂) * (ρ - S) * psdSqrt (P₁ ⊗ₖ P₂)) ≤
            Real.sqrt (Real.exp (-(m : ℝ))) / (1 - Real.sqrt (Real.exp (-(m : ℝ)))) *
              ((P₁ ⊗ₖ P₂) * ρ).trace.re) ∧
        ((1 : Matrix (arm m × arm m) (arm m × arm m) ℂ) * ρ).trace = 1 ∧
        (flagTilt m * ρ).trace = 1 ∧
        (1 / 2000 : ℝ) ≤ sepDist ρ ((1 / 2 : ℂ) • (1 + flagTilt m))) ∧
    (∀ (m : ℕ) (x : ℤ) (r : ℕ)
      (O : Matrix (arm m × arm m) (arm m × arm m) ℂ),
      (∀ p q, O p q ≠ 0 → ∀ k : Fin m, (r : ℤ) < |((k : ℕ) : ℤ) - x| →
        p.1.1 k = q.1.1 k ∧ p.2.1 k = q.2.1 k) →
      ∀ Q : Matrix (arm m × arm m) (arm m × arm m) ℂ,
        (Q = 1 ∨ Q = flagTilt m ∨ Q = (1 / 2 : ℂ) • (1 + flagTilt m)) →
        ‖psdSqrt Q * O * (psdSqrt Q)⁻¹‖ ≤ Real.exp (2 * (1 + r)) * ‖O‖ ∧
          ‖(psdSqrt Q)⁻¹ * O * psdSqrt Q‖ ≤ Real.exp (2 * (1 + r)) * ‖O‖) := by
  sorry

end HiddenCoherence
