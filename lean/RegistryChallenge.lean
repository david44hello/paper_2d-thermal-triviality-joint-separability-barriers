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
# Registry Challenge: Hidden-Coherence Barrier (Proposition B.1 & Lemma B.2)

Self-contained Mathlib-only statement file for independent verification with `lake comparator`
against `RegistrySolution` (which re-exports the library `ThermalTriviality`).

Compared theorems (both unconditional, using Lean's three standard axioms only):
* `ThermalTriviality.lem_B_2` — **Lemma B.2**: for all sufficiently large `m` (`d = 2^(3m)`,
  `D = d²`, `ε = e^{-m}`), there exists a matrix `V` on `ℂ^d ⊗ ℂ^d` with `‖V‖ ≤ 1`,
  `‖V^{T₂}‖ ≤ 1`, `Tr(V† V) / D ≥ 1/200`, and `|⟨a ⊗ b| V |c ⊗ e⟩| ≤ √ε / 1000` for all unit
  vectors `a, b, c, e`.
* `ThermalTriviality.prop_B_1_full` — **Proposition B.1** (items (i)–(iv) complete, including the
  `m`-independent ball-conjugation bound (2.5) of item (iii)): for all sufficiently large `m`, a
  full-rank PPT state `ρ` on two arms of `m` flag qubits and `3m` register qubits each passes
  every positive product test `P₁ ⊗ P₂` against one common separable state `S` up to relative
  error `√ε / (1 - √ε)`, satisfies `Tr(ρ Q₀) = Tr(ρ Q₁) = 1` with `Q₀ = I`, `Q₁ = flagTilt m`,
  has pre-weighting separable distance `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`, and `Q₀`, `Q₁`, `(Q₀ + Q₁)/2`
  satisfy the ball-conjugation bound `‖R^{±1} O R^{∓1}‖ ≤ e^{2(1 + r)} ‖O‖` for every operator
  `O` whose matrix elements vanish between basis words differing at any flag qubit `k` with
  `|k - x| > r` on either arm (where flag `k` of each arm lies at coordinate `k`).

Additional Section 9 and Appendix B theorems (including Lemmas 9.1 and 9.4, Propositions
9.10–9.14, Barrier B3, Remark B.3(i)–(ii), and—from Assumption 9.2, the star estimate of Part I,
and cited entropy/recovery theorems taken as hypotheses—Theorem 9.6, Corollary 9.7, and
Propositions 9.8–9.9) are proved in the `ThermalTriviality` library and documented in
`lean/README.md`, `CLAIM_MAP.tsv`, and `WHAT_TO_READ.md`.
-/

@[expose] public section

open Matrix Filter
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unhalved trace norm `‖X‖₁ = Tr |X|`: the sum of the singular values of `X`, that is, of
the square roots of the eigenvalues of `Xᴴ X`. -/
noncomputable def traceNorm (X : Matrix n n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)

open scoped Matrix.Norms.L2Operator in
/-- The operator (spectral) norm: the norm of `X` as a linear map between Euclidean spaces. -/
noncomputable def opNorm {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m n ℂ) : ℝ :=
  ‖X‖

/-- The square root of a positive semidefinite matrix, by the functional calculus of Hermitian
matrices (it applies `Real.sqrt` to the eigenvalues). -/
noncomputable def psdSqrt (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.sqrt Q

/-- A density matrix: positive semidefinite with trace one. -/
def IsState (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector. -/
def IsUnitVec (v : n → ℂ) : Prop :=
  ∑ i, Complex.normSq (v i) = 1

end Norms

section Bipartite

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The product vector `a ⊗ b`. -/
def prodVec (a : ι → ℂ) (b : κ → ℂ) : ι × κ → ℂ :=
  fun p => a p.1 * b p.2

/-- The matrix element `⟨a ⊗ b| X |c ⊗ e⟩`. -/
def prodElem (X : Matrix (ι × κ) (ι × κ) ℂ) (a : ι → ℂ) (b : κ → ℂ) (c : ι → ℂ) (e : κ → ℂ) :
    ℂ :=
  star (prodVec a b) ⬝ᵥ (X *ᵥ prodVec c e)

/-- Products `A ⊗ B` of positive semidefinite matrices on the two arms. -/
def productPSD (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  {X | ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), A.PosSemidef ∧ B.PosSemidef ∧ X = A ⊗ₖ B}

/-- The separable cone `SEP₊(1 : 2)`: finite sums of products of positive semidefinite matrices. -/
def SepCone (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  (AddSubmonoid.closure (productPSD ι κ) : Set (Matrix (ι × κ) (ι × κ) ℂ))

/-- Separable states: trace-one elements of the separable cone. -/
def SepState (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  {σ | σ ∈ SepCone ι κ ∧ σ.trace = 1}

/-- The partial transpose on the second arm: `(A ⊗ B)^{T₂} = A ⊗ Bᵀ`. -/
def partialTranspose₂ (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun p q => X (p.1, q.2) (q.1, p.2)

/-- The pre-weighting separable distance `d_ρ(Q) = inf_{σ ∈ SEP₊} ‖√Q (ρ - σ) √Q‖₁`
(the infimum runs over the separable cone, not normalized to trace one). -/
noncomputable def sepDist (ρ Q : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  ⨅ σ : {σ : Matrix (ι × κ) (ι × κ) ℂ // σ ∈ SepCone ι κ},
    traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)

end Bipartite

section Hidden

/-- The register dimension `d = 2 ^ (3 m)` of the hidden-coherence construction. -/
abbrev regDim (m : ℕ) : ℕ := 2 ^ (3 * m)

/-- The register `ℂ^d`, `d = 2 ^ (3 m)`. -/
abbrev Reg (m : ℕ) : Type := Fin (regDim m)

/-- One arm of the hidden-coherence construction: `m` flag qubits and a register `ℂ^d`. -/
abbrev Arm (m : ℕ) : Type := (Fin m → Fin 2) × Reg m

/-- The conclusion of the hidden-coherence matrix lemma, display (B.1), for `d = 2 ^ (3 m)`,
`D = d²` and `ε = e^{-m}`: `‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr (V† V) / D ≥ 1/200`, and every product
matrix element `⟨a ⊗ b| V |c ⊗ e⟩` with unit vectors has modulus at most `√ε / 1000`. -/
def HiddenMatrixBounds (m : ℕ) (V : Matrix (Reg m × Reg m) (Reg m × Reg m) ℂ) : Prop :=
  opNorm V ≤ 1 ∧ opNorm (partialTranspose₂ V) ≤ 1 ∧
    (1 / 200 : ℝ) ≤ (Vᴴ * V).trace.re / ((regDim m : ℝ) ^ 2) ∧
    ∀ a b c e : Reg m → ℂ, IsUnitVec a → IsUnitVec b → IsUnitVec c → IsUnitVec e →
      ‖prodElem V a b c e‖ ≤ Real.sqrt (Real.exp (-(m : ℝ))) / 1000

/-- The hidden-coherence matrix lemma: for all sufficiently large `m` a matrix with the bounds
(B.1) exists. -/
def HiddenMatrixLemma : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∃ V : Matrix (Reg m × Reg m) (Reg m × Reg m) ℂ, HiddenMatrixBounds m V

/-- The single flag-qubit factor `diag(e^{-1/2}, e^{1/2})`, as its diagonal. -/
noncomputable def qubitTilt : Fin 2 → ℝ :=
  ![Real.exp (-(1 / 2)), Real.exp (1 / 2)]

/-- The flag tilt `Q₁`: the product of `diag(e^{-1/2}, e^{1/2})` over the flag qubits of both arms,
with the identity on the registers. -/
noncomputable def flagTilt (m : ℕ) : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ :=
  diagonal fun p => (((∏ k, qubitTilt (p.1.1 k)) * ∏ k, qubitTilt (p.2.1 k) : ℝ) : ℂ)

end Hidden

section ComparedTheorems

/-- Lemma B.2 (hidden-coherence matrix): for all sufficiently large `m`, with `d = 2^(3m)`,
`D = d²` and `ε = e^{-m}`, there is a matrix `V` on `ℂ^d ⊗ ℂ^d` satisfying the bounds (B.1):
`‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr (V† V) / D ≥ 1/200`, and `|⟨a ⊗ b| V |c ⊗ e⟩| ≤ √ε / 1000`
for all unit vectors `a, b, c, e`. -/
theorem lem_B_2 : HiddenMatrixLemma := by
  sorry

/-- Proposition B.1 (hidden coherence, complete unconditional statement): combines all clauses
(i)–(iv) — full-rank PPT state `ρ`, common separable state `S` passing every positive product test
with error `√ε / (1 - √ε) Tr(P ρ)`, normalized weights `Q₀ = I` and `Q₁ = flagTilt m`, separable
distance lower bound `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`, and the `m`-independent ball-conjugation bound
(2.5) for `Q₀`, `Q₁`, and `(Q₀ + Q₁)/2` — with no external hypothesis (Lemma B.2 proved). -/
theorem prop_B_1_full :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ ρ S : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ,
        IsState ρ ∧ (ρ - ((Real.exp (-(c * m)) : ℝ) : ℂ) • 1).PosSemidef ∧
        (partialTranspose₂ ρ).PosSemidef ∧
        S ∈ SepState (Arm m) (Arm m) ∧
        (∀ P₁ P₂ : Matrix (Arm m) (Arm m) ℂ, P₁.PosSemidef → P₂.PosSemidef →
          traceNorm (psdSqrt (P₁ ⊗ₖ P₂) * (ρ - S) * psdSqrt (P₁ ⊗ₖ P₂)) ≤
            Real.sqrt (Real.exp (-(m : ℝ))) / (1 - Real.sqrt (Real.exp (-(m : ℝ)))) *
              ((P₁ ⊗ₖ P₂) * ρ).trace.re) ∧
        ((1 : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ) * ρ).trace = 1 ∧
        (flagTilt m * ρ).trace = 1 ∧
        (1 / 2000 : ℝ) ≤ sepDist ρ ((1 / 2 : ℂ) • (1 + flagTilt m))) ∧
    (∀ (m : ℕ) (x : ℤ) (r : ℕ)
      (O : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ),
      (∀ p q, O p q ≠ 0 → ∀ k : Fin m, (r : ℤ) < |((k : ℕ) : ℤ) - x| →
        p.1.1 k = q.1.1 k ∧ p.2.1 k = q.2.1 k) →
      ∀ (Q : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ),
      (Q = 1 ∨ Q = flagTilt m ∨ Q = (1 / 2 : ℂ) • (1 + flagTilt m)) →
      opNorm (psdSqrt Q * O * (psdSqrt Q)⁻¹) ≤ Real.exp (2 * (1 + r)) * opNorm O ∧
        opNorm ((psdSqrt Q)⁻¹ * O * psdSqrt Q) ≤ Real.exp (2 * (1 + r)) * opNorm O) := by
  sorry

end ComparedTheorems

end ThermalTriviality
