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
# Finite-dimensional objects of the barrier results

Two arms carry finite index types `ι` and `κ`; operators on the joint system are complex matrices
indexed by `ι × κ`, and `A ⊗ₖ B` is the Kronecker (tensor) product.

* `traceNorm X` is the unhalved trace norm `‖X‖₁ = Tr |X|`, the sum of the singular values of `X`.
* `opNorm X` is the operator (spectral) norm.
* `psdSqrt Q` is the square root of a positive semidefinite matrix, by the functional calculus.
* `SepCone ι κ` is the cone of unnormalized separable operators: finite sums of products `A ⊗ B`
  of positive semidefinite matrices. `SepState ι κ` are its trace-one elements.
* `partialTranspose₂ X` is the partial transpose on the second arm.
* `BlockPositive W`: `W` is Hermitian and `Tr (W σ) ≥ 0` for every separable `σ`.
* `sepDist ρ Q` is the pre-weighting separable distance
  `d_ρ(Q) = inf_{σ ∈ SEP₊} ‖√Q (ρ - σ) √Q‖₁`.
* `PR ρ s₁ s₁' s₂ s₂'` is the single-block ratio `|⟨s|ρ|s'⟩|² / (ρ(s₁s₂') ρ(s₁'s₂))`.
* `HiddenMatrixBounds m V` is the conclusion of the hidden-coherence matrix lemma for
  `d = 2 ^ (3 m)` and `ε = e^{-m}`; `HiddenMatrixLemma` says such a matrix exists for all
  sufficiently large `m`.
-/

@[expose] public section

open Matrix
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

/-- Block-positivity (`W ∈ SEP₊^*`): `W` is Hermitian and `Tr (W σ) ≥ 0` for every separable `σ`. -/
def BlockPositive (W : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ σ ∈ SepCone ι κ, 0 ≤ (W * σ).trace.re

/-- The pre-weighting separable distance `d_ρ(Q) = inf_{σ ∈ SEP₊} ‖√Q (ρ - σ) √Q‖₁`
(the infimum runs over the separable cone, not normalized to trace one). -/
noncomputable def sepDist (ρ Q : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  ⨅ σ : {σ : Matrix (ι × κ) (ι × κ) ℂ // σ ∈ SepCone ι κ},
    traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)

/-- The single-block ratio `PR_ρ(s, s') = |⟨s|ρ|s'⟩|² / (γ₁ γ₂)` with `s = (s₁, s₂)`,
`s' = (s₁', s₂')`, `γ₁ = ρ(s₁s₂')` and `γ₂ = ρ(s₁'s₂)` (diagonal entries). -/
noncomputable def PR (ρ : Matrix (ι × κ) (ι × κ) ℂ) (s₁ s₁' : ι) (s₂ s₂' : κ) : ℝ :=
  ‖ρ (s₁, s₂) (s₁', s₂')‖ ^ 2 / ((ρ (s₁, s₂') (s₁, s₂')).re * (ρ (s₁', s₂) (s₁', s₂)).re)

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

end Hidden

end ThermalTriviality
