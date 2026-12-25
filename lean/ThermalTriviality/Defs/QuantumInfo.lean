-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-dimensional quantum information, multipartite separability, and cited interfaces

Real finite-dimensional definitions on complex matrices `Matrix n n ℂ`:
* Partial traces (`partialTraceLeft`, `partialTraceRight`, subsystem `partialTraceSub`, embedding `embedSub`).
* Von Neumann entropy `vonNeumannEntropy`, quantum relative entropy `quantumRelativeEntropy`,
  conditional entropy `condEntropy`, mutual information `mutualInfo`, conditional mutual
  information `condMutualInfo` (all in nats, matching the paper's convention).
* Gibbs partition function `gibbsPartition H = Tr e^{-H}` and Gibbs state `gibbsState H`.
* Hilbert–Schmidt norm `hsNorm`, Hermitian part `hermPart`, root fidelity `fidelity`,
  purified distance `purifiedDistance`.
* Multipartite separable cone `SepConeP`, `SepStateP`, `BlockPositiveP`, `sepDistP` on `p` arms.
* Error functions `realErf` and `realErfc` via Gaussian interval integrals.
* Clean named-input structures for the published external theorems cited in Sections 8–9
  (Lieb–Ruskai strong subadditivity, `[JRS+18]` universal recovery, `[Win16]` conditional entropy
  continuity, Uhlmann's theorem, Quantum Pinsker, Löwner log monotonicity, `[CSW12]` antisymmetric
  marginals). No own-paper step appears in any input structure.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section MatrixPrimitives

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hilbert–Schmidt (Frobenius) norm `‖X‖₂ = √(Tr(X† X))`. -/
noncomputable def hsNorm (X : Matrix n n ℂ) : ℝ :=
  Real.sqrt (Xᴴ * X).trace.re

/-- Hermitian part `Herm(X) = (X + X†) / 2`. -/
noncomputable def hermPart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (X + Xᴴ)

/-- Support containment `supp(ρ) ⊆ supp(σ)` (`ker σ ⊆ ker ρ`). -/
def SupportLE (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- Partial trace over the left factor: `(Tr₁ X)_{j,j'} = ∑_i X_{(i,j),(i,j')}`. -/
def partialTraceLeft {ι κ : Type*} [Fintype ι] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix κ κ ℂ :=
  fun j j' => ∑ i : ι, X (i, j) (i, j')

/-- Partial trace over the right factor: `(Tr₂ X)_{i,i'} = ∑_j X_{(i,j),(i',j)}`. -/
def partialTraceRight {ι κ : Type*} [Fintype κ] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix ι ι ℂ :=
  fun i i' => ∑ j : κ, X (i, j) (i', j)

/-- Partial trace over the middle factor of `α × β × γ`:
`(Tr_β X)_{(a,c),(a',c')} = ∑_b X_{(a,b,c),(a',b,c')}`. -/
def partialTraceMiddle {α β γ : Type*} [Fintype β]
    (X : Matrix (α × β × γ) (α × β × γ) ℂ) : Matrix (α × γ) (α × γ) ℂ :=
  fun p q => ∑ b : β, X (p.1, b, p.2) (q.1, b, q.2)

/-- Recombine a configuration on `S` and a configuration on `Sᶜ` into a full configuration. -/
def combineCfg {ι : Type*} [DecidableEq ι] {α : ι → Type*} (S : Finset ι)
    (x : ∀ i : S, α i) (y : ∀ i : {i : ι // i ∉ S}, α i) : ∀ i, α i :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩

/-- Partial trace onto subsystem `S` of a composite system indexed by `ι`. -/
def partialTraceSub {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (S : Finset ι) (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    Matrix (∀ i : S, α i) (∀ i : S, α i) ℂ :=
  fun x x' => ∑ y : ∀ i : {i : ι // i ∉ S}, α i,
    X (combineCfg S x y) (combineCfg S x' y)

/-- Embed an operator on subsystem `S` as `O_S ⊗ I_{Sᶜ}`. -/
def embedSub {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] (S : Finset ι)
    (O : Matrix (∀ i : S, α i) (∀ i : S, α i) ℂ) :
    Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  fun p q =>
    if ∀ i : ι, i ∉ S → p i = q i then
      O (fun i => p i.1) (fun i => q i.1)
    else 0

/-- Von Neumann entropy in nats: `S(ρ) = -∑_i λ_i log λ_i` (with `0 log 0 = 0`), for Hermitian `ρ`. -/
noncomputable def vonNeumannEntropy (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then
    ∑ i : n, Real.negMulLog (h.eigenvalues i)
  else 0

/-- Quantum relative entropy in nats: `D(ρ ‖ σ) = Tr[ρ (log ρ - log σ)]` via Hermitian functional
calculus (for `PosSemidef ρ`, `PosSemidef σ`, `SupportLE ρ σ`). -/
noncomputable def quantumRelativeEntropy (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace.re

/-- Gibbs partition function `Z(H) = Tr(e^{-H})` (real part, which is exact for Hermitian `H`). -/
noncomputable def gibbsPartition (H : Matrix n n ℂ) : ℝ :=
  (NormedSpace.exp (-H)).trace.re

/-- Gibbs state `ρ(H) = e^{-H} / Z(H)`. -/
noncomputable def gibbsState (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (((gibbsPartition H)⁻¹ : ℝ) : ℂ) • NormedSpace.exp (-H)

/-- Conditional von Neumann entropy `S(A | B)_ρ = S(ρ_{AB}) - S(ρ_B)`. -/
noncomputable def condEntropy {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  vonNeumannEntropy ρ - vonNeumannEntropy (partialTraceLeft ρ)

/-- Quantum mutual information `I(A : B)_ρ = S(ρ_A) + S(ρ_B) - S(ρ_{AB})`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  vonNeumannEntropy (partialTraceRight ρ) + vonNeumannEntropy (partialTraceLeft ρ) -
    vonNeumannEntropy ρ

/-- Reassociate `(A × B) × C` to `A × (B × C)` on a matrix. -/
def assocMatrix {α β γ : Type*} (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) :
    Matrix ((α × β) × γ) ((α × β) × γ) ℂ :=
  fun p q => ρ (p.1.1, p.1.2, p.2) (q.1.1, q.1.2, q.2)

/-- Swap factors of `A × B` on a matrix. -/
def swapMatrix {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (β × α) (β × α) ℂ :=
  fun p q => ρ (p.2, p.1) (q.2, q.1)

/-- Quantum conditional mutual information `I(A : C | B)_ρ = S(AB) + S(BC) - S(B) - S(ABC)`
for a state on `A × B × C`. -/
noncomputable def condMutualInfo {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) : ℝ :=
  vonNeumannEntropy (partialTraceRight (assocMatrix ρ)) +
    vonNeumannEntropy (partialTraceLeft ρ) -
    vonNeumannEntropy (partialTraceRight (partialTraceLeft ρ)) -
    vonNeumannEntropy ρ

/-- Uhlmann root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁`. -/
noncomputable def fidelity (ρ σ : Matrix n n ℂ) : ℝ :=
  traceNorm (psdSqrt ρ * psdSqrt σ)

/-- Purified distance `P(ρ, σ) = √(1 - F(ρ, σ)²)`. -/
noncomputable def purifiedDistance (ρ σ : Matrix n n ℂ) : ℝ :=
  Real.sqrt (1 - (fidelity ρ σ) ^ 2)

/-- Classical-quantum block-diagonal matrix `∑_l p_l |l⟩⟨l| ⊗ σ_l`. -/
def cqState {L α : Type*} [DecidableEq L] (p : L → ℝ) (σ : L → Matrix α α ℂ) :
    Matrix (L × α) (L × α) ℂ :=
  fun x y => if x.1 = y.1 then ((p x.1 : ℝ) : ℂ) * σ x.1 x.2 y.2 else 0

/-- Error function `erf(x) = (2/√π) ∫_0^x e^{-t²} dt`. -/
noncomputable def realErf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- Complementary error function `erfc(x) = 1 - erf(x)`. -/
noncomputable def realErfc (x : ℝ) : ℝ :=
  1 - realErf x

end MatrixPrimitives

section Multipartite

/-- Product of `p` matrices `⨂_{i : Fin p} A i` on `∀ i : Fin p, α i`. -/
def kronPi {p : ℕ} {α : Fin p → Type*} (A : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  fun x y => ∏ i : Fin p, A i (x i) (y i)

/-- Product positive semidefinite operators on `p` arms. -/
def productPSDP {p : ℕ} (α : Fin p → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  {X | ∃ A : ∀ i : Fin p, Matrix (α i) (α i) ℂ,
    (∀ i, (A i).PosSemidef) ∧ X = kronPi A}

/-- The `p`-arm separable cone `SEP₊(1 : … : p)`: finite sums of products of PSD matrices. -/
def SepConeP {p : ℕ} (α : Fin p → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  (AddSubmonoid.closure (productPSDP α) : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ))

/-- `p`-arm separable states (trace-one elements of `SepConeP`). -/
def SepStateP {p : ℕ} (α : Fin p → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  {σ | σ ∈ SepConeP α ∧ σ.trace = 1}

/-- `p`-arm block-positivity (`W ∈ SEP₊^*`). -/
def BlockPositiveP {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (W : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ σ ∈ SepConeP α, 0 ≤ (W * σ).trace.re

/-- `p`-arm pre-weighting separable distance `d_ρ(Q) = inf_{σ ∈ SEP₊} ‖√Q (ρ - σ) √Q‖₁`. -/
noncomputable def sepDistP {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (ρ Q : Matrix (∀ i, α i) (∀ i, α i) ℂ) : ℝ :=
  ⨅ σ : {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ // σ ∈ SepConeP α},
    traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)

end Multipartite

section CitedQuantumInfoInterfaces

/-- A completely positive trace-preserving (CPTP) linear map on finite-dimensional matrices
represented by a finite Kraus family `∑_a K_a† K_a = 1`. -/
structure CPTPMap (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix κ ι ℂ
  trace_preserving : ∑ a : Fin numKraus, (kraus a)ᴴ * kraus a = 1

/-- Action of a Kraus CPTP channel `Φ(ρ) = ∑_a K_a ρ K_a†`. -/
def CPTPMap.apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ a : Fin Φ.numKraus, Φ.kraus a * ρ * (Φ.kraus a)ᴴ

/-- Action of `Φ ⊗ id_E` on `Matrix (ι × E) (ι × E) ℂ`. -/
def CPTPMap.applyLeft {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype E] [DecidableEq E] (Φ : CPTPMap ι κ) (ρ : Matrix (ι × E) (ι × E) ℂ) :
    Matrix (κ × E) (κ × E) ℂ :=
  ∑ a : Fin Φ.numKraus, (Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ))ᴴ

/-- Published textbook quantum-information theorems (Lieb–Ruskai 1973 strong subadditivity,
partial-trace data processing of relative entropy, and Löwner 1934 operator monotonicity of log)
stated on finite-dimensional complex density matrices. -/
structure StrongSubadditivityInput : Prop where
  /-- Strong subadditivity (Lieb–Ruskai 1973): `I(A : C | B)_ρ ≥ 0`. -/
  ssa : ∀ {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (ρ : Matrix (α × β × γ) (α × β × γ) ℂ),
    IsState ρ → 0 ≤ condMutualInfo ρ
  /-- Data processing of quantum relative entropy under partial trace (Lindblad 1975 / Uhlmann 1977):
  `D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`. -/
  dpi_partialTraceRight : ∀ {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ σ : Matrix (α × β) (α × β) ℂ),
    IsState ρ → IsState σ → SupportLE ρ σ →
    quantumRelativeEntropy (partialTraceRight ρ) (partialTraceRight σ) ≤
      quantumRelativeEntropy ρ σ
  /-- Operator monotonicity of `log` (Löwner 1934): for `PosDef A, B` with `A ≤ B`,
  `cfc Real.log A ≤ cfc Real.log B`. -/
  log_mono : ∀ {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ),
    A.PosDef → B.PosDef → (B - A).PosSemidef →
    (cfc Real.log B - cfc Real.log A).PosSemidef

/-- Published external theorems explicitly cited in the proof of Proposition 9.9:
* Quantum Pinsker & purified-distance bound (`-2 log F ≤ D`, `‖ρ - σ‖₁ ≤ √(2 D)`).
* Universal recovery map (`[JRS+18]`, Junge–Renner–Sutter–Wilde–Winter 2018).
* Conditional entropy continuity (`[Win16]`, Winter 2016, Lemma 2).
* Uhlmann's theorem (extension with preserved purified distance, Uhlmann 1976). -/
structure TwoScaleExternalInputs : Prop where
  /-- Purified-distance vs mutual information (`-2 log F ≤ D`):
  `P(ρ_{AB}, ρ_A ⊗ ρ_B) ≤ √I(A : B)_ρ`. -/
  purified_le_sqrt_mi : ∀ {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ),
    IsState ρ →
    purifiedDistance ρ (partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) ≤
      Real.sqrt (mutualInfo ρ)
  /-- Quantum Pinsker inequality: `‖ρ - σ‖₁ / 2 ≤ √(D(ρ ‖ σ) / 2)`. -/
  pinsker : ∀ {α : Type} [Fintype α] [DecidableEq α] (ρ σ : Matrix α α ℂ),
    IsState ρ → IsState σ → SupportLE ρ σ →
    traceNorm (ρ - σ) / 2 ≤ Real.sqrt (quantumRelativeEntropy ρ σ / 2)
  /-- Universal recovery map (`[JRS+18]`, Theorem 2.1): for any bipartite state `σ_{AB}`, there
  exists a universal CPTP channel `R : B → A × B` depending only on `σ_{AB}` such that
  `R(σ_B) = σ_{AB}` and, for every tripartite extension `ρ_{ABE}` with `Tr_E ρ = σ_{AB}`,
  `P(ρ_{ABE}, (R ⊗ id_E)(ρ_{BE})) ≤ √I(A : E | B)_ρ`. -/
  jrsww_recovery : ∀ {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σAB : Matrix (α × β) (α × β) ℂ), IsState σAB →
    ∃ R : CPTPMap β (α × β),
      R.apply (partialTraceLeft σAB) = σAB ∧
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
        (ρ : Matrix (α × β × γ) (α × β × γ) ℂ),
        IsState ρ → partialTraceRight (assocMatrix ρ) = σAB →
        purifiedDistance (assocMatrix ρ) (R.applyLeft (partialTraceLeft ρ)) ≤
          Real.sqrt (condMutualInfo ρ)
  /-- Uniform continuity of conditional entropy (`[Win16]`, Lemma 2):
  `|S(A|B)_ρ - S(A|B)_σ| ≤ 2 ε log |A| + (1 + ε) h₂(ε / (1 + ε))` for `ε = ½ ‖ρ - σ‖₁`. -/
  winter_continuity : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (ρ σ : Matrix (α × β) (α × β) ℂ),
    IsState ρ → IsState σ →
    let ε := traceNorm (ρ - σ) / 2
    |condEntropy ρ - condEntropy σ| ≤
      2 * ε * Real.log (Fintype.card α : ℝ) + (1 + ε) * Real.binEntropy (ε / (1 + ε))
  /-- Uhlmann extension (Uhlmann 1976): given `ρ_{AB}` and a state `σ_A`, there exists a state
  `ν_{AB}` with `Tr_B ν = σ_A` and `P(ν_{AB}, ρ_{AB}) = P(σ_A, ρ_A)`. -/
  uhlmann_extension : ∀ {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (ρ : Matrix (α × β) (α × β) ℂ) (σA : Matrix α α ℂ),
    IsState ρ → IsState σA →
    ∃ ν : Matrix (α × β) (α × β) ℂ,
      IsState ν ∧ partialTraceRight ν = σA ∧
      purifiedDistance ν ρ = purifiedDistance σA (partialTraceRight ρ)
  /-- Data processing of purified distance under CPTP channels: `P(Φ(ρ), Φ(σ)) ≤ P(ρ, σ)`. -/
  purified_dpi : ∀ {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Φ : CPTPMap α β) (ρ σ : Matrix α α ℂ),
    IsState ρ → IsState σ →
    purifiedDistance (Φ.apply ρ) (Φ.apply σ) ≤ purifiedDistance ρ σ
  /-- Triangle inequality for purified distance: `P(ρ, τ) ≤ P(ρ, σ) + P(σ, τ)`. -/
  purified_triangle : ∀ {α : Type} [Fintype α] [DecidableEq α] (ρ σ τ : Matrix α α ℂ),
    IsState ρ → IsState σ → IsState τ →
    purifiedDistance ρ τ ≤ purifiedDistance ρ σ + purifiedDistance σ τ
  /-- Fuchs–van de Graaf trace-distance bound: `‖ρ - σ‖₁ / 2 ≤ P(ρ, σ)`. -/
  traceDist_le_purified : ∀ {α : Type} [Fintype α] [DecidableEq α] (ρ σ : Matrix α α ℂ),
    IsState ρ → IsState σ →
    traceNorm (ρ - σ) / 2 ≤ purifiedDistance ρ σ

/-- Cited marginal structure of `[CSW12]` (Christandl–Schuch–Winter 2012) for the normalized
projector `ω` onto the antisymmetric subspace `⋀^k ℂ^d` viewed as `M × E × N` (`M = ℂ^d`,
`E = (ℂ^d)^{⊗(k-2)}`, `N = ℂ^d`): its `MN` marginal is `antisymState d` and its `j`-particle
marginals (`j = k, k-1, k-2`) have von Neumann entropies `log C(d, j)`. -/
structure CSW12Input : Prop where
  antisym_state_marginals : ∀ (d k : ℕ), 2 ≤ d → 2 ≤ k → k ≤ d →
    ∃ ω : Matrix (Fin d × (Fin (k - 2) → Fin d) × Fin d)
                 (Fin d × (Fin (k - 2) → Fin d) × Fin d) ℂ,
      IsState ω ∧
      partialTraceMiddle ω = antisymState d ∧
      vonNeumannEntropy ω = Real.log (d.choose k : ℝ) ∧
      vonNeumannEntropy (partialTraceRight (assocMatrix ω)) = Real.log (d.choose (k - 1) : ℝ) ∧
      vonNeumannEntropy (partialTraceLeft ω) = Real.log (d.choose (k - 1) : ℝ) ∧
      vonNeumannEntropy (partialTraceRight (partialTraceLeft ω)) = Real.log (d.choose (k - 2) : ℝ)

end CitedQuantumInfoInterfaces

end ThermalTriviality
