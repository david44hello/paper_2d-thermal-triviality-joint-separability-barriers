-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.QuantumInfo
public import ThermalTriviality.Defs.Examples

/-!
# Definitions for Section 9 (variational reduction) and remaining barrier fragments (WP7)

* Section 9.1 (Lemma 9.1): ball bound, witness-shifted operators `T_±`, `R_±`, and `J_±`.
* Section 9.2 (Remark 9.3, Assumption 9.2, Lemma 9.4, Definition 9.5, Theorem 9.6, Corollary 9.7):
  widening ratio cells, marginal-constrained free entropy `P(J | μ)`, separate-field comparison,
  labelled trial states `Ω_{LAVX}`, label costs `b`, `b^+`, prefix conditions `(P)` and `(P')`,
  and the cited star MED estimate `[GoI, Prop 4.3]`.
* Section 9.3 (Propositions 9.8 and 9.9): per-pair criterion and two-scale criterion.
* Section 9.5 & Appendix B (WP7): Proposition 9.11 (B5: cat-state resource / GHZ compression),
  Proposition 9.13(a) (recovered labels), and Remark B.3(2) (flag-flip relative entropy).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-! ### Section 9.1: Witness insertion (Lemma 9.1) -/

section WitnessInsertion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ball bound `(2.5)` of `[GoI]` for an invertible filter `R` with constant `C` on a family of
local observables `O` with radius `r`: `‖R O R⁻¹‖ ≤ exp(C (1 + r)) ‖O‖` and
`‖R⁻¹ O R‖ ≤ exp(C (1 + r)) ‖O‖` (or equivalently with factor `c = exp(C)` at a fixed radius). -/
def SatisfiesBallFactor (R : Matrix n n ℂ) (c : ℝ) (O : Matrix n n ℂ) : Prop :=
  opNorm (R * O * R⁻¹) ≤ c * opNorm O ∧ opNorm (R⁻¹ * O * R) ≤ c * opNorm O

/-- Witness-shifted positive operators `T_+ = Q + W / 2` and `T_- = Q - W / 2`. -/
noncomputable def witnessT (Q W : Matrix n n ℂ) (sign : Bool) : Matrix n n ℂ :=
  if sign then Q + (1 / 2 : ℂ) • W else Q - (1 / 2 : ℂ) • W

/-- Square-root filters `R_± = √T_±`. -/
noncomputable def witnessR (Q W : Matrix n n ℂ) (sign : Bool) : Matrix n n ℂ :=
  psdSqrt (witnessT Q W sign)

/-- Effective Hamiltonians `J_± = -log(R_± e^{-H} R_±)`. -/
noncomputable def witnessJ (H Q W : Matrix n n ℂ) (sign : Bool) : Matrix n n ℂ :=
  -cfc Real.log (witnessR Q W sign * NormedSpace.exp (-H) * witnessR Q W sign)

end WitnessInsertion

/-! ### Section 9.2: Marginal-constrained free entropy, Assumption 9.2, and labelled trials -/

section VariationalSetup

/-- A finite-dimensional contact-side / exterior / gap geometry with `p` collars.
The Hilbert-space bases are:
* `A = A_rest × (∀ i : Fin p, M i)` (contact side, with collars `M i`),
* `V = V_rest × (∀ i : Fin p, N i)` (exterior, with collars `N i`),
* `X = ∀ i : Fin p, X_leaf i` (open gaps).
We represent the full composite basis cleanly as `A × V × X` where projections onto `M i`,
`N i`, `B_i = M i × N i`, and `X_i` are explicit finite partial traces. -/
structure VariationalGeometry where
  p : ℕ
  A_rest : Type
  M : Fin p → Type
  V_rest : Type
  N : Fin p → Type
  X_leaf : Fin p → Type
  [fA : Fintype A_rest] [dA : DecidableEq A_rest] [neA : Nonempty A_rest]
  [fM : ∀ i, Fintype (M i)] [dM : ∀ i, DecidableEq (M i)] [neM : ∀ i, Nonempty (M i)]
  [fV : Fintype V_rest] [dV : DecidableEq V_rest] [neV : Nonempty V_rest]
  [fN : ∀ i, Fintype (N i)] [dN : ∀ i, DecidableEq (N i)] [neN : ∀ i, Nonempty (N i)]
  [fX : ∀ i, Fintype (X_leaf i)] [dX : ∀ i, DecidableEq (X_leaf i)] [neX : ∀ i, Nonempty (X_leaf i)]

attribute [instance] VariationalGeometry.fA VariationalGeometry.dA VariationalGeometry.neA
  VariationalGeometry.fM VariationalGeometry.dM VariationalGeometry.neM
  VariationalGeometry.fV VariationalGeometry.dV VariationalGeometry.neV
  VariationalGeometry.fN VariationalGeometry.dN VariationalGeometry.neN
  VariationalGeometry.fX VariationalGeometry.dX VariationalGeometry.neX

/-- Contact-side basis `A = A_rest × (∀ i, M i)`. -/
abbrev VariationalGeometry.A (G : VariationalGeometry) : Type :=
  G.A_rest × (∀ i : Fin G.p, G.M i)

/-- Exterior basis `V = V_rest × (∀ i, N i)`. -/
abbrev VariationalGeometry.V (G : VariationalGeometry) : Type :=
  G.V_rest × (∀ i : Fin G.p, G.N i)

/-- Gap basis `X = ∀ i, X_leaf i`. -/
abbrev VariationalGeometry.X (G : VariationalGeometry) : Type :=
  ∀ i : Fin G.p, G.X_leaf i

/-- Collar pair basis `B_i = M_i × N_i`. -/
abbrev VariationalGeometry.B (G : VariationalGeometry) (i : Fin G.p) : Type :=
  G.M i × G.N i

/-- Partial trace of a state on `A` onto the `i`-th inner collar `M_i`. -/
def VariationalGeometry.traceToM (G : VariationalGeometry) (i : Fin G.p)
    (θ : Matrix G.A G.A ℂ) : Matrix (G.M i) (G.M i) ℂ :=
  fun m m' =>
    ∑ r : G.A_rest, ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
      θ (r, fun j => if h : j = i then h ▸ m else o ⟨j, h⟩)
        (r, fun j => if h : j = i then h ▸ m' else o ⟨j, h⟩)

/-- Embed a Hermitian field `Y_i` on `M_i` into `A` as `I_{A\M_i} ⊗ Y_i`. -/
def VariationalGeometry.embedM (G : VariationalGeometry) (i : Fin G.p)
    (Y : Matrix (G.M i) (G.M i) ℂ) : Matrix G.A G.A ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ ∀ j : Fin G.p, j ≠ i → x.2 j = y.2 j then Y (x.2 i) (y.2 i) else 0

/-- Partial trace of a state on `V` onto the `i`-th outer collar `N_i`. -/
def VariationalGeometry.traceToN (G : VariationalGeometry) (i : Fin G.p)
    (β : Matrix G.V G.V ℂ) : Matrix (G.N i) (G.N i) ℂ :=
  fun n n' =>
    ∑ r : G.V_rest, ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.N j,
      β (r, fun j => if h : j = i then h ▸ n else o ⟨j, h⟩)
        (r, fun j => if h : j = i then h ▸ n' else o ⟨j, h⟩)

/-- Partial trace of a state on `A × V` onto `B_i = M_i × N_i`. -/
def VariationalGeometry.traceAVToB (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) : Matrix (G.B i) (G.B i) ℂ :=
  fun b b' =>
    ∑ rA : G.A_rest, ∑ oM : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
    ∑ rV : G.V_rest, ∑ oN : ∀ j : {j : Fin G.p // j ≠ i}, G.N j,
      ρ ((rA, fun j => if h : j = i then h ▸ b.1 else oM ⟨j, h⟩),
         (rV, fun j => if h : j = i then h ▸ b.2 else oN ⟨j, h⟩))
        ((rA, fun j => if h : j = i then h ▸ b'.1 else oM ⟨j, h⟩),
         (rV, fun j => if h : j = i then h ▸ b'.2 else oN ⟨j, h⟩))

/-- Partial trace of a state on `A × V × X` onto leaf `X_i × B_i`. -/
def VariationalGeometry.traceAVXToLeaf (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) :
    Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
  fun p q =>
    ∑ rA : G.A_rest, ∑ oM : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
    ∑ rV : G.V_rest, ∑ oN : ∀ j : {j : Fin G.p // j ≠ i}, G.N j,
    ∑ oX : ∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j,
      ρ ((rA, fun j => if h : j = i then h ▸ p.2.1 else oM ⟨j, h⟩),
         (rV, fun j => if h : j = i then h ▸ p.2.2 else oN ⟨j, h⟩),
         fun j => if h : j = i then h ▸ p.1 else oX ⟨j, h⟩)
        ((rA, fun j => if h : j = i then h ▸ q.2.1 else oM ⟨j, h⟩),
         (rV, fun j => if h : j = i then h ▸ q.2.2 else oN ⟨j, h⟩),
         fun j => if h : j = i then h ▸ q.1 else oX ⟨j, h⟩)

/-- Embed a leaf Hamiltonian `H_i` on `X_i × B_i` into `A × V × X`. -/
def VariationalGeometry.embedLeaf (G : VariationalGeometry) (i : Fin G.p)
    (Hi : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ :=
  fun x y =>
    if x.1.1 = y.1.1 ∧ (∀ j, j ≠ i → x.1.2 j = y.1.2 j) ∧
       x.2.1.1 = y.2.1.1 ∧ (∀ j, j ≠ i → x.2.1.2 j = y.2.1.2 j) ∧
       (∀ j, j ≠ i → x.2.2 j = y.2.2 j) then
      Hi (x.2.2 i, x.1.2 i, x.2.1.2 i) (y.2.2 i, y.1.2 i, y.2.1.2 i)
    else 0

/-- Embed `H_A` on `A` into `A × V × X`. -/
def VariationalGeometry.embedA (G : VariationalGeometry) (HA : Matrix G.A G.A ℂ) :
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ :=
  HA ⊗ₖ (1 : Matrix (G.V × G.X) (G.V × G.X) ℂ)

/-- Embed `H_V` on `V` into `A × V × X`. -/
def VariationalGeometry.embedV (G : VariationalGeometry) (HV : Matrix G.V G.V ℂ) :
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ :=
  (1 : Matrix G.A G.A ℂ) ⊗ₖ (HV ⊗ₖ (1 : Matrix G.X G.X ℂ))

/-- Full variational Hamiltonian `J = H_A + H_V + ∑_i H_i` on `A × V × X` (display (9.1)). -/
def VariationalGeometry.fullHamiltonian (G : VariationalGeometry)
    (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ :=
  G.embedA HA + G.embedV HV + ∑ i : Fin G.p, G.embedLeaf i (Hleaf i)

/-- Assumption 9.2 (Separate-field comparison, display (9.2)): for all Hermitian `Y_i` on `M_i`,
`log Z(H_A^+ + ∑_i Y_i) ≥ log Z(H_A^- + ∑_i Y_i) - δ₀`. -/
def SeparateFieldComparison (G : VariationalGeometry)
    (HAplus HAminus : Matrix G.A G.A ℂ) (δ₀ : ℝ) : Prop :=
  ∀ Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ,
    (∀ i, (Y i).IsHermitian) →
    Real.log (gibbsPartition (HAplus + ∑ i : Fin G.p, G.embedM i (Y i))) ≥
      Real.log (gibbsPartition (HAminus + ∑ i : Fin G.p, G.embedM i (Y i))) - δ₀

/-- Marginal-constrained free entropy `P(J | μ) = sup { S(θ) - Tr(J θ) : IsState θ, θ_{M_i} = μ_i }`
(Lemma 9.4). -/
noncomputable def constrainedFreeEntropy (G : VariationalGeometry)
    (J : Matrix G.A G.A ℂ) (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ θ : Matrix G.A G.A ℂ,
    IsState θ ∧ (∀ i : Fin G.p, G.traceToM i θ = μ i) ∧
    r = vonNeumannEntropy θ - (J * θ).trace.re}

/-- Dual variational functional `inf_{Y_i} [log Z(J + ∑_i Y_i) + ∑_i Tr(Y_i μ_i)]` (Lemma 9.4). -/
noncomputable def constrainedDualInf (G : VariationalGeometry)
    (J : Matrix G.A G.A ℂ) (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ,
    (∀ i, (Y i).IsHermitian) ∧
    r = Real.log (gibbsPartition (J + ∑ i : Fin G.p, G.embedM i (Y i))) +
      ∑ i : Fin G.p, (Y i * μ i).trace.re}

/-- Cited star (multi-leaf MED) estimate `[GoI, Prop 4.3]` for `J_+ = H_A^+ + H_V + ∑_i H_i`:
for any hub state `τ_{AV}` and leaf states `Ω_{X_i B_i}` consistent on `B_i` (`Tr_{X_i} Ω_{X_i B_i} = τ_{B_i}`),
`S(τ_{AV}) + ∑_i S(X_i | B_i)_{Ω_i} - Tr(H_A^+ τ_A) - Tr(H_V τ_V) - ∑_i Tr(H_i Ω_i) ≤ log Z(J_+) + δ_⋆`. -/
def StarMEDEstimate (G : VariationalGeometry)
    (HAplus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (δ_star : ℝ) : Prop :=
  ∀ (τAV : Matrix (G.A × G.V) (G.A × G.V) ℂ)
    (leaves : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ),
    IsState τAV →
    (∀ i, IsState (leaves i)) →
    (∀ i, partialTraceLeft (leaves i) = G.traceAVToB i τAV) →
    vonNeumannEntropy τAV + ∑ i : Fin G.p, condEntropy (leaves i) -
      (HAplus * partialTraceRight τAV).trace.re -
      (HV * partialTraceLeft τAV).trace.re -
      ∑ i : Fin G.p, (Hleaf i * leaves i).trace.re ≤
      Real.log (gibbsPartition (G.fullHamiltonian HAplus HV Hleaf)) + δ_star

/-- A classical-quantum labelled trial state `Ω_{LAVX}` (Definition 9.5) with finite label
alphabets `L_i` (`i : Fin G.p`). -/
structure LabelledTrial (G : VariationalGeometry) where
  Label : Fin G.p → Type
  [fL : ∀ i, Fintype (Label i)]
  [dL : ∀ i, DecidableEq (Label i)]
  [neL : ∀ i, Nonempty (Label i)]
  prob : (∀ i : Fin G.p, Label i) → ℝ
  prob_nonneg : ∀ l, 0 ≤ prob l
  prob_sum_one : ∑ l, prob l = 1
  branch : (∀ i : Fin G.p, Label i) → Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ
  branch_state : ∀ l, IsState (branch l)

attribute [instance] LabelledTrial.fL LabelledTrial.dL LabelledTrial.neL

/-- Full label tuple type `L = ∀ i, L_i`. -/
abbrev LabelledTrial.L {G : VariationalGeometry} (Ω : LabelledTrial G) : Type :=
  ∀ i : Fin G.p, Ω.Label i

/-- Prefix label tuple `L_{< i}`. -/
abbrev LabelledTrial.Llt {G : VariationalGeometry} (Ω : LabelledTrial G) (i : Fin G.p) : Type :=
  ∀ j : {j : Fin G.p // j < i}, Ω.Label j.1

/-- Prefix label tuple `L_{≤ i}`. -/
abbrev LabelledTrial.Lle {G : VariationalGeometry} (Ω : LabelledTrial G) (i : Fin G.p) : Type :=
  ∀ j : {j : Fin G.p // j ≤ i}, Ω.Label j.1

/-- Conditional `AV` branch `Ω_{AV|l}`. -/
def LabelledTrial.branchAV {G : VariationalGeometry} (Ω : LabelledTrial G) (l : Ω.L) :
    Matrix (G.A × G.V) (G.A × G.V) ℂ :=
  partialTraceRight (assocMatrix (Ω.branch l))

/-- Conditional `A` marginal `α^l = Ω_{A|l}`. -/
def LabelledTrial.alpha {G : VariationalGeometry} (Ω : LabelledTrial G) (l : Ω.L) :
    Matrix G.A G.A ℂ :=
  partialTraceRight (Ω.branchAV l)

/-- Conditional `V` marginal `β^l = Ω_{V|l}`. -/
def LabelledTrial.beta {G : VariationalGeometry} (Ω : LabelledTrial G) (l : Ω.L) :
    Matrix G.V G.V ℂ :=
  partialTraceLeft (Ω.branchAV l)

/-- Unlabelled marginal `Ω_{AVX} = ∑_l p_l Ω_{AVX|l}`. -/
def LabelledTrial.unlabelledAVX {G : VariationalGeometry} (Ω : LabelledTrial G) :
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ :=
  ∑ l : Ω.L, ((Ω.prob l : ℝ) : ℂ) • Ω.branch l

/-- Unlabelled hub marginal `Ω_{AV} = ∑_l p_l Ω_{AV|l}`. -/
def LabelledTrial.unlabelledAV {G : VariationalGeometry} (Ω : LabelledTrial G) :
    Matrix (G.A × G.V) (G.A × G.V) ℂ :=
  ∑ l : Ω.L, ((Ω.prob l : ℝ) : ℂ) • Ω.branchAV l

/-- Full classical-quantum hub state `Ω_{LAV} = ∑_l p_l |l⟩⟨l| ⊗ Ω_{AV|l}`. -/
def LabelledTrial.stateLAV {G : VariationalGeometry} (Ω : LabelledTrial G) :
    Matrix (Ω.L × (G.A × G.V)) (Ω.L × (G.A × G.V)) ℂ :=
  cqState Ω.prob Ω.branchAV

/-- Probability of a prefix `u : L_{≤ i}`. -/
def LabelledTrial.prefixProb {G : VariationalGeometry} (Ω : LabelledTrial G)
    (i : Fin G.p) (u : Ω.Lle i) : ℝ :=
  ∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then Ω.prob l else 0

/-- Conditional `B_i` marginal given `L_{≤ i} = u`, unnormalized (multiply by `(prefixProb i u)⁻¹`
when `prefixProb i u > 0`). -/
def LabelledTrial.prefixBUnnorm {G : VariationalGeometry} (Ω : LabelledTrial G)
    (i : Fin G.p) (u : Ω.Lle i) : Matrix (G.B i) (G.B i) ℂ :=
  ∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
    ((Ω.prob l : ℝ) : ℂ) • G.traceAVToB i (Ω.branchAV l)
  else 0

/-- Product-replaced conditional `B_i` marginal given `L_{≤ i} = u`, unnormalized. -/
def LabelledTrial.prefixBProdUnnorm {G : VariationalGeometry} (Ω : LabelledTrial G)
    (i : Fin G.p) (u : Ω.Lle i) : Matrix (G.B i) (G.B i) ℂ :=
  ∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
    ((Ω.prob l : ℝ) : ℂ) • (G.traceToM i (Ω.alpha l) ⊗ₖ G.traceToN i (Ω.beta l))
  else 0

/-- Prefix condition `(P)` (display (9.4)): for every `i` and prefix `u : L_{≤ i}` with positive
probability, `Ω_{B_i | L_{≤ i} = u} = ∑_{l extends u} Pr[l | u] α^l_{M_i} ⊗ β^l_{N_i}`. -/
def LabelledTrial.SatisfiesPrefixP {G : VariationalGeometry} (Ω : LabelledTrial G) : Prop :=
  ∀ (i : Fin G.p) (u : Ω.Lle i), 0 < Ω.prefixProb i u →
    Ω.prefixBUnnorm i u = Ω.prefixBProdUnnorm i u

/-- Partial trace of a state on `A × V` onto `M_i × V`. -/
def VariationalGeometry.traceAVToMV (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) : Matrix (G.M i × G.V) (G.M i × G.V) ℂ :=
  fun x y =>
    ∑ rA : G.A_rest, ∑ oM : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
      ρ ((rA, fun j => if h : j = i then h ▸ x.1 else oM ⟨j, h⟩), x.2)
        ((rA, fun j => if h : j = i then h ▸ y.1 else oM ⟨j, h⟩), y.2)

/-- Strong prefix condition `(P')`: same as `(P)` with `B_i` replaced by `M_i × V` and `β^l_{N_i}`
replaced by `β^l`. -/
def LabelledTrial.SatisfiesStrongPrefixP {G : VariationalGeometry} (Ω : LabelledTrial G) : Prop :=
  ∀ (i : Fin G.p) (u : Ω.Lle i), 0 < Ω.prefixProb i u →
    (∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
      ((Ω.prob l : ℝ) : ℂ) • G.traceAVToMV i (Ω.branchAV l) else 0) =
    (∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
      ((Ω.prob l : ℝ) : ℂ) • (G.traceToM i (Ω.alpha l) ⊗ₖ Ω.beta l) else 0)

/-- Joint state on `L_i × L_{< i} × C` induced by a classical-quantum state `ρ_{L, C}`
(given as `p_l` and branch `σ_l` on `C`). -/
def cqPrefixStep {p : ℕ} {Label : Fin p → Type} [∀ j, Fintype (Label j)] [∀ j, DecidableEq (Label j)]
    {C : Type} [Fintype C] [DecidableEq C]
    (i : Fin p) (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ) :
    Matrix (Label i × (∀ j : {j : Fin p // j < i}, Label j.1) × C)
           (Label i × (∀ j : {j : Fin p // j < i}, Label j.1) × C) ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      ∑ l : ∀ j, Label j,
        if l i = x.1 ∧ (∀ j : {j : Fin p // j < i}, l j.1 = x.2.1 j) then
          ((prob l : ℝ) : ℂ) * σ l x.2.2 y.2.2
        else 0
    else 0

/-- Step-`i` mutual information `I(L_i : C | L_{< i})` for a cq state `(prob, σ)` on `L × C`. -/
noncomputable def cqStepMI {p : ℕ} {Label : Fin p → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (i : Fin p) (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ) : ℝ :=
  condMutualInfo (cqPrefixStep i prob σ)

/-- Label cost `b^+(Ω) = ∑_i [I(L_i : AV | L_{< i})_Ω - I(L_i : B_i | L_{< i})_Ω]`
(equivalently `∑_i I(L_i : AV \ B_i | B_i L_{< i})_Ω` by the chain rule, display (9.3)). -/
noncomputable def LabelledTrial.labelCostPlus {G : VariationalGeometry} (Ω : LabelledTrial G) : ℝ :=
  ∑ i : Fin G.p,
    (cqStepMI i Ω.prob Ω.branchAV -
     cqStepMI i Ω.prob (fun l => G.traceAVToB i (Ω.branchAV l)))

/-- Label cost `b(Ω) = ∑_i [I(L_i : AV | L_{< i})_Ω - I(L_i : M_i V | L_{< i})_Ω]`
(equivalently `∑_i I(L_i : A \ M_i | M_i V L_{< i})_Ω` by the chain rule, display (9.3)). -/
noncomputable def LabelledTrial.labelCost {G : VariationalGeometry} (Ω : LabelledTrial G) : ℝ :=
  ∑ i : Fin G.p,
    (cqStepMI i Ω.prob Ω.branchAV -
     cqStepMI i Ω.prob (fun l => G.traceAVToMV i (Ω.branchAV l)))

/-- Conditional mutual information `I(A : V | L)_Ω = ∑_l p_l I(A : V)_{Ω_{AV|l}}`
(for classical `L`). -/
noncomputable def LabelledTrial.condMI_AV_given_L {G : VariationalGeometry}
    (Ω : LabelledTrial G) : ℝ :=
  ∑ l : Ω.L, Ω.prob l * mutualInfo (Ω.branchAV l)

/-- A flagged labelled trial `(L, S)` with binary flag `S : Fin 2` recorded alongside `L`
(Corollary 9.7). -/
structure FlaggedLabelledTrial (G : VariationalGeometry) where
  Label : Fin G.p → Type
  [fL : ∀ i, Fintype (Label i)]
  [dL : ∀ i, DecidableEq (Label i)]
  [neL : ∀ i, Nonempty (Label i)]
  jointProb : (∀ i : Fin G.p, Label i) → Fin 2 → ℝ
  jointProb_nonneg : ∀ l s, 0 ≤ jointProb l s
  jointProb_sum_one : ∑ l, ∑ s : Fin 2, jointProb l s = 1
  branch : (∀ i : Fin G.p, Label i) → Fin 2 →
    Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ
  branch_state : ∀ l s, IsState (branch l s)

attribute [instance] FlaggedLabelledTrial.fL FlaggedLabelledTrial.dL FlaggedLabelledTrial.neL

/-- Success probability `q = Pr[S = 1]` of a flagged trial. -/
def FlaggedLabelledTrial.flagProb {G : VariationalGeometry} (F : FlaggedLabelledTrial G) : ℝ :=
  ∑ l, F.jointProb l 1

/-- The unflagged labelled trial `ξ` obtained by forgetting the flag `S`. -/
noncomputable def FlaggedLabelledTrial.forgetFlag {G : VariationalGeometry}
    (F : FlaggedLabelledTrial G) : LabelledTrial G where
  Label := F.Label
  prob l := F.jointProb l 0 + F.jointProb l 1
  prob_nonneg l := add_nonneg (F.jointProb_nonneg l 0) (F.jointProb_nonneg l 1)
  prob_sum_one := by
    have h := F.jointProb_sum_one
    simpa [Fin.sum_univ_two] using h
  branch l :=
    let p := F.jointProb l 0 + F.jointProb l 1
    if hp : 0 < p then
      ((F.jointProb l 0 / p : ℝ) : ℂ) • F.branch l 0 +
      ((F.jointProb l 1 / p : ℝ) : ℂ) • F.branch l 1
    else F.branch l 0
  branch_state l := by
    dsimp only
    split_ifs with hp
    · have h0 := F.jointProb_nonneg l 0
      have h1 := F.jointProb_nonneg l 1
      have ha : (0 : ℂ) ≤ ((F.jointProb l 0 / (F.jointProb l 0 + F.jointProb l 1) : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (div_nonneg h0 hp.le)
      have hb : (0 : ℂ) ≤ ((F.jointProb l 1 / (F.jointProb l 0 + F.jointProb l 1) : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (div_nonneg h1 hp.le)
      refine ⟨((F.branch_state l 0).1.smul ha).add ((F.branch_state l 1).1.smul hb), ?_⟩
      rw [trace_add, trace_smul, trace_smul, (F.branch_state l 0).2, (F.branch_state l 1).2]
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add]
      rw [← add_div, div_self hp.ne', Complex.ofReal_one]
    · exact F.branch_state l 0

/-- The postselected labelled trial `Ω = ξ_{· | S = 1}` when `q = Pr[S = 1] > 0`. -/
noncomputable def FlaggedLabelledTrial.postselect {G : VariationalGeometry}
    (F : FlaggedLabelledTrial G) (hq : 0 < F.flagProb) : LabelledTrial G where
  Label := F.Label
  prob l := F.jointProb l 1 / F.flagProb
  prob_nonneg l := div_nonneg (F.jointProb_nonneg l 1) hq.le
  prob_sum_one := by
    rw [← Finset.sum_div, ← FlaggedLabelledTrial.flagProb, div_self hq.ne']
  branch l := F.branch l 1
  branch_state l := F.branch_state l 1

/-- A hub-only classical-quantum labelled trial `ξ_{LAV}` on `L × (A × V)` (Propositions 9.8 and
9.9), requiring NO global extension to `X`. -/
structure HubLabelledTrial (G : VariationalGeometry) where
  Label : Fin G.p → Type
  [fL : ∀ i, Fintype (Label i)]
  [dL : ∀ i, DecidableEq (Label i)]
  [neL : ∀ i, Nonempty (Label i)]
  prob : (∀ i : Fin G.p, Label i) → ℝ
  prob_nonneg : ∀ l, 0 ≤ prob l
  prob_sum_one : ∑ l, prob l = 1
  branchAV : (∀ i : Fin G.p, Label i) → Matrix (G.A × G.V) (G.A × G.V) ℂ
  branchAV_state : ∀ l, IsState (branchAV l)

attribute [instance] HubLabelledTrial.fL HubLabelledTrial.dL HubLabelledTrial.neL

/-- Full label tuple type `L = ∀ i, L_i` of a hub trial. -/
abbrev HubLabelledTrial.L {G : VariationalGeometry} (ξ : HubLabelledTrial G) : Type :=
  ∀ i : Fin G.p, ξ.Label i

/-- Conditional `A` marginal `α^l = ξ_{A|l}`. -/
def HubLabelledTrial.alpha {G : VariationalGeometry} (ξ : HubLabelledTrial G) (l : ξ.L) :
    Matrix G.A G.A ℂ :=
  partialTraceRight (ξ.branchAV l)

/-- Conditional `V` marginal `β^l = ξ_{V|l}`. -/
def HubLabelledTrial.beta {G : VariationalGeometry} (ξ : HubLabelledTrial G) (l : ξ.L) :
    Matrix G.V G.V ℂ :=
  partialTraceLeft (ξ.branchAV l)

/-- Unlabelled hub marginal `ξ_{AV} = ∑_l p_l ξ_{AV|l}`. -/
def HubLabelledTrial.unlabelledAV {G : VariationalGeometry} (ξ : HubLabelledTrial G) :
    Matrix (G.A × G.V) (G.A × G.V) ℂ :=
  ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.branchAV l

/-- Label cost `b_*(ξ) = ∑_i [I(L_i : AV | L_{< i})_ξ - I(L_i : B_i | L_{< i})_ξ]`. -/
noncomputable def HubLabelledTrial.labelCostPlus {G : VariationalGeometry}
    (ξ : HubLabelledTrial G) : ℝ :=
  ∑ i : Fin G.p,
    (cqStepMI i ξ.prob ξ.branchAV -
     cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)))

/-- Split geometry for Proposition 9.9: each collar and gap splits into near and far parts
`M_i = P_i × M_far_i`, `N_i = Q_i × N_far_i`, `X_i = C_i × F_i`, with near-size budget `h²`
and total-size budget `n`, and leaf Hamiltonian decomposed into far (`MNF`) and near (`PQC`) parts. -/
structure TwoScaleSplit (G : VariationalGeometry) where
  P : Fin G.p → Type
  Mfar : Fin G.p → Type
  Q : Fin G.p → Type
  Nfar : Fin G.p → Type
  Cnear : Fin G.p → Type
  Ffar : Fin G.p → Type
  [fP : ∀ i, Fintype (P i)] [dP : ∀ i, DecidableEq (P i)] [neP : ∀ i, Nonempty (P i)]
  [fMf : ∀ i, Fintype (Mfar i)] [dMf : ∀ i, DecidableEq (Mfar i)] [neMf : ∀ i, Nonempty (Mfar i)]
  [fQ : ∀ i, Fintype (Q i)] [dQ : ∀ i, DecidableEq (Q i)] [neQ : ∀ i, Nonempty (Q i)]
  [fNf : ∀ i, Fintype (Nfar i)] [dNf : ∀ i, DecidableEq (Nfar i)] [neNf : ∀ i, Nonempty (Nfar i)]
  [fC : ∀ i, Fintype (Cnear i)] [dC : ∀ i, DecidableEq (Cnear i)] [neC : ∀ i, Nonempty (Cnear i)]
  [fF : ∀ i, Fintype (Ffar i)] [dF : ∀ i, DecidableEq (Ffar i)] [neF : ∀ i, Nonempty (Ffar i)]
  eqM : ∀ i, G.M i ≃ P i × Mfar i
  eqN : ∀ i, G.N i ≃ Q i × Nfar i
  eqX : ∀ i, G.X_leaf i ≃ Cnear i × Ffar i
  h : ℝ
  n_sites : ℝ
  C₁ : ℝ
  J_loc : ℝ
  hh : 1 ≤ h
  hn : 1 ≤ n_sites
  hC₁ : 0 < C₁
  hJloc : 0 < J_loc
  near_dim_bound : ∀ i,
    Real.log (Fintype.card (P i) : ℝ) + Real.log (Fintype.card (Q i) : ℝ) +
    Real.log (Fintype.card (Cnear i) : ℝ) ≤ C₁ * h ^ 2
  far_dim_bound : ∀ i,
    Real.log (Fintype.card (Mfar i) : ℝ) + Real.log (Fintype.card (Nfar i) : ℝ) +
    Real.log (Fintype.card (Ffar i) : ℝ) ≤ C₁ * n_sites

attribute [instance] TwoScaleSplit.fP TwoScaleSplit.dP TwoScaleSplit.neP
  TwoScaleSplit.fMf TwoScaleSplit.dMf TwoScaleSplit.neMf
  TwoScaleSplit.fQ TwoScaleSplit.dQ TwoScaleSplit.neQ
  TwoScaleSplit.fNf TwoScaleSplit.dNf TwoScaleSplit.neNf
  TwoScaleSplit.fC TwoScaleSplit.dC TwoScaleSplit.neC
  TwoScaleSplit.fF TwoScaleSplit.dF TwoScaleSplit.neF

/-- Map a leaf state on `X_i × (M_i × N_i)` into `(C_i × F_i) × (P_i × Mfar_i) × (Q_i × Nfar_i)`
via the split equivalences. -/
def TwoScaleSplit.leafToSplit {G : VariationalGeometry} (S : TwoScaleSplit G) (i : Fin G.p)
    (ρ : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
    Matrix ((S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i))
           ((S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i)) ℂ :=
  fun x y =>
    ρ ((S.eqX i).symm x.1, (S.eqM i).symm x.2.1, (S.eqN i).symm x.2.2)
      ((S.eqX i).symm y.1, (S.eqM i).symm y.2.1, (S.eqN i).symm y.2.2)

/-- Reindex a matrix by a bijection `e : β ≃ α`. -/
def reindexMat {α β : Type*} (e : β ≃ α) (M : Matrix α α ℂ) : Matrix β β ℂ :=
  fun x y => M (e x) (e y)

/-- Per-leaf compatible labelled extensions on `L × X_i × B_i` agreeing with `ξ` on `L B_i` and
with `γ` on `X_i B_i` once `L` is forgotten (Proposition 9.9). -/
def CompatibleLeafExtensions {G : VariationalGeometry} (ξ : HubLabelledTrial G)
    (γ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ)
    (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) : Prop :=
  (∀ i l, IsState (leafExt i l)) ∧
  (∀ i l, partialTraceLeft (leafExt i l) = G.traceAVToB i (ξ.branchAV l)) ∧
  (∀ i, (∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • leafExt i l) = G.traceAVXToLeaf i γ)

/-- The five two-scale conditional mutual information bounds (display (9.8)) averaged over `L = l`
in the per-leaf labelled extension `leafExt`:
`I(M:N|L) ≤ z`, `I(P:FN|ML) ≤ z`, `I(Q:FM|NL) ≤ z`, `I(P:FNQ|ML) ≤ x`, `I(Q:FMP|NL) ≤ x`. -/
def TwoScaleCMIBounds {G : VariationalGeometry} (S : TwoScaleSplit G)
    (ξ : HubLabelledTrial G)
    (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (z x : ℝ) : Prop :=
  ∀ i : Fin G.p,
    let ρ_l := fun l : ξ.L => S.leafToSplit i (leafExt i l)
    -- 1. I(M : N | L) ≤ z
    (∑ l : ξ.L, ξ.prob l *
      mutualInfo (fun (a b : S.Mfar i × S.Nfar i) =>
        ∑ c : S.Cnear i, ∑ f : S.Ffar i, ∑ p_ : S.P i, ∑ q : S.Q i,
          ρ_l l ((c, f), (p_, a.1), (q, a.2)) ((c, f), (p_, b.1), (q, b.2)))) ≤ z ∧
    -- 2. I(P : FN | ML) ≤ z
    (∑ l : ξ.L, ξ.prob l *
      condMutualInfo (fun (a b : S.P i × S.Mfar i × (S.Ffar i × S.Nfar i)) =>
        ∑ c : S.Cnear i, ∑ q : S.Q i,
          ρ_l l ((c, a.2.2.1), (a.1, a.2.1), (q, a.2.2.2))
                ((c, b.2.2.1), (b.1, b.2.1), (q, b.2.2.2)))) ≤ z ∧
    -- 3. I(Q : FM | NL) ≤ z
    (∑ l : ξ.L, ξ.prob l *
      condMutualInfo (fun (a b : S.Q i × S.Nfar i × (S.Ffar i × S.Mfar i)) =>
        ∑ c : S.Cnear i, ∑ p_ : S.P i,
          ρ_l l ((c, a.2.2.1), (p_, a.2.2.2), (a.1, a.2.1))
                ((c, b.2.2.1), (p_, b.2.2.2), (b.1, b.2.1)))) ≤ z ∧
    -- 4. I(P : FNQ | ML) ≤ x
    (∑ l : ξ.L, ξ.prob l *
      condMutualInfo (fun (a b : S.P i × S.Mfar i × (S.Ffar i × S.Nfar i × S.Q i)) =>
        ∑ c : S.Cnear i,
          ρ_l l ((c, a.2.2.1), (a.1, a.2.1), (a.2.2.2.2, a.2.2.2.1))
                ((c, b.2.2.1), (b.1, b.2.1), (b.2.2.2.2, b.2.2.2.1)))) ≤ x ∧
    -- 5. I(Q : FMP | NL) ≤ x
    (∑ l : ξ.L, ξ.prob l *
      condMutualInfo (fun (a b : S.Q i × S.Nfar i × (S.Ffar i × S.Mfar i × S.P i)) =>
        ∑ c : S.Cnear i,
          ρ_l l ((c, a.2.2.1), (a.2.2.2.2, a.2.2.2.1), (a.1, a.2.1))
                ((c, b.2.2.1), (b.2.2.2.2, b.2.2.2.1), (b.1, b.2.1)))) ≤ x

/-- Energy split hypothesis for leaf `i`: `H_i = H_{i,near} + H_{i,far}` where `H_{i,near}` has
operator norm `≤ J_loc * C₁ * h²` and `H_{i,far}` acts only on `(F_i, Mfar_i, Nfar_i)` with
operator norm `≤ J_loc * C₁ * n`. -/
def LeafEnergySplit {G : VariationalGeometry} (S : TwoScaleSplit G)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) : Prop :=
  ∀ i : Fin G.p,
    ∃ (Hnear : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
      (Hfar : Matrix (S.Ffar i × S.Mfar i × S.Nfar i) (S.Ffar i × S.Mfar i × S.Nfar i) ℂ),
      Hnear.IsHermitian ∧ Hfar.IsHermitian ∧
      opNorm Hnear ≤ S.J_loc * S.C₁ * S.h ^ 2 ∧
      opNorm Hfar ≤ S.J_loc * S.C₁ * S.n_sites ∧
      ∀ x y,
        S.leafToSplit i (Hleaf i) x y =
          S.leafToSplit i Hnear x y +
          if x.1.1 = y.1.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2.1 = y.2.2.1 then
            Hfar (x.1.2, x.2.1.2, x.2.2.2) (y.1.2, y.2.1.2, y.2.2.2)
          else 0

end VariationalSetup

/-! ### WP7 definitions: Proposition 9.11 (B5), Proposition 9.13(a) (B9a), Remark B.3(2) -/

section WP7Defs

/-- `GHZ_p` state vector `(|0⋯0⟩ + |1⋯1⟩) / √2` on `p` qubits `Fin p → Fin 2`. -/
noncomputable def ghzVec (p : ℕ) : (Fin p → Fin 2) → ℂ :=
  fun b =>
    if b = (fun _ => 0) ∨ b = (fun _ => 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Controlled product filter `R̂ = ⨂_i (|0⟩⟨0| ⊗ R_{1,i} + |1⟩⟨1| ⊗ R_{2,i})` on
`(Fin p → Fin 2) × (∀ i, α i)`. -/
def controlledProductR {p : ℕ} {α : Fin p → Type*}
    (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    Matrix ((Fin p → Fin 2) × (∀ i, α i)) ((Fin p → Fin 2) × (∀ i, α i)) ℂ :=
  fun x y =>
    if x.1 = y.1 then
      ∏ i : Fin p, if x.1 i = 0 then R₁ i (x.2 i) (y.2 i) else R₂ i (x.2 i) (y.2 i)
    else 0

/-- Classical Shannon entropy (in nats) of a finite probability distribution `P : α → ℝ`. -/
noncomputable def shannonEntropyNats {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ x : α, Real.negMulLog (P x)

/-- Classical conditional mutual information `I(X : Z | Y)` in nats for a joint law `P` on
`α × β × γ` (conditioning on the middle slot `β`, matching `condMutualInfo`). -/
noncomputable def classicalCMI {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) : ℝ :=
  shannonEntropyNats (fun ab : α × β => ∑ c : γ, P (ab.1, ab.2, c)) +
  shannonEntropyNats (fun bc : β × γ => ∑ a : α, P (a, bc.1, bc.2)) -
  shannonEntropyNats (fun b : β => ∑ a : α, ∑ c : γ, P (a, b, c)) -
  shannonEntropyNats P

/-- Proposition 9.13(a): joint distribution BEFORE regeneration of `(M₁, M₂, N₁, N₂, L₁, L₂)`
where `M₁, M₂, Z` are independent fair bits, `N₁ = N₂ = Z`, `L_i = M_i ⊕ Z`. -/
noncomputable def recoveredBefore (x : Bool × Bool × Bool × Bool × Bool × Bool) : ℝ :=
  let (m1, m2, n1, n2, l1, l2) := x
  if n1 = n2 ∧ l1 = xor m1 n1 ∧ l2 = xor m2 n1 then (1 / 8 : ℝ) else 0

/-- Proposition 9.13(a): joint distribution AFTER regeneration of `(M₁, M₂, N₁, N₂, L₁, L₂)`
where `Z'` is a fresh independent fair bit and `N₁ = N₂ = Z'`, while `(M₁, M₂, L₁, L₂)` keep their
joint law from `(M₁, M₂, Z)`. -/
noncomputable def recoveredAfter (x : Bool × Bool × Bool × Bool × Bool × Bool) : ℝ :=
  let (m1, m2, n1, n2, l1, l2) := x
  if n1 = n2 ∧ xor l1 m1 = xor l2 m2 then (1 / 16 : ℝ) else 0

/-- Classical binary relative entropy (KL divergence) in nats:
`d_2(q ‖ p) = q log(q/p) + (1-q) log((1-q)/(1-p))`. -/
noncomputable def binaryKL (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

end WP7Defs

end ThermalTriviality
