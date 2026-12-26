-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import ThermalTriviality.Defs.QuantumInfo
public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Defs.LatticeTheoremD
public import ThermalTriviality.Defs.TwoScaleLattice
public import ThermalTriviality.Defs.Consistency
public import ThermalTriviality.Proofs.Arithmetic
public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Proofs.Hidden
public import ThermalTriviality.Proofs.RelApprox
public import ThermalTriviality.Proofs.SingleBlock
public import ThermalTriviality.Proofs.SwapBranch
public import ThermalTriviality.Proofs.HiddenMatrix
public import ThermalTriviality.Proofs.HiddenBall
public import ThermalTriviality.Proofs.BarrierFragments
public import ThermalTriviality.Proofs.WitnessAndDuality
public import ThermalTriviality.Proofs.VariationalComparison
public import ThermalTriviality.Proofs.TwoScale
public import ThermalTriviality.Proofs.OwnStepsClosed
public import ThermalTriviality.Proofs.Section8Core
public import ThermalTriviality.Proofs.Section8Variance
public import ThermalTriviality.Proofs.Section8TheoremD
public import ThermalTriviality.Proofs.Section8TheoremD3

/-!
# The paper's finite-dimensional claims (version 4)

One theorem per formalized claim, named by the paper's numbering:
* **Section 8 (Theorem D / Theorem 8.1, Lemmas 8.2 & 8.3):** uniform exponential joint multi-test
  separability in all three parts `(D1)`, `(D2)`, `(D3)`, thermal-mirror moment bound (Lemma 8.2)
  with enlarged-region localization `Uplus`, and decay-free variance floor (Lemma 8.3), conditional
  on the split published primitives `GoILocalityInputs`, `GoIDoubledGibbsInputs`, and
  `GoILemma318Input`.
* **Section 9.1–9.3 (Variational reduction):** Lemma 9.1(a),(b),(c), Remark 9.3, Lemma 9.4 and
  monotonicity, Theorem 9.6 under `(P)` and `(P')`, Corollary 9.7 (postselected labels),
  Proposition 9.8 (per-pair criterion), and Proposition 9.9 (two-scale criterion).
* **Section 9.5 & Appendix B (Barriers):** two-arm lower-bound half of Part I display (2.4)
  (`eq_2_4_lower`), Barrier B3 (`barrier_B3_formula`, `barrier_B3_swap`, `barrier_B3_cmi`),
  Propositions 9.10 (B4), 9.11 (B5), 9.12 (B7), 9.13(a)(b)(c) + Cor 9.7 remark (B9), 9.14 (B10),
  Lemma B.2, Proposition B.1 (B6, unconditional + ball bound `prop_B_1_iii_ball` + combined
  `prop_B_1_full`), and Remark B.3(i),(ii).
-/

@[expose] public section

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section Duality

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Display (2.4), lower-bound half: a block-positive `W` with `-Q ≤ W ≤ Q` gives
`d_ρ(Q) ≥ -Tr (ρ W)`. -/
theorem eq_2_4_lower (ρ Q W : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.IsHermitian) (hQ : Q.PosDef)
    (hW : BlockPositive W) (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef) :
    -(ρ * W).trace.re ≤ sepDist ρ Q :=
  eq_2_4_lower_proof ρ Q W hρ hQ hW hWQ hQW

end Duality

section B3

/-- Barrier B3 (Section 9.5), the closed form: for even `d ≥ 2` and `k = d/2 + 1`,
`log (C(d,k-1)² / (C(d,k-2) C(d,k))) = log (k(d-k+2) / ((k-1)(d-k+1))) = 2 log (1 + 2/d)`,
and `2 log (1 + 2/d) → 0`. -/
theorem barrier_B3_formula :
    (∀ d : ℕ, 2 ≤ d → Even d →
      Real.log (((d.choose (d / 2)) : ℝ) ^ 2 /
          (((d.choose (d / 2 - 1)) : ℝ) * (d.choose (d / 2 + 1) : ℝ))) =
        Real.log (((d / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 2) /
          ((((d / 2 + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 1))) ∧
      Real.log (((d / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 2) /
          ((((d / 2 + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 1))) =
        2 * Real.log (1 + 2 / (d : ℝ))) ∧
    Tendsto (fun d : ℕ => 2 * Real.log (1 + 2 / (d : ℝ))) atTop (𝓝 0) :=
  barrier_B3_formula_proof

/-- Barrier B3 (Section 9.5), the swap test: every separable operator has nonnegative swap
expectation; the normalized antisymmetric projector `ω` is a state with swap expectation `-1`;
hence `‖ω - σ‖₁ ≥ 1` for every separable state `σ`. -/
theorem barrier_B3_swap (d : ℕ) (hd : 2 ≤ d) :
    (∀ σ ∈ SepCone (Fin d) (Fin d), 0 ≤ (swapOp d * σ).trace.re) ∧
      IsState (antisymState d) ∧ (swapOp d * antisymState d).trace = -1 ∧
      ∀ σ ∈ SepState (Fin d) (Fin d), 1 ≤ traceNorm (antisymState d - σ) :=
  barrier_B3_swap_proof d hd

end B3

section B4

/-- Proposition 9.10(a): if a separable `J` satisfies `(1 - δ) G ≤ J ≤ (1 + δ) G` with `δ < 1`,
then `(1 - δ) η / 2 - δ ε ≤ √((1 + δ)² (1 + ε) ε)`. -/
theorem prop_9_10_a (η ε δ : ℝ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hJ : J ∈ SepCone (Fin 2) (Fin 2))
    (hlo : (J - ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef)
    (hhi : (((1 + δ : ℝ) : ℂ) • relApproxG η ε - J).PosSemidef) :
    (1 - δ) * η / 2 - δ * ε ≤ Real.sqrt ((1 + δ) ^ 2 * (1 + ε) * ε) :=
  prop_9_10_a_proof η ε δ hη hε hδ0 hδ J hJ hlo hhi

/-- Proposition 9.10(a), "this fails when `ε = o(η²)`": for fixed `0 ≤ δ < 1` there is `c > 0`
such that no separable `J` satisfies `(1 - δ) G ≤ J ≤ (1 + δ) G` once `0 < η ≤ 1` and
`0 ≤ ε ≤ c η²`. -/
theorem prop_9_10_a_fails (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ η ε : ℝ, 0 < η → η ≤ 1 → 0 ≤ ε → ε ≤ c * η ^ 2 →
      ∀ J ∈ SepCone (Fin 2) (Fin 2),
        ¬ ((J - ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef ∧
          (((1 + δ : ℝ) : ℂ) • relApproxG η ε - J).PosSemidef) :=
  prop_9_10_a_fails_proof δ hδ0 hδ

/-- Proposition 9.10(a), the parenthetical: if `1 - δ ≤ ε / (1 + ε)`, then `J = ε I` works. -/
theorem prop_9_10_a_scalar (η ε δ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (h : 1 - δ ≤ ε / (1 + ε)) :
    (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈ SepCone (Fin 2) (Fin 2) ∧
      ((ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef ∧
      (((1 + δ : ℝ) : ℂ) • relApproxG η ε -
          (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
  prop_9_10_a_scalar_proof η ε δ hη0 hη1 hε hδ0 h

/-- Proposition 9.10(b): for `0 < η ≤ 1/2`, `0 < ε ≤ 1/4` and `G = (1 - 4ε)|ψ⟩⟨ψ| + ε I`, every
separable `J` with `J ≤ M G` has `Tr J ≤ 3 M ε / η`. -/
theorem prop_9_10_b (η ε M : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hJ : J ∈ SepCone (Fin 2) (Fin 2))
    (hJM : ((M : ℂ) • lowerApproxG η ε - J).PosSemidef) :
    J.trace.re ≤ 3 * M * ε / η :=
  prop_9_10_b_proof η ε M hη0 hη1 hε0 hε1 J hJ hJM

end B4

section B7

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Proposition 9.12, first item: every separable `σ` has `PR_σ ≤ 1`. -/
theorem prop_9_12_i (σ : Matrix (ι × κ) (ι × κ) ℂ) (hσ : σ ∈ SepCone ι κ) (s₁ s₁' : ι)
    (s₂ s₂' : κ) (h₁ : s₁ ≠ s₁') (h₂ : s₂ ≠ s₂') (hγ₁ : 0 < (σ (s₁, s₂') (s₁, s₂')).re)
    (hγ₂ : 0 < (σ (s₁', s₂) (s₁', s₂)).re) :
    PR σ s₁ s₁' s₂ s₂' ≤ 1 :=
  prop_9_12_i_proof σ hσ s₁ s₁' s₂ s₂' h₁ h₂ hγ₁ hγ₂

/-- Proposition 9.12, second item: `PR` is invariant under diagonal product congruences
`ρ ↦ D ρ D†` with `D = diag(x) ⊗ diag(y)` invertible. -/
theorem prop_9_12_ii (ρ : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) (y : κ → ℂ) (hx : ∀ i, x i ≠ 0)
    (hy : ∀ j, y j ≠ 0) (s₁ s₁' : ι) (s₂ s₂' : κ) :
    PR ((diagonal x ⊗ₖ diagonal y) * ρ * (diagonal x ⊗ₖ diagonal y)ᴴ) s₁ s₁' s₂ s₂' =
      PR ρ s₁ s₁' s₂ s₂' :=
  prop_9_12_ii_proof ρ x y hx hy s₁ s₁' s₂ s₂'

/-- Proposition 9.12, third item: for every `Q` diagonal in the product basis with positive entries
`q`, `d_ρ(Q) ≥ 2 (√PR_ρ - 1) x` for every `0 ≤ x ≤ min {q(s₁s₂') γ₁, q(s₁'s₂) γ₂,
√(q(s) q(s') γ₁ γ₂)}`. -/
theorem prop_9_12_iii (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) (s₁ s₁' : ι)
    (s₂ s₂' : κ) (h₁ : s₁ ≠ s₁') (h₂ : s₂ ≠ s₂') (hγ₁ : 0 < (ρ (s₁, s₂') (s₁, s₂')).re)
    (hγ₂ : 0 < (ρ (s₁', s₂) (s₁', s₂)).re) (q : ι × κ → ℝ) (hq : ∀ p, 0 < q p) (x : ℝ)
    (hx0 : 0 ≤ x) (hx₁ : x ≤ q (s₁, s₂') * (ρ (s₁, s₂') (s₁, s₂')).re)
    (hx₂ : x ≤ q (s₁', s₂) * (ρ (s₁', s₂) (s₁', s₂)).re)
    (hx₃ : x ≤ Real.sqrt (q (s₁, s₂) * q (s₁', s₂') * (ρ (s₁, s₂') (s₁, s₂')).re *
      (ρ (s₁', s₂) (s₁', s₂)).re)) :
    2 * (Real.sqrt (PR ρ s₁ s₁' s₂ s₂') - 1) * x ≤ sepDist ρ (diagonal fun p => (q p : ℂ)) :=
  prop_9_12_iii_of_dual (fun ρ Q W => eq_2_4_lower ρ Q W) ρ hρ s₁ s₁' s₂ s₂' h₁ h₂ hγ₁ hγ₂ q hq x
    hx0 hx₁ hx₂ hx₃

end B7

section B9

/-- Proposition 9.13(b): with collider labels, the product replacement gives
`P(M, N) = (9, 11, 11, 9)/40`, whose Shannon entropy is `1.9928 < 2` bits (to four decimals). -/
theorem prop_9_13_b :
    colliderReplaced false false = 9 / 40 ∧ colliderReplaced false true = 11 / 40 ∧
      colliderReplaced true false = 11 / 40 ∧ colliderReplaced true true = 9 / 40 ∧
      entropyBits colliderReplaced < 2 ∧
      |entropyBits colliderReplaced - 1.9928| < 1 / 20000 :=
  prop_9_13_b_proof

/-- Proposition 9.13(c): for `0 < a < 1/√2`, `0 ≤ δ ≤ 1` and `ρ = (1 - δ)|ψ⟩⟨ψ| + δ I/4`,
`‖ρ - |00⟩⟨00|‖₁ ≤ 2a + 2δ`, yet every separable state `σ` with `q σ ≤ ρ` has
`q ≤ 3δ / (4a²)`. -/
theorem prop_9_13_c (a δ : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / Real.sqrt 2) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    traceNorm (branchRho a δ - proj (ket2 0 0)) ≤ 2 * a + 2 * δ ∧
      ∀ σ ∈ SepState (Fin 2) (Fin 2), ∀ q : ℝ, (branchRho a δ - (q : ℂ) • σ).PosSemidef →
        q ≤ 3 * δ / (4 * a ^ 2) :=
  prop_9_13_c_proof a δ ha0 ha1 hδ0 hδ1

end B9

section B10

/-- Proposition 9.14: if `V ≥ 0` entrywise in a product basis of two `d`-dimensional registers and
`‖V‖ ≤ 1`, then `⟨u ⊗ u| V |u ⊗ u⟩ ≥ ‖V‖₂² / d²` with `u = d^{-1/2} Σ_j |j⟩`. -/
theorem prop_9_14 (d : ℕ) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV : ∀ p q, 0 ≤ V p q) (hnorm : opNorm V ≤ 1) :
    (Vᴴ * V).trace.re / (d : ℝ) ^ 2 ≤
      (prodElem V (uniformVec d) (uniformVec d) (uniformVec d) (uniformVec d)).re :=
  prop_9_14_proof d V hV hnorm

end B10

section Hidden

/-- Lemma B.2: for all sufficiently large `m` there is a matrix `V` on `ℂ^d ⊗ ℂ^d`, `d = 2 ^ (3 m)`,
with `‖V‖ ≤ 1`, `‖V^{T₂}‖ ≤ 1`, `Tr (V† V) / D ≥ 1/200` (`D = d²`) and every product matrix element
`⟨a ⊗ b| V |c ⊗ e⟩` between unit vectors of modulus at most `√ε / 1000`, `ε = e^{-m}`
(display (B.1)). -/
theorem lem_B_2 : HiddenMatrixLemma :=
  lem_B_2_proof

/-- Proposition B.1 (hidden coherence): its matrix clauses, excluding the ball bound of item (iii),
given Lemma B.2, whose conclusion (B.1) enters as the hypothesis `HiddenMatrixLemma`. For every
sufficiently large `m`, with `ε = e^{-m}`, there is a state `ρ` on two arms of `m` flag qubits and
`3m` register qubits each, and a separable state `S`, such that:
(i) `ρ` has positive partial transpose and `λ_min(ρ) ≥ e^{-c m}` for a constant `c`;
(ii) for every positive product operator `P = P₁ ⊗ P₂`,
`‖√P (ρ - S) √P‖₁ ≤ √ε / (1 - √ε) · Tr (P ρ)`;
(iii) the weights `Q₀ = I` and the flag tilt `Q₁` satisfy `Tr (ρ Q₀) = Tr (ρ Q₁) = 1`;
(iv) `d_ρ((Q₀ + Q₁)/2) ≥ 1/2000`. -/
theorem prop_B_1 (hB2 : HiddenMatrixLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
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
        (1 / 2000 : ℝ) ≤ sepDist ρ ((1 / 2 : ℂ) • (1 + flagTilt m)) :=
  prop_B_1_proof hB2

/-- Proposition B.1 (hidden coherence), its matrix clauses (excluding the ball bound of item (iii)),
with Lemma B.2 proved: items (i)–(iv) as in `prop_B_1`, with no hypothesis. -/
theorem prop_B_1_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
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
        (1 / 2000 : ℝ) ≤ sepDist ρ ((1 / 2 : ℂ) • (1 + flagTilt m)) :=
  prop_B_1 lem_B_2

/-- Proposition B.1(iii), the ball bound (2.5) for the weights `Q₀ = I`, `Q₁` (the flag tilt) and
`(Q₀ + Q₁)/2`, with flag qubit `k` of each arm placed at the point `k` of a line (the two lines side
by side). For every center `x` and radius `r`, and every `O` supported in the ball of radius `r`
about `x` (more generally, every `O` whose entries vanish between basis words that differ at a flag
`k` with `|k - x| > r`), `R = √Q` satisfies `‖R^{±1} O R^{∓1}‖ ≤ e^{2(1 + r)} ‖O‖`, a bound
independent of `m`. -/
theorem prop_B_1_iii_ball (m : ℕ) (x : ℤ) (r : ℕ)
    (O : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)
    (hO : ∀ p q, O p q ≠ 0 → ∀ k : Fin m, (r : ℤ) < |((k : ℕ) : ℤ) - x| →
      p.1.1 k = q.1.1 k ∧ p.2.1 k = q.2.1 k)
    (Q : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)
    (hQ : Q = 1 ∨ Q = flagTilt m ∨ Q = (1 / 2 : ℂ) • (1 + flagTilt m)) :
    opNorm (psdSqrt Q * O * (psdSqrt Q)⁻¹) ≤ Real.exp (2 * (1 + r)) * opNorm O ∧
      opNorm ((psdSqrt Q)⁻¹ * O * psdSqrt Q) ≤ Real.exp (2 * (1 + r)) * opNorm O :=
  prop_B_1_iii_ball_proof m x r O hO Q hQ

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
        opNorm ((psdSqrt Q)⁻¹ * O * psdSqrt Q) ≤ Real.exp (2 * (1 + r)) * opNorm O) :=
  ⟨prop_B_1_unconditional, prop_B_1_iii_ball⟩

/-- Remark B.3, first item: at fixed `D = d²`, the bound `√ε / 1000` on product matrix elements
forces `Tr (V† V) / D ≤ D ε / 10⁶`. -/
theorem rem_B_3_i (d : ℕ) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : ∀ a b c e : Fin d → ℂ, IsUnitVec a → IsUnitVec b → IsUnitVec c → IsUnitVec e →
      ‖prodElem V a b c e‖ ≤ Real.sqrt ε / 1000) :
    (Vᴴ * V).trace.re / (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * ε / 10 ^ 6 :=
  rem_B_3_i_proof d V ε hε hV

/-- Remark B.3, second item: single-site flag-flip relative-entropy lower bound
(`π = 1 / (1 + e^{1/2})`, `m ≥ 2`) giving `d₂(q ‖ p) ≥ q log(1/p) - log 2 = Ω(m) > 2 β J` for
large `m`, together with the fixed-`(β, J)` local Gibbs unitary relative-entropy bound
`D(X ρ_β X† ‖ ρ_β) = β Tr[ρ_β(X† H X - H)] ≤ 2 β J`. -/
theorem rem_B_3_ii (β J : ℝ) (hβ : 0 < β) (hJ : 0 < J) :
    let π : ℝ := 1 / (1 + Real.exp (1 / 2))
    ((1 - π) * Real.exp (-(1 / 2 : ℝ)) + π * Real.exp (1 / 2) = 1) ∧
    (∀ m : ℕ, 2 ≤ m →
      let p : ℝ := (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)
      let q_lo : ℝ := (99 / 100 : ℝ) * (2 / (3 + Real.exp (-(m : ℝ))))
      0 < p ∧ p < 1 ∧ (495 / 1000 : ℝ) ≤ q_lo ∧ q_lo < 1 ∧
      ∀ q : ℝ, q_lo ≤ q → q < 1 →
        q * Real.log (1 / p) - Real.log 2 ≤ binaryKL q p) ∧
    (∀ᶠ m : ℕ in atTop,
      let p : ℝ := (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)
      let q_lo : ℝ := (99 / 100 : ℝ) * (2 / (3 + Real.exp (-(m : ℝ))))
      ∀ q : ℝ, q_lo ≤ q → q < 1 → 2 * β * J < binaryKL q p) ∧
    (∀ {D d : ℕ} (hd : 1 ≤ d) {Λ : Finset (Site D)}
        (H : LocalHamiltonian (d := d) Λ),
        (H.maxDegree : ℝ) * H.strength ≤ J →
        ∀ (x₀ : Site D), x₀ ∈ Λ →
        ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        Xᴴ * X = 1 → X * Xᴴ = 1 → SupportedOn {x₀} X →
        let ρβ := gibbsState (((β : ℝ) : ℂ) • H.total)
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ =
          β * (ρβ * (Xᴴ * H.total * X - H.total)).trace.re ∧
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ ≤ 2 * β * J) :=
  rem_B_3_ii_lattice_proof β J hβ hJ

end Hidden

section RemainingBarriers

/-- Barrier B3 (Section 9.5), CMI equality and antisymmetric entanglement / classical-extension
obstruction from `[CSW12]`. -/
theorem barrier_B3_cmi (hCSW : CSW12Input) (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    let k := d / 2 + 1
    ∃ ω : Matrix (Fin d × (Fin (k - 2) → Fin d) × Fin d)
                 (Fin d × (Fin (k - 2) → Fin d) × Fin d) ℂ,
      IsState ω ∧
      partialTraceMiddle ω = antisymState d ∧
      condMutualInfo ω =
        Real.log (((d.choose (k - 1)) : ℝ) ^ 2 /
          (((d.choose (k - 2)) : ℝ) * (d.choose k : ℝ))) ∧
      condMutualInfo ω = 2 * Real.log (1 + 2 / (d : ℝ)) ∧
      (∀ σ ∈ SepState (Fin d) (Fin d), 1 ≤ traceNorm (partialTraceMiddle ω - σ)) ∧
      (∀ (L : Type) [Fintype L] (p : L → ℝ)
        (ρ_cond σ_sep : L → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        (∀ l, 0 ≤ p l) → (∑ l, p l = 1) →
        (∑ l, ((p l : ℝ) : ℂ) • ρ_cond l) = partialTraceMiddle ω →
        (∀ l, σ_sep l ∈ SepState (Fin d) (Fin d)) →
        1 ≤ ∑ l, p l * traceNorm (ρ_cond l - σ_sep l)) :=
  barrier_B3_cmi_proof hCSW d hd heven

/-- Proposition 9.11(a) (Barrier B5): `‖√Q X √Q‖₁ ≤ (e₁₁ + e₂₂)/2 + e₁₂`. -/
theorem prop_9_11_a {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hR₁ : ∀ i, (R₁ i).PosDef) (hR₂ : ∀ i, (R₂ i).PosDef)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) (hX : X.IsHermitian) :
    let R1 := kronPi R₁
    let R2 := kronPi R₂
    let Q := (1 / 2 : ℂ) • (R1 * R1 + R2 * R2)
    traceNorm (psdSqrt Q * X * psdSqrt Q) ≤
      (traceNorm (R1 * X * R1) + traceNorm (R2 * X * R2)) / 2 +
        traceNorm (R1 * X * R2) :=
  prop_9_11_a_proof R₁ R₂ hR₁ hR₂ X hX

/-- Proposition 9.11(b) (Barrier B5): controlled product `R̂ (|GHZ_p⟩⟨GHZ_p| ⊗ X) R̂` is supported
on `span{|0⋯0⟩, |1⋯1⟩} ⊗ H_U` and isometrically equivalent to `√Q X √Q`. -/
theorem prop_9_11_b {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hp : 1 ≤ p) (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hR₁ : ∀ i, (R₁ i).PosDef) (hR₂ : ∀ i, (R₂ i).PosDef)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) (hX : X.IsHermitian) :
    let R1 := kronPi R₁
    let R2 := kronPi R₂
    let Q := (1 / 2 : ℂ) • (R1 * R1 + R2 * R2)
    let Rhat := controlledProductR R₁ R₂
    let G := Rhat * (proj (ghzVec p) ⊗ₖ X) * Rhat
    (∀ x y : (Fin p → Fin 2) × (∀ i, α i),
      G x y ≠ 0 →
        (x.1 = (fun _ => 0) ∨ x.1 = (fun _ => 1)) ∧
        (y.1 = (fun _ => 0) ∨ y.1 = (fun _ => 1))) ∧
    ∃ V : Matrix ((Fin p → Fin 2) × (∀ i, α i)) (∀ i, α i) ℂ,
      Vᴴ * V = 1 ∧ G = V * (psdSqrt Q * X * psdSqrt Q) * Vᴴ :=
  prop_9_11_b_proof hp R₁ R₂ hR₁ hR₂ X hX

/-- Proposition 9.13(a) (Barrier B9a): recovered labels preserve unlabelled marginals and give
conditional independence while `I(L₂ : M₁ | M₂ N₁ N₂ L₁)` jumps `0 → log 2`. -/
theorem prop_9_13_a :
    (∀ m1 m2 n1 n2 : Bool,
      (∑ l1 : Bool, ∑ l2 : Bool, recoveredBefore (m1, m2, n1, n2, l1, l2)) =
      (∑ l1 : Bool, ∑ l2 : Bool, recoveredAfter (m1, m2, n1, n2, l1, l2))) ∧
    (classicalCMI (fun t : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) =>
      recoveredAfter (t.1.1, t.1.2, t.2.2.1, t.2.2.2, t.2.1.1, t.2.1.2)) = 0) ∧
    (classicalCMI (fun t : Bool × (Bool × Bool × Bool × Bool) × Bool =>
      recoveredBefore (t.2.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2, t.1)) = 0) ∧
    (classicalCMI (fun t : Bool × (Bool × Bool × Bool × Bool) × Bool =>
      recoveredAfter (t.2.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2, t.1)) =
        Real.log 2) :=
  prop_9_13_a_proof

/-- Proposition 9.13(c), Corollary 9.7 penalty remark: `-log q + p h₂(q)/q` diverges as `q ↓ 0`,
is at least `1 - q` (and strictly positive) on `(0, 1)`, and tends to `0` as `q ↑ 1`. -/
theorem prop_9_13_c_cor_9_7_remark (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun q : ℝ => -Real.log q + (p : ℝ) * Real.binEntropy q / q) (𝓝[>] 0) atTop ∧
    (∀ q : ℝ, 0 < q → q < 1 → 1 - q ≤ -Real.log q + (p : ℝ) * Real.binEntropy q / q) ∧
    (∀ q : ℝ, 0 < q → q < 1 → 0 < -Real.log q + (p : ℝ) * Real.binEntropy q / q) ∧
    Tendsto (fun q : ℝ => -Real.log q + (p : ℝ) * Real.binEntropy q / q) (𝓝[<] 1) (𝓝 0) :=
  prop_9_13_c_cor_9_7_remark_proof p hp

end RemainingBarriers

section VariationalReduction

/-- Lemma 9.1(a) (Witness insertion, ball bound). -/
theorem lem_9_1_a {n : Type*} [Fintype n] [DecidableEq n]
    (Q W O : Matrix n n ℂ) (c : ℝ)
    (hQ : Q.PosDef) (hW : W.IsHermitian)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef)
    (hc : 0 < c)
    (hballO : SatisfiesBallFactor (psdSqrt Q) c O)
    (hballOd : SatisfiesBallFactor (psdSqrt Q) c Oᴴ)
    (sign : Bool) :
    SatisfiesBallFactor (witnessR Q W sign) (Real.sqrt 3 * c) O :=
  lem_9_1_a_proof Q W O c hQ hW hWQ hQW hc hballO hballOd sign

/-- Lemma 9.1(b)–(c) (Witness insertion, partition-function ratio and `2 tanh(ε/2) ≤ ε`). -/
theorem lem_9_1_bc {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H Q W : Matrix n n ℂ)
    (hH : H.IsHermitian) (hQ : Q.PosDef) (hW : W.IsHermitian)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef)
    (hnorm : (gibbsState H * Q).trace.re = 1) :
    let x := (gibbsState H * W).trace.re
    (-1 ≤ x ∧ x ≤ 1) ∧
    Real.log (gibbsPartition (witnessJ H Q W true)) -
      Real.log (gibbsPartition (witnessJ H Q W false)) =
      Real.log ((1 + x / 2) / (1 - x / 2)) ∧
    ∀ ε : ℝ, 0 ≤ ε →
      -ε ≤ Real.log (gibbsPartition (witnessJ H Q W true)) -
        Real.log (gibbsPartition (witnessJ H Q W false)) →
      -x ≤ 2 * Real.tanh (ε / 2) ∧ 2 * Real.tanh (ε / 2) ≤ ε :=
  lem_9_1_bc_proof H Q W hH hQ hW hWQ hQW hnorm

/-- Remark 9.3: widening ratio-cell distance bound `b_i/33 ≥ g/44` on `Site D`, deriving both
triangle inequalities and `(3/4) g ≤ b_i(x)` directly from `dist(K_i, K_other) ≥ g`. -/
theorem rem_9_3_ratio_dist {D : ℕ} (K_i K_other : Finset (Site D))
    (hKi : K_i.Nonempty) (hKo : K_other.Nonempty)
    (g : ℕ) (hsep : ∀ u ∈ K_i, ∀ v ∈ K_other, g ≤ siteDist u v)
    (x y : Site D)
    (hU : (distToSet x K_i : ℝ) ≤ (1 / 3 : ℝ) * (distToSet x K_other : ℝ))
    (hExt : (3 / 8 : ℝ) * (distToSet y K_other : ℝ) ≤ (distToSet y K_i : ℝ)) :
    (distToSet x K_other : ℝ) / 33 ≤ (siteDist x y : ℝ) ∧
    (3 / 4 : ℝ) * (g : ℝ) ≤ (distToSet x K_other : ℝ) ∧
    (g : ℝ) / 44 ≤ (siteDist x y : ℝ) :=
  rem_9_3_ratio_dist_lattice_proof K_i K_other hKi hKo g hsep x y hU hExt

/-- Lemma 9.4 (Marginal-constrained free entropy, attainment and concave duality). -/
theorem lem_9_4 (G : VariationalGeometry)
    (J : Matrix G.A G.A ℂ) (hJ : J.IsHermitian)
    (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ)
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i) :
    (∃ θ : Matrix G.A G.A ℂ, IsState θ ∧ (∀ i, G.traceToM i θ = μ i) ∧
      vonNeumannEntropy θ - (J * θ).trace.re = constrainedFreeEntropy G J μ) ∧
    constrainedFreeEntropy G J μ = constrainedDualInf G J μ :=
  lem_9_4_proof G J hJ μ hfeas

/-- Lemma 9.4 (monotonicity under Assumption 9.2). -/
theorem lem_9_4_mono (G : VariationalGeometry)
    (HAplus HAminus : Matrix G.A G.A ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (δ₀ : ℝ) (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ)
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i) :
    constrainedFreeEntropy G HAplus μ ≥ constrainedFreeEntropy G HAminus μ - δ₀ :=
  lem_9_4_mono_proof G HAplus HAminus hJp hJm δ₀ hAssump μ hfeas

/-- Theorem 9.6 (Variational comparison under prefix condition `(P)`). -/
theorem thm_9_6_prefixP (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (Ω : LabelledTrial G) (hP : Ω.SatisfiesPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γ := gibbsState Jminus
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star - quantumRelativeEntropy Ω.unlabelledAVX γ -
        Ω.labelCostPlus + Ω.condMI_AV_given_L :=
  thm_9_6_prefixP_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar Ω hP

/-- Theorem 9.6 (Variational comparison under strong prefix condition `(P')`). -/
theorem thm_9_6_strongPrefixP (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (Ω : LabelledTrial G) (hP' : Ω.SatisfiesStrongPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γ := gibbsState Jminus
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star - quantumRelativeEntropy Ω.unlabelledAVX γ -
        Ω.labelCost + Ω.condMI_AV_given_L :=
  thm_9_6_strongPrefixP_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar
    Ω hP'

/-- Corollary 9.7 (Postselected labels). -/
theorem cor_9_7 (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star ε₁ : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (F : FlaggedLabelledTrial G) (hq : 0 < F.flagProb)
    (hext : F.forgetFlag.unlabelledAVX = gibbsState (G.fullHamiltonian HAminus HV Hleaf))
    (hcost : F.forgetFlag.labelCostPlus ≤ ε₁)
    (hP : (F.postselect hq).SatisfiesPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let q := F.flagProb
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star + Real.log q - (ε₁ + (G.p : ℝ) * Real.binEntropy q) / q :=
  cor_9_7_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star ε₁ hAssump hStar F hq
    hext hcost hP

/-- Proposition 9.8 (Per-pair criterion). -/
theorem prop_9_8 (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (ξ : HubLabelledTrial G)
    (hext : ξ.unlabelledAV =
      partialTraceRight (assocMatrix (gibbsState (G.fullHamiltonian HAminus HV Hleaf)))) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γAV := ξ.unlabelledAV
    let d_err : Fin G.p → ℝ := fun i =>
      |cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
       cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l))|
    (∃ θ : ξ.L → Matrix G.A G.A ℂ,
      (∀ l, IsState (θ l)) ∧
      (∀ l i, G.traceToM i (θ l) = G.traceToM i (ξ.alpha l)) ∧
      (∀ l, vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re =
        constrainedFreeEntropy G HAplus (fun i => G.traceToM i (ξ.alpha l)))) ∧
    (∀ θ : ξ.L → Matrix G.A G.A ℂ,
      (∀ l, IsState (θ l)) →
      (∀ l i, G.traceToM i (θ l) = G.traceToM i (ξ.alpha l)) →
      (∀ l, vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re =
        constrainedFreeEntropy G HAplus (fun i => G.traceToM i (ξ.alpha l))) →
      let τAV := ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (θ l ⊗ₖ ξ.beta l)
      (vonNeumannEntropy τAV - vonNeumannEntropy γAV ≥
        (∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) - vonNeumannEntropy (ξ.alpha l))) -
        ξ.labelCostPlus - ∑ i : Fin G.p, d_err i) ∧
      ((∀ (i : Fin G.p) (l : ξ.L), 0 < ξ.prob l →
          G.traceAVToB i (ξ.branchAV l) = G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) →
        (∀ i : Fin G.p, d_err i = 0) ∧
        (∀ i : Fin G.p, G.traceAVToB i τAV = G.traceAVToB i γAV) ∧
        Real.log (gibbsPartition Jplus) ≥
          Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus)) :=
  prop_9_8_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar ξ hext

/-- Proposition 9.9 (Two-scale criterion and exponential specialization on local lattice leaves,
proving `LeafEnergySplit` and both log-dimension bounds directly from `LocalHamiltonian`). -/
theorem prop_9_9 (D d p maxDeg : ℕ) (C₁ J_loc : ℝ)
    (hd : 2 ≤ d) (hC₁ : 0 < C₁) (hJloc : 0 < J_loc) :
    ∃ x₀ C' : ℝ, 0 < x₀ ∧ 0 < C' ∧ C' * Real.sqrt x₀ ≤ 1 / 2 ∧
      ∀ (G : VariationalGeometry) (hp : G.p = p)
        (L : LatticeTwoScaleSplit (D := D) hd G) (hLC : L.C₁ = C₁)
        (hSSA : StrongSubadditivityInput) (hExt : TwoScaleExternalInputs)
        (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
        (H_lat : ∀ i : Fin G.p, LocalHamiltonian (d := d) (L.leafSites i))
        (hDeg : ∀ i, (H_lat i).maxDegree ≤ maxDeg)
        (hStr : ∀ i, (H_lat i).strength ≤ J_loc)
        (hNonemptySupp : ∀ i k, ((H_lat i).supp k).Nonempty)
        (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
        (hHV : HV.IsHermitian)
        (δ₀ δ_star z x : ℝ)
        (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
        (hStar : StarMEDEstimate G HAplus HV (L.leafHamiltonian H_lat) δ_star)
        (ξ : HubLabelledTrial G)
        (hext : ξ.unlabelledAV =
          partialTraceRight (assocMatrix (gibbsState
            (G.fullHamiltonian HAminus HV (L.leafHamiltonian H_lat)))))
        (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
        (hleafCompat : CompatibleLeafExtensions ξ
          (gibbsState (G.fullHamiltonian HAminus HV (L.leafHamiltonian H_lat))) leafExt)
        (hz0 : 0 < z) (hzx : z ≤ x) (hxx0 : x ≤ x₀)
        (hCMI : TwoScaleCMIBounds (L.toTwoScaleSplit maxDeg J_loc hJloc) ξ leafExt z x),
        let Hleaf := L.leafHamiltonian H_lat
        let Jplus := G.fullHamiltonian HAplus HV Hleaf
        let Jminus := G.fullHamiltonian HAminus HV Hleaf
        (Real.log (gibbsPartition Jplus) ≥
          Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
          C' * ((1 + L.h ^ 2) * Real.sqrt x + (1 + L.n_sites) * Real.sqrt z +
            Real.binEntropy (C' * Real.sqrt x))) ∧
        (∀ c g : ℝ, 0 < c → 1 ≤ g →
          x ≤ Real.exp (-(c * g)) →
          Real.exp (-(c * g)) ≤ x₀ →
          z ≤ L.n_sites ^ (-4 : ℝ) * Real.exp (-(c * g)) →
          Real.log (gibbsPartition Jplus) ≥
            Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
            C' * ((1 + L.h ^ 2) * Real.exp (-(c * g / 2)) +
              2 * L.n_sites⁻¹ * Real.exp (-(c * g / 2)) +
              Real.binEntropy (C' * Real.exp (-(c * g / 2))))) :=
  prop_9_9_lattice_proof D d p maxDeg C₁ J_loc hd hC₁ hJloc

end VariationalReduction

section TheoremDStatements

/-- Lemma 8.2 (Thermal mirror moment bound, uniform, with enlarged-region localization `Uplus`). -/
theorem lem_8_2 (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H c_star C_geom J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hcstar : 0 < c_star) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ∃ C_σ : ℝ, 0 < C_σ ∧
          ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
            (geom : ArmGeometry Λ p) (B : SiteBasis d)
            (A : ArmCanonicalField geom B R_A L_max J_A)
            (choice : Unit ⊕ Fin p)
            (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
            H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
            geom.IsAdmissibleGeom c_star C_geom →
            mF ≤ m_max →
            (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
            let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
            let Ω := psdSqrt (gibbsState H.total)
            let ρ₀ := F * gibbsState H.total * Fᴴ
            let v := A.normV
            let u := A.normU
            let w := ∑ r : Fin mF, (Fgens r).normW
            let A_star : Matrix (Config Λ d) (Config Λ d) ℂ :=
              match choice with
              | Sum.inl () => A.toMatrix
              | Sum.inr i => (A.arm i).toMatrix
            ∃ D_star : Matrix (Config Λ d) (Config Λ d) ℂ,
              D_star.IsHermitian ∧
              (∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → |s| ≤ 1 →
                hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) *
                  tiltedPsi ρ₀ A.toMatrix F Ω t *
                  NormedSpace.exp (((-s : ℝ) : ℂ) • D_star)) ≤
                  Real.exp (C * σ * (v + min u (Real.sqrt (v * w))) * |s| + C_σ * v * s ^ 2)) ∧
              (∀ i : Fin p, choice = Sum.inr i →
                ∃ D_loc : Matrix (Config Λ d) (Config Λ d) ℂ,
                  D_loc.IsHermitian ∧ SupportedOn (geom.Uplus i) D_loc ∧
                  ∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → |s| ≤ 1 →
                    hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • (A.arm i).toMatrix) *
                      tiltedPsi ρ₀ A.toMatrix F Ω t *
                      NormedSpace.exp (((-s : ℝ) : ℂ) • D_loc)) ≤
                      Real.exp (C * σ * (v + min u (Real.sqrt (v * w))) * |s| +
                        C_σ * v * s ^ 2 + C_σ * Real.exp (-geom.g) * |s|)) :=
  lem_8_2_proof D d p R_H maxDeg R_A m_max L_max J_H c_star C_geom J_A
    hD hd hp hJH hcstar hCgeom hJA hLoc

/-- Lemma 8.3 (Decay-free variance floor `(log Z)''(t) = Var_{γ_t}(A) ≥ c₀ v`, uniform). -/
theorem lem_8_3 (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
        let Ω := psdSqrt (gibbsState H.total)
        let ρ₀ := F * gibbsState H.total * Fᴴ
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          deriv (deriv (fun τ => Real.log (tiltedZ ρ₀ A.toMatrix τ))) t =
            stateVar (tiltedGamma ρ₀ A.toMatrix F Ω t) A.toMatrix ∧
          c₀ * A.normV ≤ stateVar (tiltedGamma ρ₀ A.toMatrix F Ω t) A.toMatrix :=
  lem_8_3_variance_floor_proof D d p R_H maxDeg R_A m_max L_max J_H J_A
    hD hd hp hJH hJA hLoc

/-- Theorem D(1) (Theorem 8.1, part (D1), uniform). -/
theorem thm_D_1 (D d p R_H maxDeg R_A L_max : ℕ)
    (J_H C_geom J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg 2 J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom)
    (h318 : GoILemma318Input) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (A_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        A.toMatrix = armEmbed geom A_U →
        A_U.IsHermitian →
        let ρ_U := armMarginal geom (gibbsState H.total)
        (ρ_U * NormedSpace.exp A_U).trace = 1 →
        sepDistP ρ_U ((1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)) ≤
          C * Real.exp (-(c * geom.g)) :=
  thm_D_1_proof D d p R_H maxDeg R_A L_max J_H C_geom J_A
    hD hd hp hJH hCgeom hJA hLoc hGibbs h318

/-- Theorem D(2) (Theorem 8.1, part (D2), uniform). -/
theorem thm_D_2 (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H C_geom C₀ J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hC₀ : 0 < C₀) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom)
    (h318 : GoILemma318Input) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (A_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ)
        (F_i : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        A.toMatrix = armEmbed geom A_U →
        A_U.IsHermitian →
        (∀ i, IsUnit (F_i i)) →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F_U := kronPi F_i
        let F_full := armEmbed geom F_U
        F_full = (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod →
        let ρ_U := armMarginal geom (gibbsState H.total)
        let ρ₀_U := F_U * ρ_U * F_Uᴴ
        ρ₀_U.trace = 1 →
        (ρ₀_U * NormedSpace.exp A_U).trace = 1 →
        min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW)) ≤
          C₀ * (A.normV + geom.g) →
        sepDistP ρ_U (F_Uᴴ * ((1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)) * F_U) ≤
          C * Real.exp (-(c * geom.g)) :=
  thm_D_2_proof D d p R_H maxDeg R_A m_max L_max J_H C_geom C₀ J_A
    hD hd hp hJH hCgeom hC₀ hJA hLoc hGibbs h318

/-- Theorem D(3) (Theorem 8.1, part (D3), uniform). -/
theorem thm_D_3 (D d p k R_H maxDeg R_A m_max L_max : ℕ)
    (J_H C_geom C₀ M_param J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hC₀ : 0 < C₀) (hM : 0 < M_param) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + k + 2) J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
        (Ar_U : Fin k →
          Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ)
        (F_i : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
        (π : MeasureTheory.Measure (Fin k → ℝ)) [MeasureTheory.IsProbabilityMeasure π]
        (b : (Fin k → ℝ) → ℝ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        (∀ r, (Ar r).toMatrix = armEmbed geom (Ar_U r)) →
        (∀ r, (Ar_U r).IsHermitian) →
        (∀ i r₁ r₂, Commute ((Ar r₁).arm i).toMatrix ((Ar r₂).arm i).toMatrix) →
        (∀ r, (Ar r).normV ≤ C₀ * geom.g) →
        (∀ r, min (Ar r).normU (Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW)) ≤
          C₀ * geom.g) →
        (∀ i, IsUnit (F_i i)) →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F_U := kronPi F_i
        let F_full := armEmbed geom F_U
        F_full = (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod →
        let ρ_U := armMarginal geom (gibbsState H.total)
        let ρ₀_U := F_U * ρ_U * F_Uᴴ
        ρ₀_U.trace = 1 →
        (∀ᵐ θ ∂π, ∀ r : Fin k, |θ r| ≤ M_param) →
        let A_θ : (Fin k → ℝ) →
            Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ :=
          fun θ => ((b θ : ℝ) : ℂ) • 1 + ∑ r : Fin k, ((θ r : ℝ) : ℂ) • Ar_U r
        (∀ᵐ θ ∂π, (ρ₀_U * NormedSpace.exp (A_θ θ)).trace = 1) →
        sepDistP ρ_U (F_Uᴴ * (Matrix.of fun x y => ∫ θ, (NormedSpace.exp (A_θ θ)) x y ∂π) * F_U) ≤
          C * Real.exp (-(c * geom.g)) :=
  thm_D_3_proof D d p k R_H maxDeg R_A m_max L_max J_H C_geom C₀ M_param J_A
    hD hd hp hJH hCgeom hC₀ hM hJA hLoc hGibbs

end TheoremDStatements

end ThermalTriviality
