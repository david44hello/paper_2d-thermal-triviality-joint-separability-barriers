-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import ThermalTriviality.Proofs.Arithmetic
public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Proofs.Hidden
public import ThermalTriviality.Proofs.RelApprox
public import ThermalTriviality.Proofs.SingleBlock
public import ThermalTriviality.Proofs.SwapBranch
public import ThermalTriviality.Proofs.HiddenMatrix
public import ThermalTriviality.Proofs.HiddenBall

/-!
# The paper's finite-dimensional claims

One theorem per formalized claim, named by the paper's numbering: the lower-bound half of the
duality formula (2.4) for the pre-weighting separable distance, the closed form and the swap test
of the antisymmetric-state barrier (B3 of Section 9.5), Propositions 9.10, 9.12, 9.13(b)(c) and
9.14 of the barrier catalogue, Lemma B.2, Proposition B.1 (hidden coherence), both from the
conclusion of Lemma B.2 and on its own, the ball bound of its item (iii), and the first item of
Remark B.3.

Scope: every statement here concerns two arms (the separable cone `SEP₊(1 : 2)`), which is the
setting of the barrier results; display (2.4) is formalized for two arms and only in its
lower-bound half. Proposition B.1 is formalized in its matrix clauses (`prop_B_1_unconditional`)
and in the ball bound of its item (iii) (`prop_B_1_iii_ball`).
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

/-- Remark B.3, first item: at fixed `D = d²`, the bound `√ε / 1000` on product matrix elements
forces `Tr (V† V) / D ≤ D ε / 10⁶`. -/
theorem rem_B_3_i (d : ℕ) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : ∀ a b c e : Fin d → ℂ, IsUnitVec a → IsUnitVec b → IsUnitVec c → IsUnitVec e →
      ‖prodElem V a b c e‖ ≤ Real.sqrt ε / 1000) :
    (Vᴴ * V).trace.re / (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * ε / 10 ^ 6 :=
  rem_B_3_i_proof d V ε hε hV

end Hidden

end ThermalTriviality
