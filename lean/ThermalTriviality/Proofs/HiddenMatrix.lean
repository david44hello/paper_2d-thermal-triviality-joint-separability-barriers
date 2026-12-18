-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenSelection
public import ThermalTriviality.Proofs.HiddenDecay
public import ThermalTriviality.Proofs.HiddenNet
public import ThermalTriviality.Proofs.HiddenBilinear
public import ThermalTriviality.Proofs.HiddenMultilinear

/-!
# Existence of the hidden-coherence matrix
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality
noncomputable section

open Filter

/-- Scaling a sign matrix on two registers by 1/(14d) fixes the squared
Hilbert–Schmidt norm per dimension at 1/196. -/
lemma p2_mass {n : Type} [Fintype n] (hd : 0 < (Fintype.card n : ℝ))
    (b : (n × n) × (n × n) → Bool) :
    let d := (Fintype.card n : ℝ)
    let V := (14 * d)⁻¹ • p2_signMat b
    (Vᴴ * V).trace.re / d ^ 2 = 1 / 196 := by
  dsimp only
  rw [p2_sign_mass, Fintype.card_prod, Nat.cast_mul]
  field_simp
  ring

private lemma p2_op {n : Type} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (S : Finset (EuclideanSpace ℂ n))
    (hs : ∀ x ∈ S, ‖x‖ = 1)
    (hnet : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖star (⇑x) ⬝ᵥ (V *ᵥ ⇑y)‖ ≤ 10 * d) :
    opNorm ((14 * d)⁻¹ • V) ≤ 1 := by
  apply p2_bilinear _ S hs hnet
  intro x hx y hy
  rw [p2_norm_scaled _ _ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith only [h x hx y hy]

/-- A joint bound for two operator nets and one product net gives a single
matrix meeting all four requirements. -/
lemma p2_build (m : ℕ)
    (hsmall :
      let d := (regDim m : ℝ)
      let s := Real.sqrt (Real.exp (-(m : ℝ)))
      2 * ((17 : ℝ) ^ (2 * (regDim m * regDim m))) ^ 2 *
        (4 * Real.exp (-((10 * d) ^ 2) / 8)) +
        ((17 : ℝ) ^ (2 * regDim m)) ^ 4 * (4 * Real.exp (-((d * s / 200) ^ 2) / 8)) < 1) :
    ∃ V : Matrix (Reg m × Reg m) (Reg m × Reg m) ℂ, HiddenMatrixBounds m V := by
  let d := (regDim m : ℝ)
  let s := Real.sqrt (Real.exp (-(m : ℝ)))
  have hd : 0 < d := by unfold d regDim; positivity
  have hp : 0 < s := Real.sqrt_pos.mpr (Real.exp_pos _)
  obtain ⟨S, hcs, hs, hns⟩ := p2_net (Reg m × Reg m)
  obtain ⟨T, hct, ht, hnt⟩ := p2_net (Reg m)
  simp only [Reg, Fintype.card_prod, Fintype.card_fin] at hcs hct
  have hs' : (S.card : ℝ) ≤ (17 : ℝ) ^ (2 * (regDim m * regDim m)) := by exact_mod_cast hcs
  have ht' : (T.card : ℝ) ≤ (17 : ℝ) ^ (2 * regDim m) := by exact_mod_cast hct
  have hsum : 2 * (S.card : ℝ) ^ 2 * (4 * Real.exp (-((10 * d) ^ 2) / 8)) +
      (T.card : ℝ) ^ 4 * (4 * Real.exp (-((d * s / 200) ^ 2) / 8)) < 1 := by
    dsimp only at hsmall
    refine lt_of_le_of_lt ?_ hsmall
    gcongr
  obtain ⟨b, h₁, h₂, h₃⟩ := p2_select S T hs ht (10 * d) (d * s / 200)
    (by positivity) (by positivity) hsum
  refine ⟨(14 * d)⁻¹ • p2_signMat b, p2_op _ S hs hns hd h₁, ?_, ?_, ?_⟩
  · exact p2_op (partialTranspose₂ (p2_signMat b)) S hs hns hd h₂
  · have hd' : 0 < (Fintype.card (Reg m) : ℝ) := by rw [Fintype.card_fin]; exact hd
    have hm := p2_mass hd' b
    simp only [Reg, Fintype.card_fin] at hm
    exact le_trans (by norm_num : (1 / 200 : ℝ) ≤ 1 / 196) hm.ge
  · have h := p2_multilinear _ T hnt _ (by positivity : 0 ≤ d * s / 200) h₃
    intro a b' c e ha hb hc he
    rw [prodElem, p2_norm_scaled _ _ (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (h a b' c e ha hb hc he).trans ?_
    change 2 * (d * s / 200) ≤ 14 * d * (s / 1000)
    linarith only [mul_pos hd hp]

/-- Choose real signs for the two-register matrix. The two operator tests use
threshold 10d before scaling, while the product test uses d√ε/200. -/
theorem lem_B_2_proof : HiddenMatrixLemma :=
  p2_decay.mono fun m hm => p2_build m hm

end
end ThermalTriviality
