-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith

/-!
# Trace bounds and weak duality for the pre-weighting distance
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

open Unitary
section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma p1_sqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdSqrt A = CFC.sqrt A := by
  rw [psdSqrt, CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]

lemma p1_trace_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, IsHermitian.cfc, conjStarAlgAut_apply, trace_mul_cycle,
    coe_star_mul_self, one_mul, trace_diagonal]
  simp [Complex.re_sum]

lemma p1_trace_abs (X : Matrix n n ℂ) :
    traceNorm X = (CFC.abs X).trace.re := by
  rw [CFC.abs, star_eq_conjTranspose, ← p1_sqrt (posSemidef_conjTranspose_mul_self X),
    psdSqrt, p1_trace_cfc _ (isHermitian_conjTranspose_mul_self X)]
  rfl

lemma p1_trace_smul (X : Matrix n n ℂ) (r : ℝ) (hr : 0 ≤ r) :
    traceNorm (r • X) = r * traceNorm X := by
  rw [p1_trace_abs, p1_trace_abs, CFC.abs_smul, Real.norm_of_nonneg hr,
    trace_smul, Complex.smul_re, smul_eq_mul]

/-- In an eigenbasis of X, the two inequalities bound each absolute eigenvalue. -/
lemma p1_trace_le (X Y : Matrix n n ℂ) (hp : (Y + X).PosSemidef)
    (hn : (Y - X).PosSemidef) : traceNorm X ≤ Y.trace.re := by
  have hX : X.IsHermitian := by
    have ha := hp.isHermitian.eq
    have hb := hn.isHermitian.eq
    rw [conjTranspose_add] at ha
    rw [conjTranspose_sub] at hb
    apply (smul_right_inj (two_ne_zero : (2 : ℝ) ≠ 0)).mp
    rw [two_smul, two_smul]
    exact (by
      calc
        Xᴴ + Xᴴ = (Yᴴ + Xᴴ) - (Yᴴ - Xᴴ) := by abel
        _ = X + X := by rw [ha, hb]; abel)
  let U : Matrix n n ℂ := hX.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := coe_mul_star_self hX.eigenvectorUnitary
  have hd : Uᴴ * X * U = diagonal (Complex.ofReal ∘ hX.eigenvalues) := by
    simpa only [conjStarAlgAut_star_apply, star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal]
      using hX.conjStarAlgAut_star_eigenvectorUnitary
  have hy : Y.trace = (Uᴴ * Y * U).trace := by rw [trace_mul_cycle, hU, one_mul]
  rw [p1_trace_abs, CFC.abs_eq_cfc_norm X hX.isSelfAdjoint, p1_trace_cfc X hX, hy,
    trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have ha := hp.conjTranspose_mul_mul_same U
  have hb := hn.conjTranspose_mul_mul_same U
  rw [Matrix.mul_add, Matrix.add_mul, hd] at ha
  rw [Matrix.mul_sub, Matrix.sub_mul, hd] at hb
  have h₁ := (Complex.nonneg_iff.mp (ha.diag_nonneg (i := i))).1
  have h₂ := (Complex.nonneg_iff.mp (hb.diag_nonneg (i := i))).1
  simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp_apply, Complex.add_re,
    Complex.sub_re, Complex.ofReal_re] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le, diag_apply]
  constructor <;> linarith

lemma p1_tr_prod_nonneg {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  have h := hY.mul_mul_conjTranspose_same (CFC.sqrt X)
  rw [(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq] at h
  have ht := h.trace_nonneg
  rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self X hX.nonneg] at ht
  exact (Complex.nonneg_iff.mp ht).1

lemma p1_holder {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hp : (1 + Y).PosSemidef) (hn : (1 - Y).PosSemidef) :
    -(X * Y).trace.re ≤ traceNorm X := by
  have ha := p1_tr_prod_nonneg (CFC.posPart_nonneg X).posSemidef hp
  have hb := p1_tr_prod_nonneg (CFC.negPart_nonneg X).posSemidef hn
  rw [p1_trace_abs, ← CFC.posPart_add_negPart X hX.isSelfAdjoint]
  conv_lhs => rw [← CFC.posPart_sub_negPart X hX.isSelfAdjoint]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, mul_one, trace_add,
    trace_sub, Complex.add_re, Complex.sub_re] at ha hb ⊢
  linarith

end

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma p1_sep_psd {σ : Matrix (ι × κ) (ι × κ) ℂ} (hσ : σ ∈ SepCone ι κ) :
    σ.PosSemidef := by
  change σ ∈ AddSubmonoid.closure (productPSD ι κ) at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem X h =>
    obtain ⟨A, B, ha, hb, rfl⟩ := h
    exact ha.kronecker hb
  | zero => exact PosSemidef.zero
  | add _ _ _ _ ha hb => exact ha.add hb

/-- A block-positive witness below the weight in both signs gives a distance bound. -/
theorem eq_2_4_lower_proof (ρ Q W : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.IsHermitian) (hQ : Q.PosDef)
    (hW : BlockPositive W) (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef) :
    -(ρ * W).trace.re ≤ sepDist ρ Q := by
  let S := CFC.sqrt Q
  have hs : S.IsHermitian := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have hu : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff Q hQ.posSemidef.nonneg).mpr hQ.isUnit)
  have hr := Matrix.mul_nonsing_inv S hu
  have hl := Matrix.nonsing_inv_mul S hu
  have hid : S⁻¹ * Q * S⁻¹ = 1 := by
    have hss : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
    calc
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hss]
      _ = 1 := by rw [← Matrix.mul_assoc, hl, one_mul, hr]
  rw [add_comm] at hQW
  have hp := hQW.conjTranspose_mul_mul_same S⁻¹
  have hn := hWQ.conjTranspose_mul_mul_same S⁻¹
  rw [hs.inv.eq, Matrix.mul_add, Matrix.add_mul, hid] at hp
  rw [hs.inv.eq, Matrix.mul_sub, Matrix.sub_mul, hid] at hn
  let : Nonempty {σ : Matrix (ι × κ) (ι × κ) ℂ // σ ∈ SepCone ι κ} :=
    ⟨⟨0, (AddSubmonoid.closure (productPSD ι κ)).zero_mem⟩⟩
  unfold sepDist
  apply le_ciInf
  rintro ⟨σ, hσ⟩
  change _ ≤ traceNorm (psdSqrt Q * (ρ - σ) * psdSqrt Q)
  rw [p1_sqrt hQ.posSemidef]
  have hX := isHermitian_mul_mul_conjTranspose S (hρ.sub (p1_sep_psd hσ).isHermitian)
  rw [hs.eq] at hX
  have h := p1_holder hX hp hn
  have heq : (S * (ρ - σ) * S * (S⁻¹ * W * S⁻¹)).trace = ((ρ - σ) * W).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ S S⁻¹,
      hr, mul_one, trace_mul_cycle, ← Matrix.mul_assoc, hl, one_mul]
  rw [heq, Matrix.sub_mul, trace_sub, Complex.sub_re, trace_mul_comm σ W] at h
  exact le_trans (by linarith [hW.2 σ hσ]) h

end
end ThermalTriviality
