-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenPositive
public import ThermalTriviality.Proofs.Duality
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Trace norm of hidden coherence under a positive product test
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

variable {m : ℕ}

private theorem p1_product_trace_bound {n : Type} [Fintype n] [DecidableEq n]
    (P X Y : Matrix n n ℂ) (hP : P.PosSemidef)
    (hadd : (Y + X).PosSemidef) (hsub : (Y - X).PosSemidef) :
    traceNorm (psdSqrt P * X * psdSqrt P) ≤ (P * Y).trace.re := by
  have hself := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  rw [p1_sqrt hP]
  refine (p1_trace_le _ (CFC.sqrt P * Y * CFC.sqrt P) ?_ ?_).trans_eq ?_
  · simpa only [hself, Matrix.mul_add, Matrix.add_mul] using
      hadd.mul_mul_conjTranspose_same (CFC.sqrt P)
  · simpa only [hself, Matrix.mul_sub, Matrix.sub_mul] using
      hsub.mul_mul_conjTranspose_same (CFC.sqrt P)
  · rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self P hP.nonneg]

private theorem p1_product_weighted
    (V : Matrix (p1_R m) (p1_R m) ℂ) (hV : HiddenMatrixBounds m V)
    (P : p1_M m) (hP : P.PosSemidef) (t : ℝ) (ht : 0 < t) :
    t * traceNorm (psdSqrt P * p1_C V * psdSqrt P) ≤
      t ^ 2 * (P * p1_P m 0 0).trace.re + (P * p1_P m 1 1).trace.re := by
  have hs (u : ℝ) :
      (u ^ 2 • p1_P m 0 0 + p1_P m 1 1 + u • p1_C V).PosSemidef :=
    by
      simpa only [p1_P, p1_C, p1_T, conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, sq, smul_add] using
        p1_positive_pair (u • p1_J m 0 0) (p1_J m 1 1) V hV.1
  let Y := t • p1_P m 0 0 + t⁻¹ • p1_P m 1 1
  have hp : (Y + p1_C V).PosSemidef := by
    simpa only [Y, smul_add, smul_smul, sq, inv_mul_cancel_left₀ ht.ne',
      inv_mul_cancel₀ ht.ne', one_smul] using (hs t).smul (inv_nonneg.mpr ht.le)
  have hn : (Y - p1_C V).PosSemidef := by
    simpa only [Y, neg_mul_neg, neg_smul, smul_add, smul_smul, smul_neg, sq,
      inv_mul_cancel_left₀ ht.ne', inv_mul_cancel₀ ht.ne', one_smul, sub_eq_add_neg] using
      (hs (-t)).smul (inv_nonneg.mpr ht.le)
  have h := p1_product_trace_bound P (p1_C V) Y hP hp hn
  refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
  simp only [Y, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul, mul_add, mul_inv_cancel_left₀ ht.ne', sq, mul_assoc]

private theorem p1_product_scalar {a b c d f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (heq : a * b = c * d)
    (h : ∀ t : ℝ, 0 < t → t * f ≤ t ^ 2 * a + b) : f ≤ c + d := by
  by_cases hf : f ≤ 0
  · exact hf.trans (add_nonneg hc hd)
  have hf' : 0 < f := lt_of_not_ge hf
  rcases ha.eq_or_lt with hzero | hpos
  · have ht := h ((b + 1) / f) (by positivity)
    rw [div_mul_cancel₀ _ hf'.ne', ← hzero, mul_zero, zero_add] at ht
    linarith
  · have ht := h (f / (2 * a)) (by positivity)
    field_simp at ht
    nlinarith [sq_nonneg (c - d)]

private theorem p1_product_weight {P : p1_M m} (hP : P.PosSemidef) (i j : Fin 2) :
    0 ≤ (P * p1_P m i j).trace := by
  rw [p1_P, ← Matrix.mul_assoc, trace_mul_cycle]
  exact (hP.conjTranspose_mul_mul_same (p1_J m i j)).trace_nonneg

private theorem p1_product_factor (A B : Matrix (Arm m) (Arm m) ℂ)
    (hP : (A ⊗ₖ B).PosSemidef) :
    ((A ⊗ₖ B) * p1_P m 0 0).trace.re * ((A ⊗ₖ B) * p1_P m 1 1).trace.re =
      ((A ⊗ₖ B) * p1_P m 0 1).trace.re * ((A ⊗ₖ B) * p1_P m 1 0).trace.re := by
  have heq :
      ((A ⊗ₖ B) * p1_P m 0 0).trace * ((A ⊗ₖ B) * p1_P m 1 1).trace =
        ((A ⊗ₖ B) * p1_P m 0 1).trace * ((A ⊗ₖ B) * p1_P m 1 0).trace := by
    simp only [p1_P, p1_J, conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker]
    ring
  have him (i j : Fin 2) := (Complex.nonneg_iff.mp (p1_product_weight hP i j)).2.symm
  simpa only [Complex.mul_re, him, zero_mul, sub_zero] using congrArg Complex.re heq

/-- The coherence tested against a positive product is bounded by its diagonal weight. -/
theorem p1_product
    (V : Matrix (p1_R m) (p1_R m) ℂ) (hV : HiddenMatrixBounds m V)
    (A B : Matrix (Arm m) (Arm m) ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    traceNorm (psdSqrt (A ⊗ₖ B) * p1_C V * psdSqrt (A ⊗ₖ B)) ≤
      ((A ⊗ₖ B) * p1_G₀ m).trace.re := by
  -- The estimate is uniform in the flag length, including the degenerate case.
  have hP := ha.kronecker hb
  have hw (i j : Fin 2) := (Complex.nonneg_iff.mp (p1_product_weight hP i j)).1
  have h := p1_product_scalar (hw 0 0) (hw 1 1) (hw 0 1) (hw 1 0)
    (p1_product_factor A B hP) (p1_product_weighted V hV _ hP)
  refine h.trans ?_
  simp only [p1_G₀, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  have he : 0 ≤ p1_e m := (Real.exp_pos _).le
  linarith only [hw 0 0, mul_nonneg he (hw 1 1)]

end ThermalTriviality
