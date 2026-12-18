-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenPositive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

/-!
# Two-sided order bounds for the hidden-coherence witness
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

variable {m : ℕ} (V : Matrix (p1_R m) (p1_R m) ℂ)

/-- The sector embedding appends the two constant flag words to the registers. -/
theorem p1_order_J (i j : Fin 2) (x : p1_H m) (r : p1_R m) :
    p1_J m i j x r =
      if x = ((fun _ => i, r.1), (fun _ => j, r.2)) then 1 else 0 := by
  simp only [p1_J, kroneckerMap_apply, p1_E, Prod.ext_iff, ite_and]
  split_ifs <;> simp

/-- Each sector projector is diagonal with the sector indicator on its diagonal. -/
theorem p1_order_P (i j : Fin 2) :
    p1_P m i j = diagonal fun x =>
      if x.1.1 = (fun _ => i) ∧ x.2.1 = (fun _ => j) then 1 else 0 := by
  ext x y
  rw [p1_P, mul_apply]
  by_cases h : x = y
  · subst y
    rw [diagonal_apply_eq, Finset.sum_eq_single (x.1.2, x.2.2)]
    · simp [conjTranspose_apply, p1_order_J, Prod.ext_iff]
    · intro r _ hr
      have hx : x ≠ ((fun _ => i, r.1), (fun _ => j, r.2)) :=
        fun he => hr (congrArg (fun z : p1_H m => (z.1.2, z.2.2)) he.symm)
      simp [p1_order_J, hx]
    · simp
  · rw [diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hx : x = ((fun _ => i, r.1), (fun _ => j, r.2))
    · have hy : y ≠ ((fun _ => i, r.1), (fun _ => j, r.2)) :=
        fun he => h (hx.trans he.symm)
      simp [conjTranspose_apply, p1_order_J, hy]
    · simp [p1_order_J, hx]

/-- The identity dominates the 00 projector and both mixed sectors with weight at most one. -/
theorem p1_order_identity (hm : 0 < m) (a : ℝ) (ha : a ≤ 1) :
    (1 - p1_P m 0 0 - a • (p1_P m 0 1 + p1_P m 1 0)).PosSemidef := by
  rw [p1_order_P, p1_order_P, p1_order_P, ← diagonal_one, diagonal_sub,
    diagonal_add, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro x
  have hne : (fun _ : Fin m => (0 : Fin 2)) ≠ fun _ => 1 :=
    fun h => zero_ne_one (congrFun h ⟨0, hm⟩)
  have hac : (a : ℂ) ≤ 1 := by exact_mod_cast ha
  rw [Pi.smul_apply]
  by_cases h : x.1.1 = fun _ => 0
  · by_cases k : x.2.1 = fun _ => 0
    · simp [h, k, hne]
    · simp only [h, k, hne, true_and, false_and, ite_false]
      split <;> simp [Complex.real_smul, sub_nonneg, hac]
  · simp only [h, false_and, ite_false]
    split <;> simp [Complex.real_smul, sub_nonneg, hac]

private theorem p1_order_tilt_nonneg (x : p1_H m) :
    0 ≤ (∏ k, qubitTilt (x.1.1 k)) * ∏ k, qubitTilt (x.2.1 k) := by
  have h (i : Fin 2) : 0 ≤ qubitTilt i := by
    fin_cases i <;> exact (Real.exp_pos _).le
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => h _) (Finset.prod_nonneg fun _ _ => h _)

private theorem p1_order_tilt (m : ℕ) :
    (flagTilt m - (p1_e m)⁻¹ • p1_P m 1 1).PosSemidef := by
  rw [flagTilt, p1_order_P, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro x
  rw [Pi.smul_apply, sub_nonneg]
  split
  · rename_i h
    have he : qubitTilt 1 ^ m * qubitTilt 1 ^ m = (p1_e m)⁻¹ := by
      change Real.exp (1 / 2) ^ m * Real.exp (1 / 2) ^ m = (Real.exp (-(m : ℝ)))⁻¹
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_neg, inv_inv]
      congr 1
      ring
    simp [h.1, h.2, he, Complex.real_smul]
  · simpa using Complex.zero_le_real.mpr (p1_order_tilt_nonneg x)

private theorem p1_order_Q (m : ℕ) :
    p1_Q m = (1 / 2 : ℝ) • (1 + flagTilt m) := by
  rw [p1_Q, ← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ)]
  norm_num

private theorem p1_order_bound (hm : 0 < m) (hV : HiddenMatrixBounds m V)
    (a t : ℝ) (ha : a ≤ 1) (ht : t * t = (p1_e m)⁻¹) :
    (1 + flagTilt m - a • (p1_P m 0 1 + p1_P m 1 0) + t • p1_C V).PosSemidef := by
  have h := p1_positive_pair (p1_J m 0 0) (t • p1_J m 1 1) V hV.1
  simp only [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ht, ← smul_add] at h
  change (p1_P m 0 0 + (p1_e m)⁻¹ • p1_P m 1 1 + t • p1_C V).PosSemidef at h
  convert ((p1_order_identity hm a ha).add (p1_order_tilt m)).add h using 1
  abel

/-- The averaged tilt is positive definite and bounds half the witness on both sides. -/
theorem p1_order (hm : 0 < m) (hV : HiddenMatrixBounds m V) :
    (p1_Q m).PosDef ∧ (p1_Q m - (1 / 2 : ℝ) • p1_W V).PosSemidef ∧
      ((1 / 2 : ℝ) • p1_W V + p1_Q m).PosSemidef := by
  have hs : (p1_s m)⁻¹ * (p1_s m)⁻¹ = (p1_e m)⁻¹ := by
    rw [← mul_inv, p1_s, p1_e, Real.mul_self_sqrt (Real.exp_pos _).le]
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  rw [p1_order_Q, p1_W]
  refine ⟨?_, ?_, ?_⟩
  · apply PosDef.smul _ hh
    apply PosDef.one.add_posSemidef
    exact PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (p1_order_tilt_nonneg x)
  · rw [← smul_sub]
    apply PosSemidef.smul _ hh.le
    convert p1_order_bound V hm hV (1 / 1000) (p1_s m)⁻¹ (by norm_num) hs using 1
    abel
  · rw [← smul_add]
    apply PosSemidef.smul _ hh.le
    have h := p1_order_bound V hm hV (-(1 / 1000)) (-(p1_s m)⁻¹) (by norm_num)
      (by rw [neg_mul_neg, hs])
    rw [neg_smul, neg_smul] at h
    convert h using 1
    abel

end
end ThermalTriviality
