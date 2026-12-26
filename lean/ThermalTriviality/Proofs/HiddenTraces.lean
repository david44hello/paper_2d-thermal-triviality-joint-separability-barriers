-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenOrder
public import ThermalTriviality.Proofs.Duality

/-!
# Trace calculations in flag sectors
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

variable {m : ℕ}

lemma p1_e_pos (m : ℕ) : 0 < p1_e m := Real.exp_pos _

lemma p1_s_pos (m : ℕ) : 0 < p1_s m := Real.sqrt_pos.mpr (p1_e_pos m)

lemma p1_D_pos (m : ℕ) : 0 < p1_D m := by
  unfold p1_D regDim
  positivity

lemma p1_Z_pos (m : ℕ) : 0 < p1_Z m :=
  mul_pos (add_pos (by norm_num) (p1_e_pos m)) (p1_D_pos m)

lemma p1_JJ (hm : 0 < m) (i j k l : Fin 2) :
    (p1_J m i j)ᴴ * p1_J m k l =
      if i = k ∧ j = l then 1 else 0 := by
  ext r t
  rw [Matrix.mul_apply, Finset.sum_eq_single ((fun _ => i, r.1), (fun _ => j, r.2))]
  · have he (a b : Fin 2) : (fun _ : Fin m => a) = (fun _ => b) ↔ a = b :=
      ⟨fun h => congrFun h ⟨0, hm⟩, fun h => by rw [h]⟩
    simp only [conjTranspose_apply, p1_order_J, ite_true, star_one, one_mul,
      Prod.ext_iff, he, Matrix.ite_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp_all
  · intro x _ hx
    simp [conjTranspose_apply, p1_order_J, hx]
  · simp

lemma p1_PP (hm : 0 < m) (i j k l : Fin 2) :
    p1_P m i j * p1_P m k l =
      if i = k ∧ j = l then p1_P m i j else 0 := by
  rw [p1_P, p1_P, ← Matrix.mul_assoc, Matrix.mul_assoc _ (p1_J m i j)ᴴ,
    p1_JJ hm]
  split
  · rename_i h
    rw [← h.1, ← h.2, Matrix.mul_one]
  · simp

lemma p1_trP (hm : 0 < m) (i j : Fin 2) :
    (p1_P m i j).trace = (p1_D m : ℂ) := by
  rw [p1_P, trace_mul_comm, p1_JJ hm, ite_eq_left ⟨rfl, rfl⟩, trace_one]
  simp [p1_D, p1_R, Reg, sq]

variable (V : Matrix (p1_R m) (p1_R m) ℂ)

/-- Coherence between distinct flag words is invisible to every diagonal test. -/
lemma p1_diag_C (hm : 0 < m) (x : p1_H m) : p1_C V x x = 0 := by
  have h0 : p1_T V x x = 0 := by
    rw [p1_T, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [conjTranspose_apply, p1_order_J, p1_order_J]
    split_ifs with h₁ h₂
    · exact (zero_ne_one (congrArg (fun a : p1_H m => a.1.1 ⟨0, hm⟩)
        (h₁.symm.trans h₂))).elim
    all_goals simp
  simp only [p1_C, Matrix.add_apply, conjTranspose_apply, h0, star_zero, add_zero]

lemma p1_trCD (hm : 0 < m) (d : p1_H m → ℂ) :
    (p1_C V * diagonal d).trace = 0 := by
  simp [trace, Matrix.mul_diagonal, p1_diag_C V hm]

lemma p1_trC (hm : 0 < m) : (p1_C V).trace = 0 := by
  simp [trace, p1_diag_C V hm]

lemma p1_trCC (hm : 0 < m) :
    (p1_C V * p1_C V).trace = 2 * (Vᴴ * V).trace := by
  have hT : p1_T V * p1_T V = 0 := by
    rw [p1_T, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (p1_J m 1 1)ᴴ]
    simp [p1_JJ hm]
  have hT' := congrArg Matrix.conjTranspose hT
  rw [conjTranspose_mul, conjTranspose_zero] at hT'
  have hu : ((p1_T V)ᴴ * p1_T V).trace = (Vᴴ * V).trace := by
    simp only [p1_T, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (p1_J m 0 0), p1_JJ hm, ite_eq_left ⟨rfl,rfl⟩, Matrix.mul_one,
      trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1_JJ hm,
      ite_eq_left ⟨rfl,rfl⟩, Matrix.one_mul]
  rw [p1_C, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hT, hT', zero_add,
    add_zero, trace_add, trace_mul_comm (p1_T V), hu, two_mul]

/-- On a constant flag sector the tilt acts by a scalar. -/
lemma p1_tilt_P (i j : Fin 2) :
    flagTilt m * p1_P m i j =
      (qubitTilt i ^ m * qubitTilt j ^ m) • p1_P m i j := by
  rw [flagTilt, p1_order_P, diagonal_mul_diagonal, ← diagonal_smul]
  apply congrArg Matrix.diagonal
  funext x
  rw [Pi.smul_apply]
  split
  · rename_i h
    simp [h.1, h.2, Complex.real_smul]
  · simp

lemma p1_trG₀ (hm : 0 < m) : (p1_G₀ m).trace = (p1_Z m : ℂ) := by
  simp only [p1_G₀, trace_add, trace_smul, p1_trP hm, p1_Z, Complex.real_smul]
  push_cast
  ring

lemma p1_trG (hm : 0 < m) : (p1_G V).trace = (p1_Z m : ℂ) := by
  rw [p1_G, trace_add, p1_trG₀ hm, trace_smul, p1_trC V hm, smul_zero, add_zero]

lemma p1_tilt_G (hm : 0 < m) :
    (flagTilt m * p1_G V).trace = (p1_Z m : ℂ) := by
  have ht : (flagTilt m * p1_C V).trace = 0 := by
    rw [trace_mul_comm]
    exact p1_trCD V hm _
  have h₀ : qubitTilt 0 ^ m * qubitTilt 0 ^ m = p1_e m := by
    change Real.exp (-(1 / 2)) ^ m * Real.exp (-(1 / 2)) ^ m = Real.exp (-(m : ℝ))
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h₁ : qubitTilt 0 ^ m * qubitTilt 1 ^ m = 1 := by
    change Real.exp (-(1 / 2)) ^ m * Real.exp (1 / 2) ^ m = 1
    rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  have h₂ : qubitTilt 1 ^ m * qubitTilt 1 ^ m = (p1_e m)⁻¹ := by
    change Real.exp (1 / 2) ^ m * Real.exp (1 / 2) ^ m = (Real.exp (-(m : ℝ)))⁻¹
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_neg, inv_inv]
    congr 1
    ring
  simp only [p1_G, p1_G₀, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, ht,
    smul_zero, add_zero, p1_tilt_P, h₀, h₁, mul_comm (qubitTilt 1 ^ m) (qubitTilt 0 ^ m),
    h₂, p1_trP hm, smul_smul, mul_inv_cancel₀ (p1_e_pos m).ne', one_smul, Complex.real_smul,
    p1_Z]
  push_cast
  ring

lemma p1_trCP (hm : 0 < m) (i j : Fin 2) :
    (p1_C V * p1_P m i j).trace = 0 := by
  rw [p1_order_P]
  exact p1_trCD V hm _

lemma p1_trWG (hm : 0 < m) :
    (p1_W V * p1_G V).trace.re =
      2 / 1000 * p1_D m - 2 * (Vᴴ * V).trace.re := by
  have hpc (i j : Fin 2) : (p1_P m i j * p1_C V).trace = 0 := by
    rw [trace_mul_comm, p1_trCP V hm]
  have hp : ((p1_P m 0 1 + p1_P m 1 0) * p1_G₀ m).trace = 2 * (p1_D m : ℂ) := by
    simp [p1_G₀, Matrix.add_mul, Matrix.mul_add, p1_PP hm, p1_trP hm, two_mul]
  have hc : (p1_C V * p1_G₀ m).trace = 0 := by
    simp only [p1_G₀, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, p1_trCP V hm,
      smul_zero, zero_add]
  rw [p1_W, p1_G, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_add (p1_C V), trace_sub, trace_smul, trace_smul,
    trace_add, trace_add, hp, hc, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, trace_smul, Matrix.add_mul, trace_add, hpc, hpc, p1_trCC V hm]
  simp only [zero_add, smul_zero, add_zero, smul_smul, inv_mul_cancel₀ (p1_s_pos m).ne',
    one_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  norm_num [Complex.mul_re]
  ring

end
end ThermalTriviality
