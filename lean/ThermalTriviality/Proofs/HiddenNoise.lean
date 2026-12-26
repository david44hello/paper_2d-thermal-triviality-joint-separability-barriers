-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Examples

/-!
# Product noise for hidden coherence

The flag tilt interchanges the two weights of each flag qubit. The registers are
maximally mixed, and every diagonal entry has an exponential lower bound.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace ThermalTriviality

-- Include one factor of 1/8 per flag for the three register qubits that accompany it.
private theorem p1_noise_weights :
    ∃ (w : Fin 2 → ℝ) (b : ℝ), 0 < b ∧ b < 1 ∧ (∀ i, b ≤ w i) ∧
      (∑ i, w i) = 1 / 8 ∧ (∑ i, qubitTilt i * w i) = 1 / 8 := by
  let x := Real.exp (1 / 2)
  let b := 1 / (8 * (1 + x))
  have hx : 1 ≤ x := Real.one_le_exp (by norm_num)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 < b := by unfold b; positivity
  have hsum : x * b + b = 1 / 8 := by
    rw [← add_one_mul, add_comm x]
    unfold b
    field_simp
  refine ⟨![x * b, b], b, hb, ?_, ?_, ?_, ?_⟩
  · exact (div_lt_one (by positivity : 0 < 8 * (1 + x))).mpr (by linarith)
  · intro i
    fin_cases i
    · exact le_mul_of_one_le_left hb.le hx
    · exact le_rfl
  · rw [Fin.sum_univ_two]
    exact hsum
  · rw [Fin.sum_univ_two]
    change Real.exp (-(1 / 2)) * (x * b) + x * b = 1 / 8
    rw [Real.exp_neg, inv_mul_cancel_left₀ hx'.ne', add_comm, hsum]

private noncomputable def p1_noise_arm (m : ℕ) (w : Fin 2 → ℝ) (a : Arm m) : ℝ :=
  ∏ k, w (a.1 k)

private theorem p1_noise_trace (m : ℕ) (w : Fin 2 → ℝ) (hw : (∑ i, w i) = 1 / 8) :
    (diagonal fun p : Arm m × Arm m =>
      ((p1_noise_arm m w p.1 * p1_noise_arm m w p.2 : ℝ) : ℂ)).trace = 1 := by
  have h : (∑ a : Arm m, p1_noise_arm m w a) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [p1_noise_arm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Reg, Fintype.card_fin, regDim, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Fintype.sum_pow w m, hw, pow_mul, ← mul_pow]
    norm_num
  rw [trace_diagonal, ← Complex.ofReal_sum, Fintype.sum_prod_type, ← Fintype.sum_mul_sum,
    h, one_mul, Complex.ofReal_one]

private theorem p1_noise_arm_lower (m : ℕ) {w : Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hw : ∀ i, b ≤ w i) (a : Arm m) :
    b ^ m ≤ p1_noise_arm m w a := by
  calc
    b ^ m = ∏ _ : Fin m, b := by simp
    _ ≤ p1_noise_arm m w a := Finset.prod_le_prod₀ (fun _ _ => hb.le) (fun _ _ => hw _)

/-- A diagonal product state with unit trace before and after the flag tilt, whose
one-percent contribution is bounded below by an exponentially small identity. -/
theorem p1_noise : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∃ t : Arm m × Arm m → ℂ,
    diagonal t ∈ SepState (Arm m) (Arm m) ∧ (flagTilt m * diagonal t).trace = 1 ∧
    ((1 / 100 : ℝ) • diagonal t - Real.exp (-(c * m)) •
      (1 : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)).PosSemidef := by
  obtain ⟨w, b, hb, hb1, hw, hsum, htilt⟩ := p1_noise_weights
  let r := (1 / 100 : ℝ) * (b * b)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by
    calc
      r ≤ 1 / 100 * (1 * 1) := by unfold r; gcongr
      _ < 1 := by norm_num
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr hr1), ?_⟩
  intro m hm
  have hlow := p1_noise_arm_lower m hb hw
  have hnonneg (a : Arm m) : 0 ≤ p1_noise_arm m w a := (pow_nonneg hb.le m).trans (hlow a)
  refine ⟨fun p => ((p1_noise_arm m w p.1 * p1_noise_arm m w p.2 : ℝ) : ℂ),
    ⟨?_, p1_noise_trace m w hsum⟩, ?_, ?_⟩
  · let A := diagonal fun a : Arm m => (p1_noise_arm m w a : ℂ)
    have hA : A.PosSemidef := PosSemidef.diagonal fun a => Complex.zero_le_real.mpr (hnonneg a)
    apply AddSubmonoid.subset_closure
    refine ⟨A, A, hA, hA, ?_⟩
    simp only [A, diagonal_kronecker_diagonal, Complex.ofReal_mul]
  · rw [flagTilt, diagonal_mul_diagonal]
    refine Eq.trans ?_ (p1_noise_trace m (fun i => qubitTilt i * w i) htilt)
    apply congrArg Matrix.trace
    apply congrArg Matrix.diagonal
    funext p
    simp only [p1_noise_arm, Finset.prod_mul_distrib, ← Complex.ofReal_mul]
    rw [mul_mul_mul_comm]
  · rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro p
    simp only [Pi.zero_apply, Pi.smul_apply, Complex.real_smul, mul_one, sub_nonneg,
      ← Complex.ofReal_mul, Complex.real_le_real]
    rw [neg_mul, neg_neg, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log hr]
    unfold r
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_of_le_one (by norm_num) (by norm_num) hm.ne')
      (mul_le_mul (hlow p.1) (hlow p.2) (pow_nonneg hb.le m) (hnonneg p.1))
      (by positivity) (by norm_num)

end ThermalTriviality
