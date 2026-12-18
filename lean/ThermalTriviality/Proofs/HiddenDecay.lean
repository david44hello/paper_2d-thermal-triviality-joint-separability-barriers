-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decay of the random-sign failure bounds

The operator and product-vector nets give a combined failure bound below one
for all sufficiently large registers.
-/

@[expose] public section

open Matrix

namespace ThermalTriviality

-- Each net contributes at most 1/17 once the combined exponent is at most −3.
private theorem p2_decay_net (n k : ℕ) (x : ℝ) (h : (n : ℝ) * k * 3 + x ≤ -3) :
    ((17 : ℝ) ^ n) ^ k * Real.exp x ≤ 1 / 17 := by
  have h17 : (17 : ℝ) ≤ Real.exp 3 := by
    calc
      (17 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ (Real.exp 3 ^ n) ^ k * Real.exp x := by
      rw [← pow_mul, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h17 _) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * k * 3 + x) := by
      rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, Real.exp_add]
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr h
    _ ≤ 1 / 17 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h17

open Filter

/-- The union bound for the two operator norms and the product matrix elements
is eventually strictly less than one. -/
theorem p2_decay :
    ∀ᶠ m : ℕ in atTop,
      let d := (regDim m : ℝ)
      let s := Real.sqrt (Real.exp (-(m : ℝ)))
      2 * ((17 : ℝ) ^ (2 * (regDim m * regDim m))) ^ 2 *
        (4 * Real.exp (-((10 * d) ^ 2) / 8)) +
        ((17 : ℝ) ^ (2 * regDim m)) ^ 4 * (4 * Real.exp (-((d * s / 200) ^ 2) / 8)) < 1 := by
  filter_upwards [eventually_ge_atTop 17] with m hm
  let d := (regDim m : ℝ)
  let s := Real.sqrt (Real.exp (-(m : ℝ)))
  have hd : d = 8 ^ m := by
    unfold d regDim
    rw [pow_mul]
    norm_num
  have hd3 : 3 ≤ d := by
    rw [hd]
    exact le_trans (by norm_num : (3 : ℝ) ≤ 8 ^ 17) (pow_le_pow_right₀ (by norm_num) hm)
  have hlarge : 8000000 ≤ d * Real.exp (-(m : ℝ)) := by
    calc
      (8000000 : ℝ) ≤ (8 / 3 : ℝ) ^ 17 := by norm_num
      _ ≤ (8 / 3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ ≤ (8 / Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) Real.exp_one_lt_three.le) _
      _ = d * Real.exp (-(m : ℝ)) := by
        rw [hd, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  have hop := p2_decay_net (2 * (regDim m * regDim m)) 2 (-((10 * d) ^ 2) / 8) (by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hd3, sq_nonneg (d - 3)])
  have hprod := p2_decay_net (2 * regDim m) 4 (-((d * s / 200) ^ 2) / 8) (by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    unfold s
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
    linarith only [hd3, mul_le_mul_of_nonneg_left hlarge (show 0 ≤ d by linarith only [hd3])])
  linarith only [hop, hprod]

end ThermalTriviality
