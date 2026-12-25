-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Arithmetic facts of the barrier catalogue

* The closed form of the antisymmetric-state barrier: for even `d = 2t ≥ 2` the ratio
  `C(d,t)² / (C(d,t-1) C(d,t+1))` equals `((t+1)/t)² = (1 + 2/d)²`, so its logarithm is
  `2 log (1 + 2/d)`, which tends to `0`.
* The collider-label example: replacing the law of two fair bits given the labels by the product
  of its conditional marginals gives the law `(9, 11, 11, 9)/40`, whose Shannon entropy
  `1.99277...` bits is below `2` and equals `1.9928` to four decimals. The logarithms of `2`, `3`
  and `5` come with Mathlib's nine-digit bounds; the logarithm of `11` is bounded through the
  series of `log (1 - 1/100) = log (99/100)`.
-/

@[expose] public section

open Filter Topology

namespace ThermalTriviality

section B3

/-- The central binomial ratio: `C(2t,t)² / (C(2t,t-1) C(2t,t+1)) = (t+1)² / t²`. -/
theorem h3_choose_ratio (t : ℕ) (ht : 1 ≤ t) :
    (((t + t).choose t : ℕ) : ℝ) ^ 2 /
        ((((t + t).choose (t - 1) : ℕ) : ℝ) * (((t + t).choose (t + 1) : ℕ) : ℝ)) =
      ((t : ℝ) + 1) ^ 2 / (t : ℝ) ^ 2 := by
  have e1 := Nat.choose_succ_right_eq (t + t) t
  have e2 := Nat.choose_succ_right_eq (t + t) (t - 1)
  rw [Nat.sub_add_cancel ht] at e2
  rw [show t + t - t = t by omega] at e1
  rw [show t + t - (t - 1) = t + 1 by omega] at e2
  have hC1 : 0 < (t + t).choose (t - 1) := Nat.choose_pos (by omega)
  have hC2 : 0 < (t + t).choose (t + 1) := Nat.choose_pos (by omega)
  have r1 : (((t + t).choose (t + 1) : ℕ) : ℝ) * ((t : ℝ) + 1) =
      (((t + t).choose t : ℕ) : ℝ) * t := by exact_mod_cast e1
  have r2 : (((t + t).choose t : ℕ) : ℝ) * t =
      (((t + t).choose (t - 1) : ℕ) : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast e2
  have hden : (((t + t).choose (t - 1) : ℕ) : ℝ) * (((t + t).choose (t + 1) : ℕ) : ℝ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hC1) (Nat.cast_pos.mpr hC2)).ne'
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hden (pow_ne_zero 2 ht0)]
  linear_combination ((((t + t).choose t : ℕ) : ℝ) * t) * r2 -
    ((((t + t).choose (t - 1) : ℕ) : ℝ) * ((t : ℝ) + 1)) * r1

/-- `2 log (1 + 2/d) → 0`. -/
theorem h3_tendsto : Tendsto (fun d : ℕ => 2 * Real.log (1 + 2 / (d : ℝ))) atTop (𝓝 0) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1).log (by norm_num)
  simpa using h.const_mul 2

theorem barrier_B3_formula_proof :
    (∀ d : ℕ, 2 ≤ d → Even d →
      Real.log (((d.choose (d / 2)) : ℝ) ^ 2 /
          (((d.choose (d / 2 - 1)) : ℝ) * (d.choose (d / 2 + 1) : ℝ))) =
        Real.log (((d / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 2) /
          ((((d / 2 + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 1))) ∧
      Real.log (((d / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 2) /
          ((((d / 2 + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) - (d / 2 + 1 : ℕ) + 1))) =
        2 * Real.log (1 + 2 / (d : ℝ))) ∧
    Tendsto (fun d : ℕ => 2 * Real.log (1 + 2 / (d : ℝ))) atTop (𝓝 0) := by
  refine ⟨fun d hd hev => ?_, h3_tendsto⟩
  obtain ⟨t, rfl⟩ := hev
  have ht : 1 ≤ t := by omega
  rw [show (t + t) / 2 = t by omega]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs : ((t + 1 : ℕ) : ℝ) * (((t + t : ℕ) : ℝ) - (t + 1 : ℕ) + 2) /
      ((((t + 1 : ℕ) : ℝ) - 1) * (((t + t : ℕ) : ℝ) - (t + 1 : ℕ) + 1)) =
      ((t : ℝ) + 1) ^ 2 / (t : ℝ) ^ 2 := by
    push_cast
    ring
  have hsq : ((t : ℝ) + 1) ^ 2 / (t : ℝ) ^ 2 = (1 + 2 / ((t + t : ℕ) : ℝ)) ^ 2 := by
    push_cast
    field_simp
    ring
  refine ⟨by rw [h3_choose_ratio t ht, hrhs], ?_⟩
  rw [hrhs, hsq, Real.log_pow]
  norm_num

end B3

section B9

theorem h3_replaced_ff : colliderReplaced false false = 9 / 40 := by
  norm_num [colliderReplaced, colliderLabelProb, colliderCondM, colliderCondN, colliderLabel,
    Fintype.sum_bool, Fintype.sum_prod_type]

theorem h3_replaced_ft : colliderReplaced false true = 11 / 40 := by
  norm_num [colliderReplaced, colliderLabelProb, colliderCondM, colliderCondN, colliderLabel,
    Fintype.sum_bool, Fintype.sum_prod_type]

theorem h3_replaced_tf : colliderReplaced true false = 11 / 40 := by
  norm_num [colliderReplaced, colliderLabelProb, colliderCondM, colliderCondN, colliderLabel,
    Fintype.sum_bool, Fintype.sum_prod_type]

theorem h3_replaced_tt : colliderReplaced true true = 9 / 40 := by
  norm_num [colliderReplaced, colliderLabelProb, colliderCondM, colliderCondN, colliderLabel,
    Fintype.sum_bool, Fintype.sum_prod_type]

/-- `log (9/40) = 2 log 3 - 3 log 2 - log 5`. -/
theorem h3_log_nine_fortieths :
    Real.log (9 / 40) = 2 * Real.log 3 - 3 * Real.log 2 - Real.log 5 := by
  rw [show (9 / 40 : ℝ) = 3 ^ 2 / (2 ^ 3 * 5) by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- `log (11/40) = log 11 - 3 log 2 - log 5`. -/
theorem h3_log_eleven_fortieths :
    Real.log (11 / 40) = Real.log 11 - 3 * Real.log 2 - Real.log 5 := by
  rw [show (11 / 40 : ℝ) = 11 / (2 ^ 3 * 5) by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  ring

/-- `log (1 - 1/100) = log (99/100) = 2 log 3 + log 11 - 2 log 2 - 2 log 5`. -/
theorem h3_log_ninety_nine_hundredths :
    Real.log (1 - 1 / 100) =
      2 * Real.log 3 + Real.log 11 - 2 * Real.log 2 - 2 * Real.log 5 := by
  rw [show (1 - 1 / 100 : ℝ) = (3 ^ 2 * 11) / (2 ^ 2 * 5 ^ 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Two-sided bounds on `log (1 - 1/100)` from three terms of the series of `log (1 - x)`. -/
theorem h3_log_ninety_nine_hundredths_bounds :
    -(30151 / 3000000 : ℝ) - 1 / 99000000 ≤ Real.log (1 - 1 / 100) ∧
      Real.log (1 - 1 / 100) ≤ -(30151 / 3000000 : ℝ) + 1 / 99000000 := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 / 100 : ℝ)) (by norm_num) 3
  have hs : ∑ i ∈ Finset.range 3, (1 / 100 : ℝ) ^ (i + 1) / (i + 1) = 30151 / 3000000 := by
    norm_num [Finset.sum_range_succ]
  have he : |(1 / 100 : ℝ)| ^ (3 + 1) / (1 - |(1 / 100 : ℝ)|) = 1 / 99000000 := by
    norm_num [abs_of_pos]
  rw [hs, he] at z
  obtain ⟨z1, z2⟩ := abs_le.mp z
  constructor <;> linarith

/-- `log 11` to about eight digits. -/
theorem h3_log_eleven_bounds : 2.3978952 < Real.log 11 ∧ Real.log 11 < 2.3978953 := by
  obtain ⟨b1, b2⟩ := h3_log_ninety_nine_hundredths_bounds
  rw [h3_log_ninety_nine_hundredths] at b1 b2
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
      Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- The entropy of the replaced law as an explicit combination of logarithms. -/
theorem h3_entropy_eq :
    entropyBits colliderReplaced =
      ((9 / 20) * (3 * Real.log 2 + Real.log 5 - 2 * Real.log 3) +
        (11 / 20) * (3 * Real.log 2 + Real.log 5 - Real.log 11)) / Real.log 2 := by
  simp only [entropyBits, Fintype.sum_bool, h3_replaced_ff, h3_replaced_ft, h3_replaced_tf,
    h3_replaced_tt]
  push_cast
  simp only [Real.logb, h3_log_nine_fortieths, h3_log_eleven_fortieths]
  ring

theorem prop_9_13_b_proof :
    colliderReplaced false false = 9 / 40 ∧ colliderReplaced false true = 11 / 40 ∧
      colliderReplaced true false = 11 / 40 ∧ colliderReplaced true true = 9 / 40 ∧
      entropyBits colliderReplaced < 2 ∧
      |entropyBits colliderReplaced - 1.9928| < 1 / 20000 := by
  refine ⟨h3_replaced_ff, h3_replaced_ft, h3_replaced_tf, h3_replaced_tt, ?_, ?_⟩ <;>
    rw [h3_entropy_eq]
  · have h2 := Real.log_two_gt_d9
    rw [div_lt_iff₀ (by linarith)]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
      Real.log_five_gt_d9, Real.log_five_lt_d9, h3_log_eleven_bounds.1, h3_log_eleven_bounds.2]
  · have h2 := Real.log_two_gt_d9
    have hpos : (0 : ℝ) < Real.log 2 := by linarith
    rw [abs_sub_lt_iff]
    constructor
    · have : ((9 / 20) * (3 * Real.log 2 + Real.log 5 - 2 * Real.log 3) +
          (11 / 20) * (3 * Real.log 2 + Real.log 5 - Real.log 11)) / Real.log 2 < 1.99285 := by
        rw [div_lt_iff₀ hpos]
        linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
          Real.log_five_gt_d9, Real.log_five_lt_d9, h3_log_eleven_bounds.1,
          h3_log_eleven_bounds.2]
      linarith
    · have : 1.99275 < ((9 / 20) * (3 * Real.log 2 + Real.log 5 - 2 * Real.log 3) +
          (11 / 20) * (3 * Real.log 2 + Real.log 5 - Real.log 11)) / Real.log 2 := by
        rw [lt_div_iff₀ hpos]
        linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
          Real.log_five_gt_d9, Real.log_five_lt_d9, h3_log_eleven_bounds.1,
          h3_log_eleven_bounds.2]
      linarith

end B9

end ThermalTriviality
