-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8D3Mirrors
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Section 8.5 Sequential Gaussian Kraus Measurements & Grönwall Conjugation Bounds

Proves the finite-dimensional Gaussian Kraus calculus used in Theorem D(3) (§8.5):
1. `d3_gaussKraus`: Hermitian Gaussian Kraus density `K_y(D) = (2 π g)^{-1/4} exp(-(D - y)^2 / (4 g))`.
2. `d3_gaussKraus_complete`: `∫ y, K_y(D)^2 dy = 1`.
3. `d3_gaussKraus_dephase`: ignoring a reading averages rotations `e^{i t D}` at `t ~ N(0, 1/(4g))`.
4. `d3_gaussKraus_moment`: `∫ y, e^{-2 τ y} K_y(D)^2 dy = e^{2 g τ^2} e^{-2 τ D}`.
5. `d3_gauss_abs_moment_le`: `∫ (2 g / π)^{1/2} e^{-2 g t^2} e^{a |t|} dt ≤ 2 e^{a^2 / (8 g)}`.
6. `d3_gronwall_unitary_conj`: `‖e^{s D} e^{i t D'} e^{-s D}‖ ≤ exp(M_c |s| |t|)` from the
   pairwise conjugation commutator bound `‖Herm(i e^{s D} D' e^{-s D})‖ ≤ M_c |s|`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section D3Gauss

open scoped Matrix.Norms.L2Operator

/-! ### Scalar Gaussian integral identities -/

/-- Shifted Gaussian integral: `∫ y, (2 π g)^{-1/2} exp(-(y - μ)^2 / (2 g)) = 1`. -/
lemma d3_int_gauss_norm {g : ℝ} (hg : 0 < g) (μ : ℝ) :
    (∫ y : ℝ, (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g)))) = 1 := by
  rw [integral_const_mul]
  have hshift : (∫ y : ℝ, Real.exp (-((y - μ) ^ 2 / (2 * g)))) =
      ∫ y : ℝ, Real.exp (-(1 / (2 * g)) * y ^ 2) := by
    have h1 : (fun y : ℝ => Real.exp (-((y - μ) ^ 2 / (2 * g)))) =
        fun y => Real.exp (-(1 / (2 * g)) * (y - μ) ^ 2) := by
      funext y; congr 1; ring
    rw [h1]
    exact MeasureTheory.integral_sub_right_eq_self (fun x => Real.exp (-(1 / (2 * g)) * x ^ 2)) μ
  rw [hshift, integral_gaussian (1 / (2 * g))]
  have hpi : Real.pi / (1 / (2 * g)) = 2 * Real.pi * g := by field_simp [hg.ne']
  rw [hpi]
  have hpos : 0 < Real.sqrt (2 * Real.pi * g) := Real.sqrt_pos.mpr (by positivity)
  exact inv_mul_cancel₀ hpos.ne'

/-- Gaussian MGF: `∫ y, (2 π g)^{-1/2} exp(-2 τ y - (y - μ)^2 / (2 g)) = exp(-2 τ μ + 2 g τ^2)`. -/
lemma d3_int_gauss_mgf {g : ℝ} (hg : 0 < g) (μ τ : ℝ) :
    (∫ y : ℝ, Real.exp (-(2 * τ * y)) *
      ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g))))) =
    Real.exp (-(2 * τ * μ) + 2 * g * τ ^ 2) := by
  have hrew : (fun y : ℝ => Real.exp (-(2 * τ * y)) *
      ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g))))) =
      fun y => Real.exp (-(2 * τ * μ) + 2 * g * τ ^ 2) *
        ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - (μ - 2 * g * τ)) ^ 2 / (2 * g)))) := by
    funext y
    have hsq : -(2 * τ * y) + -((y - μ) ^ 2 / (2 * g)) =
        (-(2 * τ * μ) + 2 * g * τ ^ 2) + -((y - (μ - 2 * g * τ)) ^ 2 / (2 * g)) := by
      field_simp [hg.ne']; ring
    calc Real.exp (-(2 * τ * y)) *
          ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g))))
        = (Real.sqrt (2 * Real.pi * g))⁻¹ *
            (Real.exp (-(2 * τ * y)) * Real.exp (-((y - μ) ^ 2 / (2 * g)))) := by ring
      _ = (Real.sqrt (2 * Real.pi * g))⁻¹ *
            Real.exp (-(2 * τ * y) + -((y - μ) ^ 2 / (2 * g))) := by rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * g))⁻¹ *
            (Real.exp (-(2 * τ * μ) + 2 * g * τ ^ 2) *
              Real.exp (-((y - (μ - 2 * g * τ)) ^ 2 / (2 * g)))) := by rw [hsq, Real.exp_add]
      _ = _ := by ring
  rw [hrew, integral_const_mul, d3_int_gauss_norm hg (μ - 2 * g * τ), mul_one]

/-- Integrability of `exp(-a * y^2 + b * y)` for `a > 0`. -/
lemma d3_integrable_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2) + b * y + c)) volume := by
  have h1 : (fun y : ℝ => Real.exp (-(a * y ^ 2) + b * y + c)) =
      fun y => Real.exp (c + b ^ 2 / (4 * a)) * Real.exp (-a * (y - b / (2 * a)) ^ 2) := by
    funext y
    rw [← Real.exp_add]
    congr 1; field_simp [ha.ne']; ring
  rw [h1]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _

/-- Complex Gaussian Fourier identity:
`∫ t, √(2 g / π) * exp(-2 g t^2) * exp(i t δ) = exp(-δ^2 / (8 g))`. -/
lemma d3_int_gauss_fourier {g : ℝ} (hg : 0 < g) (δ : ℝ) :
    (∫ t : ℝ, (((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
      Complex.exp (((t * δ : ℝ) : ℂ) * Complex.I)) =
    ((Real.exp (-(δ ^ 2 / (8 * g))) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (((2 * g : ℝ) : ℂ)).re := by simpa using mul_pos two_pos hg
  have hf := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-(δ / (4 * g)))
  have hrew : (fun t : ℝ => (((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
      Complex.exp (((t * δ : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ => (((Real.sqrt (2 * g / Real.pi) : ℝ) : ℂ) * ((Real.exp (-(δ ^ 2 / (8 * g))) : ℝ) : ℂ)) *
        Complex.exp (-((2 * g : ℝ) : ℂ) * ((t : ℂ) + ((-(δ / (4 * g)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    funext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
    have hexp_eq :
        Complex.exp ((-(2 * g * t ^ 2) : ℝ) : ℂ) * Complex.exp (((t * δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((-(δ ^ 2 / (8 * g)) : ℝ) : ℂ) *
          Complex.exp (-((2 * g : ℝ) : ℂ) * ((t : ℂ) + ((-(δ / (4 * g)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hg0 : ((g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
      field_simp [hg0]
      ring_nf
      simp only [Complex.I_sq]
      ring
    calc ((Real.sqrt (2 * g / Real.pi) : ℝ) : ℂ) * Complex.exp ((-(2 * g * t ^ 2) : ℝ) : ℂ) *
          Complex.exp (((t * δ : ℝ) : ℂ) * Complex.I)
        = ((Real.sqrt (2 * g / Real.pi) : ℝ) : ℂ) *
            (Complex.exp ((-(2 * g * t ^ 2) : ℝ) : ℂ) * Complex.exp (((t * δ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp_eq]; ring
  rw [hrew, integral_const_mul, hf]
  have hpi_pos : 0 < Real.pi / (2 * g) := by positivity
  have hcpow : ((Real.pi : ℂ) / ((2 * g : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / (2 * g)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi_pos.le]
    push_cast; rfl
  rw [hcpow]
  have hprod : Real.sqrt (2 * g / Real.pi) * Real.sqrt (Real.pi / (2 * g)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * g / Real.pi * (Real.pi / (2 * g)) = 1 := by
      field_simp [hg.ne', Real.pi_pos.ne']
    rw [this, Real.sqrt_one]
  calc (((Real.sqrt (2 * g / Real.pi) : ℝ) : ℂ) * ((Real.exp (-(δ ^ 2 / (8 * g))) : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi / (2 * g)) : ℝ) : ℂ)
      = (((Real.sqrt (2 * g / Real.pi) * Real.sqrt (Real.pi / (2 * g)) : ℝ) : ℂ)) *
          ((Real.exp (-(δ ^ 2 / (8 * g))) : ℝ) : ℂ) := by push_cast; ring
    _ = ((Real.exp (-(δ ^ 2 / (8 * g))) : ℝ) : ℂ) := by rw [hprod, Complex.ofReal_one, one_mul]

/-- Gaussian absolute-value moment bound:
`∫ t, √(2 g / π) * exp(-2 g t^2) * exp(a |t|) ≤ 2 * exp(a^2 / (8 g))`. -/
lemma d3_gauss_abs_moment_le {g a : ℝ} (hg : 0 < g) (ha : 0 ≤ a) :
    (∫ t : ℝ, Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * |t|)) ≤
    2 * Real.exp (a ^ 2 / (8 * g)) := by
  have hint_pos : Integrable (fun t : ℝ =>
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * t)) volume := by
    have h1 : (fun t : ℝ => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * t)) =
        fun t => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2) + a * t + 0) := by
      funext t; rw [add_zero, Real.exp_add]; ring
    rw [h1]
    exact (d3_integrable_exp_quad (mul_pos two_pos hg) a 0).const_mul _
  have hint_neg : Integrable (fun t : ℝ =>
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (-(a * t))) volume := by
    have h1 : (fun t : ℝ => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (-(a * t))) =
        fun t => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2) + (-a) * t + 0) := by
      funext t; rw [add_zero, Real.exp_add, neg_mul]; ring
    rw [h1]
    exact (d3_integrable_exp_quad (mul_pos two_pos hg) (-a) 0).const_mul _
  have _ := ha
  have hpt : ∀ t : ℝ,
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * |t|) ≤
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * t) +
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (-(a * t)) := by
    intro t
    have hcoeff : 0 ≤ Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) := by positivity
    have hle : Real.exp (a * |t|) ≤ Real.exp (a * t) + Real.exp (-(a * t)) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(a * t))]
      · rw [abs_of_nonpos ht, mul_neg]; linarith [Real.exp_pos (a * t)]
    have hm := mul_le_mul_of_nonneg_left hle hcoeff
    linarith
  have hint_abs : Integrable (fun t : ℝ =>
      Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * |t|)) volume := by
    refine (hint_pos.add hint_neg).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).const_mul (2 * g)).neg)).mul
        (Real.continuous_exp.comp (continuous_abs.const_mul a))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t
  have heval : ∀ b : ℝ,
      (∫ t : ℝ, Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (b * t)) =
      Real.exp (b ^ 2 / (8 * g)) := by
    intro b
    have h1 : (fun t : ℝ => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (b * t)) =
        fun t => (Real.sqrt (2 * g / Real.pi) * Real.exp (b ^ 2 / (8 * g))) *
          Real.exp (-(2 * g) * (t - b / (4 * g)) ^ 2) := by
      funext t
      have hsq : -(2 * g * t ^ 2) + b * t = b ^ 2 / (8 * g) + -(2 * g) * (t - b / (4 * g)) ^ 2 := by
        field_simp [hg.ne']; ring
      calc Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (b * t)
          = Real.sqrt (2 * g / Real.pi) * (Real.exp (-(2 * g * t ^ 2)) * Real.exp (b * t)) := by ring
        _ = Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2) + b * t) := by rw [Real.exp_add]
        _ = Real.sqrt (2 * g / Real.pi) *
              (Real.exp (b ^ 2 / (8 * g)) * Real.exp (-(2 * g) * (t - b / (4 * g)) ^ 2)) := by
            rw [hsq, Real.exp_add]
        _ = _ := by ring
    rw [h1, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun x => Real.exp (-(2 * g) * x ^ 2)) _,
      integral_gaussian (2 * g)]
    have hprod : Real.sqrt (2 * g / Real.pi) * Real.sqrt (Real.pi / (2 * g)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * g / Real.pi * (Real.pi / (2 * g)) = 1 := by
        field_simp [hg.ne', Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    calc (Real.sqrt (2 * g / Real.pi) * Real.exp (b ^ 2 / (8 * g))) * Real.sqrt (Real.pi / (2 * g))
        = (Real.sqrt (2 * g / Real.pi) * Real.sqrt (Real.pi / (2 * g))) * Real.exp (b ^ 2 / (8 * g)) := by ring
      _ = Real.exp (b ^ 2 / (8 * g)) := by rw [hprod, one_mul]
  calc (∫ t : ℝ, Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * |t|))
      ≤ ∫ t : ℝ, (Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * t) +
          Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (-(a * t))) :=
        integral_mono hint_abs (hint_pos.add hint_neg) hpt
    _ = (∫ t : ℝ, Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp (a * t)) +
        (∫ t : ℝ, Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2)) * Real.exp ((-a) * t)) := by
        rw [integral_add hint_pos hint_neg]
        congr 2; ext t; congr 2; ring
    _ = Real.exp (a ^ 2 / (8 * g)) + Real.exp ((-a) ^ 2 / (8 * g)) := by rw [heval a, heval (-a)]
    _ = 2 * Real.exp (a ^ 2 / (8 * g)) := by rw [neg_sq]; ring

private lemma d3_s8_ud_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (f : n → ℝ) (a b : n) :
    s8_ud U f a b = ∑ q : n, U a q * ((f q : ℝ) : ℂ) * star (U b q) := by
  unfold s8_ud
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_diagonal, conjTranspose_apply]

private lemma d3_integrable_gauss_density {g : ℝ} (hg : 0 < g) (μ : ℝ) :
    Integrable (fun y : ℝ =>
      (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g)))) volume := by
  have h1 : (fun y : ℝ => (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g)))) =
      fun y => (Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((1 / (2 * g)) * y ^ 2) + (μ / g) * y + (-(μ ^ 2 / (2 * g)))) := by
    funext y; congr 2; field_simp [hg.ne']; ring
  rw [h1]
  exact (d3_integrable_exp_quad (by positivity) (μ / g) (-(μ ^ 2 / (2 * g)))).const_mul _

private lemma d3_integrable_gauss_mgf {g : ℝ} (hg : 0 < g) (μ τ : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-(2 * τ * y)) *
      ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g))))) volume := by
  have h1 : (fun y : ℝ => Real.exp (-(2 * τ * y)) *
      ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - μ) ^ 2 / (2 * g))))) =
      fun y => (Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((1 / (2 * g)) * y ^ 2) + (μ / g - 2 * τ) * y + (-(μ ^ 2 / (2 * g)))) := by
    funext y
    calc Real.exp (-(2 * τ * y)) * ((Real.sqrt (2 * Real.pi * g))⁻¹ *
          Real.exp (-((y - μ) ^ 2 / (2 * g))))
        = (Real.sqrt (2 * Real.pi * g))⁻¹ *
          (Real.exp (-(2 * τ * y)) * Real.exp (-((y - μ) ^ 2 / (2 * g)))) := by ring
      _ = (Real.sqrt (2 * Real.pi * g))⁻¹ *
          Real.exp (-(2 * τ * y) + -((y - μ) ^ 2 / (2 * g))) := by rw [Real.exp_add]
      _ = _ := by congr 2; field_simp [hg.ne']; ring
  rw [h1]
  exact (d3_integrable_exp_quad (by positivity) (μ / g - 2 * τ) (-(μ ^ 2 / (2 * g)))).const_mul _

/-! ### Matrix Gaussian Kraus operator & identities -/

/-- Spectral Gaussian Kraus operator `K_y(D) = (2 π g)^{-1/4} exp(-(D - y)^2 / (4 g))`
for a Hermitian matrix `D = s8_ud U lam`. -/
noncomputable def d3_gaussKraus {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ) (U : Matrix n n ℂ) (lam : n → ℝ) (y : ℝ) : Matrix n n ℂ :=
  s8_ud U (fun q => (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
    Real.exp (-((lam q - y) ^ 2 / (4 * g))))

lemma d3_gaussKraus_herm {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ) (U : Matrix n n ℂ) (lam : n → ℝ) (y : ℝ) :
    (d3_gaussKraus g U lam y).IsHermitian := by
  unfold d3_gaussKraus s8_ud Matrix.IsHermitian
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 1; congr 1
  ext a b
  by_cases h : a = b
  · subst h
    simp only [conjTranspose_apply, diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
  · simp only [conjTranspose_apply, diagonal_apply_ne _ (Ne.symm h), diagonal_apply_ne _ h,
      star_zero]

lemma d3_gaussKraus_sq {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (_hg : 0 < g) {U : Matrix n n ℂ} (hU2 : Uᴴ * U = 1) (lam : n → ℝ) (y : ℝ) :
    d3_gaussKraus g U lam y * d3_gaussKraus g U lam y =
    s8_ud U (fun q => (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (2 * g)))) := by
  unfold d3_gaussKraus
  rw [s8_ud_mul hU2]
  congr 1; funext q
  have hsq : (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
      (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ = (Real.sqrt (2 * Real.pi * g))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hexp : Real.exp (-((lam q - y) ^ 2 / (4 * g))) * Real.exp (-((lam q - y) ^ 2 / (4 * g))) =
      Real.exp (-((lam q - y) ^ 2 / (2 * g))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (4 * g))) *
        ((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (4 * g))))
      = ((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹) *
        (Real.exp (-((lam q - y) ^ 2 / (4 * g))) * Real.exp (-((lam q - y) ^ 2 / (4 * g)))) := by ring
    _ = (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (2 * g))) := by
        rw [hsq, hexp]

/-- Gaussian Kraus completeness: `∫ y, K_y(D)^2 dy = 1`. -/
lemma d3_gaussKraus_complete {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (lam : n → ℝ) :
    s8_matIntegral volume (fun y : ℝ => d3_gaussKraus g U lam y * d3_gaussKraus g U lam y) = 1 := by
  have hsq : ∀ y, d3_gaussKraus g U lam y * d3_gaussKraus g U lam y =
      s8_ud U (fun q => (Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (2 * g)))) :=
    d3_gaussKraus_sq hg hU2 lam
  simp_rw [hsq]
  ext a b
  unfold s8_matIntegral
  simp only [of_apply, d3_s8_ud_apply]
  have hint_q : ∀ q : n, Integrable (fun y : ℝ =>
      U a q * (((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (2 * g))) : ℝ) : ℂ) *
        star (U b q)) volume := fun q => by
    have hmul : (fun y : ℝ => U a q * (((Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((lam q - y) ^ 2 / (2 * g))) : ℝ) : ℂ) * star (U b q)) =
        fun y => (U a q * star (U b q)) *
          (((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - lam q) ^ 2 / (2 * g))) : ℝ) : ℂ) := by
      funext y
      have : (lam q - y) ^ 2 = (y - lam q) ^ 2 := by ring
      rw [this]; ring
    rw [hmul]
    exact (Complex.ofRealCLM.integrable_comp (d3_integrable_gauss_density hg (lam q))).const_mul _
  rw [MeasureTheory.integral_finsetSum _ fun q _ => hint_q q]
  have hterm : ∀ q : n, (∫ y : ℝ, U a q *
      (((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (2 * g))) : ℝ) : ℂ) *
        star (U b q)) = U a q * star (U b q) := fun q => by
    have hmul : (fun y : ℝ => U a q * (((Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((lam q - y) ^ 2 / (2 * g))) : ℝ) : ℂ) * star (U b q)) =
        fun y => (U a q * star (U b q)) *
          (((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - lam q) ^ 2 / (2 * g))) : ℝ) : ℂ) := by
      funext y
      have : (lam q - y) ^ 2 = (y - lam q) ^ 2 := by ring
      rw [this]; ring
    rw [hmul, integral_const_mul]
    have hcomp := Complex.ofRealCLM.integral_comp_comm (d3_integrable_gauss_density hg (lam q))
    change (U a q * star (U b q)) * (∫ y : ℝ, Complex.ofRealCLM
        ((Real.sqrt (2 * Real.pi * g))⁻¹ * Real.exp (-((y - lam q) ^ 2 / (2 * g))))) = _
    rw [hcomp, Complex.ofRealCLM_apply, d3_int_gauss_norm hg (lam q), Complex.ofReal_one, mul_one]
  simp_rw [hterm]
  have h1 := congrFun (congrFun hU1 a) b
  simpa only [Matrix.mul_apply, conjTranspose_apply] using h1

/-- Gaussian Kraus moment identity:
`∫ y, exp(-2 τ y) • (K_y(D)^2) dy = exp(2 g τ^2) • exp(-2 τ D)`. -/
lemma d3_gaussKraus_moment {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (lam : n → ℝ) (τ : ℝ) :
    s8_matIntegral volume (fun y : ℝ =>
      ((Real.exp (-(2 * τ * y)) : ℝ) : ℂ) • (d3_gaussKraus g U lam y * d3_gaussKraus g U lam y)) =
    ((Real.exp (2 * g * τ ^ 2) : ℝ) : ℂ) •
      NormedSpace.exp (((-(2 * τ) : ℝ) : ℂ) • s8_ud U lam) := by
  rw [s8_ud_smul, s8_exp_ud hU1 hU2, s8_ud_smul]
  simp_rw [d3_gaussKraus_sq hg hU2 lam]
  ext a b
  unfold s8_matIntegral
  simp only [of_apply, Matrix.smul_apply, smul_eq_mul, d3_s8_ud_apply]
  have hint_q : ∀ q : n, Integrable (fun y : ℝ =>
      (U a q * star (U b q)) *
        ((Real.exp (-(2 * τ * y)) * ((Real.sqrt (2 * Real.pi * g))⁻¹ *
          Real.exp (-((y - lam q) ^ 2 / (2 * g)))) : ℝ) : ℂ)) volume := fun q =>
    (Complex.ofRealCLM.integrable_comp (d3_integrable_gauss_mgf hg (lam q) τ)).const_mul _
  have hsum_rew : (fun y : ℝ => ((Real.exp (-(2 * τ * y)) : ℝ) : ℂ) *
      ∑ q : n, U a q * (((Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((lam q - y) ^ 2 / (2 * g))) : ℝ) : ℂ) * star (U b q)) =
      fun y => ∑ q : n, (U a q * star (U b q)) *
        ((Real.exp (-(2 * τ * y)) * ((Real.sqrt (2 * Real.pi * g))⁻¹ *
          Real.exp (-((y - lam q) ^ 2 / (2 * g)))) : ℝ) : ℂ) := by
    funext y; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (lam q - y) ^ 2 = (y - lam q) ^ 2 := by ring
    rw [this]; push_cast; ring
  rw [hsum_rew, MeasureTheory.integral_finsetSum _ fun q _ => hint_q q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  have hcomp := Complex.ofRealCLM.integral_comp_comm (d3_integrable_gauss_mgf hg (lam q) τ)
  change (U a q * star (U b q)) * (∫ y : ℝ, Complex.ofRealCLM
      (Real.exp (-(2 * τ * y)) * ((Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((y - lam q) ^ 2 / (2 * g)))))) = _
  rw [hcomp, Complex.ofRealCLM_apply, d3_int_gauss_mgf hg (lam q) τ]
  have hexp : Real.exp (-(2 * τ * lam q) + 2 * g * τ ^ 2) =
      Real.exp (2 * g * τ ^ 2) * Real.exp (-(2 * τ) * lam q) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; push_cast; ring

/-- Gaussian dephasing identity: ignoring the reading `y` averages the unitary rotations
`e^{i t D} X e^{-i t D}` over `t ~ N(0, 1 / (4 g))`. -/
lemma d3_gaussKraus_dephase {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (lam : n → ℝ) (X : Matrix n n ℂ) :
    s8_matIntegral volume (fun y : ℝ =>
      d3_gaussKraus g U lam y * X * d3_gaussKraus g U lam y) =
    s8_matIntegral volume (fun t : ℝ =>
      (((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) •
        (NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)) * X *
         NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)))) := by
  let X' := Uᴴ * X * U
  have hX_eq : X = U * X' * Uᴴ := by
    dsimp only [X']
    calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hexp_it : ∀ (t : ℝ),
      NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)) =
      U * diagonal (fun q => Complex.exp (((t * lam q : ℝ) : ℂ) * Complex.I)) * Uᴴ := by
    intro t
    let uU : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
    have hconj : ((t : ℝ) : ℂ) • (Complex.I • s8_ud U lam) =
        (↑uU : Matrix n n ℂ) *
          diagonal (fun q => ((t * lam q : ℝ) : ℂ) * Complex.I) * (↑(uU⁻¹) : Matrix n n ℂ) := by
      unfold s8_ud
      change ((t : ℝ) : ℂ) • (Complex.I • (U * diagonal (fun q => ((lam q : ℝ) : ℂ)) * Uᴴ)) =
        U * diagonal (fun q => ((t * lam q : ℝ) : ℂ) * Complex.I) * Uᴴ
      calc ((t : ℝ) : ℂ) • (Complex.I • (U * diagonal (fun q => ((lam q : ℝ) : ℂ)) * Uᴴ))
          = (U * (((t : ℝ) : ℂ) • (Complex.I • diagonal (fun q => ((lam q : ℝ) : ℂ))))) * Uᴴ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul]
        _ = U * diagonal (fun q => ((t * lam q : ℝ) : ℂ) * Complex.I) * Uᴴ := by
            congr 1; congr 1
            ext a b
            by_cases h : a = b
            · subst h; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; ring
            · simp [h]
    rw [hconj, Matrix.exp_units_conj uU, Matrix.exp_diagonal]
    congr 1; congr 1
    ext a b
    by_cases h : a = b
    · subst h; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    · simp [h]
  ext a b
  unfold s8_matIntegral
  simp only [of_apply]
  -- Expand LHS in eigenbasis of `U`
  have hLHS_pt : ∀ y : ℝ, (d3_gaussKraus g U lam y * X * d3_gaussKraus g U lam y) a b =
      ∑ p₁ : n, ∑ p₂ : n, (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
        (((Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) : ℝ) : ℂ) *
         (((Real.sqrt (2 * Real.pi * g))⁻¹ *
           Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g))) : ℝ) : ℂ)) := by
    intro y
    let d_y : n → ℂ := fun q => (((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
      Real.exp (-((lam q - y) ^ 2 / (4 * g))) : ℝ) : ℂ)
    have hmat : d3_gaussKraus g U lam y * X * d3_gaussKraus g U lam y =
        U * (diagonal d_y * X' * diagonal d_y) * Uᴴ := by
      rw [hX_eq]; unfold d3_gaussKraus s8_ud
      change (U * diagonal d_y * Uᴴ) * (U * X' * Uᴴ) * (U * diagonal d_y * Uᴴ) = _
      calc (U * diagonal d_y * Uᴴ) * (U * X' * Uᴴ) * (U * diagonal d_y * Uᴴ)
          = U * diagonal d_y * (Uᴴ * U) * X' * (Uᴴ * U) * diagonal d_y * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal d_y * X' * diagonal d_y) * Uᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.mul_apply]
    have hmid : ∀ p₂ : n, (U * (diagonal d_y * X' * diagonal d_y)) a p₂ =
        ∑ p₁ : n, U a p₁ * (d_y p₁ * X' p₁ p₂ * d_y p₂) := fun p₂ => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [mul_diagonal, diagonal_mul]
    simp_rw [hmid, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    have hsq_g : (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
        (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ = (Real.sqrt (2 * Real.pi * g))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have hexp_split : Real.exp (-((lam p₁ - y) ^ 2 / (4 * g))) *
        Real.exp (-((lam p₂ - y) ^ 2 / (4 * g))) =
        Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) *
        Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hg.ne']; ring
    have hprod_c : d_y p₁ * d_y p₂ =
        ((Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) : ℝ) : ℂ) *
        (((Real.sqrt (2 * Real.pi * g))⁻¹ *
          Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g))) : ℝ) : ℂ) := by
      dsimp only [d_y]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * Real.exp (-((lam p₁ - y) ^ 2 / (4 * g))) *
            ((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * Real.exp (-((lam p₂ - y) ^ 2 / (4 * g))))
          = ((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹) *
            (Real.exp (-((lam p₁ - y) ^ 2 / (4 * g))) * Real.exp (-((lam p₂ - y) ^ 2 / (4 * g)))) := by ring
        _ = (Real.sqrt (2 * Real.pi * g))⁻¹ *
            (Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) *
             Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g)))) := by rw [hsq_g, hexp_split]
        _ = _ := by ring
    calc U a p₁ * (d_y p₁ * X' p₁ p₂ * d_y p₂) * star (U b p₂)
        = (U a p₁ * X' p₁ p₂ * star (U b p₂)) * (d_y p₁ * d_y p₂) := by ring
      _ = _ := by rw [hprod_c]
  -- Expand RHS in eigenbasis of `U`
  have hRHS_pt : ∀ t : ℝ,
      ((((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) •
        (NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)) * X *
         NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)))) a b =
      ∑ p₁ : n, ∑ p₂ : n, (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
        ((((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
          Complex.exp (((t * (lam p₁ - lam p₂) : ℝ) : ℂ) * Complex.I)) := by
    intro t
    let e_p : n → ℂ := fun q => Complex.exp (((t * lam q : ℝ) : ℂ) * Complex.I)
    let e_m : n → ℂ := fun q => Complex.exp ((((-t) * lam q : ℝ) : ℂ) * Complex.I)
    have hmat : NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)) * X *
        NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • s8_ud U lam)) =
        U * (diagonal e_p * X' * diagonal e_m) * Uᴴ := by
      rw [hexp_it t, hexp_it (-t), hX_eq]
      change (U * diagonal e_p * Uᴴ) * (U * X' * Uᴴ) * (U * diagonal e_m * Uᴴ) = _
      calc (U * diagonal e_p * Uᴴ) * (U * X' * Uᴴ) * (U * diagonal e_m * Uᴴ)
          = U * diagonal e_p * (Uᴴ * U) * X' * (Uᴴ * U) * diagonal e_m * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal e_p * X' * diagonal e_m) * Uᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Matrix.smul_apply, smul_eq_mul, hmat, Matrix.mul_apply]
    have hmid : ∀ p₂ : n, (U * (diagonal e_p * X' * diagonal e_m)) a p₂ =
        ∑ p₁ : n, U a p₁ * (e_p p₁ * X' p₁ p₂ * e_m p₂) := fun p₂ => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [mul_diagonal, diagonal_mul]
    simp_rw [hmid, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    have hexp_mul : e_p p₁ * e_m p₂ =
        Complex.exp (((t * (lam p₁ - lam p₂) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e_p, e_m]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
          (U a p₁ * (e_p p₁ * X' p₁ p₂ * e_m p₂) * star (U b p₂))
        = (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
          ((((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
            (e_p p₁ * e_m p₂)) := by ring
      _ = _ := by rw [hexp_mul]
  -- Integrate both sides term-by-term
  have hint_L : ∀ p₁ p₂ : n, Integrable (fun y : ℝ =>
      (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
        (((Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) : ℝ) : ℂ) *
         (((Real.sqrt (2 * Real.pi * g))⁻¹ *
           Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g))) : ℝ) : ℂ))) volume := fun p₁ p₂ =>
    ((Complex.ofRealCLM.integrable_comp
      (d3_integrable_gauss_density hg ((lam p₁ + lam p₂) / 2))).const_mul _).const_mul _
  have hint_R : ∀ p₁ p₂ : n, Integrable (fun t : ℝ =>
      (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
        ((((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) : ℝ) : ℂ) *
          Complex.exp (((t * (lam p₁ - lam p₂) : ℝ) : ℂ) * Complex.I))) volume := fun p₁ p₂ => by
    have hr : Integrable (fun t : ℝ =>
        Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) volume := by
      have h1 : (fun t : ℝ => Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))) =
          fun t => Real.sqrt (2 * g / Real.pi) * Real.exp (-((2 * g) * t ^ 2) + 0 * t + 0) := by
        funext t; simp
      rw [h1]
      exact (d3_integrable_exp_quad (mul_pos two_pos hg) 0 0).const_mul _
    refine (hr.const_mul ‖U a p₁ * X' p₁ p₂ * star (U b p₂)‖).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · exact (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).const_mul (2 * g)).neg))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const)))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))),
        Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  simp_rw [hLHS_pt, hRHS_pt]
  rw [MeasureTheory.integral_finsetSum _ fun p₁ _ => MeasureTheory.integrable_finsetSum _ fun p₂ _ => hint_L p₁ p₂,
      MeasureTheory.integral_finsetSum _ fun p₁ _ => MeasureTheory.integrable_finsetSum _ fun p₂ _ => hint_R p₁ p₂]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun p₂ _ => hint_L p₁ p₂,
      MeasureTheory.integral_finsetSum _ fun p₂ _ => hint_R p₁ p₂]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    d3_int_gauss_fourier hg (lam p₁ - lam p₂)]
  have hcomp := Complex.ofRealCLM.integral_comp_comm
    (d3_integrable_gauss_density hg ((lam p₁ + lam p₂) / 2))
  change (U a p₁ * X' p₁ p₂ * star (U b p₂)) *
    (((Real.exp (-((lam p₁ - lam p₂) ^ 2 / (8 * g))) : ℝ) : ℂ) *
      (∫ y : ℝ, Complex.ofRealCLM ((Real.sqrt (2 * Real.pi * g))⁻¹ *
        Real.exp (-((y - (lam p₁ + lam p₂) / 2) ^ 2 / (2 * g)))))) = _
  rw [hcomp, Complex.ofRealCLM_apply, d3_int_gauss_norm hg ((lam p₁ + lam p₂) / 2),
    Complex.ofReal_one, mul_one]

/-! ### Grönwall conjugation bound for `e^{s D} e^{i t D'} e^{-s D}` -/

/-- Conjugation of a unitary rotation `e^{i t D'}` by `e^{s D}`:
if `‖Herm(i e^{s D} D' e^{-s D})‖ ≤ M_c * |s|`, then
`‖e^{s D} e^{i t D'} e^{-s D}‖ ≤ exp(M_c * |s| * |t|)`. -/
lemma d3_gronwall_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (D D' : Matrix n n ℂ) {M_c s : ℝ} (_hMc : 0 ≤ M_c)
    (hcomm_bd : opNorm (hermPart (Complex.I •
      (NormedSpace.exp (((s : ℝ) : ℂ) • D) * D' * NormedSpace.exp (((-s : ℝ) : ℂ) • D)))) ≤
      M_c * |s|) (t : ℝ) :
    opNorm (NormedSpace.exp (((s : ℝ) : ℂ) • D) *
      NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • D')) *
      NormedSpace.exp (((-s : ℝ) : ℂ) • D)) ≤
    Real.exp (M_c * |s| * |t|) := by
  by_cases hne : Nonempty n
  · obtain ⟨j₀⟩ := hne
    let E_p := NormedSpace.exp (((s : ℝ) : ℂ) • D)
    let E_m := NormedSpace.exp (((-s : ℝ) : ℂ) • D)
    have hEpm : E_p * E_m = 1 := by
      dsimp only [E_p, E_m]
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
        ← add_smul, show (((s : ℝ) : ℂ) + ((-s : ℝ) : ℂ)) = 0 by push_cast; ring,
        zero_smul, NormedSpace.exp_zero]
    have hEmp : E_m * E_p = 1 := by
      dsimp only [E_p, E_m]
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
        ← add_smul, show (((-s : ℝ) : ℂ) + ((s : ℝ) : ℂ)) = 0 by push_cast; ring,
        zero_smul, NormedSpace.exp_zero]
    let M_gen : Matrix n n ℂ := ((t : ℝ) : ℂ) • (Complex.I • D')
    let Q : Matrix n n ℂ := E_p * M_gen * E_m
    let V (u : ℝ) : Matrix n n ℂ := E_p * NormedSpace.exp (u • M_gen) * E_m
    have hV_d : ∀ u : ℝ, HasDerivAt V (Q * V u) u := fun u => by
      have hexp_d : HasDerivAt (fun x : ℝ => NormedSpace.exp (x • M_gen))
          (M_gen * NormedSpace.exp (u • M_gen)) u :=
        hasDerivAt_exp_smul_const' M_gen u
      have h1 := (hexp_d.const_mul E_p).mul_const E_m
      refine h1.congr_deriv ?_
      dsimp only [Q, V]
      calc E_p * (M_gen * NormedSpace.exp (u • M_gen)) * E_m
          = E_p * M_gen * (E_m * E_p) * NormedSpace.exp (u • M_gen) * E_m := by
              rw [hEmp, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (E_p * M_gen * E_m) * (E_p * NormedSpace.exp (u • M_gen) * E_m) := by
              simp only [Matrix.mul_assoc]
    have hQH_bd : opNorm ((1 / 2 : ℂ) • (Q + Qᴴ)) ≤ M_c * |s| * |t| := by
      have h1 : (1 / 2 : ℂ) • (Q + Qᴴ) = ((t : ℝ) : ℂ) • hermPart (Complex.I • (E_p * D' * E_m)) := by
        have hQ_eq : Q = ((t : ℝ) : ℂ) • (Complex.I • (E_p * D' * E_m)) := by
          dsimp only [Q, M_gen]; simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [hQ_eq]; unfold hermPart
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
      rw [h1, s8_opNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hcomm_bd (abs_nonneg t)
    refine (s8_opNorm_le_iff_sum _ (Real.exp_pos _).le).mpr fun v => ?_
    let W_v : Matrix n n ℂ := Matrix.of fun i j => if j = j₀ then v i else 0
    let Z_v (u : ℝ) : Matrix n n ℂ := V u * W_v
    have hZ_d : ∀ u : ℝ, HasDerivAt Z_v (Q * Z_v u + Z_v u * 0) u := fun u =>
      ((hV_d u).mul_const W_v).congr_deriv (by simp [Z_v, Matrix.mul_assoc])
    have hgron := s8_gronwall_hsNorm Z_v (fun _ => Q) (fun _ => 0) hZ_d
      (A_lin := M_c * |s| * |t|) (B_quad := 0) fun _ _ _ => by
        simp only [conjTranspose_zero, add_zero, smul_zero, s8_opNorm_zero, zero_mul]
        exact hQH_bd
    simp only [zero_div, add_zero] at hgron
    have hhs_eq : ∀ M : Matrix n n ℂ, hsNorm (M * W_v) ^ 2 = ∑ i : n, ‖(M *ᵥ v) i‖ ^ 2 := fun M => by
      rw [s8_hsNorm_sq, s8_trace_conjTranspose_mul_self_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j₀]
      · congr 1; simp [Matrix.mul_apply, mulVec, dotProduct, W_v]
      · intro j _ hj
        have h0 : (M * W_v) i j = 0 := by simp [Matrix.mul_apply, W_v, hj]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hV0 : V 0 = 1 := by
      dsimp only [V]; simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, hEpm]
    have hV1 : V 1 = E_p * NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • D')) * E_m := by
      dsimp only [V, M_gen]; simp only [one_smul]
    have hsq := pow_le_pow_left₀ (s8_hsNorm_nonneg _) hgron 2
    rw [mul_pow, hhs_eq, hhs_eq, hV0, hV1, Matrix.one_mulVec] at hsq
    exact hsq
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have h0 : NormedSpace.exp (((s : ℝ) : ℂ) • D) *
        NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • D')) *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D) = 0 := Subsingleton.elim _ _
    rw [h0, s8_opNorm_zero]; exact (Real.exp_pos _).le

end D3Gauss

end ThermalTriviality
