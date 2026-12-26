-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Simultaneous bounds for signed complex sums

We average exponential bounds over all Boolean sign choices. Each coordinate contributes
a hyperbolic cosine, and four one-sided bounds control the norm of a complex sum.
-/

@[expose] public section

open Matrix

namespace ThermalTriviality

private noncomputable def p2_signs_exp (t x : ℝ) : ℝ :=
  Real.exp (t / 2 * x - t ^ 2 / 4)

private noncomputable def p2_signs_pair (t x : ℝ) : ℝ :=
  p2_signs_exp t x + p2_signs_exp t (-x)

private theorem p2_signs_nonneg (t x : ℝ) : 0 ≤ p2_signs_pair t x :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private theorem p2_signs_abs {t x : ℝ} (ht : 0 < t) (h : p2_signs_pair t x < 1) :
    |x| ≤ t / 2 := by
  have bound (y : ℝ) (hy : p2_signs_exp t y < 1) : y ≤ t / 2 := by
    by_contra! hgt
    apply hy.not_ge
    apply Real.one_le_exp
    linarith [mul_le_mul_of_nonneg_left hgt.le ht.le]
  have hp : 0 ≤ p2_signs_exp t x := (Real.exp_pos _).le
  have hn : 0 ≤ p2_signs_exp t (-x) := (Real.exp_pos _).le
  unfold p2_signs_pair at h
  exact abs_le.mpr ⟨neg_le.mp (bound (-x) (by linarith)), bound x (by linarith)⟩

private theorem p2_signs_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (t : ℝ) (hr : ∑ i, r i ^ 2 ≤ 1) :
    (∑ b : ι → Bool, p2_signs_exp t (∑ i, (if b i then (1 : ℝ) else -1) * r i)) ≤
      Fintype.card (ι → Bool) * Real.exp (-(t ^ 2) / 8) := by
  let f (i : ι) (u : Bool) := Real.exp (t / 2 * ((if u then (1 : ℝ) else -1) * r i))
  have hfactor (i : ι) : (∑ u, f i u) ≤ 2 * Real.exp (t ^ 2 / 8 * r i ^ 2) := by
    rw [Fintype.sum_bool]
    simp only [f, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, mul_neg]
    rw [show t ^ 2 / 8 * r i ^ 2 = (t / 2 * r i) ^ 2 / 2 by ring]
    have h := Real.cosh_le_exp_half_sq (t / 2 * r i)
    rw [Real.cosh_eq] at h
    linarith
  calc
    _ = (∏ i, ∑ u, f i u) * Real.exp (-(t ^ 2 / 4)) := by
      rw [Fintype.prod_sum (κ := fun _ => Bool) f, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [p2_signs_exp, sub_eq_add_neg, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    _ ≤ (∏ i, 2 * Real.exp (t ^ 2 / 8 * r i ^ 2)) * Real.exp (-(t ^ 2 / 4)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun i _ => hfactor i)
    _ = (Fintype.card (ι → Bool) : ℝ) *
        Real.exp (t ^ 2 / 8 * (∑ i, r i ^ 2) - t ^ 2 / 4) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
        ← Finset.mul_sum, mul_assoc, ← Real.exp_add, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, sub_eq_add_neg]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ t ^ 2 / 8)]

private theorem p2_signs_two_sided {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (t : ℝ) (hr : ∑ i, r i ^ 2 ≤ 1) :
    (∑ b : ι → Bool, p2_signs_pair t (∑ i, (if b i then (1 : ℝ) else -1) * r i)) ≤
      Fintype.card (ι → Bool) * (2 * Real.exp (-(t ^ 2) / 8)) := by
  have hn := p2_signs_moment (fun i => -r i) t (by simpa only [neg_sq] using hr)
  simp only [mul_neg, Finset.sum_neg_distrib] at hn
  unfold p2_signs_pair
  rw [Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, two_mul]
  exact add_le_add (p2_signs_moment r t hr) hn

private noncomputable def p2_signs_cost (t : ℝ) (z : ℂ) : ℝ :=
  p2_signs_pair t z.re + p2_signs_pair t z.im

private theorem p2_signs_complex {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (t : ℝ) (hc : ∑ i, Complex.normSq (c i) ≤ 1) :
    (∑ b : ι → Bool, p2_signs_cost t (∑ i, (if b i then (1 : ℂ) else -1) * c i)) ≤
      Fintype.card (ι → Bool) * (4 * Real.exp (-(t ^ 2) / 8)) := by
  have hr : ∑ i, (c i).re ^ 2 ≤ 1 :=
    le_trans (Finset.sum_le_sum fun i _ => by rw [sq]; exact Complex.re_sq_le_normSq (c i)) hc
  have hi : ∑ i, (c i).im ^ 2 ≤ 1 :=
    le_trans (Finset.sum_le_sum fun i _ => by rw [sq]; exact Complex.im_sq_le_normSq (c i)) hc
  have hsign (u : Bool) : (if u then (1 : ℂ) else -1) = ↑(if u then (1 : ℝ) else -1) := by
    cases u <;> simp
  simp only [p2_signs_cost, hsign, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Finset.sum_add_distrib]
  refine (add_le_add (p2_signs_two_sided _ t hr) (p2_signs_two_sided _ t hi)).trans ?_
  exact le_of_eq (by ring)

/-- A single choice of signs controls every complex linear form when the sum of the
four one-sided exponential bounds over all forms is less than one. -/
theorem p2_signs {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (c : α → ι → ℂ) (t : α → ℝ)
    (hc : ∀ a, ∑ i, Complex.normSq (c a i) ≤ 1)
    (ht : ∀ a, 0 < t a)
    (hsmall : ∑ a, 4 * Real.exp (-(t a ^ 2) / 8) < 1) :
    ∃ b : ι → Bool, ∀ a, ‖∑ i, (if b i then (1 : ℂ) else -1) * c a i‖ ≤ t a := by
  let z (b : ι → Bool) (a : α) := ∑ i, (if b i then (1 : ℂ) else -1) * c a i
  have htotal : (∑ b, ∑ a, p2_signs_cost (t a) (z b a)) < ∑ _ : ι → Bool, (1 : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (Finset.sum_le_sum (fun a _ => p2_signs_complex (c a) (t a) (hc a))).trans_lt ?_
    rw [← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left hsmall (by positivity)
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_of_sum_lt htotal
  refine ⟨b, fun a => ?_⟩
  have ha : p2_signs_cost (t a) (z b a) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun a => p2_signs_cost (t a) (z b a))
      (fun _ _ => add_nonneg (p2_signs_nonneg _ _) (p2_signs_nonneg _ _))
      (Finset.mem_univ a)) hb
  unfold p2_signs_cost at ha
  have hr := p2_signs_abs (ht a) ((le_add_of_nonneg_right (p2_signs_nonneg _ _)).trans_lt ha)
  have hi := p2_signs_abs (ht a) ((le_add_of_nonneg_left (p2_signs_nonneg _ _)).trans_lt ha)
  exact (Complex.norm_le_abs_re_add_abs_im (z b a)).trans (by linarith)

end ThermalTriviality
