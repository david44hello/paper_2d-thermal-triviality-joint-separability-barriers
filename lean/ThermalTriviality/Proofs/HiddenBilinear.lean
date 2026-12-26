-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith

/-!
# Bounding the operator norm from a finite net

Approximating each unit vector in a matrix element costs at most one eighth of the
operator norm.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace ThermalTriviality

/-- A bound of `5 / 7` on all matrix elements between points of a `1 / 8`-net of the unit
sphere implies an operator norm bound of one. -/
theorem p2_bilinear {n : Type} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (S : Finset (EuclideanSpace ℂ n))
    (hs : ∀ x ∈ S, ‖x‖ = 1)
    (hnet : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖star (⇑x) ⬝ᵥ (V *ᵥ ⇑y)‖ ≤ (5 / 7 : ℝ)) :
    opNorm V ≤ 1 := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) V
  change ‖T‖ ≤ 1
  have hT : ‖T‖ ≤ 5 / 7 + 1 / 4 * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) ?_
    intro y x hy hx
    obtain ⟨a, ha, hxa⟩ := hnet x hx
    obtain ⟨b, hb, hyb⟩ := hnet y hy
    have hab : ‖⟪a, T b⟫_ℂ‖ ≤ 5 / 7 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact h a ha b hb
    have hleft : ‖⟪x - a, T y⟫_ℂ‖ ≤ 1 / 8 * ‖T‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul hxa (by simpa only [hy, mul_one] using T.le_opNorm y)
        (norm_nonneg _) (by positivity)
    have hright : ‖⟪a, T (y - b)⟫_ℂ‖ ≤ ‖T‖ * (1 / 8) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hs a ha, one_mul]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hyb (norm_nonneg _))
    rw [inner_re_symm]
    refine (RCLike.re_le_norm _).trans ?_
    have h₁ := norm_le_norm_add_norm_sub' ⟪x, T y⟫_ℂ ⟪a, T y⟫_ℂ
    have h₂ := norm_le_norm_add_norm_sub' ⟪a, T y⟫_ℂ ⟪a, T b⟫_ℂ
    rw [← inner_sub_left] at h₁
    rw [← inner_sub_right, ← map_sub] at h₂
    linarith only [h₁, h₂, hab, hleft, hright]
  linarith only [hT]

end ThermalTriviality
