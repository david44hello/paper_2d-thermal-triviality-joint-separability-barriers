-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.SuccPred.Archimedean

/-!
# A finite net on the complex unit sphere

A maximal family of separated unit vectors gives a `1/8`-net. Comparing volumes of
disjoint balls bounds its size in terms of the real dimension.
-/

@[expose] public section

open Matrix
open MeasureTheory Metric Module
open scoped ENNReal

namespace ThermalTriviality

/- Adapted from Mathlib's `Besicovitch.card_le_of_separated` in
`MeasureTheory/Covering/BesicovitchVectorSpace.lean`, copyright (c) 2021 Sébastien Gouëzel,
licensed under the Apache License 2.0. Here the centers have norm one and the balls have
radius `1/16`. -/
private theorem p2_net_card_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) (hS : ∀ x ∈ S, ‖x‖ = 1)
    (hsep : (S : Set E).Pairwise fun x y => 1 / 8 ≤ ‖x - y‖) :
    S.card ≤ 17 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 16
  have hδ : 0 < δ := by norm_num [δ]
  have hdisj : (S : Set E).PairwiseDisjoint fun x => ball x δ := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm, show δ + δ = 1 / 8 by norm_num [δ]]
    exact hsep hx hy hxy
  have hsub : (⋃ x ∈ S, ball x δ) ⊆ ball (0 : E) (17 * δ) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right, hS x hx]
    norm_num [δ]
  have hvol : (S.card : ℝ≥0∞) * μ (ball 0 δ) ≤
      ENNReal.ofReal ((17 : ℝ) ^ finrank ℝ E) * μ (ball 0 δ) := calc
    (S.card : ℝ≥0∞) * μ (ball 0 δ) = μ (⋃ x ∈ S, ball x δ) := by
      rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
      simp only [μ.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
    _ ≤ μ (ball 0 (17 * δ)) := measure_mono hsub
    _ = _ := μ.addHaar_ball_mul_of_pos 0 (by norm_num) δ
  have hcard := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0 : E) hδ).ne' measure_ball_lt_top.ne).mp hvol
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hcard
  exact_mod_cast hcard

/-- The complex unit sphere has a `1/8`-net of size at most `17` to the real dimension. -/
theorem p2_net (n : Type) [Fintype n] :
    ∃ S : Finset (EuclideanSpace ℂ n), S.card ≤ 17 ^ (2 * Fintype.card n) ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧
      ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8 := by
  classical
  let sizes : Set ℕ := {k | ∃ S : Finset (EuclideanSpace ℂ n), S.card = k ∧
    (∀ x ∈ S, ‖x‖ = 1) ∧ (S : Set (EuclideanSpace ℂ n)).Pairwise fun x y => 1 / 8 ≤ ‖x - y‖}
  have hbound : 17 ^ (2 * Fintype.card n) ∈ upperBounds sizes := by
    rintro _ ⟨S, rfl, hS, hsep⟩
    simpa only [finrank_real_of_complex, finrank_euclideanSpace] using p2_net_card_le S hS hsep
  have hne : sizes.Nonempty := ⟨0, ∅, rfl, by simp, by simp⟩
  obtain ⟨k, hk, hmax⟩ := BddAbove.exists_isGreatest_of_nonempty ⟨_, hbound⟩ hne
  have hcard := hbound hk
  obtain ⟨S, rfl, hS, hsep⟩ := hk
  refine ⟨S, hcard, hS, ?_⟩
  intro x hx
  by_contra! hfar
  have hxS : x ∉ S := by
    intro h
    exact (hfar x h).not_ge (by norm_num)
  have hinsert : (insert x S).card ∈ sizes := by
    refine ⟨insert x S, rfl, (Finset.forall_mem_insert ..).mpr ⟨hx, hS⟩, ?_⟩
    rw [Finset.coe_insert]
    refine hsep.insert fun y hy _ => ⟨(hfar y hy).le, ?_⟩
    rw [norm_sub_rev]
    exact (hfar y hy).le
  have hle := hmax hinsert
  rw [Finset.card_insert_of_notMem hxS] at hle
  exact Nat.not_succ_le_self _ hle

end ThermalTriviality
