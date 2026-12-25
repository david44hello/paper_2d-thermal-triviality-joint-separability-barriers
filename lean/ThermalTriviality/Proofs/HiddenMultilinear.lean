-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith

/-!
# Extending product matrix element bounds from a net

A bound on a 1/8-net of each unit sphere extends to all product matrix elements
with a factor of at most two. Real linearity handles both sides of the matrix element.
-/

@[expose] public section

open Matrix

namespace ThermalTriviality

private theorem p2_multilinear_one {n : Type} [Fintype n]
    {S : Finset (EuclideanSpace ℂ n)}
    (hnet : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8)
    (f : EuclideanSpace ℂ n →ₗ[ℝ] ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ S, ‖f x‖ ≤ t) (a : n → ℂ) (ha : IsUnitVec a) :
    ‖f (WithLp.toLp 2 a)‖ ≤ 8 / 7 * t := by
  let F := f.toContinuousLinearMap
  have hF : ‖F‖ ≤ t + ‖F‖ * (1 / 8) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnet x hx
    calc
      ‖F x‖ ≤ ‖F y‖ + ‖F x - F y‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖F y‖ + ‖F (x - y)‖ := by rw [map_sub]
      _ ≤ t + ‖F‖ * (1 / 8) :=
        add_le_add (h y hy) ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg F)))
  have ha' : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ n)‖ = 1 := by
    unfold IsUnitVec at ha
    rw [PiLp.norm_eq_of_L2]
    simp only [Complex.sq_norm, ha, Real.sqrt_one]
  calc
    ‖f (WithLp.toLp 2 a)‖ ≤ ‖F‖ * ‖(WithLp.toLp 2 a : EuclideanSpace ℂ n)‖ := F.le_opNorm _
    _ ≤ 8 / 7 * t := by
      rw [ha', mul_one]
      linarith only [hF]

private theorem p2_multilinear_pair {n : Type} [Fintype n]
    {S : Finset (EuclideanSpace ℂ n)}
    (hnet : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8)
    (f : (n × n → ℂ) →ₗ[ℝ] ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖f (prodVec x y)‖ ≤ t)
    (a b : n → ℂ) (ha : IsUnitVec a) (hb : IsUnitVec b) :
    ‖f (prodVec a b)‖ ≤ 8 / 7 * (8 / 7 * t) := by
  let P : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n →ₗ[ℝ] (n × n → ℂ) :=
    LinearMap.mk₂ ℝ (fun x y => prodVec x y)
      (fun x x' y => funext fun i => add_mul (x i.1) (x' i.1) (y i.2))
      (fun r x y => funext fun i => smul_mul_assoc r (x i.1) (y i.2))
      (fun x y y' => funext fun i => mul_add (x i.1) (y i.2) (y' i.2))
      (fun r x y => funext fun i => mul_smul_comm r (x i.1) (y i.2))
  refine p2_multilinear_one hnet (f.comp (P (WithLp.toLp 2 a))) (by positivity) ?_ b hb
  intro y hy
  exact p2_multilinear_one hnet (f.comp (P.flip y)) ht (fun x hx => h x hx y hy) a ha

/-- A uniform bound on a 1/8-net in all four arguments gives twice the bound on unit vectors. -/
theorem p2_multilinear {n : Type} [Fintype n]
    (V : Matrix (n × n) (n × n) ℂ) (S : Finset (EuclideanSpace ℂ n))
    (hnet : ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 8)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, ‖prodElem V x y z w‖ ≤ t) :
    ∀ a b c e : n → ℂ, IsUnitVec a → IsUnitVec b → IsUnitVec c → IsUnitVec e →
      ‖prodElem V a b c e‖ ≤ 2 * t := by
  -- The one-slot estimate only needs coverage, so the net points may even lie off the sphere.
  intro a b c e ha hb hc he
  let left : (n × n → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun u => star u ⬝ᵥ (V *ᵥ prodVec c e)
      map_add' := fun u v => by rw [star_add, add_dotProduct]
      map_smul' := fun r u => by
        rw [star_smul, star_trivial, smul_dotProduct]
        rfl }
  calc
    ‖prodElem V a b c e‖ ≤ 8 / 7 * (8 / 7 * (8 / 7 * (8 / 7 * t))) := by
      refine p2_multilinear_pair hnet left (by positivity) ?_ a b ha hb
      intro x hx y hy
      let right : (n × n → ℂ) →ₗ[ℝ] ℂ :=
        { toFun := fun u => star (prodVec x y) ⬝ᵥ (V *ᵥ u)
          map_add' := fun u v => by rw [mulVec_add, dotProduct_add]
          map_smul' := fun r u => by
            rw [mulVec_smul, dotProduct_smul]
            rfl }
      exact p2_multilinear_pair hnet right ht (h x hx y hy) c e hc he
    _ ≤ 2 * t := by linarith only [ht]

end ThermalTriviality
