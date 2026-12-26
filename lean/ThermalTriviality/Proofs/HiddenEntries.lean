-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic

/-!
# Sign matrices and their tested entries
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality
noncomputable section

section
variable {n : Type} [Fintype n]

def p2_signMat (b : n × n → Bool) : Matrix n n ℂ :=
  fun i j => if b (i, j) then 1 else -1

def p2_coeff (x y : n → ℂ) (ij : n × n) : ℂ := star (x ij.1) * y ij.2

def p2_flip (n : Type) : ((n × n) × (n × n)) ≃ ((n × n) × (n × n)) :=
  ⟨fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)),
   fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)), fun _ => rfl, fun _ => rfl⟩

lemma p2_UnitVec_of_norm (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) : IsUnitVec x := by
  simp only [IsUnitVec, Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq, hx, one_pow]

lemma p2_prod_unit {x y : n → ℂ} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    IsUnitVec (prodVec x y) := by
  rw [IsUnitVec, Fintype.sum_prod_type]
  unfold IsUnitVec at hx hy
  simp only [prodVec, map_mul, ← Finset.mul_sum, hy, mul_one, hx]

lemma p2_coeff_unit {x y : n → ℂ} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    ∑ i, Complex.normSq (p2_coeff x y i) = 1 := by
  rw [Fintype.sum_prod_type]
  unfold IsUnitVec at hx hy
  simp only [p2_coeff, map_mul, Complex.star_def, Complex.normSq_conj, ← Finset.mul_sum,
    hy, mul_one, hx]

lemma p2_entry (b : n × n → Bool) (x y : n → ℂ) :
    star x ⬝ᵥ (p2_signMat b *ᵥ y) =
      ∑ i, (if b i then (1 : ℂ) else -1) * p2_coeff x y i := by
  rw [Fintype.sum_prod_type]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, p2_signMat, p2_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma p2_entry_pt (b : (n × n) × (n × n) → Bool) (x y : n × n → ℂ) :
    star x ⬝ᵥ (partialTranspose₂ (p2_signMat b) *ᵥ y) =
      ∑ i, (if b i then (1 : ℂ) else -1) * p2_coeff x y (p2_flip n i) := by
  change star x ⬝ᵥ (p2_signMat (b ∘ p2_flip n) *ᵥ y) = _
  rw [p2_entry]
  exact Fintype.sum_equiv (p2_flip n) _ _ (fun _ => rfl)

lemma p2_sign_mass (b : n × n → Bool) (k : ℝ) :
    (((k • p2_signMat b)ᴴ * (k • p2_signMat b)).trace).re =
      (Fintype.card n : ℝ) ^ 2 * k ^ 2 := by
  have h (i j : n) : Complex.normSq ((k • p2_signMat b) i j) = k ^ 2 := by
    simp only [Matrix.smul_apply, Complex.real_smul, map_mul, p2_signMat,
      Complex.normSq_ofReal]
    split <;> simp [sq]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re, h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma p2_norm_scaled (V : Matrix n n ℂ) (k : ℝ) (hk : 0 ≤ k) (x y : n → ℂ) :
    ‖star x ⬝ᵥ ((k • V) *ᵥ y)‖ = k * ‖star x ⬝ᵥ (V *ᵥ y)‖ := by
  rw [smul_mulVec, dotProduct_smul, norm_smul, Real.norm_of_nonneg hk]

end

end
end ThermalTriviality
