-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenDefs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Abel

/-!
# Positivity of the hidden-coherence operator and its partial transpose
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ThermalTriviality

/-- Complete the square using the positive remainder `1 - Uᴴ * U`. -/
lemma p1_positive_pair {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℂ) (U : Matrix κ κ ℂ) (hU : opNorm U ≤ 1) :
    (A * Aᴴ + B * Bᴴ + (A * U * Bᴴ + (A * U * Bᴴ)ᴴ)).PosSemidef := by
  have h : (1 - Uᴴ * U).PosSemidef := by
    apply Matrix.le_iff.mp
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (posSemidef_conjTranspose_mul_self U).nonneg).mp
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg U) hU).trans hU
  convert (posSemidef_self_mul_conjTranspose (A + B * Uᴴ)).add
    (h.mul_mul_conjTranspose_same B) using 1
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

variable {m : ℕ} (V : Matrix (p1_R m) (p1_R m) ℂ)

private lemma p1_positive_block (i j k l : Fin 2) (hV : opNorm V ≤ 1) :
    (p1_P m i j + p1_e m • p1_P m k l +
      p1_s m • (p1_J m i j * V * (p1_J m k l)ᴴ +
        (p1_J m i j * V * (p1_J m k l)ᴴ)ᴴ)).PosSemidef := by
  have hs : p1_s m * p1_s m = p1_e m := Real.mul_self_sqrt (Real.exp_pos _).le
  simpa only [p1_P, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hs, smul_add] using
    p1_positive_pair (p1_J m i j) (p1_s m • p1_J m k l) V hV

/-- Transposing the second arm exchanges its two flags and its two register indices. -/
private lemma p1_positive_transpose_block (i j k l : Fin 2) :
    partialTranspose₂ (p1_J m i j * V * (p1_J m k l)ᴴ) =
      p1_J m i l * partialTranspose₂ V * (p1_J m k j)ᴴ := by
  let e : p1_R m × p1_R m ≃ p1_R m × p1_R m :=
    ⟨fun (x, y) => ((x.1, y.2), (y.1, x.2)),
     fun (x, y) => ((x.1, y.2), (y.1, x.2)), fun _ => rfl, fun _ => rfl⟩
  have hE (t : Fin 2) (a : Arm m) (r : Reg m) : star (p1_E m t a r) = p1_E m t a r := by
    simp [p1_E]
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose₂, Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩
  simp only [e, Equiv.coe_fn_mk, conjTranspose_apply, p1_J, kronecker_apply, star_mul, hE]
  ac_rfl

private lemma p1_positive_transpose_P (m : ℕ) (i j : Fin 2) :
    partialTranspose₂ (p1_P m i j) = p1_P m i j := by
  have h : partialTranspose₂ (1 : Matrix (p1_R m) (p1_R m) ℂ) = 1 := by
    apply Matrix.ext
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [partialTranspose₂, Matrix.one_apply, eq_comm (a := d)]
  simpa only [p1_P, h, Matrix.mul_one] using
    p1_positive_transpose_block (m := m) 1 i j i j

private lemma p1_positive_transpose_G :
    partialTranspose₂ (p1_G V) = p1_G₀ m +
      p1_s m • (p1_J m 0 1 * partialTranspose₂ V * (p1_J m 1 0)ᴴ +
        (p1_J m 0 1 * partialTranspose₂ V * (p1_J m 1 0)ᴴ)ᴴ) := by
  have hadd (A B : p1_M m) :
      partialTranspose₂ (A + B) = partialTranspose₂ A + partialTranspose₂ B := rfl
  have hsmul (r : ℝ) (A : p1_M m) :
      partialTranspose₂ (r • A) = r • partialTranspose₂ A := rfl
  have hadj (A : p1_M m) : partialTranspose₂ Aᴴ = (partialTranspose₂ A)ᴴ := rfl
  simp only [p1_G, p1_G₀, p1_C, p1_T, hadd, hsmul, hadj, p1_positive_transpose_P,
    p1_positive_transpose_block]

/-- Both the hidden-coherence operator and its partial transpose are positive semidefinite. -/
theorem p1_positive (V : Matrix (p1_R m) (p1_R m) ℂ) (hm : 0 < m)
    (hV : HiddenMatrixBounds m V) :
    (p1_G V).PosSemidef ∧ (partialTranspose₂ (p1_G V)).PosSemidef := by
  have hP (i j : Fin 2) : (p1_P m i j).PosSemidef :=
    posSemidef_self_mul_conjTranspose (p1_J m i j)
  constructor
  · convert (p1_positive_block V 0 0 1 1 hV.1).add ((hP 0 1).add (hP 1 0)) using 1
    unfold p1_G p1_G₀ p1_C p1_T
    ac_rfl
  · rw [p1_positive_transpose_G]
    have he : 0 ≤ p1_e m := (Real.exp_pos _).le
    have hlt : p1_e m < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Nat.cast_pos.mpr hm))
    have hblock := p1_positive_block (partialTranspose₂ V) 0 1 1 0 hV.2.1
    convert hblock.add (((hP 0 0).add ((hP 1 1).smul he)).add
      ((hP 1 0).smul (sub_nonneg.mpr hlt.le))) using 1
    rw [sub_smul, one_smul]
    unfold p1_G₀
    abel

end ThermalTriviality
