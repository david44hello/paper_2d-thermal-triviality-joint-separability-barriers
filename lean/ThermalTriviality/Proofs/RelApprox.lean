-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Matrix.Order

/-!
# Two-sided relative separable approximation fails on two qubits

For the two-qubit operators `G` of the relative approximation barrier this file proves:

* if a separable `J` satisfies `(1 - δ) G ≤ J ≤ (1 + δ) G` with `δ < 1`, then
  `(1 - δ) η / 2 - δ ε ≤ √((1 + δ)² (1 + ε) ε)`; the proof tests the two inequalities with
  `Ψ± = (|01⟩ ± |10⟩)/√2`, `|00⟩` and `|11⟩`, and uses that the partial transpose of a separable
  operator is positive semidefinite;
* for fixed `δ < 1` this fails once `ε ≤ c η²` for a small explicit `c > 0`;
* if `1 - δ ≤ ε / (1 + ε)`, then `J = ε I` satisfies both inequalities;
* for `G = (1 - 4ε)|ψ⟩⟨ψ| + ε I` with `ψ = √(1 - η)|00⟩ + √η|11⟩`, every separable `J ≤ M G`
  has `Tr J ≤ 3 M ε / η`; the key step is `⟨ψ|J|ψ⟩ ≤ (1 - η) Tr J` for separable `J`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-! ### General facts -/

/-- The quadratic form of a matrix on a vector with two real entries. -/
lemma h1_quad_re {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (a b : n)
    (hab : a ≠ b) (x y : ℝ) :
    RCLike.re (star (Pi.single a (x : ℂ) + Pi.single b (y : ℂ)) ⬝ᵥ
        (M *ᵥ (Pi.single a (x : ℂ) + Pi.single b (y : ℂ)))) =
      x * x * (M a a).re + x * y * ((M a b).re + (M b a).re) + y * y * (M b b).re := by
  have hba : b ≠ a := hab.symm
  simp [mulVec_add, mulVec_single, add_dotProduct, Pi.star_single, single_dotProduct,
    Complex.mul_re]
  ring

/-- Diagonal entries of a positive semidefinite matrix are real and nonnegative. -/
lemma h1_diag {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) :
    (M i i).im = 0 ∧ 0 ≤ (M i i).re := by
  have h := Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))
  exact ⟨h.2.symm, h.1⟩

/-- The `2 × 2` minors of a positive semidefinite matrix: `|M x y|² ≤ M x x · M y y`. -/
lemma h1_psd_minor {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (x y : n) : ‖M x y‖ ^ 2 ≤ (M x x).re * (M y y).re := by
  have hdet := (hM.submatrix ![x, y]).det_nonneg
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hyx : M y x = star (M x y) := (hM.isHermitian.apply y x).symm
  have hxx := (h1_diag hM x).1
  have hyy := (h1_diag hM y).1
  have h1 := (Complex.nonneg_iff.mp hdet).1
  rw [hyx] at h1
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, hxx, hyy] at h1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith

/-- The partial transpose of a product: `(A ⊗ B)^{T₂} = A ⊗ Bᵀ`. -/
lemma h1_pt_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : partialTranspose₂ (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext p q
  simp [partialTranspose₂, kroneckerMap_apply]

/-- Separable operators have positive semidefinite partial transpose. -/
lemma h1_pt_sep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix (ι × κ) (ι × κ) ℂ} (hJ : J ∈ SepCone ι κ) :
    (partialTranspose₂ J).PosSemidef := by
  induction hJ using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hX
    rw [h1_pt_kron]
    exact Matrix.PosSemidef.kronecker hA (Matrix.PosSemidef.transpose hB)
  | zero =>
    have h0 : partialTranspose₂ (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
      ext p q
      simp [partialTranspose₂]
    rw [h0]
    exact PosSemidef.zero
  | add X Y _ _ hX hY =>
    have hXY : partialTranspose₂ (X + Y) = partialTranspose₂ X + partialTranspose₂ Y := by
      ext p q
      simp [partialTranspose₂]
    rw [hXY]
    exact hX.add hY

/-- A nonnegative real multiple of a positive semidefinite matrix. -/
lemma h1_smul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (Complex.zero_le_real.mpr hc)

/-- A rank-one projector `|v⟩⟨v|` is positive semidefinite. -/
lemma h1_proj_psd {n : Type*} [Fintype n] (v : n → ℂ) : (proj v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

/-! ### The two-qubit operators -/

lemma h1_isqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `Ψ⁻ = (|01⟩ - |10⟩)/√2`. -/
noncomputable def h1_psiMinus : Fin 2 × Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket2 0 1 - ket2 1 0)

/-- The resolution of the identity `I = |00⟩⟨00| + |11⟩⟨11| + |Ψ⁺⟩⟨Ψ⁺| + |Ψ⁻⟩⟨Ψ⁻|`. -/
lemma h1_one_decomp : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
    proj (ket2 0 0) + proj (ket2 1 1) + proj psiPlus + proj h1_psiMinus := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [proj, vecMulVec_apply, psiPlus, h1_psiMinus, ket2, one_apply, h1_isqrt2] <;>
    ring

lemma h1_G_0000 (η ε : ℝ) : relApproxG η ε (0, 0) (0, 0) = ((1 - η + ε : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply]

lemma h1_G_1111 (η ε : ℝ) : relApproxG η ε (1, 1) (1, 1) = ((ε : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply]

lemma h1_G_0101 (η ε : ℝ) : relApproxG η ε (0, 1) (0, 1) = ((η / 2 + ε : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply, h1_isqrt2]
  ring

lemma h1_G_1010 (η ε : ℝ) : relApproxG η ε (1, 0) (1, 0) = ((η / 2 + ε : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply, h1_isqrt2]
  ring

lemma h1_G_0110 (η ε : ℝ) : relApproxG η ε (0, 1) (1, 0) = ((η / 2 : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply, h1_isqrt2]
  ring

lemma h1_G_1001 (η ε : ℝ) : relApproxG η ε (1, 0) (0, 1) = ((η / 2 : ℝ) : ℂ) := by
  simp [relApproxG, proj, vecMulVec_apply, psiPlus, ket2, one_apply, h1_isqrt2]
  ring

/-! ### Part (a): the necessary inequality -/

theorem prop_9_10_a_proof (η ε δ : ℝ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hJ : J ∈ SepCone (Fin 2) (Fin 2))
    (hlo : (J - ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef)
    (hhi : (((1 + δ : ℝ) : ℂ) • relApproxG η ε - J).PosSemidef) :
    (1 - δ) * η / 2 - δ * ε ≤ Real.sqrt ((1 + δ) ^ 2 * (1 + ε) * ε) := by
  -- the hypothesis `δ < 1` is not needed for this inequality
  have _ := hδ
  have hPT := h1_pt_sep hJ
  have hz := h1_psd_minor hPT (0, 0) (1, 1)
  have hw := h1_psd_minor hPT (1, 1) (0, 0)
  have ha0 := (h1_diag hPT (0, 0)).2
  have hb0 := (h1_diag hPT (1, 1)).2
  simp only [partialTranspose₂] at hz hw ha0 hb0
  have t1 := hlo.re_dotProduct_nonneg (Pi.single (0, 1) ((1 : ℝ) : ℂ) +
    Pi.single (1, 0) ((1 : ℝ) : ℂ))
  rw [h1_quad_re _ _ _ (by decide)] at t1
  have t2 := hhi.re_dotProduct_nonneg (Pi.single (0, 1) ((1 : ℝ) : ℂ) +
    Pi.single (1, 0) ((-1 : ℝ) : ℂ))
  rw [h1_quad_re _ _ _ (by decide)] at t2
  have t3 := (h1_diag hhi (0, 0)).2
  have t4 := (h1_diag hhi (1, 1)).2
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1_G_0000, h1_G_1111, h1_G_0101, h1_G_1010,
    h1_G_0110, h1_G_1001, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at t1 t2 t3 t4
  set R := (1 + δ) ^ 2 * (1 + ε) * ε with hR
  set a := (J (0, 0) (0, 0)).re
  set b := (J (1, 1) (1, 1)).re
  have hab : a * b ≤ R := by
    have ha1 : a ≤ (1 + δ) * (1 + ε) := by nlinarith
    have hb1 : b ≤ (1 + δ) * ε := by linarith
    calc a * b ≤ ((1 + δ) * (1 + ε)) * ((1 + δ) * ε) :=
          mul_le_mul ha1 hb1 hb0 (by positivity)
      _ = R := by rw [hR]; ring
  have hzR : (J (0, 1) (1, 0)).re ≤ Real.sqrt R := by
    have h := Real.abs_le_sqrt (le_trans hz hab)
    exact (Complex.re_le_norm _).trans ((le_abs_self _).trans h)
  have hba : b * a ≤ R := by rw [mul_comm]; exact hab
  have hwR : (J (1, 0) (0, 1)).re ≤ Real.sqrt R := by
    have h := Real.abs_le_sqrt (le_trans hw hba)
    exact (Complex.re_le_norm _).trans ((le_abs_self _).trans h)
  nlinarith

/-! ### Part (a): failure for `ε ≤ c η²` -/

theorem prop_9_10_a_fails_proof (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ η ε : ℝ, 0 < η → η ≤ 1 → 0 ≤ ε → ε ≤ c * η ^ 2 →
      ∀ J ∈ SepCone (Fin 2) (Fin 2),
        ¬ ((J - ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef ∧
          (((1 + δ : ℝ) : ℂ) • relApproxG η ε - J).PosSemidef) := by
  set s := 1 - δ with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  refine ⟨s ^ 2 / 128, by positivity, ?_⟩
  intro η ε hη0 hη1 hε0 hεc J hJ ⟨hlo, hhi⟩
  have key := prop_9_10_a_proof η ε δ hη0.le hε0 hδ0 hδ J hJ hlo hhi
  have hsη : 0 < s * η := mul_pos hs0 hη0
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hc1 : s ^ 2 * η ^ 2 ≤ s * η := by nlinarith [mul_le_mul hs2 hη2 (by positivity) hs0.le]
  have hε1 : ε ≤ 1 := by nlinarith
  have hL : s * η / 4 < (1 - δ) * η / 2 - δ * ε := by
    have : δ * ε ≤ ε := by nlinarith
    nlinarith
  have hR : (1 + δ) ^ 2 * (1 + ε) * ε ≤ (s * η / 4) ^ 2 := by
    have h1 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
    have h2 : (1 + δ) ^ 2 * (1 + ε) ≤ 8 := by nlinarith
    have h3 : (1 + δ) ^ 2 * (1 + ε) * ε ≤ 8 * ε := by
      exact mul_le_mul_of_nonneg_right h2 hε0
    nlinarith
  have hsq : Real.sqrt ((1 + δ) ^ 2 * (1 + ε) * ε) ≤ s * η / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hR
  linarith

/-! ### Part (a): the scalar choice `J = ε I` -/

theorem prop_9_10_a_scalar_proof (η ε δ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (h : 1 - δ ≤ ε / (1 + ε)) :
    (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈ SepCone (Fin 2) (Fin 2) ∧
      ((ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          ((1 - δ : ℝ) : ℂ) • relApproxG η ε).PosSemidef ∧
      (((1 + δ : ℝ) : ℂ) • relApproxG η ε -
          (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
  have hs : (1 - δ) * (1 + ε) ≤ ε := (le_div_iff₀ (by linarith)).mp h
  refine ⟨?_, ?_, ?_⟩
  · apply AddSubmonoid.subset_closure
    refine ⟨(ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 1, h1_smul hε PosSemidef.one,
      PosSemidef.one, ?_⟩
    rw [smul_kronecker, one_kronecker_one]
  · rcases le_or_gt (1 - δ) 0 with hneg | hpos
    · have hEq : (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          ((1 - δ : ℝ) : ℂ) • relApproxG η ε =
          ((δ * ε : ℝ) : ℂ) • 1 + ((-(1 - δ) * (1 - η) : ℝ) : ℂ) • proj (ket2 0 0) +
            ((-(1 - δ) * η : ℝ) : ℂ) • proj psiPlus := by
        ext p q
        simp only [relApproxG, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hEq]
      refine ((h1_smul (by positivity) PosSemidef.one).add ?_).add ?_
      · exact h1_smul (by nlinarith) (h1_proj_psd _)
      · exact h1_smul (by nlinarith) (h1_proj_psd _)
    · have hEq : (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          ((1 - δ : ℝ) : ℂ) • relApproxG η ε =
          ((ε - (1 - δ) * (1 + ε) : ℝ) : ℂ) • 1 + (((1 - δ) * η : ℝ) : ℂ) • proj (ket2 0 0) +
            ((1 - δ : ℝ) : ℂ) • proj (ket2 1 1) +
            (((1 - δ) * (1 - η) : ℝ) : ℂ) • proj psiPlus +
            ((1 - δ : ℝ) : ℂ) • proj h1_psiMinus := by
        simp only [relApproxG]
        rw [h1_one_decomp]
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hEq]
      refine ((((h1_smul (by linarith) PosSemidef.one).add ?_).add ?_).add ?_).add ?_
      · exact h1_smul (by positivity) (h1_proj_psd _)
      · exact h1_smul hpos.le (h1_proj_psd _)
      · exact h1_smul (mul_nonneg hpos.le (by linarith)) (h1_proj_psd _)
      · exact h1_smul hpos.le (h1_proj_psd _)
  · have hEq : ((1 + δ : ℝ) : ℂ) • relApproxG η ε -
        (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        (((1 + δ) * (1 - η) : ℝ) : ℂ) • proj (ket2 0 0) +
          (((1 + δ) * η : ℝ) : ℂ) • proj psiPlus + ((δ * ε : ℝ) : ℂ) • 1 := by
      ext p q
      simp only [relApproxG, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hEq]
    refine ((h1_smul ?_ (h1_proj_psd _)).add (h1_smul ?_ (h1_proj_psd _))).add
      (h1_smul (by positivity) PosSemidef.one)
    · exact mul_nonneg (by linarith) (by linarith)
    · positivity

/-! ### Part (b): one-sided bound -/

lemma h1_psi_eq (η : ℝ) : entangledPsi η =
    Pi.single (0, 0) ((Real.sqrt (1 - η) : ℝ) : ℂ) + Pi.single (1, 1) ((Real.sqrt η : ℝ) : ℂ) := by
  funext p
  simp [entangledPsi, ket2, Pi.single_apply]

/-- If `0 ≤ t`, `0 ≤ x`, `0 ≤ y` and `t² ≤ x y`, then `2 t ≤ x + y`. -/
lemma h1_amgm {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t ^ 2 ≤ x * y) :
    2 * t ≤ x + y := by
  nlinarith [sq_nonneg (x - y)]

/-- For a product `A ⊗ B` of positive semidefinite qubit matrices,
`⟨ψ|A ⊗ B|ψ⟩ ≤ (1 - η) Tr (A ⊗ B)`. -/
lemma h1_prod_bound (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (star (entangledPsi η) ⬝ᵥ ((A ⊗ₖ B) *ᵥ entangledPsi η)) ≤
      (1 - η) * ((A ⊗ₖ B).trace).re := by
  rw [h1_psi_eq, h1_quad_re _ _ _ (by decide), trace_kronecker, trace_fin_two, trace_fin_two]
  simp only [kroneckerMap_apply]
  set α := Real.sqrt (1 - η)
  set β := Real.sqrt η
  have hαα : α * α = 1 - η := Real.mul_self_sqrt (by linarith)
  have hββ : β * β = η := Real.mul_self_sqrt hη0
  have hβα : β ≤ α := Real.sqrt_le_sqrt (by linarith)
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hαβ : α * β ≤ 1 - η := by nlinarith
  obtain ⟨hA0i, hA0r⟩ := h1_diag hA 0
  obtain ⟨hA1i, hA1r⟩ := h1_diag hA 1
  obtain ⟨hB0i, hB0r⟩ := h1_diag hB 0
  obtain ⟨hB1i, hB1r⟩ := h1_diag hB 1
  have hA01 := h1_psd_minor hA 0 1
  have hA10 := h1_psd_minor hA 1 0
  have hB01 := h1_psd_minor hB 0 1
  have hB10 := h1_psd_minor hB 1 0
  have hr1 : (A 0 1 * B 0 1).re ≤ ‖A 0 1‖ * ‖B 0 1‖ :=
    (Complex.re_le_norm _).trans (norm_mul _ _).le
  have hr2 : (A 1 0 * B 1 0).re ≤ ‖A 1 0‖ * ‖B 1 0‖ :=
    (Complex.re_le_norm _).trans (norm_mul _ _).le
  set a0 := (A 0 0).re
  set a1 := (A 1 1).re
  set b0 := (B 0 0).re
  set b1 := (B 1 1).re
  have hp1 : 2 * (‖A 0 1‖ * ‖B 0 1‖) ≤ a0 * b1 + a1 * b0 := by
    refine h1_amgm (by positivity) (by positivity) ?_
    calc (‖A 0 1‖ * ‖B 0 1‖) ^ 2 = ‖A 0 1‖ ^ 2 * ‖B 0 1‖ ^ 2 := by ring
      _ ≤ (a0 * a1) * (b0 * b1) := mul_le_mul hA01 hB01 (by positivity) (by positivity)
      _ = (a0 * b1) * (a1 * b0) := by ring
  have hp2 : 2 * (‖A 1 0‖ * ‖B 1 0‖) ≤ a0 * b1 + a1 * b0 := by
    refine h1_amgm (by positivity) (by positivity) ?_
    calc (‖A 1 0‖ * ‖B 1 0‖) ^ 2 = ‖A 1 0‖ ^ 2 * ‖B 1 0‖ ^ 2 := by ring
      _ ≤ (a1 * a0) * (b1 * b0) := mul_le_mul hA10 hB10 (by positivity) (by positivity)
      _ = (a0 * b1) * (a1 * b0) := by ring
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, hA0i, hA1i, hB0i, hB1i]
  have hab0 : 0 ≤ α * β := by positivity
  have hq1 : 0 ≤ ‖A 0 1‖ * ‖B 0 1‖ := by positivity
  have hq2 : 0 ≤ ‖A 1 0‖ * ‖B 1 0‖ := by positivity
  have hcross : α * β * ((A 0 1 * B 0 1).re + (A 1 0 * B 1 0).re) ≤
      (1 - η) * (a0 * b1 + a1 * b0) := by
    have h1 : α * β * ((A 0 1 * B 0 1).re + (A 1 0 * B 1 0).re) ≤
        α * β * (‖A 0 1‖ * ‖B 0 1‖ + ‖A 1 0‖ * ‖B 1 0‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hab0
    have h2 : α * β * (‖A 0 1‖ * ‖B 0 1‖ + ‖A 1 0‖ * ‖B 1 0‖) ≤
        (1 - η) * (‖A 0 1‖ * ‖B 0 1‖ + ‖A 1 0‖ * ‖B 1 0‖) :=
      mul_le_mul_of_nonneg_right hαβ (by positivity)
    nlinarith
  simp only [Complex.mul_re] at hcross
  rw [hαα, hββ]
  nlinarith [mul_nonneg hA1r hB1r]

/-- For separable `J`, `⟨ψ|J|ψ⟩ ≤ (1 - η) Tr J`. -/
lemma h1_sep_bound (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    {J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hJ : J ∈ SepCone (Fin 2) (Fin 2)) :
    RCLike.re (star (entangledPsi η) ⬝ᵥ (J *ᵥ entangledPsi η)) ≤ (1 - η) * (J.trace).re := by
  induction hJ using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hX
    exact h1_prod_bound η hη0 hη1 A B hA hB
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [add_mulVec, dotProduct_add, map_add, trace_add, Complex.add_re]
    linarith

lemma h1_L_entry (η ε : ℝ) (p q : Fin 2 × Fin 2) :
    lowerApproxG η ε p q =
      ((1 - 4 * ε : ℝ) : ℂ) * (entangledPsi η p * star (entangledPsi η q)) +
        (ε : ℂ) * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q := by
  simp [lowerApproxG, proj, vecMulVec_apply]

theorem prop_9_10_b_proof (η ε M : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 4)
    (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hJ : J ∈ SepCone (Fin 2) (Fin 2))
    (hJM : ((M : ℂ) • lowerApproxG η ε - J).PosSemidef) :
    J.trace.re ≤ 3 * M * ε / η := by
  have hsep := h1_sep_bound η hη0.le hη1 hJ
  have hαα : Real.sqrt (1 - η) * Real.sqrt (1 - η) = 1 - η := Real.mul_self_sqrt (by linarith)
  have hββ : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0.le
  rw [h1_psi_eq, h1_quad_re _ _ _ (by decide)] at hsep
  have t1 := hJM.re_dotProduct_nonneg (Pi.single (0, 0) ((Real.sqrt η : ℝ) : ℂ) +
    Pi.single (1, 1) ((-Real.sqrt (1 - η) : ℝ) : ℂ))
  rw [h1_quad_re _ _ _ (by decide)] at t1
  have t2 := (h1_diag hJM (0, 1)).2
  have t3 := (h1_diag hJM (1, 0)).2
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1_L_entry η ε,
    h1_psi_eq, Complex.sub_re, Complex.re_ofReal_mul] at t1 t2 t3
  simp [one_apply, Complex.mul_re] at t1 t2 t3
  rw [trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsep ⊢
  simp only [diag_apply, Complex.add_re] at hsep ⊢
  rw [le_div_iff₀ hη0]
  linear_combination hsep + t1 + t2 + t3 +
    (M * ε - (J (0, 0) (0, 0)).re - (J (1, 1) (1, 1)).re) * hαα +
    (M * ε - (J (0, 0) (0, 0)).re - (J (1, 1) (1, 1)).re) * hββ

end ThermalTriviality
