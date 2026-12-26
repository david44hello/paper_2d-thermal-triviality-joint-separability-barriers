-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Proofs.SwapBranch
public import ThermalTriviality.Proofs.SingleBlock

/-!
# Proposition 9.11 (Barrier B5): sum of product weights = GHZ_p cat-state resource

Unconditional finite-dimensional proofs of Proposition 9.11(a) and 9.11(b).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section BarrierB5

variable {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

omit [∀ i, DecidableEq (α i)] in
private lemma kronPi_mul_b5
    (A B : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    kronPi A * kronPi B = kronPi (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, kronPi]
  have hprod : ∀ j : ∀ i, α i,
      (∏ i : Fin p, A i (x i) (j i)) * (∏ i : Fin p, B i (j i) (y i)) =
      ∏ i : Fin p, (A i (x i) (j i) * B i (j i) (y i)) :=
    fun j => (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma kronPi_conjTranspose_b5
    (A : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    (kronPi A)ᴴ = kronPi (fun i => (A i)ᴴ) := by
  ext x y
  simp [kronPi, conjTranspose_apply]

omit [∀ i, Fintype (α i)] in
private lemma kronPi_one_b5 :
    kronPi (fun i : Fin p => (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext x y
  simp only [kronPi, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [∀ i, Fintype (α i)] in
private lemma kronPi_diagonal_b5
    (d : ∀ i : Fin p, α i → ℂ) :
    kronPi (fun i => diagonal (d i)) = diagonal (fun x => ∏ i : Fin p, d i (x i)) := by
  ext x y
  simp only [kronPi, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma kronPi_posDef_b5
    (R : ∀ i : Fin p, Matrix (α i) (α i) ℂ) (hR : ∀ i, (R i).PosDef) :
    (kronPi R).PosDef := by
  let Ui : ∀ i : Fin p, Matrix (α i) (α i) ℂ :=
    fun i => ((hR i).isHermitian.eigenvectorUnitary : Matrix (α i) (α i) ℂ)
  let ev : ∀ i : Fin p, α i → ℝ := fun i => (hR i).isHermitian.eigenvalues
  let U : Matrix (∀ i, α i) (∀ i, α i) ℂ := kronPi Ui
  have hUi_spec : ∀ i, R i = Ui i * diagonal (fun a => (ev i a : ℂ)) * (Ui i)ᴴ := by
    intro i
    have hspec := (hR i).isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    simp [Unitary.conjStarAlgAut_apply, Ui, ev, Function.comp_def, star_eq_conjTranspose]
  have hU_mul_star : U * Uᴴ = 1 := by
    rw [kronPi_conjTranspose_b5, kronPi_mul_b5]
    have h1 : (fun i => Ui i * (Ui i)ᴴ) = fun _ => 1 :=
      funext fun i => Unitary.coe_mul_star_self (hR i).isHermitian.eigenvectorUnitary
    rw [h1, kronPi_one_b5]
  have hkron_eq : kronPi R = U * diagonal (fun x => ((∏ i : Fin p, ev i (x i) : ℝ) : ℂ)) * Uᴴ := by
    have h1 : kronPi R = kronPi (fun i => Ui i * diagonal (fun a => (ev i a : ℂ)) * (Ui i)ᴴ) := by
      congr 1; exact funext hUi_spec
    rw [h1, ← kronPi_mul_b5, ← kronPi_mul_b5, ← kronPi_conjTranspose_b5, kronPi_diagonal_b5]
    congr 1; congr 1
    ext x y
    by_cases h : x = y
    · subst h; simp [Complex.ofReal_prod]
    · simp [h]
  have hdiag_pd : (diagonal (fun x : ∀ i, α i => ((∏ i : Fin p, ev i (x i) : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro x
    have hpos : 0 < ∏ i : Fin p, ev i (x i) :=
      Finset.prod_pos fun i _ => (hR i).eigenvalues_pos (x i)
    exact_mod_cast hpos
  rw [hkron_eq]
  have hinj : Function.Injective Uᴴ.mulVec := by
    intro v w hvw
    have h1 := congrArg U.mulVec hvw
    simp only [mulVec_mulVec, hU_mul_star, one_mulVec] at h1
    exact h1
  simpa only [conjTranspose_conjTranspose] using hdiag_pd.conjTranspose_mul_mul_same hinj

private lemma posDef_Q_b5
    (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hR₁ : ∀ i, (R₁ i).PosDef) (hR₂ : ∀ i, (R₂ i).PosDef) :
    ((1 / 2 : ℂ) • (kronPi R₁ * kronPi R₁ + kronPi R₂ * kronPi R₂)).PosDef := by
  have h1 : (kronPi R₁).PosDef := kronPi_posDef_b5 R₁ hR₁
  have h2 : (kronPi R₂).PosDef := kronPi_posDef_b5 R₂ hR₂
  have h1sq : (kronPi R₁ * kronPi R₁).PosDef := by
    have h1h : (kronPi R₁)ᴴ = kronPi R₁ := h1.isHermitian.eq
    have hinj : Function.Injective (kronPi R₁).mulVec := by
      obtain ⟨M, _, hM2⟩ := isUnit_iff_exists.mp h1.isUnit
      intro v w hvw
      have := congrArg M.mulVec hvw
      simpa [mulVec_mulVec, hM2] using this
    simpa [h1h] using Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
  have h2sq : (kronPi R₂ * kronPi R₂).PosDef := by
    have h2h : (kronPi R₂)ᴴ = kronPi R₂ := h2.isHermitian.eq
    have hinj : Function.Injective (kronPi R₂).mulVec := by
      obtain ⟨M, _, hM2⟩ := isUnit_iff_exists.mp h2.isUnit
      intro v w hvw
      have := congrArg M.mulVec hvw
      simpa [mulVec_mulVec, hM2] using this
    simpa [h2h] using Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
  have hsum : (kronPi R₁ * kronPi R₁ + kronPi R₂ * kronPi R₂).PosDef := h1sq.add h2sq
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hpd := hsum.smul hhalf
  have heq : ((1 / 2 : ℝ) • (kronPi R₁ * kronPi R₁ + kronPi R₂ * kronPi R₂)) =
      (1 / 2 : ℂ) • (kronPi R₁ * kronPi R₁ + kronPi R₂ * kronPi R₂) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← heq]
  exact hpd

private lemma traceNorm_isometry_b5 {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (M : Matrix n n ℂ) :
    traceNorm (V * M * Vᴴ) = traceNorm M := by
  have hsq : (V * M * Vᴴ)ᴴ * (V * M * Vᴴ) = V * (Mᴴ * M) * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have hnn : (0 : Matrix n n ℂ) ≤ Mᴴ * M := (posSemidef_conjTranspose_mul_self M).nonneg
  have hnn' : (0 : Matrix m m ℂ) ≤ V * (Mᴴ * M) * Vᴴ :=
    ((posSemidef_conjTranspose_mul_self M).mul_mul_conjTranspose_same V).nonneg
  have hge0 : (0 : Matrix m m ℂ) ≤ V * CFC.sqrt (Mᴴ * M) * Vᴴ :=
    ((CFC.sqrt_nonneg (Mᴴ * M)).posSemidef.mul_mul_conjTranspose_same V).nonneg
  have hsqrt_sq : (V * CFC.sqrt (Mᴴ * M) * Vᴴ) * (V * CFC.sqrt (Mᴴ * M) * Vᴴ) =
      V * (Mᴴ * M) * Vᴴ := by
    calc (V * CFC.sqrt (Mᴴ * M) * Vᴴ) * (V * CFC.sqrt (Mᴴ * M) * Vᴴ)
        = V * CFC.sqrt (Mᴴ * M) * (Vᴴ * V) * CFC.sqrt (Mᴴ * M) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = V * (CFC.sqrt (Mᴴ * M) * CFC.sqrt (Mᴴ * M)) * Vᴴ := by
          rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * (Mᴴ * M) * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self _ hnn]
  have hcfc : CFC.sqrt (V * (Mᴴ * M) * Vᴴ) = V * CFC.sqrt (Mᴴ * M) * Vᴴ :=
    (CFC.sqrt_eq_iff _ _ hnn' hge0).mpr hsqrt_sq
  rw [p1_trace_abs, p1_trace_abs, CFC.abs, CFC.abs, star_eq_conjTranspose, star_eq_conjTranspose,
    hsq, hcfc, trace_mul_cycle, hV, Matrix.one_mul]

private lemma dotProduct_star_mulVec_mulVec {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (u : n → ℂ) :
    dotProduct (star (A.mulVec u)) (B.mulVec u) = dotProduct (star u) ((Aᴴ * B).mulVec u) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec]

private lemma trace_mul_contraction_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Y K : Matrix n n ℂ) (hK : (1 - K * Kᴴ).PosSemidef) :
    (Y * K).trace.re ≤ traceNorm Y := by
  let hA := isHermitian_conjTranspose_mul_self Y
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : Uᴴ * (Yᴴ * Y) * U = diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using h
  have htr : (Y * K).trace = (Uᴴ * (K * Y) * U).trace := by
    rw [trace_mul_comm Y K, trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr, trace, Complex.re_sum]
  unfold traceNorm
  apply Finset.sum_le_sum
  intro j _
  let u : n → ℂ := fun i => U i j
  let v : n → ℂ := Kᴴ.mulVec u
  let w : n → ℂ := Y.mulVec u
  have hcol : ∀ M : Matrix n n ℂ, (Uᴴ * M * U) j j = dotProduct (star u) (M.mulVec u) := by
    intro M
    simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, u,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hentry : (Uᴴ * (K * Y) * U) j j = dotProduct (star v) w := by
    rw [hcol (K * Y)]
    have h1 := dotProduct_star_mulVec_mulVec Kᴴ Y u
    simpa [v, w, conjTranspose_conjTranspose] using h1.symm
  have hnorm_v : (dotProduct (star v) v).re ≤ 1 := by
    have h1 : dotProduct (star v) v = (Uᴴ * (K * Kᴴ) * U) j j := by
      rw [hcol (K * Kᴴ)]
      have h2 := dotProduct_star_mulVec_mulVec Kᴴ Kᴴ u
      simpa [v, conjTranspose_conjTranspose] using h2
    have hpsd := (hK.conjTranspose_mul_mul_same U).diag_nonneg (i := j)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUstarU] at hpsd
    have hre := (Complex.nonneg_iff.mp hpsd).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hre
    rw [h1]
    linarith
  have hnorm_w : (dotProduct (star w) w).re = hA.eigenvalues j := by
    have h1 : dotProduct (star w) w = (Uᴴ * (Yᴴ * Y) * U) j j := by
      rw [hcol (Yᴴ * Y)]
      exact dotProduct_star_mulVec_mulVec Y Y u
    rw [h1, hspec, diagonal_apply_eq, Complex.ofReal_re]
  have hv_sum : (dotProduct (star v) v).re = ∑ i : n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hw_sum : (dotProduct (star w) w).re = ∑ i : n, ‖w i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcs : ((dotProduct (star v) w).re) ^ 2 ≤ (∑ i : n, ‖v i‖ ^ 2) * (∑ i : n, ‖w i‖ ^ 2) := by
    have hre_le : |(dotProduct (star v) w).re| ≤ ∑ i : n, ‖v i‖ * ‖w i‖ := by
      calc |(dotProduct (star v) w).re|
          ≤ ‖dotProduct (star v) w‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : n, ‖star (v i) * w i‖ := norm_sum_le _ _
        _ = ∑ i : n, ‖v i‖ * ‖w i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
    have hsq1 : ((dotProduct (star v) w).re) ^ 2 ≤ (∑ i : n, ‖v i‖ * ‖w i‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
    exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  have hprod_le : (∑ i : n, ‖v i‖ ^ 2) * (∑ i : n, ‖w i‖ ^ 2) ≤ hA.eigenvalues j := by
    rw [← hv_sum, ← hw_sum, hnorm_w]
    have heig_nn : 0 ≤ hA.eigenvalues j := by
      rw [← hnorm_w, hw_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hsq_le : ((dotProduct (star v) w).re) ^ 2 ≤ hA.eigenvalues j := hcs.trans hprod_le
  rw [diag_apply, hentry]
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Proposition 9.11(a): for positive product weights `R_k = ⨂_i R_{k,i}` (`k = 1, 2`),
`Q = (R₁² + R₂²) / 2`, and Hermitian `X` on `U`,
`‖√Q X √Q‖₁ ≤ (‖R₁ X R₁‖₁ + ‖R₂ X R₂‖₁) / 2 + ‖R₁ X R₂‖₁`. -/
theorem prop_9_11_a_proof
    (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hR₁ : ∀ i, (R₁ i).PosDef) (hR₂ : ∀ i, (R₂ i).PosDef)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) (hX : X.IsHermitian) :
    let R1 := kronPi R₁
    let R2 := kronPi R₂
    let Q := (1 / 2 : ℂ) • (R1 * R1 + R2 * R2)
    traceNorm (psdSqrt Q * X * psdSqrt Q) ≤
      (traceNorm (R1 * X * R1) + traceNorm (R2 * X * R2)) / 2 +
        traceNorm (R1 * X * R2) := by
  intro R1 R2 Q
  have hR1_pd : R1.PosDef := kronPi_posDef_b5 R₁ hR₁
  have hR2_pd : R2.PosDef := kronPi_posDef_b5 R₂ hR₂
  have hQ_pd : Q.PosDef := posDef_Q_b5 R₁ R₂ hR₁ hR₂
  set sQ := psdSqrt Q with hsQ_def
  have hsQ_cfc : sQ = CFC.sqrt Q := p1_sqrt hQ_pd.posSemidef
  have hsQ_herm : sQ.IsHermitian := by
    rw [hsQ_cfc]; exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have hsQ_sq : sQ * sQ = Q := by
    rw [hsQ_cfc]; exact CFC.sqrt_mul_sqrt_self Q hQ_pd.posSemidef.nonneg
  have hsQ_unit : IsUnit sQ := by
    rw [hsQ_cfc]; exact (CFC.isUnit_sqrt_iff Q hQ_pd.posSemidef.nonneg).mpr hQ_pd.isUnit
  have hsQ_det : IsUnit sQ.det := (Matrix.isUnit_iff_isUnit_det sQ).mp hsQ_unit
  have hsQ_mul_inv : sQ * sQ⁻¹ = 1 := Matrix.mul_nonsing_inv sQ hsQ_det
  have hsQ_inv_mul : sQ⁻¹ * sQ = 1 := Matrix.nonsing_inv_mul sQ hsQ_det
  have hsQ_inv_herm : (sQ⁻¹)ᴴ = sQ⁻¹ := hsQ_herm.inv.eq
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_sq : star c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [h2]; norm_num
  have hc_mul : c * star c = (1 / 2 : ℂ) := by rw [mul_comm, hc_sq]
  let A2 : Matrix (Fin 2 × (∀ i, α i)) (∀ i, α i) ℂ :=
    Matrix.of fun p u => if p.1 = 0 then c * R1 p.2 u else c * R2 p.2 u
  have hA2_sq : A2ᴴ * A2 = Q := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h1 : ∑ x : ∀ i, α i, A2ᴴ u (0, x) * A2 (0, x) v = (1 / 2 : ℂ) * (R1 * R1) u v := by
      have hterm : ∀ x : ∀ i, α i,
          A2ᴴ u (0, x) * A2 (0, x) v = (star c * c) * (R1ᴴ u x * R1 x v) := by
        intro x
        simp only [A2, conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_mul']
        ring
      simp_rw [hterm, ← Finset.mul_sum, hc_sq, hR1_pd.isHermitian.eq, Matrix.mul_apply]
    have h2 : ∑ x : ∀ i, α i, A2ᴴ u (1, x) * A2 (1, x) v = (1 / 2 : ℂ) * (R2 * R2) u v := by
      have hterm : ∀ x : ∀ i, α i,
          A2ᴴ u (1, x) * A2 (1, x) v = (star c * c) * (R2ᴴ u x * R2 x v) := by
        intro x
        simp only [A2, conjTranspose_apply, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte, star_mul']
        ring
      simp_rw [hterm, ← Finset.mul_sum, hc_sq, hR2_pd.isHermitian.eq, Matrix.mul_apply]
    rw [h1, h2]
    simp [Q, mul_add]
  let V : Matrix (Fin 2 × (∀ i, α i)) (∀ i, α i) ℂ := A2 * sQ⁻¹
  have hV_iso : Vᴴ * V = 1 := by
    calc Vᴴ * V = (sQ⁻¹)ᴴ * (A2ᴴ * A2) * sQ⁻¹ := by simp [V, conjTranspose_mul, Matrix.mul_assoc]
      _ = sQ⁻¹ * Q * sQ⁻¹ := by rw [hsQ_inv_herm, hA2_sq]
      _ = sQ⁻¹ * (sQ * sQ) * sQ⁻¹ := by rw [hsQ_sq]
      _ = (sQ⁻¹ * sQ) * (sQ * sQ⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hsQ_inv_mul, hsQ_mul_inv, Matrix.mul_one]
  let M : Matrix (Fin 2 × (∀ i, α i)) (Fin 2 × (∀ i, α i)) ℂ := A2 * X * A2ᴴ
  have hM_eq : V * (sQ * X * sQ) * Vᴴ = M := by
    calc V * (sQ * X * sQ) * Vᴴ
        = A2 * (sQ⁻¹ * sQ) * X * (sQ * (sQ⁻¹)ᴴ) * A2ᴴ := by
            simp [V, conjTranspose_mul, Matrix.mul_assoc]
      _ = A2 * X * A2ᴴ := by rw [hsQ_inv_mul, hsQ_inv_herm, hsQ_mul_inv, Matrix.mul_one, Matrix.mul_one]
  rw [← traceNorm_isometry_b5 V hV_iso (sQ * X * sQ), hM_eq]
  have hM_herm : M.IsHermitian := by
    change (A2 * X * A2ᴴ)ᴴ = A2 * X * A2ᴴ
    simp [conjTranspose_mul, hX.eq, Matrix.mul_assoc]
  let U : Matrix (Fin 2 × (∀ i, α i)) (Fin 2 × (∀ i, α i)) ℂ :=
    (hM_herm.eigenvectorUnitary : Matrix _ _ ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  let sgn : Fin 2 × (∀ i, α i) → ℝ := fun k => if 0 ≤ hM_herm.eigenvalues k then 1 else -1
  let S : Matrix (Fin 2 × (∀ i, α i)) (Fin 2 × (∀ i, α i)) ℂ :=
    U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ
  have hS_herm : S.IsHermitian := by
    change (U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ)ᴴ = U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hS_sq : S * S = 1 := by
    calc S * S = U * diagonal (fun k => (sgn k : ℂ)) * (Uᴴ * U) *
            diagonal (fun k => (sgn k : ℂ)) * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * (diagonal (fun k => (sgn k : ℂ)) * diagonal (fun k => (sgn k : ℂ))) * Uᴴ := by
            rw [hUstarU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            congr 1; congr 1
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq, sgn]
              split_ifs <;> norm_num
            · simp [diagonal_mul_diagonal, hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hS_pos1 : (1 + S).PosSemidef := by
    have h1 : 1 + S = U * diagonal (fun k => ((1 + sgn k : ℝ) : ℂ)) * Uᴴ := by
      rw [← hUU]
      calc U * Uᴴ + U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ
          = U * (1 + diagonal (fun k => (sgn k : ℂ))) * Uᴴ := by
              simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = U * diagonal (fun k => ((1 + sgn k : ℝ) : ℂ)) * Uᴴ := by
              congr 1; congr 1; ext i j
              by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [h1]
    have hdiag : (diagonal (fun k => ((1 + sgn k : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      have : (0 : ℝ) ≤ 1 + sgn k := by simp only [sgn]; split_ifs <;> norm_num
      exact_mod_cast this
    exact hdiag.mul_mul_conjTranspose_same U
  have hS_pos2 : (1 - S).PosSemidef := by
    have h1 : 1 - S = U * diagonal (fun k => ((1 - sgn k : ℝ) : ℂ)) * Uᴴ := by
      rw [← hUU]
      calc U * Uᴴ - U * diagonal (fun k => (sgn k : ℂ)) * Uᴴ
          = U * (1 - diagonal (fun k => (sgn k : ℂ))) * Uᴴ := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = U * diagonal (fun k => ((1 - sgn k : ℝ) : ℂ)) * Uᴴ := by
              congr 1; congr 1; ext i j
              by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [h1]
    have hdiag : (diagonal (fun k => ((1 - sgn k : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      have : (0 : ℝ) ≤ 1 - sgn k := by simp only [sgn]; split_ifs <;> norm_num
      exact_mod_cast this
    exact hdiag.mul_mul_conjTranspose_same U
  have htr_M : traceNorm M = (M * S).trace.re := by
    rw [p1_trace_abs, CFC.abs_eq_cfc_norm M hM_herm.isSelfAdjoint, p1_trace_cfc M hM_herm]
    have hMspec : M = U * diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) * Uᴴ := by
      conv_lhs => rw [hM_herm.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, U, Function.comp_def, star_eq_conjTranspose]
    have hMS : (M * S).trace =
        (diagonal (fun k => ((hM_herm.eigenvalues k * sgn k : ℝ) : ℂ))).trace := by
      calc (M * S).trace
          = (U * diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) * (Uᴴ * U) *
              diagonal (fun k => (sgn k : ℂ)) * Uᴴ).trace := by
                conv_lhs => arg 1; rw [hMspec]
                simp [S, Matrix.mul_assoc]
        _ = (U * (diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) *
              diagonal (fun k => (sgn k : ℂ))) * Uᴴ).trace := by
                rw [hUstarU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) *
              diagonal (fun k => (sgn k : ℂ))).trace := by
                rw [trace_mul_cycle, hUstarU, Matrix.one_mul]
        _ = (diagonal (fun k => ((hM_herm.eigenvalues k * sgn k : ℝ) : ℂ))).trace := by
                congr 1; ext i j
                by_cases hij : i = j <;> simp [diagonal_mul_diagonal, hij, Complex.ofReal_mul]
    rw [hMS, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.ofReal_re, Real.norm_eq_abs, sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let E0 : Matrix (Fin 2 × (∀ i, α i)) (∀ i, α i) ℂ :=
    Matrix.of fun p u => if p.1 = 0 ∧ p.2 = u then 1 else 0
  let E1 : Matrix (Fin 2 × (∀ i, α i)) (∀ i, α i) ℂ :=
    Matrix.of fun p u => if p.1 = 1 ∧ p.2 = u then 1 else 0
  have hE0_iso : E0ᴴ * E0 = 1 := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E0, conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hE1_iso : E1ᴴ * E1 = 1 := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E1, conjTranspose_apply, Matrix.one_apply, eq_comm]
  let S00 := E0ᴴ * S * E0
  let S11 := E1ᴴ * S * E1
  let S01 := E0ᴴ * S * E1
  let S10 := E1ᴴ * S * E0
  have hS01_eq : S01 = S10ᴴ := by
    simp [S01, S10, conjTranspose_mul, hS_herm.eq, Matrix.mul_assoc]
  have hS00_e : ∀ u v, S00 u v = S (0, u) (0, v) := by
    intro u v
    simp [S00, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, E0,
      conjTranspose_apply, apply_ite star]
  have hS11_e : ∀ u v, S11 u v = S (1, u) (1, v) := by
    intro u v
    simp [S11, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, E1,
      conjTranspose_apply, apply_ite star]
  have hS01_e : ∀ u v, S01 u v = S (0, u) (1, v) := by
    intro u v
    simp [S01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, E0, E1,
      conjTranspose_apply, apply_ite star]
  have hS10_e : ∀ u v, S10 u v = S (1, u) (0, v) := by
    intro u v
    simp [S10, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, E0, E1,
      conjTranspose_apply, apply_ite star]
  have hM_entry : ∀ (b1 b2 : Fin 2) (u v : ∀ i, α i),
      M (b1, u) (b2, v) = (1 / 2 : ℂ) *
        ((if b1 = 0 then R1 else R2) * X * (if b2 = 0 then R1 else R2)) u v := by
    intro b1 b2 u v
    have hR1h : ∀ w, star (R1 v w) = R1 w v := fun w => by
      simpa [conjTranspose_apply] using congrFun (congrFun hR1_pd.isHermitian.eq w) v
    have hR2h : ∀ w, star (R2 v w) = R2 w v := fun w => by
      simpa [conjTranspose_apply] using congrFun (congrFun hR2_pd.isHermitian.eq w) v
    match b1, b2 with
    | 0, 0 =>
      simp only [M, Matrix.mul_apply, conjTranspose_apply, A2, Matrix.of_apply, ↓reduceIte,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [star_mul', hR1h]
      calc c * R1 u w1 * X w1 w2 * (star c * R1 w2 v)
          = (c * star c) * (R1 u w1 * X w1 w2 * R1 w2 v) := by ring
        _ = (1 / 2 : ℂ) * (R1 u w1 * X w1 w2 * R1 w2 v) := by rw [hc_mul]
    | 0, 1 =>
      simp only [M, Matrix.mul_apply, conjTranspose_apply, A2, Matrix.of_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [star_mul', hR2h]
      calc c * R1 u w1 * X w1 w2 * (star c * R2 w2 v)
          = (c * star c) * (R1 u w1 * X w1 w2 * R2 w2 v) := by ring
        _ = (1 / 2 : ℂ) * (R1 u w1 * X w1 w2 * R2 w2 v) := by rw [hc_mul]
    | 1, 0 =>
      simp only [M, Matrix.mul_apply, conjTranspose_apply, A2, Matrix.of_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [star_mul', hR1h]
      calc c * R2 u w1 * X w1 w2 * (star c * R1 w2 v)
          = (c * star c) * (R2 u w1 * X w1 w2 * R1 w2 v) := by ring
        _ = (1 / 2 : ℂ) * (R2 u w1 * X w1 w2 * R1 w2 v) := by rw [hc_mul]
    | 1, 1 =>
      simp only [M, Matrix.mul_apply, conjTranspose_apply, A2, Matrix.of_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [star_mul', hR2h]
      calc c * R2 u w1 * X w1 w2 * (star c * R2 w2 v)
          = (c * star c) * (R2 u w1 * X w1 w2 * R2 w2 v) := by ring
        _ = (1 / 2 : ℂ) * (R2 u w1 * X w1 w2 * R2 w2 v) := by rw [hc_mul]
  have hM_blocks : (M * S).trace =
      (1 / 2 : ℂ) * ((R1 * X * R1 * S00).trace + (R2 * X * R2 * S11).trace +
        (R1 * X * R2 * S10).trace + (R2 * X * R1 * S01).trace) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hM_entry, ← hS00_e, ← hS11_e, ← hS01_e, ← hS10_e, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul_sum : ∀ f : (∀ i, α i) → (∀ i, α i) → ℂ,
        ∑ x : ∀ i, α i, ∑ y : ∀ i, α i, (1 / 2 : ℂ) * f x y =
        (1 / 2 : ℂ) * ∑ x : ∀ i, α i, ∑ y : ∀ i, α i, f x y := by
      intro f
      simp_rw [← Finset.mul_sum]
    simp_rw [mul_assoc, hmul_sum]
    ring
  have h11 : (R1 * X * R1 * S00).trace.re ≤ traceNorm (R1 * X * R1) := by
    have hRXR1 : (R1 * X * R1).IsHermitian := by
      change (R1 * X * R1)ᴴ = R1 * X * R1
      simp [conjTranspose_mul, hR1_pd.isHermitian.eq, hX.eq, Matrix.mul_assoc]
    have hp1 : (1 + (-S00)).PosSemidef := by
      have h := hS_pos2.conjTranspose_mul_mul_same E0
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hE0_iso] at h
      simpa [sub_eq_add_neg, S00] using h
    have hn1 : (1 - (-S00)).PosSemidef := by
      have h := hS_pos1.conjTranspose_mul_mul_same E0
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hE0_iso] at h
      simpa [sub_neg_eq_add, S00] using h
    have hh := p1_holder hRXR1 hp1 hn1
    simpa [Matrix.mul_neg, trace_neg] using hh
  have h22 : (R2 * X * R2 * S11).trace.re ≤ traceNorm (R2 * X * R2) := by
    have hRXR2 : (R2 * X * R2).IsHermitian := by
      change (R2 * X * R2)ᴴ = R2 * X * R2
      simp [conjTranspose_mul, hR2_pd.isHermitian.eq, hX.eq, Matrix.mul_assoc]
    have hp2 : (1 + (-S11)).PosSemidef := by
      have h := hS_pos2.conjTranspose_mul_mul_same E1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hE1_iso] at h
      simpa [sub_eq_add_neg, S11] using h
    have hn2 : (1 - (-S11)).PosSemidef := by
      have h := hS_pos1.conjTranspose_mul_mul_same E1
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hE1_iso] at h
      simpa [sub_neg_eq_add, S11] using h
    have hh := p1_holder hRXR2 hp2 hn2
    simpa [Matrix.mul_neg, trace_neg] using hh
  have hS10_contr : (1 - S10 * S10ᴴ).PosSemidef := by
    have hP0_le : (1 - E0 * E0ᴴ).PosSemidef := by
      have hdiag : (1 - E0 * E0ᴴ) = E1 * E1ᴴ := by
        ext p q
        rcases p with ⟨b1, u⟩; rcases q with ⟨b2, v⟩
        fin_cases b1 <;> fin_cases b2
        · simp [E0, E1, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
        · simp [E0, E1, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
        · simp [E0, E1, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
        · simp [E0, E1, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
      rw [hdiag]
      simpa [conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self E1ᴴ
    have h1 : (E1ᴴ * S * (1 - E0 * E0ᴴ) * Sᴴ * E1).PosSemidef := by
      have := hP0_le.conjTranspose_mul_mul_same (Sᴴ * E1)
      simpa [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using this
    have heq : E1ᴴ * S * (1 - E0 * E0ᴴ) * Sᴴ * E1 = 1 - S10 * S10ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, S10, conjTranspose_mul,
        conjTranspose_conjTranspose, hS_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S, hS_sq, Matrix.one_mul, hE1_iso]
    rw [← heq]
    exact h1
  have h12 : (R1 * X * R2 * S10).trace.re ≤ traceNorm (R1 * X * R2) :=
    trace_mul_contraction_le_traceNorm (R1 * X * R2) S10 hS10_contr
  have h21_eq : (R2 * X * R1 * S01).trace.re = (R1 * X * R2 * S10).trace.re := by
    have hconj : (R1 * X * R2 * S10)ᴴ = S01 * (R2 * X * R1) := by
      rw [hS01_eq]
      simp [conjTranspose_mul, hR1_pd.isHermitian.eq, hR2_pd.isHermitian.eq, hX.eq, Matrix.mul_assoc]
    have htr_conj : ((R1 * X * R2 * S10)ᴴ).trace = star ((R1 * X * R2 * S10).trace) :=
      trace_conjTranspose _
    rw [hconj, trace_mul_comm] at htr_conj
    have := congrArg Complex.re htr_conj
    simpa using this
  rw [htr_M, hM_blocks]
  have hhalf_re : (((1 / 2 : ℂ) * ((R1 * X * R1 * S00).trace + (R2 * X * R2 * S11).trace +
      (R1 * X * R2 * S10).trace + (R2 * X * R1 * S01).trace)).re) =
      ((R1 * X * R1 * S00).trace.re + (R2 * X * R2 * S11).trace.re +
        (R1 * X * R2 * S10).trace.re + (R2 * X * R1 * S01).trace.re) / 2 := by
    have h12c : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12c, Complex.re_ofReal_mul]
    simp only [Complex.add_re]
    ring
  rw [hhalf_re, h21_eq]
  linarith

/-- Proposition 9.11(b): with controlled product operator
`R̂ = ⨂_i (|0⟩⟨0| ⊗ R_{1,i} + |1⟩⟨1| ⊗ R_{2,i})` and `GHZ_p = (|0⋯0⟩ + |1⋯1⟩)/√2` (`1 ≤ p`),
`R̂ (|GHZ_p⟩⟨GHZ_p| ⊗ X) R̂` is supported on `span{|0⋯0⟩, |1⋯1⟩} ⊗ H_U` and equals
`V (√Q X √Q) V†` for an isometry `V` (`V† V = 1`). -/
theorem prop_9_11_b_proof (hp : 1 ≤ p)
    (R₁ R₂ : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hR₁ : ∀ i, (R₁ i).PosDef) (hR₂ : ∀ i, (R₂ i).PosDef)
    (X : Matrix (∀ i, α i) (∀ i, α i) ℂ) (_hX : X.IsHermitian) :
    let R1 := kronPi R₁
    let R2 := kronPi R₂
    let Q := (1 / 2 : ℂ) • (R1 * R1 + R2 * R2)
    let Rhat := controlledProductR R₁ R₂
    let G := Rhat * (proj (ghzVec p) ⊗ₖ X) * Rhat
    (∀ x y : (Fin p → Fin 2) × (∀ i, α i),
      G x y ≠ 0 →
        (x.1 = (fun _ => 0) ∨ x.1 = (fun _ => 1)) ∧
        (y.1 = (fun _ => 0) ∨ y.1 = (fun _ => 1))) ∧
    ∃ V : Matrix ((Fin p → Fin 2) × (∀ i, α i)) (∀ i, α i) ℂ,
      Vᴴ * V = 1 ∧ G = V * (psdSqrt Q * X * psdSqrt Q) * Vᴴ := by
  intro R1 R2 Q Rhat G
  let b0 : Fin p → Fin 2 := fun _ => 0
  let b1 : Fin p → Fin 2 := fun _ => 1
  have hb01 : b0 ≠ b1 := by
    intro h
    have h0 := congrFun h ⟨0, hp⟩
    exact absurd h0 (by decide)
  have hR1_pd : R1.PosDef := kronPi_posDef_b5 R₁ hR₁
  have hR2_pd : R2.PosDef := kronPi_posDef_b5 R₂ hR₂
  have hQ_pd : Q.PosDef := posDef_Q_b5 R₁ R₂ hR₁ hR₂
  set sQ := psdSqrt Q with hsQ_def
  have hsQ_cfc : sQ = CFC.sqrt Q := p1_sqrt hQ_pd.posSemidef
  have hsQ_herm : sQ.IsHermitian := by
    rw [hsQ_cfc]; exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have hsQ_sq : sQ * sQ = Q := by
    rw [hsQ_cfc]; exact CFC.sqrt_mul_sqrt_self Q hQ_pd.posSemidef.nonneg
  have hsQ_unit : IsUnit sQ := by
    rw [hsQ_cfc]; exact (CFC.isUnit_sqrt_iff Q hQ_pd.posSemidef.nonneg).mpr hQ_pd.isUnit
  have hsQ_det : IsUnit sQ.det := (Matrix.isUnit_iff_isUnit_det sQ).mp hsQ_unit
  have hsQ_mul_inv : sQ * sQ⁻¹ = 1 := Matrix.mul_nonsing_inv sQ hsQ_det
  have hsQ_inv_mul : sQ⁻¹ * sQ = 1 := Matrix.nonsing_inv_mul sQ hsQ_det
  have hsQ_inv_herm : (sQ⁻¹)ᴴ = sQ⁻¹ := hsQ_herm.inv.eq
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_sq : star c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [h2]; norm_num
  let A : Matrix ((Fin p → Fin 2) × (∀ i, α i)) (∀ i, α i) ℂ :=
    Matrix.of fun x v =>
      if x.1 = b0 then c * R1 x.2 v
      else if x.1 = b1 then c * R2 x.2 v
      else 0
  have hG_eq : G = A * X * Aᴴ := by
    ext x y
    rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
    have hcollapse : G (bx, ux) (by_, uy) =
        ∑ w2 : ∀ i, α i, ∑ w1 : ∀ i, α i,
          ((∏ i : Fin p, if bx i = 0 then R₁ i (ux i) (w1 i) else R₂ i (ux i) (w1 i)) *
            ((if bx = b0 ∨ bx = b1 then c else 0) * star (if by_ = b0 ∨ by_ = b1 then c else 0) * X w1 w2)) *
          (∏ i : Fin p, if by_ i = 0 then R₁ i (w2 i) (uy i) else R₂ i (w2 i) (uy i)) := by
      simp only [G, Matrix.mul_apply, Rhat, controlledProductR, kroneckerMap_apply, proj,
        vecMulVec_apply, Pi.star_apply, ghzVec]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single by_]
      · refine Finset.sum_congr rfl fun w2 _ => ?_
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single bx]
        · simp only [↓reduceIte, Finset.sum_mul]; rfl
        · intro b _ hb
          have hne : bx ≠ b := Ne.symm hb
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    have hR1_e : ∀ u v, (∏ i : Fin p, if b0 i = 0 then R₁ i (u i) (v i) else R₂ i (u i) (v i)) = R1 u v := by
      intro u v; simp [b0, R1, kronPi]
    have hR2_e : ∀ u v, (∏ i : Fin p, if b1 i = 0 then R₁ i (u i) (v i) else R₂ i (u i) (v i)) = R2 u v := by
      intro u v; simp [b1, R2, kronPi]
    have hR1_h : ∀ u v, R1 u v = star (R1 v u) := fun u v => by
      simpa [conjTranspose_apply] using (congrFun (congrFun hR1_pd.isHermitian.eq u) v).symm
    have hR2_h : ∀ u v, R2 u v = star (R2 v u) := fun u v => by
      simpa [conjTranspose_apply] using (congrFun (congrFun hR2_pd.isHermitian.eq u) v).symm
    have hRHS : (A * X * Aᴴ) (bx, ux) (by_, uy) =
        ∑ w2 : ∀ i, α i, ∑ w1 : ∀ i, α i,
          A (bx, ux) w1 * X w1 w2 * star (A (by_, uy) w2) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [hRHS]
    by_cases hx0 : bx = b0
    · subst hx0
      by_cases hy0 : by_ = b0
      · subst hy0
        refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
        simp only [hR1_e, A, Matrix.of_apply, ↓reduceIte, true_or, star_mul']
        rw [hR1_h w2 uy]; ring
      · by_cases hy1 : by_ = b1
        · subst hy1
          refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
          simp only [hR1_e, hR2_e, A, Matrix.of_apply, ↓reduceIte, true_or, or_true, hb01.symm, star_mul']
          rw [hR2_h w2 uy]; ring
        · refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
          simp [A, hy0, hy1]
    · by_cases hx1 : bx = b1
      · subst hx1
        by_cases hy0 : by_ = b0
        · subst hy0
          refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
          simp only [hR1_e, hR2_e, A, Matrix.of_apply, ↓reduceIte, true_or, or_true, hb01.symm, star_mul']
          rw [hR1_h w2 uy]; ring
        · by_cases hy1 : by_ = b1
          · subst hy1
            refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
            simp only [hR2_e, A, Matrix.of_apply, ↓reduceIte, or_true, hb01.symm, star_mul']
            rw [hR2_h w2 uy]; ring
          · refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
            simp [A, hy0, hy1]
      · refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w1 _ => ?_
        simp [A, hx0, hx1]
  have hA_sq : Aᴴ * A = Q := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsplit : ∑ b : Fin p → Fin 2, ∑ w : ∀ i, α i, Aᴴ u (b, w) * A (b, w) v =
        (∑ w : ∀ i, α i, Aᴴ u (b0, w) * A (b0, w) v) +
        (∑ w : ∀ i, α i, Aᴴ u (b1, w) * A (b1, w) v) := by
      have hsub : ∀ b : Fin p → Fin 2, b ≠ b0 → b ≠ b1 →
          (∑ w : ∀ i, α i, Aᴴ u (b, w) * A (b, w) v) = 0 := by
        intro b h0 h1; apply Finset.sum_eq_zero; intro w _; simp [A, conjTranspose_apply, h0, h1]
      rw [← Finset.sum_subset (Finset.subset_univ ({b0, b1} : Finset (Fin p → Fin 2)))]
      · rw [Finset.sum_pair hb01]
      · intro b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        exact hsub b hb.1 hb.2
    rw [hsplit]
    have h1 : ∑ w : ∀ i, α i, Aᴴ u (b0, w) * A (b0, w) v = (1 / 2 : ℂ) * (R1 * R1) u v := by
      have hterm : ∀ w : ∀ i, α i,
          Aᴴ u (b0, w) * A (b0, w) v = (star c * c) * (R1ᴴ u w * R1 w v) := by
        intro w
        simp only [A, conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_mul']
        ring
      simp_rw [hterm, ← Finset.mul_sum, hc_sq, hR1_pd.isHermitian.eq, Matrix.mul_apply]
    have h2 : ∑ w : ∀ i, α i, Aᴴ u (b1, w) * A (b1, w) v = (1 / 2 : ℂ) * (R2 * R2) u v := by
      have hterm : ∀ w : ∀ i, α i,
          Aᴴ u (b1, w) * A (b1, w) v = (star c * c) * (R2ᴴ u w * R2 w v) := by
        intro w
        simp only [A, conjTranspose_apply, Matrix.of_apply, hb01.symm, ↓reduceIte, star_mul']
        ring
      simp_rw [hterm, ← Finset.mul_sum, hc_sq, hR2_pd.isHermitian.eq, Matrix.mul_apply]
    rw [h1, h2]
    simp [Q, mul_add]
  refine ⟨?_, ?_⟩
  · intro x y hne
    rw [hG_eq] at hne
    constructor
    · by_contra hx
      push Not at hx
      apply hne
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro w2 _
      have : (∑ w1 : ∀ i, α i, A x w1 * X w1 w2) = 0 := by
        apply Finset.sum_eq_zero; intro w1 _
        simp [A, b0, b1, hx.1, hx.2]
      rw [this, zero_mul]
    · by_contra hy
      push Not at hy
      apply hne
      simp only [Matrix.mul_apply, conjTranspose_apply]
      apply Finset.sum_eq_zero; intro w2 _
      simp [A, b0, b1, hy.1, hy.2]
  · refine ⟨A * sQ⁻¹, ?_, ?_⟩
    · calc (A * sQ⁻¹)ᴴ * (A * sQ⁻¹)
          = (sQ⁻¹)ᴴ * (Aᴴ * A) * sQ⁻¹ := by simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = sQ⁻¹ * Q * sQ⁻¹ := by rw [hsQ_inv_herm, hA_sq]
        _ = sQ⁻¹ * (sQ * sQ) * sQ⁻¹ := by rw [hsQ_sq]
        _ = (sQ⁻¹ * sQ) * (sQ * sQ⁻¹) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hsQ_inv_mul, hsQ_mul_inv, Matrix.mul_one]
    · calc G = A * X * Aᴴ := hG_eq
        _ = A * (sQ⁻¹ * sQ) * X * (sQ * (sQ⁻¹)ᴴ) * Aᴴ := by
            rw [hsQ_inv_mul, hsQ_inv_herm, hsQ_mul_inv, Matrix.mul_one, Matrix.mul_one]
        _ = (A * sQ⁻¹) * (sQ * X * sQ) * (A * sQ⁻¹)ᴴ := by
            simp [conjTranspose_mul, Matrix.mul_assoc]

end BarrierB5

end ThermalTriviality
