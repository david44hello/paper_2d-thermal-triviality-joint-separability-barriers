-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8D3Helpers

/-!
# Section 8.5 Localized Thermal Mirrors & Pairwise Conjugation Bounds

Constructs component-independent localized thermal mirrors `D_loc i r` supported on `geom.Uplus i`
for all arms `i : Fin p` and commuting generators `r : Fin k`, proving:
1. Hermiticity and `SupportedOn (geom.Uplus i) (D_loc i r)`.
2. Component-uniform moment bound `‖e^{s A_{ir}} Ψ_θ e^{-s D_{ir}}‖₂ ≤ exp(C σ g |s| + C_σ g s² + C_σ e^{-g} |s|)`
   for every `θ : Fin k → ℝ` with `‖θ‖_∞ ≤ M_param`.
3. Pairwise mirror conjugation bound `‖Herm(i e^{τ D_{ir}} D_{ir'} e^{-τ D_{ir}})‖ ≤ C_σ g |τ|`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section D3Mirrors

open scoped Matrix.Norms.L2Operator

private lemma d3_exp_conj_diff_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z X : Matrix n n ℂ) (z_sc : ℂ) {K : ℝ} (τ : ℝ)
    (hbd : ∀ s : ℝ, |s| ≤ |τ| →
      opNorm ((Z - z_sc • (1 : Matrix n n ℂ)) *
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
        (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) *
          (Z - z_sc • (1 : Matrix n n ℂ))) ≤ K) :
    opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-τ : ℝ) : ℂ) • Z) - X) ≤
      K * |τ| := by
  have hmvt := opNorm_sub_zero_le_of_hasDerivAt τ (hasDerivAt_exp_conj Z X) fun s hs => by
    have hcomm_sc :
        Z * (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) * Z =
        (Z - z_sc • 1) *
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) *
            (Z - z_sc • 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hcomm_sc]
    exact hbd s hs
  have h0 : NormedSpace.exp (((0 : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-0 : ℝ) : ℂ) • Z) = X := by
    simp
  rwa [h0] at hmvt

private lemma d3_telescope_step
    {D d p R_H maxDeg R_A m_max L_max : ℕ} {J_H J_A : ℝ}
    {Λ : Finset (Site D)} {H : LocalHamiltonian (d := d) Λ}
    (hH : H.total.IsHermitian) (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {J_s : Type} [Fintype J_s] (c_s : J_s → Site D) (w_s : J_s → ℝ)
    (hw_s_nn : ∀ j, 0 ≤ w_s j)
    (hc_s_mult : ∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ max 1 (p * L_max))
    {v σ : ℝ} (hw_s_sumV : ∑ j : J_s, (w_s j) ^ 2 ≤ v)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hrange : H.range ≤ R_H) (hstr : H.strength ≤ J_H) (hdeg : H.maxDegree ≤ maxDeg)
    (hL_le : L_max ≤ p * L_max) (hJA_le : J_A ≤ max J_A 1)
    {prof1 prof2 prof3 prof_erf_comm prof4 : ℝ → ℝ}
    (hprof0_pos : ∀ lam, 0 < lam → 0 < fieldProfile D d R_A lam)
    (hprof1_pos : ∀ lam, 0 < lam → 0 < prof1 lam)
    (hprof4_pos : ∀ lam, 0 < lam → 0 < prof4 lam)
    (hconj1_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights (fieldProfile D d R_A) X →
          HasAllShellWeights centers weights prof1 (M * X * M⁻¹))
    (herf1_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
      (∀ j, 0 ≤ weights j) → ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        HasAllShellWeights centers weights prof1 X →
          HasAllShellWeights centers weights prof2 (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ X))
    (hconj3_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights prof2 X →
          HasAllShellWeights centers weights prof3 (M * X * M⁻¹))
    (herf_comm_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
      (∀ j, 0 ≤ weights j) → ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        HasAllShellWeights centers weights
          (fun lam => 2 * fieldProfile D d R_A (lam + 2) * prof1 (2 * lam + 3) /
            (1 - Real.exp (-1)) ^ 2) X →
          HasAllShellWeights centers weights prof_erf_comm (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ X))
    (hconj4_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights prof_erf_comm X →
          HasAllShellWeights centers weights prof4 (M * X * M⁻¹))
    {C_max13 C_81_left : ℝ}
    (hC81_pos : 0 < C_81_left)
    (hprof1_le : prof1 1 ≤ C_max13) (hprof3_le : prof3 1 ≤ C_max13)
    (heq81_gen : ∀ {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
      (c₁ : J₁ → Site D) (b : J₁ → ℝ) (c₂ : J₂ → Site D) (c : J₂ → ℝ)
      (X Y : Matrix (Config Λ d) (Config Λ d) ℂ),
      (∀ j, 0 ≤ b j) → (∀ k, 0 ≤ c k) →
      (∀ x, (Finset.univ.filter fun j => c₁ j = x).card ≤ max 1 (p * L_max)) →
      (∀ x, (Finset.univ.filter fun k => c₂ k = x).card ≤ max 1 (p * L_max)) →
      HasShellWeights c₁ b C_max13 1 X → HasShellWeights c₂ c C_max13 1 Y →
      opNorm (X * Y - Y * X) ≤
        C_81_left * Real.sqrt (∑ j, (b j) ^ 2) * Real.sqrt (∑ k, (c k) ^ 2))
    (A_ns : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hA_star_sh : HasAllShellWeights c_s w_s (fieldProfile D d R_A) A_ns)
    {k_r : ℕ} (hkr_max : k_r < m_max)
    (Pr : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hPr_adm : IsAdmissibleLineEvol geom k_r (p * L_max) (fieldProfile D d R_A) (max J_A 1) Pr)
    (G_gen : ComplexCanonicalField (Λ := Λ) B)
    (hG_gen : IsBoundedArmGen geom R_A L_max J_A G_gen) :
    let P_next := Pr * NormedSpace.exp G_gen.toMatrix
    let C_schur := (((max 1 (p * L_max) : ℕ) : ℝ) + 1) *
      ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
    opNorm ((P_next * erfAdH hH σ (P_next⁻¹ * A_ns * P_next) * P_next⁻¹) -
        (Pr * erfAdH hH σ (Pr⁻¹ * A_ns * Pr) * Pr⁻¹)) ≤
      (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
        Real.sqrt G_gen.normW * Real.sqrt v := by
  have _ : True ∧ True ∧ True ∧ True ∧ True :=
    ⟨by have := hrange; trivial, by have := hstr; trivial, by have := hdeg; trivial,
     by have := hσ1; trivial, by have := hC81_pos; trivial⟩
  intro P_next C_schur
  let prof0 := fieldProfile D d R_A
  let L_cap := p * L_max
  let M_mult := max 1 L_cap
  let J_cap := max J_A 1
  let Br := G_gen.toMatrix
  let Br_ns := Br - G_gen.scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
  have hPr_unit : IsUnit Pr :=
    (hPr_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).1
  have hPr_det : IsUnit Pr.det := (Matrix.isUnit_iff_isUnit_det Pr).mp hPr_unit
  have hPr_mul_inv : Pr * Pr⁻¹ = 1 := Matrix.mul_nonsing_inv Pr hPr_det
  let Q_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Pr * NormedSpace.exp (((τ : ℝ) : ℂ) • Br)
  let Qinv_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    NormedSpace.exp (((-τ : ℝ) : ℂ) • Br) * Pr⁻¹
  have hQ_mul_inv : ∀ τ : ℝ, Q_fn τ * Qinv_fn τ = 1 := by
    intro τ
    dsimp only [Q_fn, Qinv_fn]
    have hc : Commute (((τ : ℝ) : ℂ) • Br) (((-τ : ℝ) : ℂ) • Br) :=
      (Commute.refl Br).smul_left _ |>.smul_right _
    calc (Pr * NormedSpace.exp (((τ : ℝ) : ℂ) • Br)) *
          (NormedSpace.exp (((-τ : ℝ) : ℂ) • Br) * Pr⁻¹)
        = Pr * (NormedSpace.exp (((τ : ℝ) : ℂ) • Br) *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • Br)) * Pr⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Pr * 1 * Pr⁻¹ := by
          rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
          have : ((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) = 0 := by push_cast; ring
          rw [this, zero_smul, NormedSpace.exp_zero]
      _ = 1 := by rw [Matrix.mul_one, hPr_mul_inv]
  have hQ_inv_eq : ∀ τ : ℝ, (Q_fn τ)⁻¹ = Qinv_fn τ :=
    fun τ => Matrix.inv_eq_right_inv (hQ_mul_inv τ)
  have hQinv_mul : ∀ τ : ℝ, Qinv_fn τ * Q_fn τ = 1 := by
    intro τ
    have hunit : IsUnit (Q_fn τ) := hPr_unit.mul (Matrix.isUnit_exp _)
    rw [← hQ_inv_eq τ]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  let Y_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Qinv_fn τ * A_ns * Q_fn τ
  let φ_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ
  have hφ0 : φ_fn 0 = Pr * erfAdH hH σ (Pr⁻¹ * A_ns * Pr) * Pr⁻¹ := by
    have hQ0 : Q_fn 0 = Pr := by dsimp only [Q_fn]; simp
    have hQi0 : Qinv_fn 0 = Pr⁻¹ := by rw [← hQ_inv_eq 0, hQ0]
    dsimp only [φ_fn, Y_fn]; rw [hQ0, hQi0]
  have hφ1 : φ_fn 1 = P_next * erfAdH hH σ (P_next⁻¹ * A_ns * P_next) * P_next⁻¹ := by
    have hQ1 : Q_fn 1 = P_next := by dsimp only [Q_fn, P_next, Br]; simp
    have hQi1 : Qinv_fn 1 = P_next⁻¹ := by rw [← hQ_inv_eq 1, hQ1]
    dsimp only [φ_fn, Y_fn]; rw [hQ1, hQi1]
  let E_clm : Matrix (Config Λ d) (Config Λ d) ℂ →L[ℝ]
      Matrix (Config Λ d) (Config Λ d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := erfAdH hH σ
        map_add' := fun M₁ M₂ => by unfold erfAdH; exact spectralMult_add _ _ M₁ M₂
        map_smul' := fun c M => by
          unfold erfAdH; simp only [RingHom.id_apply]
          exact spectralMult_smul _ _ ((c : ℝ) : ℂ) M }
  let φ_deriv : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    ((Q_fn τ * Br_ns * Qinv_fn τ) * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
      (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * (Q_fn τ * Br_ns * Qinv_fn τ)) -
    Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ_fn (φ_deriv τ) τ := by
    intro τ
    have heqQ : Q_fn = fun s : ℝ => Pr * NormedSpace.exp (s • Br) := by
      funext s; dsimp only [Q_fn]; simp
    have heqQi : Qinv_fn = fun s : ℝ => NormedSpace.exp (s • (-Br)) * Pr⁻¹ := by
      funext s; dsimp only [Qinv_fn]; congr 2; ext i j; simp
    have hdQ : HasDerivAt Q_fn (Q_fn τ * Br) τ := by
      have h0 : HasDerivAt (fun s : ℝ => Pr * NormedSpace.exp (s • Br))
          (Pr * (NormedSpace.exp (τ • Br) * Br)) τ :=
        (hasDerivAt_exp_smul_const Br τ).const_mul Pr
      rw [← heqQ] at h0
      refine h0.congr_deriv ?_
      dsimp only [Q_fn]; simp [Matrix.mul_assoc]
    have hdQi : HasDerivAt Qinv_fn ((-Br) * Qinv_fn τ) τ := by
      have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-Br)) * Pr⁻¹)
          (((-Br) * NormedSpace.exp (τ • (-Br))) * Pr⁻¹) τ :=
        (hasDerivAt_exp_smul_const' (-Br) τ).mul_const Pr⁻¹
      rw [← heqQi] at h0
      refine h0.congr_deriv ?_
      have hτ_eq : τ • (-Br) = ((-τ : ℝ) : ℂ) • Br := by ext i j; simp
      rw [hτ_eq]; dsimp only [Qinv_fn]; simp [Matrix.mul_assoc]
    have hdY : HasDerivAt Y_fn (-(Br_ns * Y_fn τ - Y_fn τ * Br_ns)) τ := by
      have hd1 := (hdQi.mul_const A_ns).fun_mul hdQ
      refine hd1.congr_deriv ?_
      dsimp only [Y_fn, Br_ns]
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hdE : HasDerivAt (fun s : ℝ => erfAdH hH σ (Y_fn s))
        (-erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) τ := by
      have h0 := E_clm.hasFDerivAt.comp_hasDerivAt τ hdY
      refine h0.congr_deriv ?_
      change erfAdH hH σ (-(Br_ns * Y_fn τ - Y_fn τ * Br_ns)) = _
      unfold erfAdH
      rw [← neg_one_smul ℂ (Br_ns * Y_fn τ - Y_fn τ * Br_ns), spectralMult_smul,
        neg_one_smul]
    refine ((hdQ.fun_mul hdE).fun_mul hdQi).congr_deriv ?_
    dsimp only [φ_deriv, Br_ns]
    have hQiQ : ∀ X : Matrix (Config Λ d) (Config Λ d) ℂ,
        Qinv_fn τ * (Q_fn τ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hQinv_mul τ, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hQiQ, hQ_mul_inv τ]
    abel
  have hφ_deriv_bd : ∀ τ : ℝ, |τ| ≤ |1| →
      opNorm (φ_deriv τ) ≤
        (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
          Real.sqrt G_gen.normW * Real.sqrt v := by
    intro τ hτ
    rw [abs_one] at hτ
    rcases hG_gen with ⟨hr_supp, hr_range, hr_coeff, hr_lev⟩
    have hr_K : ∀ j, ∃ i : Fin p, G_gen.center j ∈ geom.K i := by
      intro j; rcases hr_supp j with ⟨i, hi⟩; exact ⟨i, hi (G_gen.center_mem j)⟩
    have hr_w_bd : ∀ j, 0 ≤ ‖G_gen.coeff j‖ ∧ ‖G_gen.coeff j‖ ≤ J_cap :=
      fun j => ⟨norm_nonneg _, (G_gen.coeff_bound j).trans (hr_coeff.trans hJA_le)⟩
    have hr_lev' : ∀ x rad,
        (Finset.univ.filter fun j => siteDist x (G_gen.center j) = rad).card ≤ L_cap :=
      fun x rad => (hr_lev x rad).trans hL_le
    have hr_mult : ∀ x : Site D,
        (Finset.univ.filter fun j => G_gen.center j = x).card ≤ M_mult :=
      fun x => (mult_le_of_level_bound hr_lev' x).trans (le_max_right 1 L_cap)
    have hBr_sh : HasAllShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖) prof0 Br_ns :=
      complexCanonicalField_allShells G_gen hr_range
    have hexpBr_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
        (NormedSpace.exp (((τ : ℝ) : ℂ) • Br)) :=
      IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
        G_gen.scalar G_gen.center (fun j => ‖G_gen.coeff j‖)
        hr_K hr_lev' hr_w_bd hBr_sh hτ
    have hQ_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap (Q_fn τ) :=
      (hPr_adm.mul hexpBr_adm).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
    have hQinv_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap (Qinv_fn τ) := by
      rw [← hQ_inv_eq τ]
      exact (hQ_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).2
    have hQBr_sh : HasAllShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖)
        prof1 (Q_fn τ * Br_ns * Qinv_fn τ) := by
      rw [← hQ_inv_eq τ]
      exact hconj1_gen G_gen.center (fun j => ‖G_gen.coeff j‖) Br_ns (Q_fn τ) hQ_adm hBr_sh
    have hY_sh : HasAllShellWeights c_s w_s prof1 (Y_fn τ) := by
      have hYeq : Y_fn τ = Qinv_fn τ * A_ns * (Qinv_fn τ)⁻¹ := by
        have hinv2 : (Qinv_fn τ)⁻¹ = Q_fn τ := Matrix.inv_eq_right_inv (hQinv_mul τ)
        rw [hinv2]
      rw [hYeq]
      exact hconj1_gen c_s w_s A_ns (Qinv_fn τ) hQinv_adm hA_star_sh
    have hQE_inv_sh : HasAllShellWeights c_s w_s prof3
        (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ (Y_fn τ)) * Qinv_fn τ) := by
      have hE_sh := herf1_gen c_s w_s hw_s_nn (Y_fn τ) hY_sh
      rw [← hQ_inv_eq τ]
      exact hconj3_gen c_s w_s _ (Q_fn τ) hQ_adm hE_sh
    have hterm1_bd : opNorm
        ((Q_fn τ * Br_ns * Qinv_fn τ) * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
          (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * (Q_fn τ * Br_ns * Qinv_fn τ)) ≤
        C_81_left * σ * Real.sqrt G_gen.normW * Real.sqrt v := by
      let U1 := Q_fn τ * Br_ns * Qinv_fn τ
      let U2 := Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ (Y_fn τ)) * Qinv_fn τ
      have hscale : (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) = ((σ : ℝ) : ℂ) • U2 := by
        dsimp only [U2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul]
      have hcomm_scale : U1 * (((σ : ℝ) : ℂ) • U2) - (((σ : ℝ) : ℂ) • U2) * U1 =
          ((σ : ℝ) : ℂ) • (U1 * U2 - U2 * U1) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      change opNorm (U1 * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
        (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * U1) ≤ _
      rw [hscale, hcomm_scale]
      have hU1_sh : HasShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖) C_max13 1 U1 :=
        (hQBr_sh 1 zero_lt_one).mono_const (fun _ => norm_nonneg _) hprof1_le
      have hU2_sh : HasShellWeights c_s w_s C_max13 1 U2 :=
        (hQE_inv_sh 1 zero_lt_one).mono_const hw_s_nn hprof3_le
      have h81 := heq81_gen G_gen.center (fun j => ‖G_gen.coeff j‖) c_s w_s
        U1 U2 (fun _ => norm_nonneg _) hw_s_nn hr_mult hc_s_mult hU1_sh hU2_sh
      unfold opNorm at h81 ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
        Real.sqrt_le_sqrt hw_s_sumV
      calc σ * ‖U1 * U2 - U2 * U1‖
          ≤ σ * (C_81_left * Real.sqrt G_gen.normW *
              Real.sqrt (∑ k : J_s, (w_s k) ^ 2)) :=
            mul_le_mul_of_nonneg_left h81 hσ0.le
        _ ≤ σ * (C_81_left * Real.sqrt G_gen.normW * Real.sqrt v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqV (by positivity)) hσ0.le
        _ = C_81_left * σ * Real.sqrt G_gen.normW * Real.sqrt v := by ring
    have hterm2_bd : opNorm
        (Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ) ≤
        (prof4 1 / (1 - Real.exp (-1))) * C_schur * σ *
          Real.sqrt G_gen.normW * Real.sqrt v := by
      let w_eff : Fin G_gen.numStrings → ℝ := fun j =>
        ‖G_gen.coeff j‖ *
          ∑ k : J_s, w_s k * Real.exp (-((siteDist (G_gen.center j) (c_s k) : ℝ) / 2))
      have hw_eff_nn : ∀ j, 0 ≤ w_eff j := fun j =>
        mul_nonneg (norm_nonneg _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (hw_s_nn k) (Real.exp_nonneg _))
      have hcomm_sh := HasAllShellWeights.comm_left (fun _ => norm_nonneg _) hw_s_nn
        (fun μ hμ => (hprof0_pos μ hμ).le) (fun μ hμ => (hprof1_pos μ hμ).le)
        hBr_sh hY_sh
      have herf_c_sh := herf_comm_gen G_gen.center w_eff hw_eff_nn
        (Br_ns * Y_fn τ - Y_fn τ * Br_ns) hcomm_sh
      have hQ_c_sh : HasAllShellWeights G_gen.center w_eff prof4
          (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
            erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ) := by
        rw [← hQ_inv_eq τ]
        exact hconj4_gen G_gen.center w_eff _ (Q_fn τ) hQ_adm herf_c_sh
      have hnorm_inv := (hQ_c_sh 1 zero_lt_one).opNorm_le_sum_weights hw_eff_nn
        (hprof4_pos 1 zero_lt_one).le zero_lt_one
      have hschur := schur_siteDist_bound (by norm_num : (0 : ℝ) < 1 / 2)
        G_gen.center (fun j => ‖G_gen.coeff j‖) c_s w_s
        (fun _ => norm_nonneg _) hw_s_nn hr_mult hc_s_mult
      have hsqrtM : Real.sqrt (((M_mult : ℝ) + 1) * ((M_mult : ℝ) + 1)) = (M_mult : ℝ) + 1 :=
        Real.sqrt_mul_self (by positivity)
      rw [hsqrtM] at hschur
      have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hw_eff_sum : ∑ j : Fin G_gen.numStrings, w_eff j ≤
          C_schur * Real.sqrt G_gen.normW * Real.sqrt v := by
        have hrew_sum : ∑ j : Fin G_gen.numStrings, w_eff j =
            ∑ j : Fin G_gen.numStrings, ∑ k : J_s,
              ‖G_gen.coeff j‖ * w_s k *
                Real.exp (-((1 / 2 : ℝ) * (siteDist (G_gen.center j) (c_s k) : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w_eff]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : -((siteDist (G_gen.center j) (c_s k) : ℝ) / 2) =
              -((1 / 2 : ℝ) * (siteDist (G_gen.center j) (c_s k) : ℝ)) := by ring
          rw [this]; ring
        rw [hrew_sum]
        refine hschur.trans ?_
        have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
          Real.sqrt_le_sqrt hw_s_sumV
        exact mul_le_mul_of_nonneg_left hsqV (by positivity)
      have hscale : Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ =
          ((σ : ℝ) : ℂ) • (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
            erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul]
      rw [hscale]
      unfold opNorm at hnorm_inv ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hp4_nn : 0 ≤ prof4 1 / (1 - Real.exp (-1)) := by
        have := hprof4_pos 1 zero_lt_one; positivity
      calc σ * ‖Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
              erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ‖
          ≤ σ * ((prof4 1 / (1 - Real.exp (-1))) *
              ∑ j : Fin G_gen.numStrings, w_eff j) :=
            mul_le_mul_of_nonneg_left hnorm_inv hσ0.le
        _ ≤ σ * ((prof4 1 / (1 - Real.exp (-1))) *
              (C_schur * Real.sqrt G_gen.normW * Real.sqrt v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_eff_sum hp4_nn) hσ0.le
        _ = (prof4 1 / (1 - Real.exp (-1))) * C_schur * σ *
              Real.sqrt G_gen.normW * Real.sqrt v := by ring
    unfold opNorm at hterm1_bd hterm2_bd ⊢
    refine (norm_sub_le _ _).trans ((add_le_add hterm1_bd hterm2_bd).trans (le_of_eq ?_))
    ring
  have hmvt := opNorm_sub_zero_le_of_hasDerivAt 1 hφ_deriv hφ_deriv_bd
  rw [abs_one, mul_one, hφ1, hφ0] at hmvt
  exact hmvt

private lemma d3_Dloc_tail
    {D d p m_max L_max : ℕ} {c_star C_geom J_A : ℝ}
    (hd0 : 0 < d) (hp : 1 ≤ p) (hcstar : 0 < c_star) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (hgeom : geom.IsAdmissibleGeom c_star C_geom)
    (i : Fin p) {J_s : Type} [Fintype J_s]
    (a_star : ℝ) (c_s : J_s → Site D) (w_s : J_s → ℝ)
    (hc_s_K : ∀ j, ∃ k : Fin p, c_s j ∈ geom.K k)
    (hc_s_lev : ∀ (x : Site D) (rad : ℕ),
      (Finset.univ.filter fun j : J_s => siteDist x (c_s j) = rad).card ≤ p * L_max)
    (hw_s_bd : ∀ j, 0 ≤ w_s j ∧ w_s j ≤ max J_A 1)
    (hc_s_Ki : ∀ j, c_s j ∈ geom.K i)
    (hc_s_mult_L : ∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ L_max)
    (hw_s_JA : ∀ j, w_s j ≤ J_A + 1)
    {prof_B : ℝ → ℝ} (hprof_B_pos : ∀ lam, 0 < lam → 0 < prof_B lam)
    {C_ball_D : ℝ} (hCballD_pos : 0 < C_ball_D)
    (hball_gen : ∀ M : Matrix (Config Λ d) (Config Λ d) ℂ,
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) prof_B (max J_A 1) M →
        SatisfiesBallConj C_ball_D M)
    (D_star : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hD_star_sh : HasAllShellWeights c_s w_s prof_B (D_star - ((a_star : ℝ) : ℂ) • 1))
    (τ : ℝ) (hτ : |τ| ≤ 1) :
    let D_loc := condExp (geom.Uplus i) D_star
    let lam_cut := C_ball_D + 8 * (c_star + 2 * C_geom + 1) + 1
    let C_tail := 18 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) * ((L_max : ℝ) + 1) /
      (1 - Real.exp (-1))
    opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) * (D_star - D_loc) *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) ≤ C_tail * Real.exp (-geom.g) := by
  have _ : True ∧ True := ⟨by have := hJA; trivial, by have := hCballD_pos; trivial⟩
  intro D_loc lam_cut C_tail
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlam_cut_pos : 0 < lam_cut := by dsimp only [lam_cut]; positivity
  have hD_loc_ns : D_loc - ((a_star : ℝ) : ℂ) • 1 =
      condExp (geom.Uplus i) (D_star - ((a_star : ℝ) : ℂ) • 1) := by
    dsimp only [D_loc]
    rw [condExp_sub, condExp_smul,
      condExp_eq_self_of_supportedOn hd0 (SupportedOn.one (geom.Uplus i))]
  have hD_loc_sh : HasAllShellWeights c_s w_s prof_B (D_loc - ((a_star : ℝ) : ℂ) • 1) := by
    rw [hD_loc_ns]
    exact fun lam hlam => SupportedOn.condExp_hasShellWeights hd0 (geom.Uplus i)
      (hD_star_sh lam hlam)
  have hexpDloc_adm : IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) prof_B (max J_A 1)
      (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)) :=
    (IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof_B_pos lam hlam).le)
      ((a_star : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hD_loc_sh hτ).mono
      (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  have hball_Dloc : SatisfiesBallConj C_ball_D
      (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)) :=
    hball_gen _ hexpDloc_adm
  have hexpDloc_inv : (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc))⁻¹ =
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc) := by
    apply Matrix.inv_eq_right_inv
    have hc : Commute (((τ : ℝ) : ℂ) • D_loc) (((-τ : ℝ) : ℂ) • D_loc) :=
      (Commute.refl _).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
    have : (((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ)) = 0 := by push_cast; ring
    rw [this, zero_smul, NormedSpace.exp_zero]
  rcases hD_star_sh lam_cut hlam_cut_pos with ⟨R_cut, sh_cut, hD_sum_eq, hsh_supp, hsh_bd⟩
  have hdiff_eq : D_star - D_loc =
      ∑ j : J_s, ∑ r : Fin (R_cut + 1),
        (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) := by
    have h1 : D_star - D_loc =
        (D_star - ((a_star : ℝ) : ℂ) • 1) -
          condExp (geom.Uplus i) (D_star - ((a_star : ℝ) : ℂ) • 1) := by
      rw [← hD_loc_ns]; abel
    rw [h1, hD_sum_eq, condExp_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [condExp_sum, ← Finset.sum_sub_distrib]
  let M_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)
  have hconj_sum : M_τ * (D_star - D_loc) * M_τ⁻¹ =
      ∑ j : J_s, ∑ r : Fin (R_cut + 1),
        M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹ := by
    rw [hdiff_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  change opNorm (M_τ * (D_star - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) ≤ _
  rw [← hexpDloc_inv, hconj_sum]
  have hshell_tail : ∀ (j : J_s) (r : Fin (R_cut + 1)),
      opNorm (M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹) ≤
        2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
          Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
          Real.exp (-(1 * (r.val : ℝ))) := by
    intro j r
    by_cases hsub : (Λ.filter fun y => siteDist y (c_s j) ≤ r.val) ⊆ geom.Uplus i
    · have hfix : condExp (geom.Uplus i) (sh_cut j r) = sh_cut j r :=
        condExp_eq_self_of_supportedOn hd0 (SupportedOn.mono hsub (hsh_supp j r))
      rw [hfix, sub_self, Matrix.mul_zero, Matrix.zero_mul]
      change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
      rw [norm_zero]
      have := hprof_B_pos lam_cut hlam_cut_pos
      positivity
    · have hrad_ge : geom.g / 8 ≤ (r.val : ℝ) :=
        admissibleGeom_ball_not_sub_Uplus_rad_ge geom hgeom i (hc_s_Ki j) r.val hsub
      let Δ := sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)
      have hΔ_supp : SupportedOn (Λ.filter fun y => siteDist y (c_s j) ≤ r.val) Δ :=
        (hsh_supp j r).sub ((hsh_supp j r).condExp_of_supportedOn (geom.Uplus i))
      have hΔ_norm : opNorm Δ ≤
          2 * prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ))) := by
        have h1 : opNorm Δ ≤ 2 * opNorm (sh_cut j r) := by
          have hce := opNorm_condExp_le hd0 (geom.Uplus i) (sh_cut j r)
          dsimp only [Δ]; unfold opNorm at hce ⊢
          linarith [norm_sub_le (sh_cut j r) (condExp (geom.Uplus i) (sh_cut j r))]
        have hw_le : w_s j ≤ J_A + 1 := hw_s_JA j
        have h2 := hsh_bd j r
        have hp_nn := (hprof_B_pos lam_cut hlam_cut_pos).le
        calc opNorm Δ ≤ 2 * (prof_B lam_cut * w_s j * Real.exp (-(lam_cut * (r.val : ℝ)))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
          _ ≤ 2 * (prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ)))) := by
              gcongr
          _ = _ := by ring
      have hball_bd := (hball_Dloc.2 (c_s j) r.val Δ hΔ_supp).1
      refine (hball_bd.trans (mul_le_mul_of_nonneg_left hΔ_norm (Real.exp_nonneg _))).trans ?_
      have hexp_cut : Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
          Real.exp (-(lam_cut * (r.val : ℝ))) ≤
          Real.exp C_ball_D * Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
            Real.exp (-(1 * (r.val : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [lam_cut]
        have hpos_coeff : 0 < c_star + 2 * C_geom + 1 := by positivity
        have hmul8 : (c_star + 2 * C_geom + 1) * geom.g ≤
            8 * (c_star + 2 * C_geom + 1) * (r.val : ℝ) := by
          nlinarith
        linarith
      have hp_nn := (hprof_B_pos lam_cut hlam_cut_pos).le
      calc Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
            (2 * prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ))))
          = (2 * prof_B lam_cut * (J_A + 1)) *
              (Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
                Real.exp (-(lam_cut * (r.val : ℝ)))) := by ring
        _ ≤ (2 * prof_B lam_cut * (J_A + 1)) *
              (Real.exp C_ball_D * Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
                Real.exp (-(1 * (r.val : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_cut (by positivity)
        _ = _ := by ring
  have hJs_card : (Fintype.card J_s : ℝ) ≤ ((L_max : ℝ) + 1) * (Λ.card : ℝ) := by
    have hnat : Fintype.card J_s ≤ L_max * Λ.card := by
      have hmaps : ∀ j ∈ (Finset.univ : Finset J_s), c_s j ∈ Λ :=
        fun j _ => geom.U_sub i (geom.K_sub i (hc_s_Ki j))
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_univ] at hfib
      rw [hfib]
      calc ∑ x ∈ Λ, (Finset.univ.filter fun j : J_s => c_s j = x).card
          ≤ ∑ _x ∈ Λ, L_max := Finset.sum_le_sum fun x _ => hc_s_mult_L x
        _ = Λ.card * L_max := by simp
        _ = L_max * Λ.card := Nat.mul_comm _ _
    have hreal : (Fintype.card J_s : ℝ) ≤ (L_max : ℝ) * (Λ.card : ℝ) := by
      exact_mod_cast hnat
    have : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hΛ_card := admissibleGeom_card_le hp hcstar hCgeom geom hgeom
  have hr_geom := sum_fin_exp_neg_le zero_lt_one R_cut
  let K0 := 2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
    Real.exp (-((c_star + 2 * C_geom + 1) * geom.g))
  have hK0_nn : 0 ≤ K0 := by
    have := hprof_B_pos lam_cut hlam_cut_pos
    dsimp only [K0]; positivity
  calc opNorm (∑ j : J_s, ∑ r : Fin (R_cut + 1),
          M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹)
      ≤ ∑ j : J_s, ∑ r : Fin (R_cut + 1),
          opNorm (M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : J_s, ∑ r : Fin (R_cut + 1), K0 * Real.exp (-(1 * (r.val : ℝ))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hshell_tail j r
    _ = (Fintype.card J_s : ℝ) * K0 *
          ∑ r : Fin (R_cut + 1), Real.exp (-(1 * (r.val : ℝ))) := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ((((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g))) * K0) *
          (1 / (1 - Real.exp (-1))) := by
        have h1 : (Fintype.card J_s : ℝ) ≤
            ((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g)) :=
          hJs_card.trans (mul_le_mul_of_nonneg_left hΛ_card (by positivity))
        have hsum_nn : 0 ≤ ∑ r : Fin (R_cut + 1), Real.exp (-(1 * (r.val : ℝ))) :=
          Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hK0_nn) hr_geom hsum_nn
          (by positivity)
    _ = C_tail * Real.exp (-geom.g) := by
        dsimp only [K0, C_tail]
        have hexp_g : Real.exp ((c_star + 2 * C_geom) * geom.g) *
            Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) = Real.exp (-geom.g) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g)) *
                (2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
                  Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)))) *
              (1 / (1 - Real.exp (-1)))
            = (18 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) * ((L_max : ℝ) + 1) /
                (1 - Real.exp (-1))) *
              (Real.exp ((c_star + 2 * C_geom) * geom.g) *
                Real.exp (-((c_star + 2 * C_geom + 1) * geom.g))) := by ring
          _ = _ := by rw [hexp_g]


/-- Product of commuting exponentials `∏ r', exp (c r' • M r') = exp (∑ r', c r' • M r')`. -/
lemma d3_exp_sum_comm {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ {k : ℕ} (M : Fin k → Matrix n n ℂ),
      (∀ r₁ r₂, Commute (M r₁) (M r₂)) →
      NormedSpace.exp (∑ r : Fin k, M r) = (List.ofFn fun r : Fin k => NormedSpace.exp (M r)).prod
  | 0, _, _ => by simp
  | k + 1, M, hcomm => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    have h0_sum : Commute (M 0) (∑ r : Fin k, M r.succ) :=
      Commute.sum_right _ _ _ fun r _ => hcomm 0 r.succ
    rw [Matrix.exp_add_of_commute _ _ h0_sum]
    congr 1
    exact d3_exp_sum_comm (fun r : Fin k => M r.succ) fun r₁ r₂ => hcomm r₁.succ r₂.succ

/-- Disjoint arm fields `(Ar r₁).arm i₁` and `(Ar r₂).arm i₂` commute for `i₁ ≠ i₂`. -/
lemma d3_arm_comm_ne {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A₁ A₂ : ArmCanonicalField geom B R_A L_max J_A)
    {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) :
    Commute (A₁.arm i₁).toMatrix (A₂.arm i₂).toMatrix := by
  have hdisj : Disjoint (geom.K i₁) (geom.K i₂) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp (geom.Uplus_disj hne)
        (geom.U_sub_plus i₁ (geom.K_sub i₁ hx1)) (geom.U_sub_plus i₂ (geom.K_sub i₂ hx2))
  have h1 : SupportedOn (geom.K i₁) (A₁.arm i₁).toMatrix := by
    unfold CanonicalField.toMatrix
    refine SupportedOn.add (s8_supportedOn_smul _ (SupportedOn.one _)) ?_
    refine s8_supportedOn_finset_sum _ _ fun j _ => s8_supportedOn_smul _ ?_
    exact SupportedOn.mono (A₁.arm_supp i₁ j) (supportedOn_tensorString B _)
  have h2 : SupportedOn (geom.K i₂) (A₂.arm i₂).toMatrix := by
    unfold CanonicalField.toMatrix
    refine SupportedOn.add (s8_supportedOn_smul _ (SupportedOn.one _)) ?_
    refine s8_supportedOn_finset_sum _ _ fun j _ => s8_supportedOn_smul _ ?_
    exact SupportedOn.mono (A₂.arm_supp i₂ j) (supportedOn_tensorString B _)
  exact s8_supportedOn_comm_of_disjoint hdisj h1 h2

/-- If per-arm fields `(Ar r₁).arm i` and `(Ar r₂).arm i` commute for every arm `i`, then
`(Ar r).arm i` commutes with `(Ar r').toMatrix` and `(Ar r₁).toMatrix` commutes with `(Ar r₂).toMatrix`. -/
lemma d3_arm_comm_total {D d p k R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
    (hcomm : ∀ i r₁ r₂, Commute ((Ar r₁).arm i).toMatrix ((Ar r₂).arm i).toMatrix) :
    (∀ i r r', Commute ((Ar r).arm i).toMatrix (Ar r').toMatrix) ∧
    (∀ r₁ r₂, Commute (Ar r₁).toMatrix (Ar r₂).toMatrix) := by
  have h1 : ∀ i r r', Commute ((Ar r).arm i).toMatrix (Ar r').toMatrix := by
    intro i r r'
    unfold ArmCanonicalField.toMatrix
    refine Commute.sum_right _ _ _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij; exact hcomm i r r'
    · exact d3_arm_comm_ne (Ar r) (Ar r') hij
  refine ⟨h1, fun r₁ r₂ => ?_⟩
  unfold ArmCanonicalField.toMatrix
  exact Commute.sum_left _ _ _ fun i _ => h1 i r₁ r₂

/-- Rescaled `HasAllShellWeights` when weights are multiplied by `M_scale > 0`. -/
lemma d3_hasAllShellWeights_scale_weights {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {c : J → Site D} {w : J → ℝ} {prof : ℝ → ℝ} {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    {M : ℝ} (hM : 0 < M) (hsh : HasAllShellWeights c w prof X) :
    HasAllShellWeights c (fun j => M * w j) prof (((M : ℝ) : ℂ) • X) := by
  intro lam hlam
  obtain ⟨R, shell, hsum, hsupp, hnorm⟩ := hsh lam hlam
  refine ⟨R, fun j r => ((M : ℝ) : ℂ) • shell j r, ?_, ?_, ?_⟩
  · simp_rw [← Finset.smul_sum, ← hsum]
  · exact fun j r => s8_supportedOn_smul ((M : ℝ) : ℂ) (hsupp j r)
  · intro j r
    rw [s8_opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hM.le]
    have h1 := mul_le_mul_of_nonneg_left (hnorm j r) hM.le
    calc M * opNorm (shell j r)
        ≤ M * (prof lam * w j * Real.exp (-(lam * (r.val : ℝ)))) := h1
      _ = prof lam * (M * w j) * Real.exp (-(lam * (r.val : ℝ))) := by ring

set_option maxHeartbeats 1600000 in
/-- Master Theorem D(3) localized thermal mirror & pairwise conjugation theorem:
uniformly in `(Λ, H, geom, B, Ar, F)`, constructs Hermitian `D_loc i r` supported on `geom.Uplus i`
(independent of the mixture parameter `θ`) satisfying BOTH the component-uniform moment bound for
every `θ` with `‖θ‖_∞ ≤ M_param` AND the pairwise conjugation bound
`‖Herm(i e^{τ D_{ir}} D_{ir'} e^{-τ D_{ir}})‖ ≤ C_σ g |τ|`. -/
theorem s8_d3_mirrors_and_comm (D d p k R_H maxDeg R_A m_max L_max : ℕ)
    (J_H c_star C_geom C₀ M_param J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hcstar : 0 < c_star) (hCgeom : 0 < C_geom)
    (hC₀ : 0 < C₀) (hM : 0 < M_param) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + k + 2) J_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ∃ C_σ : ℝ, 0 < C_σ ∧
          ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
            (geom : ArmGeometry Λ p) (B : SiteBasis d)
            (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
            (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
            H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
            geom.IsAdmissibleGeom c_star C_geom →
            (∀ i r₁ r₂, Commute ((Ar r₁).arm i).toMatrix ((Ar r₂).arm i).toMatrix) →
            (∀ r, (Ar r).normV ≤ C₀ * geom.g) →
            (∀ r, min (Ar r).normU (Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW)) ≤
              C₀ * geom.g) →
            mF ≤ m_max →
            (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
            let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
            let Ω := psdSqrt (gibbsState H.total)
            let ρ₀ := F * gibbsState H.total * Fᴴ
            ∃ D_loc : Fin p → Fin k → Matrix (Config Λ d) (Config Λ d) ℂ,
              (∀ i r, (D_loc i r).IsHermitian) ∧
              (∀ i r, SupportedOn (geom.Uplus i) (D_loc i r)) ∧
              (∀ (θ : Fin k → ℝ), (∀ r, |θ r| ≤ M_param) →
                let A_θ : Matrix (Config Λ d) (Config Λ d) ℂ :=
                  ∑ r : Fin k, ((θ r : ℝ) : ℂ) • (Ar r).toMatrix
                ∀ (i : Fin p) (r : Fin k) (s : ℝ), |s| ≤ 1 →
                  hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) *
                    tiltedPsi ρ₀ A_θ F Ω 1 *
                    NormedSpace.exp (((-s : ℝ) : ℂ) • D_loc i r)) ≤
                    Real.exp (C * σ * geom.g * |s| + C_σ * geom.g * s ^ 2 +
                      C_σ * Real.exp (-geom.g) * |s|)) ∧
              (∀ (i : Fin p) (r r' : Fin k) (τ : ℝ), |τ| ≤ 1 →
                opNorm (hermPart (Complex.I •
                  (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
                    NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)))) ≤
                  C_σ * geom.g * |τ|) := by
  have _ := hD
  have hd0 : 0 < d := by omega
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let L_cap : ℕ := p * L_max
  let M_mult : ℕ := max 1 L_cap
  let M_sc : ℝ := max (M_param / 2) 1
  have hMsc_pos : 0 < M_sc := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMsc_ge1 : 1 ≤ M_sc := le_max_right _ _
  have hMsc_geM : M_param / 2 ≤ M_sc := le_max_left _ _
  let J_cap : ℝ := max (M_sc * J_A) (max J_A 1)
  have hJcap_nn : 0 ≤ J_cap := by positivity
  have hJA_le_Jcap : J_A ≤ J_cap := le_trans (le_max_left J_A 1) (le_max_right _ _)
  have hMJA_le_Jcap : M_sc * J_A ≤ J_cap := le_max_left _ _
  let prof0 : ℝ → ℝ := fieldProfile D d R_A
  have hprof0_pos : ∀ lam, 0 < lam → 0 < prof0 lam := fun _ hlam => fieldProfile_pos hd0 hlam
  -- Step A: σ-independent locality & shell profiles (at m_max + k + 2 factors!)
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof0 hJcap_nn hprof0_pos hprof0_pos
    with ⟨_C_ball0, prof1, _hCb0, hprof1_pos, hconj1⟩
  rcases erfAdH_allShells hd0 hJH hLoc prof0 hprof0_pos with ⟨prof_erf0, hprof_erf0_pos, herf0⟩
  rcases erfAdH_allShells hd0 hJH hLoc prof1 hprof1_pos with ⟨prof2, hprof2_pos, herf1⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof2 hJcap_nn hprof0_pos hprof2_pos
    with ⟨_C_ball2, prof3, _hCb2, hprof3_pos, hconj3⟩
  let prof_comm : ℝ → ℝ := fun lam =>
    2 * prof0 (lam + 2) * prof1 (2 * lam + 3) / (1 - Real.exp (-1)) ^ 2
  have hprof_comm_pos : ∀ lam, 0 < lam → 0 < prof_comm lam := by
    intro lam hlam
    have h1 := hprof0_pos (lam + 2) (by linarith)
    have h2 := hprof1_pos (2 * lam + 3) (by linarith)
    dsimp only [prof_comm]; positivity
  rcases erfAdH_allShells hd0 hJH hLoc prof_comm hprof_comm_pos
    with ⟨prof_erf_comm, hprof_erf_comm_pos, herf_comm⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_erf_comm hJcap_nn hprof0_pos hprof_erf_comm_pos
    with ⟨_C_ball4, prof4, _hCb4, hprof4_pos, hconj4⟩
  let C_max13 : ℝ := max (prof0 1) (max (prof1 1) (prof3 1))
  have hC_max13_pos : 0 < C_max13 :=
    lt_of_lt_of_le (hprof0_pos 1 zero_lt_one) (le_max_left _ _)
  rcases eq_8_1_shell_commutator_proof D d M_mult C_max13 1 hC_max13_pos zero_lt_one
    with ⟨C_81_left, hC81_left_pos, heq81_left⟩
  let C_u : ℝ := (prof3 1 + prof_erf0 1) / (1 - Real.exp (-1))
  let C_schur : ℝ := ((M_mult : ℝ) + 1) *
    ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
  let C_vw : ℝ := (((m_max + k : ℕ) : ℝ) + 1) *
    (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur)
  let C_fl : ℝ := max C_u C_vw
  have hCfl_pos : 0 < C_fl := by
    have : 0 < C_u := by
      have := hprof3_pos 1 zero_lt_one; have := hprof_erf0_pos 1 zero_lt_one
      dsimp only [C_u]; positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  let C_total : ℝ := ((k : ℝ) * M_sc * C_81_left + C_81_left + C_fl + 1) * C₀
  have hC_total_pos : 0 < C_total := by
    dsimp only [C_total]; positivity
  refine ⟨C_total, hC_total_pos, ?_⟩
  -- Step B: For each fixed `σ ∈ (0, 1]`, build `C_σ > 0`!
  intro σ hσ0 hσ1
  rcases expErfcAdH_allShells hd0 hLoc σ hσ0 hσ1 prof1 hprof1_pos
    with ⟨prof_B, hprof_B_pos, herfc_B⟩
  let prof_BD : ℝ → ℝ := fun lam => prof_B lam + prof_B lam
  have hprof_BD_pos : ∀ lam, 0 < lam → 0 < prof_BD lam :=
    fun lam hlam => add_pos (hprof_B_pos lam hlam) (hprof_B_pos lam hlam)
  rcases hLoc.lem_3_2_conj L_cap J_cap prof_B prof_BD hJcap_nn hprof_B_pos hprof_BD_pos
    with ⟨C_ball_D, prof_K2, hCballD_pos, hprof_K2_pos, hconj_D⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof_B prof_B hJcap_nn hprof_B_pos hprof_B_pos
    with ⟨_C_ball_D2, prof_K3, _hCballD2_pos, hprof_K3_pos, hconj_D2⟩
  let C_maxD : ℝ := max (prof_B 1) (max (prof_K2 1) (prof_K3 1))
  have hC_maxD_pos : 0 < C_maxD :=
    lt_of_lt_of_le (hprof_B_pos 1 zero_lt_one) (le_max_left _ _)
  rcases eq_8_1_shell_commutator_proof D d M_mult C_maxD 1 hC_maxD_pos zero_lt_one
    with ⟨C_81_right, hC81_right_pos, heq81_right⟩
  let lam_cut : ℝ := C_ball_D + 8 * (c_star + 2 * C_geom + 1) + 1
  have hlam_cut_pos : 0 < lam_cut := by dsimp only [lam_cut]; positivity
  let C_tail : ℝ :=
    18 * Real.exp C_ball_D * prof_B lam_cut * (J_cap + 1) * ((L_max : ℝ) + 1) /
      (1 - Real.exp (-1))
  let C_σ : ℝ := max (C_81_right * C₀) C_tail + 1
  have hC_σ_pos : 0 < C_σ := by
    have : 0 < C_81_right * C₀ := mul_pos hC81_right_pos hC₀
    have : 0 ≤ max (C_81_right * C₀) C_tail := le_trans this.le (le_max_left _ _)
    dsimp only [C_σ]; linarith
  refine ⟨C_σ, hC_σ_pos, ?_⟩
  -- Step C: Uniform proof for `(Λ, H, geom, B, Ar, mF, Fgens)`!
  intro Λ H geom B Ar mF Fgens hrange hstr hdeg hgeom hArmComm hv_bd hmin_bd hmF hFgens F Ω ρ₀
  have hne_cfg : Nonempty (Config Λ d) := config_nonempty hd0 Λ
  have hH : H.total.IsHermitian := H.total_isHermitian
  have hL_le : L_max ≤ L_cap := by dsimp only [L_cap]; simpa using Nat.mul_le_mul_right L_max hp
  have hF_adm_m : IsAdmissibleLineEvol geom mF L_cap prof0 J_cap F :=
    (isAdmissibleLineEvol_of_boundedArmGens geom Fgens hFgens).mono
      le_rfl hL_le (fun _ _ => le_rfl) hJA_le_Jcap
  have hF_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_cap prof0 J_cap F :=
    hF_adm_m.mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  rcases hF_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le) with ⟨hF_unit, hFinv_adm⟩
  have hF_inv_mul : F⁻¹ * F = 1 :=
    Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).mp hF_unit)
  have hΩ_unit : IsUnit Ω := @isUnit_psdSqrt_gibbsState _ _ _ hne_cfg _ hH
  have hρ₀_eq : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ := by
    dsimp only [ρ₀, Ω]
    rw [@psdSqrt_gibbsState_mul_self _ _ _ hne_cfg _ hH]
  have hAr_comm := d3_arm_comm_total Ar hArmComm
  -- Explicit component-independent localized mirrors `D_loc i r`!
  let G_ir (i : Fin p) (r : Fin k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    F⁻¹ * ((Ar r).arm i).toMatrix * F
  let L_ir (i : Fin p) (r : Fin k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    erfAdH hH σ (G_ir i r)
  let B_ir (i : Fin p) (r : Fin k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    Ω⁻¹ * (G_ir i r - L_ir i r) * Ω
  let D_star_ir (i : Fin p) (r : Fin k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    hermPart (B_ir i r)
  let D_loc (i : Fin p) (r : Fin k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    condExp (geom.Uplus i) (D_star_ir i r)
  -- Per-(i, r) shell data and properties
  have hD_data : ∀ (i : Fin p) (r : Fin k),
      let A_s := ((Ar r).arm i).toMatrix
      let a_s := ((Ar r).arm i).scalar
      let c_s := ((Ar r).arm i).center
      let w_s := fun j => |((Ar r).arm i).coeff j|
      (D_loc i r).IsHermitian ∧
      SupportedOn (geom.Uplus i) (D_loc i r) ∧
      HasAllShellWeights c_s w_s prof_B (D_loc i r - ((a_s : ℝ) : ℂ) • 1) ∧
      HasAllShellWeights c_s w_s prof_B (D_star_ir i r - ((a_s : ℝ) : ℂ) • 1) ∧
      HasAllShellWeights c_s w_s prof_BD (B_ir i r - D_star_ir i r) ∧
      HasAllShellWeights c_s w_s prof2 (((σ⁻¹ : ℝ) : ℂ) • L_ir i r) ∧
      HasAllShellWeights c_s w_s prof0 (A_s - ((a_s : ℝ) : ℂ) • 1) := by
    intro i r A_s a_s c_s w_s
    have hA_sh : HasAllShellWeights c_s w_s prof0 (A_s - ((a_s : ℝ) : ℂ) • 1) :=
      canonicalField_allShells ((Ar r).arm i) ((Ar r).arm_range i)
    have hG_decomp : G_ir i r = ((a_s : ℝ) : ℂ) • 1 + F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F := by
      dsimp only [G_ir, A_s]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hF_inv_mul, add_sub_cancel]
    have hG_ns_sh : HasAllShellWeights c_s w_s prof1 (F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F) := by
      have hFinv_inv : (F⁻¹)⁻¹ = F := Matrix.inv_eq_right_inv hF_inv_mul
      have hEq : F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F =
          F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * (F⁻¹)⁻¹ := by rw [hFinv_inv]
      rw [hEq]
      exact (hconj1 geom c_s w_s (A_s - ((a_s : ℝ) : ℂ) • 1) F⁻¹ hFinv_adm).2 hA_sh
    have hL_eq_ns : L_ir i r = erfAdH hH σ (F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F) := by
      dsimp only [L_ir]; rw [hG_decomp]
      unfold erfAdH; rw [spectralMult_add, spectralMult_smul]
      change ((a_s : ℝ) : ℂ) • erfAdH hH σ 1 + _ = _
      rw [erfAdH_one_eq_zero, smul_zero, zero_add]
    have hL_sh : HasAllShellWeights c_s w_s prof2 (((σ⁻¹ : ℝ) : ℂ) • L_ir i r) := by
      rw [hL_eq_ns]
      exact herf1 H hrange hstr hdeg c_s w_s (fun _ => abs_nonneg _) hσ0 hσ1 _ hG_ns_sh
    have hB_decomp : B_ir i r - ((a_s : ℝ) : ℂ) • 1 =
        expErfcAdH hH σ (F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F) := by
      have hBe : B_ir i r = expErfcAdH hH σ (G_ir i r) :=
        @omega_inv_conj_eq_expErfcAdH _ _ _ hne_cfg _ hH σ (G_ir i r)
      rw [hBe, hG_decomp]
      unfold expErfcAdH; rw [spectralMult_add, spectralMult_smul]
      change ((a_s : ℝ) : ℂ) • expErfcAdH hH σ 1 + _ - _ = _
      rw [expErfcAdH_one_eq_one, add_sub_cancel_left]
    have hB_sh : HasAllShellWeights c_s w_s prof_B (B_ir i r - ((a_s : ℝ) : ℂ) • 1) := by
      rw [hB_decomp]
      exact herfc_B H hrange hstr hdeg c_s w_s (fun _ => abs_nonneg _) _ hG_ns_sh
    have hDs_sh : HasAllShellWeights c_s w_s prof_B (D_star_ir i r - ((a_s : ℝ) : ℂ) • 1) := by
      have h1 : D_star_ir i r - ((a_s : ℝ) : ℂ) • 1 = hermPart (B_ir i r - ((a_s : ℝ) : ℂ) • 1) := by
        dsimp only [D_star_ir]; rw [hermPart_sub, hermPart_real_smul_one]
      rw [h1]
      exact fun lam hlam => (hB_sh lam hlam).hermPart (fun _ => abs_nonneg _) (hprof_B_pos lam hlam).le
    have hDl_sh : HasAllShellWeights c_s w_s prof_B (D_loc i r - ((a_s : ℝ) : ℂ) • 1) := by
      have h1 : D_loc i r - ((a_s : ℝ) : ℂ) • 1 =
          condExp (geom.Uplus i) (D_star_ir i r - ((a_s : ℝ) : ℂ) • 1) := by
        dsimp only [D_loc]
        rw [condExp_sub, condExp_smul,
          condExp_eq_self_of_supportedOn hd0 (SupportedOn.one (geom.Uplus i))]
      rw [h1]
      exact fun lam hlam => SupportedOn.condExp_hasShellWeights hd0 (geom.Uplus i) (hDs_sh lam hlam)
    have hBD_sh : HasAllShellWeights c_s w_s prof_BD (B_ir i r - D_star_ir i r) := by
      have h1 : B_ir i r - D_star_ir i r =
          (B_ir i r - ((a_s : ℝ) : ℂ) • 1) - (D_star_ir i r - ((a_s : ℝ) : ℂ) • 1) := by abel
      rw [h1]
      exact fun lam hlam => (hB_sh lam hlam).sub (fun _ => abs_nonneg _)
        (hprof_B_pos lam hlam).le (hprof_B_pos lam hlam).le (hDs_sh lam hlam)
    exact ⟨condExp_isHermitian (geom.Uplus i) (isHermitian_hermPart _),
      supportedOn_condExp (geom.Uplus i) _, hDl_sh, hDs_sh, hBD_sh, hL_sh, hA_sh⟩
  refine ⟨D_loc, fun i r => (hD_data i r).1, fun i r => (hD_data i r).2.1, ?_, ?_⟩
  · -- Part (b): Component-uniform moment bound for ALL `θ` with `|θ r'| ≤ M_param`!
    intro θ hθ A_θ i r s hs
    have hAθ_herm : A_θ.IsHermitian := by
      dsimp only [A_θ]
      refine s8_isHermitian_finset_sum _ _ fun r' _ => ?_
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, (armCanonicalField_isHermitian (Ar r')).eq,
        Complex.star_def, Complex.conj_ofReal]
    have hA_star_comm : Commute ((Ar r).arm i).toMatrix A_θ := by
      dsimp only [A_θ]
      exact Commute.sum_right _ _ _ fun r' _ => (hAr_comm.1 i r r').smul_right _
    have hZ1 : 0 < tiltedZ (F * (Ω * Ωᴴ) * Fᴴ) A_θ 1 := by
      rw [← hρ₀_eq]
      exact @tiltedZ_pos _ _ _ hne_cfg _ _ _ hH hAθ_herm hF_unit 1
    let A_s := ((Ar r).arm i).toMatrix
    let a_s := ((Ar r).arm i).scalar
    let c_s := ((Ar r).arm i).center
    let w_s := fun j => |((Ar r).arm i).coeff j|
    have hw_s_nn : ∀ j, 0 ≤ w_s j := fun _ => abs_nonneg _
    have hc_s_K : ∀ j, ∃ l : Fin p, c_s j ∈ geom.K l :=
      fun j => ⟨i, (Ar r).arm_supp i j (((Ar r).arm i).center_mem j)⟩
    have hc_s_lev : ∀ (x : Site D) (rad : ℕ),
        (Finset.univ.filter fun j => siteDist x (c_s j) = rad).card ≤ L_cap :=
      fun x rad => ((Ar r).arm_level i x rad).trans hL_le
    have hc_s_mult : ∀ x : Site D, (Finset.univ.filter fun j => c_s j = x).card ≤ M_mult :=
      fun x => (mult_le_of_level_bound hc_s_lev x).trans (le_max_right 1 L_cap)
    have hw_s_bd : ∀ j, 0 ≤ w_s j ∧ w_s j ≤ J_cap := fun j =>
      ⟨abs_nonneg _, ((((Ar r).arm i).coeff_bound j).trans ((Ar r).arm_coeff i)).trans hJA_le_Jcap⟩
    have hw_s_sumV : ∑ j, (w_s j) ^ 2 ≤ (Ar r).normV := by
      have h1 : ∑ j, (w_s j) ^ 2 = ((Ar r).arm i).normV :=
        Finset.sum_congr rfl fun j _ => sq_abs _
      rw [h1]
      exact Finset.single_le_sum (f := fun l : Fin p => ((Ar r).arm l).normV)
        (fun l _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hw_s_sumU : ∑ j, w_s j ≤ (Ar r).normU :=
      Finset.single_le_sum (f := fun l : Fin p => ((Ar r).arm l).normU)
        (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hv_nn : 0 ≤ (Ar r).normV := s8_armCanonicalField_normV_nonneg (Ar r)
    have hD_ir := hD_data i r
    have hDl_sh := hD_ir.2.2.1
    have hDs_sh := hD_ir.2.2.2.1
    have hBD_sh := hD_ir.2.2.2.2.1
    have hL_sh := hD_ir.2.2.2.2.2.1
    have hA_sh := hD_ir.2.2.2.2.2.2
    -- Factor `exp((1/2) • A_θ) = ∏ r' : Fin k, exp((θ r' / 2) • (Ar r').toMatrix)`
    have hEθ_adm : ∀ (m : ℕ) (hm : m ≤ k),
        IsAdmissibleLineEvol geom m L_cap prof0 J_cap
          (List.ofFn fun r' : Fin m =>
            NormedSpace.exp ((((θ ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt hm⟩ / 2 : ℝ) : ℂ) •
              (Ar ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt hm⟩).toMatrix))).prod := by
      intro m hm
      induction m with
      | zero => simpa using IsAdmissibleLineEvol.one (d := d) (m_max := 0) (L_max := L_cap) geom prof0 J_cap
      | succ m ih =>
        rw [List.ofFn_succ', List.prod_concat]
        have hstep : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
            (NormedSpace.exp ((((θ ⟨m, hm⟩ / 2 : ℝ) : ℂ) • (Ar ⟨m, hm⟩).toMatrix))) := by
          let idx_m : Fin k := ⟨m, hm⟩
          let sc_m : ℝ := (θ idx_m / 2) / M_sc
          have hsc_le1 : |sc_m| ≤ 1 := by
            dsimp only [sc_m]
            rw [abs_div, abs_of_pos hMsc_pos, div_le_one hMsc_pos]
            have h1 : |θ idx_m / 2| = |θ idx_m| / 2 := by
              rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            rw [h1]
            linarith [hθ idx_m, hMsc_geM]
          have hEq : (((θ idx_m / 2 : ℝ) : ℂ) • (Ar idx_m).toMatrix) =
              ((sc_m : ℝ) : ℂ) • (((M_sc : ℝ) : ℂ) • (Ar idx_m).toMatrix) := by
            rw [smul_smul, ← Complex.ofReal_mul]
            congr 1; dsimp only [sc_m]; rw [div_mul_cancel₀ _ hMsc_pos.ne']
          rw [hEq]
          have hsh_sc : HasAllShellWeights (Ar idx_m).totCenter
              (fun q => M_sc * (Ar idx_m).totWeight q) prof0
              (((M_sc : ℝ) : ℂ) • (Ar idx_m).toMatrix -
                ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) := by
            have h1 : ((M_sc : ℝ) : ℂ) • (Ar idx_m).toMatrix -
                ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1 =
                ((M_sc : ℝ) : ℂ) • ((Ar idx_m).toMatrix - (((Ar idx_m).totScalar : ℝ) : ℂ) • 1) := by
              rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
            rw [h1]
            exact d3_hasAllShellWeights_scale_weights hMsc_pos (armCanonicalField_allShells (Ar idx_m))
          exact IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
            ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ)
            (Ar idx_m).totCenter (fun q => M_sc * (Ar idx_m).totWeight q)
            (fun q => ⟨q.1, (Ar idx_m).totCenter_mem_K q⟩) (Ar idx_m).totLevel_bound
            (fun q => ⟨mul_nonneg hMsc_pos.le (abs_nonneg _),
              (mul_le_mul_of_nonneg_left
                ((((Ar idx_m).arm q.1).coeff_bound q.2).trans ((Ar idx_m).arm_coeff q.1))
                hMsc_pos.le).trans hMJA_le_Jcap⟩)
            hsh_sc hsc_le1
        have hprev := ih (Nat.le_of_succ_le hm)
        exact (hprev.mul hstep).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
    have hEθ_eq : NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • A_θ) =
        (List.ofFn fun r' : Fin k =>
          NormedSpace.exp ((((θ r' / 2 : ℝ) : ℂ) • (Ar r').toMatrix))).prod := by
      have h1 : ((1 / 2 : ℝ) : ℂ) • A_θ =
          ∑ r' : Fin k, (((θ r' / 2 : ℝ) : ℂ) • (Ar r').toMatrix) := by
        dsimp only [A_θ]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [smul_smul, ← Complex.ofReal_mul]; congr 1; ring
      rw [h1]
      exact d3_exp_sum_comm _ fun r₁ r₂ => ((hAr_comm.2 r₁ r₂).smul_left _).smul_right _
    have hJ1_adm : IsAdmissibleLineEvol geom (m_max + k) L_cap prof0 J_cap
        (tiltedJ A_θ F 1) := by
      dsimp only [tiltedJ]
      have h1 : (((1 : ℝ) / 2 : ℝ) : ℂ) • A_θ = ((1 / 2 : ℝ) : ℂ) • A_θ := rfl
      rw [h1, hEθ_eq]
      exact ((hEθ_adm k le_rfl).mul hF_adm_m).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
    -- Bound 1: `F * L_ir i r * F⁻¹ - erfAdH hH σ A_s` has norm `≤ C_fl * σ * C₀ * geom.g`
    have hFLF_diff : opNorm (F * L_ir i r * F⁻¹ - erfAdH hH σ A_s) ≤
        C_fl * σ * (C₀ * geom.g) := by
      have hA_erf_eq : erfAdH hH σ A_s = erfAdH hH σ (A_s - ((a_s : ℝ) : ℂ) • 1) := by
        have hAd : A_s = ((a_s : ℝ) : ℂ) • 1 + (A_s - ((a_s : ℝ) : ℂ) • 1) := by abel
        conv_lhs => rw [hAd]
        unfold erfAdH; rw [spectralMult_add, spectralMult_smul]
        change ((a_s : ℝ) : ℂ) • erfAdH hH σ 1 + _ = _
        rw [erfAdH_one_eq_zero, smul_zero, zero_add]
      have hbd_u : opNorm (F * L_ir i r * F⁻¹ - erfAdH hH σ A_s) ≤ C_u * σ * (Ar r).normU := by
        have hFLF_sh : HasAllShellWeights c_s w_s prof3 (((σ⁻¹ : ℝ) : ℂ) • (F * L_ir i r * F⁻¹)) := by
          have hsm : ((σ⁻¹ : ℝ) : ℂ) • (F * L_ir i r * F⁻¹) =
              F * (((σ⁻¹ : ℝ) : ℂ) • L_ir i r) * F⁻¹ := by simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [hsm]; exact (hconj3 geom c_s w_s _ F hF_adm).2 hL_sh
        have herfA_sh : HasAllShellWeights c_s w_s prof_erf0 (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ A_s) := by
          rw [hA_erf_eq]; exact herf0 H hrange hstr hdeg c_s w_s hw_s_nn hσ0 hσ1 _ hA_sh
        have hsum_sh := (hFLF_sh 1 zero_lt_one).sub hw_s_nn (hprof3_pos 1 zero_lt_one).le
          (hprof_erf0_pos 1 zero_lt_one).le (herfA_sh 1 zero_lt_one)
        have hnorm1 : opNorm (((σ⁻¹ : ℝ) : ℂ) • (F * L_ir i r * F⁻¹) -
            ((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ A_s) ≤
            (prof3 1 + prof_erf0 1) / (1 - Real.exp (-1)) * ∑ j, w_s j := by
          rcases hsum_sh with ⟨R, shell, hsum, _, hnorm⟩
          rw [hsum]
          calc opNorm (∑ j, ∑ rad : Fin (R + 1), shell j rad)
              ≤ ∑ j, opNorm (∑ rad : Fin (R + 1), shell j rad) := s8_opNorm_finset_sum _ _
            _ ≤ ∑ j, ∑ rad : Fin (R + 1), opNorm (shell j rad) :=
                Finset.sum_le_sum fun j _ => s8_opNorm_finset_sum _ _
            _ ≤ ∑ j, ∑ rad : Fin (R + 1), (prof3 1 + prof_erf0 1) * w_s j * Real.exp (-(1 * (rad.val : ℝ))) :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun rad _ => hnorm j rad
            _ = (prof3 1 + prof_erf0 1) * (∑ j, w_s j) * ∑ rad : Fin (R + 1), Real.exp (-(rad.val : ℝ)) := by
                simp_rw [one_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
            _ ≤ (prof3 1 + prof_erf0 1) * (∑ j, w_s j) * (1 / (1 - Real.exp (-1))) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (add_nonneg (hprof3_pos 1 zero_lt_one).le
                  (hprof_erf0_pos 1 zero_lt_one).le) (Finset.sum_nonneg fun j _ => hw_s_nn j))
                have hq : ∀ rad : Fin (R + 1), Real.exp (-(rad.val : ℝ)) = (Real.exp (-1)) ^ rad.val := fun rad => by
                  rw [← Real.exp_nat_mul]; congr 1; ring
                simp_rw [hq]
                have hsum_rg : (∑ rad : Fin (R + 1), (Real.exp (-1)) ^ rad.val) =
                    ∑ n ∈ Finset.range (R + 1), (Real.exp (-1)) ^ n := Fin.sum_univ_eq_sum_range _ _
                rw [hsum_rg, le_div_iff₀' h1e]
                have hgs : (1 - Real.exp (-1)) * ∑ n ∈ Finset.range (R + 1), (Real.exp (-1)) ^ n =
                    1 - (Real.exp (-1)) ^ (R + 1) := by
                  rw [mul_comm]
                  exact geom_sum_mul_neg (Real.exp (-1)) (R + 1)
                rw [hgs]
                linarith [pow_nonneg (Real.exp_pos (-1)).le (R + 1)]
            _ = (prof3 1 + prof_erf0 1) / (1 - Real.exp (-1)) * ∑ j, w_s j := by ring
        have hsc : F * L_ir i r * F⁻¹ - erfAdH hH σ A_s =
            ((σ : ℝ) : ℂ) • (((σ⁻¹ : ℝ) : ℂ) • (F * L_ir i r * F⁻¹) -
              ((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ A_s) := by
          rw [smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ0.ne',
            Complex.ofReal_one, one_smul, one_smul]
        rw [hsc, s8_opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
        calc σ * opNorm _ ≤ σ * ((prof3 1 + prof_erf0 1) / (1 - Real.exp (-1)) * ∑ j, w_s j) :=
              mul_le_mul_of_nonneg_left hnorm1 hσ0.le
          _ ≤ σ * (C_u * (Ar r).normU) := by
              have hCu_nn : 0 ≤ C_u := by
                have := hprof3_pos 1 zero_lt_one; have := hprof_erf0_pos 1 zero_lt_one
                dsimp only [C_u]; positivity
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_s_sumU hCu_nn) hσ0.le
          _ = C_u * σ * (Ar r).normU := by ring
      have hbd_vw : opNorm (F * L_ir i r * F⁻¹ - erfAdH hH σ A_s) ≤
          C_vw * σ * Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW) := by
        let A_ns := A_s - ((a_s : ℝ) : ℂ) • 1
        have hL_eq : L_ir i r = erfAdH hH σ (F⁻¹ * A_ns * F) := by
          dsimp only [L_ir, G_ir, A_ns]
          have h1 : F⁻¹ * A_s * F = ((a_s : ℝ) : ℂ) • 1 + F⁻¹ * (A_s - ((a_s : ℝ) : ℂ) • 1) * F := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              hF_inv_mul, add_sub_cancel]
          rw [h1]; unfold erfAdH; rw [spectralMult_add, spectralMult_smul]
          change ((a_s : ℝ) : ℂ) • erfAdH hH σ 1 + _ = _
          rw [erfAdH_one_eq_zero, smul_zero, zero_add]
        let PPre : ∀ m' : ℕ, m' ≤ mF → Matrix (Config Λ d) (Config Λ d) ℂ := fun m' hm' =>
          (List.ofFn fun idx : Fin m' =>
            NormedSpace.exp (Fgens ⟨idx.val, idx.isLt.trans_le hm'⟩).toMatrix).prod
        have hPPre_adm : ∀ (m' : ℕ) (hm' : m' ≤ mF),
            IsAdmissibleLineEvol geom m' L_cap prof0 J_cap (PPre m' hm') :=
          fun m' hm' => (isAdmissibleLineEvol_prefix geom Fgens hFgens m' hm').mono
            le_rfl hL_le (fun _ _ => le_rfl) hJA_le_Jcap
        let T_step : ∀ m' : ℕ, m' ≤ mF → Matrix (Config Λ d) (Config Λ d) ℂ := fun m' hm' =>
          PPre m' hm' * erfAdH hH σ ((PPre m' hm')⁻¹ * A_ns * PPre m' hm') * (PPre m' hm')⁻¹
        have hT0 : T_step 0 (Nat.zero_le mF) = erfAdH hH σ A_s := by
          have hP0 : PPre 0 (Nat.zero_le mF) = 1 := by simp [PPre]
          have h1_inv : (1 : Matrix (Config Λ d) (Config Λ d) ℂ)⁻¹ = 1 :=
            Matrix.inv_eq_right_inv (Matrix.mul_one 1)
          dsimp only [T_step]
          rw [hP0, h1_inv, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hA_erf_eq]
        have hTmF : T_step mF le_rfl = F * L_ir i r * F⁻¹ := by
          have hPmF : PPre mF le_rfl = F := rfl
          dsimp only [T_step]; rw [hPmF, ← hL_eq]
        have htele : F * L_ir i r * F⁻¹ - erfAdH hH σ A_s =
            ∑ j : Fin mF, (T_step (j.val + 1) j.isLt - T_step j.val j.isLt.le) := by
          rw [← hTmF, ← hT0]
          have haux : ∀ (n : ℕ) (hn : n ≤ mF),
              ∑ j : Fin n, (T_step (j.val + 1) (j.isLt.trans_le hn) -
                T_step j.val (j.isLt.le.trans hn)) =
              T_step n hn - T_step 0 (Nat.zero_le mF) := by
            intro n hn
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih (Nat.le_of_succ_le hn)]
              abel
          exact (haux mF le_rfl).symm
        have hmaxJ : max J_cap 1 = J_cap := max_eq_left (le_trans (le_max_right J_A 1) (le_max_right _ _))
        have hstep_bd : ∀ j : Fin mF,
            opNorm (T_step (j.val + 1) j.isLt - T_step j.val j.isLt.le) ≤
              (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
                Real.sqrt ((Fgens j).normW) * Real.sqrt (Ar r).normV := by
          intro j
          have hPnext_eq : PPre (j.val + 1) j.isLt =
              PPre j.val j.isLt.le * NormedSpace.exp (Fgens j).toMatrix := by
            dsimp only [PPre]
            have hlist : (List.ofFn fun idx : Fin (j.val + 1) =>
                NormedSpace.exp (Fgens ⟨idx.val, idx.isLt.trans_le j.isLt⟩).toMatrix) =
                (List.ofFn fun idx : Fin j.val =>
                  NormedSpace.exp (Fgens ⟨idx.val, idx.isLt.trans_le j.isLt.le⟩).toMatrix) ++
                [NormedSpace.exp (Fgens j).toMatrix] := by
              refine List.ext_getElem (by simp) fun l hl₁ _ => ?_
              simp only [List.getElem_ofFn]
              by_cases hlj : l < j.val
              · rw [List.getElem_append_left (by simpa using hlj), List.getElem_ofFn]
              · have hleq : l = j.val := by simp at hl₁; omega
                subst l; rw [List.getElem_append_right (by simp)]; simp
            rw [hlist, List.prod_append, List.prod_singleton]
          dsimp only [T_step]; rw [hPnext_eq]
          have hstep := d3_telescope_step (m_max := m_max + k) (L_max := L_max) (J_A := J_cap)
            hH geom c_s w_s hw_s_nn hc_s_mult hw_s_sumV hσ0 hσ1 hrange hstr hdeg hL_le
            (le_max_left J_cap 1) hprof0_pos hprof1_pos hprof4_pos
            (fun c w X M hM => (hconj1 geom c w X M (hmaxJ ▸ hM)).2)
            (fun c w hw X hX => herf1 H hrange hstr hdeg c w hw hσ0 hσ1 X hX)
            (fun c w X M hM => (hconj3 geom c w X M (hmaxJ ▸ hM)).2)
            (fun c w hw X hX => herf_comm H hrange hstr hdeg c w hw hσ0 hσ1 X hX)
            (fun c w X M hM => (hconj4 geom c w X M (hmaxJ ▸ hM)).2)
            hC81_left_pos
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _))
            (fun c₁ b c₂ c X Y hb hc hm1 hm2 h1 h2 => heq81_left c₁ b c₂ c X Y hb hc hm1 hm2 h1 h2)
            A_ns hA_sh (j.isLt.trans_le (by omega : mF ≤ m_max + k))
            (PPre j.val j.isLt.le) (hmaxJ.symm ▸ hPPre_adm j.val j.isLt.le)
            (Fgens j) ⟨(hFgens j).1, (hFgens j).2.1, (hFgens j).2.2.1.trans hJA_le_Jcap, (hFgens j).2.2.2⟩
          exact hstep
        rw [htele]
        let wF := ∑ j : Fin mF, (Fgens j).normW
        have hwF_nn : 0 ≤ wF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum_sqrt : ∑ j : Fin mF, Real.sqrt ((Fgens j).normW) ≤
            (((m_max + k : ℕ) : ℝ) + 1) * Real.sqrt wF := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mF))
            (fun _ => (1 : ℝ)) (fun j => Real.sqrt ((Fgens j).normW))
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          have hsq_w : ∑ j : Fin mF, (Real.sqrt ((Fgens j).normW)) ^ 2 = wF :=
            Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hsq_w] at hcs
          have hm_le : (mF : ℝ) ≤ (((m_max + k : ℕ) : ℝ) + 1) ^ 2 := by
            have h1 : (mF : ℝ) ≤ ((m_max + k : ℕ) : ℝ) := by exact_mod_cast (show mF ≤ m_max + k by omega)
            nlinarith
          have hcs' : (∑ j : Fin mF, Real.sqrt ((Fgens j).normW)) ^ 2 ≤
              ((((m_max + k : ℕ) : ℝ) + 1) * Real.sqrt wF) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hwF_nn]
            exact hcs.trans (mul_le_mul_of_nonneg_right hm_le hwF_nn)
          exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp hcs'
        let K_step := (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ
        have hK_nn : 0 ≤ K_step := by
          have := hprof4_pos 1 zero_lt_one; dsimp only [K_step, C_schur]; positivity
        calc opNorm (∑ j : Fin mF, (T_step (j.val + 1) j.isLt - T_step j.val j.isLt.le))
            ≤ ∑ j : Fin mF, opNorm (T_step (j.val + 1) j.isLt - T_step j.val j.isLt.le) :=
              s8_opNorm_finset_sum _ _
          _ ≤ ∑ j : Fin mF, K_step * Real.sqrt ((Fgens j).normW) * Real.sqrt (Ar r).normV :=
              Finset.sum_le_sum fun j _ => hstep_bd j
          _ = K_step * (∑ j : Fin mF, Real.sqrt ((Fgens j).normW)) * Real.sqrt (Ar r).normV := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ K_step * ((((m_max + k : ℕ) : ℝ) + 1) * Real.sqrt wF) * Real.sqrt (Ar r).normV :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sqrt hK_nn) (Real.sqrt_nonneg _)
          _ = (K_step * (((m_max + k : ℕ) : ℝ) + 1)) * (Real.sqrt wF * Real.sqrt (Ar r).normV) := by ring
          _ = C_vw * σ * Real.sqrt ((Ar r).normV * wF) := by
              rw [← Real.sqrt_mul hwF_nn, mul_comm wF]; dsimp only [C_vw, K_step]; ring
      have hmin_le := hmin_bd r
      rcases le_total (Ar r).normU (Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW)) with hle | hle
      · rw [min_eq_left hle] at hmin_le
        calc opNorm _ ≤ C_u * σ * (Ar r).normU := hbd_u
          _ ≤ C_fl * σ * (Ar r).normU :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0.le)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ C_fl * σ * (C₀ * geom.g) :=
              mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hCfl_pos.le hσ0.le)
      · rw [min_eq_right hle] at hmin_le
        calc opNorm _ ≤ C_vw * σ * Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW) := hbd_vw
          _ ≤ C_fl * σ * Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hσ0.le)
                (Real.sqrt_nonneg _)
          _ ≤ C_fl * σ * (C₀ * geom.g) :=
              mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hCfl_pos.le hσ0.le)
    -- Bound 2: Move 1 (`tiltedJ A_θ F 1 * L * (tiltedJ A_θ F 1)⁻¹ - F * L * F⁻¹`)
    -- Telescopes over the `k` commuting factors `exp((θ r' / 2) • (Ar r').toMatrix)`!
    have hmove_θ : opNorm (tiltedJ A_θ F 1 * L_ir i r * (tiltedJ A_θ F 1)⁻¹ -
        F * L_ir i r * F⁻¹) ≤ (k : ℝ) * M_sc * C_81_left * σ * (C₀ * geom.g) := by
      let E_pref (m : ℕ) (hm : m ≤ k) : Matrix (Config Λ d) (Config Λ d) ℂ :=
        (List.ofFn fun r' : Fin m =>
          NormedSpace.exp ((((θ ⟨r'.val, by omega⟩ / 2 : ℝ) : ℂ) •
            (Ar ⟨r'.val, by omega⟩).toMatrix))).prod
      have hE_unit : ∀ m (hm : m ≤ k), IsUnit (E_pref m hm) := fun m hm => by
        have h := ((hEθ_adm m hm).mono (by omega : m ≤ m_max + k + 2) le_rfl
          (fun _ _ => le_rfl) le_rfl).isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)
        exact h.1
      have htele : ∀ m (hm : m ≤ k),
          opNorm ((E_pref m hm * F) * L_ir i r * (E_pref m hm * F)⁻¹ - F * L_ir i r * F⁻¹) ≤
            (m : ℝ) * M_sc * C_81_left * σ * (C₀ * geom.g) := by
        intro m hm
        have hg_nn : 0 ≤ geom.g := by linarith [geom.hg]
        induction m with
        | zero =>
          have hE0 : E_pref 0 hm = 1 := by simp [E_pref]
          rw [hE0, Matrix.one_mul, sub_self, s8_opNorm_zero]; simp
        | succ m ih =>
          have hm' : m ≤ k := Nat.le_of_succ_le hm
          let idx_m : Fin k := ⟨m, hm⟩
          let sc_m : ℝ := (θ idx_m / 2) / M_sc
          have hsc_le1 : |sc_m| ≤ 1 := by
            dsimp only [sc_m]
            rw [abs_div, abs_of_pos hMsc_pos, div_le_one hMsc_pos]
            have h1 : |θ idx_m / 2| = |θ idx_m| / 2 := by
              rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            rw [h1]; linarith [hθ idx_m, hMsc_geM]
          let Z_m : Matrix (Config Λ d) (Config Λ d) ℂ := ((M_sc : ℝ) : ℂ) • (Ar idx_m).toMatrix
          have hE_succ : E_pref (m + 1) hm =
              NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) * E_pref m hm' := by
            have hEqZ : ((sc_m : ℝ) : ℂ) • Z_m = (((θ idx_m / 2 : ℝ) : ℂ) • (Ar idx_m).toMatrix) := by
              dsimp only [sc_m, Z_m]; rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hMsc_pos.ne']
            have hcomm_list : Commute (NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m)) (E_pref m hm') := by
              rw [hEqZ]
              dsimp only [E_pref]
              rw [← d3_exp_sum_comm _ fun r₁ r₂ => ((hAr_comm.2 _ _).smul_left _).smul_right _]
              have hc : Commute ((((θ idx_m / 2 : ℝ) : ℂ) • (Ar idx_m).toMatrix))
                  (∑ r' : Fin m, (((θ ⟨r'.val, by omega⟩ / 2 : ℝ) : ℂ) •
                    (Ar ⟨r'.val, by omega⟩).toMatrix)) :=
                Commute.sum_right Finset.univ _ _ fun r' _ =>
                  ((hAr_comm.2 _ _).smul_left _).smul_right _
              change NormedSpace.exp _ * NormedSpace.exp _ = NormedSpace.exp _ * NormedSpace.exp _
              rw [← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
            have hcat : E_pref (m + 1) hm =
                E_pref m hm' * NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) := by
              dsimp only [E_pref]
              rw [List.ofFn_succ', List.prod_concat, hEqZ]
              rfl
            rw [hcat, hcomm_list.eq]
          let X_m : Matrix (Config Λ d) (Config Λ d) ℂ :=
            (E_pref m hm' * F) * L_ir i r * (E_pref m hm' * F)⁻¹
          have hstep_eq : (E_pref (m + 1) hm * F) * L_ir i r * (E_pref (m + 1) hm * F)⁻¹ =
              NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) * X_m *
                NormedSpace.exp (((-sc_m : ℝ) : ℂ) • Z_m) := by
            have hMF_u : IsUnit (E_pref m hm' * F) := (hE_unit m hm').mul hF_unit
            have hEF : E_pref (m + 1) hm * F =
                NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) * (E_pref m hm' * F) := by
              rw [hE_succ, Matrix.mul_assoc]
            have hinv_prod : (NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) * (E_pref m hm' * F))⁻¹ =
                (E_pref m hm' * F)⁻¹ * NormedSpace.exp (((-sc_m : ℝ) : ℂ) • Z_m) := by
              apply Matrix.inv_eq_right_inv
              calc (NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) * (E_pref m hm' * F)) *
                    ((E_pref m hm' * F)⁻¹ * NormedSpace.exp (((-sc_m : ℝ) : ℂ) • Z_m))
                  = NormedSpace.exp (((sc_m : ℝ) : ℂ) • Z_m) *
                      ((E_pref m hm' * F) * (E_pref m hm' * F)⁻¹) *
                      NormedSpace.exp (((-sc_m : ℝ) : ℂ) • Z_m) := by simp only [Matrix.mul_assoc]
                _ = 1 := by
                    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMF_u),
                      Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
                      ← add_smul, show (((sc_m : ℝ) : ℂ) + ((-sc_m : ℝ) : ℂ)) = 0 by push_cast; ring,
                      zero_smul, NormedSpace.exp_zero]
            rw [hEF, hinv_prod]
            dsimp only [X_m]; simp only [Matrix.mul_assoc]
          have hstep_bd : opNorm ((E_pref (m + 1) hm * F) * L_ir i r * (E_pref (m + 1) hm * F)⁻¹ - X_m) ≤
              M_sc * C_81_left * σ * (C₀ * geom.g) := by
            rw [hstep_eq]
            refine (d3_exp_conj_diff_le Z_m X_m ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) sc_m
              (K := M_sc * C_81_left * σ * (C₀ * geom.g))
              fun τ hτ_le => ?_).trans (mul_le_of_le_one_right (by positivity) hsc_le1)
            have hτ1 : |τ| ≤ 1 := hτ_le.trans hsc_le1
            have hZ_sh : HasAllShellWeights (Ar idx_m).totCenter
                (fun q => M_sc * (Ar idx_m).totWeight q) prof0
                (Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) := by
              have h1 : Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1 =
                  ((M_sc : ℝ) : ℂ) • ((Ar idx_m).toMatrix - (((Ar idx_m).totScalar : ℝ) : ℂ) • 1) := by
                dsimp only [Z_m]; rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
              rw [h1]
              exact d3_hasAllShellWeights_scale_weights hMsc_pos (armCanonicalField_allShells (Ar idx_m))
            have hexpZ_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
                (NormedSpace.exp (((τ : ℝ) : ℂ) • Z_m)) :=
              IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
                ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ)
                (Ar idx_m).totCenter (fun q => M_sc * (Ar idx_m).totWeight q)
                (fun q => ⟨q.1, (Ar idx_m).totCenter_mem_K q⟩) (Ar idx_m).totLevel_bound
                (fun q => ⟨mul_nonneg hMsc_pos.le (abs_nonneg _),
                  (mul_le_mul_of_nonneg_left
                    ((((Ar idx_m).arm q.1).coeff_bound q.2).trans ((Ar idx_m).arm_coeff q.1))
                    hMsc_pos.le).trans hMJA_le_Jcap⟩)
                hZ_sh hτ1
            let M_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • Z_m) * (E_pref m hm' * F)
            have hMτ_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_cap prof0 J_cap M_τ :=
              (hexpZ_adm.mul ((hEθ_adm m hm').mul hF_adm_m)).mono
                (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
            have hMF_u : IsUnit (E_pref m hm' * F) := (hE_unit m hm').mul hF_unit
            have hMτ_inv : M_τ⁻¹ = (E_pref m hm' * F)⁻¹ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Z_m) := by
              apply Matrix.inv_eq_right_inv
              dsimp only [M_τ]
              calc (NormedSpace.exp (((τ : ℝ) : ℂ) • Z_m) * (E_pref m hm' * F)) *
                    ((E_pref m hm' * F)⁻¹ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Z_m))
                  = NormedSpace.exp (((τ : ℝ) : ℂ) • Z_m) *
                      ((E_pref m hm' * F) * (E_pref m hm' * F)⁻¹) *
                      NormedSpace.exp (((-τ : ℝ) : ℂ) • Z_m) := by simp only [Matrix.mul_assoc]
                _ = 1 := by
                    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMF_u),
                      Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
                      ← add_smul, show (((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ)) = 0 by push_cast; ring,
                      zero_smul, NormedSpace.exp_zero]
            let ψ_inv := M_τ * (((σ⁻¹ : ℝ) : ℂ) • L_ir i r) * M_τ⁻¹
            have hψ_sc : NormedSpace.exp (((τ : ℝ) : ℂ) • Z_m) * X_m *
                NormedSpace.exp (((-τ : ℝ) : ℂ) • Z_m) = ((σ : ℝ) : ℂ) • ψ_inv := by
              dsimp only [ψ_inv, X_m, M_τ]; rw [hMτ_inv]
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
                mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul, Matrix.mul_assoc]
            have hψ_sh : HasAllShellWeights c_s w_s prof3 ψ_inv :=
              (hconj3 geom c_s w_s _ M_τ hMτ_adm).2 hL_sh
            rw [hψ_sc]
            have hcm : (Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) * (((σ : ℝ) : ℂ) • ψ_inv) -
                (((σ : ℝ) : ℂ) • ψ_inv) * (Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) =
                ((σ : ℝ) : ℂ) • ((Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) * ψ_inv -
                  ψ_inv * (Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
            rw [hcm, s8_opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
            have hsh1 : HasShellWeights (Ar idx_m).totCenter (fun q => M_sc * (Ar idx_m).totWeight q)
                C_max13 1 (Z_m - ((M_sc * (Ar idx_m).totScalar : ℝ) : ℂ) • 1) :=
              (hZ_sh 1 zero_lt_one).mono_const (fun _ => mul_nonneg hMsc_pos.le (abs_nonneg _))
                (le_max_left _ _)
            have hsh2 : HasShellWeights c_s w_s C_max13 1 ψ_inv :=
              (hψ_sh 1 zero_lt_one).mono_const hw_s_nn
                (le_trans (le_max_right _ _) (le_max_right _ _))
            have hm_mult : ∀ x : Site D,
                (Finset.univ.filter fun q : ArmFieldIdx (Ar idx_m) => (Ar idx_m).totCenter q = x).card ≤ M_mult :=
              fun x => (mult_le_of_level_bound (Ar idx_m).totLevel_bound x).trans (le_max_right 1 L_cap)
            have h81 := heq81_left (Ar idx_m).totCenter (fun q => M_sc * (Ar idx_m).totWeight q)
              c_s w_s _ ψ_inv (fun _ => mul_nonneg hMsc_pos.le (abs_nonneg _)) hw_s_nn
              hm_mult hc_s_mult hsh1 hsh2
            have hsum_Z : (∑ q : ArmFieldIdx (Ar idx_m), (M_sc * (Ar idx_m).totWeight q) ^ 2) =
                M_sc ^ 2 * (Ar idx_m).normV := by
              simp_rw [mul_pow, ← Finset.mul_sum, (Ar idx_m).sum_totWeight_sq]
            rw [hsum_Z, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMsc_pos.le] at h81
            have hsq1 : Real.sqrt (Ar idx_m).normV ≤ Real.sqrt (C₀ * geom.g) :=
              Real.sqrt_le_sqrt (hv_bd idx_m)
            have hsq2 : Real.sqrt (∑ j, (w_s j) ^ 2) ≤ Real.sqrt (C₀ * geom.g) :=
              Real.sqrt_le_sqrt (hw_s_sumV.trans (hv_bd r))
            have hC0g_nn : 0 ≤ C₀ * geom.g := mul_nonneg hC₀.le (by linarith [geom.hg])
            calc σ * opNorm _
                ≤ σ * (C_81_left * (M_sc * Real.sqrt (Ar idx_m).normV) * Real.sqrt (∑ j, (w_s j) ^ 2)) :=
                  mul_le_mul_of_nonneg_left h81 hσ0.le
              _ ≤ σ * (C_81_left * (M_sc * Real.sqrt (C₀ * geom.g)) * Real.sqrt (C₀ * geom.g)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 hMsc_pos.le)
                      hC81_left_pos.le) hsq2 (Real.sqrt_nonneg _) (by positivity)) hσ0.le
              _ = M_sc * C_81_left * σ * (Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g)) := by ring
              _ = M_sc * C_81_left * σ * (C₀ * geom.g) := by rw [Real.mul_self_sqrt hC0g_nn]
          have htri := s8_opNorm_add
            ((E_pref (m + 1) hm * F) * L_ir i r * (E_pref (m + 1) hm * F)⁻¹ - X_m)
            (X_m - F * L_ir i r * F⁻¹)
          have hsub_id : ((E_pref (m + 1) hm * F) * L_ir i r * (E_pref (m + 1) hm * F)⁻¹ - X_m) +
              (X_m - F * L_ir i r * F⁻¹) =
              (E_pref (m + 1) hm * F) * L_ir i r * (E_pref (m + 1) hm * F)⁻¹ - F * L_ir i r * F⁻¹ := by abel
          rw [hsub_id] at htri
          have hcomb := htri.trans (add_le_add hstep_bd (ih hm'))
          push_cast; linarith
      have hJ_eq : tiltedJ A_θ F 1 = E_pref k le_rfl * F := by
        dsimp only [tiltedJ, E_pref]
        have h1 : (((1 : ℝ) / 2 : ℝ) : ℂ) • A_θ = ((1 / 2 : ℝ) : ℂ) • A_θ := rfl
        rw [h1, hEθ_eq]
      rw [hJ_eq]
      exact htele k le_rfl
    -- Bound 3: Move 2 (`e^{τ A_s} (J_1 L J_1⁻¹) e^{-τ A_s} - J_1 L J_1⁻¹`) ≤ C_81_left * σ * (C₀ * geom.g)
    have hleft_all : ∀ τ : ℝ, |τ| ≤ 1 →
        opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • A_s) *
          tiltedJ A_θ F 1 * L_ir i r * (tiltedJ A_θ F 1)⁻¹ *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • A_s))) ≤ C_total * σ * geom.g := by
      intro τ hτ
      let JLJ := tiltedJ A_θ F 1 * L_ir i r * (tiltedJ A_θ F 1)⁻¹
      have hmove_τ : opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • A_s) * JLJ *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • A_s) - JLJ) ≤ C_81_left * σ * (C₀ * geom.g) := by
        have hg_nn : 0 ≤ geom.g := by linarith [geom.hg]
        refine (d3_exp_conj_diff_le A_s JLJ ((a_s : ℝ) : ℂ) τ (K := C_81_left * σ * (C₀ * geom.g))
          fun s' hs'_le => ?_).trans (mul_le_of_le_one_right (by positivity) hτ)
        have hs'1 : |s'| ≤ 1 := hs'_le.trans hτ
        have hexpAs_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
            (NormedSpace.exp (((s' : ℝ) : ℂ) • A_s)) :=
          IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
            ((a_s : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hA_sh hs'1
        let Ms := NormedSpace.exp (((s' : ℝ) : ℂ) • A_s) * tiltedJ A_θ F 1
        have hMs_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_cap prof0 J_cap Ms :=
          (hexpAs_adm.mul hJ1_adm).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
        have hJ1_u : IsUnit (tiltedJ A_θ F 1) := (Matrix.isUnit_exp _).mul hF_unit
        have hMs_inv : Ms⁻¹ = (tiltedJ A_θ F 1)⁻¹ * NormedSpace.exp (((-s' : ℝ) : ℂ) • A_s) := by
          apply Matrix.inv_eq_right_inv; dsimp only [Ms]
          calc (NormedSpace.exp (((s' : ℝ) : ℂ) • A_s) * tiltedJ A_θ F 1) *
                ((tiltedJ A_θ F 1)⁻¹ * NormedSpace.exp (((-s' : ℝ) : ℂ) • A_s))
              = NormedSpace.exp (((s' : ℝ) : ℂ) • A_s) *
                  (tiltedJ A_θ F 1 * (tiltedJ A_θ F 1)⁻¹) *
                  NormedSpace.exp (((-s' : ℝ) : ℂ) • A_s) := by simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ1_u),
                  Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
                  ← add_smul, show (((s' : ℝ) : ℂ) + ((-s' : ℝ) : ℂ)) = 0 by push_cast; ring,
                  zero_smul, NormedSpace.exp_zero]
        let ξ_inv := Ms * (((σ⁻¹ : ℝ) : ℂ) • L_ir i r) * Ms⁻¹
        have hξ_sc : NormedSpace.exp (((s' : ℝ) : ℂ) • A_s) * JLJ *
            NormedSpace.exp (((-s' : ℝ) : ℂ) • A_s) = ((σ : ℝ) : ℂ) • ξ_inv := by
          dsimp only [ξ_inv, JLJ, Ms]; rw [hMs_inv]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul, Matrix.mul_assoc]
        have hξ_sh : HasAllShellWeights c_s w_s prof3 ξ_inv :=
          (hconj3 geom c_s w_s _ Ms hMs_adm).2 hL_sh
        rw [hξ_sc]
        have hcm : (A_s - ((a_s : ℝ) : ℂ) • 1) * (((σ : ℝ) : ℂ) • ξ_inv) -
            (((σ : ℝ) : ℂ) • ξ_inv) * (A_s - ((a_s : ℝ) : ℂ) • 1) =
            ((σ : ℝ) : ℂ) • ((A_s - ((a_s : ℝ) : ℂ) • 1) * ξ_inv -
              ξ_inv * (A_s - ((a_s : ℝ) : ℂ) • 1)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        rw [hcm, s8_opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
        have hsh1 : HasShellWeights c_s w_s C_max13 1 (A_s - ((a_s : ℝ) : ℂ) • 1) :=
          (hA_sh 1 zero_lt_one).mono_const hw_s_nn (le_max_left _ _)
        have hsh2 : HasShellWeights c_s w_s C_max13 1 ξ_inv :=
          (hξ_sh 1 zero_lt_one).mono_const hw_s_nn
            (le_trans (le_max_right _ _) (le_max_right _ _))
        have h81 := heq81_left c_s w_s c_s w_s _ ξ_inv hw_s_nn hw_s_nn hc_s_mult hc_s_mult hsh1 hsh2
        have hsqV : Real.sqrt (∑ j, (w_s j) ^ 2) ≤ Real.sqrt (C₀ * geom.g) :=
          Real.sqrt_le_sqrt (hw_s_sumV.trans (hv_bd r))
        have hC0g_nn : 0 ≤ C₀ * geom.g := mul_nonneg hC₀.le (by linarith [geom.hg])
        calc σ * opNorm _
            ≤ σ * (C_81_left * Real.sqrt (∑ j, (w_s j) ^ 2) * Real.sqrt (∑ j, (w_s j) ^ 2)) :=
              mul_le_mul_of_nonneg_left h81 hσ0.le
          _ ≤ σ * (C_81_left * Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left hsqV hC81_left_pos.le) hsqV
                  (Real.sqrt_nonneg _) (by positivity)) hσ0.le
          _ = C_81_left * σ * (Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g)) := by ring
          _ = C_81_left * σ * (C₀ * geom.g) := by rw [Real.mul_self_sqrt hC0g_nn]
      let K1_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • A_s) * tiltedJ A_θ F 1 * L_ir i r *
        (tiltedJ A_θ F 1)⁻¹ * NormedSpace.exp (((-τ : ℝ) : ℂ) • A_s)
      have hherm_eq : hermPart K1_τ = hermPart (K1_τ - erfAdH hH σ A_s) := by
        rw [hermPart_sub, hermPart_erfAdH_of_isHermitian hH σ (canonicalField_isHermitian _), sub_zero]
      change opNorm (hermPart K1_τ) ≤ _
      rw [hherm_eq]
      refine (opNorm_hermPart_le _).trans ?_
      have hsplit : K1_τ - erfAdH hH σ A_s =
          (NormedSpace.exp (((τ : ℝ) : ℂ) • A_s) * JLJ * NormedSpace.exp (((-τ : ℝ) : ℂ) • A_s) - JLJ) +
          (JLJ - F * L_ir i r * F⁻¹) + (F * L_ir i r * F⁻¹ - erfAdH hH σ A_s) := by
        dsimp only [K1_τ, JLJ]; simp only [Matrix.mul_assoc]; abel
      rw [hsplit]
      have htri := (s8_opNorm_add _ _).trans (add_le_add
        ((s8_opNorm_add _ _).trans (add_le_add hmove_τ hmove_θ)) hFLF_diff)
      refine htri.trans ?_
      have hC0g_nn : 0 ≤ C₀ * geom.g := mul_nonneg hC₀.le (by linarith [geom.hg])
      have h1 : (k : ℝ) * M_sc * C_81_left * σ * (C₀ * geom.g) +
          C_81_left * σ * (C₀ * geom.g) + C_fl * σ * (C₀ * geom.g) ≤
          C_total * σ * geom.g := by
        dsimp only [C_total]
        have hpos : 0 ≤ σ * (C₀ * geom.g) := mul_nonneg hσ0.le hC0g_nn
        nlinarith
      linarith
    -- Right drift bound on `D_loc i r`: `≤ C_σ * exp(-geom.g) + 2 * (C_σ * geom.g) * |τ|`
    have hright_all : ∀ τ : ℝ, |τ| ≤ 1 →
        opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) *
          (B_ir i r - D_loc i r) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r))) ≤
          C_σ * Real.exp (-geom.g) + 2 * (C_σ * geom.g) * |τ| := by
      intro τ hτ
      have hright_BD : opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) *
          (B_ir i r - D_star_ir i r) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r))) ≤
          2 * (C_σ * geom.g) * |τ| := by
        have hmvt := d3_exp_conj_diff_le (D_loc i r) (B_ir i r - D_star_ir i r)
          ((a_s : ℝ) : ℂ) τ (K := (C_81_right * C₀) * geom.g) fun s' hs'_le => by
            have hs'1 : |s'| ≤ 1 := hs'_le.trans hτ
            have hexpD_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_cap prof_B J_cap
                (NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r)) :=
              (IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof_B_pos lam hlam).le)
                ((a_s : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hDl_sh hs'1).mono
                (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
            have hexpD_inv : (NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r))⁻¹ =
                NormedSpace.exp (((-s' : ℝ) : ℂ) • D_loc i r) := by
              apply Matrix.inv_eq_right_inv
              rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
                ← add_smul, show (((s' : ℝ) : ℂ) + ((-s' : ℝ) : ℂ)) = 0 by push_cast; ring,
                zero_smul, NormedSpace.exp_zero]
            let η_s := NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r) * (B_ir i r - D_star_ir i r) *
              NormedSpace.exp (((-s' : ℝ) : ℂ) • D_loc i r)
            have hη_sh : HasAllShellWeights c_s w_s prof_K2 η_s := by
              dsimp only [η_s]; rw [← hexpD_inv]
              exact (hconj_D geom c_s w_s _ _ hexpD_adm).2 hBD_sh
            have hsh1 : HasShellWeights c_s w_s C_maxD 1 (D_loc i r - ((a_s : ℝ) : ℂ) • 1) :=
              (hDl_sh 1 zero_lt_one).mono_const hw_s_nn (le_max_left _ _)
            have hsh2 : HasShellWeights c_s w_s C_maxD 1 η_s :=
              (hη_sh 1 zero_lt_one).mono_const hw_s_nn
                (le_trans (le_max_left _ _) (le_max_right _ _))
            have h81 := heq81_right c_s w_s c_s w_s (D_loc i r - ((a_s : ℝ) : ℂ) • 1) η_s
              hw_s_nn hw_s_nn hc_s_mult hc_s_mult hsh1 hsh2
            have hsqV : Real.sqrt (∑ j, (w_s j) ^ 2) ≤ Real.sqrt (C₀ * geom.g) :=
              Real.sqrt_le_sqrt (hw_s_sumV.trans (hv_bd r))
            have hC0g_nn : 0 ≤ C₀ * geom.g := mul_nonneg hC₀.le (by linarith [geom.hg])
            change opNorm ((D_loc i r - ((a_s : ℝ) : ℂ) • 1) * η_s -
              η_s * (D_loc i r - ((a_s : ℝ) : ℂ) • 1)) ≤ _
            calc opNorm ((D_loc i r - ((a_s : ℝ) : ℂ) • 1) * η_s -
                  η_s * (D_loc i r - ((a_s : ℝ) : ℂ) • 1))
                ≤ C_81_right * Real.sqrt (∑ j, (w_s j) ^ 2) * Real.sqrt (∑ j, (w_s j) ^ 2) := h81
              _ ≤ C_81_right * Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsqV hC81_right_pos.le) hsqV
                    (Real.sqrt_nonneg _) (by positivity)
              _ = C_81_right * (Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g)) := by ring
              _ = (C_81_right * C₀) * geom.g := by rw [Real.mul_self_sqrt hC0g_nn]; ring
        let η_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * (B_ir i r - D_star_ir i r) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)
        have hherm_eq : hermPart η_τ = hermPart (η_τ - (B_ir i r - D_star_ir i r)) := by
          rw [hermPart_sub, hermPart_sub_hermPart, sub_zero]
        change opNorm (hermPart η_τ) ≤ _
        rw [hherm_eq]
        refine ((opNorm_hermPart_le _).trans hmvt).trans ?_
        have h1 : C_81_right * C₀ ≤ C_σ := by
          have : C_81_right * C₀ ≤ max (C_81_right * C₀) C_tail := le_max_left _ _
          dsimp only [C_σ]; linarith
        have hg_nn : 0 ≤ geom.g := by linarith [geom.hg]
        have h2 : (C_81_right * C₀) * geom.g ≤ 2 * (C_σ * geom.g) := by nlinarith
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg τ)
      have hmaxJ : max J_cap 1 = J_cap := max_eq_left (le_trans (le_max_right J_A 1) (le_max_right _ _))
      have htail_bd : opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) *
          (D_star_ir i r - D_loc i r) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)) ≤
          C_tail * Real.exp (-geom.g) :=
        d3_Dloc_tail (m_max := m_max + k) (L_max := L_max) (J_A := J_cap)
          hd0 hp hcstar hCgeom hJcap_nn geom hgeom i a_s c_s w_s hc_s_K hc_s_lev
          (fun j => ⟨(hw_s_bd j).1, (hw_s_bd j).2.trans (le_max_left _ _)⟩)
          (fun j => (Ar r).arm_supp i j (((Ar r).arm i).center_mem j))
          (mult_le_of_level_bound ((Ar r).arm_level i))
          (fun j => (hw_s_bd j).2.trans (by linarith))
          hprof_B_pos hCballD_pos
          (fun M hM => (hconj_D geom c_s w_s 0 M (hmaxJ ▸ hM)).1)
          (D_star_ir i r) hDs_sh τ hτ
      have hsplit : NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * (B_ir i r - D_loc i r) *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) =
          NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * (B_ir i r - D_star_ir i r) *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) +
          NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * (D_star_ir i r - D_loc i r) *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) := by
        have : B_ir i r - D_loc i r = (B_ir i r - D_star_ir i r) + (D_star_ir i r - D_loc i r) := by abel
        rw [this, Matrix.mul_add, Matrix.add_mul]
      rw [hsplit, hermPart_add]
      have hCtail_le : C_tail ≤ C_σ := by
        have : C_tail ≤ max (C_81_right * C₀) C_tail := le_max_right _ _
        dsimp only [C_σ]; linarith
      have h2 := ((opNorm_hermPart_le _).trans htail_bd).trans
        (mul_le_mul_of_nonneg_right hCtail_le (Real.exp_pos _).le)
      exact (s8_opNorm_add _ _).trans (by linarith)
    have hg_nn : 0 ≤ geom.g := by linarith [geom.hg]
    have hode := @hsNorm_mul_tiltedPsi_ode_bound _ _ _ hne_cfg
      A_θ A_s F Ω (L_ir i r) (D_loc i r) 1
      hAθ_herm hZ1 hF_unit hΩ_unit hA_star_comm
      (α₁ := C_total * σ * geom.g)
      (α₂ := C_σ * Real.exp (-geom.g))
      (β₂ := C_σ * geom.g)
      (by positivity)
      (by positivity)
      (by positivity)
      hleft_all hright_all s hs
    rw [← hρ₀_eq] at hode
    refine hode.trans (le_of_eq ?_)
    congr 1; ring
  · -- Part (c): Pairwise mirror conjugation bound `‖Herm(i e^{τ D_{ir}} D_{ir'} e^{-τ D_{ir}})‖ ≤ C_σ g |τ|`!
    intro i r r' τ hτ
    let a_r := ((Ar r).arm i).scalar
    let c_r := ((Ar r).arm i).center
    let w_r := fun j => |((Ar r).arm i).coeff j|
    let a_r' := ((Ar r').arm i).scalar
    let c_r' := ((Ar r').arm i).center
    let w_r' := fun j => |((Ar r').arm i).coeff j|
    have hDl_r_sh := (hD_data i r).2.2.1
    have hDl_r'_sh := (hD_data i r').2.2.1
    have hDl_r'_herm := (hD_data i r').1
    have hherm_I : hermPart (Complex.I • D_loc i r') = 0 := by
      unfold hermPart
      rw [conjTranspose_smul, hDl_r'_herm.eq, Complex.star_def, Complex.conj_I, neg_smul,
        add_neg_cancel, smul_zero]
    have hcomm_sc : NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) - D_loc i r' =
        NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * (D_loc i r' - ((a_r' : ℝ) : ℂ) • 1) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) - (D_loc i r' - ((a_r' : ℝ) : ℂ) • 1) := by
      have hexp_inv : NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
          ← add_smul, show (((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ)) = 0 by push_cast; ring,
          zero_smul, NormedSpace.exp_zero]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hexp_inv]
      abel
    have hmvt := d3_exp_conj_diff_le (D_loc i r) (D_loc i r' - ((a_r' : ℝ) : ℂ) • 1)
      ((a_r : ℝ) : ℂ) τ (K := (C_81_right * C₀) * geom.g) fun s' hs'_le => by
        have hs'1 : |s'| ≤ 1 := hs'_le.trans hτ
        have hexpD_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_cap prof_B J_cap
            (NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r)) :=
          (IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof_B_pos lam hlam).le)
            ((a_r : ℝ) : ℂ) c_r w_r
            (fun j => ⟨i, (Ar r).arm_supp i j (((Ar r).arm i).center_mem j)⟩)
            (fun x rad => ((Ar r).arm_level i x rad).trans hL_le)
            (fun j => ⟨abs_nonneg _, ((((Ar r).arm i).coeff_bound j).trans ((Ar r).arm_coeff i)).trans hJA_le_Jcap⟩)
            hDl_r_sh hs'1).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
        have hexpD_inv : (NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r))⁻¹ =
            NormedSpace.exp (((-s' : ℝ) : ℂ) • D_loc i r) := by
          apply Matrix.inv_eq_right_inv
          rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
            ← add_smul, show (((s' : ℝ) : ℂ) + ((-s' : ℝ) : ℂ)) = 0 by push_cast; ring,
            zero_smul, NormedSpace.exp_zero]
        let η_s := NormedSpace.exp (((s' : ℝ) : ℂ) • D_loc i r) *
          (D_loc i r' - ((a_r' : ℝ) : ℂ) • 1) * NormedSpace.exp (((-s' : ℝ) : ℂ) • D_loc i r)
        have hη_sh : HasAllShellWeights c_r' w_r' prof_K3 η_s := by
          dsimp only [η_s]; rw [← hexpD_inv]
          exact (hconj_D2 geom c_r' w_r' _ _ hexpD_adm).2 hDl_r'_sh
        have hsh1 : HasShellWeights c_r w_r C_maxD 1 (D_loc i r - ((a_r : ℝ) : ℂ) • 1) :=
          (hDl_r_sh 1 zero_lt_one).mono_const (fun _ => abs_nonneg _) (le_max_left _ _)
        have hsh2 : HasShellWeights c_r' w_r' C_maxD 1 η_s :=
          (hη_sh 1 zero_lt_one).mono_const (fun _ => abs_nonneg _)
            (le_trans (le_max_right _ _) (le_max_right _ _))
        have hmr : ∀ x : Site D, (Finset.univ.filter fun j => c_r j = x).card ≤ M_mult :=
          fun x => (mult_le_of_level_bound
            (fun y rad => ((Ar r).arm_level i y rad).trans hL_le) x).trans
            (le_max_right 1 L_cap)
        have hmr' : ∀ x : Site D, (Finset.univ.filter fun j => c_r' j = x).card ≤ M_mult :=
          fun x => (mult_le_of_level_bound
            (fun y rad => ((Ar r').arm_level i y rad).trans hL_le) x).trans
            (le_max_right 1 L_cap)
        have h81 := heq81_right c_r w_r c_r' w_r' (D_loc i r - ((a_r : ℝ) : ℂ) • 1) η_s
          (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hmr hmr' hsh1 hsh2
        have hsum_le : ∀ r₀ : Fin k, ∑ j, |((Ar r₀).arm i).coeff j| ^ 2 ≤ C₀ * geom.g := fun r₀ => by
          have h1 : ∑ j, |((Ar r₀).arm i).coeff j| ^ 2 = ((Ar r₀).arm i).normV :=
            Finset.sum_congr rfl fun j _ => sq_abs _
          rw [h1]
          exact (Finset.single_le_sum (f := fun l : Fin p => ((Ar r₀).arm l).normV)
            (fun l _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hv_bd r₀)
        have hC0g_nn : 0 ≤ C₀ * geom.g := mul_nonneg hC₀.le (by linarith [geom.hg])
        change opNorm ((D_loc i r - ((a_r : ℝ) : ℂ) • 1) * η_s -
          η_s * (D_loc i r - ((a_r : ℝ) : ℂ) • 1)) ≤ _
        calc opNorm ((D_loc i r - ((a_r : ℝ) : ℂ) • 1) * η_s -
              η_s * (D_loc i r - ((a_r : ℝ) : ℂ) • 1))
            ≤ C_81_right * Real.sqrt (∑ j, (w_r j) ^ 2) * Real.sqrt (∑ j, (w_r' j) ^ 2) := h81
          _ ≤ C_81_right * Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsum_le r)) hC81_right_pos.le)
                (Real.sqrt_le_sqrt (hsum_le r')) (Real.sqrt_nonneg _) (by positivity)
          _ = C_81_right * (Real.sqrt (C₀ * geom.g) * Real.sqrt (C₀ * geom.g)) := by ring
          _ = (C_81_right * C₀) * geom.g := by rw [Real.mul_self_sqrt hC0g_nn]; ring
    have hherm_sub : hermPart (Complex.I • (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r))) =
        hermPart (Complex.I • (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) - D_loc i r')) := by
      rw [smul_sub, hermPart_sub, hherm_I, sub_zero]
    rw [hherm_sub]
    have h1 : C_81_right * C₀ ≤ C_σ := by
      have : C_81_right * C₀ ≤ max (C_81_right * C₀) C_tail := le_max_left _ _
      dsimp only [C_σ]; linarith
    have hg_nn : 0 ≤ geom.g := by linarith [geom.hg]
    calc opNorm (hermPart (Complex.I • (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) - D_loc i r')))
        ≤ opNorm (Complex.I • (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r) - D_loc i r')) := opNorm_hermPart_le _
      _ ≤ (C_81_right * C₀) * geom.g * |τ| := by
          rw [s8_opNorm_smul, Complex.norm_I, one_mul, hcomm_sc]
          exact hmvt
      _ ≤ C_σ * geom.g * |τ| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hg_nn) (abs_nonneg τ)

end D3Mirrors

end ThermalTriviality
