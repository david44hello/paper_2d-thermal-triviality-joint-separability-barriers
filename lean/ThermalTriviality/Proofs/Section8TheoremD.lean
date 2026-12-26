-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8Helpers

/-!
# Section 8.4: Theorem D(1) and Theorem D(2) — Exponential Joint Multi-Test Separability

Proves **Theorem D(2)** (`thm_D_2_proof`) and **Theorem D(1)** (`thm_D_1_proof`) uniformly over
all finite lattices `Λ ⊆ ℤ^D`, bounded local Hamiltonians `H`, admissible geometries `geom`,
arm canonical fields `A`, and bounded line-evolution products `F`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section TheoremD

set_option maxHeartbeats 6000000 in
/-- Theorem D(2) (Theorem 8.1, part (D2), uniform): `C, c > 0` depend ONLY on the fixed parameters
`(D, d, p, R_H, maxDeg, R_A, m_max, L_max, J_H, C_geom, C₀, J_A)` and hold uniformly over ALL
finite lattices `Λ`, bounded Hamiltonians `H`, admissible geometries `geom`
(`IsOrdinary c_star` or `IsWidening H_side C_geom`), single-arm canonical fields
`A = ∑_i A_i` supported on `K_i`, and invertible arm-product line evolutions `F` with `≤ m_max`
factors. -/
theorem thm_D_2_proof (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H C_geom C₀ J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hC₀ : 0 < C₀) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom)
    (h318 : GoILemma318Input) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (A_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ)
        (F_i : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        A.toMatrix = armEmbed geom A_U →
        A_U.IsHermitian →
        (∀ i, IsUnit (F_i i)) →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F_U := kronPi F_i
        let F_full := armEmbed geom F_U
        F_full = (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod →
        let ρ_U := armMarginal geom (gibbsState H.total)
        let ρ₀_U := F_U * ρ_U * F_Uᴴ
        ρ₀_U.trace = 1 →
        (ρ₀_U * NormedSpace.exp A_U).trace = 1 →
        min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW)) ≤
          C₀ * (A.normV + geom.g) →
        sepDistP ρ_U (F_Uᴴ * ((1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)) * F_U) ≤
          C * Real.exp (-(c * geom.g)) := by
  -- Extract uniform constants outside (Λ, H, geom, B, A, F)
  obtain ⟨C_p, hC_p, hLem318⟩ := h318.lem_3_18_pair p hp
  obtain ⟨c_star, C_doub, c_2, hc_star, hC_doub, hc_2, hDoubSep⟩ :=
    doubled_sep_of_admissible_product_filter D d p R_H maxDeg (m_max + 2) (p * L_max)
      J_H C_geom J_A hd hJA
      (s8_strProfile D d R_A) (fun _ hlam => s8_strProfile_pos D d R_A hd hlam)
      hLoc hGibbs
  obtain ⟨C_82, hC_82, hLem82⟩ :=
    lem_8_2_proof D d p R_H maxDeg R_A m_max L_max J_H c_star C_geom J_A
      hD hd hp hJH hc_star hCgeom hJA hLoc
  obtain ⟨c₀, hc₀, hLem83⟩ :=
    lem_8_3_variance_floor_proof D d p R_H maxDeg R_A m_max L_max J_H J_A
      hD hd hp hJH hJA hLoc
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  -- Case 1 (v > g) parameters: σ₁, s₁
  let σ₁ : ℝ := min 1 (c₀ / (16 * C_82 * (1 + 2 * C₀)))
  have hσ₁_pos : 0 < σ₁ := lt_min zero_lt_one (by positivity)
  have hσ₁_le1 : σ₁ ≤ 1 := min_le_left _ _
  obtain ⟨C_σ₁, hC_σ₁, h82_1⟩ := hLem82 σ₁ hσ₁_pos hσ₁_le1
  let s₁ : ℝ := min (1 / 4) (c₀ / (16 * C_σ₁))
  have hs₁_pos : 0 < s₁ := lt_min (by norm_num) (by positivity)
  have hs₁_le_quarter : s₁ ≤ 1 / 4 := min_le_left _ _
  let c_3 : ℝ := c₀ * s₁ / 4
  have hc_3 : 0 < c_3 := by positivity
  let B_1 : ℝ := max C_doub 1
  have hB_1_ge1 : 1 ≤ B_1 := le_max_right _ _
  let c_case1 : ℝ := min c_2 c_3 / (8 * (p : ℝ))
  let C_case1 : ℝ := C_p * B_1 ^ ((1 : ℝ) / (8 * (p : ℝ)))
  have hC_case1 : 0 < C_case1 := by positivity
  have hc_case1 : 0 < c_case1 := div_pos (lt_min hc_2 hc_3) (by positivity)
  -- Case 2 (v ≤ g) parameters: α, σ₂, s₂
  let α : ℝ := c_2 / (2 * (p : ℝ))
  have hα_pos : 0 < α := div_pos hc_2 (by positivity)
  let σ₂ : ℝ := min 1 (α / (4 * C_82 * (1 + 2 * C₀)))
  have hσ₂_pos : 0 < σ₂ := lt_min zero_lt_one (by positivity)
  have hσ₂_le1 : σ₂ ≤ 1 := min_le_left _ _
  obtain ⟨C_σ₂, hC_σ₂, h82_2⟩ := hLem82 σ₂ hσ₂_pos hσ₂_le1
  let s₂ : ℝ := min 1 (α / (4 * C_σ₂))
  have hs₂_pos : 0 < s₂ := lt_min zero_lt_one (by positivity)
  have hs₂_le1 : s₂ ≤ 1 := min_le_left _ _
  let C_case2 : ℝ := 2 * C_doub + 2 * Real.sqrt (2 * (p : ℝ)) * Real.exp C_σ₂
  let c_case2 : ℝ := min (c_2 / 2) (α * s₂ / 2)
  have hC_case2 : 0 < C_case2 := by positivity
  have hc_case2 : 0 < c_case2 := lt_min (by positivity) (by positivity)
  -- Final uniform (c_star, C, c)
  let C_out : ℝ := max C_case1 C_case2
  let c_out : ℝ := min c_case1 c_case2
  refine ⟨c_star, C_out, c_out, hc_star, lt_max_of_lt_left hC_case1,
    lt_min hc_case1 hc_case2, ?_⟩
  intro Λ H geom B A A_U F_i mF Fgens hHr hHs hHd hGeom hA_U hAU_herm hFi_unit hmF hFgens
    F_U F_full hF_prod ρ_U ρ₀_U hρ₀U_tr hZ1U_tr hMin_bd
  have : Nonempty (Config Λ d) := s8_config_nonempty hd Λ
  let α_U : Fin p → Type := fun i => Config (geom.U i) d
  have hH_herm : H.total.IsHermitian := s8_localHam_isHermitian H
  have hA_herm : A.toMatrix.IsHermitian := s8_armCanonicalField_isHermitian A
  have hv_nn : 0 ≤ A.normV := s8_armCanonicalField_normV_nonneg A
  have hg_pos : 0 < geom.g := by linarith [geom.hg]
  -- Simultaneous arm spectral representation of A_U and Q' (using opaque obtain to avoid whnf blowup)
  obtain ⟨A_Ui, hAUi_def⟩ :
      ∃ A_Ui : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ,
        ∀ i, A_Ui i = s8_armFieldLoc A i := ⟨fun i => s8_armFieldLoc A i, fun _ => rfl⟩
  have hAUi_herm : ∀ i, (A_Ui i).IsHermitian := fun i => by
    rw [hAUi_def i]; exact s8_armFieldLoc_isHermitian A i
  have hAU_sum : A_U = ∑ i : Fin p, s8_singleArmKron α_U i (A_Ui i) := by
    simp_rw [hAUi_def]; exact s8_armField_eq_sum_singleArm hd A hA_U
  obtain ⟨U_Ai, hUAi_ex⟩ := Classical.axiomOfChoice fun i : Fin p =>
    show ∃ U : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ,
      ∃ lam : Config (geom.U i) d → ℝ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ A_Ui i = s8_ud U lam from by
      obtain ⟨U, lam, h1, h2, h3, -, -⟩ := s8_spec (A_Ui i) (hAUi_herm i)
      exact ⟨U, lam, h1, h2, h3⟩
  obtain ⟨lam_Ai, hUAi_spec⟩ := Classical.axiomOfChoice hUAi_ex
  let U_prod : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ := kronPi U_Ai
  have hUprod1 : U_prod * U_prodᴴ = 1 := by
    dsimp only [U_prod]
    rw [kronPi_conjTranspose, kronPi_mul]
    have : (fun i => U_Ai i * (U_Ai i)ᴴ) = fun _ => 1 := funext fun i => (hUAi_spec i).1
    rw [this, kronPi_one]
  have hUprod2 : U_prodᴴ * U_prod = 1 := by
    dsimp only [U_prod]
    rw [kronPi_conjTranspose, kronPi_mul]
    have : (fun i => (U_Ai i)ᴴ * U_Ai i) = fun _ => 1 := funext fun i => (hUAi_spec i).2.1
    rw [this, kronPi_one]
  let Λ_A : (∀ i, α_U i) → ℝ := fun z => ∑ i : Fin p, lam_Ai i (z i)
  have hAU_ud : A_U = s8_ud U_prod Λ_A := by
    rw [hAU_sum]
    have hterm : ∀ i : Fin p, s8_singleArmKron α_U i (A_Ui i) =
        s8_ud U_prod (fun z => lam_Ai i (z i)) := fun i => by
      rw [(hUAi_spec i).2.2]
      exact s8_singleArmKron_ud U_Ai (fun k => (hUAi_spec k).1) i (lam_Ai i)
    simp_rw [hterm]
    exact s8_ud_finset_sum U_prod Finset.univ (fun i z => lam_Ai i (z i))
  let Q' : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    (1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)
  have hQ'_ud : Q' = s8_ud U_prod (fun z => (1 + Real.exp (Λ_A z)) / 2) := by
    dsimp only [Q']
    have h1_ud : (1 : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ) = s8_ud U_prod (fun _ => 1) := by
      simpa using (s8_ud_const hUprod1 1).symm
    have hexp_ud : NormedSpace.exp A_U = s8_ud U_prod (fun z => Real.exp (Λ_A z)) := by
      rw [hAU_ud, s8_exp_ud hUprod1 hUprod2]
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    have h1_add : 1 + NormedSpace.exp A_U =
        s8_ud U_prod (fun _ => 1) + s8_ud U_prod (fun z => Real.exp (Λ_A z)) := by
      rw [← h1_ud, hexp_ud]
    rw [h1_add, s8_ud_add, hhalf, s8_ud_smul]
    congr 1; funext z; ring
  have hQ'_pd : Q'.PosDef := by
    rw [hQ'_ud]
    exact s8_ud_pd hUprod1 fun z => by positivity
  -- Polar reduction from ρ_U to ρ₀_U
  rw [polar_reduction_sepDistP ρ_U Q' F_i hFi_unit hQ'_pd]
  -- Relate full-lattice ρ₀ and tiltedmarginals to ρ₀_U
  let Ω : Matrix (Config Λ d) (Config Λ d) ℂ := psdSqrt (gibbsState H.total)
  let ρ₀ : Matrix (Config Λ d) (Config Λ d) ℂ := F_full * gibbsState H.total * F_fullᴴ
  have hgibbs_state : IsState (gibbsState H.total) := s8_gibbsState_isState hH_herm
  have hΩ_herm : Ω.IsHermitian := by
    dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hΩ_sq : Ω * Ω = gibbsState H.total := by
    dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]
    exact CFC.sqrt_mul_sqrt_self _ hgibbs_state.1.nonneg
  have hρ₀_marg : armMarginal geom ρ₀ = ρ₀_U := by
    dsimp only [ρ₀, F_full, ρ₀_U, ρ_U]
    rw [s8_armEmbed_conjTranspose, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
  have hρ₀_psd : ρ₀.PosSemidef := hgibbs_state.1.mul_mul_conjTranspose_same F_full
  have hρ₀_tr : ρ₀.trace = 1 := by
    rw [← s8_armMarginal_trace geom ρ₀, hρ₀_marg, hρ₀U_tr]
  have hρ₀U_state : IsState ρ₀_U :=
    ⟨by rw [← hρ₀_marg]; exact s8_armMarginal_posSemidef geom hρ₀_psd, hρ₀U_tr⟩
  have hexpA_embed : ∀ c : ℂ,
      NormedSpace.exp (c • A.toMatrix) = armEmbed geom (NormedSpace.exp (c • A_U)) := fun c => by
    rw [hA_U, ← s8_armEmbed_smul, s8_armEmbed_exp_smul_herm geom hAU_herm c]
  have hZ1_tr : (ρ₀ * NormedSpace.exp A.toMatrix).trace = 1 := by
    have h1 : NormedSpace.exp A.toMatrix = armEmbed geom (NormedSpace.exp A_U) := by
      simpa using hexpA_embed 1
    rw [h1, ← s8_armMarginal_trace geom, s8_armMarginal_mul_armEmbed, hρ₀_marg, hZ1U_tr]
  -- Doubled-arm separability at a = 0 (Ψ₀ = F_full * Ω) and a = 1 (Ψ₁ = e^{A/2} * F_full * Ω)
  let Ψ₀ : Matrix (Config Λ d) (Config Λ d) ℂ := F_full * Ω
  let Ψ₁ : Matrix (Config Λ d) (Config Λ d) ℂ :=
    NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) * F_full * Ω
  have hΨ₀_mul_star : Ψ₀ * Ψ₀ᴴ = ρ₀ := by
    dsimp only [Ψ₀, ρ₀]
    simp only [conjTranspose_mul, hΩ_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ω Ω F_fullᴴ, hΩ_sq]
  have hΨ₁_mul_star : Ψ₁ * Ψ₁ᴴ =
      NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) * ρ₀ *
        NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) := by
    have hexp_half_herm : (NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix)).IsHermitian := by
      simpa using s8_exp_real_smul_herm hA_herm (1 / 2)
    have hΨ₁_eq : Ψ₁ = NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) * Ψ₀ := by
      dsimp only [Ψ₁, Ψ₀]; simp only [Matrix.mul_assoc]
    rw [hΨ₁_eq, conjTranspose_mul, hexp_half_herm.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ψ₀ Ψ₀ᴴ, hΨ₀_mul_star]
    simp only [Matrix.mul_assoc]
  have hΨ₀_sq : hsNorm Ψ₀ ^ 2 = 1 := by
    rw [s8_hsNorm_sq, trace_mul_comm, hΨ₀_mul_star, hρ₀_tr]; simp
  have hΨ₁_sq : hsNorm Ψ₁ ^ 2 = 1 := by
    rw [s8_hsNorm_sq, trace_mul_comm, hΨ₁_mul_star, trace_mul_cycle,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    have hhalf_add : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    rw [hhalf_add, one_smul, trace_mul_comm, hZ1_tr]; simp
  obtain ⟨F_K, hFK_unit, hFK_eq⟩ := s8_fgens_prod_eq_armEmbedK hp geom Fgens hFgens
  have hFfull_K : F_full = armEmbedK geom (kronPi F_K) := hF_prod.trans hFK_eq
  have hG0_adm : IsAdmissibleLineEvol geom (m_max + 2) (p * L_max)
      (s8_strProfile D d R_A) J_A (armEmbedK geom (kronPi F_K)) := by
    rw [← hFfull_K, hF_prod]
    exact s8_isAdmissibleLineEvol_F geom Fgens (by omega)
      (Nat.le_mul_of_pos_left L_max (by omega)) hJA le_rfl hFgens
  obtain ⟨σ₀_plus, hσ₀_plus_mem, hσ₀_plus_bd⟩ :=
    hDoubSep H geom F_K hHr hHs hHd hGeom hFK_unit hG0_adm
      (by change hsNorm (armEmbedK geom (kronPi F_K) * Ω) ^ 2 = 1; rw [← hFfull_K]; exact hΨ₀_sq)
  have hσ₀_plus_bd' :
      traceNorm (doubledArmMarginalPlus geom Ψ₀ - σ₀_plus) ≤
        C_doub * Real.exp (-(c_2 * geom.g)) := by
    dsimp only [Ψ₀]; rw [hFfull_K]; exact hσ₀_plus_bd
  obtain ⟨A_K, hAK_unit, hAK_eq⟩ :=
    s8_armComb_exp_eq_armEmbedK hp geom (fun _ : Fin 1 => A) (fun _ => (1 / 2 : ℂ)) 0
  have hAK_eq' : NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) = armEmbedK geom (kronPi A_K) := by
    simpa using hAK_eq
  let G1_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    fun i => A_K i * F_K i
  have hG1_eq : NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) * F_full =
      armEmbedK geom (kronPi G1_K) := by
    rw [hAK_eq', hFfull_K, ← s8_armEmbedK_mul, kronPi_mul]
  have hG1_adm : IsAdmissibleLineEvol geom (m_max + 2) (p * L_max)
      (s8_strProfile D d R_A) J_A (armEmbedK geom (kronPi G1_K)) := by
    rw [← hG1_eq, hF_prod]
    have hcomb := s8_isAdmissibleLineEvol_cons_armComb (m_tot := m_max + 2) (L_evol := p * L_max)
      (J_evol := J_A) geom (fun _ : Fin 1 => A) (fun _ => (1 / 2 : ℂ)) 0 Fgens
      (by omega) (Nat.le_mul_of_pos_left L_max (by omega)) (by simp) hJA le_rfl
      (fun _ => by
        have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        rw [hn]; linarith)
      hFgens
    simpa using hcomb
  obtain ⟨σ₁_plus, hσ₁_plus_mem, hσ₁_plus_bd⟩ :=
    hDoubSep H geom G1_K hHr hHs hHd hGeom (fun i => (hAK_unit i).mul (hFK_unit i)) hG1_adm
      (by change hsNorm (armEmbedK geom (kronPi G1_K) * Ω) ^ 2 = 1; rw [← hG1_eq]; exact hΨ₁_sq)
  have hσ₁_plus_bd' :
      traceNorm (doubledArmMarginalPlus geom Ψ₁ - σ₁_plus) ≤
        C_doub * Real.exp (-(c_2 * geom.g)) := by
    dsimp only [Ψ₁]; rw [hG1_eq]; exact hσ₁_plus_bd
  -- Split into Case 1 (geom.g < A.normV) and Case 2 (A.normV ≤ geom.g)
  by_cases hv_gt : geom.g < A.normV
  · -- CASE 1: A.normV > geom.g
    obtain ⟨D_star, hD_herm, hD_bd, -⟩ :=
      h82_1 H geom B A (Sum.inl ()) mF Fgens hHr hHs hHd hGeom hmF hFgens
    have hZ_props := s8_tiltedZ_pos_and_log_le ρ₀ A.toMatrix hρ₀_psd hρ₀_tr hA_herm
    have hZ_pos : ∀ τ : ℝ, 0 < tiltedZ ρ₀ A.toMatrix τ := hZ_props.1
    have hZ_upper : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        tiltedZ ρ₀ A.toMatrix t ≤ Real.exp (-(c₀ * A.normV / 2) * t * (1 - t)) := by
      refine hZ_props.2 hZ1_tr (mul_nonneg hc₀.le hv_nn) (fun τ hτ0 hτ1 => ?_)
      have h83_app := hLem83 H geom B A mF Fgens hHr hHs hHd hmF hFgens
      have h83_τ : deriv (deriv (fun x => Real.log (tiltedZ ρ₀ A.toMatrix x))) τ =
            stateVar (tiltedGamma ρ₀ A.toMatrix F_full Ω τ) A.toMatrix ∧
          c₀ * A.normV ≤ stateVar (tiltedGamma ρ₀ A.toMatrix F_full Ω τ) A.toMatrix := by
        simpa only [← hF_prod] using h83_app τ hτ0 hτ1
      linarith [h83_τ.1, h83_τ.2]
    -- Bound hsNorm (Ψ₀ * e^{s₁ D_star}) and hsNorm (Ψ₁ * e^{-s₁ D_star})
    have hs₁_abs : |s₁| ≤ 1 := by
      rw [abs_of_pos hs₁_pos]; linarith [hs₁_le_quarter]
    have hs₁_neg_abs : |-s₁| ≤ 1 := by
      rw [abs_neg]; exact hs₁_abs
    have hΨ₀_shift : Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star) =
        ((Real.sqrt (tiltedZ ρ₀ A.toMatrix (2 * s₁)) : ℝ) : ℂ) •
          (NormedSpace.exp (((-s₁ : ℝ) : ℂ) • A.toMatrix) *
            tiltedPsi ρ₀ A.toMatrix F_full Ω (2 * s₁) *
            NormedSpace.exp (((-(-s₁) : ℝ) : ℂ) • D_star)) := by
      unfold tiltedPsi tiltedJ
      have hZ2s := hZ_pos (2 * s₁)
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hZ2s).ne', Complex.ofReal_one, one_smul, neg_neg]
      have hcancel : NormedSpace.exp (((-s₁ : ℝ) : ℂ) • A.toMatrix) *
          NormedSpace.exp ((((2 * s₁ / 2 : ℝ) : ℂ) • A.toMatrix)) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _
          (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
        have h0 : ((-s₁ : ℝ) : ℂ) + (((2 * s₁ / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
        rw [h0, zero_smul, NormedSpace.exp_zero]
      dsimp only [Ψ₀]
      calc F_full * Ω * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star)
          = 1 * F_full * Ω * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star) := by rw [Matrix.one_mul]
        _ = (NormedSpace.exp (((-s₁ : ℝ) : ℂ) • A.toMatrix) *
              NormedSpace.exp ((((2 * s₁ / 2 : ℝ) : ℂ) • A.toMatrix))) *
              F_full * Ω * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star) := by rw [hcancel]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hΨ₁_shift : Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star) =
        ((Real.sqrt (tiltedZ ρ₀ A.toMatrix (1 - 2 * s₁)) : ℝ) : ℂ) •
          (NormedSpace.exp (((s₁ : ℝ) : ℂ) • A.toMatrix) *
            tiltedPsi ρ₀ A.toMatrix F_full Ω (1 - 2 * s₁) *
            NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star)) := by
      unfold tiltedPsi tiltedJ
      have hZ12s := hZ_pos (1 - 2 * s₁)
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hZ12s).ne', Complex.ofReal_one, one_smul]
      have hcomb_exp : NormedSpace.exp (((s₁ : ℝ) : ℂ) • A.toMatrix) *
          NormedSpace.exp (((((1 - 2 * s₁) / 2 : ℝ) : ℂ) • A.toMatrix)) =
          NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) := by
        rw [← Matrix.exp_add_of_commute _ _
          (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
        congr 2; push_cast; ring
      dsimp only [Ψ₁]
      rw [← hcomb_exp]
      simp only [Matrix.mul_assoc]
    let E_82 : ℝ :=
      C_82 * σ₁ * (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
        s₁ + C_σ₁ * A.normV * s₁ ^ 2
    have hhs0_bd : hsNorm (Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star)) ≤
        Real.sqrt (tiltedZ ρ₀ A.toMatrix (2 * s₁)) * Real.exp E_82 := by
      rw [hΨ₀_shift, s8_hsNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h := hD_bd (2 * s₁) (-s₁) (by linarith) (by linarith) hs₁_neg_abs
      rw [abs_neg, abs_of_pos hs₁_pos, neg_sq] at h
      simpa only [← hF_prod, E_82] using h
    have hhs1_bd : hsNorm (Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star)) ≤
        Real.sqrt (tiltedZ ρ₀ A.toMatrix (1 - 2 * s₁)) * Real.exp E_82 := by
      rw [hΨ₁_shift, s8_hsNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h := hD_bd (1 - 2 * s₁) s₁ (by linarith) (by linarith) hs₁_abs
      rw [abs_of_pos hs₁_pos] at h
      simpa only [← hF_prod, E_82] using h
    have hρ₀_exp_half : ρ₀ * NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix) =
        (Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star)) *
          (Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star))ᴴ := by
      have hD_exp_herm : (NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star)).IsHermitian :=
        s8_exp_real_smul_herm hD_herm (-s₁)
      have hA_exp_herm : (NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix)).IsHermitian := by
        simpa using s8_exp_real_smul_herm hA_herm (1 / 2)
      have hD_cancel : NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star) *
          NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _
          (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
        simp [NormedSpace.exp_zero]
      dsimp only [Ψ₁]
      simp only [conjTranspose_mul, hD_exp_herm.eq, hA_exp_herm.eq, hΩ_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star))
        (NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star)), hD_cancel, Matrix.one_mul]
      dsimp only [Ψ₀, ρ₀]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ω Ω, hΩ_sq]
    let μ : ℝ := traceNorm (ρ₀_U * NormedSpace.exp ((1 / 2 : ℂ) • A_U))
    have hμ_bd : μ ≤ Real.exp (-(c_3 * geom.g)) := by
      have hmarg_half : ρ₀_U * NormedSpace.exp ((1 / 2 : ℂ) • A_U) =
          armMarginal geom (ρ₀ * NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix)) := by
        rw [hexpA_embed (1 / 2 : ℂ), s8_armMarginal_mul_armEmbed, hρ₀_marg]
      have hZ2s_bd : Real.sqrt (tiltedZ ρ₀ A.toMatrix (2 * s₁)) ≤
          Real.exp (-(c₀ * A.normV * s₁ / 4)) := by
        have h1 := hZ_upper (2 * s₁) (by linarith [hs₁_pos]) (by linarith [hs₁_le_quarter])
        have hexp_le : -(c₀ * A.normV / 2) * (2 * s₁) * (1 - 2 * s₁) ≤
            -(c₀ * A.normV * s₁ / 2) := by
          have h12s : (1 / 2 : ℝ) ≤ 1 - 2 * s₁ := by linarith [hs₁_le_quarter]
          have hc₀v : 0 ≤ c₀ * A.normV * s₁ := mul_nonneg (mul_nonneg hc₀.le hv_nn) hs₁_pos.le
          nlinarith
        have h2 := h1.trans (Real.exp_le_exp.mpr hexp_le)
        calc Real.sqrt (tiltedZ ρ₀ A.toMatrix (2 * s₁))
            ≤ Real.sqrt (Real.exp (-(c₀ * A.normV * s₁ / 2))) := Real.sqrt_le_sqrt h2
          _ = Real.exp (-(c₀ * A.normV * s₁ / 4)) := by
              have : -(c₀ * A.normV * s₁ / 2) =
                  -(c₀ * A.normV * s₁ / 4) + -(c₀ * A.normV * s₁ / 4) := by ring
              rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      have hZ12s_bd : Real.sqrt (tiltedZ ρ₀ A.toMatrix (1 - 2 * s₁)) ≤
          Real.exp (-(c₀ * A.normV * s₁ / 4)) := by
        have h1 := hZ_upper (1 - 2 * s₁) (by linarith [hs₁_le_quarter]) (by linarith [hs₁_pos])
        have hexp_le : -(c₀ * A.normV / 2) * (1 - 2 * s₁) * (1 - (1 - 2 * s₁)) ≤
            -(c₀ * A.normV * s₁ / 2) := by
          have h12s : (1 / 2 : ℝ) ≤ 1 - 2 * s₁ := by linarith [hs₁_le_quarter]
          have hc₀v : 0 ≤ c₀ * A.normV * s₁ := mul_nonneg (mul_nonneg hc₀.le hv_nn) hs₁_pos.le
          nlinarith
        have h2 := h1.trans (Real.exp_le_exp.mpr hexp_le)
        calc Real.sqrt (tiltedZ ρ₀ A.toMatrix (1 - 2 * s₁))
            ≤ Real.sqrt (Real.exp (-(c₀ * A.normV * s₁ / 2))) := Real.sqrt_le_sqrt h2
          _ = Real.exp (-(c₀ * A.normV * s₁ / 4)) := by
              have : -(c₀ * A.normV * s₁ / 2) =
                  -(c₀ * A.normV * s₁ / 4) + -(c₀ * A.normV * s₁ / 4) := by ring
              rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      have hE_bd : 2 * E_82 ≤ (c₀ / 4) * A.normV * s₁ := by
        have hmin_v : A.normV +
            min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW)) ≤
            (1 + 2 * C₀) * A.normV := by
          nlinarith [hMin_bd, hv_gt, hC₀]
        have hσ₁_term : 2 * C_82 * σ₁ * (1 + 2 * C₀) ≤ c₀ / 8 := by
          have hle : σ₁ ≤ c₀ / (16 * C_82 * (1 + 2 * C₀)) := min_le_right _ _
          calc 2 * C_82 * σ₁ * (1 + 2 * C₀)
              ≤ 2 * C_82 * (c₀ / (16 * C_82 * (1 + 2 * C₀))) * (1 + 2 * C₀) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
            _ = c₀ / 8 := by field_simp [hC_82.ne', (show (1 + 2 * C₀) ≠ 0 by positivity)]; ring
        have hs₁_term : 2 * C_σ₁ * s₁ ≤ c₀ / 8 := by
          have hle : s₁ ≤ c₀ / (16 * C_σ₁) := min_le_right _ _
          calc 2 * C_σ₁ * s₁ ≤ 2 * C_σ₁ * (c₀ / (16 * C_σ₁)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = c₀ / 8 := by field_simp [hC_σ₁.ne']; ring
        dsimp only [E_82]
        have h1 : 2 * (C_82 * σ₁ *
            (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) * s₁) ≤
            (c₀ / 8) * A.normV * s₁ := by
          have ha : C_82 * σ₁ *
              (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) ≤
              C_82 * σ₁ * ((1 + 2 * C₀) * A.normV) :=
            mul_le_mul_of_nonneg_left hmin_v (by positivity)
          have hb := mul_le_mul_of_nonneg_right hσ₁_term (mul_nonneg hv_nn hs₁_pos.le)
          nlinarith [hs₁_pos, hv_nn, ha, hb]
        have h2 : 2 * (C_σ₁ * A.normV * s₁ ^ 2) ≤ (c₀ / 8) * A.normV * s₁ := by
          calc 2 * (C_σ₁ * A.normV * s₁ ^ 2)
              = (2 * C_σ₁ * s₁) * (A.normV * s₁) := by ring
            _ ≤ (c₀ / 8) * (A.normV * s₁) :=
                mul_le_mul_of_nonneg_right hs₁_term (mul_nonneg hv_nn hs₁_pos.le)
            _ = (c₀ / 8) * A.normV * s₁ := by ring
        linarith
      dsimp only [μ]
      rw [hmarg_half]
      calc traceNorm (armMarginal geom (ρ₀ * NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix)))
          ≤ traceNorm (ρ₀ * NormedSpace.exp ((1 / 2 : ℂ) • A.toMatrix)) :=
            s8_armMarginal_traceNorm_le geom _
        _ = traceNorm ((Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star)) *
              (Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star))ᴴ) := by rw [hρ₀_exp_half]
        _ ≤ hsNorm (Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star)) *
              hsNorm (Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star)) := by
            have h := s8_traceNorm_mul_le_hsNorm
              (Ψ₀ * NormedSpace.exp (((s₁ : ℝ) : ℂ) • D_star))
              (Ψ₁ * NormedSpace.exp (((-s₁ : ℝ) : ℂ) • D_star))ᴴ
            rwa [s8_hsNorm_conjTranspose] at h
        _ ≤ (Real.sqrt (tiltedZ ρ₀ A.toMatrix (2 * s₁)) * Real.exp E_82) *
              (Real.sqrt (tiltedZ ρ₀ A.toMatrix (1 - 2 * s₁)) * Real.exp E_82) :=
            mul_le_mul hhs0_bd hhs1_bd (s8_hsNorm_nonneg _) (by positivity)
        _ ≤ (Real.exp (-(c₀ * A.normV * s₁ / 4)) * Real.exp E_82) *
              (Real.exp (-(c₀ * A.normV * s₁ / 4)) * Real.exp E_82) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right hZ2s_bd (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_right hZ12s_bd (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = Real.exp (-(c₀ * A.normV * s₁ / 2) + 2 * E_82) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(c_3 * geom.g)) := by
            apply Real.exp_le_exp.mpr
            dsimp only [c_3]
            have hgv : c₀ * s₁ * geom.g < c₀ * s₁ * A.normV :=
              mul_lt_mul_of_pos_left hv_gt (mul_pos hc₀ hs₁_pos)
            linarith [hE_bd, hgv]
    -- Apply Lemma 3.18 (`hLem318`)
    let η : ℝ := C_doub * Real.exp (-(c_2 * geom.g))
    have hη_nn : 0 ≤ η := by positivity
    have hμ_nn : 0 ≤ μ := s8_traceNorm_nonneg _
    have hσ₀_U : ∃ σ₀ ∈ SepStateP α_U, traceNorm (ρ₀_U - σ₀) ≤ η := by
      refine ⟨s8_traceDoubledPlusToU geom σ₀_plus,
        s8_traceDoubledPlusToU_sepStateP geom hσ₀_plus_mem, ?_⟩
      have hm : ρ₀_U = s8_traceDoubledPlusToU geom (doubledArmMarginalPlus geom Ψ₀) := by
        rw [s8_traceDoubledPlusToU_doubledArmMarginalPlus, hΨ₀_mul_star, hρ₀_marg]
      rw [hm, ← s8_traceDoubledPlusToU_sub]
      exact (s8_traceDoubledPlusToU_traceNorm_le geom _).trans hσ₀_plus_bd'
    have hσ₁_U : ∃ σ₁ ∈ SepStateP α_U,
        traceNorm (NormedSpace.exp ((1 / 2 : ℂ) • A_U) * ρ₀_U *
          NormedSpace.exp ((1 / 2 : ℂ) • A_U) - σ₁) ≤ η := by
      refine ⟨s8_traceDoubledPlusToU geom σ₁_plus,
        s8_traceDoubledPlusToU_sepStateP geom hσ₁_plus_mem, ?_⟩
      have hm : NormedSpace.exp ((1 / 2 : ℂ) • A_U) * ρ₀_U *
          NormedSpace.exp ((1 / 2 : ℂ) • A_U) =
          s8_traceDoubledPlusToU geom (doubledArmMarginalPlus geom Ψ₁) := by
        rw [s8_traceDoubledPlusToU_doubledArmMarginalPlus, hΨ₁_mul_star,
          hexpA_embed (1 / 2 : ℂ), s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul,
          hρ₀_marg]
      rw [hm, ← s8_traceDoubledPlusToU_sub]
      exact (s8_traceDoubledPlusToU_traceNorm_le geom _).trans hσ₁_plus_bd'
    have hexpAU_prod : NormedSpace.exp A_U = kronPi (fun i => NormedSpace.exp (A_Ui i)) := by
      have h := s8_exp_sum_singleArmKron α_U A_Ui hAUi_herm 1
      simpa [← hAU_sum] using h
    have h318_bd := hLem318 ρ₀_U A_U A_Ui η μ hρ₀U_state hAU_herm hAUi_herm hexpAU_prod
      hZ1U_tr hη_nn hμ_nn hσ₀_U hσ₁_U le_rfl
    have hmax_bd : max η μ ≤ B_1 * Real.exp (-(min c_2 c_3 * geom.g)) := by
      apply max_le
      · calc η = C_doub * Real.exp (-(c_2 * geom.g)) := rfl
          _ ≤ B_1 * Real.exp (-(min c_2 c_3 * geom.g)) :=
              mul_le_mul (le_max_left _ _)
                (Real.exp_le_exp.mpr (by nlinarith [min_le_left c_2 c_3, hg_pos]))
                (Real.exp_pos _).le (by linarith [hB_1_ge1])
      · calc μ ≤ 1 * Real.exp (-(c_3 * geom.g)) := by simpa using hμ_bd
          _ ≤ B_1 * Real.exp (-(min c_2 c_3 * geom.g)) :=
              mul_le_mul hB_1_ge1
                (Real.exp_le_exp.mpr (by nlinarith [min_le_right c_2 c_3, hg_pos]))
                (Real.exp_pos _).le (by linarith [hB_1_ge1])
    let exp_p : ℝ := (1 : ℝ) / (8 * (p : ℝ))
    have hexp_p_nn : 0 ≤ exp_p := by positivity
    calc sepDistP ρ₀_U Q'
        ≤ C_p * (max η μ) ^ exp_p := h318_bd
      _ ≤ C_p * (B_1 * Real.exp (-(min c_2 c_3 * geom.g))) ^ exp_p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_max_of_le_left hη_nn) hmax_bd hexp_p_nn) hC_p.le
      _ = C_case1 * Real.exp (-(c_case1 * geom.g)) := by
          rw [Real.mul_rpow (by linarith [hB_1_ge1]) (Real.exp_pos _).le, ← Real.exp_mul]
          dsimp only [C_case1, c_case1, exp_p]
          ring_nf
      _ ≤ C_out * Real.exp (-(c_out * geom.g)) :=
          mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.mpr (by nlinarith [min_le_left c_case1 c_case2, hg_pos]))
            (Real.exp_pos _).le (lt_max_of_lt_left hC_case1).le
  · -- CASE 2: A.normV ≤ geom.g
    have hv_le : A.normV ≤ geom.g := not_lt.mp hv_gt
    -- Extract localized Hermitian thermal mirror D_loc i on geom.Uplus i for each arm i
    have hDloc_exists : ∀ i : Fin p,
        ∃ D_loc : Matrix (Config Λ d) (Config Λ d) ℂ,
          D_loc.IsHermitian ∧ SupportedOn (geom.Uplus i) D_loc ∧
          ∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → |s| ≤ 1 →
            hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • (A.arm i).toMatrix) *
              tiltedPsi ρ₀ A.toMatrix F_full Ω t *
              NormedSpace.exp (((-s : ℝ) : ℂ) • D_loc)) ≤
              Real.exp (C_82 * σ₂ *
                (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
                |s| + C_σ₂ * A.normV * s ^ 2 + C_σ₂ * Real.exp (-geom.g) * |s|) := by
      intro i
      obtain ⟨_, _, _, hloc⟩ :=
        h82_2 H geom B A (Sum.inr i) mF Fgens hHr hHs hHd hGeom hmF hFgens
      obtain ⟨D_loc, hDh, hDs, hDbd⟩ := hloc i rfl
      refine ⟨D_loc, hDh, hDs, fun t s ht0 ht1 hs => ?_⟩
      simpa only [← hF_prod] using hDbd t s ht0 ht1 hs
    obtain ⟨D_loc, hDloc_spec⟩ := Classical.axiomOfChoice hDloc_exists
    let α_plus : Fin p → Type := fun i => Config (geom.Uplus i) d
    obtain ⟨D_plus, hDplus_both⟩ := Classical.axiomOfChoice fun i : Fin p =>
      show ∃ D_p : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ,
          D_loc i = armEmbedPlus geom (s8_singleArmKron α_plus i D_p) ∧ D_p.IsHermitian from by
        obtain ⟨D_p, h1, h2⟩ := s8_extract_uplus geom i (hDloc_spec i).2.1
        exact ⟨D_p, h1, h2 hd (hDloc_spec i).1⟩
    have hDplus_eq : ∀ i,
        D_loc i = armEmbedPlus geom (s8_singleArmKron α_plus i (D_plus i)) :=
      fun i => (hDplus_both i).1
    have hDplus_herm : ∀ i, (D_plus i).IsHermitian :=
      fun i => (hDplus_both i).2
    -- Spectral decomposition of D_plus i on Config (geom.Uplus i) d (opaque obtain)
    obtain ⟨V_Di, hVDi_ex⟩ := Classical.axiomOfChoice fun i : Fin p =>
      show ∃ V : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ,
        ∃ eig : Config (geom.Uplus i) d → ℝ,
          V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ D_plus i = s8_ud V eig from by
        obtain ⟨V, eig, h1, h2, h3, -, -⟩ := s8_spec (D_plus i) (hDplus_herm i)
        exact ⟨V, eig, h1, h2, h3⟩
    obtain ⟨eig_Di, hVDi_spec⟩ := Classical.axiomOfChoice hVDi_ex
    let eproj : ∀ i : Fin p, Config (geom.Uplus i) d →
        Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
      fun i m_i => s8_ud (V_Di i) (fun q => if q = m_i then 1 else 0)
    have heproj_herm : ∀ i m_i, (eproj i m_i).IsHermitian :=
      fun i m_i => s8_ud_conjTranspose (V_Di i) _
    have heproj_idem : ∀ i m_i, eproj i m_i * eproj i m_i = eproj i m_i := fun i m_i => by
      dsimp only [eproj]
      rw [s8_ud_mul (hVDi_spec i).2.1]
      congr 1; funext q; by_cases hq : q = m_i <;> simp [hq]
    have heproj_sum : ∀ i, ∑ m_i : Config (geom.Uplus i) d, eproj i m_i = 1 := fun i => by
      dsimp only [eproj]
      rw [s8_ud_finset_sum]
      have h1 : (fun q : Config (geom.Uplus i) d =>
          ∑ m_i : Config (geom.Uplus i) d, if q = m_i then (1 : ℝ) else 0) = fun _ => 1 := by
        funext q; simp
      rw [h1, s8_ud_const (hVDi_spec i).1 1, Complex.ofReal_one, one_smul]
    have heproj_exp : ∀ (i : Fin p) (c : ℝ),
        (∑ m_i : Config (geom.Uplus i) d,
          ((Real.exp (c * eig_Di i m_i) : ℝ) : ℂ) • eproj i m_i) =
        NormedSpace.exp (((c : ℝ) : ℂ) • D_plus i) := fun i c => by
      dsimp only [eproj]
      simp_rw [s8_ud_smul]
      rw [s8_ud_finset_sum, (hVDi_spec i).2.2, s8_ud_smul,
        s8_exp_ud (hVDi_spec i).1 (hVDi_spec i).2.1]
      congr 1; funext q
      rw [Finset.sum_eq_single q]
      · simp
      · intro m_i _ hm; simp [Ne.symm hm]
      · intro h; exact absurd (Finset.mem_univ q) h
    -- Reference-arm projective instrument K_m and physical outcomes ω_m, σ_{0,m}, σ_{1,m}
    let E_full : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (Config Λ d) (Config Λ d) ℂ :=
      fun m => armEmbedPlus geom (kronPi fun i => eproj i (m i))
    have hEfull_herm : ∀ m, (E_full m).IsHermitian := fun m => by
      dsimp only [E_full]; unfold Matrix.IsHermitian
      rw [s8_armEmbedPlus_conjTranspose, kronPi_conjTranspose]
      congr 2; funext i; exact (heproj_herm i (m i)).eq
    have hEfull_idem : ∀ m, E_full m * E_full m = E_full m := fun m => by
      dsimp only [E_full]
      rw [← s8_armEmbedPlus_mul, kronPi_mul]
      congr 2; funext i; exact heproj_idem i (m i)
    have hEfull_psd : ∀ m, (E_full m).PosSemidef := fun m => by
      have h : E_full m = (E_full m)ᴴ * E_full m := by
        rw [(hEfull_herm m).eq, hEfull_idem m]
      rw [h]; exact posSemidef_conjTranspose_mul_self _
    have hEfull_sum : ∑ m : ∀ i : Fin p, Config (geom.Uplus i) d, E_full m = 1 := by
      dsimp only [E_full]
      rw [← s8_armEmbedPlus_finset_sum]
      have hprod : (∑ m : ∀ i : Fin p, Config (geom.Uplus i) d,
          kronPi fun i => eproj i (m i)) =
          kronPi (fun i => ∑ m_i : Config (geom.Uplus i) d, eproj i m_i) := by
        ext x y; simp only [Matrix.sum_apply, kronPi]
        exact (Fintype.prod_sum fun i m_i => eproj i m_i (x i) (y i)).symm
      rw [hprod]
      have : (fun i => ∑ m_i, eproj i m_i) = fun _ => 1 := funext heproj_sum
      rw [this, kronPi_one, s8_armEmbedPlus_one]
    let K_m : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
               (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
      fun m => kronPi fun i =>
        (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ (eproj i (m i))ᵀ
    let ω_m : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      fun m => armMarginal geom (Ψ₀ * E_full m * Ψ₀ᴴ)
    let ω1_m : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      fun m => NormedSpace.exp ((1 / 2 : ℂ) • A_U) * ω_m m *
        NormedSpace.exp ((1 / 2 : ℂ) • A_U)
    have hω_psd : ∀ m, (ω_m m).PosSemidef := fun m =>
      s8_armMarginal_posSemidef geom ((hEfull_psd m).mul_mul_conjTranspose_same Ψ₀)
    have hω_sum : ∑ m, ω_m m = ρ₀_U := by
      dsimp only [ω_m]
      rw [← s8_armMarginal_finset_sum]
      have : (∑ m, Ψ₀ * E_full m * Ψ₀ᴴ) = Ψ₀ * (∑ m, E_full m) * Ψ₀ᴴ := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, hEfull_sum, Matrix.mul_one, hΨ₀_mul_star, hρ₀_marg]
    have hΦ_Ψ₀ : ∀ m,
        s8_traceDoubledPlusToU geom (K_m m * doubledArmMarginalPlus geom Ψ₀ * (K_m m)ᴴ) =
          ω_m m := fun m => by
      have h1 := s8_doubledArmMarginalPlus_mul geom Ψ₀ (fun _ => 1) (fun i => eproj i (m i))
      rw [kronPi_one, s8_armEmbedPlus_one, Matrix.one_mul] at h1
      change s8_traceDoubledPlusToU geom
          (kronPi (fun i => (1 : Matrix _ _ ℂ) ⊗ₖ (eproj i (m i))ᵀ) *
            doubledArmMarginalPlus geom Ψ₀ *
            (kronPi (fun i => (1 : Matrix _ _ ℂ) ⊗ₖ (eproj i (m i))ᵀ))ᴴ) =
        armMarginal geom (Ψ₀ * E_full m * Ψ₀ᴴ)
      rw [← h1, s8_traceDoubledPlusToU_doubledArmMarginalPlus]
      change armMarginal geom ((Ψ₀ * E_full m) * (Ψ₀ * E_full m)ᴴ) =
        armMarginal geom (Ψ₀ * E_full m * Ψ₀ᴴ)
      congr 1
      simp only [conjTranspose_mul, (hEfull_herm m).eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (E_full m) (E_full m) Ψ₀ᴴ, hEfull_idem m]
    have hΦ_Ψ₁ : ∀ m,
        s8_traceDoubledPlusToU geom (K_m m * doubledArmMarginalPlus geom Ψ₁ * (K_m m)ᴴ) =
          ω1_m m := fun m => by
      have h1 := s8_doubledArmMarginalPlus_mul geom Ψ₁ (fun _ => 1) (fun i => eproj i (m i))
      rw [kronPi_one, s8_armEmbedPlus_one, Matrix.one_mul] at h1
      dsimp only [K_m, ω1_m, ω_m, E_full]
      rw [← h1, s8_traceDoubledPlusToU_doubledArmMarginalPlus]
      have hΨ₁_eq : Ψ₁ = armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) * Ψ₀ := by
        dsimp only [Ψ₁, Ψ₀]; rw [hexpA_embed (1 / 2 : ℂ), Matrix.mul_assoc]
      have hexpU_herm : (NormedSpace.exp ((1 / 2 : ℂ) • A_U)).IsHermitian := by
        simpa using s8_exp_real_smul_herm hAU_herm (1 / 2)
      have hprod_Ψ₁ : (Ψ₁ * armEmbedPlus geom (kronPi fun i => eproj i (m i))) *
          (Ψ₁ * armEmbedPlus geom (kronPi fun i => eproj i (m i)))ᴴ =
          armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) *
            (Ψ₀ * armEmbedPlus geom (kronPi fun i => eproj i (m i)) * Ψ₀ᴴ) *
            armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) := by
        change (Ψ₁ * E_full m) * (Ψ₁ * E_full m)ᴴ =
          armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) *
            (Ψ₀ * E_full m * Ψ₀ᴴ) * armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U))
        rw [hΨ₁_eq]
        simp only [conjTranspose_mul, (hEfull_herm m).eq, s8_armEmbed_conjTranspose,
          hexpU_herm.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (E_full m) (E_full m), hEfull_idem m]
      rw [hprod_Ψ₁, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
    let σ0_m : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      fun m => s8_traceDoubledPlusToU geom (K_m m * σ₀_plus * (K_m m)ᴴ)
    let σ1_m : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      fun m => s8_traceDoubledPlusToU geom (K_m m * σ₁_plus * (K_m m)ᴴ)
    have hσ0_mem : ∀ m, σ0_m m ∈ SepConeP α_U := fun m =>
      s8_traceDoubledPlusToU_sepConeP geom (sepConeP_conj_kronPi _ hσ₀_plus_mem.1)
    have hσ1_mem : ∀ m, σ1_m m ∈ SepConeP α_U := fun m =>
      s8_traceDoubledPlusToU_sepConeP geom (sepConeP_conj_kronPi _ hσ₁_plus_mem.1)
    have hsep_psd : ∀ {σ_p : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) _ ℂ},
        σ_p ∈ SepConeP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d) →
        σ_p.IsHermitian := by
      intro σ_p hσp
      unfold SepConeP at hσp
      induction hσp using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨M_i, hMi, rfl⟩ := hx
        unfold Matrix.IsHermitian
        rw [kronPi_conjTranspose]
        congr 1; funext i; exact (hMi i).isHermitian.eq
      | zero => exact isHermitian_zero
      | add _ _ _ _ h1 h2 => exact h1.add h2
    have hsum_tn0 : (∑ m, traceNorm (ω_m m - σ0_m m)) ≤
        C_doub * Real.exp (-(c_2 * geom.g)) := by
      have heq_m : ∀ m, ω_m m - σ0_m m =
          s8_traceDoubledPlusToU geom
            (K_m m * (doubledArmMarginalPlus geom Ψ₀ - σ₀_plus) * (K_m m)ᴴ) := fun m => by
        rw [Matrix.mul_sub, Matrix.sub_mul, s8_traceDoubledPlusToU_sub, hΦ_Ψ₀ m]
      simp_rw [heq_m]
      have hΔ_herm : (doubledArmMarginalPlus geom Ψ₀ - σ₀_plus).IsHermitian :=
        (s8_doubledArmMarginalPlus_posSemidef geom Ψ₀).isHermitian.sub
          (hsep_psd hσ₀_plus_mem.1)
      exact (s8_proj_instrument_traceNorm_sum_le geom eproj heproj_herm heproj_idem heproj_sum
        hΔ_herm).trans hσ₀_plus_bd'
    have hsum_tn1 : (∑ m, traceNorm (ω1_m m - σ1_m m)) ≤
        C_doub * Real.exp (-(c_2 * geom.g)) := by
      have heq_m : ∀ m, ω1_m m - σ1_m m =
          s8_traceDoubledPlusToU geom
            (K_m m * (doubledArmMarginalPlus geom Ψ₁ - σ₁_plus) * (K_m m)ᴴ) := fun m => by
        rw [Matrix.mul_sub, Matrix.sub_mul, s8_traceDoubledPlusToU_sub, hΦ_Ψ₁ m]
      simp_rw [heq_m]
      have hΔ_herm : (doubledArmMarginalPlus geom Ψ₁ - σ₁_plus).IsHermitian :=
        (s8_doubledArmMarginalPlus_posSemidef geom Ψ₁).isHermitian.sub
          (hsep_psd hσ₁_plus_mem.1)
      exact (s8_proj_instrument_traceNorm_sum_le geom eproj heproj_herm heproj_idem heproj_sum
        hΔ_herm).trans hσ₁_plus_bd'
    -- Spectral cutoff projectors P_m and branch selectors W_m
    let p_ind (i : Fin p) (m_i : Config (geom.Uplus i) d) (q : Config (geom.U i) d) : ℝ :=
      if |lam_Ai i q - eig_Di i m_i| ≤ α * geom.g then 1 else 0
    let P_i (i : Fin p) (m_i : Config (geom.Uplus i) d) :
        Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ :=
      s8_ud (U_Ai i) (p_ind i m_i)
    let P_m (m : ∀ i : Fin p, Config (geom.Uplus i) d) :
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      kronPi (fun i => P_i i (m i))
    have hPm_ud : ∀ m, P_m m = s8_ud U_prod (fun z => ∏ i : Fin p, p_ind i (m i) (z i)) :=
      fun m => s8_kronPi_ud U_Ai (fun i => p_ind i (m i))
    have hPm_herm : ∀ m, (P_m m).IsHermitian := fun m => by
      rw [hPm_ud]; exact s8_ud_conjTranspose U_prod _
    have hp_ind_idem : ∀ i m_i q, p_ind i m_i q * p_ind i m_i q = p_ind i m_i q := by
      intro i m_i q; dsimp only [p_ind]; split_ifs <;> ring
    have hPm_idem : ∀ m, P_m m * P_m m = P_m m := fun m => by
      rw [hPm_ud, s8_ud_mul hUprod2]
      congr 1; funext z
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hp_ind_idem i (m i) (z i)
    let y_sum (m : ∀ i : Fin p, Config (geom.Uplus i) d) : ℝ :=
      ∑ i : Fin p, eig_Di i (m i)
    let W_i (m : ∀ i : Fin p, Config (geom.Uplus i) d) (i : Fin p) :
        Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ :=
      if y_sum m ≤ 0 then P_i i (m i)
      else s8_ud (U_Ai i) (fun q => Real.exp (-(1 / 2 : ℝ) * lam_Ai i q) * p_ind i (m i) q)
    let W_m (m : ∀ i : Fin p, Config (geom.Uplus i) d) :
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      kronPi (W_i m)
    have hWm_ud : ∀ m, W_m m = s8_ud U_prod (fun z =>
        (if y_sum m ≤ 0 then 1 else Real.exp (-(1 / 2 : ℝ) * Λ_A z)) *
          ∏ i : Fin p, p_ind i (m i) (z i)) := fun m => by
      dsimp only [W_m, W_i]
      by_cases hy : y_sum m ≤ 0
      · simp only [if_pos hy, one_mul]
        exact hPm_ud m
      · simp only [if_neg hy]
        rw [s8_kronPi_ud]
        congr 1; funext z
        rw [Finset.prod_mul_distrib]
        congr 1
        dsimp only [Λ_A]
        rw [Finset.mul_sum, Real.exp_sum]
    have hWm_herm : ∀ m, (W_m m).IsHermitian := fun m => by
      rw [hWm_ud]; exact s8_ud_conjTranspose U_prod _
    -- Separable comparison operator σ_comp ∈ SepConeP α_U
    let σ_sel (m : ∀ i : Fin p, Config (geom.Uplus i) d) :
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      if y_sum m ≤ 0 then σ0_m m else σ1_m m
    let ω_sel (m : ∀ i : Fin p, Config (geom.Uplus i) d) :
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      if y_sum m ≤ 0 then ω_m m else ω1_m m
    let σ_comp : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      ∑ m, W_m m * σ_sel m * (W_m m)ᴴ
    have hσ_comp_mem : σ_comp ∈ SepConeP α_U := by
      unfold SepConeP
      refine AddSubmonoid.sum_mem _ fun m _ => ?_
      have hsel_mem : σ_sel m ∈ SepConeP α_U := by
        dsimp only [σ_sel]; split_ifs; exact hσ0_mem m; exact hσ1_mem m
      exact sepConeP_conj_kronPi (W_i m) hsel_mem
    have hWm_ω_sel : ∀ m, W_m m * ω_sel m * (W_m m)ᴴ = P_m m * ω_m m * P_m m := fun m => by
      dsimp only [ω_sel]
      by_cases hy : y_sum m ≤ 0
      · rw [if_pos hy]
        have hW_eq : W_m m = P_m m := by
          rw [hWm_ud, hPm_ud]; simp [hy]
        rw [hW_eq, (hPm_herm m).eq]
      · rw [if_neg hy]
        dsimp only [ω1_m]
        have hexp_half_ud : NormedSpace.exp ((1 / 2 : ℂ) • A_U) =
            s8_ud U_prod (fun z => Real.exp ((1 / 2 : ℝ) * Λ_A z)) := by
          have hc : ((1 / 2 : ℂ) • A_U) = (((1 / 2 : ℝ) : ℝ) : ℂ) • A_U := by norm_num
          rw [hc, hAU_ud, s8_ud_smul, s8_exp_ud hUprod1 hUprod2]
        have hWE : W_m m * NormedSpace.exp ((1 / 2 : ℂ) • A_U) = P_m m := by
          rw [hWm_ud, hexp_half_ud, s8_ud_mul hUprod2, hPm_ud]
          congr 1; funext z
          rw [if_neg hy]
          have h1 : Real.exp (-(1 / 2 : ℝ) * Λ_A z) * Real.exp ((1 / 2 : ℝ) * Λ_A z) = 1 := by
            rw [← Real.exp_add]; simp
          calc (Real.exp (-(1 / 2 : ℝ) * Λ_A z) * ∏ i, p_ind i (m i) (z i)) *
                Real.exp ((1 / 2 : ℝ) * Λ_A z)
              = (Real.exp (-(1 / 2 : ℝ) * Λ_A z) * Real.exp ((1 / 2 : ℝ) * Λ_A z)) *
                  ∏ i, p_ind i (m i) (z i) := by ring
            _ = ∏ i, p_ind i (m i) (z i) := by rw [h1, one_mul]
        have hEW : NormedSpace.exp ((1 / 2 : ℂ) • A_U) * (W_m m)ᴴ = P_m m := by
          have hexp_h : (NormedSpace.exp ((1 / 2 : ℂ) • A_U))ᴴ =
              NormedSpace.exp ((1 / 2 : ℂ) • A_U) := by
            rw [hexp_half_ud, s8_ud_conjTranspose]
          calc NormedSpace.exp ((1 / 2 : ℂ) • A_U) * (W_m m)ᴴ
              = (W_m m * NormedSpace.exp ((1 / 2 : ℂ) • A_U))ᴴ := by
                  rw [conjTranspose_mul, hexp_h]
            _ = (P_m m)ᴴ := by rw [hWE]
            _ = P_m m := (hPm_herm m).eq
        calc W_m m * (NormedSpace.exp ((1 / 2 : ℂ) • A_U) * ω_m m *
              NormedSpace.exp ((1 / 2 : ℂ) • A_U)) * (W_m m)ᴴ
            = (W_m m * NormedSpace.exp ((1 / 2 : ℂ) • A_U)) * ω_m m *
                (NormedSpace.exp ((1 / 2 : ℂ) • A_U) * (W_m m)ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = P_m m * ω_m m * P_m m := by rw [hWE, hEW]
    -- Operator norm bound on psdSqrt Q' * W_m m
    have hsQ'_ud : psdSqrt Q' =
        s8_ud U_prod (fun z => Real.sqrt ((1 + Real.exp (Λ_A z)) / 2)) := by
      unfold psdSqrt; rw [hQ'_ud, s8_cfc_ud hUprod1 hUprod2]
    have hsQ'_herm : (psdSqrt Q').IsHermitian := by
      rw [hsQ'_ud]; exact s8_ud_conjTranspose U_prod _
    have hsQ'_Wm_opNorm : ∀ m,
        opNorm (psdSqrt Q' * W_m m) ≤ Real.exp (((p : ℝ) * α * geom.g) / 2) := fun m => by
      rw [hsQ'_ud, hWm_ud, s8_ud_mul hUprod2]
      refine s8_opNorm_ud_le hUprod1 hUprod2 _ (Real.exp_pos _).le fun z => ?_
      by_cases hall_in : ∀ i : Fin p, |lam_Ai i (z i) - eig_Di i (m i)| ≤ α * geom.g
      · have hprod1 : (∏ i : Fin p, p_ind i (m i) (z i)) = 1 :=
          Finset.prod_eq_one fun i _ => if_pos (hall_in i)
        rw [hprod1, mul_one]
        have hsum_diff : |Λ_A z - y_sum m| ≤ (p : ℝ) * (α * geom.g) := by
          dsimp only [Λ_A, y_sum]
          rw [← Finset.sum_sub_distrib]
          calc |∑ i : Fin p, (lam_Ai i (z i) - eig_Di i (m i))|
              ≤ ∑ i : Fin p, |lam_Ai i (z i) - eig_Di i (m i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin p, (α * geom.g) := Finset.sum_le_sum fun i _ => hall_in i
            _ = (p : ℝ) * (α * geom.g) := by simp
        have hdiff_bounds := abs_le.mp hsum_diff
        have hpag_nn : 0 ≤ (p : ℝ) * α * geom.g := by positivity
        by_cases hy : y_sum m ≤ 0
        · rw [if_pos hy, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hΛ_le : Λ_A z ≤ (p : ℝ) * α * geom.g := by linarith
          have hsq : (1 + Real.exp (Λ_A z)) / 2 ≤ Real.exp ((p : ℝ) * α * geom.g) := by
            have h1 : 1 ≤ Real.exp ((p : ℝ) * α * geom.g) := Real.one_le_exp hpag_nn
            have h2 : Real.exp (Λ_A z) ≤ Real.exp ((p : ℝ) * α * geom.g) :=
              Real.exp_le_exp.mpr hΛ_le
            linarith
          calc Real.sqrt ((1 + Real.exp (Λ_A z)) / 2)
              ≤ Real.sqrt (Real.exp ((p : ℝ) * α * geom.g)) := Real.sqrt_le_sqrt hsq
            _ = Real.exp (((p : ℝ) * α * geom.g) / 2) := by
                have hsplit : (p : ℝ) * α * geom.g =
                    ((p : ℝ) * α * geom.g) / 2 + ((p : ℝ) * α * geom.g) / 2 := by ring
                conv_lhs => rw [hsplit]
                rw [Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
        · rw [if_neg hy, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
          have hnegΛ_le : -Λ_A z ≤ (p : ℝ) * α * geom.g := by linarith
          have hexp_as_sqrt : Real.exp (-(1 / 2 : ℝ) * Λ_A z) =
              Real.sqrt (Real.exp (-Λ_A z)) := by
            have : -Λ_A z = -(1 / 2 : ℝ) * Λ_A z + -(1 / 2 : ℝ) * Λ_A z := by ring
            rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
          rw [hexp_as_sqrt, ← Real.sqrt_mul (by positivity)]
          have hprod_eq : ((1 + Real.exp (Λ_A z)) / 2) * Real.exp (-Λ_A z) =
              (Real.exp (-Λ_A z) + 1) / 2 := by
            have hcancel : Real.exp (Λ_A z) * Real.exp (-Λ_A z) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc ((1 + Real.exp (Λ_A z)) / 2) * Real.exp (-Λ_A z)
                = (Real.exp (-Λ_A z) + Real.exp (Λ_A z) * Real.exp (-Λ_A z)) / 2 := by ring
              _ = (Real.exp (-Λ_A z) + 1) / 2 := by rw [hcancel]
          rw [hprod_eq]
          have hsq : (Real.exp (-Λ_A z) + 1) / 2 ≤ Real.exp ((p : ℝ) * α * geom.g) := by
            have h1 : 1 ≤ Real.exp ((p : ℝ) * α * geom.g) := Real.one_le_exp hpag_nn
            have h2 : Real.exp (-Λ_A z) ≤ Real.exp ((p : ℝ) * α * geom.g) :=
              Real.exp_le_exp.mpr hnegΛ_le
            linarith
          calc Real.sqrt ((Real.exp (-Λ_A z) + 1) / 2)
              ≤ Real.sqrt (Real.exp ((p : ℝ) * α * geom.g)) := Real.sqrt_le_sqrt hsq
            _ = Real.exp (((p : ℝ) * α * geom.g) / 2) := by
                have hsplit : (p : ℝ) * α * geom.g =
                    ((p : ℝ) * α * geom.g) / 2 + ((p : ℝ) * α * geom.g) / 2 := by ring
                conv_lhs => rw [hsplit]
                rw [Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      · push Not at hall_in
        obtain ⟨i₀, hi₀⟩ := hall_in
        have hprod0 : (∏ i : Fin p, p_ind i (m i) (z i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg (not_le.mpr hi₀))
        rw [hprod0, mul_zero, mul_zero, abs_zero]
        exact (Real.exp_pos _).le
    -- Chernoff tail bound for ∑_m Tr((1 - P_m) ω_{a, m}) at a = 0 and a = 1
    have hChernoff_tail : ∀ (Ψ_a : Matrix (Config Λ d) (Config Λ d) ℂ)
        (ωa_m : (∀ i : Fin p, Config (geom.Uplus i) d) → Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ),
        (∀ m, ωa_m m = armMarginal geom (Ψ_a * E_full m * Ψ_aᴴ)) →
        (∀ (i : Fin p) (s : ℝ), |s| ≤ 1 →
          hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
            NormedSpace.exp (((-s : ℝ) : ℂ) • D_loc i)) ≤
            Real.exp (C_82 * σ₂ *
              (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
              |s| + C_σ₂ * A.normV * s ^ 2 + C_σ₂ * Real.exp (-geom.g) * |s|)) →
        (∑ m, ((1 - P_m m) * ωa_m m).trace.re) ≤
          2 * (p : ℝ) * Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := by
      intro Ψ_a ωa_m hωa_eq hΨa_bd
      -- Pointwise Chernoff operator inequality on 1 - P_m m
      have h1_sub_Pm_le : ∀ m,
          ((1 - P_m m) * ωa_m m).trace.re ≤
            Real.exp (-(2 * s₂ * α * geom.g)) *
              ∑ i : Fin p,
                (Real.exp (-(2 * s₂ * eig_Di i (m i))) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re +
                 Real.exp (2 * s₂ * eig_Di i (m i)) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re) := by
        intro m
        let chern_mat : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
          ((Real.exp (-(2 * s₂ * α * geom.g)) : ℝ) : ℂ) •
            ∑ i : Fin p,
              (((Real.exp (-(2 * s₂ * eig_Di i (m i))) : ℝ) : ℂ) •
                s8_singleArmKron α_U i (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i)) +
               ((Real.exp (2 * s₂ * eig_Di i (m i)) : ℝ) : ℂ) •
                s8_singleArmKron α_U i (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i)))
        have hchern_ud : chern_mat = s8_ud U_prod (fun z =>
            Real.exp (-(2 * s₂ * α * geom.g)) *
              ∑ i : Fin p,
                (Real.exp (2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))) +
                 Real.exp (-(2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i)))))) := by
          dsimp only [chern_mat]
          have hterm_i : ∀ (i : Fin p) (sgn : ℝ),
              ((Real.exp (-(sgn * eig_Di i (m i))) : ℝ) : ℂ) •
                s8_singleArmKron α_U i (NormedSpace.exp (((sgn : ℝ) : ℂ) • A_Ui i)) =
              s8_ud U_prod (fun z => Real.exp (sgn * (lam_Ai i (z i) - eig_Di i (m i)))) := by
            intro i sgn
            have hexp_i : NormedSpace.exp (((sgn : ℝ) : ℂ) • A_Ui i) =
                s8_ud (U_Ai i) (fun q => Real.exp (sgn * lam_Ai i q)) := by
              rw [(hUAi_spec i).2.2, s8_ud_smul,
                s8_exp_ud (hUAi_spec i).1 (hUAi_spec i).2.1]
            rw [hexp_i, s8_singleArmKron_ud U_Ai (fun k => (hUAi_spec k).1), s8_ud_smul]
            congr 1; funext z
            rw [← Real.exp_add]; congr 1; ring
          have hsum_ud : (∑ i : Fin p,
              (((Real.exp (-(2 * s₂ * eig_Di i (m i))) : ℝ) : ℂ) •
                s8_singleArmKron α_U i (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i)) +
               ((Real.exp (2 * s₂ * eig_Di i (m i)) : ℝ) : ℂ) •
                s8_singleArmKron α_U i (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i)))) =
              s8_ud U_prod (fun z => ∑ i : Fin p,
                (Real.exp (2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))) +
                 Real.exp (-(2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i)))))) := by
            have hpair : ∀ i : Fin p,
                (((Real.exp (-(2 * s₂ * eig_Di i (m i))) : ℝ) : ℂ) •
                  s8_singleArmKron α_U i (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i)) +
                 ((Real.exp (2 * s₂ * eig_Di i (m i)) : ℝ) : ℂ) •
                  s8_singleArmKron α_U i (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i))) =
                s8_ud U_prod (fun z =>
                  Real.exp (2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))) +
                  Real.exp (-(2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))))) := fun i => by
              rw [hterm_i i (2 * s₂)]
              have hneg : (2 * s₂ * eig_Di i (m i)) = -(-(2 * s₂) * eig_Di i (m i)) := by ring
              rw [hneg, hterm_i i (-(2 * s₂)), s8_ud_add]
              congr 1; funext z; ring_nf
            simp_rw [hpair]
            exact s8_ud_finset_sum U_prod Finset.univ _
          rw [hsum_ud, s8_ud_smul]
        have hdiff_psd : (chern_mat - (1 - P_m m)).PosSemidef := by
          have h1_sub_ud : 1 - P_m m =
              s8_ud U_prod (fun z => 1 - ∏ i : Fin p, p_ind i (m i) (z i)) := by
            have h1_ud : (1 : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ) =
                s8_ud U_prod (fun _ => 1) := by simpa using (s8_ud_const hUprod1 1).symm
            have hsub : (1 : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ) - P_m m =
                s8_ud U_prod (fun _ => 1) + -s8_ud U_prod (fun z => ∏ i : Fin p, p_ind i (m i) (z i)) := by
              rw [← h1_ud, hPm_ud, sub_eq_add_neg]
            rw [hsub, s8_ud_neg, s8_ud_add]
            congr 1
          rw [hchern_ud, h1_sub_ud, sub_eq_add_neg, s8_ud_neg, s8_ud_add]
          refine s8_ud_psd U_prod fun z => ?_
          by_cases hall_in : ∀ i : Fin p, |lam_Ai i (z i) - eig_Di i (m i)| ≤ α * geom.g
          · have hprod1 : (∏ i : Fin p, p_ind i (m i) (z i)) = 1 :=
              Finset.prod_eq_one fun i _ => if_pos (hall_in i)
            rw [hprod1, sub_self, neg_zero, add_zero]
            refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ?_)
            positivity
          · push Not at hall_in
            obtain ⟨i₀, hi₀⟩ := hall_in
            have hprod0 : (∏ i : Fin p, p_ind i (m i) (z i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg (not_le.mpr hi₀))
            rw [hprod0, sub_zero]
            have hterm_ge : Real.exp (2 * s₂ * α * geom.g) ≤
                Real.exp (2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀))) +
                Real.exp (-(2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀)))) := by
              rcases lt_abs.mp hi₀ with hpos_d | hneg_d
              · have hle : Real.exp (2 * s₂ * α * geom.g) ≤
                    Real.exp (2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀))) :=
                  Real.exp_le_exp.mpr (by nlinarith [hs₂_pos])
                linarith [Real.exp_pos (-(2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀))))]
              · have hle : Real.exp (2 * s₂ * α * geom.g) ≤
                    Real.exp (-(2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀)))) :=
                  Real.exp_le_exp.mpr (by nlinarith [hs₂_pos])
                linarith [Real.exp_pos (2 * s₂ * (lam_Ai i₀ (z i₀) - eig_Di i₀ (m i₀)))]
            have hsum_ge : Real.exp (2 * s₂ * α * geom.g) ≤
                ∑ i : Fin p,
                  (Real.exp (2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))) +
                   Real.exp (-(2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))))) :=
              hterm_ge.trans (Finset.single_le_sum
                (f := fun i : Fin p =>
                  Real.exp (2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i))) +
                  Real.exp (-(2 * s₂ * (lam_Ai i (z i) - eig_Di i (m i)))))
                (fun i _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (Finset.mem_univ i₀))
            have hmul := mul_le_mul_of_nonneg_left hsum_ge
              (Real.exp_pos (-(2 * s₂ * α * geom.g))).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
            linarith
        have hωa_psd : (ωa_m m).PosSemidef := by
          rw [hωa_eq m]
          exact s8_armMarginal_posSemidef geom ((hEfull_psd m).mul_mul_conjTranspose_same Ψ_a)
        have htr_nn := p1_tr_prod_nonneg hdiff_psd hωa_psd
        rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at htr_nn
        have hchern_tr : (chern_mat * ωa_m m).trace.re =
            Real.exp (-(2 * s₂ * α * geom.g)) *
              ∑ i : Fin p,
                (Real.exp (-(2 * s₂ * eig_Di i (m i))) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re +
                 Real.exp (2 * s₂ * eig_Di i (m i)) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re) := by
          dsimp only [chern_mat]
          rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
            Finset.sum_mul, trace_sum, Complex.re_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.add_mul, trace_add, Complex.add_re,
            Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
            smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        linarith
      -- Sum over m and relate each arm term to hsNorm(...)^2
      have hsum_m_arm : ∀ (i : Fin p) (τ : ℝ), |τ| ≤ 1 →
          (∑ m, Real.exp (-(2 * τ * eig_Di i (m i))) *
            ((s8_singleArmKron α_U i
              (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re) =
          hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i)) ^ 2 := by
        intro i τ _hτ
        have hexp_Ai_embed : armEmbed geom
            (s8_singleArmKron α_U i (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i))) =
            NormedSpace.exp (((2 * τ : ℝ) : ℂ) • (A.arm i).toMatrix) := by
          rw [s8_armField_arm_eq_armEmbed A i, ← hAUi_def i, ← s8_armEmbed_smul,
            s8_armEmbed_exp_smul_herm geom
              (by unfold Matrix.IsHermitian; rw [s8_singleArmKron_conjTranspose, (hAUi_herm i).eq]),
            s8_singleArmKron_smul, s8_singleArmKron_exp α_U i (hAUi_herm i)]
        have hterm_m : ∀ m,
            Real.exp (-(2 * τ * eig_Di i (m i))) *
              ((s8_singleArmKron α_U i
                (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re =
            (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
              (((Real.exp (-(2 * τ * eig_Di i (m i))) : ℝ) : ℂ) • E_full m) * Ψ_aᴴ).trace.re := by
          intro m
          rw [hωa_eq m, ← s8_armMarginal_armEmbed_mul, s8_armMarginal_trace, hexp_Ai_embed]
          simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
            Complex.re_ofReal_mul, Matrix.mul_assoc]
        simp_rw [hterm_m, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsum_E : (∑ m : ∀ k : Fin p, Config (geom.Uplus k) d,
            ((Real.exp (-(2 * τ * eig_Di i (m i))) : ℝ) : ℂ) • E_full m) =
            NormedSpace.exp (((-(2 * τ) : ℝ) : ℂ) • D_loc i) := by
          dsimp only [E_full]
          simp_rw [← s8_armEmbedPlus_smul]
          rw [← s8_armEmbedPlus_finset_sum]
          have hprod_sum : (∑ m : ∀ k : Fin p, Config (geom.Uplus k) d,
              ((Real.exp (-(2 * τ * eig_Di i (m i))) : ℝ) : ℂ) •
                kronPi (fun k => eproj k (m k))) =
              kronPi (fun k => ∑ m_k : Config (geom.Uplus k) d,
                if h : k = i then ((Real.exp (-(2 * τ * eig_Di k m_k)) : ℝ) : ℂ) • eproj k m_k
                else eproj k m_k) := by
            ext x y
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronPi]
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceDIte, Matrix.smul_apply, smul_eq_mul, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun k hk => ?_
            rw [dif_neg (Finset.ne_of_mem_erase hk)]
          rw [hprod_sum, hDplus_eq i, ← s8_armEmbedPlus_smul,
            s8_armEmbedPlus_exp_smul_herm geom
              (by unfold Matrix.IsHermitian; rw [s8_singleArmKron_conjTranspose, (hDplus_herm i).eq]),
            s8_singleArmKron_smul, s8_singleArmKron_exp α_plus i (hDplus_herm i)]
          congr 1
          unfold s8_singleArmKron
          congr 1; funext k
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceDIte]
            have hneg_eq : (fun m_k => -(2 * τ * eig_Di k m_k)) =
                (fun m_k => (-(2 * τ)) * eig_Di k m_k) := funext fun m_k => by ring
            simpa [hneg_eq] using heproj_exp k (-(2 * τ))
          · simp only [dif_neg hki]
            exact heproj_sum k
        rw [hsum_E]
        -- Factor exp(2τ A_i) = exp(τ A_i)^2 and exp(-2τ D_i) = exp(-τ D_i)^2 into hsNorm^2
        have hexp_A2 : NormedSpace.exp (((2 * τ : ℝ) : ℂ) • (A.arm i).toMatrix) =
            NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix) *
              NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix) := by
          rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
          congr 2; push_cast; ring
        have hexp_D2 : NormedSpace.exp (((-(2 * τ) : ℝ) : ℂ) • D_loc i) =
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i) *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i) := by
          rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
          congr 2; push_cast; ring
        have hAi_h : (NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix)).IsHermitian :=
          s8_exp_real_smul_herm (s8_armField_arm_isHermitian A i) τ
        have hDi_h : (NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i)).IsHermitian :=
          s8_exp_real_smul_herm (hDloc_spec i).1 (-τ)
        rw [s8_hsNorm_sq, hexp_A2, hexp_D2]
        apply congrArg Complex.re
        simp only [conjTranspose_mul, hDi_h.eq, hAi_h.eq, Matrix.mul_assoc]
        set eA := NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix)
        set eD := NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i)
        calc (eA * (eA * (Ψ_a * (eD * (eD * Ψ_aᴴ))))).trace
            = ((eA * (eA * (Ψ_a * eD))) * (eD * Ψ_aᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((eD * Ψ_aᴴ) * (eA * (eA * (Ψ_a * eD)))).trace := trace_mul_comm _ _
          _ = (eD * (Ψ_aᴴ * (eA * (eA * (Ψ_a * eD))))).trace := by simp only [Matrix.mul_assoc]
      -- Assemble Chernoff bound across all p arms
      have hs₂_abs : |s₂| ≤ 1 := by rw [abs_of_pos hs₂_pos]; exact hs₂_le1
      have hnegs₂_abs : |-s₂| ≤ 1 := by rw [abs_neg]; exact hs₂_abs
      have hsingle_arm_bd : ∀ (i : Fin p) (τ : ℝ), |τ| = s₂ →
          Real.exp (-(2 * s₂ * α * geom.g)) *
            hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i)) ^ 2 ≤
          Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := by
        intro i τ hτ_eq
        have hτ_le1 : |τ| ≤ 1 := hτ_eq ▸ hs₂_le1
        have h1 := hΨa_bd i τ hτ_le1
        have hsq := pow_le_pow_left₀ (s8_hsNorm_nonneg _) h1 2
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, hτ_eq,
          show τ ^ 2 = s₂ ^ 2 by rw [← sq_abs, hτ_eq]] at hsq
        have hmin_g : A.normV +
            min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW)) ≤
            (1 + 2 * C₀) * geom.g := by
          nlinarith [hMin_bd, hv_le, hC₀]
        have hσ₂_term : 2 * C_82 * σ₂ * (1 + 2 * C₀) ≤ α / 2 := by
          have hle : σ₂ ≤ α / (4 * C_82 * (1 + 2 * C₀)) := min_le_right _ _
          calc 2 * C_82 * σ₂ * (1 + 2 * C₀)
              ≤ 2 * C_82 * (α / (4 * C_82 * (1 + 2 * C₀))) * (1 + 2 * C₀) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
                  (by positivity)
            _ = α / 2 := by field_simp [hC_82.ne', (show (1 + 2 * C₀) ≠ 0 by positivity)]; ring
        have hs₂_term : 2 * C_σ₂ * s₂ ≤ α / 2 := by
          have hle : s₂ ≤ α / (4 * C_σ₂) := min_le_right _ _
          calc 2 * C_σ₂ * s₂ ≤ 2 * C_σ₂ * (α / (4 * C_σ₂)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = α / 2 := by field_simp [hC_σ₂.ne']; ring
        have hexp_neg_g : Real.exp (-geom.g) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [geom.hg])
        calc Real.exp (-(2 * s₂ * α * geom.g)) *
              hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
                NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i)) ^ 2
            ≤ Real.exp (-(2 * s₂ * α * geom.g)) *
                Real.exp (2 * (C_82 * σ₂ *
                  (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
                  s₂ + C_σ₂ * A.normV * s₂ ^ 2 + C_σ₂ * Real.exp (-geom.g) * s₂)) :=
              mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
          _ = Real.exp (-(2 * s₂ * α * geom.g) +
                2 * C_82 * σ₂ *
                  (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
                  s₂ + 2 * C_σ₂ * A.normV * s₂ ^ 2 + 2 * C_σ₂ * Real.exp (-geom.g) * s₂) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (2 * C_σ₂ + -(α * s₂ * geom.g)) := by
              apply Real.exp_le_exp.mpr
              have hA1 : 2 * C_82 * σ₂ *
                  (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) *
                  s₂ ≤ (α / 2) * geom.g * s₂ := by
                calc 2 * C_82 * σ₂ *
                      (A.normV + min A.normU (Real.sqrt (A.normV * ∑ r : Fin mF, (Fgens r).normW))) * s₂
                    ≤ (2 * C_82 * σ₂ * ((1 + 2 * C₀) * geom.g)) * s₂ :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hmin_g (by positivity)) hs₂_pos.le
                  _ = (2 * C_82 * σ₂ * (1 + 2 * C₀)) * (geom.g * s₂) := by ring
                  _ ≤ (α / 2) * (geom.g * s₂) :=
                      mul_le_mul_of_nonneg_right hσ₂_term (by positivity)
                  _ = (α / 2) * geom.g * s₂ := by ring
              have hA2 : 2 * C_σ₂ * A.normV * s₂ ^ 2 ≤ (α / 2) * geom.g * s₂ := by
                calc 2 * C_σ₂ * A.normV * s₂ ^ 2
                    ≤ 2 * C_σ₂ * geom.g * s₂ ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hv_le (by positivity)) (sq_nonneg _)
                  _ = (2 * C_σ₂ * s₂) * (geom.g * s₂) := by ring
                  _ ≤ (α / 2) * (geom.g * s₂) :=
                      mul_le_mul_of_nonneg_right hs₂_term (by positivity)
                  _ = (α / 2) * geom.g * s₂ := by ring
              have hA3 : 2 * C_σ₂ * Real.exp (-geom.g) * s₂ ≤ 2 * C_σ₂ := by
                calc 2 * C_σ₂ * Real.exp (-geom.g) * s₂
                    ≤ 2 * C_σ₂ * 1 * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hexp_neg_g (by positivity))
                        hs₂_le1 hs₂_pos.le (by positivity)
                  _ = 2 * C_σ₂ := by ring
              linarith
          _ = Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := Real.exp_add _ _
      calc (∑ m, ((1 - P_m m) * ωa_m m).trace.re)
          ≤ ∑ m, Real.exp (-(2 * s₂ * α * geom.g)) *
              ∑ i : Fin p,
                (Real.exp (-(2 * s₂ * eig_Di i (m i))) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re +
                 Real.exp (2 * s₂ * eig_Di i (m i)) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((-(2 * s₂) : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re) :=
            Finset.sum_le_sum fun m _ => h1_sub_Pm_le m
        _ = ∑ i : Fin p,
              (Real.exp (-(2 * s₂ * α * geom.g)) *
                (∑ m, Real.exp (-(2 * s₂ * eig_Di i (m i))) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((2 * s₂ : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re) +
               Real.exp (-(2 * s₂ * α * geom.g)) *
                (∑ m, Real.exp (-(2 * (-s₂) * eig_Di i (m i))) *
                  ((s8_singleArmKron α_U i
                    (NormedSpace.exp (((2 * (-s₂) : ℝ) : ℂ) • A_Ui i))) * ωa_m m).trace.re)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2; refine Finset.sum_congr rfl fun m _ => ?_
            have h1 : 2 * s₂ * eig_Di i (m i) = -(2 * (-s₂) * eig_Di i (m i)) := by ring
            have h2 : (-(2 * s₂) : ℝ) = 2 * (-s₂) := by ring
            rw [h1, h2]
        _ = ∑ i : Fin p,
              (Real.exp (-(2 * s₂ * α * geom.g)) *
                hsNorm (NormedSpace.exp (((s₂ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
                  NormedSpace.exp (((-s₂ : ℝ) : ℂ) • D_loc i)) ^ 2 +
               Real.exp (-(2 * s₂ * α * geom.g)) *
                hsNorm (NormedSpace.exp (((-s₂ : ℝ) : ℂ) • (A.arm i).toMatrix) * Ψ_a *
                  NormedSpace.exp (((-(-s₂) : ℝ) : ℂ) • D_loc i)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsum_m_arm i s₂ hs₂_abs, hsum_m_arm i (-s₂) hnegs₂_abs]
        _ ≤ ∑ _i : Fin p,
              (Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) +
               Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g))) :=
            Finset.sum_le_sum fun i _ =>
              add_le_add (hsingle_arm_bd i s₂ (abs_of_pos hs₂_pos))
                (hsingle_arm_bd i (-s₂) (by rw [abs_neg, abs_of_pos hs₂_pos]))
        _ = 2 * (p : ℝ) * Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- Apply hChernoff_tail to Ψ₀ (t = 0) and Ψ₁ (t = 1)
    have hZ_props := s8_tiltedZ_pos_and_log_le ρ₀ A.toMatrix hρ₀_psd hρ₀_tr hA_herm
    have htilted0 : tiltedPsi ρ₀ A.toMatrix F_full Ω 0 = Ψ₀ := by
      unfold tiltedPsi tiltedJ tiltedZ
      simp [hρ₀_tr, Ψ₀]
    have htilted1 : tiltedPsi ρ₀ A.toMatrix F_full Ω 1 = Ψ₁ := by
      unfold tiltedPsi tiltedJ tiltedZ
      have hhalf_c : (((1 / 2 : ℝ) : ℂ) • A.toMatrix) = (1 / 2 : ℂ) • A.toMatrix := by norm_num
      simp [hZ1_tr, hhalf_c, Ψ₁]
    have htail0 : (∑ m, ((1 - P_m m) * ω_m m).trace.re) ≤
        2 * (p : ℝ) * Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) :=
      hChernoff_tail Ψ₀ ω_m (fun _ => rfl) (fun i s hs => by
        simpa only [htilted0] using (hDloc_spec i).2.2 0 s le_rfl zero_le_one hs)
    have htail1 : (∑ m, ((1 - P_m m) * ω1_m m).trace.re) ≤
        2 * (p : ℝ) * Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := by
      refine hChernoff_tail Ψ₁ ω1_m (fun m => ?_) (fun i s hs => by
        simpa only [htilted1] using (hDloc_spec i).2.2 1 s zero_le_one le_rfl hs)
      dsimp only [ω1_m, ω_m]
      have hΨ₁_eq : Ψ₁ = armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) * Ψ₀ := by
        dsimp only [Ψ₁, Ψ₀]; rw [hexpA_embed (1 / 2 : ℂ), Matrix.mul_assoc]
      have hexpU_h : (NormedSpace.exp ((1 / 2 : ℂ) • A_U)).IsHermitian := by
        simpa using s8_exp_real_smul_herm hAU_herm (1 / 2)
      rw [hΨ₁_eq]
      conv_rhs => rw [conjTranspose_mul, s8_armEmbed_conjTranspose, hexpU_h.eq]
      have hassoc : armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) * Ψ₀ * E_full m *
          (Ψ₀ᴴ * armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U))) =
          armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) *
            (Ψ₀ * E_full m * Ψ₀ᴴ) *
            armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_U)) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
    -- Gentle projection + separable approximation bound on sepDistP ρ₀_U Q'
    let : Nonempty {σ : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ // σ ∈ SepConeP α_U} :=
      ⟨⟨0, (AddSubmonoid.closure (productPSDP α_U)).zero_mem⟩⟩
    have hbdd_inf : BddBelow (Set.range fun σ : {σ // σ ∈ SepConeP α_U} =>
        traceNorm (psdSqrt Q' * (ρ₀_U - σ.1) * psdSqrt Q')) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact s8_traceNorm_nonneg _⟩
    refine (ciInf_le hbdd_inf ⟨σ_comp, hσ_comp_mem⟩).trans ?_
    have hsplit_diff : psdSqrt Q' * (ρ₀_U - σ_comp) * psdSqrt Q' =
        (∑ m, (psdSqrt Q' * ω_m m * psdSqrt Q' -
               P_m m * (psdSqrt Q' * ω_m m * psdSqrt Q') * P_m m)) +
        (∑ m, (psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) * (psdSqrt Q' * W_m m)ᴴ) := by
      have hsQ_Pm_comm : ∀ m, psdSqrt Q' * P_m m = P_m m * psdSqrt Q' := fun m => by
        rw [hsQ'_ud, hPm_ud m, s8_ud_mul hUprod2, s8_ud_mul hUprod2]
        congr 1; funext z; ring
      have hρ_sub : ρ₀_U - σ_comp =
          (∑ m, (ω_m m - P_m m * ω_m m * P_m m)) +
          (∑ m, W_m m * (ω_sel m - σ_sel m) * (W_m m)ᴴ) := by
        rw [← hω_sum]
        dsimp only [σ_comp]
        rw [← Finset.sum_add_distrib]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_sub, Matrix.sub_mul, hWm_ω_sel m]
        abel
      rw [hρ_sub, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        calc psdSqrt Q' * (P_m m * ω_m m * P_m m) * psdSqrt Q'
            = (psdSqrt Q' * P_m m) * ω_m m * (P_m m * psdSqrt Q') := by
                simp only [Matrix.mul_assoc]
          _ = (P_m m * psdSqrt Q') * ω_m m * (psdSqrt Q' * P_m m) := by
                rw [hsQ_Pm_comm m]
          _ = P_m m * (psdSqrt Q' * ω_m m * psdSqrt Q') * P_m m := by
                simp only [Matrix.mul_assoc]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [conjTranspose_mul, hsQ'_herm.eq]
        simp only [Matrix.mul_assoc]
    -- Bound Term A (gentle projection)
    let M_m := fun m => psdSqrt Q' * ω_m m * psdSqrt Q'
    have hMm_psd : ∀ m, (M_m m).PosSemidef := fun m => by
      dsimp only [M_m]
      have h := (hω_psd m).mul_mul_conjTranspose_same (psdSqrt Q')
      rwa [hsQ'_herm.eq] at h
    have hsQ'_sq : psdSqrt Q' * psdSqrt Q' = Q' := by
      rw [p1_sqrt hQ'_pd.posSemidef]
      exact CFC.sqrt_mul_sqrt_self _ hQ'_pd.posSemidef.nonneg
    have hMm_tr_sum : (∑ m, (M_m m).trace.re) = 1 := by
      have h1 : ∀ m, (M_m m).trace = (Q' * ω_m m).trace := fun m => by
        dsimp only [M_m]; rw [trace_mul_cycle, hsQ'_sq]
      simp_rw [h1, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hω_sum, trace_mul_comm Q' ρ₀_U]
      dsimp only [Q']
      rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, Matrix.mul_one, trace_add,
        hρ₀U_tr, hZ1U_tr]
      norm_num
    have hMm_rej_sum : (∑ m, ((1 - P_m m) * M_m m).trace.re) ≤
        2 * (p : ℝ) * Real.exp (2 * C_σ₂) * Real.exp (-(α * s₂ * geom.g)) := by
      have hrej_eq : ∀ m, ((1 - P_m m) * M_m m).trace.re =
          (1 / 2 : ℝ) * (((1 - P_m m) * ω_m m).trace.re + ((1 - P_m m) * ω1_m m).trace.re) := by
        intro m
        have hsQ_1Pm_comm : (1 - P_m m) * psdSqrt Q' = psdSqrt Q' * (1 - P_m m) := by
          have hsQ_Pm : psdSqrt Q' * P_m m = P_m m * psdSqrt Q' := by
            rw [hsQ'_ud, hPm_ud m, s8_ud_mul hUprod2, s8_ud_mul hUprod2]
            congr 1; funext z; ring
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsQ_Pm]
        have hexp_half_1Pm_comm :
            (1 - P_m m) * NormedSpace.exp ((1 / 2 : ℂ) • A_U) =
              NormedSpace.exp ((1 / 2 : ℂ) • A_U) * (1 - P_m m) := by
          have hexp_half_ud : NormedSpace.exp ((1 / 2 : ℂ) • A_U) =
              s8_ud U_prod (fun z => Real.exp ((1 / 2 : ℝ) * Λ_A z)) := by
            have hc : ((1 / 2 : ℂ) • A_U) = (((1 / 2 : ℝ) : ℝ) : ℂ) • A_U := by norm_num
            rw [hc, hAU_ud, s8_ud_smul, s8_exp_ud hUprod1 hUprod2]
          have hE_Pm : NormedSpace.exp ((1 / 2 : ℂ) • A_U) * P_m m =
              P_m m * NormedSpace.exp ((1 / 2 : ℂ) • A_U) := by
            rw [hexp_half_ud, hPm_ud m, s8_ud_mul hUprod2, s8_ud_mul hUprod2]
            congr 1; funext z; ring
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hE_Pm]
        have htr1 : ((1 - P_m m) * M_m m).trace = (((1 - P_m m) * Q') * ω_m m).trace := by
          dsimp only [M_m]
          calc ((1 - P_m m) * (psdSqrt Q' * ω_m m * psdSqrt Q')).trace
              = (((1 - P_m m) * psdSqrt Q' * ω_m m) * psdSqrt Q').trace := by
                  simp only [Matrix.mul_assoc]
            _ = (psdSqrt Q' * ((1 - P_m m) * psdSqrt Q' * ω_m m)).trace := trace_mul_comm _ _
            _ = (psdSqrt Q' * ((1 - P_m m) * psdSqrt Q') * ω_m m).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((psdSqrt Q' * psdSqrt Q') * (1 - P_m m) * ω_m m).trace := by
                  rw [hsQ_1Pm_comm]; simp only [Matrix.mul_assoc]
            _ = (((1 - P_m m) * Q') * ω_m m).trace := by
                  rw [hsQ'_sq]
                  have hQ_1Pm : Q' * (1 - P_m m) = (1 - P_m m) * Q' := by
                    rw [← hsQ'_sq, Matrix.mul_assoc, ← hsQ_1Pm_comm, ← Matrix.mul_assoc,
                      ← hsQ_1Pm_comm, Matrix.mul_assoc]
                  rw [hQ_1Pm]
        have htr_exp : (((1 - P_m m) * NormedSpace.exp A_U) * ω_m m).trace =
            ((1 - P_m m) * ω1_m m).trace := by
          have hexp_sq : NormedSpace.exp A_U =
              NormedSpace.exp ((1 / 2 : ℂ) • A_U) * NormedSpace.exp ((1 / 2 : ℂ) • A_U) := by
            rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
            have : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
            rw [this, one_smul]
          dsimp only [ω1_m]
          rw [hexp_sq, ← Matrix.mul_assoc (1 - P_m m), hexp_half_1Pm_comm,
            Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
        rw [htr1]
        dsimp only [Q']
        have hhalf_c : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
        rw [hhalf_c, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
          trace_add, htr_exp, Complex.add_re]
      simp_rw [hrej_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
      linarith
    have hTermA : traceNorm (∑ m, (M_m m - P_m m * M_m m * P_m m)) ≤
        2 * Real.sqrt (2 * (p : ℝ)) * Real.exp C_σ₂ * Real.exp (-(α * s₂ / 2 * geom.g)) := by
      calc traceNorm (∑ m, (M_m m - P_m m * M_m m * P_m m))
          ≤ ∑ m, traceNorm (M_m m - P_m m * M_m m * P_m m) :=
            s8_traceNorm_finset_sum _ _
        _ ≤ ∑ m, 2 * Real.sqrt (M_m m).trace.re *
              Real.sqrt (((1 - P_m m) * M_m m).trace.re) :=
            Finset.sum_le_sum fun m _ =>
              s8_gentle_proj_traceNorm (hMm_psd m) (hPm_herm m) (hPm_idem m)
        _ = 2 * ∑ m, Real.sqrt (M_m m).trace.re *
              Real.sqrt (((1 - P_m m) * M_m m).trace.re) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (Real.sqrt (∑ m, (Real.sqrt (M_m m).trace.re) ^ 2) *
              Real.sqrt (∑ m, (Real.sqrt (((1 - P_m m) * M_m m).trace.re)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) zero_le_two
        _ ≤ 2 * (1 * Real.sqrt (2 * (p : ℝ) * Real.exp (2 * C_σ₂) *
              Real.exp (-(α * s₂ * geom.g)))) := by
            have hsq1 : (∑ m, (Real.sqrt (M_m m).trace.re) ^ 2) = 1 := by
              rw [← hMm_tr_sum]
              refine Finset.sum_congr rfl fun m _ => Real.sq_sqrt ?_
              exact (Complex.nonneg_iff.mp (hMm_psd m).trace_nonneg).1
            have hsq2 : (∑ m, (Real.sqrt (((1 - P_m m) * M_m m).trace.re)) ^ 2) =
                ∑ m, ((1 - P_m m) * M_m m).trace.re := by
              refine Finset.sum_congr rfl fun m _ => Real.sq_sqrt ?_
              have h1Pm_psd : (1 - P_m m).PosSemidef := by
                have : 1 - P_m m = (1 - P_m m)ᴴ * (1 - P_m m) := by
                  simp [conjTranspose_sub, (hPm_herm m).eq, Matrix.sub_mul, Matrix.mul_sub,
                    hPm_idem m]
                rw [this]; exact posSemidef_conjTranspose_mul_self _
              exact p1_tr_prod_nonneg h1Pm_psd (hMm_psd m)
            rw [hsq1, Real.sqrt_one, hsq2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMm_rej_sum) zero_le_one)
              zero_le_two
        _ = 2 * Real.sqrt (2 * (p : ℝ)) * Real.exp C_σ₂ *
              Real.exp (-(α * s₂ / 2 * geom.g)) := by
            rw [one_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            have he1 : Real.sqrt (Real.exp (2 * C_σ₂)) = Real.exp C_σ₂ := by
              have : 2 * C_σ₂ = C_σ₂ + C_σ₂ := by ring
              rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
            have he2 : Real.sqrt (Real.exp (-(α * s₂ * geom.g))) =
                Real.exp (-(α * s₂ / 2 * geom.g)) := by
              have : -(α * s₂ * geom.g) =
                  -(α * s₂ / 2 * geom.g) + -(α * s₂ / 2 * geom.g) := by ring
              rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
            rw [he1, he2]; ring
    -- Bound Term B (separable approximation)
    have hTermB : traceNorm (∑ m, (psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) *
        (psdSqrt Q' * W_m m)ᴴ) ≤ 2 * C_doub * Real.exp (-(c_2 / 2 * geom.g)) := by
      have hsel_le : ∀ m, traceNorm (ω_sel m - σ_sel m) ≤
          traceNorm (ω_m m - σ0_m m) + traceNorm (ω1_m m - σ1_m m) := fun m => by
        dsimp only [ω_sel, σ_sel]
        split_ifs
        · exact le_add_of_nonneg_right (s8_traceNorm_nonneg _)
        · exact le_add_of_nonneg_left (s8_traceNorm_nonneg _)
      calc traceNorm (∑ m, (psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) *
              (psdSqrt Q' * W_m m)ᴴ)
          ≤ ∑ m, traceNorm ((psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) *
              (psdSqrt Q' * W_m m)ᴴ) := s8_traceNorm_finset_sum _ _
        _ ≤ ∑ m, Real.exp ((p : ℝ) * α * geom.g) * traceNorm (ω_sel m - σ_sel m) := by
            refine Finset.sum_le_sum fun m _ => ?_
            calc traceNorm ((psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) *
                    (psdSqrt Q' * W_m m)ᴴ)
                ≤ traceNorm ((psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m)) *
                    opNorm (psdSqrt Q' * W_m m)ᴴ := s8_traceNorm_mul_opNorm_right _ _
              _ ≤ (opNorm (psdSqrt Q' * W_m m) * traceNorm (ω_sel m - σ_sel m)) *
                    opNorm (psdSqrt Q' * W_m m) := by
                  rw [s8_opNorm_conjTranspose]
                  exact mul_le_mul_of_nonneg_right (s8_traceNorm_mul_opNorm_left _ _)
                    (s8_opNorm_nonneg _)
              _ ≤ (Real.exp (((p : ℝ) * α * geom.g) / 2) * traceNorm (ω_sel m - σ_sel m)) *
                    Real.exp (((p : ℝ) * α * geom.g) / 2) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_right (hsQ'_Wm_opNorm m) (s8_traceNorm_nonneg _))
                    (hsQ'_Wm_opNorm m) (s8_opNorm_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le (s8_traceNorm_nonneg _))
              _ = Real.exp ((p : ℝ) * α * geom.g) * traceNorm (ω_sel m - σ_sel m) := by
                  have h1 : Real.exp (((p : ℝ) * α * geom.g) / 2) *
                      Real.exp (((p : ℝ) * α * geom.g) / 2) =
                      Real.exp ((p : ℝ) * α * geom.g) := by
                    rw [← Real.exp_add]; congr 1; ring
                  calc (Real.exp (((p : ℝ) * α * geom.g) / 2) * traceNorm (ω_sel m - σ_sel m)) *
                        Real.exp (((p : ℝ) * α * geom.g) / 2)
                      = (Real.exp (((p : ℝ) * α * geom.g) / 2) *
                          Real.exp (((p : ℝ) * α * geom.g) / 2)) *
                          traceNorm (ω_sel m - σ_sel m) := by ring
                    _ = _ := by rw [h1]
        _ ≤ Real.exp ((p : ℝ) * α * geom.g) *
              ((∑ m, traceNorm (ω_m m - σ0_m m)) + (∑ m, traceNorm (ω1_m m - σ1_m m))) := by
            rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hsel_le m)
              (Real.exp_pos _).le
        _ ≤ Real.exp ((p : ℝ) * α * geom.g) *
              (C_doub * Real.exp (-(c_2 * geom.g)) + C_doub * Real.exp (-(c_2 * geom.g))) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_tn0 hsum_tn1) (Real.exp_pos _).le
        _ = 2 * C_doub * Real.exp (-(c_2 / 2 * geom.g)) := by
            have hpa : (p : ℝ) * α = c_2 / 2 := by
              dsimp only [α]; field_simp [hp_pos.ne']
            have hexp_c : Real.exp ((p : ℝ) * α * geom.g) * Real.exp (-(c_2 * geom.g)) =
                Real.exp (-(c_2 / 2 * geom.g)) := by
              rw [hpa, ← Real.exp_add]; congr 1; ring
            calc Real.exp ((p : ℝ) * α * geom.g) *
                  (C_doub * Real.exp (-(c_2 * geom.g)) + C_doub * Real.exp (-(c_2 * geom.g)))
                = 2 * C_doub * (Real.exp ((p : ℝ) * α * geom.g) * Real.exp (-(c_2 * geom.g))) := by
                    ring
              _ = 2 * C_doub * Real.exp (-(c_2 / 2 * geom.g)) := by rw [hexp_c]
    -- Combine Term A and Term B
    rw [hsplit_diff]
    calc traceNorm ((∑ m, (M_m m - P_m m * M_m m * P_m m)) +
            (∑ m, (psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) * (psdSqrt Q' * W_m m)ᴴ))
        ≤ traceNorm (∑ m, (M_m m - P_m m * M_m m * P_m m)) +
          traceNorm (∑ m, (psdSqrt Q' * W_m m) * (ω_sel m - σ_sel m) *
            (psdSqrt Q' * W_m m)ᴴ) := s8_traceNorm_triangle _ _
      _ ≤ 2 * Real.sqrt (2 * (p : ℝ)) * Real.exp C_σ₂ * Real.exp (-(α * s₂ / 2 * geom.g)) +
          2 * C_doub * Real.exp (-(c_2 / 2 * geom.g)) := add_le_add hTermA hTermB
      _ ≤ 2 * Real.sqrt (2 * (p : ℝ)) * Real.exp C_σ₂ * Real.exp (-(c_case2 * geom.g)) +
          2 * C_doub * Real.exp (-(c_case2 * geom.g)) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [min_le_right (c_2 / 2) (α * s₂ / 2), hg_pos]))
              (by positivity))
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [min_le_left (c_2 / 2) (α * s₂ / 2), hg_pos]))
              (by positivity))
      _ = C_case2 * Real.exp (-(c_case2 * geom.g)) := by dsimp only [C_case2]; ring
      _ ≤ C_out * Real.exp (-(c_out * geom.g)) :=
          mul_le_mul (le_max_right _ _)
            (Real.exp_le_exp.mpr (by nlinarith [min_le_right c_case1 c_case2, hg_pos]))
            (Real.exp_pos _).le (lt_max_of_lt_left hC_case1).le

/-- Theorem D(1) (Theorem 8.1, part (D1), uniform): specialization of (D2) at `F = I` (`w = 0`),
with no bound on `v` or line length, uniformly over all `(Λ, H, geom, A)`. -/
theorem thm_D_1_proof (D d p R_H maxDeg R_A L_max : ℕ)
    (J_H C_geom J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg 2 J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom)
    (h318 : GoILemma318Input) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (A_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        A.toMatrix = armEmbed geom A_U →
        A_U.IsHermitian →
        let ρ_U := armMarginal geom (gibbsState H.total)
        (ρ_U * NormedSpace.exp A_U).trace = 1 →
        sepDistP ρ_U ((1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)) ≤
          C * Real.exp (-(c * geom.g)) := by
  obtain ⟨c_star, C, c, hc_star, hC, hc, hD2⟩ :=
    thm_D_2_proof D d p R_H maxDeg R_A 0 L_max J_H C_geom 1 J_A
      hD hd hp hJH hCgeom zero_lt_one hJA hLoc hGibbs h318
  refine ⟨c_star, C, c, hc_star, hC, hc, ?_⟩
  intro Λ H geom B A A_U hHr hHs hHd hGeom hA_U hAU_herm ρ_U hZ1_tr
  have : Nonempty (Config Λ d) := s8_config_nonempty hd Λ
  have hFU_one : kronPi (fun i : Fin p =>
      (1 : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ)) = 1 := kronPi_one
  have hρ_tr : ρ_U.trace = 1 := by
    dsimp only [ρ_U]
    rw [s8_armMarginal_trace]
    exact (s8_gibbsState_isState (s8_localHam_isHermitian H)).2
  have hmin0 : min A.normU
      (Real.sqrt (A.normV * ∑ r : Fin 0, ((Fin.elim0 r : ComplexCanonicalField (Λ := Λ) B)).normW)) ≤
      1 * (A.normV + geom.g) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.sqrt_zero]
    refine (min_le_right _ _).trans ?_
    linarith [s8_armCanonicalField_normV_nonneg A, geom.hg]
  have hbd := hD2 H geom B A A_U (fun _ => 1) 0 Fin.elim0
    hHr hHs hHd hGeom hA_U hAU_herm (fun _ => isUnit_one) le_rfl (fun r => Fin.elim0 r)
    (by simp [hFU_one, s8_armEmbed_one])
    (by change (kronPi (fun _ => (1 : Matrix _ _ ℂ)) * ρ_U * (kronPi (fun _ => 1))ᴴ).trace = 1
        rw [hFU_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact hρ_tr)
    (by change (kronPi (fun _ => (1 : Matrix _ _ ℂ)) * ρ_U * (kronPi (fun _ => 1))ᴴ *
          NormedSpace.exp A_U).trace = 1
        rw [hFU_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact hZ1_tr)
    hmin0
  simpa [hFU_one] using hbd

end TheoremD

end ThermalTriviality
