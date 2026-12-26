-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8D3Seq

/-!
# Section 8.5 Final Theorem: Theorem D(3)

Proves `thm_D_3_proof` using the helpers in `Section8Core`, `Section8Variance`,
`Section8Helpers`, `Section8D3Helpers`, `Section8D3Mirrors`, `Section8D3Gauss`, and `Section8D3Seq`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section TheoremD3Final

open scoped Matrix.Norms.L2Operator

/-! ### Continuous Cauchy-Schwarz for `√f * √g` -/

private lemma d3_integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ ∧
    (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  have hamgm : ∀ (t : ℝ), 0 < t → ∀ x : α,
      Real.sqrt (f x) * Real.sqrt (g x) ≤ (1 / 2 : ℝ) * (t * f x + t⁻¹ * g x) := by
    intro t ht x
    have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (f x) - (Real.sqrt t)⁻¹ * Real.sqrt (g x)) ^ 2 :=
      sq_nonneg _
    have ht1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have ht2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, ht1]
    have htf : (Real.sqrt t * Real.sqrt (f x)) ^ 2 = t * f x := by
      rw [mul_pow, ht1, Real.sq_sqrt (hf_nn x)]
    have htg : ((Real.sqrt t)⁻¹ * Real.sqrt (g x)) ^ 2 = t⁻¹ * g x := by
      rw [mul_pow, ht2, Real.sq_sqrt (hg_nn x)]
    have hcross : Real.sqrt t * Real.sqrt (f x) * ((Real.sqrt t)⁻¹ * Real.sqrt (g x)) =
        Real.sqrt (f x) * Real.sqrt (g x) := by
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      calc Real.sqrt t * Real.sqrt (f x) * ((Real.sqrt t)⁻¹ * Real.sqrt (g x))
          = (Real.sqrt t * (Real.sqrt t)⁻¹) * (Real.sqrt (f x) * Real.sqrt (g x)) := by ring
        _ = 1 * (Real.sqrt (f x) * Real.sqrt (g x)) := by rw [mul_inv_cancel₀ hne]
        _ = Real.sqrt (f x) * Real.sqrt (g x) := one_mul _
    nlinarith [sq_nonneg (Real.sqrt t * Real.sqrt (f x) - (Real.sqrt t)⁻¹ * Real.sqrt (g x))]
  have hint : Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ := by
    refine (((hf.const_mul 1).add (hg.const_mul 1⁻¹)).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact hamgm 1 zero_lt_one x
  refine ⟨hint, ?_⟩
  set F : ℝ := ∫ x, f x ∂μ
  set G : ℝ := ∫ x, g x ∂μ
  have hF_nn : 0 ≤ F := integral_nonneg hf_nn
  have hG_nn : 0 ≤ G := integral_nonneg hg_nn
  have hbound : ∀ t : ℝ, 0 < t →
      (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤ (1 / 2 : ℝ) * (t * F + t⁻¹ * G) := fun t ht => by
    calc (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ)
        ≤ ∫ x, (1 / 2 : ℝ) * (t * f x + t⁻¹ * g x) ∂μ :=
          integral_mono hint (((hf.const_mul t).add (hg.const_mul t⁻¹)).const_mul (1 / 2 : ℝ))
            (hamgm t ht)
      _ = (1 / 2 : ℝ) * (t * F + t⁻¹ * G) := by
          rw [integral_const_mul, integral_add (hf.const_mul t) (hg.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  by_cases hF0 : F = 0
  · rw [hF0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    have hpos : 0 < ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ := hlt
    let I := ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ
    have h1 := hbound ((G + 1) / I) (by positivity)
    rw [hF0, mul_zero, zero_add, inv_div] at h1
    have h2 : I / (G + 1) * G < I := by
      have : G < G + 1 := by linarith
      calc I / (G + 1) * G = I * (G / (G + 1)) := by ring
        _ < I * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr this) hpos
        _ = I := mul_one _
    linarith
  · by_cases hG0 : G = 0
    · rw [hG0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      have hpos : 0 < ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ := hlt
      let I := ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ
      have h1 := hbound (I / (F + 1)) (by positivity)
      rw [hG0, mul_zero, add_zero] at h1
      have h2 : I / (F + 1) * F < I := by
        have : F < F + 1 := by linarith
        calc I / (F + 1) * F = I * (F / (F + 1)) := by ring
          _ < I * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr this) hpos
          _ = I := mul_one _
      linarith
    · have hF_pos : 0 < F := lt_of_le_of_ne hF_nn (Ne.symm hF0)
      have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      let t : ℝ := Real.sqrt (G / F)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hG_pos hF_pos)
      have h1 := hbound t ht_pos
      have htF : t * F = Real.sqrt F * Real.sqrt G := by
        dsimp only [t]; rw [Real.sqrt_div hG_pos.le]
        have hsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF_pos.le
        have hne : Real.sqrt F ≠ 0 := (Real.sqrt_pos.mpr hF_pos).ne'
        calc Real.sqrt G / Real.sqrt F * F
            = Real.sqrt G / Real.sqrt F * (Real.sqrt F * Real.sqrt F) := by rw [hsq]
          _ = Real.sqrt F * Real.sqrt G := by field_simp [hne]
      have htG : t⁻¹ * G = Real.sqrt F * Real.sqrt G := by
        dsimp only [t]; rw [Real.sqrt_div hG_pos.le, inv_div]
        have hsq : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG_pos.le
        have hne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
        calc Real.sqrt F / Real.sqrt G * G
            = Real.sqrt F / Real.sqrt G * (Real.sqrt G * Real.sqrt G) := by rw [hsq]
          _ = Real.sqrt F * Real.sqrt G := by field_simp [hne]
      rw [htF, htG] at h1
      linarith

/-! ### Helper: injectivity of `s8_singleArmKron` -/

private lemma d3_singleArmKron_inj {p : ℕ} {α : Fin p → Type*}
    [∀ l, Fintype (α l)] [∀ l, DecidableEq (α l)] [∀ l, Nonempty (α l)]
    (i : Fin p) {A B : Matrix (α i) (α i) ℂ}
    (h : s8_singleArmKron α i A = s8_singleArmKron α i B) : A = B := by
  ext a b
  let x : ∀ l : Fin p, α l := fun l => if hl : l = i then cast (by rw [hl]) a else Classical.arbitrary (α l)
  let y : ∀ l : Fin p, α l := fun l => if hl : l = i then cast (by rw [hl]) b else Classical.arbitrary (α l)
  have h1 := congrFun (congrFun h x) y
  unfold s8_singleArmKron kronPi at h1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at h1
  have hrest : ∀ (M : Matrix (α i) (α i) ℂ),
      (∏ j ∈ Finset.univ.erase i,
        ((if hl : j = i then hl ▸ M else 1 : Matrix (α j) (α j) ℂ)) (x j) (y j)) = 1 :=
    fun M => Finset.prod_eq_one fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [dite_false, hji, one_apply]
      dsimp only [x, y]
      simp [hji]
  rw [hrest A, hrest B, mul_one, mul_one] at h1
  simpa [x, y] using h1

/-! ### Helper: `SepConeP` matrices are Hermitian -/

private lemma d3_sepConeP_isHermitian {p : ℕ} {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ SepConeP α) :
    σ.IsHermitian := by
  unfold SepConeP at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨M_i, hMi, rfl⟩ := hx
    unfold Matrix.IsHermitian
    rw [kronPi_conjTranspose]
    congr 1; funext i; exact (hMi i).isHermitian.eq
  | zero => exact isHermitian_zero
  | add _ _ _ _ h1 h2 => exact h1.add h2

private lemma d3_Ktot_prod_int {D d p k : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {g : ℝ} (hg : 0 < g)
    (Us : ∀ i : Fin p, Fin k → Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (hU1 : ∀ i r, Us i r * (Us i r)ᴴ = 1) (hU2 : ∀ i r, (Us i r)ᴴ * Us i r = 1)
    (lams : ∀ i : Fin p, Fin k → Config (geom.Uplus i) d → ℝ) :
    let K_tot : (Fin p → Fin k → ℝ) → Matrix (Config Λ d) (Config Λ d) ℂ :=
      fun y => armEmbedPlus geom (kronPi fun i => d3_seqKraus g (Us i) (lams i) (y i))
    ∀ u v : Config Λ d, Integrable (fun y : Fin p → Fin k → ℝ => (K_tot y * (K_tot y)ᴴ) u v) volume := by
  intro K_tot
  let M_i (i : Fin p) (yi : Fin k → ℝ) :
      Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
    d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ
  have hK_eq : ∀ y, K_tot y * (K_tot y)ᴴ = armEmbedPlus geom (kronPi fun i => M_i i (y i)) := fun y => by
    dsimp only [K_tot, M_i]
    rw [s8_armEmbedPlus_conjTranspose, kronPi_conjTranspose, ← s8_armEmbedPlus_mul, kronPi_mul]
  have hint_k : ∀ x z, Integrable (fun y : Fin p → Fin k → ℝ =>
      kronPi (fun i => M_i i (y i)) x z) volume := fun x z => by
    simp only [kronPi]
    exact d3_integrable_fin_prod_complex (fun i yi => M_i i yi (x i) (z i)) fun i => by
      simpa using d3_seqKraus_prod_entry_integrable hg (Us i) (hU1 i) (hU2 i) (lams i)
        (fun _ => 0) (x i) (z i)
  intro u v
  have hrew : (fun y : Fin p → Fin k → ℝ => (K_tot y * (K_tot y)ᴴ) u v) =
      fun y => (1 : Matrix (Config geom.envSitesPlus d) (Config geom.envSitesPlus d) ℂ)
        ((s8_cfgEquivPlus geom).symm u).2 ((s8_cfgEquivPlus geom).symm v).2 *
        kronPi (fun i => M_i i (y i)) ((s8_cfgEquivPlus geom).symm u).1 ((s8_cfgEquivPlus geom).symm v).1 := by
    funext y
    rw [hK_eq y, s8_armEmbedPlus_eq_submatrix]
    simp [submatrix_apply, kroneckerMap_apply, mul_comm]
  rw [hrew]
  exact (hint_k _ _).const_mul _

private lemma d3_measurable_mat_mul {α n : Type*} [MeasurableSpace α] [Fintype n]
    {A B : α → Matrix n n ℂ}
    (hA : ∀ u v, Measurable (fun y => A y u v))
    (hB : ∀ u v, Measurable (fun y => B y u v)) :
    ∀ u v, Measurable (fun y => (A y * B y) u v) := fun u v => by
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun w _ => (hA u w).mul (hB w v)

private lemma d3_trace_mul_hsNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (E Z : Matrix n n ℂ) : ((Eᴴ * E) * (Z * Zᴴ)).trace.re = hsNorm (E * Z) ^ 2 := by
  rw [s8_hsNorm_sq]
  apply congrArg Complex.re
  rw [conjTranspose_mul]
  calc ((Eᴴ * E) * (Z * Zᴴ)).trace = (((Eᴴ * E) * Z) * Zᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Zᴴ * ((Eᴴ * E) * Z)).trace := trace_mul_comm _ Zᴴ
    _ = ((Zᴴ * Eᴴ) * (E * Z)).trace := by simp only [Matrix.mul_assoc]

private lemma d3_s8_ud_sub {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (f g : n → ℝ) :
    s8_ud U f - s8_ud U g = s8_ud U (fun i => f i - g i) := by
  have hneg : -s8_ud U g = s8_ud U (fun i => -g i) := by
    have h1 : -s8_ud U g = (((-1 : ℝ) : ℂ)) • s8_ud U g := by simp
    rw [h1, s8_ud_smul]
    congr 1; funext i; ring
  rw [sub_eq_add_neg, hneg, s8_ud_add]
  apply congrArg (s8_ud U); funext i; ring

/-! ### Theorem D(3) (Section 8.5) -/

set_option maxHeartbeats 800000 in
/-- Theorem D(3) (Theorem 8.1, part (D3), uniform): arbitrary probability measure `π` on a bounded
set `S ⊆ ℝ^k` (`‖θ‖_∞ ≤ M_param`), per-arm commuting generators `Ar r = ∑_i A_{ir}` supported on
`K_i` with `v_r ≤ C₀ g` and `min(u_r, √(v_r w)) ≤ C₀ g`, and normalized components
`A(θ) = b(θ) I + ∑_r θ_r A_r` with `Tr(ρ₀ e^{A(θ)}) = 1`, uniformly over `(Λ, H, geom, Ar, F, π)`. -/
theorem thm_D_3_proof (D d p k R_H maxDeg R_A m_max L_max : ℕ)
    (J_H C_geom C₀ M_param J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hCgeom : 0 < C_geom) (hC₀ : 0 < C₀) (hM : 0 < M_param) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + k + 2) J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom) :
    ∃ c_star C c : ℝ, 0 < c_star ∧ 0 < C ∧ 0 < c ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
        (Ar_U : Fin k →
          Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ)
        (F_i : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
        (π : Measure (Fin k → ℝ)) [IsProbabilityMeasure π]
        (b : (Fin k → ℝ) → ℝ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        (∀ r, (Ar r).toMatrix = armEmbed geom (Ar_U r)) →
        (∀ r, (Ar_U r).IsHermitian) →
        (∀ i r₁ r₂, Commute ((Ar r₁).arm i).toMatrix ((Ar r₂).arm i).toMatrix) →
        (∀ r, (Ar r).normV ≤ C₀ * geom.g) →
        (∀ r, min (Ar r).normU (Real.sqrt ((Ar r).normV * ∑ j : Fin mF, (Fgens j).normW)) ≤
          C₀ * geom.g) →
        (∀ i, IsUnit (F_i i)) →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F_U := kronPi F_i
        let F_full := armEmbed geom F_U
        F_full = (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod →
        let ρ_U := armMarginal geom (gibbsState H.total)
        let ρ₀_U := F_U * ρ_U * F_Uᴴ
        ρ₀_U.trace = 1 →
        (∀ᵐ θ ∂π, ∀ r : Fin k, |θ r| ≤ M_param) →
        let A_θ : (Fin k → ℝ) →
            Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ :=
          fun θ => ((b θ : ℝ) : ℂ) • 1 + ∑ r : Fin k, ((θ r : ℝ) : ℂ) • Ar_U r
        (∀ᵐ θ ∂π, (ρ₀_U * NormedSpace.exp (A_θ θ)).trace = 1) →
        sepDistP ρ_U (F_Uᴴ * (Matrix.of fun x y => ∫ θ, (NormedSpace.exp (A_θ θ)) x y ∂π) * F_U) ≤
          C * Real.exp (-(c * geom.g)) := by
  -- 1. Extract doubled-Gibbs separability constants (`c_star` chosen after `C_ball`)
  let L_evol : ℕ := max 1 ((k + 1) * p * L_max)
  let J_evol : ℝ := max ((M_param / 2) * J_A) (max J_A 1)
  have hJevol_nn : 0 ≤ J_evol := by dsimp only [J_evol]; positivity
  obtain ⟨c_star, C_doub, c_2, hc_star, hC_doub, hc_2, hDoubSep⟩ :=
    doubled_sep_of_admissible_product_filter D d p R_H maxDeg (m_max + k + 2) L_evol
      J_H C_geom J_evol hd hJevol_nn
      (s8_strProfile D d R_A) (fun _ hlam => s8_strProfile_pos D d R_A hd hlam)
      hLoc hGibbs
  -- 2. Split on `k = 0` vs `1 ≤ k`
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨c_star, C_doub, c_2, hc_star, hC_doub, hc_2, ?_⟩
    intro Λ H geom B Ar Ar_U F_i mF Fgens π _ b hHr hHs hHd hGeom
      _ _ _ _ _ hFi_unit hmF hFgens F_U F_full hF_prod ρ_U ρ₀_U hρ₀U_tr _ A_θ hZ_ae
    have : Nonempty (Config Λ d) := s8_config_nonempty hd Λ
    have hH_herm : H.total.IsHermitian := s8_localHam_isHermitian H
    have hgibbs_state : IsState (gibbsState H.total) := s8_gibbsState_isState hH_herm
    let Ω : Matrix (Config Λ d) (Config Λ d) ℂ := psdSqrt (gibbsState H.total)
    have hΩ_herm : Ω.IsHermitian := by
      dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
    have hΩ_sq : Ω * Ω = gibbsState H.total := by
      dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]; exact CFC.sqrt_mul_sqrt_self _ hgibbs_state.1.nonneg
    let ρ₀ : Matrix (Config Λ d) (Config Λ d) ℂ := F_full * gibbsState H.total * F_fullᴴ
    have hρ₀_marg : armMarginal geom ρ₀ = ρ₀_U := by
      dsimp only [ρ₀, F_full, ρ₀_U, ρ_U]
      rw [s8_armEmbed_conjTranspose, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
    have hρ₀_tr : ρ₀.trace = 1 := by
      rw [← s8_armMarginal_trace geom ρ₀, hρ₀_marg, hρ₀U_tr]
    have hQ'_eq_one : (Matrix.of fun x y => ∫ θ, (NormedSpace.exp (A_θ θ)) x y ∂π) = 1 := by
      have hae : ∀ᵐ θ ∂π, NormedSpace.exp (A_θ θ) = 1 := by
        filter_upwards [hZ_ae] with θ hZ1
        have hA_eq : A_θ θ = ((b θ : ℝ) : ℂ) • 1 := by
          dsimp only [A_θ]; simp
        have hexp_sc : NormedSpace.exp (((b θ : ℝ) : ℂ) • (1 : Matrix (∀ i : Fin p, Config (geom.U i) d)
            (∀ i : Fin p, Config (geom.U i) d) ℂ)) =
            ((Real.exp (b θ) : ℝ) : ℂ) • 1 := by
          have h1 : (((b θ : ℝ) : ℂ) • (1 : Matrix (∀ i : Fin p, Config (geom.U i) d)
              (∀ i : Fin p, Config (geom.U i) d) ℂ)) =
              diagonal (fun _ => ((b θ : ℝ) : ℂ)) := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [h1, Matrix.exp_diagonal]
          ext i j; by_cases h : i = j
          · subst h; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
          · simp [h]
        rw [hA_eq, hexp_sc] at hZ1 ⊢
        rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, hρ₀U_tr, smul_eq_mul, mul_one] at hZ1
        rw [hZ1, one_smul]
      ext x y
      simp only [of_apply]
      have hcongr : (fun θ => (NormedSpace.exp (A_θ θ)) x y) =ᵐ[π]
          fun _ => (1 : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) x y :=
        hae.mono fun θ hθ => by dsimp only; rw [hθ]
      rw [integral_congr_ae hcongr, integral_const]
      simp [measureReal_def]
    rw [hQ'_eq_one, polar_reduction_sepDistP ρ_U 1 F_i hFi_unit Matrix.PosDef.one]
    have hΨ₀_mul_star : (F_full * Ω) * (F_full * Ω)ᴴ = ρ₀ := by
      dsimp only [ρ₀]
      simp only [conjTranspose_mul, hΩ_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ω Ω F_fullᴴ, hΩ_sq]
    have hΨ₀_sq : hsNorm (F_full * Ω) ^ 2 = 1 := by
      rw [s8_hsNorm_sq, trace_mul_comm, hΨ₀_mul_star, hρ₀_tr]; simp
    obtain ⟨F_K, hFK_unit, hFK_eq⟩ := s8_fgens_prod_eq_armEmbedK hp geom Fgens hFgens
    have hFfull_K : F_full = armEmbedK geom (kronPi F_K) := hF_prod.trans hFK_eq
    have hL_le : L_max ≤ L_evol := by
      dsimp only [L_evol]
      have h1 : L_max ≤ 1 * p * L_max := by
        rw [one_mul]; exact Nat.le_mul_of_pos_left L_max (by omega)
      exact h1.trans (le_max_right _ _)
    have hJ_le : J_A ≤ J_evol := le_trans (le_max_left J_A 1) (le_max_right _ _)
    have hG0_adm : IsAdmissibleLineEvol geom (m_max + 0 + 2) L_evol
        (s8_strProfile D d R_A) J_evol (armEmbedK geom (kronPi F_K)) := by
      rw [← hFfull_K, hF_prod]
      exact s8_isAdmissibleLineEvol_F geom Fgens (by omega) hL_le hJA hJ_le hFgens
    obtain ⟨σ₀_plus, hσ₀_plus_mem, hσ₀_plus_bd⟩ :=
      hDoubSep H geom F_K hHr hHs hHd hGeom hFK_unit hG0_adm
        (by change hsNorm (armEmbedK geom (kronPi F_K) * Ω) ^ 2 = 1; rw [← hFfull_K]; exact hΨ₀_sq)
    let σ₀_U := s8_traceDoubledPlusToU geom σ₀_plus
    have hσ₀_U_mem : σ₀_U ∈ SepConeP (fun i => Config (geom.U i) d) :=
      s8_traceDoubledPlusToU_sepConeP geom hσ₀_plus_mem.1
    let : Nonempty {σ : Matrix (∀ i : Fin p, Config (geom.U i) d) _ ℂ //
        σ ∈ SepConeP (fun i => Config (geom.U i) d)} :=
      ⟨⟨0, (AddSubmonoid.closure (productPSDP _)).zero_mem⟩⟩
    have hbdd : BddBelow (Set.range fun σ : {σ // σ ∈ SepConeP (fun i => Config (geom.U i) d)} =>
        traceNorm (psdSqrt 1 * (ρ₀_U - σ.1) * psdSqrt 1)) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact s8_traceNorm_nonneg _⟩
    refine (ciInf_le hbdd ⟨σ₀_U, hσ₀_U_mem⟩).trans ?_
    have hs1 : psdSqrt (1 : Matrix (∀ i : Fin p, Config (geom.U i) d) _ ℂ) = 1 := by
      rw [p1_sqrt Matrix.PosSemidef.one]
      exact (CFC.sqrt_eq_iff (1 : Matrix _ _ ℂ) 1 (by simp) (by simp)).mpr (by simp)
    rw [hs1, Matrix.one_mul, Matrix.mul_one]
    have hm : ρ₀_U = s8_traceDoubledPlusToU geom (doubledArmMarginalPlus geom (F_full * Ω)) := by
      rw [s8_traceDoubledPlusToU_doubledArmMarginalPlus, hΨ₀_mul_star, hρ₀_marg]
    rw [hm, ← s8_traceDoubledPlusToU_sub]
    calc traceNorm (s8_traceDoubledPlusToU geom (doubledArmMarginalPlus geom (F_full * Ω) - σ₀_plus))
        ≤ traceNorm (doubledArmMarginalPlus geom (F_full * Ω) - σ₀_plus) :=
          s8_traceDoubledPlusToU_traceNorm_le geom _
      _ ≤ C_doub * Real.exp (-(c_2 * geom.g)) := by rw [hFfull_K]; exact hσ₀_plus_bd
  -- 3. Main case: `1 ≤ k`
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C_mir, hC_mir, hMir⟩ :=
    s8_d3_mirrors_and_comm D d p k R_H maxDeg R_A m_max L_max J_H c_star C_geom C₀ M_param J_A
      hD hd hp hJH hc_star hCgeom hC₀ hM hJA hLoc
  -- Choose uniform constants `(α, σ, C_σ, s_0, C_tail, C_out, c_out)`
  let α : ℝ := c_2 / (4 * (p : ℝ) * (k : ℝ) * M_param)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let σ : ℝ := min 1 (α / (4 * C_mir))
  have hσ_pos : 0 < σ := lt_min zero_lt_one (by positivity)
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  obtain ⟨C_σ, hC_σ, hMir_σ⟩ := hMir σ hσ_pos hσ_le1
  let B_quad : ℝ := 2 * C_σ + 2 + (k : ℝ) * C_σ ^ 2 / 2
  have hBquad_pos : 0 < B_quad := by dsimp only [B_quad]; positivity
  let s_0 : ℝ := min 1 (α / (4 * B_quad))
  have hs0_pos : 0 < s_0 := lt_min zero_lt_one (by positivity)
  have hs0_le1 : s_0 ≤ 1 := min_le_left _ _
  let C_tail : ℝ := 2 * (p : ℝ) * (k : ℝ) * (2 : ℝ) ^ k * Real.exp (2 * C_σ)
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  let C_out : ℝ := 2 * Real.sqrt C_tail + C_doub
  let c_out : ℝ := min (c_2 / 2) (α * s_0 / 2)
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  have hcout_pos : 0 < c_out := lt_min (by positivity) (by positivity)
  refine ⟨c_star, C_out, c_out, hc_star, hCout_pos, hcout_pos, ?_⟩
  intro Λ H geom B Ar Ar_U F_i mF Fgens π _ b hHr hHs hHd hGeom
    hAr_U hAr_herm hAr_comm hv_bd hmin_bd hFi_unit hmF hFgens F_U F_full hF_prod
    ρ_U ρ₀_U hρ₀U_tr hθ_bd A_θ hZ_ae
  let α_U : Fin p → Type := fun i => Config (geom.U i) d
  let α_plus : Fin p → Type := fun i => Config (geom.Uplus i) d
  haveI : Nonempty (Config Λ d) := s8_config_nonempty hd Λ
  haveI : ∀ i : Fin p, Nonempty (α_U i) := fun i => s8_config_nonempty hd (geom.U i)
  haveI : ∀ i : Fin p, Nonempty (α_plus i) := fun i => s8_config_nonempty hd (geom.Uplus i)
  have hg_pos : 0 < geom.g := by linarith [geom.hg]
  have hH_herm : H.total.IsHermitian := s8_localHam_isHermitian H
  have hgibbs_state : IsState (gibbsState H.total) := s8_gibbsState_isState hH_herm
  let Ω : Matrix (Config Λ d) (Config Λ d) ℂ := psdSqrt (gibbsState H.total)
  let ρ₀ : Matrix (Config Λ d) (Config Λ d) ℂ := F_full * gibbsState H.total * F_fullᴴ
  have hΩ_herm : Ω.IsHermitian := by
    dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hΩ_sq : Ω * Ω = gibbsState H.total := by
    dsimp only [Ω]; rw [p1_sqrt hgibbs_state.1]; exact CFC.sqrt_mul_sqrt_self _ hgibbs_state.1.nonneg
  have hρ₀_marg : armMarginal geom ρ₀ = ρ₀_U := by
    dsimp only [ρ₀, F_full, ρ₀_U, ρ_U]
    rw [s8_armEmbed_conjTranspose, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
  have hρ₀_psd : ρ₀.PosSemidef := hgibbs_state.1.mul_mul_conjTranspose_same F_full
  have hρ₀_tr : ρ₀.trace = 1 := by
    rw [← s8_armMarginal_trace geom ρ₀, hρ₀_marg, hρ₀U_tr]
  have hρ₀U_state : IsState ρ₀_U :=
    ⟨by rw [← hρ₀_marg]; exact s8_armMarginal_posSemidef geom hρ₀_psd, hρ₀U_tr⟩
  -- 4. Carathéodory reduction of `Q' = ∫ θ, exp(A_θ θ) dπ`
  let Q' : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    Matrix.of fun x y => ∫ θ, (NormedSpace.exp (A_θ θ)) x y ∂π
  obtain ⟨N, hN_ge1, w, θv, b_eff, hw_nn, hw_sum, hθv_bd, hZa_U_tr, hQ'_cara⟩ :=
    s8_caratheodory_Q_prime hM ρ₀_U hρ₀U_state Ar_U hAr_herm π b hθ_bd hZ_ae
  let A_a_U (a : Fin N) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    ((b_eff a : ℝ) : ℂ) • 1 + ∑ r : Fin k, ((θv a r : ℝ) : ℂ) • Ar_U r
  let A_a_full (a : Fin N) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    ((b_eff a : ℝ) : ℂ) • 1 + ∑ r : Fin k, ((θv a r : ℝ) : ℂ) • (Ar r).toMatrix
  have hQ'_sum : Q' = ∑ a : Fin N, ((w a : ℝ) : ℂ) • NormedSpace.exp (A_a_U a) := hQ'_cara
  -- 5. Simultaneous arm diagonalization of `A_Ui i r := s8_armFieldLoc (Ar r) i`
  let A_Ui (i : Fin p) (r : Fin k) : Matrix (α_U i) (α_U i) ℂ := s8_armFieldLoc (Ar r) i
  have hAUi_herm : ∀ i r, (A_Ui i r).IsHermitian := fun i r => s8_armFieldLoc_isHermitian (Ar r) i
  have hAUi_comm : ∀ i r₁ r₂, Commute (A_Ui i r₁) (A_Ui i r₂) := fun i r₁ r₂ => by
    have h1 := (hAr_comm i r₁ r₂).eq
    rw [s8_armField_arm_eq_armEmbed (Ar r₁) i, s8_armField_arm_eq_armEmbed (Ar r₂) i,
      ← s8_armEmbed_mul, ← s8_armEmbed_mul, ← d3_singleArmKron_mul, ← d3_singleArmKron_mul] at h1
    exact d3_singleArmKron_inj i (s8_armEmbed_inj hd geom h1)
  have hAr_U_sum : ∀ r : Fin k, Ar_U r = ∑ i : Fin p, s8_singleArmKron α_U i (A_Ui i r) := fun r => by
    apply s8_armEmbed_inj hd geom
    rw [← hAr_U r, s8_armEmbed_finset_sum]
    unfold ArmCanonicalField.toMatrix
    exact Finset.sum_congr rfl fun i _ => s8_armField_arm_eq_armEmbed (Ar r) i
  obtain ⟨U_Ai, hUAi_exists⟩ := Classical.axiomOfChoice fun i : Fin p =>
    show ∃ U : Matrix (α_U i) (α_U i) ℂ, ∃ lam : Fin k → α_U i → ℝ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ r, A_Ui i r = s8_ud U (lam r) from by
      obtain ⟨U, lam, h1, h2, h3⟩ :=
        s8_commuting_hermitian_simul_diag k (A_Ui i) (hAUi_herm i) (hAUi_comm i)
      exact ⟨U, lam, h1, h2, h3⟩
  obtain ⟨lam_Ai, hUAi_spec⟩ := Classical.axiomOfChoice hUAi_exists
  let U_prod : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ := kronPi U_Ai
  have hUprod1 : U_prod * U_prodᴴ = 1 := by
    dsimp only [U_prod]; rw [kronPi_conjTranspose, kronPi_mul]
    have : (fun i => U_Ai i * (U_Ai i)ᴴ) = fun _ => 1 := funext fun i => (hUAi_spec i).1
    rw [this, kronPi_one]
  have hUprod2 : U_prodᴴ * U_prod = 1 := by
    dsimp only [U_prod]; rw [kronPi_conjTranspose, kronPi_mul]
    have : (fun i => (U_Ai i)ᴴ * U_Ai i) = fun _ => 1 := funext fun i => (hUAi_spec i).2.1
    rw [this, kronPi_one]
  have hAr_U_ud : ∀ r : Fin k,
      Ar_U r = s8_ud U_prod (fun z => ∑ i : Fin p, lam_Ai i r (z i)) := fun r => by
    rw [hAr_U_sum r]
    have hterm : ∀ i : Fin p, s8_singleArmKron α_U i (A_Ui i r) =
        s8_ud U_prod (fun z => lam_Ai i r (z i)) := fun i => by
      rw [(hUAi_spec i).2.2 r]
      exact s8_singleArmKron_ud U_Ai (fun l => (hUAi_spec l).1) i (lam_Ai i r)
    simp_rw [hterm]
    exact s8_ud_finset_sum U_prod Finset.univ (fun i z => lam_Ai i r (z i))
  let Λ_a (a : Fin N) (z : ∀ i, α_U i) : ℝ :=
    b_eff a + ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i)
  have hAa_U_ud : ∀ a : Fin N, A_a_U a = s8_ud U_prod (Λ_a a) := fun a => by
    dsimp only [A_a_U, Λ_a]
    have h1 : (((b_eff a : ℝ) : ℂ) • (1 : Matrix (∀ i, α_U i) _ ℂ)) =
        s8_ud U_prod (fun _ => b_eff a) := (s8_ud_const hUprod1 (b_eff a)).symm
    have hsum : (∑ r : Fin k, ((θv a r : ℝ) : ℂ) • Ar_U r) =
        s8_ud U_prod (fun z => ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i)) := by
      have hterm : ∀ r : Fin k, ((θv a r : ℝ) : ℂ) • Ar_U r =
          s8_ud U_prod (fun z => θv a r * ∑ i : Fin p, lam_Ai i r (z i)) := fun r => by
        rw [hAr_U_ud r, s8_ud_smul]
      simp_rw [hterm]
      exact s8_ud_finset_sum U_prod Finset.univ _
    rw [h1, hsum, s8_ud_add]
  have hAa_U_herm : ∀ a : Fin N, (A_a_U a).IsHermitian := fun a => by
    rw [hAa_U_ud a]; exact s8_ud_conjTranspose U_prod (Λ_a a)
  have hAa_embed : ∀ a : Fin N, A_a_full a = armEmbed geom (A_a_U a) := fun a => by
    dsimp only [A_a_full, A_a_U]
    rw [s8_armEmbed_add, s8_armEmbed_smul, s8_armEmbed_one, s8_armEmbed_finset_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [s8_armEmbed_smul, hAr_U r]
  have hexpAa_embed : ∀ (a : Fin N) (c : ℂ),
      NormedSpace.exp (c • A_a_full a) = armEmbed geom (NormedSpace.exp (c • A_a_U a)) := fun a c => by
    rw [hAa_embed a, ← s8_armEmbed_smul, s8_armEmbed_exp_smul_herm geom (hAa_U_herm a) c]
  have hQ'_ud : Q' = s8_ud U_prod (fun z => ∑ a : Fin N, w a * Real.exp (Λ_a a z)) := by
    rw [hQ'_sum]
    have hterm : ∀ a : Fin N, ((w a : ℝ) : ℂ) • NormedSpace.exp (A_a_U a) =
        s8_ud U_prod (fun z => w a * Real.exp (Λ_a a z)) := fun a => by
      rw [hAa_U_ud a, s8_exp_ud hUprod1 hUprod2, s8_ud_smul]
    simp_rw [hterm]
    exact s8_ud_finset_sum U_prod Finset.univ _
  have hQ'_eig_pos : ∀ z : ∀ i, α_U i, 0 < ∑ a : Fin N, w a * Real.exp (Λ_a a z) := fun z => by
    have hex : ∃ a : Fin N, 0 < w a := by
      by_contra hall; push Not at hall
      have h0 : ∑ a : Fin N, w a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hw_nn a)
      linarith
    obtain ⟨a₀, ha₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos _))
      (Finset.single_le_sum (f := fun a : Fin N => w a * Real.exp (Λ_a a z))
        (fun a _ => mul_nonneg (hw_nn a) (Real.exp_pos _).le) (Finset.mem_univ a₀))
  have hQ'_pd : Q'.PosDef := by
    rw [hQ'_ud]; exact s8_ud_pd hUprod1 hQ'_eig_pos
  have hsQ'_ud : psdSqrt Q' =
      s8_ud U_prod (fun z => Real.sqrt (∑ a : Fin N, w a * Real.exp (Λ_a a z))) := by
    unfold psdSqrt; rw [hQ'_ud, s8_cfc_ud hUprod1 hUprod2]
  have hsQ'_herm : (psdSqrt Q').IsHermitian := by
    rw [hsQ'_ud]; exact s8_ud_conjTranspose U_prod _
  have hsQ'_sq : psdSqrt Q' * psdSqrt Q' = Q' := by
    rw [p1_sqrt hQ'_pd.posSemidef]
    exact CFC.sqrt_mul_sqrt_self _ hQ'_pd.posSemidef.nonneg
  -- 6. Polar reduction from `ρ_U` to `ρ₀_U`
  change sepDistP ρ_U (F_Uᴴ * Q' * F_U) ≤ C_out * Real.exp (-(c_out * geom.g))
  rw [polar_reduction_sepDistP ρ_U Q' F_i hFi_unit hQ'_pd]
  -- 7. Component states `Ψ_a a` and doubled-state separability `σ_plus a`
  let Ψ₀ : Matrix (Config Λ d) (Config Λ d) ℂ := F_full * Ω
  let Ψ_a (a : Fin N) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) * F_full * Ω
  have hΨ₀_mul_star : Ψ₀ * Ψ₀ᴴ = ρ₀ := by
    dsimp only [Ψ₀, ρ₀]
    simp only [conjTranspose_mul, hΩ_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ω Ω F_fullᴴ, hΩ_sq]
  have hΨa_eq_tilted : ∀ a : Fin N,
      Ψ_a a = tiltedPsi ρ₀ (∑ r : Fin k, ((θv a r : ℝ) : ℂ) • (Ar r).toMatrix) F_full Ω 1 := by
    intro a
    let S_a : Matrix (Config Λ d) (Config Λ d) ℂ := ∑ r : Fin k, ((θv a r : ℝ) : ℂ) • (Ar r).toMatrix
    have hAa_split : A_a_full a = ((b_eff a : ℝ) : ℂ) • 1 + S_a := rfl
    have hexp_sc : ∀ c : ℝ,
        NormedSpace.exp (((c : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)) =
          ((Real.exp c : ℝ) : ℂ) • 1 := fun c => by
      have h1 : (((c : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)) =
          diagonal (fun _ => ((c : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [h1, Matrix.exp_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      · simp [h]
    have hZ_full : (ρ₀ * NormedSpace.exp (A_a_full a)).trace = 1 := by
      have h1 : NormedSpace.exp (A_a_full a) = armEmbed geom (NormedSpace.exp (A_a_U a)) := by
        simpa using hexpAa_embed a 1
      rw [h1, ← s8_armMarginal_trace geom, s8_armMarginal_mul_armEmbed, hρ₀_marg, hZa_U_tr a]
    have hexpA_fac : NormedSpace.exp (A_a_full a) =
        ((Real.exp (b_eff a) : ℝ) : ℂ) • NormedSpace.exp S_a := by
      rw [hAa_split, Matrix.exp_add_of_commute _ _ ((Commute.one_left S_a).smul_left _),
        hexp_sc (b_eff a), Matrix.smul_mul, Matrix.one_mul]
    rw [hexpA_fac, Matrix.mul_smul, trace_smul, smul_eq_mul] at hZ_full
    have hZ_re : Real.exp (b_eff a) * tiltedZ ρ₀ S_a 1 = 1 := by
      have hre := congrArg Complex.re hZ_full
      rw [Complex.re_ofReal_mul] at hre
      simpa [tiltedZ] using hre
    have hZ_pos : 0 < tiltedZ ρ₀ S_a 1 := by
      have hpos_e := Real.exp_pos (b_eff a)
      nlinarith
    have hsqrt_inv : (Real.sqrt (tiltedZ ρ₀ S_a 1))⁻¹ = Real.exp (b_eff a / 2) := by
      have hinv : (tiltedZ ρ₀ S_a 1)⁻¹ = Real.exp (b_eff a) :=
        (eq_inv_of_mul_eq_one_left hZ_re).symm
      rw [← Real.sqrt_inv, hinv]
      have hsplit : b_eff a = b_eff a / 2 + b_eff a / 2 := by ring
      conv_lhs => rw [hsplit]
      rw [Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    unfold tiltedPsi tiltedJ
    rw [hsqrt_inv]
    have hhalf_eq : (1 / 2 : ℂ) • A_a_full a =
        (((b_eff a / 2 : ℝ) : ℂ) • 1) + (((1 / 2 : ℝ) : ℂ) • S_a) := by
      rw [hAa_split, smul_add, smul_smul]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; norm_num
    have hexp_half : NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) =
        ((Real.exp (b_eff a / 2) : ℝ) : ℂ) • NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • S_a) := by
      rw [hhalf_eq, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
        hexp_sc (b_eff a / 2), Matrix.smul_mul, Matrix.one_mul]
    dsimp only [Ψ_a]
    rw [hexp_half, Matrix.smul_mul, Matrix.smul_mul]
  have hΨa_sq : ∀ a : Fin N, hsNorm (Ψ_a a) ^ 2 = 1 := fun a => by
    have h1 : (NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a)).IsHermitian := by
      rw [hexpAa_embed a (1 / 2 : ℂ)]
      unfold Matrix.IsHermitian
      rw [s8_armEmbed_conjTranspose, (by simpa using s8_exp_real_smul_herm (hAa_U_herm a) (1 / 2) :
        (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)).IsHermitian).eq]
    have hmul : Ψ_a a * (Ψ_a a)ᴴ =
        NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) * ρ₀ *
          NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) := by
      have hΨ_eq : Ψ_a a = NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) * Ψ₀ := by
        dsimp only [Ψ_a, Ψ₀]; simp only [Matrix.mul_assoc]
      rw [hΨ_eq, conjTranspose_mul, h1.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Ψ₀ Ψ₀ᴴ, hΨ₀_mul_star]
      simp only [Matrix.mul_assoc]
    have hZ_full : (ρ₀ * NormedSpace.exp (A_a_full a)).trace = 1 := by
      have h2 : NormedSpace.exp (A_a_full a) = armEmbed geom (NormedSpace.exp (A_a_U a)) := by
        simpa using hexpAa_embed a 1
      rw [h2, ← s8_armMarginal_trace geom, s8_armMarginal_mul_armEmbed, hρ₀_marg, hZa_U_tr a]
    rw [s8_hsNorm_sq, trace_mul_comm, hmul, trace_mul_cycle,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    have hhalf_add : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    rw [hhalf_add, one_smul, trace_mul_comm, hZ_full]; simp
  obtain ⟨F_K, hFK_unit, hFK_eq⟩ := s8_fgens_prod_eq_armEmbedK hp geom Fgens hFgens
  have hFfull_K : F_full = armEmbedK geom (kronPi F_K) := hF_prod.trans hFK_eq
  have hσ_plus_exists : ∀ a : Fin N,
      ∃ σ_p ∈ SepStateP (fun i => α_plus i × α_plus i),
        traceNorm (doubledArmMarginalPlus geom (Ψ_a a) - σ_p) ≤
          C_doub * Real.exp (-(c_2 * geom.g)) := fun a => by
    let c_a : Fin k → ℂ := fun r => ((θv a r / 2 : ℝ) : ℂ)
    let b_a : ℂ := ((b_eff a / 2 : ℝ) : ℂ)
    have hhalf_eq : (1 / 2 : ℂ) • A_a_full a =
        b_a • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) + ∑ r : Fin k, c_a r • (Ar r).toMatrix := by
      dsimp only [A_a_full, b_a, c_a]
      rw [smul_add, Finset.smul_sum, smul_smul]
      congr 1
      · congr 1; push_cast; ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_smul]; congr 1; push_cast; ring
    obtain ⟨A_K, hAK_unit, hAK_eq⟩ := s8_armComb_exp_eq_armEmbedK hp geom Ar c_a b_a
    rw [← hhalf_eq] at hAK_eq
    let G_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
      fun i => A_K i * F_K i
    have hG_eq : NormedSpace.exp ((1 / 2 : ℂ) • A_a_full a) * F_full =
        armEmbedK geom (kronPi G_K) := by
      rw [hAK_eq, hFfull_K, ← s8_armEmbedK_mul, kronPi_mul]
    have hL1 : L_max ≤ L_evol := by
      dsimp only [L_evol]
      have : L_max ≤ (k + 1) * p * L_max := Nat.le_mul_of_pos_left L_max (by positivity)
      exact this.trans (le_max_right _ _)
    have hL2 : k * p * L_max ≤ L_evol := by
      dsimp only [L_evol]
      have : k * p * L_max ≤ (k + 1) * p * L_max :=
        Nat.mul_le_mul_right L_max (Nat.mul_le_mul_right p (Nat.le_succ k))
      exact this.trans (le_max_right _ _)
    have hJ1 : J_A ≤ J_evol := le_trans (le_max_left J_A 1) (le_max_right _ _)
    have hJ2 : ∀ r : Fin k, ‖c_a r‖ * J_A ≤ J_evol := fun r => by
      dsimp only [c_a]
      have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, h2]
      have h1 : |θv a r| / 2 ≤ M_param / 2 := div_le_div_of_nonneg_right (hθv_bd a r) zero_le_two
      exact (mul_le_mul_of_nonneg_right h1 hJA).trans (le_max_left _ _)
    have hG_adm : IsAdmissibleLineEvol geom (m_max + k + 2) L_evol
        (s8_strProfile D d R_A) J_evol (armEmbedK geom (kronPi G_K)) := by
      rw [← hG_eq, hF_prod, hhalf_eq]
      exact s8_isAdmissibleLineEvol_cons_armComb geom Ar c_a b_a Fgens
        (by omega) hL1 hL2 hJA hJ1 hJ2 hFgens
    obtain ⟨σ_p, hσ_mem, hσ_bd⟩ :=
      hDoubSep H geom G_K hHr hHs hHd hGeom (fun i => (hAK_unit i).mul (hFK_unit i)) hG_adm
        (by change hsNorm (armEmbedK geom (kronPi G_K) * Ω) ^ 2 = 1; rw [← hG_eq]; exact hΨa_sq a)
    refine ⟨σ_p, hσ_mem, ?_⟩
    dsimp only [Ψ_a]; rw [hG_eq]; exact hσ_bd
  obtain ⟨σ_plus, hσ_plus_spec⟩ := Classical.axiomOfChoice hσ_plus_exists
  -- 8. Mirrors `D_loc i r`, local diagonalization `(Us i r, lams i r)`, and sequential Gaussian Kraus
  obtain ⟨D_loc, hDloc_herm, hDloc_supp, hDloc_mom, hDloc_comm⟩ :=
    hMir_σ H geom B Ar mF Fgens hHr hHs hHd hGeom hAr_comm hv_bd hmin_bd hmF hFgens
  obtain ⟨D_plus, hDplus_both⟩ := Classical.axiomOfChoice fun i : Fin p =>
    Classical.axiomOfChoice fun r : Fin k =>
      show ∃ D_p : Matrix (α_plus i) (α_plus i) ℂ,
          D_loc i r = d3_liftPlus geom i D_p ∧ D_p.IsHermitian from by
        obtain ⟨D_p, h1, h2⟩ := s8_extract_uplus geom i (hDloc_supp i r)
        exact ⟨D_p, h1, h2 hd (hDloc_herm i r)⟩
  obtain ⟨Us, hUs_exists⟩ := Classical.axiomOfChoice fun i : Fin p =>
    Classical.axiomOfChoice fun r : Fin k =>
      show ∃ U : Matrix (α_plus i) (α_plus i) ℂ, ∃ lam : α_plus i → ℝ,
          U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ D_plus i r = s8_ud U lam from by
        obtain ⟨U, lam, h1, h2, h3, -, -⟩ := s8_spec (D_plus i r) (hDplus_both i r).2
        exact ⟨U, lam, h1, h2, h3⟩
  obtain ⟨lams, hUs_spec⟩ := Classical.axiomOfChoice fun i : Fin p =>
    Classical.axiomOfChoice (hUs_exists i)
  have hU1 : ∀ i r, Us i r * (Us i r)ᴴ = 1 := fun i r => (hUs_spec i r).1
  have hU2 : ∀ i r, (Us i r)ᴴ * Us i r = 1 := fun i r => (hUs_spec i r).2.1
  have hD_lift_eq : ∀ i r, D_loc i r = d3_liftPlus geom i (s8_ud (Us i r) (lams i r)) := fun i r => by
    rw [(hDplus_both i r).1, (hUs_spec i r).2.2]
  let K_tot (y : Fin p → Fin k → ℝ) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    armEmbedPlus geom (kronPi fun i => d3_seqKraus geom.g (Us i) (lams i) (y i))
  let K_doub (y : Fin p → Fin k → ℝ) :
      Matrix (∀ i : Fin p, α_plus i × α_plus i) (∀ i : Fin p, α_plus i × α_plus i) ℂ :=
    kronPi fun i =>
      (1 : Matrix (α_plus i) (α_plus i) ℂ) ⊗ₖ (d3_seqKraus geom.g (Us i) (lams i) (y i))ᵀ
  let ω_y (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    armMarginal geom (Ψ₀ * (K_tot y * (K_tot y)ᴴ) * Ψ₀ᴴ)
  let ω_ay (a : Fin N) (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * ω_y y * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)
  let σ_ay (a : Fin N) (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    s8_traceDoubledPlusToU geom (K_doub y * σ_plus a * (K_doub y)ᴴ)
  have hωy_psd : ∀ y, (ω_y y).PosSemidef := fun y => by
    dsimp only [ω_y]
    have h1 : (Ψ₀ * (K_tot y * (K_tot y)ᴴ) * Ψ₀ᴴ) = (Ψ₀ * K_tot y) * 1 * (Ψ₀ * K_tot y)ᴴ := by
      rw [Matrix.mul_one]
      conv_rhs => rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact s8_armMarginal_posSemidef geom (Matrix.PosSemidef.one.mul_mul_conjTranspose_same _)
  have hω_ay_doub : ∀ a y,
      ω_ay a y = s8_traceDoubledPlusToU geom (K_doub y * doubledArmMarginalPlus geom (Ψ_a a) * (K_doub y)ᴴ) := by
    intro a y
    have h1 := s8_doubledArmMarginalPlus_mul geom (Ψ_a a) (fun _ => 1)
      (fun i => d3_seqKraus geom.g (Us i) (lams i) (y i))
    rw [kronPi_one, s8_armEmbedPlus_one, Matrix.one_mul] at h1
    dsimp only [K_doub, ω_ay, ω_y, K_tot]
    rw [← h1, s8_traceDoubledPlusToU_doubledArmMarginalPlus]
    have hΨ_eq : Ψ_a a = armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) * Ψ₀ := by
      dsimp only [Ψ_a, Ψ₀]; rw [hexpAa_embed a (1 / 2 : ℂ), Matrix.mul_assoc]
    have hexp_h : (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)).IsHermitian := by
      simpa using s8_exp_real_smul_herm (hAa_U_herm a) (1 / 2)
    conv_rhs => rw [hΨ_eq, conjTranspose_mul, conjTranspose_mul, s8_armEmbed_conjTranspose, hexp_h.eq]
    have hassoc :
        armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) * Ψ₀ *
          armEmbedPlus geom (kronPi fun i => d3_seqKraus geom.g (Us i) (lams i) (y i)) *
          ((armEmbedPlus geom (kronPi fun i => d3_seqKraus geom.g (Us i) (lams i) (y i)))ᴴ *
            (Ψ₀ᴴ * armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)))) =
        armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) *
          (Ψ₀ * (armEmbedPlus geom (kronPi fun i => d3_seqKraus geom.g (Us i) (lams i) (y i)) *
            (armEmbedPlus geom (kronPi fun i => d3_seqKraus geom.g (Us i) (lams i) (y i)))ᴴ) * Ψ₀ᴴ) *
          armEmbed geom (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, s8_armMarginal_mul_armEmbed, s8_armMarginal_armEmbed_mul]
  have hω_ay_psd : ∀ a y, (ω_ay a y).PosSemidef := fun a y => by
    rw [hω_ay_doub a y]
    exact s8_traceDoubledPlusToU_posSemidef geom
      ((s8_doubledArmMarginalPlus_posSemidef geom (Ψ_a a)).mul_mul_conjTranspose_same (K_doub y))
  have hσ_ay_mem : ∀ a y, σ_ay a y ∈ SepConeP α_U := fun a y =>
    s8_traceDoubledPlusToU_sepConeP geom (sepConeP_conj_kronPi _ (hσ_plus_spec a).1.1)
  -- Integrability of `y ↦ K_tot y * (K_tot y)ᴴ` and completeness `∫ ω_y = ρ₀_U`
  have hKtot_int : ∀ u v : Config Λ d,
      Integrable (fun y : Fin p → Fin k → ℝ => (K_tot y * (K_tot y)ᴴ) u v) volume :=
    d3_Ktot_prod_int geom hg_pos Us hU1 hU2 lams
  let L_ω : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    { toFun := fun X => armMarginal geom (Ψ₀ * X * Ψ₀ᴴ)
      map_add' := fun X Y => by
        rw [Matrix.mul_add, Matrix.add_mul, s8_armMarginal_add]
      map_smul' := fun c X => by
        ext a b
        rw [Matrix.mul_smul, Matrix.smul_mul]
        change (∑ e, (c • (Ψ₀ * X * Ψ₀ᴴ)) _ _) = c * (∑ e, (Ψ₀ * X * Ψ₀ᴴ) _ _)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] }
  have hω_lin := s8_matIntegral_linear volume L_ω (fun y => K_tot y * (K_tot y)ᴴ) hKtot_int
  have hωy_int : ∀ x z, Integrable (fun y : Fin p → Fin k → ℝ => ω_y y x z) volume := hω_lin.1
  have hωy_complete : s8_matIntegral volume ω_y = ρ₀_U := by
    have h1 : s8_matIntegral volume ω_y = L_ω (s8_matIntegral volume fun y => K_tot y * (K_tot y)ᴴ) :=
      hω_lin.2.symm
    rw [h1, d3_armSeqKraus_complete geom hg_pos Us hU1 hU2 lams]
    dsimp only [L_ω, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_one, hΨ₀_mul_star, hρ₀_marg]
  -- Continuous Kraus contractivity for every component `a : Fin N`
  have hdoub_int : ∀ a : Fin N,
      Integrable (fun y : Fin p → Fin k → ℝ => traceNorm (ω_ay a y - σ_ay a y)) volume ∧
      (∫ y : Fin p → Fin k → ℝ, traceNorm (ω_ay a y - σ_ay a y)) ≤
        C_doub * Real.exp (-(c_2 * geom.g)) := fun a => by
    have hΔ_herm : (doubledArmMarginalPlus geom (Ψ_a a) - σ_plus a).IsHermitian :=
      (s8_doubledArmMarginalPlus_posSemidef geom (Ψ_a a)).isHermitian.sub
        (d3_sepConeP_isHermitian (hσ_plus_spec a).1.1)
    have ⟨hint, hle⟩ := d3_gauss_instrument_traceNorm_int_le geom hg_pos Us hU1 hU2 lams hΔ_herm
    have heq : (fun y : Fin p → Fin k → ℝ => traceNorm (ω_ay a y - σ_ay a y)) =
        fun y => traceNorm (s8_traceDoubledPlusToU geom
          (K_doub y * (doubledArmMarginalPlus geom (Ψ_a a) - σ_plus a) * (K_doub y)ᴴ)) := by
      funext y; congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, s8_traceDoubledPlusToU_sub, hω_ay_doub a y]
    rw [heq]
    exact ⟨hint, hle.trans (hσ_plus_spec a).2⟩
  -- 9. Spectral projectors `P_y`, soft assignment `p_a`, and product weights `W_ay`
  let p_ind (i : Fin p) (r : Fin k) (y_ir : ℝ) (q : α_U i) : ℝ :=
    if |lam_Ai i r q - y_ir| ≤ α * geom.g then 1 else 0
  let P_i (i : Fin p) (y_i : Fin k → ℝ) : Matrix (α_U i) (α_U i) ℂ :=
    s8_ud (U_Ai i) (fun q => ∏ r : Fin k, p_ind i r (y_i r) q)
  let P_y (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    kronPi fun i => P_i i (y i)
  have hPy_ud : ∀ y, P_y y = s8_ud U_prod (fun z => ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) :=
    fun y => s8_kronPi_ud U_Ai (fun i q => ∏ r : Fin k, p_ind i r (y i r) q)
  have hPy_herm : ∀ y, (P_y y).IsHermitian := fun y => by
    rw [hPy_ud y]; exact s8_ud_conjTranspose U_prod _
  have hPy_idem : ∀ y, P_y y * P_y y = P_y y := fun y => by
    rw [hPy_ud y, s8_ud_mul hUprod2]
    congr 1; funext z
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [p_ind]; split_ifs <;> ring
  let h_a (a : Fin N) (y : Fin p → Fin k → ℝ) : ℝ :=
    b_eff a + ∑ i : Fin p, ∑ r : Fin k, θv a r * y i r
  let H_y (y : Fin p → Fin k → ℝ) : ℝ := ∑ a : Fin N, w a * Real.exp (h_a a y)
  have hHy_pos : ∀ y, 0 < H_y y := fun y => by
    have hex : ∃ a : Fin N, 0 < w a := by
      by_contra hall; push Not at hall
      have h0 : ∑ a : Fin N, w a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hw_nn a)
      linarith
    obtain ⟨a₀, ha₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos _))
      (Finset.single_le_sum (f := fun a : Fin N => w a * Real.exp (h_a a y))
        (fun a _ => mul_nonneg (hw_nn a) (Real.exp_pos _).le) (Finset.mem_univ a₀))
  let p_a (a : Fin N) (y : Fin p → Fin k → ℝ) : ℝ := w a * Real.exp (h_a a y) / H_y y
  have hpa_nn : ∀ a y, 0 ≤ p_a a y := fun a y =>
    div_nonneg (mul_nonneg (hw_nn a) (Real.exp_pos _).le) (hHy_pos y).le
  have hpa_sum : ∀ y, ∑ a : Fin N, p_a a y = 1 := fun y => by
    dsimp only [p_a]; rw [← Finset.sum_div, div_self (hHy_pos y).ne']
  let i_zero : Fin p := ⟨0, hp⟩
  let W_i (a : Fin N) (y : Fin p → Fin k → ℝ) (i : Fin p) : Matrix (α_U i) (α_U i) ℂ :=
    s8_ud (U_Ai i) (fun q =>
      (if i = i_zero then Real.sqrt (p_a a y) * Real.exp (-(b_eff a / 2)) else 1) *
        Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * lam_Ai i r q) *
        ∏ r : Fin k, p_ind i r (y i r) q)
  let W_ay (a : Fin N) (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    kronPi (W_i a y)
  have hWay_ud : ∀ a y, W_ay a y = s8_ud U_prod (fun z =>
      Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
        ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) := fun a y => by
    dsimp only [W_ay, W_i]
    rw [s8_kronPi_ud]
    congr 1; funext z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin p, if i = i_zero then Real.sqrt (p_a a y) * Real.exp (-(b_eff a / 2)) else 1) =
        Real.sqrt (p_a a y) * Real.exp (-(b_eff a / 2)) := by
      rw [Finset.prod_eq_single i_zero]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i_zero) h
    have h2 : (∏ i : Fin p, Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * lam_Ai i r (z i))) =
        Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    rw [h1, h2]
    have h3 : Real.exp (-(b_eff a / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i)) =
        Real.exp (-(1 / 2 : ℝ) * Λ_a a z) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Λ_a]; ring
    calc Real.sqrt (p_a a y) * Real.exp (-(b_eff a / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i)) *
          ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)
        = Real.sqrt (p_a a y) * (Real.exp (-(b_eff a / 2)) *
            Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin k, θv a r * ∑ i : Fin p, lam_Ai i r (z i))) *
            ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i) := by ring
      _ = _ := by rw [h3]
  have hWay_herm : ∀ a y, (W_ay a y).IsHermitian := fun a y => by
    rw [hWay_ud a y]; exact s8_ud_conjTranspose U_prod _
  have hWay_ωay : ∀ a y,
      W_ay a y * ω_ay a y * (W_ay a y)ᴴ = ((p_a a y : ℝ) : ℂ) • (P_y y * ω_y y * P_y y) := fun a y => by
    have hexp_half_ud : NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) =
        s8_ud U_prod (fun z => Real.exp ((1 / 2 : ℝ) * Λ_a a z)) := by
      have hc : (1 / 2 : ℂ) • A_a_U a = (((1 / 2 : ℝ) : ℝ) : ℂ) • A_a_U a := by norm_num
      rw [hc, hAa_U_ud a, s8_ud_smul, s8_exp_ud hUprod1 hUprod2]
    have hWE : W_ay a y * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) =
        ((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y := by
      rw [hWay_ud a y, hexp_half_ud, s8_ud_mul hUprod2, hPy_ud y, s8_ud_smul]
      congr 1; funext z
      have hcancel : Real.exp (-(1 / 2 : ℝ) * Λ_a a z) * Real.exp ((1 / 2 : ℝ) * Λ_a a z) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
            (∏ i, ∏ r, p_ind i r (y i r) (z i)) * Real.exp ((1 / 2 : ℝ) * Λ_a a z)
          = Real.sqrt (p_a a y) * (Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
              Real.exp ((1 / 2 : ℝ) * Λ_a a z)) * ∏ i, ∏ r, p_ind i r (y i r) (z i) := by ring
        _ = Real.sqrt (p_a a y) * ∏ i, ∏ r, p_ind i r (y i r) (z i) := by rw [hcancel, mul_one]
    have hEW : NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * (W_ay a y)ᴴ =
        ((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y := by
      have hexp_h : (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a))ᴴ =
          NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) := by
        rw [hexp_half_ud, s8_ud_conjTranspose]
      calc NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * (W_ay a y)ᴴ
          = (W_ay a y * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a))ᴴ := by rw [conjTranspose_mul, hexp_h]
        _ = (((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y)ᴴ := by rw [hWE]
        _ = ((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y := by
            rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hPy_herm y).eq]
    dsimp only [ω_ay]
    calc W_ay a y * (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * ω_y y *
          NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) * (W_ay a y)ᴴ
        = (W_ay a y * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a)) * ω_y y *
            (NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * (W_ay a y)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y) * ω_y y *
            (((Real.sqrt (p_a a y) : ℝ) : ℂ) • P_y y) := by rw [hWE, hEW]
      _ = (((Real.sqrt (p_a a y) * Real.sqrt (p_a a y) : ℝ) : ℂ)) • (P_y y * ω_y y * P_y y) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      _ = ((p_a a y : ℝ) : ℂ) • (P_y y * ω_y y * P_y y) := by
          rw [Real.mul_self_sqrt (hpa_nn a y)]
  -- Operator norm bound `opNorm (psdSqrt Q' * W_ay a y) ≤ √(w a) * exp(p k M_param α g)`!
  let δ_band : ℝ := (p : ℝ) * (k : ℝ) * M_param * α * geom.g
  have hδ_nn : 0 ≤ δ_band := by dsimp only [δ_band]; positivity
  have hsQ'_Way_opNorm : ∀ a y,
      opNorm (psdSqrt Q' * W_ay a y) ≤ Real.sqrt (w a) * Real.exp δ_band := fun a y => by
    rw [hsQ'_ud, hWay_ud a y, s8_ud_mul hUprod2]
    refine s8_opNorm_ud_le hUprod1 hUprod2 _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      fun z => ?_
    by_cases hall : ∀ (i : Fin p) (r : Fin k), |lam_Ai i r (z i) - y i r| ≤ α * geom.g
    · have hprod1 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 1 :=
        Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun r _ => if_pos (hall i r)
      rw [hprod1, mul_one]
      have hband : ∀ a' : Fin N, |Λ_a a' z - h_a a' y| ≤ δ_band := fun a' => by
        have hdiff : Λ_a a' z - h_a a' y =
            ∑ i : Fin p, ∑ r : Fin k, θv a' r * (lam_Ai i r (z i) - y i r) := by
          dsimp only [Λ_a, h_a]
          have h1 : (∑ r : Fin k, θv a' r * ∑ i : Fin p, lam_Ai i r (z i)) =
              ∑ i : Fin p, ∑ r : Fin k, θv a' r * lam_Ai i r (z i) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          rw [h1]
          have h2 : (∑ i : Fin p, ∑ r : Fin k, θv a' r * lam_Ai i r (z i)) -
              (∑ i : Fin p, ∑ r : Fin k, θv a' r * y i r) =
              ∑ i : Fin p, ∑ r : Fin k, θv a' r * (lam_Ai i r (z i) - y i r) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          linarith
        rw [hdiff]
        calc |∑ i : Fin p, ∑ r : Fin k, θv a' r * (lam_Ai i r (z i) - y i r)|
            ≤ ∑ i : Fin p, |∑ r : Fin k, θv a' r * (lam_Ai i r (z i) - y i r)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p, ∑ r : Fin k, |θv a' r * (lam_Ai i r (z i) - y i r)| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin p, ∑ _r : Fin k, (M_param * (α * geom.g)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => by
                rw [abs_mul]
                exact mul_le_mul (hθv_bd a' r) (hall i r) (abs_nonneg _) hM.le
          _ = δ_band := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [δ_band]; ring
      have hQ_le : ∑ a' : Fin N, w a' * Real.exp (Λ_a a' z) ≤ Real.exp δ_band * H_y y := by
        dsimp only [H_y]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a' _ => ?_
        have hΛ_le : Λ_a a' z ≤ h_a a' y + δ_band := by linarith [(abs_le.mp (hband a')).2]
        calc w a' * Real.exp (Λ_a a' z)
            ≤ w a' * Real.exp (h_a a' y + δ_band) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΛ_le) (hw_nn a')
          _ = Real.exp δ_band * (w a' * Real.exp (h_a a' y)) := by rw [Real.exp_add]; ring
      have hexp_neg_le : Real.exp (-(1 / 2 : ℝ) * Λ_a a z) ≤
          Real.exp (δ_band / 2) * Real.exp (-(h_a a y / 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp (hband a)).1]
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))]
      have hsq_step : (Real.sqrt (∑ a' : Fin N, w a' * Real.exp (Λ_a a' z)) *
          (Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z))) ^ 2 ≤
          (Real.sqrt (w a) * Real.exp δ_band) ^ 2 := by
        have hLHS_eq : (Real.sqrt (∑ a' : Fin N, w a' * Real.exp (Λ_a a' z)) *
            (Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z))) ^ 2 =
            (∑ a' : Fin N, w a' * Real.exp (Λ_a a' z)) * p_a a y * Real.exp (-Λ_a a z) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hQ'_eig_pos z).le, Real.sq_sqrt (hpa_nn a y),
            ← Real.exp_nat_mul]
          have : (2 : ℕ) * (-(1 / 2 : ℝ) * Λ_a a z) = -Λ_a a z := by push_cast; ring
          rw [this]; ring
        have hRHS_eq : (Real.sqrt (w a) * Real.exp δ_band) ^ 2 =
            w a * Real.exp (2 * δ_band) := by
          rw [mul_pow, Real.sq_sqrt (hw_nn a), ← Real.exp_nat_mul]; congr 2
        rw [hLHS_eq, hRHS_eq]
        have hnegΛ_le : -Λ_a a z ≤ -h_a a y + δ_band := by linarith [(abs_le.mp (hband a)).1]
        calc (∑ a' : Fin N, w a' * Real.exp (Λ_a a' z)) * p_a a y * Real.exp (-Λ_a a z)
            ≤ (Real.exp δ_band * H_y y) * p_a a y * Real.exp (-h_a a y + δ_band) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right hQ_le (hpa_nn a y))
                (Real.exp_le_exp.mpr hnegΛ_le) (Real.exp_pos _).le
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hHy_pos y).le) (hpa_nn a y))
          _ = w a * (Real.exp δ_band * Real.exp (-h_a a y + δ_band) * Real.exp (h_a a y)) := by
              dsimp only [p_a]; field_simp [(hHy_pos y).ne']
          _ = w a * Real.exp (2 * δ_band) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ a' : Fin N, w a' * Real.exp (Λ_a a' z)))
          (mul_nonneg (Real.sqrt_nonneg (p_a a y)) (Real.exp_pos (-(1 / 2 : ℝ) * Λ_a a z)).le),
        mul_nonneg (Real.sqrt_nonneg (w a)) (Real.exp_pos δ_band).le]
    · push Not at hall
      obtain ⟨i₀, r₀, hir⟩ := hall
      have hprod0 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg (not_le.mpr hir)))
      rw [hprod0, mul_zero, mul_zero, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  -- 10. Compact support of `P_y` and `σ_comp ∈ SepConeP α_U`
  let B_max : ℝ := (∑ i : Fin p, ∑ r : Fin k, ∑ q : α_U i, |lam_Ai i r q|) + α * geom.g + 1
  have hBmax_pos : 0 < B_max := by
    have hsum_nn : 0 ≤ ∑ i : Fin p, ∑ r : Fin k, ∑ q : α_U i, |lam_Ai i r q| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hαg : 0 < α * geom.g := mul_pos hα_pos hg_pos
    dsimp only [B_max]; linarith
  have hPy_zero_of_gt : ∀ y : Fin p → Fin k → ℝ, (∃ i r, B_max < |y i r|) → P_y y = 0 := by
    rintro y ⟨i₀, r₀, hgt⟩
    rw [hPy_ud y]
    have hz0 : (fun z : ∀ i, α_U i => ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = fun _ => 0 := by
      funext z
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) (Finset.prod_eq_zero (Finset.mem_univ r₀) ?_)
      have hlam_le : |lam_Ai i₀ r₀ (z i₀)| ≤ ∑ i : Fin p, ∑ r : Fin k, ∑ q : α_U i, |lam_Ai i r q| := by
        have h1 : |lam_Ai i₀ r₀ (z i₀)| ≤ ∑ q : α_U i₀, |lam_Ai i₀ r₀ q| :=
          Finset.single_le_sum (f := fun q : α_U i₀ => |lam_Ai i₀ r₀ q|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (z i₀))
        have h2 : ∑ q : α_U i₀, |lam_Ai i₀ r₀ q| ≤ ∑ r : Fin k, ∑ q : α_U i₀, |lam_Ai i₀ r q| :=
          Finset.single_le_sum (f := fun r : Fin k => ∑ q : α_U i₀, |lam_Ai i₀ r q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r₀)
        have h3 : ∑ r : Fin k, ∑ q : α_U i₀, |lam_Ai i₀ r q| ≤
            ∑ i : Fin p, ∑ r : Fin k, ∑ q : α_U i, |lam_Ai i r q| :=
          Finset.single_le_sum (f := fun i : Fin p => ∑ r : Fin k, ∑ q : α_U i, |lam_Ai i r q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i₀)
        linarith
      have hdist_gt : α * geom.g < |lam_Ai i₀ r₀ (z i₀) - y i₀ r₀| := by
        have htri : |y i₀ r₀| - |lam_Ai i₀ r₀ (z i₀)| ≤ |lam_Ai i₀ r₀ (z i₀) - y i₀ r₀| := by
          have := abs_sub_abs_le_abs_sub (y i₀ r₀) (lam_Ai i₀ r₀ (z i₀))
          rw [abs_sub_comm] at this; exact this
        dsimp only [B_max] at hgt; linarith
      exact if_neg (not_le.mpr hdist_gt)
    rw [hz0]; unfold s8_ud; simp
  have hWay_zero_of_gt : ∀ a y, (∃ i r, B_max < |y i r|) → W_ay a y = 0 := fun a y hgt => by
    have hP0 := hPy_zero_of_gt y hgt
    have hWP : W_ay a y * P_y y = W_ay a y := by
      rw [hWay_ud a y, hPy_ud y, s8_ud_mul hUprod2]
      congr 1; funext z
      have hp2 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) *
          (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) =
          ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [p_ind]; split_ifs <;> ring
      calc Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
            (∏ i, ∏ r, p_ind i r (y i r) (z i)) * (∏ i, ∏ r, p_ind i r (y i r) (z i))
          = Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
            ((∏ i, ∏ r, p_ind i r (y i r) (z i)) * (∏ i, ∏ r, p_ind i r (y i r) (z i))) := by ring
        _ = _ := by rw [hp2]
    rw [← hWP, hP0, Matrix.mul_zero]
  -- Entrywise measurability and integrability of compactly supported matrix functions
  let g_sep (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    ∑ a : Fin N, W_ay a y * σ_ay a y * (W_ay a y)ᴴ
  have hp_ind_prod_bounds : ∀ (y : Fin p → Fin k → ℝ) (z : ∀ i, α_U i),
      0 ≤ (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) ∧
      (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) ≤ 1 := fun y z => by
    by_cases hall : ∀ (i : Fin p) (r : Fin k), |lam_Ai i r (z i) - y i r| ≤ α * geom.g
    · have h1 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 1 :=
        Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun r _ => by simp [p_ind, hall i r]
      rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at hall
      obtain ⟨i₀, r₀, hir⟩ := hall
      have h0 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [p_ind, not_le.mpr hir]))
      rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  have hp_ind_meas : ∀ i r q, Measurable (fun y : Fin p → Fin k → ℝ => p_ind i r (y i r) q) := fun i r q => by
    have hcont : Continuous (fun y : Fin p → Fin k → ℝ => |lam_Ai i r q - y i r|) :=
      continuous_abs.comp (continuous_const.sub ((continuous_apply r).comp (continuous_apply i)))
    have hset : MeasurableSet {y : Fin p → Fin k → ℝ | |lam_Ai i r q - y i r| ≤ α * geom.g} :=
      (isClosed_le hcont continuous_const).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  have hPy_meas : ∀ u v, Measurable (fun y : Fin p → Fin k → ℝ => P_y y u v) := fun u v => by
    have hrew : (fun y : Fin p → Fin k → ℝ => P_y y u v) =
        fun y => ∑ z : ∀ i, α_U i, U_prod u z *
          ((∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i) : ℝ) : ℂ) * star (U_prod v z) := by
      funext y; rw [hPy_ud y]; unfold s8_ud; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => by rw [mul_diagonal, conjTranspose_apply]
    rw [hrew]
    exact Finset.measurable_sum _ fun z _ =>
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun r _ => hp_ind_meas i r (z i)))).mul
        measurable_const
  have hWay_meas : ∀ a u v, Measurable (fun y : Fin p → Fin k → ℝ => W_ay a y u v) := fun a u v => by
    have hha_cont : ∀ a' : Fin N, Continuous (h_a a') := fun a' =>
      continuous_const.add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun r _ =>
          continuous_const.mul ((continuous_apply r).comp (continuous_apply i)))
    have hpa_cont : Continuous (p_a a) :=
      (continuous_const.mul (Real.continuous_exp.comp (hha_cont a))).div
        (continuous_finsetSum _ fun a' _ => continuous_const.mul (Real.continuous_exp.comp (hha_cont a')))
        (fun y => (hHy_pos y).ne')
    have hrew : (fun y : Fin p → Fin k → ℝ => W_ay a y u v) =
        fun y => ∑ z : ∀ i, α_U i, U_prod u z *
          ((Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
            ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i) : ℝ) : ℂ) * star (U_prod v z) := by
      funext y; rw [hWay_ud a y]; unfold s8_ud; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => by rw [mul_diagonal, conjTranspose_apply]
    rw [hrew]
    exact Finset.measurable_sum _ fun z _ =>
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (((Real.continuous_sqrt.comp hpa_cont).measurable.mul measurable_const).mul
          (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun r _ => hp_ind_meas i r (z i))))).mul
        measurable_const
  have hKdoub_cont : Continuous K_doub := by
    refine continuous_matrix fun x z => ?_
    refine continuous_finsetProd _ fun i _ => continuous_const.mul ?_
    exact ((d3_seqKraus_continuous geom.g (Us i) (lams i)).comp (continuous_apply i)).matrix_elem (z i).2 (x i).2
  have hLtr_cont : Continuous (s8_traceDoubledPlusToU (d := d) geom) := by
    let L_tr : Matrix (∀ i, α_plus i × α_plus i) (∀ i, α_plus i × α_plus i) ℂ →ₗ[ℂ]
        Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      { toFun := s8_traceDoubledPlusToU (d := d) geom
        map_add' := s8_traceDoubledPlusToU_add geom
        map_smul' := fun c M => by
          ext u v
          change (∑ rest, (c • M) ((s8_doubledPlusToUEquiv geom) (u, rest))
            ((s8_doubledPlusToUEquiv geom) (v, rest))) =
            c * (∑ rest, M ((s8_doubledPlusToUEquiv geom) (u, rest))
              ((s8_doubledPlusToUEquiv geom) (v, rest)))
          simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] }
    exact L_tr.toContinuousLinearMap.continuous
  have hσ_ay_cont : ∀ a : Fin N, Continuous (σ_ay a) := fun a =>
    hLtr_cont.comp ((hKdoub_cont.mul continuous_const).mul hKdoub_cont.matrix_conjTranspose)
  have hω_ay_cont : ∀ a : Fin N, Continuous (ω_ay a) := fun a => by
    have h1 : ω_ay a = fun y => s8_traceDoubledPlusToU geom
        (K_doub y * doubledArmMarginalPlus geom (Ψ_a a) * (K_doub y)ᴴ) := funext (hω_ay_doub a)
    rw [h1]
    exact hLtr_cont.comp ((hKdoub_cont.mul continuous_const).mul hKdoub_cont.matrix_conjTranspose)
  have hω_y_cont : Continuous ω_y := by
    have h1 : ω_y = fun y => s8_traceDoubledPlusToU geom
        (K_doub y * doubledArmMarginalPlus geom Ψ₀ * (K_doub y)ᴴ) := by
      funext y
      have h2 := s8_doubledArmMarginalPlus_mul geom Ψ₀ (fun _ => 1)
        (fun i => d3_seqKraus geom.g (Us i) (lams i) (y i))
      rw [kronPi_one, s8_armEmbedPlus_one, Matrix.one_mul] at h2
      dsimp only [K_doub, ω_y, K_tot]
      rw [← h2, s8_traceDoubledPlusToU_doubledArmMarginalPlus]
      conv_rhs => rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact hLtr_cont.comp ((hKdoub_cont.mul continuous_const).mul hKdoub_cont.matrix_conjTranspose)
  have hBox_int : ∀ (f : (Fin p → Fin k → ℝ) → Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ),
      (∀ u v, Measurable (fun y => f y u v)) →
      (∀ y, (∃ i r, B_max < |y i r|) → f y = 0) →
      (∃ C_b : ℝ, ∀ y, (∀ i r, |y i r| ≤ B_max) → opNorm (f y) ≤ C_b) →
      ∀ x z, Integrable (fun y => f y x z) volume := by
    intro f hf_m hf_supp ⟨C_b, hCb⟩ x z
    let Box_Y : Set (Fin p → Fin k → ℝ) :=
      Set.univ.pi (fun _ : Fin p => Set.univ.pi (fun _ : Fin k => Set.Icc (-B_max) B_max))
    have hBox_meas : MeasurableSet Box_Y :=
      MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hvol_Icc : (volume : Measure ℝ) (Set.Icc (-B_max) B_max) = ENNReal.ofReal (2 * B_max) := by
      rw [Real.volume_Icc]; ring_nf
    have hvol_Box : (volume : Measure (Fin p → Fin k → ℝ)) Box_Y < ⊤ := by
      change Measure.pi (fun _ : Fin p => Measure.pi (fun _ : Fin k => (volume : Measure ℝ))) Box_Y < ⊤
      rw [Measure.pi_pi]
      simp_rw [Measure.pi_pi, hvol_Icc]
      exact ENNReal.prod_lt_top fun _ _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    have hind : Integrable (Box_Y.indicator fun _ => max C_b 0) volume :=
      (integrableOn_const (C := max C_b 0) (hs := hvol_Box.ne)).integrable_indicator hBox_meas
    refine hind.mono' (hf_m x z).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Box_Y
    · rw [Set.indicator_of_mem hy]
      have hall : ∀ i r, |y i r| ≤ B_max := fun i r => abs_le.mpr (hy i (Set.mem_univ i) r (Set.mem_univ r))
      exact ((d3_norm_entry_le_opNorm (f y) x z).trans (hCb y hall)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ i r, B_max < |y i r| := by
        by_contra hall; push Not at hall
        exact hy fun i _ r _ => abs_le.mp (hall i r)
      rw [hf_supp y hex, Matrix.zero_apply, norm_zero]
  have hWay_opNorm_bd : ∀ a : Fin N, ∃ C_w : ℝ, ∀ y, opNorm (W_ay a y) ≤ C_w := fun a => by
    let M_L : ℝ := Finset.univ.sup' ⟨fun _ => Classical.arbitrary _, Finset.mem_univ _⟩
      (fun z : ∀ i, α_U i => Real.exp (-(1 / 2 : ℝ) * Λ_a a z))
    refine ⟨max M_L 0, fun y => ?_⟩
    rw [hWay_ud a y]
    refine s8_opNorm_ud_le hUprod1 hUprod2 _ (le_max_right _ _) fun z => ?_
    have hp1 : Real.sqrt (p_a a y) ≤ 1 := by
      have hle : p_a a y ≤ 1 := by
        rw [← hpa_sum y]
        exact Finset.single_le_sum (fun a' _ => hpa_nn a' y) (Finset.mem_univ a)
      exact (Real.sqrt_le_sqrt hle).trans (by simp)
    have ⟨hprod_nn, hprod_le⟩ := hp_ind_prod_bounds y z
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hprod_nn)]
    have hML : Real.exp (-(1 / 2 : ℝ) * Λ_a a z) ≤ M_L :=
      Finset.le_sup' (fun z : ∀ i, α_U i => Real.exp (-(1 / 2 : ℝ) * Λ_a a z)) (Finset.mem_univ z)
    calc Real.sqrt (p_a a y) * Real.exp (-(1 / 2 : ℝ) * Λ_a a z) *
          ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)
        ≤ 1 * M_L * 1 :=
          mul_le_mul (mul_le_mul hp1 hML (Real.exp_pos _).le zero_le_one) hprod_le hprod_nn
            (mul_nonneg zero_le_one ((Real.exp_pos _).le.trans hML))
      _ = M_L := by ring
      _ ≤ max M_L 0 := le_max_left _ _
  have hg_sep_int : ∀ x z, Integrable (fun y => g_sep y x z) volume := by
    refine hBox_int g_sep ?_ (fun y hgt => by
        dsimp only [g_sep]; exact Finset.sum_eq_zero fun a _ => by rw [hWay_zero_of_gt a y hgt, Matrix.zero_mul, Matrix.zero_mul])
      ?_
    · intro u v
      dsimp only [g_sep]
      simp_rw [Matrix.sum_apply]
      refine Finset.measurable_sum _ fun a _ => ?_
      have hWh : ∀ r c, Measurable (fun y => (W_ay a y)ᴴ r c) := fun r c => by
        simpa only [fun y => (hWay_herm a y).eq] using hWay_meas a r c
      exact d3_measurable_mat_mul (d3_measurable_mat_mul (hWay_meas a)
        (fun r c => ((hσ_ay_cont a).matrix_elem r c).measurable)) hWh u v
    · let Box_Y : Set (Fin p → Fin k → ℝ) :=
        Set.univ.pi (fun _ : Fin p => Set.univ.pi (fun _ : Fin k => Set.Icc (-B_max) B_max))
      have hBox_comp : IsCompact Box_Y :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hcont_sum : Continuous (fun y => ∑ a : Fin N, opNorm (σ_ay a y)) :=
        continuous_finsetSum _ fun a _ => continuous_norm.comp (hσ_ay_cont a)
      obtain ⟨M_σ, hMσ⟩ := (hBox_comp.image hcont_sum).isBounded.exists_norm_le
      obtain ⟨C_w, hCw⟩ := Classical.axiomOfChoice hWay_opNorm_bd
      let C_w_max := Finset.univ.sup' ⟨⟨0, hN_ge1⟩, Finset.mem_univ _⟩ (fun a : Fin N => max (C_w a) 0)
      refine ⟨C_w_max ^ 2 * max M_σ 0, fun y hall => ?_⟩
      have hy_mem : y ∈ Box_Y := fun i _ r _ => abs_le.mp (hall i r)
      have hσ_bd : ∑ a : Fin N, opNorm (σ_ay a y) ≤ max M_σ 0 := by
        have h1 := hMσ _ ⟨y, hy_mem, rfl⟩
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun a _ => s8_opNorm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      dsimp only [g_sep]
      calc opNorm (∑ a : Fin N, W_ay a y * σ_ay a y * (W_ay a y)ᴴ)
          ≤ ∑ a : Fin N, opNorm (W_ay a y * σ_ay a y * (W_ay a y)ᴴ) := norm_sum_le _ _
        _ ≤ ∑ a : Fin N, C_w_max ^ 2 * opNorm (σ_ay a y) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hWa : opNorm (W_ay a y) ≤ C_w_max :=
              (hCw a y).trans ((le_max_left _ _).trans
                (Finset.le_sup' (fun a : Fin N => max (C_w a) 0) (Finset.mem_univ a)))
            have hCwm_nn : 0 ≤ C_w_max :=
              (le_max_right (C_w ⟨0, hN_ge1⟩) 0).trans
                (Finset.le_sup' (fun a : Fin N => max (C_w a) 0) (Finset.mem_univ ⟨0, hN_ge1⟩))
            calc opNorm (W_ay a y * σ_ay a y * (W_ay a y)ᴴ)
                ≤ opNorm (W_ay a y * σ_ay a y) * opNorm (W_ay a y)ᴴ := s8_opNorm_mul _ _
              _ ≤ (opNorm (W_ay a y) * opNorm (σ_ay a y)) * opNorm (W_ay a y) := by
                  rw [s8_opNorm_conjTranspose]
                  exact mul_le_mul_of_nonneg_right (s8_opNorm_mul _ _) (s8_opNorm_nonneg _)
              _ ≤ (C_w_max * opNorm (σ_ay a y)) * C_w_max :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hWa (s8_opNorm_nonneg _))
                    hWa (s8_opNorm_nonneg _) (mul_nonneg hCwm_nn (s8_opNorm_nonneg _))
              _ = C_w_max ^ 2 * opNorm (σ_ay a y) := by ring
        _ = C_w_max ^ 2 * ∑ a : Fin N, opNorm (σ_ay a y) := by rw [← Finset.mul_sum]
        _ ≤ C_w_max ^ 2 * max M_σ 0 := mul_le_mul_of_nonneg_left hσ_bd (sq_nonneg _)
  let σ_comp : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ := s8_matIntegral volume g_sep
  have hσ_comp_mem : σ_comp ∈ SepConeP α_U := by
    refine s8_sepConeP_matIntegral_mem hp hk_ge1 g_sep hBmax_pos (fun y => ?_) (fun y hgt => ?_) hg_sep_int
    · dsimp only [g_sep]; unfold SepConeP
      exact AddSubmonoid.sum_mem _ fun a _ => sepConeP_conj_kronPi (W_i a y) (hσ_ay_mem a y)
    · dsimp only [g_sep]
      exact Finset.sum_eq_zero fun a _ => by rw [hWay_zero_of_gt a y hgt, Matrix.zero_mul, Matrix.zero_mul]
  -- 11. Chernoff tail bound for every component `a : Fin N`
  have hChernoff_a : ∀ a : Fin N,
      Integrable (fun y : Fin p → Fin k → ℝ => ((1 - P_y y) * ω_ay a y).trace.re) volume ∧
      (∫ y : Fin p → Fin k → ℝ, ((1 - P_y y) * ω_ay a y).trace.re) ≤
        C_tail * Real.exp (-(α * s_0 * geom.g)) := by
    intro a
    -- Pointwise Chernoff operator bound on `((1 - P_y y) * ω_ay a y).trace.re`
    have hpt_le : ∀ y : Fin p → Fin k → ℝ,
        ((1 - P_y y) * ω_ay a y).trace.re ≤
        Real.exp (-(2 * s_0 * α * geom.g)) *
          ∑ i : Fin p, ∑ r : Fin k,
            (Real.exp (-(2 * s_0 * y i r)) *
              hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
             Real.exp (-(2 * (-s_0) * y i r)) *
              hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) := by
      intro y
      have hterm_eq : ∀ (i : Fin p) (r : Fin k) (τ : ℝ),
          ((s8_singleArmKron α_U i (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i r))) * ω_ay a y).trace.re =
          hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 := by
        intro i r τ
        have hE_eq : s8_singleArmKron α_U i (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i r)) =
            NormedSpace.exp (((2 * τ : ℝ) : ℂ) • s8_singleArmKron α_U i (A_Ui i r)) := by
          rw [s8_singleArmKron_smul]
          exact (s8_singleArmKron_exp α_U i (hAUi_herm i r) (((2 * τ : ℝ) : ℂ))).symm
        have hArm_eq : NormedSpace.exp (((2 * τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) =
            armEmbed geom (s8_singleArmKron α_U i (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i r))) := by
          rw [hE_eq, s8_armField_arm_eq_armEmbed (Ar r) i, ← s8_armEmbed_smul]
          have hherm_s : (s8_singleArmKron α_U i (A_Ui i r)).IsHermitian := by
            unfold Matrix.IsHermitian; rw [s8_singleArmKron_conjTranspose, (hAUi_herm i r).eq]
          exact s8_armEmbed_exp_smul_herm geom hherm_s _
        have hω_full : ω_ay a y = armMarginal geom ((Ψ_a a * K_tot y) * (Ψ_a a * K_tot y)ᴴ) := by
          rw [hω_ay_doub a y]
          have h1 := s8_doubledArmMarginalPlus_mul geom (Ψ_a a) (fun _ => 1)
            (fun l => d3_seqKraus geom.g (Us l) (lams l) (y l))
          rw [kronPi_one, s8_armEmbedPlus_one, Matrix.one_mul] at h1
          rw [← h1, s8_traceDoubledPlusToU_doubledArmMarginalPlus]
        rw [hω_full, ← s8_armMarginal_armEmbed_mul, s8_armMarginal_trace, ← hArm_eq]
        have hexp_sq : NormedSpace.exp (((2 * τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) =
            (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix))ᴴ *
              NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) := by
          rw [(s8_exp_real_smul_herm (s8_armField_arm_isHermitian (Ar r) i) τ).eq,
            ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul]
          congr 2; push_cast; ring
        rw [hexp_sq, Matrix.mul_assoc (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix)) (Ψ_a a) (K_tot y)]
        exact d3_trace_mul_hsNorm_sq _ _
      let chern_mat : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
        ((Real.exp (-(2 * s_0 * α * geom.g)) : ℝ) : ℂ) •
          ∑ i : Fin p, ∑ r : Fin k,
            (((Real.exp (-(2 * s_0 * y i r)) : ℝ) : ℂ) •
              s8_singleArmKron α_U i (NormedSpace.exp (((2 * s_0 : ℝ) : ℂ) • A_Ui i r)) +
             ((Real.exp (-(2 * (-s_0) * y i r)) : ℝ) : ℂ) •
              s8_singleArmKron α_U i (NormedSpace.exp (((2 * (-s_0) : ℝ) : ℂ) • A_Ui i r)))
      have hchern_ud : chern_mat = s8_ud U_prod (fun z =>
          Real.exp (-(2 * s_0 * α * geom.g)) *
            ∑ i : Fin p, ∑ r : Fin k,
              (Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
               Real.exp (-(2 * s_0 * (lam_Ai i r (z i) - y i r))))) := by
        dsimp only [chern_mat]
        have hterm_ud : ∀ (i : Fin p) (r : Fin k) (τ : ℝ),
            ((Real.exp (-(2 * τ * y i r)) : ℝ) : ℂ) •
              s8_singleArmKron α_U i (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • A_Ui i r)) =
            s8_ud U_prod (fun z => Real.exp (2 * τ * (lam_Ai i r (z i) - y i r))) := by
          intro i r τ
          rw [(hUAi_spec i).2.2 r, s8_ud_smul, s8_exp_ud (hUAi_spec i).1 (hUAi_spec i).2.1,
            s8_singleArmKron_ud U_Ai (fun l => (hUAi_spec l).1) i, s8_ud_smul]
          congr 1; funext z; rw [← Real.exp_add]; congr 1; ring
        simp_rw [hterm_ud, s8_ud_add]
        have hsum_r : ∀ i : Fin p,
            (∑ r : Fin k, s8_ud U_prod (fun z =>
              Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
              Real.exp (2 * (-s_0) * (lam_Ai i r (z i) - y i r)))) =
            s8_ud U_prod (fun z => ∑ r : Fin k,
              (Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
               Real.exp (-(2 * s_0 * (lam_Ai i r (z i) - y i r))))) := fun i => by
          rw [s8_ud_finset_sum]
          congr 1; funext z; refine Finset.sum_congr rfl fun r _ => by congr 2; ring
        simp_rw [hsum_r, s8_ud_finset_sum, s8_ud_smul]
      have hdiff_psd : (chern_mat - (1 - P_y y)).PosSemidef := by
        have h1mP : (1 : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ) - P_y y =
            s8_ud U_prod (fun z => 1 - ∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) := by
          have h1_ud : (1 : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ) = s8_ud U_prod (fun _ => 1) := by
            simpa using (s8_ud_const hUprod1 1).symm
          rw [h1_ud, hPy_ud y, d3_s8_ud_sub]
        rw [hchern_ud, h1mP, d3_s8_ud_sub]
        refine s8_ud_psd U_prod fun z => ?_
        by_cases hall : ∀ (i : Fin p) (r : Fin k), |lam_Ai i r (z i) - y i r| ≤ α * geom.g
        · have h1 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 1 :=
            Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun r _ => if_pos (hall i r)
          rw [h1, sub_self, sub_zero]
          exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)
        · push Not at hall
          obtain ⟨i₀, r₀, hir⟩ := hall
          have h0 : (∏ i : Fin p, ∏ r : Fin k, p_ind i r (y i r) (z i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg (not_le.mpr hir)))
          rw [h0, sub_zero, sub_nonneg]
          have hsingle : Real.exp (2 * s_0 * α * geom.g) ≤
              Real.exp (2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀)) +
              Real.exp (-(2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀))) := by
            rcases le_or_gt 0 (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀) with hge | hlt
            · rw [abs_of_nonneg hge] at hir
              have he : Real.exp (2 * s_0 * α * geom.g) ≤
                  Real.exp (2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith [Real.exp_pos (-(2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀)))]
            · rw [abs_of_neg hlt] at hir
              have he : Real.exp (2 * s_0 * α * geom.g) ≤
                  Real.exp (-(2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀))) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith [Real.exp_pos (2 * s_0 * (lam_Ai i₀ r₀ (z i₀) - y i₀ r₀))]
          have hsum_ge : Real.exp (2 * s_0 * α * geom.g) ≤
              ∑ i : Fin p, ∑ r : Fin k,
                (Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
                 Real.exp (-(2 * s_0 * (lam_Ai i r (z i) - y i r)))) := by
            have h1 := Finset.single_le_sum (f := fun r : Fin k =>
              Real.exp (2 * s_0 * (lam_Ai i₀ r (z i₀) - y i₀ r)) +
              Real.exp (-(2 * s_0 * (lam_Ai i₀ r (z i₀) - y i₀ r))))
              (fun _ _ => by positivity) (Finset.mem_univ r₀)
            have h2 := Finset.single_le_sum (f := fun i : Fin p => ∑ r : Fin k,
              (Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
               Real.exp (-(2 * s_0 * (lam_Ai i r (z i) - y i r)))))
              (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i₀)
            have hαsg : 0 ≤ α * s_0 * geom.g := by positivity
            linarith
          calc (1 : ℝ) = Real.exp (-(2 * s_0 * α * geom.g)) * Real.exp (2 * s_0 * α * geom.g) := by
                rw [← Real.exp_add]; simp
            _ ≤ Real.exp (-(2 * s_0 * α * geom.g)) * ∑ i : Fin p, ∑ r : Fin k,
                (Real.exp (2 * s_0 * (lam_Ai i r (z i) - y i r)) +
                 Real.exp (-(2 * s_0 * (lam_Ai i r (z i) - y i r)))) :=
                mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le
      have htr_nonneg := p1_tr_prod_nonneg hdiff_psd (hω_ay_psd a y)
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at htr_nonneg
      have hchern_tr : (chern_mat * ω_ay a y).trace.re =
          Real.exp (-(2 * s_0 * α * geom.g)) *
            ∑ i : Fin p, ∑ r : Fin k,
              (Real.exp (-(2 * s_0 * y i r)) *
                hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
               Real.exp (-(2 * (-s_0) * y i r)) *
                hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) := by
        dsimp only [chern_mat]
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1
        rw [Finset.sum_mul, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.add_mul, trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, hterm_eq i r s_0, hterm_eq i r (-s_0)]
      linarith
    -- Single `(i, r, ±s_0)` integral bound via `d3_armSeqKraus_moment_bound` + `hDloc_mom`
    have hsingle_ir : ∀ (i : Fin p) (r : Fin k) (τ : ℝ), |τ| = s_0 →
        Integrable (fun y : Fin p → Fin k → ℝ => Real.exp (-(2 * τ * y i r)) *
          hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) volume ∧
        Real.exp (-(2 * s_0 * α * geom.g)) *
          (∫ y : Fin p → Fin k → ℝ, Real.exp (-(2 * τ * y i r)) *
            hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) ≤
          (2 : ℝ) ^ k * Real.exp (2 * C_σ) * Real.exp (-(α * s_0 * geom.g)) := by
      intro i r τ hτ_abs
      have hτ_le1 : |τ| ≤ 1 := by rw [hτ_abs]; exact hs0_le1
      have hτ_sq : τ ^ 2 = s_0 ^ 2 := by rw [← sq_abs τ, hτ_abs]
      have ⟨hint_ir, hmom_ir⟩ := d3_armSeqKraus_moment_bound (τ := τ) geom hg_pos
        (mul_nonneg hC_σ.le hg_pos.le) Us hU1 hU2 lams D_loc hD_lift_eq
        (fun l r₁ r₂ => by simpa [mul_assoc] using hDloc_comm l r₁ r₂ τ hτ_le1)
        (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a) i r
      refine ⟨hint_ir, ?_⟩
      have hPsi_bd := hDloc_mom (θv a) (hθv_bd a) i r τ hτ_le1
      have hPsi_bd' : hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)) ≤
          Real.exp (C_mir * σ * geom.g * s_0 + C_σ * geom.g * s_0 ^ 2 +
            C_σ * Real.exp (-geom.g) * s_0) := by
        rw [← hF_prod] at hPsi_bd
        change hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) *
          tiltedPsi ρ₀ (∑ r : Fin k, ((θv a r : ℝ) : ℂ) • (Ar r).toMatrix) F_full Ω 1 *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)) ≤ _ at hPsi_bd
        rwa [← hΨa_eq_tilted a, hτ_abs, hτ_sq] at hPsi_bd
      have hPsi_sq : hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)) ^ 2 ≤
          Real.exp (2 * C_mir * σ * geom.g * s_0 + 2 * C_σ * geom.g * s_0 ^ 2 +
            2 * C_σ * Real.exp (-geom.g) * s_0) := by
        have h1 := pow_le_pow_left₀ (s8_hsNorm_nonneg _) hPsi_bd' 2
        refine h1.trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hpow_le : (2 * Real.exp ((C_σ * geom.g) ^ 2 * τ ^ 2 / (2 * geom.g))) ^ (r : ℕ) ≤
          (2 : ℝ) ^ k * Real.exp ((k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2) := by
        have hbase_eq : (C_σ * geom.g) ^ 2 * τ ^ 2 / (2 * geom.g) = C_σ ^ 2 * geom.g * s_0 ^ 2 / 2 := by
          rw [hτ_sq]; field_simp [hg_pos.ne']
        rw [hbase_eq, mul_pow, ← Real.exp_nat_mul]
        have hr_le_k : (r : ℕ) ≤ k := le_of_lt r.isLt
        have hr_le_kR : ((r : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr_le_k
        refine mul_le_mul (pow_le_pow_right₀ one_le_two hr_le_k)
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hnn : 0 ≤ C_σ ^ 2 * geom.g * s_0 ^ 2 / 2 := by positivity
        calc ((r : ℕ) : ℝ) * (C_σ ^ 2 * geom.g * s_0 ^ 2 / 2)
            ≤ (k : ℝ) * (C_σ ^ 2 * geom.g * s_0 ^ 2 / 2) := mul_le_mul_of_nonneg_right hr_le_kR hnn
          _ = (k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2 := by ring
      have hσ_term : 2 * C_mir * σ ≤ α / 2 := by
        have h1 : σ ≤ α / (4 * C_mir) := min_le_right _ _
        calc 2 * C_mir * σ ≤ 2 * C_mir * (α / (4 * C_mir)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = α / 2 := by field_simp [hC_mir.ne']; ring
      have hs0_term : B_quad * s_0 ≤ α / 4 := by
        have h1 : s_0 ≤ α / (4 * B_quad) := min_le_right _ _
        calc B_quad * s_0 ≤ B_quad * (α / (4 * B_quad)) :=
              mul_le_mul_of_nonneg_left h1 hBquad_pos.le
          _ = α / 4 := by field_simp [hBquad_pos.ne']
      have hexp_neg_g : Real.exp (-geom.g) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-(2 * s_0 * α * geom.g)) *
            (∫ y : Fin p → Fin k → ℝ, Real.exp (-(2 * τ * y i r)) *
              hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2)
          ≤ Real.exp (-(2 * s_0 * α * geom.g)) *
              (Real.exp (2 * geom.g * τ ^ 2) *
                (2 * Real.exp ((C_σ * geom.g) ^ 2 * τ ^ 2 / (2 * geom.g))) ^ (r : ℕ) *
                hsNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a *
                  NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmom_ir (Real.exp_pos _).le
        _ ≤ Real.exp (-(2 * s_0 * α * geom.g)) *
              (Real.exp (2 * geom.g * s_0 ^ 2) *
                ((2 : ℝ) ^ k * Real.exp ((k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2)) *
                Real.exp (2 * C_mir * σ * geom.g * s_0 + 2 * C_σ * geom.g * s_0 ^ 2 +
                  2 * C_σ * Real.exp (-geom.g) * s_0)) := by
            rw [hτ_sq]
            rw [hτ_sq] at hpow_le
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
              hPsi_sq (sq_nonneg _) (by positivity)) (Real.exp_pos _).le
        _ = (2 : ℝ) ^ k * Real.exp (-(2 * s_0 * α * geom.g) + 2 * C_mir * σ * geom.g * s_0 +
              B_quad * geom.g * s_0 ^ 2 + 2 * C_σ * Real.exp (-geom.g) * s_0) := by
            have hE : Real.exp (-(2 * s_0 * α * geom.g)) *
                (Real.exp (2 * geom.g * s_0 ^ 2) *
                  Real.exp ((k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2) *
                  Real.exp (2 * C_mir * σ * geom.g * s_0 + 2 * C_σ * geom.g * s_0 ^ 2 +
                    2 * C_σ * Real.exp (-geom.g) * s_0)) =
                Real.exp (-(2 * s_0 * α * geom.g) + 2 * C_mir * σ * geom.g * s_0 +
                  B_quad * geom.g * s_0 ^ 2 + 2 * C_σ * Real.exp (-geom.g) * s_0) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; dsimp only [B_quad]; ring
            calc Real.exp (-(2 * s_0 * α * geom.g)) *
                  (Real.exp (2 * geom.g * s_0 ^ 2) *
                    ((2 : ℝ) ^ k * Real.exp ((k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2)) *
                    Real.exp (2 * C_mir * σ * geom.g * s_0 + 2 * C_σ * geom.g * s_0 ^ 2 +
                      2 * C_σ * Real.exp (-geom.g) * s_0))
                = (2 : ℝ) ^ k * (Real.exp (-(2 * s_0 * α * geom.g)) *
                    (Real.exp (2 * geom.g * s_0 ^ 2) *
                      Real.exp ((k : ℝ) * C_σ ^ 2 * geom.g * s_0 ^ 2 / 2) *
                      Real.exp (2 * C_mir * σ * geom.g * s_0 + 2 * C_σ * geom.g * s_0 ^ 2 +
                        2 * C_σ * Real.exp (-geom.g) * s_0))) := by ring
              _ = _ := by rw [hE]
        _ ≤ (2 : ℝ) ^ k * Real.exp (2 * C_σ + -(α * s_0 * geom.g)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hA1 : 2 * C_mir * σ * geom.g * s_0 ≤ (α / 2) * geom.g * s_0 := by
              calc 2 * C_mir * σ * geom.g * s_0 = (2 * C_mir * σ) * (geom.g * s_0) := by ring
                _ ≤ (α / 2) * (geom.g * s_0) := mul_le_mul_of_nonneg_right hσ_term (by positivity)
                _ = (α / 2) * geom.g * s_0 := by ring
            have hA2 : B_quad * geom.g * s_0 ^ 2 ≤ (α / 4) * geom.g * s_0 := by
              calc B_quad * geom.g * s_0 ^ 2 = (B_quad * s_0) * (geom.g * s_0) := by ring
                _ ≤ (α / 4) * (geom.g * s_0) := mul_le_mul_of_nonneg_right hs0_term (by positivity)
                _ = (α / 4) * geom.g * s_0 := by ring
            have hA3 : 2 * C_σ * Real.exp (-geom.g) * s_0 ≤ 2 * C_σ := by
              calc 2 * C_σ * Real.exp (-geom.g) * s_0
                  ≤ 2 * C_σ * 1 * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hexp_neg_g (by positivity))
                      hs0_le1 hs0_pos.le (by positivity)
                _ = 2 * C_σ := by ring
            have hαsg : 0 ≤ α * s_0 * geom.g := by positivity
            linarith
        _ = (2 : ℝ) ^ k * Real.exp (2 * C_σ) * Real.exp (-(α * s_0 * geom.g)) := by
            rw [Real.exp_add]; ring
    have hint_rhs : Integrable (fun y : Fin p → Fin k → ℝ =>
        Real.exp (-(2 * s_0 * α * geom.g)) *
          ∑ i : Fin p, ∑ r : Fin k,
            (Real.exp (-(2 * s_0 * y i r)) *
              hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
             Real.exp (-(2 * (-s_0) * y i r)) *
              hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2)) volume := by
      refine (MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun r _ =>
          ((hsingle_ir i r s_0 (abs_of_pos hs0_pos)).1.add
           (hsingle_ir i r (-s_0) (by rw [abs_neg, abs_of_pos hs0_pos])).1)).const_mul _
    have hnn_lhs : ∀ y, 0 ≤ ((1 - P_y y) * ω_ay a y).trace.re := fun y => by
      have h1P_psd : (1 - P_y y).PosSemidef := by
        have : 1 - P_y y = (1 - P_y y)ᴴ * (1 - P_y y) := by
          simp [conjTranspose_sub, (hPy_herm y).eq, Matrix.sub_mul, Matrix.mul_sub, hPy_idem y]
        rw [this]; exact posSemidef_conjTranspose_mul_self _
      exact p1_tr_prod_nonneg h1P_psd (hω_ay_psd a y)
    have hmeas_lhs : Measurable (fun y : Fin p → Fin k → ℝ => ((1 - P_y y) * ω_ay a y).trace.re) := by
      have h1mP_m : ∀ u v, Measurable (fun y : Fin p → Fin k → ℝ => (1 - P_y y) u v) := fun u v => by
        simp_rw [Matrix.sub_apply]; exact measurable_const.sub (hPy_meas u v)
      have hprod_m := d3_measurable_mat_mul h1mP_m (fun u v => ((hω_ay_cont a).matrix_elem u v).measurable)
      have hrew : (fun y : Fin p → Fin k → ℝ => ((1 - P_y y) * ω_ay a y).trace.re) =
          fun y => ∑ q : ∀ i, α_U i, (((1 - P_y y) * ω_ay a y) q q).re := by
        funext y; simp [Matrix.trace, Complex.re_sum]
      rw [hrew]
      exact Finset.measurable_sum _ fun q _ => Complex.continuous_re.measurable.comp (hprod_m q q)
    have hint_lhs : Integrable (fun y : Fin p → Fin k → ℝ => ((1 - P_y y) * ω_ay a y).trace.re) volume :=
      hint_rhs.mono' hmeas_lhs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hnn_lhs y)]; exact hpt_le y)
    refine ⟨hint_lhs, ?_⟩
    calc (∫ y, ((1 - P_y y) * ω_ay a y).trace.re)
        ≤ ∫ y, Real.exp (-(2 * s_0 * α * geom.g)) *
            ∑ i : Fin p, ∑ r : Fin k,
              (Real.exp (-(2 * s_0 * y i r)) *
                hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
               Real.exp (-(2 * (-s_0) * y i r)) *
                hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) :=
          integral_mono hint_lhs hint_rhs hpt_le
      _ = ∑ i : Fin p, ∑ r : Fin k,
            (Real.exp (-(2 * s_0 * α * geom.g)) *
              (∫ y, Real.exp (-(2 * s_0 * y i r)) *
                hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) +
             Real.exp (-(2 * s_0 * α * geom.g)) *
              (∫ y, Real.exp (-(2 * (-s_0) * y i r)) *
                hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2)) := by
          rw [integral_const_mul]
          have hsum_i :
              (∫ y : Fin p → Fin k → ℝ, ∑ i : Fin p, ∑ r : Fin k,
                (Real.exp (-(2 * s_0 * y i r)) *
                  hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
                 Real.exp (-(2 * (-s_0) * y i r)) *
                  hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2)) =
              ∑ i : Fin p, ∫ y : Fin p → Fin k → ℝ, ∑ r : Fin k,
                (Real.exp (-(2 * s_0 * y i r)) *
                  hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
                 Real.exp (-(2 * (-s_0) * y i r)) *
                  hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) :=
            MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
              MeasureTheory.integrable_finsetSum Finset.univ fun r _ =>
                (hsingle_ir i r s_0 (abs_of_pos hs0_pos)).1.add
                (hsingle_ir i r (-s_0) (by rw [abs_neg, abs_of_pos hs0_pos])).1
          rw [hsum_i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsum_r :
              (∫ y : Fin p → Fin k → ℝ, ∑ r : Fin k,
                (Real.exp (-(2 * s_0 * y i r)) *
                  hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
                 Real.exp (-(2 * (-s_0) * y i r)) *
                  hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2)) =
              ∑ r : Fin k, ∫ y : Fin p → Fin k → ℝ,
                (Real.exp (-(2 * s_0 * y i r)) *
                  hsNorm (NormedSpace.exp (((s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2 +
                 Real.exp (-(2 * (-s_0) * y i r)) *
                  hsNorm (NormedSpace.exp (((-s_0 : ℝ) : ℂ) • ((Ar r).arm i).toMatrix) * Ψ_a a * K_tot y) ^ 2) :=
            MeasureTheory.integral_finsetSum Finset.univ fun r _ =>
              (hsingle_ir i r s_0 (abs_of_pos hs0_pos)).1.add
              (hsingle_ir i r (-s_0) (by rw [abs_neg, abs_of_pos hs0_pos])).1
          rw [hsum_r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_add (hsingle_ir i r s_0 (abs_of_pos hs0_pos)).1
            (hsingle_ir i r (-s_0) (by rw [abs_neg, abs_of_pos hs0_pos])).1, mul_add]
      _ ≤ ∑ _i : Fin p, ∑ _r : Fin k,
            ((2 : ℝ) ^ k * Real.exp (2 * C_σ) * Real.exp (-(α * s_0 * geom.g)) +
             (2 : ℝ) ^ k * Real.exp (2 * C_σ) * Real.exp (-(α * s_0 * geom.g))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
            add_le_add (hsingle_ir i r s_0 (abs_of_pos hs0_pos)).2
              (hsingle_ir i r (-s_0) (by rw [abs_neg, abs_of_pos hs0_pos])).2
      _ = C_tail * Real.exp (-(α * s_0 * geom.g)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C_tail]; ring
  -- 12. Gentle projection + separable approximation bound on `sepDistP ρ₀_U Q'`
  let : Nonempty {σ : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ // σ ∈ SepConeP α_U} :=
    ⟨⟨0, (AddSubmonoid.closure (productPSDP α_U)).zero_mem⟩⟩
  have hbdd_inf : BddBelow (Set.range fun σ : {σ // σ ∈ SepConeP α_U} =>
      traceNorm (psdSqrt Q' * (ρ₀_U - σ.1) * psdSqrt Q')) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact s8_traceNorm_nonneg _⟩
  refine (ciInf_le hbdd_inf ⟨σ_comp, hσ_comp_mem⟩).trans ?_
  let M_y (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    psdSqrt Q' * ω_y y * psdSqrt Q'
  have hMy_psd : ∀ y, (M_y y).PosSemidef := fun y => by
    dsimp only [M_y]
    have h := (hωy_psd y).mul_mul_conjTranspose_same (psdSqrt Q')
    rwa [hsQ'_herm.eq] at h
  have hMy_int : ∀ x z, Integrable (fun y => M_y y x z) volume := by
    let L_Q : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ →ₗ[ℂ] Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      { toFun := fun X => psdSqrt Q' * X * psdSqrt Q'
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    exact (s8_matIntegral_linear volume L_Q ω_y hωy_int).1
  have hPy_My_Py_int : ∀ x z, Integrable (fun y => (P_y y * M_y y * P_y y) x z) volume := by
    have hMy_cont_mat : Continuous M_y :=
      (continuous_const.mul hω_y_cont).mul continuous_const
    refine hBox_int (fun y => P_y y * M_y y * P_y y) ?_
      (fun y hgt => by rw [hPy_zero_of_gt y hgt, Matrix.zero_mul, Matrix.zero_mul]) ?_
    · exact d3_measurable_mat_mul
        (d3_measurable_mat_mul hPy_meas (fun u v => (hMy_cont_mat.matrix_elem u v).measurable))
        hPy_meas
    · let Box_Y : Set (Fin p → Fin k → ℝ) :=
        Set.univ.pi (fun _ : Fin p => Set.univ.pi (fun _ : Fin k => Set.Icc (-B_max) B_max))
      have hBox_comp : IsCompact Box_Y :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hMy_cont : Continuous (fun y => opNorm (M_y y)) := continuous_norm.comp hMy_cont_mat
      obtain ⟨C_M, hCM⟩ := (hBox_comp.image hMy_cont).isBounded.exists_norm_le
      refine ⟨max C_M 0, fun y hall => ?_⟩
      have hPy_op : opNorm (P_y y) ≤ 1 := by
        rw [hPy_ud y]
        refine s8_opNorm_ud_le hUprod1 hUprod2 _ zero_le_one fun z => ?_
        have ⟨hnn, hle⟩ := hp_ind_prod_bounds y z
        rwa [abs_of_nonneg hnn]
      have hMy_bd : opNorm (M_y y) ≤ max C_M 0 := by
        have h1 := hCM _ ⟨y, fun i _ r _ => abs_le.mp (hall i r), rfl⟩
        rw [Real.norm_of_nonneg (s8_opNorm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      calc opNorm (P_y y * M_y y * P_y y)
          ≤ opNorm (P_y y * M_y y) * opNorm (P_y y) := s8_opNorm_mul _ _
        _ ≤ (opNorm (P_y y) * opNorm (M_y y)) * opNorm (P_y y) :=
            mul_le_mul_of_nonneg_right (s8_opNorm_mul _ _) (s8_opNorm_nonneg _)
        _ ≤ (1 * max C_M 0) * 1 :=
            mul_le_mul (mul_le_mul hPy_op hMy_bd (s8_opNorm_nonneg _) zero_le_one) hPy_op
              (s8_opNorm_nonneg _) (mul_nonneg zero_le_one (le_max_right _ _))
        _ = max C_M 0 := by ring
  -- Split `psdSqrt Q' * (ρ₀_U - σ_comp) * psdSqrt Q'` into Term A + Term B
  let TermA_fn (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    M_y y - P_y y * M_y y * P_y y
  let TermB_fn (y : Fin p → Fin k → ℝ) : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
    ∑ a : Fin N, (psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y) * (psdSqrt Q' * W_ay a y)ᴴ
  have hsQ'_Py_comm : ∀ y, psdSqrt Q' * P_y y = P_y y * psdSqrt Q' := fun y => by
    rw [hsQ'_ud, hPy_ud y, s8_ud_mul hUprod2, s8_ud_mul hUprod2]
    congr 1; funext z; ring
  have hTermB_eq : ∀ y, TermB_fn y =
      P_y y * M_y y * P_y y - psdSqrt Q' * g_sep y * psdSqrt Q' := fun y => by
    have hsum_ω : (∑ a : Fin N, W_ay a y * ω_ay a y * (W_ay a y)ᴴ) = P_y y * ω_y y * P_y y := by
      simp_rw [hWay_ωay]
      rw [← Finset.sum_smul]
      have : (∑ a : Fin N, ((p_a a y : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hpa_sum y, Complex.ofReal_one]
      rw [this, one_smul]
    dsimp only [TermB_fn, g_sep, M_y]
    have hterm : ∀ a : Fin N,
        (psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y) * (psdSqrt Q' * W_ay a y)ᴴ =
        psdSqrt Q' * (W_ay a y * ω_ay a y * (W_ay a y)ᴴ) * psdSqrt Q' -
        psdSqrt Q' * (W_ay a y * σ_ay a y * (W_ay a y)ᴴ) * psdSqrt Q' := fun a => by
      rw [conjTranspose_mul, hsQ'_herm.eq, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_ω]
    congr 1
    calc psdSqrt Q' * (P_y y * ω_y y * P_y y) * psdSqrt Q'
        = (psdSqrt Q' * P_y y) * ω_y y * (P_y y * psdSqrt Q') := by simp only [Matrix.mul_assoc]
      _ = (P_y y * psdSqrt Q') * ω_y y * (psdSqrt Q' * P_y y) := by rw [hsQ'_Py_comm y]
      _ = P_y y * (psdSqrt Q' * ω_y y * psdSqrt Q') * P_y y := by simp only [Matrix.mul_assoc]
  have hTermA_int : ∀ x z, Integrable (fun y => TermA_fn y x z) volume := fun x z =>
    (hMy_int x z).sub (hPy_My_Py_int x z)
  have hQ_gsep_int : ∀ x z, Integrable (fun y => (psdSqrt Q' * g_sep y * psdSqrt Q') x z) volume := by
    let L_Q : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ →ₗ[ℂ] Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      { toFun := fun X => psdSqrt Q' * X * psdSqrt Q'
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    exact (s8_matIntegral_linear volume L_Q g_sep hg_sep_int).1
  have hTermB_int : ∀ x z, Integrable (fun y => TermB_fn y x z) volume := fun x z => by
    simp_rw [hTermB_eq]; exact (hPy_My_Py_int x z).sub (hQ_gsep_int x z)
  have hsplit_mat : psdSqrt Q' * (ρ₀_U - σ_comp) * psdSqrt Q' =
      s8_matIntegral volume TermA_fn + s8_matIntegral volume TermB_fn := by
    let L_Q : Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ →ₗ[ℂ] Matrix (∀ i, α_U i) (∀ i, α_U i) ℂ :=
      { toFun := fun X => psdSqrt Q' * X * psdSqrt Q'
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    have h1 : psdSqrt Q' * ρ₀_U * psdSqrt Q' = s8_matIntegral volume M_y := by
      rw [← hωy_complete]
      exact (s8_matIntegral_linear volume L_Q ω_y hωy_int).2
    have h2 : psdSqrt Q' * σ_comp * psdSqrt Q' = s8_matIntegral volume (fun y => psdSqrt Q' * g_sep y * psdSqrt Q') :=
      (s8_matIntegral_linear volume L_Q g_sep hg_sep_int).2
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    ext x z
    unfold s8_matIntegral
    simp only [Matrix.sub_apply, Matrix.add_apply, of_apply]
    rw [← integral_add (hTermA_int x z) (hTermB_int x z), ← integral_sub (hMy_int x z) (hQ_gsep_int x z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [TermA_fn]
    rw [hTermB_eq y]
    simp only [Matrix.sub_apply]
    ring
  -- Bound Term A via `s8_traceNorm_matIntegral_le` + `s8_gentle_proj_traceNorm` + Cauchy-Schwarz
  have hMy_tr_int : Integrable (fun y => (M_y y).trace.re) volume ∧
      (∫ y, (M_y y).trace.re) = 1 := by
    have h1 : ∀ y, (M_y y).trace.re = (Q' * ω_y y).trace.re := fun y => by
      dsimp only [M_y]; apply congrArg Complex.re; rw [trace_mul_cycle, hsQ'_sq]
    simp_rw [h1]
    have ⟨hi, heq⟩ := d3_integral_trace_re_mul_left volume Q' ω_y hωy_int
    refine ⟨hi, ?_⟩
    rw [heq, hωy_complete, trace_mul_comm Q' ρ₀_U, hQ'_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    have hterm : ∀ a : Fin N, (ρ₀_U * (((w a : ℝ) : ℂ) • NormedSpace.exp (A_a_U a))).trace.re = w a := fun a => by
      rw [Matrix.mul_smul, trace_smul, hZa_U_tr a, smul_eq_mul, mul_one, Complex.ofReal_re]
    simp_rw [hterm, hw_sum]
  have hMy_rej_eq : ∀ y, ((1 - P_y y) * M_y y).trace.re =
      ∑ a : Fin N, w a * ((1 - P_y y) * ω_ay a y).trace.re := fun y => by
    have hsQ_1Py : (1 - P_y y) * psdSqrt Q' = psdSqrt Q' * (1 - P_y y) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsQ'_Py_comm y]
    have hQ_1Py : Q' * (1 - P_y y) = (1 - P_y y) * Q' := by
      rw [← hsQ'_sq, Matrix.mul_assoc, ← hsQ_1Py, ← Matrix.mul_assoc, ← hsQ_1Py, Matrix.mul_assoc]
    have htr1 : ((1 - P_y y) * M_y y).trace = (((1 - P_y y) * Q') * ω_y y).trace := by
      dsimp only [M_y]
      calc ((1 - P_y y) * (psdSqrt Q' * ω_y y * psdSqrt Q')).trace
          = (((1 - P_y y) * psdSqrt Q' * ω_y y) * psdSqrt Q').trace := by simp only [Matrix.mul_assoc]
        _ = (psdSqrt Q' * ((1 - P_y y) * psdSqrt Q' * ω_y y)).trace := trace_mul_comm _ _
        _ = ((psdSqrt Q' * psdSqrt Q') * (1 - P_y y) * ω_y y).trace := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (1 - P_y y), hsQ_1Py]; simp only [Matrix.mul_assoc]
        _ = (((1 - P_y y) * Q') * ω_y y).trace := by rw [hsQ'_sq, hQ_1Py]
    have htr_a : ∀ a : Fin N,
        (((1 - P_y y) * NormedSpace.exp (A_a_U a)) * ω_y y).trace =
        ((1 - P_y y) * ω_ay a y).trace := fun a => by
      have hexp_half_ud : NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) =
          s8_ud U_prod (fun z => Real.exp ((1 / 2 : ℝ) * Λ_a a z)) := by
        have hc : (1 / 2 : ℂ) • A_a_U a = (((1 / 2 : ℝ) : ℝ) : ℂ) • A_a_U a := by norm_num
        rw [hc, hAa_U_ud a, s8_ud_smul, s8_exp_ud hUprod1 hUprod2]
      have hcomm_half : (1 - P_y y) * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) =
          NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * (1 - P_y y) := by
        have hEP : NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * P_y y =
            P_y y * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) := by
          rw [hexp_half_ud, hPy_ud y, s8_ud_mul hUprod2, s8_ud_mul hUprod2]
          congr 1; funext z; ring
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEP]
      have hexp_sq : NormedSpace.exp (A_a_U a) =
          NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) * NormedSpace.exp ((1 / 2 : ℂ) • A_a_U a) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
        have : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
        rw [this, one_smul]
      dsimp only [ω_ay]
      rw [hexp_sq, ← Matrix.mul_assoc (1 - P_y y), hcomm_half, Matrix.mul_assoc, Matrix.mul_assoc,
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [htr1, hQ'_sum, Matrix.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr_a a]
  have hMy_rej_int : Integrable (fun y => ((1 - P_y y) * M_y y).trace.re) volume ∧
      (∫ y, ((1 - P_y y) * M_y y).trace.re) ≤ C_tail * Real.exp (-(α * s_0 * geom.g)) := by
    simp_rw [hMy_rej_eq]
    have hi : Integrable (fun y => ∑ a : Fin N, w a * ((1 - P_y y) * ω_ay a y).trace.re) volume :=
      MeasureTheory.integrable_finsetSum _ fun a _ => (hChernoff_a a).1.const_mul (w a)
    refine ⟨hi, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => (hChernoff_a a).1.const_mul (w a)]
    calc (∑ a : Fin N, ∫ y, w a * ((1 - P_y y) * ω_ay a y).trace.re)
        = ∑ a : Fin N, w a * (∫ y, ((1 - P_y y) * ω_ay a y).trace.re) :=
          Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      _ ≤ ∑ a : Fin N, w a * (C_tail * Real.exp (-(α * s_0 * geom.g))) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hChernoff_a a).2 (hw_nn a)
      _ = (∑ a : Fin N, w a) * (C_tail * Real.exp (-(α * s_0 * geom.g))) := by rw [← Finset.sum_mul]
      _ = C_tail * Real.exp (-(α * s_0 * geom.g)) := by rw [hw_sum, one_mul]
  have hTermA_bd : traceNorm (s8_matIntegral volume TermA_fn) ≤
      2 * Real.sqrt C_tail * Real.exp (-(α * s_0 / 2 * geom.g)) := by
    have ⟨hint_tnA, htnA_le⟩ := s8_traceNorm_matIntegral_le volume TermA_fn hTermA_int
    have hnn1 : ∀ y, 0 ≤ (M_y y).trace.re := fun y => (Complex.nonneg_iff.mp (hMy_psd y).trace_nonneg).1
    have hnn2 : ∀ y, 0 ≤ ((1 - P_y y) * M_y y).trace.re := fun y => by
      have h1P_psd : (1 - P_y y).PosSemidef := by
        have : 1 - P_y y = (1 - P_y y)ᴴ * (1 - P_y y) := by
          simp [conjTranspose_sub, (hPy_herm y).eq, Matrix.sub_mul, Matrix.mul_sub, hPy_idem y]
        rw [this]; exact posSemidef_conjTranspose_mul_self _
      exact p1_tr_prod_nonneg h1P_psd (hMy_psd y)
    have ⟨hcs_int, hcs_le⟩ := d3_integral_sqrt_mul_sqrt_le hnn1 hnn2 hMy_tr_int.1 hMy_rej_int.1
    calc traceNorm (s8_matIntegral volume TermA_fn)
        ≤ ∫ y, traceNorm (TermA_fn y) := htnA_le
      _ ≤ ∫ y, 2 * (Real.sqrt (M_y y).trace.re * Real.sqrt (((1 - P_y y) * M_y y).trace.re)) := by
          refine integral_mono hint_tnA (hcs_int.const_mul 2) fun y => ?_
          have hgp := s8_gentle_proj_traceNorm (hMy_psd y) (hPy_herm y) (hPy_idem y)
          dsimp only [TermA_fn]; linarith
      _ = 2 * ∫ y, Real.sqrt (M_y y).trace.re * Real.sqrt (((1 - P_y y) * M_y y).trace.re) :=
          integral_const_mul _ _
      _ ≤ 2 * (Real.sqrt (∫ y, (M_y y).trace.re) *
            Real.sqrt (∫ y, ((1 - P_y y) * M_y y).trace.re)) :=
          mul_le_mul_of_nonneg_left hcs_le zero_le_two
      _ ≤ 2 * (1 * Real.sqrt (C_tail * Real.exp (-(α * s_0 * geom.g)))) := by
          rw [hMy_tr_int.2, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMy_rej_int.2) zero_le_one) zero_le_two
      _ = 2 * Real.sqrt C_tail * Real.exp (-(α * s_0 / 2 * geom.g)) := by
          rw [one_mul, Real.sqrt_mul hCtail_pos.le]
          have he : Real.sqrt (Real.exp (-(α * s_0 * geom.g))) =
              Real.exp (-(α * s_0 / 2 * geom.g)) := by
            have : -(α * s_0 * geom.g) = -(α * s_0 / 2 * geom.g) + -(α * s_0 / 2 * geom.g) := by ring
            rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
          rw [he]; ring
  -- Bound Term B via `s8_traceNorm_matIntegral_le` + `hsQ'_Way_opNorm` + `hdoub_int`
  have hTermB_bd : traceNorm (s8_matIntegral volume TermB_fn) ≤
      C_doub * Real.exp (-(c_2 / 2 * geom.g)) := by
    have ⟨hint_tnB, htnB_le⟩ := s8_traceNorm_matIntegral_le volume TermB_fn hTermB_int
    have hptB : ∀ y, traceNorm (TermB_fn y) ≤
        ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * traceNorm (ω_ay a y - σ_ay a y) := fun y => by
      dsimp only [TermB_fn]
      calc traceNorm (∑ a : Fin N, (psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y) * (psdSqrt Q' * W_ay a y)ᴴ)
          ≤ ∑ a : Fin N, traceNorm ((psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y) * (psdSqrt Q' * W_ay a y)ᴴ) :=
            s8_traceNorm_finset_sum _ _
        _ ≤ ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * traceNorm (ω_ay a y - σ_ay a y) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hop := hsQ'_Way_opNorm a y
            have hsq_eq : (Real.sqrt (w a) * Real.exp δ_band) * (Real.sqrt (w a) * Real.exp δ_band) =
                w a * Real.exp (2 * δ_band) := by
              have h1 : Real.sqrt (w a) * Real.sqrt (w a) = w a := Real.mul_self_sqrt (hw_nn a)
              have h2 : Real.exp δ_band * Real.exp δ_band = Real.exp (2 * δ_band) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (Real.sqrt (w a) * Real.exp δ_band) * (Real.sqrt (w a) * Real.exp δ_band)
                  = (Real.sqrt (w a) * Real.sqrt (w a)) * (Real.exp δ_band * Real.exp δ_band) := by ring
                _ = w a * Real.exp (2 * δ_band) := by rw [h1, h2]
            calc traceNorm ((psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y) * (psdSqrt Q' * W_ay a y)ᴴ)
                ≤ traceNorm ((psdSqrt Q' * W_ay a y) * (ω_ay a y - σ_ay a y)) *
                    opNorm (psdSqrt Q' * W_ay a y)ᴴ := s8_traceNorm_mul_opNorm_right _ _
              _ ≤ (opNorm (psdSqrt Q' * W_ay a y) * traceNorm (ω_ay a y - σ_ay a y)) *
                    opNorm (psdSqrt Q' * W_ay a y) := by
                  rw [s8_opNorm_conjTranspose]
                  exact mul_le_mul_of_nonneg_right (s8_traceNorm_mul_opNorm_left _ _) (s8_opNorm_nonneg _)
              _ ≤ ((Real.sqrt (w a) * Real.exp δ_band) * traceNorm (ω_ay a y - σ_ay a y)) *
                    (Real.sqrt (w a) * Real.exp δ_band) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hop (s8_traceNorm_nonneg _)) hop
                    (s8_opNorm_nonneg _)
                    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (s8_traceNorm_nonneg _))
              _ = (w a * Real.exp (2 * δ_band)) * traceNorm (ω_ay a y - σ_ay a y) := by
                  rw [← hsq_eq]; ring
    have hint_rhsB : Integrable (fun y =>
        ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * traceNorm (ω_ay a y - σ_ay a y)) volume :=
      MeasureTheory.integrable_finsetSum _ fun a _ => (hdoub_int a).1.const_mul _
    calc traceNorm (s8_matIntegral volume TermB_fn)
        ≤ ∫ y, traceNorm (TermB_fn y) := htnB_le
      _ ≤ ∫ y, ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * traceNorm (ω_ay a y - σ_ay a y) :=
          integral_mono hint_tnB hint_rhsB hptB
      _ = ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * (∫ y, traceNorm (ω_ay a y - σ_ay a y)) := by
          rw [MeasureTheory.integral_finsetSum _ fun a _ => (hdoub_int a).1.const_mul _]
          exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      _ ≤ ∑ a : Fin N, (w a * Real.exp (2 * δ_band)) * (C_doub * Real.exp (-(c_2 * geom.g))) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hdoub_int a).2 (mul_nonneg (hw_nn a) (Real.exp_pos _).le)
      _ = (∑ a : Fin N, w a) * (C_doub * (Real.exp (2 * δ_band) * Real.exp (-(c_2 * geom.g)))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = C_doub * Real.exp (-(c_2 / 2 * geom.g)) := by
          rw [hw_sum, one_mul, ← Real.exp_add]
          congr 2
          have h2δ : 2 * δ_band = c_2 / 2 * geom.g := by
            dsimp only [δ_band, α]
            field_simp [hp_pos.ne', hk_pos.ne', hM.ne']
            ring
          linarith
  -- Combine Term A and Term B
  rw [hsplit_mat]
  calc traceNorm (s8_matIntegral volume TermA_fn + s8_matIntegral volume TermB_fn)
      ≤ traceNorm (s8_matIntegral volume TermA_fn) + traceNorm (s8_matIntegral volume TermB_fn) :=
        s8_traceNorm_triangle _ _
    _ ≤ 2 * Real.sqrt C_tail * Real.exp (-(α * s_0 / 2 * geom.g)) +
        C_doub * Real.exp (-(c_2 / 2 * geom.g)) := add_le_add hTermA_bd hTermB_bd
    _ ≤ 2 * Real.sqrt C_tail * Real.exp (-(c_out * geom.g)) +
        C_doub * Real.exp (-(c_out * geom.g)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [min_le_right (c_2 / 2) (α * s_0 / 2), hg_pos]))
            (by positivity))
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [min_le_left (c_2 / 2) (α * s_0 / 2), hg_pos]))
            hC_doub.le)
    _ = C_out * Real.exp (-(c_out * geom.g)) := by dsimp only [C_out]; ring

end TheoremD3Final

end ThermalTriviality
