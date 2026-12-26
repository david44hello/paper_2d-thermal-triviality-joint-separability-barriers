-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8Helpers

/-!
# Section 8.5: Theorem D(3) — Continuous Mixtures of Commuting Relative Logarithms

Proves **Theorem D(3)** (`thm_D_3_proof`) uniformly over all finite lattices `Λ ⊆ ℤ^D`, local
Hamiltonians `H`, admissible geometries `geom`, `k` arm-commuting canonical fields `Ar`, bounded
line-evolution products `F`, and arbitrary probability measures `π` supported on `[-M_param, M_param]^k`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section TheoremD3

lemma s8_commuting_hermitian_simul_diag.{u} :
    ∀ (k : ℕ) {n : Type u} [Fintype n] [DecidableEq n]
      (M : Fin k → Matrix n n ℂ),
      (∀ r, (M r).IsHermitian) →
      (∀ r₁ r₂, Commute (M r₁) (M r₂)) →
      ∃ (U : Matrix n n ℂ) (lam : Fin k → n → ℝ),
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ r, M r = s8_ud U (lam r)
  | 0, _, _, _, _, _, _ =>
    ⟨1, Fin.elim0, by simp, by simp, fun r => Fin.elim0 r⟩
  | k + 1, n, _, _, M, hH, hC => by
    obtain ⟨U₀, lam₀, hU₀1, hU₀2, hM0, -, -⟩ := s8_spec (M 0) (hH 0)
    let M' : Fin k → Matrix n n ℂ := fun r => U₀ᴴ * M r.succ * U₀
    have hM'_herm : ∀ r, (M' r).IsHermitian := fun r => by
      dsimp only [M']; unfold Matrix.IsHermitian
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, (hH r.succ).eq, Matrix.mul_assoc]
    have hU₀_diag : U₀ᴴ * M 0 * U₀ = diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) := by
      rw [hM0]; unfold s8_ud
      calc U₀ᴴ * (U₀ * diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) * U₀ᴴ) * U₀
          = (U₀ᴴ * U₀) * diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) * (U₀ᴴ * U₀) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) := by
              rw [hU₀2, Matrix.one_mul, Matrix.mul_one]
    have hM'_comm_diag : ∀ r,
        M' r * diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) =
          diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) * M' r := fun r => by
      rw [← hU₀_diag]
      dsimp only [M']
      calc U₀ᴴ * M r.succ * U₀ * (U₀ᴴ * M 0 * U₀)
          = U₀ᴴ * M r.succ * (U₀ * U₀ᴴ) * M 0 * U₀ := by simp only [Matrix.mul_assoc]
        _ = U₀ᴴ * (M r.succ * M 0) * U₀ := by rw [hU₀1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₀ᴴ * (M 0 * M r.succ) * U₀ := by rw [(hC r.succ 0).eq]
        _ = U₀ᴴ * M 0 * 1 * M r.succ * U₀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U₀ᴴ * M 0 * (U₀ * U₀ᴴ) * M r.succ * U₀ := by rw [hU₀1]
        _ = (U₀ᴴ * M 0 * U₀) * (U₀ᴴ * M r.succ * U₀) := by simp only [Matrix.mul_assoc]
    have hblock : ∀ (r : Fin k) (a b : n), lam₀ a ≠ lam₀ b → M' r a b = 0 := by
      intro r a b hne
      have h1 := congrFun (congrFun (hM'_comm_diag r) a) b
      rw [mul_diagonal, diagonal_mul] at h1
      have h2 : M' r a b * (((lam₀ b : ℝ) : ℂ) - ((lam₀ a : ℝ) : ℂ)) = 0 := by
        rw [mul_sub, h1, mul_comm _ (M' r a b), sub_self]
      refine (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr ?_)
      intro heq
      exact hne (Complex.ofReal_inj.mp heq.symm)
    have hM'_comm : ∀ r₁ r₂, Commute (M' r₁) (M' r₂) := fun r₁ r₂ => by
      change M' r₁ * M' r₂ = M' r₂ * M' r₁
      dsimp only [M']
      calc U₀ᴴ * M r₁.succ * U₀ * (U₀ᴴ * M r₂.succ * U₀)
          = U₀ᴴ * M r₁.succ * (U₀ * U₀ᴴ) * M r₂.succ * U₀ := by simp only [Matrix.mul_assoc]
        _ = U₀ᴴ * (M r₁.succ * M r₂.succ) * U₀ := by
              rw [hU₀1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₀ᴴ * (M r₂.succ * M r₁.succ) * U₀ := by rw [(hC r₁.succ r₂.succ).eq]
        _ = U₀ᴴ * M r₂.succ * 1 * M r₁.succ * U₀ := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U₀ᴴ * M r₂.succ * (U₀ * U₀ᴴ) * M r₁.succ * U₀ := by rw [hU₀1]
        _ = U₀ᴴ * M r₂.succ * U₀ * (U₀ᴴ * M r₁.succ * U₀) := by simp only [Matrix.mul_assoc]
    let S (μ : ℝ) := {a : n // lam₀ a = μ}
    let B (μ : ℝ) (r : Fin k) : Matrix (S μ) (S μ) ℂ := Matrix.of fun x y => M' r x.1 y.1
    have hB_herm : ∀ (μ : ℝ) (r : Fin k), (B μ r).IsHermitian := fun μ r => by
      ext x y; exact congrFun (congrFun (hM'_herm r).eq x.1) y.1
    have hsum_blk : ∀ (μ : ℝ) (f : n → ℂ), (∀ c, lam₀ c ≠ μ → f c = 0) →
        (∑ c : S μ, f c.1) = ∑ c : n, f c := by
      intro μ f hf
      have h1 : (∑ c : S μ, f c.1) = ∑ c ∈ Finset.univ.filter (fun c : n => lam₀ c = μ), f c :=
        (Finset.sum_subtype (Finset.univ.filter fun c : n => lam₀ c = μ) (fun _ => by simp) f).symm
      rw [h1]
      exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
        rw [Finset.mem_filter] at hc; push Not at hc
        exact hf c (hc (Finset.mem_univ c))
    have hB_comm : ∀ (μ : ℝ) (r₁ r₂ : Fin k), Commute (B μ r₁) (B μ r₂) := by
      intro μ r₁ r₂
      have hmul_eq : ∀ (p q : Fin k) (x y : S μ),
          (B μ p * B μ q) x y = (M' p * M' q) x.1 y.1 := by
        intro p q x y
        simp only [Matrix.mul_apply, B, of_apply]
        exact hsum_blk μ (fun c => M' p x.1 c * M' q c y.1) fun c hc => by
          rw [hblock p x.1 c (by rw [x.2]; exact Ne.symm hc), zero_mul]
      ext x y
      rw [hmul_eq r₁ r₂ x y, hmul_eq r₂ r₁ x y, (hM'_comm r₁ r₂).eq]
    obtain ⟨V_blk, hV_ex⟩ := Classical.axiomOfChoice fun μ : ℝ =>
      s8_commuting_hermitian_simul_diag k (B μ) (hB_herm μ) (hB_comm μ)
    obtain ⟨lam_blk, hV_spec⟩ := Classical.axiomOfChoice hV_ex
    let V : Matrix n n ℂ := Matrix.of fun a b =>
      if h : lam₀ a = lam₀ b then V_blk (lam₀ a) ⟨a, rfl⟩ ⟨b, h.symm⟩ else 0
    have hV_dep : ∀ {μ₁ μ₂ : ℝ} (hμ : μ₁ = μ₂) (a b : n) (ha₁ : lam₀ a = μ₁) (hb₁ : lam₀ b = μ₁),
        V_blk μ₁ ⟨a, ha₁⟩ ⟨b, hb₁⟩ = V_blk μ₂ ⟨a, ha₁.trans hμ⟩ ⟨b, hb₁.trans hμ⟩ := by
      intro μ₁ μ₂ hμ a b ha₁ hb₁; subst hμ; rfl
    have hVV1 : V * Vᴴ = 1 := by
      ext a b
      simp only [Matrix.mul_apply, conjTranspose_apply, one_apply, V, of_apply]
      by_cases hab : lam₀ a = lam₀ b
      · have hsum_sub : (∑ c : n,
            (if h1 : lam₀ a = lam₀ c then V_blk (lam₀ a) ⟨a, rfl⟩ ⟨c, h1.symm⟩ else 0) *
            star (if h2 : lam₀ b = lam₀ c then V_blk (lam₀ b) ⟨b, rfl⟩ ⟨c, h2.symm⟩ else 0)) =
            ∑ c : S (lam₀ a),
              V_blk (lam₀ a) ⟨a, rfl⟩ c * star (V_blk (lam₀ a) ⟨b, hab.symm⟩ c) := by
          rw [← hsum_blk (lam₀ a) _ (fun c hc => by rw [dif_neg (Ne.symm hc), zero_mul])]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hca : lam₀ a = lam₀ c.1 := c.2.symm
          have hcb : lam₀ b = lam₀ c.1 := hab.symm.trans hca
          rw [dif_pos hca, dif_pos hcb, hV_dep hab.symm b c.1 rfl hcb.symm]
        rw [hsum_sub]
        have h1 := congrFun (congrFun (hV_spec (lam₀ a)).1 ⟨a, rfl⟩) ⟨b, hab.symm⟩
        simp only [Matrix.mul_apply, conjTranspose_apply, one_apply, Subtype.mk.injEq] at h1
        exact h1
      · have hne : a ≠ b := fun h => hab (congrArg lam₀ h)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hac : lam₀ a = lam₀ c
        · have hbc : lam₀ b ≠ lam₀ c := fun h => hab (hac.trans h.symm)
          rw [dif_neg hbc, star_zero, mul_zero]
        · rw [dif_neg hac, zero_mul]
    have hVV2 : Vᴴ * V = 1 := by
      have h1 : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hVV1
      have h2 := s8_unitary_mul_conjTranspose_of_conjTranspose_mul h1
      rwa [conjTranspose_conjTranspose] at h2
    have hV_diag0 : s8_ud V lam₀ = diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) := by
      unfold s8_ud
      have hVd : V * diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) =
          diagonal (fun a => ((lam₀ a : ℝ) : ℂ)) * V := by
        ext a b
        rw [mul_diagonal, diagonal_mul]
        simp only [V, of_apply]
        by_cases hab : lam₀ a = lam₀ b
        · rw [dif_pos hab]
          conv_lhs => arg 2; rw [← hab]
          rw [mul_comm]
        · rw [dif_neg hab, zero_mul, mul_zero]
      rw [hVd, Matrix.mul_assoc, hVV1, Matrix.mul_one]
    have hV_M' : ∀ r : Fin k,
        s8_ud V (fun c => lam_blk (lam₀ c) r ⟨c, rfl⟩) = M' r := fun r => by
      ext a b
      unfold s8_ud
      rw [Matrix.mul_apply]
      simp_rw [mul_diagonal, conjTranspose_apply, V, of_apply]
      by_cases hab : lam₀ a = lam₀ b
      · have hsum_sub : (∑ c : n,
            ((if h1 : lam₀ a = lam₀ c then V_blk (lam₀ a) ⟨a, rfl⟩ ⟨c, h1.symm⟩ else 0) *
              ((lam_blk (lam₀ c) r ⟨c, rfl⟩ : ℝ) : ℂ)) *
            star (if h2 : lam₀ b = lam₀ c then V_blk (lam₀ b) ⟨b, rfl⟩ ⟨c, h2.symm⟩ else 0)) =
            ∑ c : S (lam₀ a),
              (V_blk (lam₀ a) ⟨a, rfl⟩ c * ((lam_blk (lam₀ a) r c : ℝ) : ℂ)) *
                star (V_blk (lam₀ a) ⟨b, hab.symm⟩ c) := by
          rw [← hsum_blk (lam₀ a) _ (fun c hc => by rw [dif_neg (Ne.symm hc), zero_mul, zero_mul])]
          have hlam_dep : ∀ {μ₁ μ₂ : ℝ} (hμ : μ₁ = μ₂) (c : n) (hc : lam₀ c = μ₁),
              lam_blk μ₁ r ⟨c, hc⟩ = lam_blk μ₂ r ⟨c, hc.trans hμ⟩ := by
            intro μ₁ μ₂ hμ c hc; subst hμ; rfl
          refine Finset.sum_congr rfl fun c _ => ?_
          have hca : lam₀ a = lam₀ c.1 := c.2.symm
          have hcb : lam₀ b = lam₀ c.1 := hab.symm.trans hca
          rw [dif_pos hca, dif_pos hcb, hV_dep hab.symm b c.1 rfl hcb.symm]
          rw [hlam_dep c.2 c.1 rfl]
        rw [hsum_sub]
        have h1 := congrFun (congrFun ((hV_spec (lam₀ a)).2.2 r) ⟨a, rfl⟩) ⟨b, hab.symm⟩
        unfold s8_ud at h1
        rw [Matrix.mul_apply] at h1
        simp_rw [mul_diagonal, conjTranspose_apply, B, of_apply] at h1
        exact h1.symm
      · rw [hblock r a b hab]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hac : lam₀ a = lam₀ c
        · have hbc : lam₀ b ≠ lam₀ c := fun h => hab (hac.trans h.symm)
          rw [dif_neg hbc, star_zero, mul_zero]
        · rw [dif_neg hac, zero_mul, zero_mul]
    let U : Matrix n n ℂ := U₀ * V
    let lam : Fin (k + 1) → n → ℝ :=
      Fin.cases lam₀ (fun r c => lam_blk (lam₀ c) r ⟨c, rfl⟩)
    refine ⟨U, lam, ?_, ?_, ?_⟩
    · dsimp only [U]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hVV1, Matrix.one_mul, hU₀1]
    · dsimp only [U]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₀ᴴ U₀, hU₀2, Matrix.one_mul, hVV2]
    · intro r'
      have hud_U : ∀ f : n → ℝ, s8_ud U f = U₀ * s8_ud V f * U₀ᴴ := fun f => by
        dsimp only [U]; unfold s8_ud
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      refine Fin.cases ?_ (fun r => ?_) r'
      · dsimp only [lam]; rw [Fin.cases_zero, hud_U, hV_diag0]; exact hM0
      · dsimp only [lam]; rw [Fin.cases_succ, hud_U, hV_M' r]
        dsimp only [M']
        calc M r.succ = 1 * M r.succ * 1 := by simp
          _ = (U₀ * U₀ᴴ) * M r.succ * (U₀ * U₀ᴴ) := by rw [hU₀1]
          _ = U₀ * (U₀ᴴ * M r.succ * U₀) * U₀ᴴ := by simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Carathéodory compactification and explicit `Fin (finrank + 1)` representation of `convexHull`. -/
lemma s8_caratheodory_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    let N := Module.finrank ℝ E + 1
    IsCompact (convexHull ℝ S) ∧
    ∀ x ∈ convexHull ℝ S,
      ∃ (w : Fin N → ℝ) (pts : Fin N → E),
        (∀ a, 0 ≤ w a) ∧ (∑ a : Fin N, w a = 1) ∧ (∀ a, pts a ∈ S) ∧
        x = ∑ a : Fin N, w a • pts a := by
  intro N
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let Δ : Set (Fin N → ℝ) := Set.Icc 0 (fun _ => 1) ∩ {w | ∑ a : Fin N, w a = 1}
  have hΔ_comp : IsCompact Δ :=
    isCompact_Icc.inter_right
      (isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const)
  let K : Set ((Fin N → ℝ) × (Fin N → E)) := Δ ×ˢ Set.univ.pi (fun _ : Fin N => S)
  have hK_comp : IsCompact K := hΔ_comp.prod (isCompact_univ_pi fun _ => hS_comp)
  let comb : ((Fin N → ℝ) × (Fin N → E)) → E := fun p => ∑ a : Fin N, p.1 a • p.2 a
  have hcomb_cont : Continuous comb :=
    continuous_finset_sum _ fun a _ =>
      ((continuous_apply a).comp continuous_fst).smul ((continuous_apply a).comp continuous_snd)
  have hrep : ∀ x ∈ convexHull ℝ S,
      ∃ (w : Fin N → ℝ) (pts : Fin N → E),
        (∀ a, 0 ≤ w a) ∧ (∑ a : Fin N, w a = 1) ∧ (∀ a, pts a ∈ S) ∧
        x = ∑ a : Fin N, w a • pts a := by
    intro x hx
    obtain ⟨ι, hι_fin, z, w₀, hz_sub, haff, hw₀_pos, hw₀_sum, rfl⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    letI : Fintype ι := hι_fin
    have hcard : Fintype.card ι ≤ N :=
      (haff.card_le_finrank_succ).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let w : Fin N → ℝ := fun a => if ha : a.val < Fintype.card ι then w₀ (e ⟨a.val, ha⟩) else 0
    let pts : Fin N → E := fun a => if ha : a.val < Fintype.card ι then z (e ⟨a.val, ha⟩) else x₀
    have hw_nn : ∀ a, 0 ≤ w a := fun a => by
      dsimp only [w]
      split_ifs with ha
      · exact (hw₀_pos _).le
      · exact le_rfl
    have hsum_cast_R : ∀ (g : Fin N → ℝ),
        (∀ a : Fin N, ¬ a.val < Fintype.card ι → g a = 0) →
        ∑ a : Fin N, g a = ∑ b : Fin (Fintype.card ι), g (Fin.castLE hcard b) := by
      intro g hg0
      have hmap : (∑ b : Fin (Fintype.card ι), g (Fin.castLE hcard b)) =
          ∑ a ∈ Finset.univ.map (Fin.castLEEmb hcard), g a := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      refine hg0 a fun hlt => ha ?_
      rw [Finset.mem_map]
      exact ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hsum_cast_E : ∀ (g : Fin N → E),
        (∀ a : Fin N, ¬ a.val < Fintype.card ι → g a = 0) →
        ∑ a : Fin N, g a = ∑ b : Fin (Fintype.card ι), g (Fin.castLE hcard b) := by
      intro g hg0
      have hmap : (∑ b : Fin (Fintype.card ι), g (Fin.castLE hcard b)) =
          ∑ a ∈ Finset.univ.map (Fin.castLEEmb hcard), g a := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
      refine hg0 a fun hlt => ha ?_
      rw [Finset.mem_map]
      exact ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hw_sum : ∑ a : Fin N, w a = 1 := by
      rw [hsum_cast_R w (fun a ha => by dsimp only [w]; exact dif_neg ha)]
      have h1 : (∑ b : Fin (Fintype.card ι), w (Fin.castLE hcard b)) =
          ∑ b : Fin (Fintype.card ι), w₀ (e b) :=
        Finset.sum_congr rfl fun b _ => dif_pos b.isLt
      rw [h1, e.sum_comp, hw₀_sum]
    have hpts_mem : ∀ a, pts a ∈ S := fun a => by
      dsimp only [pts]
      split_ifs with ha
      · exact hz_sub ⟨_, rfl⟩
      · exact hx₀
    have hcomb_eq : (∑ i : ι, w₀ i • z i) = ∑ a : Fin N, w a • pts a := by
      rw [hsum_cast_E (fun a => w a • pts a) (fun a ha => by dsimp only [w]; rw [dif_neg ha, zero_smul])]
      have h1 : (∑ b : Fin (Fintype.card ι), w (Fin.castLE hcard b) • pts (Fin.castLE hcard b)) =
          ∑ b : Fin (Fintype.card ι), w₀ (e b) • z (e b) :=
        Finset.sum_congr rfl fun b _ => by
          dsimp only [w, pts]
          have hlt : (Fin.castLE hcard b).val < Fintype.card ι := b.isLt
          rw [dif_pos hlt, dif_pos hlt]
          rfl
      rw [h1]
      exact (e.sum_comp (fun i => w₀ i • z i)).symm
    exact ⟨w, pts, hw_nn, hw_sum, hpts_mem, hcomb_eq⟩
  have heq : convexHull ℝ S = comb '' K := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨w, pts, hw_nn, hw_sum, hpts, rfl⟩ := hrep x hx
      have hw_le1 : ∀ a, w a ≤ 1 := fun a =>
        hw_sum ▸ Finset.single_le_sum (fun b _ => hw_nn b) (Finset.mem_univ a)
      exact ⟨(w, pts), ⟨⟨⟨hw_nn, hw_le1⟩, hw_sum⟩, fun a _ => hpts a⟩, rfl⟩
    · rintro _ ⟨⟨w, pts⟩, ⟨⟨⟨hw_nn, -⟩, hw_sum⟩, hpts⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun a _ => hw_nn a) hw_sum
        (fun a _ => subset_convexHull ℝ S (hpts a trivial))
  exact ⟨heq ▸ hK_comp.image hcomb_cont, hrep⟩

/-! ### Entrywise Matrix Integration, Carathéodory Mixture, SepConeP Closure, and Grönwall -/

noncomputable def s8_matIntegral {α n : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun x y => ∫ a, f a x y ∂μ

open scoped Matrix.Norms.L2Operator in
lemma s8_matIntegral_eq_bochner {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (μ : Measure α) (f : α → Matrix n n ℂ)
    (hf : ∀ x y, Integrable (fun a => f a x y) μ) :
    Integrable f μ ∧ s8_matIntegral μ f = ∫ a, f a ∂μ := by
  let E_xy (x y : n) : Matrix n n ℂ := Matrix.of fun i j => if i = x ∧ j = y then 1 else 0
  have hdecomp : f = fun a => ∑ x : n, ∑ y : n, (f a x y) • E_xy x y := by
    funext a; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E_xy, of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hf_boch : Integrable f μ := by
    rw [hdecomp]
    exact integrable_finset_sum _ fun x _ =>
      integrable_finset_sum _ fun y _ => (hf x y).smul_const (E_xy x y)
  refine ⟨hf_boch, ?_⟩
  ext x y
  let eval_lm : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eval_lm.toContinuousLinearMap.integral_comp_comm hf_boch

lemma s8_matIntegral_linear {α m n : Type*} [MeasurableSpace α]
    [Fintype m] [DecidableEq m] (μ : Measure α) (L : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (f : α → Matrix m m ℂ) (hf : ∀ u v, Integrable (fun a => f a u v) μ) :
    (∀ x y, Integrable (fun a => L (f a) x y) μ) ∧
    L (s8_matIntegral μ f) = s8_matIntegral μ (fun a => L (f a)) := by
  let E_uv (u v : m) : Matrix m m ℂ := Matrix.of fun i j => if i = u ∧ j = v then 1 else 0
  have hM : ∀ M : Matrix m m ℂ, M = ∑ u : m, ∑ v : m, (M u v) • E_uv u v := by
    intro M; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E_uv, of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro u _ hu; refine Finset.sum_eq_zero fun v _ => ?_; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hLf : ∀ (a : α) (x y : n),
      L (f a) x y = ∑ u : m, ∑ v : m, f a u v * (L (E_uv u v)) x y := by
    intro a x y
    conv_lhs => rw [hM (f a)]
    simp [map_sum, map_smul, Matrix.sum_apply]
  have hint : ∀ x y, Integrable (fun a => L (f a) x y) μ := fun x y => by
    simp_rw [hLf _ x y]
    exact integrable_finset_sum _ fun u _ =>
      integrable_finset_sum _ fun v _ => (hf u v).mul_const _
  refine ⟨hint, ?_⟩
  ext x y
  conv_lhs => rw [hM (s8_matIntegral μ f)]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    s8_matIntegral, of_apply]
  simp_rw [hLf _ x y]
  rw [integral_finset_sum _ fun u _ =>
    integrable_finset_sum _ fun v _ => (hf u v).mul_const _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finset_sum _ fun v _ => (hf u v).mul_const _]
  exact Finset.sum_congr rfl fun v _ => (integral_mul_const _ _).symm

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_matIntegral_le {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (μ : Measure α) (f : α → Matrix n n ℂ)
    (hf : ∀ x y, Integrable (fun a => f a x y) μ) :
    opNorm (s8_matIntegral μ f) ≤ ∫ a, opNorm (f a) ∂μ := by
  rw [(s8_matIntegral_eq_bochner μ f hf).2]
  exact norm_integral_le_integral_norm f

open scoped Matrix.Norms.L2Operator in
lemma s8_traceNorm_le_card_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : traceNorm X ≤ (Fintype.card n : ℝ) * opNorm X := by
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm X
  rw [← htr]
  have h1 : (X * W).trace.re ≤ ‖(X * W).trace‖ := Complex.re_le_norm _
  have h2 : ‖(X * W).trace‖ ≤ ∑ i : n, ‖(X * W) i i‖ := norm_sum_le _ _
  have h3 : ∀ i : n, ‖(X * W) i i‖ ≤ opNorm X := fun i => by
    have hv := (s8_opNorm_le_iff_sum (X * W) (s8_opNorm_nonneg _)).mp le_rfl (Pi.single i 1)
    have hsum1 : (∑ j : n, ‖(Pi.single i (1 : ℂ) : n → ℂ) j‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum1, mul_one] at hv
    have hle_i : ‖((X * W) *ᵥ Pi.single i 1) i‖ ^ 2 ≤ opNorm (X * W) ^ 2 :=
      (Finset.single_le_sum (f := fun k => ‖((X * W) *ᵥ Pi.single i 1) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hv
    have hent : ((X * W) *ᵥ Pi.single i 1) i = (X * W) i i := by simp
    rw [hent] at hle_i
    have h4 : ‖(X * W) i i‖ ≤ opNorm (X * W) :=
      (sq_le_sq₀ (norm_nonneg _) (s8_opNorm_nonneg _)).mp hle_i
    exact h4.trans ((s8_opNorm_mul X W).trans (mul_le_of_le_one_right (s8_opNorm_nonneg X) hW))
  calc (X * W).trace.re ≤ ∑ i : n, ‖(X * W) i i‖ := h1.trans h2
    _ ≤ ∑ _i : n, opNorm X := Finset.sum_le_sum fun i _ => h3 i
    _ = (Fintype.card n : ℝ) * opNorm X := by simp

open scoped Matrix.Norms.L2Operator in
lemma s8_traceNorm_matIntegral_le {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (μ : Measure α) (f : α → Matrix n n ℂ)
    (hf : ∀ x y, Integrable (fun a => f a x y) μ) :
    Integrable (fun a => traceNorm (f a)) μ ∧
    traceNorm (s8_matIntegral μ f) ≤ ∫ a, traceNorm (f a) ∂μ := by
  have hf_boch := (s8_matIntegral_eq_bochner μ f hf).1
  have htn_cont : Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε / ((Fintype.card n : ℝ) + 1), div_pos hε (by positivity), fun B hB => ?_⟩
    rw [Real.dist_eq]
    have hsub1 : traceNorm B - traceNorm A ≤ traceNorm (B - A) := by
      have := s8_traceNorm_triangle A (B - A); rw [add_sub_cancel] at this; linarith
    have hsub2 : traceNorm A - traceNorm B ≤ traceNorm (B - A) := by
      have h1 := s8_traceNorm_triangle B (A - B); rw [add_sub_cancel] at h1
      have h2 : A - B = -(B - A) := by abel
      rw [h2, s8_traceNorm_neg] at h1; linarith
    have habs : |traceNorm B - traceNorm A| ≤ traceNorm (B - A) := abs_le.mpr ⟨by linarith, hsub1⟩
    have hcard_bd := s8_traceNorm_le_card_opNorm (B - A)
    have hdist : opNorm (B - A) = dist B A := (dist_eq_norm B A).symm
    have hlt : ((Fintype.card n : ℝ)) * dist B A <
        ((Fintype.card n : ℝ) + 1) * (ε / ((Fintype.card n : ℝ) + 1)) := by
      have hd_nn : 0 ≤ dist B A := dist_nonneg
      calc ((Fintype.card n : ℝ)) * dist B A
          ≤ ((Fintype.card n : ℝ) + 1) * dist B A :=
            mul_le_mul_of_nonneg_right (by linarith) hd_nn
        _ < ((Fintype.card n : ℝ) + 1) * (ε / ((Fintype.card n : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hB (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hlt
    rw [hdist] at hcard_bd
    linarith
  have htn_int : Integrable (fun a => traceNorm (f a)) μ := by
    refine ((hf_boch.norm.const_mul (Fintype.card n : ℝ))).mono'
      (htn_cont.comp_aestronglyMeasurable hf_boch.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (s8_traceNorm_nonneg _)]
    exact s8_traceNorm_le_card_opNorm (f a)
  refine ⟨htn_int, ?_⟩
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (s8_matIntegral μ f)
  rw [← htr]
  let trW_lm : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * W).trace
      map_add' := fun A B => by rw [Matrix.add_mul, trace_add]
      map_smul' := fun c A => by rw [Matrix.smul_mul, trace_smul]; rfl }
  let trW_mat : Matrix n n ℂ →ₗ[ℂ] Matrix Unit Unit ℂ :=
    { toFun := fun M => Matrix.of fun _ _ => trW_lm M
      map_add' := fun A B => by ext i j; simp only [Matrix.add_apply, of_apply]; exact trW_lm.map_add A B
      map_smul' := fun c A => by ext i j; simp only [Matrix.smul_apply, of_apply, RingHom.id_apply]; exact trW_lm.map_smul c A }
  have hlin := s8_matIntegral_linear μ trW_mat f hf
  have hint_tr : Integrable (fun a => (f a * W).trace) μ := hlin.1 () ()
  have hent : (s8_matIntegral μ f * W).trace.re = (∫ a, (f a * W).trace ∂μ).re := by
    have h0 := congrArg Complex.re (congrFun (congrFun hlin.2 ()) ())
    simpa only [trW_mat, trW_lm, LinearMap.coe_mk, AddHom.coe_mk, s8_matIntegral, of_apply] using h0
  rw [hent]
  change Complex.reCLM (∫ a, (f a * W).trace ∂μ) ≤ _
  rw [← Complex.reCLM.integral_comp_comm hint_tr]
  refine integral_mono (Complex.reCLM.integrable_comp hint_tr) htn_int fun a => ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  exact (Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm (f a) W hW)

open scoped Matrix.Norms.L2Operator in
/-- Carathéodory reduction of `Q' = ∫ θ, exp(A_θ θ) dπ(θ)` to a finite `Fin N` convex mixture of
normalized exponentials `exp(A_v a)` at parameter points `‖θv a‖_∞ ≤ M_param`. -/
lemma s8_caratheodory_Q_prime {idx : Type*} [Fintype idx] [DecidableEq idx]
    {k : ℕ} {M_param : ℝ} (hM : 0 < M_param)
    (ρ₀_U : Matrix idx idx ℂ) (hρ₀ : IsState ρ₀_U)
    (Ar_U : Fin k → Matrix idx idx ℂ) (hAr_herm : ∀ r, (Ar_U r).IsHermitian)
    (π : Measure (Fin k → ℝ)) [IsProbabilityMeasure π]
    (b : (Fin k → ℝ) → ℝ)
    (hθ_bd : ∀ᵐ θ ∂π, ∀ r : Fin k, |θ r| ≤ M_param)
    (hZ_ae : ∀ᵐ θ ∂π,
      (ρ₀_U * NormedSpace.exp (((b θ : ℝ) : ℂ) • 1 +
        ∑ r : Fin k, ((θ r : ℝ) : ℂ) • Ar_U r)).trace = 1) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (w : Fin N → ℝ) (θv : Fin N → Fin k → ℝ) (b_eff : Fin N → ℝ),
      (∀ a, 0 ≤ w a) ∧ (∑ a : Fin N, w a = 1) ∧ (∀ a r, |θv a r| ≤ M_param) ∧
      (∀ a, (ρ₀_U * NormedSpace.exp (((b_eff a : ℝ) : ℂ) • 1 +
        ∑ r : Fin k, ((θv a r : ℝ) : ℂ) • Ar_U r)).trace = 1) ∧
      s8_matIntegral π (fun θ => NormedSpace.exp (((b θ : ℝ) : ℂ) • 1 +
        ∑ r : Fin k, ((θ r : ℝ) : ℂ) • Ar_U r)) =
      ∑ a : Fin N, ((w a : ℝ) : ℂ) • NormedSpace.exp (((b_eff a : ℝ) : ℂ) • 1 +
        ∑ r : Fin k, ((θv a r : ℝ) : ℂ) • Ar_U r) := by
  let S_U (θ : Fin k → ℝ) : Matrix idx idx ℂ :=
    ∑ r : Fin k, ((θ r : ℝ) : ℂ) • Ar_U r
  have hSU_herm : ∀ θ, (S_U θ).IsHermitian := fun θ => by
    dsimp only [S_U]
    refine s8_isHermitian_finset_sum _ _ fun r _ => ?_
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, (hAr_herm r).eq, Complex.star_def, Complex.conj_ofReal]
  let Z_0 (θ : Fin k → ℝ) : ℝ := (ρ₀_U * NormedSpace.exp (S_U θ)).trace.re
  have hZ0_pos : ∀ θ, 0 < Z_0 θ := fun θ => by
    have hp := (s8_tiltedZ_pos_and_log_le ρ₀_U (S_U θ) hρ₀.1 hρ₀.2 (hSU_herm θ)).1 1
    simpa [tiltedZ, Z_0] using hp
  have hexp_scalar_split : ∀ (c : ℝ) (θ : Fin k → ℝ),
      NormedSpace.exp (((c : ℝ) : ℂ) • 1 + S_U θ) =
        ((Real.exp c : ℝ) : ℂ) • NormedSpace.exp (S_U θ) := by
    intro c θ
    have hcomm : Commute (((c : ℝ) : ℂ) • (1 : Matrix idx idx ℂ)) (S_U θ) :=
      (Commute.one_left (S_U θ)).smul_left _
    rw [Matrix.exp_add_of_commute _ _ hcomm]
    have hexp1 : NormedSpace.exp (((c : ℝ) : ℂ) • (1 : Matrix idx idx ℂ)) =
        ((Real.exp c : ℝ) : ℂ) • 1 := by
      have h1 : (((c : ℝ) : ℂ) • (1 : Matrix idx idx ℂ)) =
          diagonal (fun _ : idx => ((c : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [h1, Matrix.exp_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      · simp [h]
    rw [hexp1, Matrix.smul_mul, Matrix.one_mul]
  let Φ (θ : Fin k → ℝ) : Matrix idx idx ℂ :=
    (((Z_0 θ)⁻¹ : ℝ) : ℂ) • NormedSpace.exp (S_U θ)
  have hSU_cont : Continuous S_U :=
    continuous_finset_sum _ fun r _ =>
      (Complex.continuous_ofReal.comp (continuous_apply r)).smul continuous_const
  have hexpSU_cont : Continuous (fun θ => NormedSpace.exp (S_U θ)) := by
    letI : NormedAlgebra ℚ (Matrix idx idx ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix idx idx ℂ)
    exact (NormedSpace.exp_continuous (𝔸 := Matrix idx idx ℂ)).comp hSU_cont
  have hZ0_cont : Continuous Z_0 := by
    dsimp only [Z_0]
    refine Complex.continuous_re.comp ?_
    have htr_cont : Continuous (fun M : Matrix idx idx ℂ => M.trace) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact htr_cont.comp (continuous_const.mul hexpSU_cont)
  have hΦ_cont : Continuous Φ :=
    (Complex.continuous_ofReal.comp (hZ0_cont.inv₀ fun θ => (hZ0_pos θ).ne')).smul hexpSU_cont
  let Box : Set (Fin k → ℝ) := Set.Icc (fun _ => -M_param) (fun _ => M_param)
  have hBox_comp : IsCompact Box := isCompact_Icc
  have hBox_ne : Box.Nonempty :=
    ⟨fun _ => 0, fun _ => by linarith, fun _ => by linarith⟩
  let S_img : Set (Matrix idx idx ℂ) := Φ '' Box
  have hS_ne : S_img.Nonempty := hBox_ne.image Φ
  have hS_comp : IsCompact S_img := hBox_comp.image hΦ_cont
  let clamp (θ : Fin k → ℝ) : Fin k → ℝ :=
    fun r => max (-M_param) (min M_param (θ r))
  have hclamp_cont : Continuous clamp :=
    continuous_pi fun r =>
      continuous_const.max (continuous_const.min (continuous_apply r))
  have hclamp_mem : ∀ θ, clamp θ ∈ Box := fun θ =>
    ⟨fun r => le_max_left _ _, fun r => max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ θ, (∀ r, |θ r| ≤ M_param) → clamp θ = θ := fun θ hθ => by
    funext r
    have h := abs_le.mp (hθ r)
    dsimp only [clamp]
    rw [min_eq_right h.2, max_eq_right h.1]
  let f_raw (θ : Fin k → ℝ) : Matrix idx idx ℂ :=
    NormedSpace.exp (((b θ : ℝ) : ℂ) • 1 + S_U θ)
  have hae_eq : f_raw =ᵐ[π] (fun θ => Φ (clamp θ)) := by
    filter_upwards [hθ_bd, hZ_ae] with θ hθ hZ1
    rw [hclamp_eq θ hθ]
    dsimp only [f_raw, Φ]
    rw [hexp_scalar_split (b θ) θ] at hZ1 ⊢
    have hre := congrArg Complex.re hZ1
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
    change Real.exp (b θ) * Z_0 θ = 1 at hre
    have hexp_b : Real.exp (b θ) = (Z_0 θ)⁻¹ :=
      eq_inv_of_mul_eq_one_left hre
    rw [hexp_b]
  have hΦc_cont : Continuous (fun θ => Φ (clamp θ)) := hΦ_cont.comp hclamp_cont
  obtain ⟨B_norm, hB_norm⟩ := hS_comp.isBounded.exists_norm_le
  have hΦc_int : Integrable (fun θ => Φ (clamp θ)) π :=
    Integrable.of_bound hΦc_cont.aestronglyMeasurable B_norm
      (Filter.Eventually.of_forall fun θ => hB_norm _ ⟨clamp θ, hclamp_mem θ, rfl⟩)
  have hf_int : Integrable f_raw π := hΦc_int.congr hae_eq.symm
  have hmat_eq : s8_matIntegral π f_raw = ∫ θ, f_raw θ ∂π := by
    ext x y
    let eval_lm : Matrix idx idx ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M x y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact eval_lm.toContinuousLinearMap.integral_comp_comm hf_int
  have hae_hull : ∀ᵐ θ ∂π, f_raw θ ∈ convexHull ℝ S_img :=
    hae_eq.mono fun θ hθ => hθ.symm ▸ subset_convexHull ℝ S_img ⟨clamp θ, hclamp_mem θ, rfl⟩
  have hcara := s8_caratheodory_rep hS_ne hS_comp
  have hmem_hull : (∫ θ, f_raw θ ∂π) ∈ convexHull ℝ S_img :=
    (convex_convexHull ℝ S_img).integral_mem hcara.1.isClosed hae_hull hf_int
  obtain ⟨w, pts, hw_nn, hw_sum, hpts_mem, hint_eq⟩ := hcara.2 _ hmem_hull
  let N := Module.finrank ℝ (Matrix idx idx ℂ) + 1
  obtain ⟨θv, hθv_spec⟩ := Classical.axiomOfChoice fun a : Fin N => hpts_mem a
  let b_eff (a : Fin N) : ℝ := -Real.log (Z_0 (θv a))
  have hΦ_eq_exp : ∀ a : Fin N,
      pts a = NormedSpace.exp (((b_eff a : ℝ) : ℂ) • 1 + S_U (θv a)) := fun a => by
    rw [← (hθv_spec a).2]
    dsimp only [Φ, b_eff]
    rw [hexp_scalar_split (-Real.log (Z_0 (θv a))) (θv a), Real.exp_neg,
      Real.exp_log (hZ0_pos (θv a))]
  refine ⟨N, Nat.le_add_left 1 _, w, θv, b_eff, hw_nn, hw_sum, ?_, ?_, ?_⟩
  · intro a r
    exact abs_le.mpr ⟨(hθv_spec a).1.1 r, (hθv_spec a).1.2 r⟩
  · intro a
    change (ρ₀_U * NormedSpace.exp (((b_eff a : ℝ) : ℂ) • 1 + S_U (θv a))).trace = 1
    rw [← hΦ_eq_exp a, ← (hθv_spec a).2]
    dsimp only [Φ]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    have htr_real : (ρ₀_U * NormedSpace.exp (S_U (θv a))).trace = ((Z_0 (θv a) : ℝ) : ℂ) := by
      have hexp_psd : (NormedSpace.exp (S_U (θv a))).PosSemidef := by
        obtain ⟨U, lam, hU1, hU2, h1, -, -⟩ := s8_spec (S_U (θv a)) (hSU_herm (θv a))
        have : S_U (θv a) = s8_ud U (fun i => 1 * lam i) := by
          rw [h1]; congr 1; funext i; ring
        rw [this, s8_exp_ud hU1 hU2]
        exact s8_ud_psd U fun i => (Real.exp_pos _).le
      obtain ⟨Q, hQ_herm, hQ_sq⟩ : ∃ Q : Matrix idx idx ℂ, Q.IsHermitian ∧ Q * Q = ρ₀_U :=
        ⟨psdSqrt ρ₀_U, by rw [p1_sqrt hρ₀.1]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian,
          by rw [p1_sqrt hρ₀.1]; exact CFC.sqrt_mul_sqrt_self _ hρ₀.1.nonneg⟩
      have hcyc : (ρ₀_U * NormedSpace.exp (S_U (θv a))).trace =
          (Qᴴ * NormedSpace.exp (S_U (θv a)) * Q).trace := by
        rw [hQ_herm.eq, trace_mul_cycle, hQ_sq]
      have him0 : (ρ₀_U * NormedSpace.exp (S_U (θv a))).trace.im = 0 := by
        rw [hcyc]
        exact (Complex.nonneg_iff.mp ((hexp_psd.conjTranspose_mul_mul_same Q).trace_nonneg)).2.symm
      exact Complex.ext rfl (by simpa using him0)
    rw [htr_real, ← Complex.ofReal_mul, inv_mul_cancel₀ (hZ0_pos (θv a)).ne', Complex.ofReal_one]
  · change s8_matIntegral π f_raw = _
    rw [hmat_eq, hint_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hΦ_eq_exp a]
    ext i j; simp [Complex.real_smul, S_U]

lemma s8_sepConeP_smul {p : ℕ} (hp : 1 ≤ p) {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {c : ℝ} (hc : 0 ≤ c)
    {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ SepConeP α) :
    ((c : ℝ) : ℂ) • σ ∈ SepConeP α := by
  unfold SepConeP at hσ ⊢
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨M_i, hMi, rfl⟩ := hx
    let i₀ : Fin p := ⟨0, hp⟩
    let M'_i : ∀ i : Fin p, Matrix (α i) (α i) ℂ :=
      fun i => if i = i₀ then ((c : ℝ) : ℂ) • M_i i else M_i i
    refine AddSubmonoid.subset_closure ⟨M'_i, fun i => ?_, ?_⟩
    · dsimp only [M'_i]
      split_ifs with hi
      · have hsq : ((c : ℝ) : ℂ) • M_i i =
            (((Real.sqrt c : ℝ) : ℂ) • (1 : Matrix (α i) (α i) ℂ))ᴴ * M_i i *
              (((Real.sqrt c : ℝ) : ℂ) • (1 : Matrix (α i) (α i) ℂ)) := by
          rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
            ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
        rw [hsq]
        exact (hMi i).conjTranspose_mul_mul_same _
      · exact hMi i
    · ext x y
      simp only [kronPi, Matrix.smul_apply, smul_eq_mul, M'_i]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_neg (Finset.ne_of_mem_erase hi)]
  | zero => rw [smul_zero]; exact AddSubmonoid.zero_mem _
  | add _ _ _ _ h1 h2 => rw [smul_add]; exact AddSubmonoid.add_mem _ h1 h2

lemma s8_sepConeP_convex {p : ℕ} (hp : 1 ≤ p) {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Convex ℝ (SepConeP α) := by
  intro x hx y hy a b ha hb _
  have hreal_smul : ∀ (r : ℝ) (M : Matrix (∀ i, α i) (∀ i, α i) ℂ),
      r • M = ((r : ℝ) : ℂ) • M := fun r M => by ext; simp [Complex.real_smul]
  rw [hreal_smul, hreal_smul]
  exact AddSubmonoid.add_mem _ (s8_sepConeP_smul hp ha hx) (s8_sepConeP_smul hp hb hy)

lemma s8_psd_eq_zero_of_trace_re_zero {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : P.PosSemidef) (htr : P.trace.re = 0) : P = 0 := by
  obtain ⟨U, lam, hU1, hU2, hP_eq, -, -⟩ := s8_spec P hP.isHermitian
  have hlam_nn : ∀ i : m, 0 ≤ lam i := fun i => by
    have hD : (Uᴴ * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
    have hDeq : Uᴴ * P * U = diagonal (fun j => ((lam j : ℝ) : ℂ)) := by
      rw [hP_eq]; unfold s8_ud
      calc Uᴴ * (U * diagonal (fun j => ((lam j : ℝ) : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun j => ((lam j : ℝ) : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun j => ((lam j : ℝ) : ℂ)) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [hDeq] at hD
    have hdiag := hD.diag_nonneg (i := i)
    simp only [diagonal_apply_eq] at hdiag
    exact (Complex.nonneg_iff.mp hdiag).1
  have htr_sum : P.trace.re = ∑ i : m, lam i := by
    rw [hP_eq]; unfold s8_ud
    have hcyc : (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ).trace =
        (diagonal (fun i => ((lam i : ℝ) : ℂ))).trace := by
      rw [trace_mul_cycle, hU2, Matrix.one_mul]
    rw [hcyc, trace, Complex.re_sum]
    simp
  rw [htr_sum] at htr
  have hlam0 : ∀ i : m, lam i = 0 := fun i =>
    le_antisymm ((Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i)).trans htr.le)
      (hlam_nn i)
  rw [hP_eq]; unfold s8_ud
  have hd0 : diagonal (fun i : m => ((lam i : ℝ) : ℂ)) = 0 := by
    ext i j; by_cases h : i = j <;> simp [h, hlam0]
  rw [hd0, Matrix.mul_zero, Matrix.zero_mul]

lemma s8_kronPi_trace {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)]
    (M : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    (kronPi M).trace = ∏ i : Fin p, (M i).trace := by
  simp only [trace, diag_apply, kronPi]
  exact (Fintype.prod_sum fun i x_i => M i x_i x_i).symm

open scoped Matrix.Norms.L2Operator in
lemma s8_sepConeP_isClosed {p : ℕ} (hp : 1 ≤ p) {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] :
    IsClosed (SepConeP α) := by
  let P_set (i : Fin p) : Set (Matrix (α i) (α i) ℂ) :=
    {N | N.PosSemidef ∧ N.trace = 1}
  have hP_ne : ∀ i, (P_set i).Nonempty := fun i => by
    have hcard_pos : (0 : ℝ) < (Fintype.card (α i) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α i)
    refine ⟨(((Fintype.card (α i) : ℝ)⁻¹ : ℝ) : ℂ) • 1, ⟨?_, ?_⟩⟩
    · have hsq : (((Fintype.card (α i) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (α i) (α i) ℂ) =
          (((Real.sqrt ((Fintype.card (α i) : ℝ)⁻¹) : ℝ) : ℂ) • 1)ᴴ *
          (((Real.sqrt ((Fintype.card (α i) : ℝ)⁻¹) : ℝ) : ℂ) • 1) := by
        rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (inv_nonneg.mpr hcard_pos.le)]
      rw [hsq]; exact posSemidef_conjTranspose_mul_self _
    · simp [trace_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hcard_pos.ne']
  have hP_comp : ∀ i, IsCompact (P_set i) := fun i => by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq_set : P_set i =
          ({N : Matrix (α i) (α i) ℂ | Nᴴ = N} ∩
            ⋂ v : α i → ℂ, {N | 0 ≤ (star v ⬝ᵥ (N *ᵥ v)).re ∧ (star v ⬝ᵥ (N *ᵥ v)).im = 0}) ∩
          {N | N.trace = 1} := by
        ext N
        simp only [P_set, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
          posSemidef_iff_dotProduct_mulVec, IsHermitian, Complex.nonneg_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, fun v => ⟨(h2 v).1, (h2 v).2.symm⟩⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, fun v => ⟨(h2 v).1, (h2 v).2.symm⟩⟩, h3⟩
      rw [heq_set]
      have hct_cont : Continuous (fun N : Matrix (α i) (α i) ℂ => Nᴴ) :=
        continuous_pi fun x => continuous_pi fun y =>
          Complex.continuous_conj.comp ((continuous_apply x).comp (continuous_apply y))
      have htr_cont : Continuous (fun N : Matrix (α i) (α i) ℂ => N.trace) :=
        continuous_finset_sum _ fun x _ => (continuous_apply x).comp (continuous_apply x)
      have hquad_cont : ∀ v : α i → ℂ,
          Continuous (fun N : Matrix (α i) (α i) ℂ => star v ⬝ᵥ (N *ᵥ v)) := fun v => by
        simp only [dotProduct, mulVec]
        exact continuous_finset_sum _ fun x _ =>
          continuous_const.mul (continuous_finset_sum _ fun y _ =>
            (show Continuous (fun N : Matrix (α i) (α i) ℂ => N x y) from
              (continuous_apply y).comp (continuous_apply x)).mul continuous_const)
      refine ((isClosed_eq hct_cont continuous_id).inter
        (isClosed_iInter fun v =>
          (isClosed_le continuous_const (Complex.continuous_re.comp (hquad_cont v))).inter
            (isClosed_eq (Complex.continuous_im.comp (hquad_cont v)) continuous_const))).inter
        (isClosed_eq htr_cont continuous_const)
    · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun N hN => ?_⟩
      change opNorm N ≤ 1
      obtain ⟨U, lam, hU1, hU2, hN_eq, -, -⟩ := s8_spec N hN.1.isHermitian
      have hlam_nn : ∀ x : α i, 0 ≤ lam x := fun x => by
        have hD : (Uᴴ * N * U).PosSemidef := hN.1.conjTranspose_mul_mul_same U
        have hDeq : Uᴴ * N * U = diagonal (fun j => ((lam j : ℝ) : ℂ)) := by
          rw [hN_eq]; unfold s8_ud
          calc Uᴴ * (U * diagonal (fun j => ((lam j : ℝ) : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * diagonal (fun j => ((lam j : ℝ) : ℂ)) * (Uᴴ * U) := by
                  simp only [Matrix.mul_assoc]
            _ = diagonal (fun j => ((lam j : ℝ) : ℂ)) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        rw [hDeq] at hD
        have hdiag := hD.diag_nonneg (i := x)
        simp only [diagonal_apply_eq] at hdiag
        exact (Complex.nonneg_iff.mp hdiag).1
      have hlam_le1 : ∀ x : α i, |lam x| ≤ 1 := fun x => by
        rw [abs_of_nonneg (hlam_nn x)]
        have htr_sum : (∑ y : α i, lam y) = 1 := by
          have hc : (U * diagonal (fun y => ((lam y : ℝ) : ℂ)) * Uᴴ).trace =
              (diagonal (fun y => ((lam y : ℝ) : ℂ))).trace := by
            rw [trace_mul_cycle, hU2, Matrix.one_mul]
          have hre := congrArg Complex.re hN.2
          rw [hN_eq] at hre; unfold s8_ud at hre
          rw [hc, trace, Complex.re_sum] at hre
          simpa using hre
        rw [← htr_sum]
        exact Finset.single_le_sum (fun y _ => hlam_nn y) (Finset.mem_univ x)
      rw [hN_eq]
      exact s8_opNorm_ud_le hU1 hU2 lam zero_le_one hlam_le1
  let kron_fn : (∀ i : Fin p, Matrix (α i) (α i) ℂ) → Matrix (∀ i, α i) (∀ i, α i) ℂ := kronPi
  have hkron_cont : Continuous kron_fn :=
    continuous_pi fun x => continuous_pi fun y =>
      continuous_finset_prod _ fun i _ =>
        (show Continuous (fun M : Matrix (α i) (α i) ℂ => M (x i) (y i)) from
          (continuous_apply (y i)).comp (continuous_apply (x i))).comp (continuous_apply i)
  let S₁ : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
    kron_fn '' Set.univ.pi (fun i => P_set i)
  have hS₁_ne : S₁.Nonempty :=
    ⟨kronPi (fun i => Classical.choose (hP_ne i)),
      ⟨fun i => Classical.choose (hP_ne i),
        fun i _ => Classical.choose_spec (hP_ne i), rfl⟩⟩
  have hS₁_comp : IsCompact S₁ := (isCompact_univ_pi hP_comp).image hkron_cont
  have hC₁_comp : IsCompact (convexHull ℝ S₁) := (s8_caratheodory_rep hS₁_ne hS₁_comp).1
  have hC₁_sub : convexHull ℝ S₁ ⊆ SepConeP α := by
    refine convexHull_min ?_ (s8_sepConeP_convex hp)
    rintro _ ⟨M, hM, rfl⟩
    exact AddSubmonoid.subset_closure ⟨M, fun i => (hM i trivial).1, rfl⟩
  have hsep_decomp : ∀ σ ∈ SepConeP α,
      0 ≤ σ.trace.re ∧ (σ = 0 ∨ (0 < σ.trace.re ∧ (σ.trace.re)⁻¹ • σ ∈ convexHull ℝ S₁)) := by
    intro σ hσ
    unfold SepConeP at hσ
    induction hσ using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨M, hM, rfl⟩ := hx
      have htr_real : ∀ i, (M i).trace = (((M i).trace.re : ℝ) : ℂ) := fun i =>
        Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp (hM i).trace_nonneg).2.symm)
      have htr_nn : ∀ i, 0 ≤ (M i).trace.re := fun i =>
        (Complex.nonneg_iff.mp (hM i).trace_nonneg).1
      have hprod_tr : (kronPi M).trace = ((∏ i : Fin p, (M i).trace.re : ℝ) : ℂ) := by
        rw [s8_kronPi_trace]
        trans (∏ i : Fin p, (((M i).trace.re : ℝ) : ℂ))
        · exact Finset.prod_congr rfl fun i _ => htr_real i
        · exact (Complex.ofReal_prod _ _).symm
      have hre_prod : (kronPi M).trace.re = ∏ i : Fin p, (M i).trace.re := by
        rw [hprod_tr, Complex.ofReal_re]
      have hprod_nn : 0 ≤ (kronPi M).trace.re :=
        hre_prod ▸ Finset.prod_nonneg fun i _ => htr_nn i
      refine ⟨hprod_nn, ?_⟩
      by_cases hex0 : ∃ i : Fin p, (M i).trace.re = 0
      · obtain ⟨i₀, hi₀⟩ := hex0
        have hMi0 : M i₀ = 0 := s8_psd_eq_zero_of_trace_re_zero (hM i₀) hi₀
        left
        ext u v
        simp only [kronPi, Matrix.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hMi0])
      · push Not at hex0
        have hpos_i : ∀ i, 0 < (M i).trace.re := fun i =>
          (htr_nn i).lt_of_ne (Ne.symm (hex0 i))
        have hprod_pos : 0 < (kronPi M).trace.re :=
          hre_prod ▸ Finset.prod_pos fun i _ => hpos_i i
        right
        refine ⟨hprod_pos, subset_convexHull ℝ S₁ ⟨fun i => (((M i).trace.re)⁻¹ : ℝ) • M i, ?_, ?_⟩⟩
        · intro i _
          dsimp only
          refine ⟨?_, ?_⟩
          · have hreal : (((M i).trace.re)⁻¹ : ℝ) • M i =
                ((((((M i).trace.re)⁻¹ : ℝ) : ℂ)) • M i) := by ext; simp [Complex.real_smul]
            rw [hreal]
            have hsq : (((((M i).trace.re)⁻¹ : ℝ) : ℂ)) • M i =
                (((Real.sqrt ((M i).trace.re)⁻¹ : ℝ) : ℂ) • 1)ᴴ * M i *
                  (((Real.sqrt ((M i).trace.re)⁻¹ : ℝ) : ℂ) • 1) := by
              rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
                ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (hpos_i i).le)]
            rw [hsq]; exact (hM i).conjTranspose_mul_mul_same _
          · have hreal : (((M i).trace.re)⁻¹ : ℝ) • M i =
                ((((((M i).trace.re)⁻¹ : ℝ) : ℂ)) • M i) := by ext; simp [Complex.real_smul]
            rw [hreal, trace_smul, htr_real i, smul_eq_mul, Complex.ofReal_re, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (hpos_i i).ne', Complex.ofReal_one]
        · ext u v
          simp only [kron_fn, kronPi, Matrix.smul_apply, Complex.real_smul, hre_prod]
          rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Complex.ofReal_prod]
    | zero => exact ⟨by simp, Or.inl rfl⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨hx_nn, rfl | ⟨hx_pos, hx_mem⟩⟩
      · simpa using ihy
      rcases ihy with ⟨hy_nn, rfl | ⟨hy_pos, hy_mem⟩⟩
      · simpa using ⟨hx_nn, Or.inr ⟨hx_pos, hx_mem⟩⟩
      have hxy_tr : (x + y).trace.re = x.trace.re + y.trace.re := by
        rw [trace_add, Complex.add_re]
      have hxy_pos : 0 < (x + y).trace.re := by linarith
      refine ⟨hxy_pos.le, Or.inr ⟨hxy_pos, ?_⟩⟩
      let a := x.trace.re / (x + y).trace.re
      let b := y.trace.re / (x + y).trace.re
      have heq_comb : ((x + y).trace.re)⁻¹ • (x + y) =
          a • ((x.trace.re)⁻¹ • x) + b • ((y.trace.re)⁻¹ • y) := by
        have ha_inv : a * (x.trace.re)⁻¹ = ((x + y).trace.re)⁻¹ := by
          dsimp only [a]; field_simp [hx_pos.ne', hxy_pos.ne']
        have hb_inv : b * (y.trace.re)⁻¹ = ((x + y).trace.re)⁻¹ := by
          dsimp only [b]; field_simp [hy_pos.ne', hxy_pos.ne']
        rw [smul_smul, smul_smul, ha_inv, hb_inv, ← smul_add]
      rw [heq_comb]
      exact (convex_convexHull ℝ S₁) hx_mem hy_mem
        (div_nonneg hx_pos.le hxy_pos.le) (div_nonneg hy_pos.le hxy_pos.le)
        (by dsimp only [a, b]; rw [← add_div, ← hxy_tr, div_self hxy_pos.ne'])
  obtain ⟨B_C, hB_C⟩ := hC₁_comp.isBounded.exists_norm_le
  have hBC_nn : 0 ≤ B_C := by
    obtain ⟨z, hz⟩ := hS₁_ne
    exact (norm_nonneg z).trans (hB_C z (subset_convexHull ℝ S₁ hz))
  refine IsSeqClosed.isClosed fun u σ hu h_tend => ?_
  have htr_cont : Continuous (fun M : Matrix (∀ i, α i) (∀ i, α i) ℂ => M.trace.re) :=
    Complex.continuous_re.comp
      (continuous_finset_sum _ fun x _ => (continuous_apply x).comp (continuous_apply x))
  have htr_tend : Filter.Tendsto (fun n => (u n).trace.re) Filter.atTop (nhds σ.trace.re) :=
    (htr_cont.tendsto σ).comp h_tend
  have hσ_tr_nn : 0 ≤ σ.trace.re :=
    ge_of_tendsto' htr_tend fun n => (hsep_decomp (u n) (hu n)).1
  rcases hσ_tr_nn.eq_or_lt with htr0 | htr_pos
  · have hnorm_le : ∀ n, ‖u n‖ ≤ (u n).trace.re * B_C := fun n => by
      rcases (hsep_decomp (u n) (hu n)).2 with h0 | ⟨hpos, hmem⟩
      · rw [h0, norm_zero, trace_zero, Complex.zero_re, zero_mul]
      · have h1 : u n = (u n).trace.re • (((u n).trace.re)⁻¹ • u n) := by
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        conv_lhs => rw [h1]
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left (hB_C _ hmem) hpos.le
    have h0_tend : Filter.Tendsto (fun n => (u n).trace.re * B_C) Filter.atTop (nhds 0) := by
      simpa [← htr0] using htr_tend.mul_const B_C
    have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) hnorm_le h0_tend
    have hσ0 : σ = 0 := tendsto_nhds_unique h_tend hu_zero
    rw [hσ0]; exact AddSubmonoid.zero_mem _
  · have hev_pos : ∀ᶠ n in Filter.atTop, 0 < (u n).trace.re :=
      htr_tend.eventually (lt_mem_nhds htr_pos)
    have hinv_tend : Filter.Tendsto (fun n => ((u n).trace.re)⁻¹ • u n)
        Filter.atTop (nhds ((σ.trace.re)⁻¹ • σ)) :=
      (htr_tend.inv₀ htr_pos.ne').smul h_tend
    have hev_mem : ∀ᶠ n in Filter.atTop, ((u n).trace.re)⁻¹ • u n ∈ convexHull ℝ S₁ := by
      filter_upwards [hev_pos] with n hn
      rcases (hsep_decomp (u n) (hu n)).2 with h0 | ⟨_, hmem⟩
      · rw [h0, trace_zero, Complex.zero_re] at hn; exact absurd hn (lt_irrefl 0)
      · exact hmem
    have hlim_mem : (σ.trace.re)⁻¹ • σ ∈ convexHull ℝ S₁ :=
      hC₁_comp.isClosed.mem_of_tendsto hinv_tend hev_mem
    have hσ_eq : σ = ((σ.trace.re : ℝ) : ℂ) • ((σ.trace.re)⁻¹ • σ) := by
      have hreal : (((σ.trace.re : ℝ) : ℂ) • ((σ.trace.re)⁻¹ • σ)) =
          σ.trace.re • ((σ.trace.re)⁻¹ • σ) := by ext; simp [Complex.real_smul]
      rw [hreal, smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
    rw [hσ_eq]
    exact s8_sepConeP_smul hp htr_pos.le (hC₁_sub hlim_mem)

open scoped Matrix.Norms.L2Operator in
lemma s8_sepConeP_matIntegral_mem {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    {α : Fin p → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (g : (Fin p → Fin k → ℝ) → Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {B_max : ℝ} (hB : 0 < B_max)
    (hg_mem : ∀ y, g y ∈ SepConeP α)
    (hg_supp : ∀ y, (∃ i r, B_max < |y i r|) → g y = 0)
    (hg_int : ∀ x z, Integrable (fun y => g y x z) volume) :
    s8_matIntegral volume g ∈ SepConeP α := by
  have ⟨hg_boch, hmat_eq⟩ := s8_matIntegral_eq_bochner volume g hg_int
  rw [hmat_eq]
  let Box_Y : Set (Fin p → Fin k → ℝ) :=
    Set.univ.pi (fun _ : Fin p => Set.univ.pi (fun _ : Fin k => Set.Icc (-B_max) B_max))
  have hcompl0 : ∀ y ∉ Box_Y, g y = 0 := by
    intro y hy
    refine hg_supp y ?_
    by_contra hall; push Not at hall
    exact hy fun i _ r _ => abs_le.mp (hall i r)
  have hvol_Icc : (volume : Measure ℝ) (Set.Icc (-B_max) B_max) = ENNReal.ofReal (2 * B_max) := by
    rw [Real.volume_Icc]; ring_nf
  have hvol_Box : (volume : Measure (Fin p → Fin k → ℝ)) Box_Y =
      (ENNReal.ofReal (2 * B_max)) ^ (p * k) := by
    change Measure.pi (fun _ : Fin p => Measure.pi (fun _ : Fin k => (volume : Measure ℝ))) Box_Y = _
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi, hvol_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm k p]
  have h2B_pos : 0 < 2 * B_max := by linarith
  have hvol_ne0 : volume Box_Y ≠ 0 := by
    rw [hvol_Box]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr h2B_pos).ne'
  have hvol_lt_top : volume Box_Y ≠ ⊤ := by
    rw [hvol_Box]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hset_eq : (∫ y, g y) = ∫ y in Box_Y, g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0).symm
  have havg_mem : (⨍ y in Box_Y, g y) ∈ SepConeP α :=
    (s8_sepConeP_convex hp).set_average_mem (s8_sepConeP_isClosed hp) hvol_ne0 hvol_lt_top
      (Filter.Eventually.of_forall hg_mem) hg_boch.integrableOn
  have hreal_pos : 0 < volume.real Box_Y :=
    ENNReal.toReal_pos hvol_ne0 hvol_lt_top
  have havg_smul : (∫ y in Box_Y, g y) =
      (((volume.real Box_Y : ℝ) : ℂ)) • (⨍ y in Box_Y, g y) := by
    have h1 : (((volume.real Box_Y : ℝ) : ℂ)) • (⨍ y in Box_Y, g y) =
        (volume.real Box_Y) • (⨍ y in Box_Y, g y) := by ext; simp [Complex.real_smul]
    rw [h1, setAverage_eq, smul_smul, mul_inv_cancel₀ hreal_pos.ne', one_smul]
  rw [hset_eq, havg_smul]
  exact s8_sepConeP_smul hp hreal_pos.le havg_mem

open scoped Matrix.Norms.L2Operator in
/-- Scalar MVT Grönwall bound for `hsNorm (Z τ)` on `τ ∈ [0, 1]` when
`Z' τ = K_L τ * Z τ + Z τ * K_R τ`. -/
lemma s8_gronwall_hsNorm {n : Type*} [Fintype n] [DecidableEq n]
    (Z K_L K_R : ℝ → Matrix n n ℂ) {A_lin B_quad : ℝ}
    (hZ_d : ∀ τ : ℝ, HasDerivAt Z (K_L τ * Z τ + Z τ * K_R τ) τ)
    (hK_bd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      opNorm ((1 / 2 : ℂ) • (K_L τ + (K_L τ)ᴴ)) +
        opNorm ((1 / 2 : ℂ) • (K_R τ + (K_R τ)ᴴ)) ≤ A_lin + B_quad * τ) :
    hsNorm (Z 1) ≤ Real.exp (A_lin + B_quad / 2) * hsNorm (Z 0) := by
  let f : ℝ → ℝ := fun τ => hsNorm (Z τ) ^ 2
  let f' : ℝ → ℝ := fun τ => 2 * ((Z τ)ᴴ * (K_L τ * Z τ + Z τ * K_R τ)).trace.re
  have hf_eq : ∀ τ, f τ = ∑ i : n, ∑ j : n, ((Z τ i j).re ^ 2 + (Z τ i j).im ^ 2) := by
    intro τ
    dsimp only [f]
    rw [s8_hsNorm_sq, s8_trace_conjTranspose_mul_self_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hf_d : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := by
    intro τ
    let Z' := K_L τ * Z τ + Z τ * K_R τ
    have hent_d : ∀ i j : n, HasDerivAt (fun u => Z u i j) (Z' i j) τ := fun i j => by
      let ev : Matrix n n ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ (hZ_d τ)
    have hsum_d : HasDerivAt (fun u => ∑ i : n, ∑ j : n, ((Z u i j).re ^ 2 + (Z u i j).im ^ 2))
        (∑ i : n, ∑ j : n, (2 * (Z τ i j).re * (Z' i j).re + 2 * (Z τ i j).im * (Z' i j).im)) τ :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => by
        have hre : HasDerivAt (fun u => (Z u i j).re) (Z' i j).re τ :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hent_d i j)
        have him : HasDerivAt (fun u => (Z u i j).im) (Z' i j).im τ :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hent_d i j)
        have hre2 := (hasDerivAt_pow 2 ((Z τ i j).re)).comp τ hre
        have him2 := (hasDerivAt_pow 2 ((Z τ i j).im)).comp τ him
        exact (hre2.add him2).congr_deriv (by simp)
    have hfeq_fn : f = fun u => ∑ i : n, ∑ j : n, ((Z u i j).re ^ 2 + (Z u i j).im ^ 2) :=
      funext hf_eq
    rw [hfeq_fn]
    refine hsum_d.congr_deriv ?_
    dsimp only [f', Z']
    rw [trace, Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]; ring
  have htr_herm_le : ∀ (X K : Matrix n n ℂ),
      (Xᴴ * K * X).trace.re ≤ opNorm ((1 / 2 : ℂ) • (K + Kᴴ)) * (Xᴴ * X).trace.re := by
    intro X K
    let H_K := (1 / 2 : ℂ) • (K + Kᴴ)
    have hHK_herm : H_K.IsHermitian := by
      dsimp only [H_K]; unfold Matrix.IsHermitian
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
      norm_num
    have hre_eq : (Xᴴ * K * X).trace.re = (Xᴴ * H_K * X).trace.re := by
      have hconj : ((Xᴴ * K * X)ᴴ).trace.re = (Xᴴ * K * X).trace.re := by
        rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
      have hct : (Xᴴ * K * X)ᴴ = Xᴴ * Kᴴ * X := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      rw [hct] at hconj
      dsimp only [H_K]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        trace_smul, trace_add]
      have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
      rw [hhalf, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hconj]
      ring
    rw [hre_eq]
    obtain ⟨U, lam, hU1, hU2, hHK_ud, -, -⟩ := s8_spec H_K hHK_herm
    have hlam_le : ∀ i : n, lam i ≤ opNorm H_K := fun i => by
      have hcol : H_K *ᵥ (fun r => U r i) = ((lam i : ℝ) : ℂ) • (fun r => U r i) := by
        rw [hHK_ud]; unfold s8_ud
        have hU2_col : ∀ j : n, (Uᴴ *ᵥ (fun r => U r i)) j = if j = i then 1 else 0 := fun j => by
          have := congrFun (congrFun hU2 j) i
          simpa only [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using this
        funext r
        simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        have hd_col : ((diagonal fun k => ((lam k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ fun r => U r i)) =
            fun j => if j = i then ((lam i : ℝ) : ℂ) else 0 := by
          funext j
          rw [mulVec_diagonal, hU2_col j]
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        rw [hd_col]
        simp [mulVec, dotProduct, Pi.smul_apply]; ring
      have hunit : (∑ r : n, ‖U r i‖ ^ 2) = 1 := by
        have h1 := congrArg Complex.re (congrFun (congrFun hU2 i) i)
        simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq, Complex.one_re,
          Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h2 := s8_star_mul_self_c (U r i)
        have h3 := congrArg Complex.re h2
        rw [Complex.ofReal_re] at h3
        exact h3.symm
      have hv := (s8_opNorm_le_iff_sum H_K (s8_opNorm_nonneg _)).mp le_rfl (fun r => U r i)
      rw [hcol, hunit, mul_one] at hv
      have hsum_lam : (∑ r : n, ‖(((lam i : ℝ) : ℂ) • fun r => U r i) r‖ ^ 2) = (lam i) ^ 2 := by
        simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, ← Finset.mul_sum, hunit, mul_one]
      rw [hsum_lam] at hv
      have habs : |lam i| ≤ opNorm H_K := by
        rw [← sq_abs] at hv
        exact (sq_le_sq₀ (abs_nonneg _) (s8_opNorm_nonneg _)).mp hv
      exact (le_abs_self _).trans habs
    have hpsd_diff : (((opNorm H_K : ℝ) : ℂ) • 1 - H_K).PosSemidef := by
      have h1 : (((opNorm H_K : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
          s8_ud U (fun _ => opNorm H_K) := (s8_ud_const hU1 (opNorm H_K)).symm
      have h2 : (((opNorm H_K : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H_K) =
          s8_ud U (fun _ => opNorm H_K) + -(s8_ud U lam) := by
        rw [← h1, ← hHK_ud, sub_eq_add_neg]
      rw [h2, s8_ud_neg, s8_ud_add]
      exact s8_ud_psd U fun i => sub_nonneg.mpr (hlam_le i)
    have hconj_psd := hpsd_diff.conjTranspose_mul_mul_same X
    have htr_nn := (Complex.nonneg_iff.mp hconj_psd.trace_nonneg).1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at htr_nn
    linarith
  have hf'_le : ∀ τ, 0 ≤ τ → τ ≤ 1 → f' τ ≤ (2 * A_lin + 2 * B_quad * τ) * f τ := by
    intro τ hτ0 hτ1
    dsimp only [f', f]
    rw [Matrix.mul_add, trace_add, Complex.add_re, s8_hsNorm_sq]
    have hL : ((Z τ)ᴴ * (K_L τ * Z τ)).trace.re ≤
        opNorm ((1 / 2 : ℂ) • (K_L τ + (K_L τ)ᴴ)) * ((Z τ)ᴴ * Z τ).trace.re := by
      rw [← Matrix.mul_assoc]; exact htr_herm_le (Z τ) (K_L τ)
    have hR : ((Z τ)ᴴ * (Z τ * K_R τ)).trace.re ≤
        opNorm ((1 / 2 : ℂ) • (K_R τ + (K_R τ)ᴴ)) * ((Z τ)ᴴ * Z τ).trace.re := by
      have hcyc : ((Z τ)ᴴ * (Z τ * K_R τ)).trace = ((Z τ)ᴴᴴ * K_R τ * (Z τ)ᴴ).trace := by
        rw [conjTranspose_conjTranspose, trace_mul_cycle, Matrix.mul_assoc]
      have hcyc2 : ((Z τ)ᴴᴴ * (Z τ)ᴴ).trace = ((Z τ)ᴴ * Z τ).trace := by
        rw [conjTranspose_conjTranspose, trace_mul_comm]
      rw [congrArg Complex.re hcyc]
      have h := htr_herm_le (Z τ)ᴴ (K_R τ)
      rwa [congrArg Complex.re hcyc2] at h
    have hsum_bd := mul_le_mul_of_nonneg_right (hK_bd τ hτ0 hτ1)
      (s8_trace_conjTranspose_mul_self_nonneg (Z τ))
    linarith
  let E_fn (τ : ℝ) : ℝ := -(2 * A_lin * τ + B_quad * τ ^ 2)
  have hE_d : ∀ τ : ℝ, HasDerivAt E_fn (-(2 * A_lin + 2 * B_quad * τ)) τ := fun τ =>
    ((((hasDerivAt_id τ).const_mul (2 * A_lin)).add
      ((hasDerivAt_pow 2 τ).const_mul B_quad)).neg).congr_deriv (by ring)
  let g_fn (τ : ℝ) : ℝ := Real.exp (E_fn τ) * f τ
  have hg_d : ∀ τ : ℝ, HasDerivAt g_fn
      (Real.exp (E_fn τ) * (f' τ - (2 * A_lin + 2 * B_quad * τ) * f τ)) τ := fun τ =>
    (((hE_d τ).exp).mul (hf_d τ)).congr_deriv (by ring)
  have hg_cont : Continuous g_fn :=
    (show Differentiable ℝ g_fn from fun τ => (hg_d τ).differentiableAt).continuous
  obtain ⟨ξ, ⟨hξ0, hξ1⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope g_fn _ zero_lt_one hg_cont.continuousOn (fun x _ => hg_d x)
  rw [sub_zero, div_one] at hslope
  have hg'_nonpos : Real.exp (E_fn ξ) * (f' ξ - (2 * A_lin + 2 * B_quad * ξ) * f ξ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hf'_le ξ hξ0.le hξ1.le))
  have hg1_le : g_fn 1 ≤ g_fn 0 := by linarith
  dsimp only [g_fn, E_fn, f] at hg1_le
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, neg_zero, Real.exp_zero,
    one_mul, mul_one, one_pow] at hg1_le
  have hmul := mul_le_mul_of_nonneg_left hg1_le (Real.exp_pos (2 * A_lin + B_quad)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  have hsqrt := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_sq (s8_hsNorm_nonneg _), Real.sqrt_mul (Real.exp_pos _).le,
    Real.sqrt_sq (s8_hsNorm_nonneg _)] at hsqrt
  have hexp_half : Real.sqrt (Real.exp (2 * A_lin + B_quad)) =
      Real.exp (A_lin + B_quad / 2) := by
    have : 2 * A_lin + B_quad = (A_lin + B_quad / 2) + (A_lin + B_quad / 2) := by ring
    rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rwa [hexp_half] at hsqrt

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm Grönwall bound for `V' τ = Q τ * V τ` on `τ ∈ [0, 1]`. -/
lemma s8_gronwall_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (V Q : ℝ → Matrix n n ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hV_d : ∀ τ : ℝ, HasDerivAt V (Q τ * V τ) τ)
    (hQ_bd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → opNorm (Q τ) ≤ K) :
    opNorm (V 1) ≤ Real.exp K * opNorm (V 0) := by
  by_cases hne : Nonempty n
  · obtain ⟨j₀⟩ := hne
    refine (s8_opNorm_le_iff_sum (V 1) (mul_nonneg (Real.exp_pos _).le (s8_opNorm_nonneg _))).mpr
      fun v => ?_
    let W_v : Matrix n n ℂ := Matrix.of fun i j => if j = j₀ then v i else 0
    let Z_v (τ : ℝ) : Matrix n n ℂ := V τ * W_v
    have hZ_d : ∀ τ : ℝ, HasDerivAt Z_v (Q τ * Z_v τ + Z_v τ * 0) τ := fun τ => by
      have h1 : HasDerivAt (fun u => V u * W_v) ((Q τ * V τ) * W_v) τ :=
        (hV_d τ).mul_const W_v
      exact h1.congr_deriv (by simp [Z_v, Matrix.mul_assoc])
    have hK_bd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        opNorm ((1 / 2 : ℂ) • (Q τ + (Q τ)ᴴ)) + opNorm ((1 / 2 : ℂ) • (0 + (0 : Matrix n n ℂ)ᴴ)) ≤
          K + 0 * τ := by
      intro τ hτ0 hτ1
      simp only [conjTranspose_zero, add_zero, smul_zero, s8_opNorm_zero, zero_mul]
      rw [s8_opNorm_smul]
      have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hn]
      have ha := s8_opNorm_add (Q τ) (Q τ)ᴴ
      rw [s8_opNorm_conjTranspose] at ha
      have hq := hQ_bd τ hτ0 hτ1
      linarith
    have hgron := s8_gronwall_hsNorm Z_v Q (fun _ => 0) hZ_d hK_bd
    simp only [zero_div, add_zero] at hgron
    have hhs_eq : ∀ M : Matrix n n ℂ, hsNorm (M * W_v) ^ 2 = ∑ i : n, ‖(M *ᵥ v) i‖ ^ 2 := by
      intro M
      rw [s8_hsNorm_sq, s8_trace_conjTranspose_mul_self_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j₀]
      · congr 1
        simp [Matrix.mul_apply, mulVec, dotProduct, W_v]
      · intro j _ hj
        have h0 : (M * W_v) i j = 0 := by simp [Matrix.mul_apply, W_v, hj]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hsq := pow_le_pow_left₀ (s8_hsNorm_nonneg _) hgron 2
    rw [mul_pow, hhs_eq (V 1), hhs_eq (V 0)] at hsq
    have hv0 := (s8_opNorm_le_iff_sum (V 0) (s8_opNorm_nonneg _)).mp le_rfl v
    calc (∑ i : n, ‖(V 1 *ᵥ v) i‖ ^ 2)
        ≤ Real.exp K ^ 2 * ∑ i : n, ‖(V 0 *ᵥ v) i‖ ^ 2 := hsq
      _ ≤ Real.exp K ^ 2 * (opNorm (V 0) ^ 2 * ∑ j : n, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv0 (sq_nonneg _)
      _ = (Real.exp K * opNorm (V 0)) ^ 2 * ∑ j : n, ‖v j‖ ^ 2 := by ring
  · haveI : IsEmpty n := not_nonempty_iff.mp hne
    have h0 : V 1 = 0 := Subsingleton.elim _ _
    rw [h0, s8_opNorm_zero]
    exact mul_nonneg (Real.exp_pos _).le (s8_opNorm_nonneg _)

/-! ### Section 8.5 Localized Thermal Mirrors: Geometry, Canonical Shells, and LR Spectral Multipliers -/

lemma s8_siteDist_symm {D : ℕ} (x y : Site D) : siteDist x y = siteDist y x := by
  unfold siteDist
  exact Finset.sum_congr rfl fun k _ => by rw [← Int.natAbs_neg, neg_sub]

lemma s8_siteDist_self {D : ℕ} (x : Site D) : siteDist x x = 0 := by
  unfold siteDist; simp

lemma s8_siteDist_triangle {D : ℕ} (x y z : Site D) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  unfold siteDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : x k - z k = (x k - y k) + (y k - z k) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

lemma s8_distToSet_le_of_mem {D : ℕ} (x : Site D) {y : Site D} {S : Finset (Site D)}
    (hy : y ∈ S) : distToSet x S ≤ siteDist x y := by
  unfold distToSet
  have hne : S.Nonempty := ⟨y, hy⟩
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)

lemma s8_admissibleGeom_uplus_and_card {D p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {c_star C_geom : ℝ} (hc_star : 0 < c_star) (hCgeom : 0 < C_geom)
    (hGeom : geom.IsAdmissibleGeom c_star C_geom) :
    (∀ (i : Fin p) (z : Site D), z ∈ geom.K i →
      ∀ x ∈ Λ, (siteDist x z : ℝ) ≤ geom.g / 8 → x ∈ geom.Uplus i) ∧
    ((Λ.card : ℝ) ≤ 9 * Real.exp (max c_star (2 * C_geom) * geom.g)) := by
  have hg_pos : 0 < geom.g := by linarith [geom.hg]
  rcases hGeom with hOrd | ⟨H_side, hWid⟩
  · refine ⟨fun i z hz x hx hdist => ?_, ?_⟩
    · refine hOrd.2.1 i x hx ?_
      exact (Nat.cast_le.mpr (s8_distToSet_le_of_mem x hz)).trans hdist
    · by_cases hΛ : Λ.Nonempty
      · have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hΛ
        calc (Λ.card : ℝ) = Real.exp (Real.log (Λ.card : ℝ)) := (Real.exp_log hcard_pos).symm
          _ ≤ Real.exp (c_star * geom.g) := Real.exp_le_exp.mpr hOrd.2.2.2
          _ ≤ 1 * Real.exp (max c_star (2 * C_geom) * geom.g) := by
              rw [one_mul]
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_pos.le)
          _ ≤ 9 * Real.exp (max c_star (2 * C_geom) * geom.g) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      · have h0 : Λ.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hΛ)
        rw [h0, Nat.cast_zero]
        positivity
  · rcases hWid with ⟨hD2, hH1, hBox, hK_sep, -, hUplus_in, -, -, hlogH⟩
    refine ⟨fun i z hz x hx hdist => hUplus_in i x hx fun j hj => ?_, ?_⟩
    · have hKj_ne : (geom.K j).Nonempty := geom.K_nonempty j
      have hmin_mem : distToSet x (geom.K j) ∈ (geom.K j).image (siteDist x) := by
        unfold distToSet; rw [dif_pos hKj_ne]; exact Finset.min'_mem _ _
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.mem_image.mp hmin_mem
      have hsep : geom.g ≤ (siteDist z y₀ : ℝ) := hK_sep i j hj.symm z hz y₀ hy₀
      have htri : (siteDist z y₀ : ℝ) ≤ (siteDist x z : ℝ) + (siteDist x y₀ : ℝ) := by
        have ht := s8_siteDist_triangle z x y₀
        rw [s8_siteDist_symm z x] at ht
        exact_mod_cast ht
      have hKi_le : (distToSet x (geom.K i) : ℝ) ≤ (siteDist x z : ℝ) :=
        Nat.cast_le.mpr (s8_distToSet_le_of_mem x hz)
      have hKj_eq : (siteDist x y₀ : ℝ) = (distToSet x (geom.K j) : ℝ) := by
        exact_mod_cast hy₀_eq
      linarith
    · let M_int : ℕ := Nat.floor H_side
      have hH_nn : 0 ≤ H_side := by linarith
      have hM_le : (M_int : ℝ) ≤ H_side := Nat.floor_le hH_nn
      let box_set : Finset (Site D) :=
        Fintype.piFinset fun _ : Fin D => Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)
      have hsub_box : Λ ⊆ box_set := by
        intro x hx
        rw [Fintype.mem_piFinset]
        intro k
        have hk := hBox x hx k
        have hna : (x k).natAbs ≤ M_int := by
          refine Nat.le_floor ?_
          have h1 : (((x k).natAbs : ℕ) : ℝ) = |(x k : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [h1]; exact hk
        have habs_z : |(x k)| ≤ (M_int : ℤ) := by
          have := Int.natCast_natAbs (x k)
          omega
        exact Finset.mem_Icc.mpr (abs_le.mp habs_z)
      have hcard_box : box_set.card = (2 * M_int + 1) ^ D := by
        dsimp only [box_set]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Int.card_Icc]
        omega
      have hcard_le : (Λ.card : ℝ) ≤ ((2 * M_int + 1 : ℝ)) ^ 2 := by
        have hcard_box2 : box_set.card = (2 * M_int + 1) ^ 2 := by rw [hcard_box, hD2]
        have h1 : Λ.card ≤ (2 * M_int + 1) ^ 2 := by
          rw [← hcard_box2]; exact Finset.card_le_card hsub_box
        exact_mod_cast h1
      have h2H_pos : 0 < 2 * H_side := by linarith
      have h2H_le : 2 * H_side ≤ Real.exp (C_geom * geom.g) := by
        rw [← Real.exp_log h2H_pos]; exact Real.exp_le_exp.mpr hlogH
      have hbase_le : (2 * M_int + 1 : ℝ) ≤ (3 / 2 : ℝ) * Real.exp (C_geom * geom.g) := by
        have : (2 * M_int + 1 : ℝ) ≤ 3 * H_side := by linarith
        linarith
      calc (Λ.card : ℝ) ≤ ((2 * M_int + 1 : ℝ)) ^ 2 := hcard_le
        _ ≤ ((3 / 2 : ℝ) * Real.exp (C_geom * geom.g)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase_le 2
        _ = (9 / 4 : ℝ) * Real.exp (2 * C_geom * geom.g) := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
        _ ≤ 9 * Real.exp (max c_star (2 * C_geom) * geom.g) := by
            refine mul_le_mul (by norm_num)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hg_pos.le))
              (Real.exp_pos _).le (by norm_num)

lemma s8_supportedOn_mono {D d : ℕ} {Λ S₁ S₂ : Finset (Site D)}
    (hsub : S₁ ⊆ S₂) {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S₁ O) :
    SupportedOn S₂ O := by
  obtain ⟨O₁, hO₁⟩ := hO
  let O₂ : Matrix (Config (S₂ ∩ Λ) d) (Config (S₂ ∩ Λ) d) ℂ :=
    fun p₂ q₂ =>
      if ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ → p₂ y = q₂ y then
        O₁ (fun z => p₂ ⟨z.1, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp z.2).1,
              (Finset.mem_inter.mp z.2).2⟩⟩)
           (fun z => q₂ ⟨z.1, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp z.2).1,
              (Finset.mem_inter.mp z.2).2⟩⟩)
      else 0
  refine ⟨O₂, fun p q => ?_⟩
  rw [hO₁ p q]
  dsimp only [O₂]
  by_cases h2 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = q x
  · rw [if_pos h2]
    by_cases h1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = q x
    · have h1' : ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ →
          p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ = q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ :=
        fun y hy => h1 ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ hy
      rw [if_pos h1, if_pos h1']
    · have h1' : ¬ ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ →
          p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ = q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ := by
        intro hall; apply h1; intro x hx
        by_cases hx2 : x.1 ∈ S₂
        · exact hall ⟨x.1, Finset.mem_inter.mpr ⟨hx2, x.2⟩⟩ hx
        · exact h2 x hx2
      rw [if_neg h1, if_neg h1']
  · have h1 : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = q x :=
      fun hall => h2 fun x hx => hall x fun hx1 => hx (hsub hx1)
    rw [if_neg h2, if_neg h1]

lemma s8_supportedOn_zero {D d : ℕ} {Λ S : Finset (Site D)} :
    SupportedOn S (0 : Matrix (Config Λ d) (Config Λ d) ℂ) :=
  ⟨0, fun _ _ => by simp⟩

lemma s8_supportedOn_smul {D d : ℕ} {Λ S : Finset (Site D)} (c : ℂ)
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) :
    SupportedOn S (c • O) := by
  obtain ⟨O_loc, hloc⟩ := hO
  refine ⟨c • O_loc, fun p q => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hloc p q]
  split_ifs <;> simp

lemma s8_supportedOn_add {D d : ℕ} {Λ S : Finset (Site D)}
    {A B : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn S B) :
    SupportedOn S (A + B) := by
  obtain ⟨A_loc, hAloc⟩ := hA
  obtain ⟨B_loc, hBloc⟩ := hB
  refine ⟨A_loc + B_loc, fun p q => ?_⟩
  simp only [Matrix.add_apply, hAloc p q, hBloc p q]
  split_ifs <;> simp

lemma s8_supportedOn_sub {D d : ℕ} {Λ S : Finset (Site D)}
    {A B : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn S B) :
    SupportedOn S (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact s8_supportedOn_add hA (s8_supportedOn_smul (-1) hB)

lemma s8_supportedOn_finset_sum {D d : ℕ} {Λ S : Finset (Site D)} {ι : Type*}
    (s : Finset ι) (f : ι → Matrix (Config Λ d) (Config Λ d) ℂ)
    (hf : ∀ i ∈ s, SupportedOn S (f i)) :
    SupportedOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact s8_supportedOn_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact s8_supportedOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def s8_splitEquiv {D d : ℕ} (Λ S : Finset (Site D)) :
    Config (S ∩ Λ) d × Config (Λ \ S) d ≃ Config Λ d where
  toFun st x :=
    if hx : x.1 ∈ S then st.1 ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩
    else st.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  invFun cfg :=
    (fun y => cfg ⟨y.1, (Finset.mem_inter.mp y.2).2⟩,
     fun z => cfg ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
  left_inv := fun ⟨s, t⟩ => by
    apply Prod.ext
    · funext y; simp [(Finset.mem_inter.mp y.2).1]
    · funext z; simp [(Finset.mem_sdiff.mp z.2).2]
  right_inv cfg := by
    funext x; by_cases hx : x.1 ∈ S <;> simp [hx]

lemma s8_supportedOn_mul_same {D d : ℕ} {Λ S : Finset (Site D)}
    {A B : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn S B) :
    SupportedOn S (A * B) := by
  obtain ⟨A_loc, hAloc⟩ := hA
  obtain ⟨B_loc, hBloc⟩ := hB
  refine ⟨A_loc * B_loc, fun p q => ?_⟩
  simp only [Matrix.mul_apply]
  rw [← (s8_splitEquiv Λ S).sum_comp, Fintype.sum_prod_type]
  by_cases hpq : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [if_pos hpq]
    let t₀ : Config (Λ \ S) d := fun z => p ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
    refine Finset.sum_congr rfl fun s_mid _ => ?_
    rw [Finset.sum_eq_single t₀]
    · have hc1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = s8_splitEquiv Λ S (s_mid, t₀) x := by
        intro x hx; simp [s8_splitEquiv, hx, t₀]
      have hc2 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → s8_splitEquiv Λ S (s_mid, t₀) x = q x := by
        intro x hx; simp [s8_splitEquiv, hx, t₀, hpq x hx]
      rw [hAloc p _, if_pos hc1, hBloc _ q, if_pos hc2]
      have hmid : (fun y : {y // y ∈ S ∩ Λ} =>
          s8_splitEquiv Λ S (s_mid, t₀) ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) = s_mid := by
        funext y; simp [s8_splitEquiv, (Finset.mem_inter.mp y.2).1]
      rw [hmid]
    · intro t' _ ht'
      have hne : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = s8_splitEquiv Λ S (s_mid, t') x := by
        intro hall; apply ht'; funext z
        have hz := hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ (Finset.mem_sdiff.mp z.2).2
        simpa [s8_splitEquiv, (Finset.mem_sdiff.mp z.2).2, t₀] using hz.symm
      rw [hAloc p _, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  · rw [if_neg hpq]
    refine Finset.sum_eq_zero fun s_mid _ => Finset.sum_eq_zero fun t' _ => ?_
    by_cases hc1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = s8_splitEquiv Λ S (s_mid, t') x
    · have hc2 : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → s8_splitEquiv Λ S (s_mid, t') x = q x :=
        fun hall => hpq fun x hx => (hc1 x hx).trans (hall x hx)
      rw [hBloc _ q, if_neg hc2, mul_zero]
    · rw [hAloc p _, if_neg hc1, zero_mul]

lemma s8_supportedOn_mul {D d : ℕ} {Λ S₁ S₂ : Finset (Site D)}
    {A B : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hA : SupportedOn S₁ A) (hB : SupportedOn S₂ B) :
    SupportedOn (S₁ ∪ S₂) (A * B) :=
  s8_supportedOn_mul_same (s8_supportedOn_mono Finset.subset_union_left hA)
    (s8_supportedOn_mono Finset.subset_union_right hB)

lemma s8_supportedOn_comm_of_disjoint {D d : ℕ} {Λ S₁ S₂ : Finset (Site D)}
    (hdisj : Disjoint S₁ S₂)
    {A B : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hA : SupportedOn S₁ A) (hB : SupportedOn S₂ B) :
    A * B = B * A := by
  obtain ⟨A_loc, hAloc⟩ := hA
  obtain ⟨B_loc, hBloc⟩ := hB
  ext p q
  simp only [Matrix.mul_apply]
  by_cases hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ ∪ S₂ → p x = q x
  · let r₁ : Config Λ d := fun x => if x.1 ∈ S₁ then q x else p x
    let r₂ : Config Λ d := fun x => if x.1 ∈ S₂ then q x else p x
    have hL : (∑ r : Config Λ d, A p r * B r q) =
        A_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
              (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) *
        B_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
              (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      rw [Finset.sum_eq_single r₁]
      · have hcA : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = r₁ x :=
          fun x hx => by simp [r₁, hx]
        have hcB : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → r₁ x = q x := fun x hx2 => by
          dsimp only [r₁]
          split_ifs with hx1
          · rfl
          · exact hout x (Finset.notMem_union.mpr ⟨hx1, hx2⟩)
        rw [hAloc p r₁, if_pos hcA, hBloc r₁ q, if_pos hcB]
        have hr1_A : (fun y : {y // y ∈ S₁ ∩ Λ} => r₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
            (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
          funext y; simp [r₁, (Finset.mem_inter.mp y.2).1]
        have hr1_B : (fun y : {y // y ∈ S₂ ∩ Λ} => r₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
            (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
          funext y
          have hnot1 : y.1 ∉ S₁ :=
            Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp y.2).1
          simp [r₁, hnot1]
        rw [hr1_A, hr1_B]
      · intro r _ hr
        by_cases hcA : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = r x
        · have hcB : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → r x = q x := by
            intro hall; apply hr; funext x
            dsimp only [r₁]
            split_ifs with hx1
            · exact hall x (Finset.disjoint_left.mp hdisj hx1)
            · exact (hcA x hx1).symm
          rw [hBloc r q, if_neg hcB, mul_zero]
        · rw [hAloc p r, if_neg hcA, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    have hR : (∑ r : Config Λ d, B p r * A r q) =
        B_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
              (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) *
        A_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
              (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      rw [Finset.sum_eq_single r₂]
      · have hcB : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = r₂ x :=
          fun x hx => by simp [r₂, hx]
        have hcA : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → r₂ x = q x := fun x hx1 => by
          dsimp only [r₂]
          split_ifs with hx2
          · rfl
          · exact hout x (Finset.notMem_union.mpr ⟨hx1, hx2⟩)
        rw [hBloc p r₂, if_pos hcB, hAloc r₂ q, if_pos hcA]
        have hr2_B : (fun y : {y // y ∈ S₂ ∩ Λ} => r₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
            (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
          funext y; simp [r₂, (Finset.mem_inter.mp y.2).1]
        have hr2_A : (fun y : {y // y ∈ S₁ ∩ Λ} => r₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
            (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
          funext y
          have hnot2 : y.1 ∉ S₂ :=
            Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp y.2).1
          simp [r₂, hnot2]
        rw [hr2_B, hr2_A]
      · intro r _ hr
        by_cases hcB : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = r x
        · have hcA : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → r x = q x := by
            intro hall; apply hr; funext x
            dsimp only [r₂]
            split_ifs with hx2
            · exact hall x (Finset.disjoint_right.mp hdisj hx2)
            · exact (hcB x hx2).symm
          rw [hAloc r q, if_neg hcA, mul_zero]
        · rw [hBloc p r, if_neg hcB, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    rw [hL, hR, mul_comm]
  · have hL0 : (∑ r : Config Λ d, A p r * B r q) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hcA : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = r x
      · have hcB : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → r x = q x :=
          fun hall => hout fun x hx =>
            (hcA x (Finset.notMem_union.mp hx).1).trans (hall x (Finset.notMem_union.mp hx).2)
        rw [hBloc r q, if_neg hcB, mul_zero]
      · rw [hAloc p r, if_neg hcA, zero_mul]
    have hR0 : (∑ r : Config Λ d, B p r * A r q) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hcB : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = r x
      · have hcA : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → r x = q x :=
          fun hall => hout fun x hx =>
            (hcB x (Finset.notMem_union.mp hx).2).trans (hall x (Finset.notMem_union.mp hx).1)
        rw [hAloc r q, if_neg hcA, mul_zero]
      · rw [hBloc p r, if_neg hcB, zero_mul]
    rw [hL0, hR0]

/-- Canonical conditional-expectation projection onto operators supported on `S`. -/
noncomputable def s8_condExp {D d : ℕ} (Λ S : Finset (Site D)) :
    Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ where
  toFun X :=
    (((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹) •
      (((Matrix.of fun (s₁ s₂ : Config (S ∩ Λ) d) =>
          ∑ t : Config (Λ \ S) d,
            X (s8_splitEquiv Λ S (s₁, t)) (s8_splitEquiv Λ S (s₂, t))) ⊗ₖ
        (1 : Matrix (Config (Λ \ S) d) (Config (Λ \ S) d) ℂ)).submatrix
        (s8_splitEquiv Λ S).symm (s8_splitEquiv Λ S).symm)
  map_add' A B := by
    ext p q
    simp [submatrix_apply, kroneckerMap_apply, Finset.sum_add_distrib, add_mul, mul_add]
  map_smul' c A := by
    ext p q
    simp only [RingHom.id_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply,
      of_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

lemma s8_condExp_supportedOn {D d : ℕ} (Λ S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    SupportedOn S (s8_condExp Λ S X) := by
  let O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ :=
    (((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹) •
      Matrix.of fun s₁ s₂ =>
        ∑ t : Config (Λ \ S) d, X (s8_splitEquiv Λ S (s₁, t)) (s8_splitEquiv Λ S (s₂, t))
  refine ⟨O_loc, fun p q => ?_⟩
  dsimp only [s8_condExp, LinearMap.coe_mk, AddHom.coe_mk, O_loc]
  rw [Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, of_apply, smul_eq_mul, one_apply]
  have hiff : ((s8_splitEquiv Λ S).symm p).2 = ((s8_splitEquiv Λ S).symm q).2 ↔
      ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x := by
    constructor
    · intro heq x hx
      have h := congrFun heq ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      simpa [s8_splitEquiv] using h
    · intro hall; funext z
      exact hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ (Finset.mem_sdiff.mp z.2).2
  have hs1 : ((s8_splitEquiv Λ S).symm p).1 =
      (fun y : {y // y ∈ S ∩ Λ} => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := rfl
  have hs2 : ((s8_splitEquiv Λ S).symm q).1 =
      (fun y : {y // y ∈ S ∩ Λ} => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := rfl
  rw [hs1, hs2]
  by_cases hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one, Matrix.smul_apply, of_apply, smul_eq_mul]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero, mul_zero]

lemma s8_opNorm_submatrix_inj_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β β ℂ) {f : α → β} (hf : Function.Injective f) :
    opNorm (M.submatrix f f) ≤ opNorm M := by
  classical
  rw [s8_opNorm_le_iff_sum _ (s8_opNorm_nonneg M)]
  intro v
  let w : β → ℂ := fun b => if h : ∃ a : α, f a = b then v (Classical.choose h) else 0
  have hw_f : ∀ a : α, w (f a) = v a := fun a => by
    have hex : ∃ a' : α, f a' = f a := ⟨a, rfl⟩
    dsimp only [w]
    rw [dif_pos hex, hf (Classical.choose_spec hex)]
  have hw_norm : (∑ b : β, ‖w b‖ ^ 2) = ∑ a : α, ‖v a‖ ^ 2 := by
    have hmap : (∑ a : α, ‖v a‖ ^ 2) =
        ∑ b ∈ Finset.univ.map ⟨f, hf⟩, ‖w b‖ ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ => by dsimp only [Function.Embedding.coeFn_mk]; rw [hw_f a]
    rw [hmap]
    refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
    have hnot : ¬ ∃ a : α, f a = b := by
      rintro ⟨a, rfl⟩; exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    dsimp only [w]; rw [dif_neg hnot, norm_zero, zero_pow (by norm_num)]
  have hmul_eq : ∀ a : α, ((M.submatrix f f) *ᵥ v) a = (M *ᵥ w) (f a) := fun a => by
    simp only [mulVec, dotProduct, submatrix_apply]
    have hmap : (∑ a' : α, M (f a) (f a') * v a') =
        ∑ b ∈ Finset.univ.map ⟨f, hf⟩, M (f a) b * w b := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun a' _ => by
        dsimp only [Function.Embedding.coeFn_mk]; rw [hw_f a']
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    have hnot : ¬ ∃ a' : α, f a' = b := by
      rintro ⟨a', rfl⟩; exact hb (Finset.mem_map.mpr ⟨a', Finset.mem_univ a', rfl⟩)
    dsimp only [w]; rw [dif_neg hnot, mul_zero]
  have hle1 : (∑ a : α, ‖((M.submatrix f f) *ᵥ v) a‖ ^ 2) ≤ ∑ b : β, ‖(M *ᵥ w) b‖ ^ 2 := by
    simp_rw [hmul_eq]
    have hmap : (∑ a : α, ‖(M *ᵥ w) (f a)‖ ^ 2) =
        ∑ b ∈ Finset.univ.map ⟨f, hf⟩, ‖(M *ᵥ w) b‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun b => sq_nonneg _
  have hle2 := (s8_opNorm_le_iff_sum M (s8_opNorm_nonneg M)).mp le_rfl w
  rw [hw_norm] at hle2
  exact hle1.trans hle2

lemma s8_condExp_opNorm_le {D d : ℕ} (hd : 2 ≤ d) (Λ S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    opNorm (s8_condExp Λ S X) ≤ opNorm X := by
  dsimp only [s8_condExp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [s8_opNorm_smul, s8_opNorm_submatrix_equiv]
  refine (mul_le_mul_of_nonneg_left (s8_opNorm_kron_one _) (norm_nonneg _)).trans ?_
  have hcard : Fintype.card (Config (Λ \ S) d) = d ^ (Λ \ S).card := by
    simp [Config]
  have hd_pos : (0 : ℝ) < ((d ^ (Λ \ S).card : ℕ) : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast pow_pos this _
  have hnorm_inv : ‖(((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹)‖ = (((d ^ (Λ \ S).card : ℕ) : ℝ)⁻¹) := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnorm_inv]
  have hsum_eq : (Matrix.of fun (s₁ s₂ : Config (S ∩ Λ) d) =>
      ∑ t : Config (Λ \ S) d, X (s8_splitEquiv Λ S (s₁, t)) (s8_splitEquiv Λ S (s₂, t))) =
      ∑ t : Config (Λ \ S) d,
        X.submatrix (fun s => s8_splitEquiv Λ S (s, t)) (fun s => s8_splitEquiv Λ S (s, t)) := by
    ext s₁ s₂; simp [Matrix.sum_apply, submatrix_apply]
  rw [hsum_eq]
  have hsum_le : opNorm (∑ t : Config (Λ \ S) d,
      X.submatrix (fun s => s8_splitEquiv Λ S (s, t)) (fun s => s8_splitEquiv Λ S (s, t))) ≤
      ((d ^ (Λ \ S).card : ℕ) : ℝ) * opNorm X := by
    calc opNorm (∑ t : Config (Λ \ S) d,
            X.submatrix (fun s => s8_splitEquiv Λ S (s, t)) (fun s => s8_splitEquiv Λ S (s, t)))
        ≤ ∑ t : Config (Λ \ S) d,
            opNorm (X.submatrix (fun s => s8_splitEquiv Λ S (s, t))
              (fun s => s8_splitEquiv Λ S (s, t))) := s8_opNorm_finset_sum _ _
      _ ≤ ∑ _t : Config (Λ \ S) d, opNorm X := by
          refine Finset.sum_le_sum fun t _ => s8_opNorm_submatrix_inj_le X ?_
          intro s₁ s₂ h
          exact (Prod.mk.inj ((s8_splitEquiv Λ S).injective h)).1
      _ = ((d ^ (Λ \ S).card : ℕ) : ℝ) * opNorm X := by
          simp [hcard]
  calc (((d ^ (Λ \ S).card : ℕ) : ℝ)⁻¹) *
        opNorm (∑ t : Config (Λ \ S) d,
          X.submatrix (fun s => s8_splitEquiv Λ S (s, t)) (fun s => s8_splitEquiv Λ S (s, t)))
      ≤ (((d ^ (Λ \ S).card : ℕ) : ℝ)⁻¹) * (((d ^ (Λ \ S).card : ℕ) : ℝ) * opNorm X) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hd_pos.le)
    _ = opNorm X := inv_mul_cancel_left₀ hd_pos.ne' (opNorm X)

lemma s8_condExp_eq_self {D d : ℕ} (hd : 2 ≤ d) (Λ S' S : Finset (Site D))
    (hsub : S' ⊆ S) {Y : Matrix (Config Λ d) (Config Λ d) ℂ} (hY : SupportedOn S' Y) :
    s8_condExp Λ S Y = Y := by
  have hYS : SupportedOn S Y := s8_supportedOn_mono hsub hY
  obtain ⟨Y_loc, hYloc⟩ := hYS
  have hcard : Fintype.card (Config (Λ \ S) d) = d ^ (Λ \ S).card := by simp [Config]
  have hd_ne0 : ((d ^ (Λ \ S).card : ℕ) : ℂ) ≠ 0 := by
    have : 0 < d := by omega
    exact_mod_cast (pow_pos this _).ne'
  ext p q
  dsimp only [s8_condExp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, of_apply, smul_eq_mul, one_apply]
  have hiff : ((s8_splitEquiv Λ S).symm p).2 = ((s8_splitEquiv Λ S).symm q).2 ↔
      ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x := by
    constructor
    · intro heq x hx
      have h := congrFun heq ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      simpa [s8_splitEquiv] using h
    · intro hall; funext z
      exact hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ (Finset.mem_sdiff.mp z.2).2
  rw [hYloc p q]
  by_cases hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one]
    have hconst : ∀ t : Config (Λ \ S) d,
        Y (s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm p).1, t))
          (s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm q).1, t)) =
        Y_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
              (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      intro t
      rw [hYloc]
      have hct : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm p).1, t) x =
          s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm q).1, t) x := by
        intro x hx; simp [s8_splitEquiv, hx]
      rw [if_pos hct]
      have hp1 : (fun y : {y // y ∈ S ∩ Λ} =>
          s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm p).1, t)
            ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
          (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
        funext y; simp [s8_splitEquiv, (Finset.mem_inter.mp y.2).1]
      have hq1 : (fun y : {y // y ∈ S ∩ Λ} =>
          s8_splitEquiv Λ S (((s8_splitEquiv Λ S).symm q).1, t)
            ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
          (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
        funext y; simp [s8_splitEquiv, (Finset.mem_inter.mp y.2).1]
      rw [hp1, hq1]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      inv_mul_cancel_left₀ hd_ne0]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero, mul_zero]

lemma s8_supportedOn_univ {D d : ℕ} (Λ : Finset (Site D))
    (Y : Matrix (Config Λ d) (Config Λ d) ℂ) : SupportedOn Λ Y := by
  let Y_loc : Matrix (Config (Λ ∩ Λ) d) (Config (Λ ∩ Λ) d) ℂ :=
    fun p q => Y (fun x => p ⟨x.1, Finset.mem_inter.mpr ⟨x.2, x.2⟩⟩)
                 (fun x => q ⟨x.1, Finset.mem_inter.mpr ⟨x.2, x.2⟩⟩)
  refine ⟨Y_loc, fun p q => ?_⟩
  have hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ Λ → p x = q x :=
    fun x hx => absurd x.2 hx
  rw [if_pos hc]

/-- Canonical linear telescoping shell operators centered at `z` up to radius `R_max`. -/
noncomputable def s8_canonShell {D d : ℕ} (Λ : Finset (Site D)) (R_max : ℕ)
    (z : Site D) (r : Fin (R_max + 1)) :
    Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
  if r.val = 0 then
    s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ 0)
  else
    s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) -
      s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val - 1)

lemma s8_canonShell_supportedOn {D d : ℕ} (Λ : Finset (Site D)) (R_max : ℕ)
    (z : Site D) (r : Fin (R_max + 1)) (Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    SupportedOn (Λ.filter fun x => siteDist x z ≤ r.val) (s8_canonShell Λ R_max z r Y) := by
  unfold s8_canonShell
  split_ifs with hr0
  · rw [hr0]; exact s8_condExp_supportedOn Λ _ Y
  · rw [LinearMap.sub_apply]
    refine s8_supportedOn_sub (s8_condExp_supportedOn Λ _ Y)
      (s8_supportedOn_mono (fun x hx => ?_) (s8_condExp_supportedOn Λ _ Y))
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Nat.sub_le _ _)⟩

lemma s8_canonShell_sum {D d : ℕ} (hd : 2 ≤ d) (Λ : Finset (Site D)) (R_max : ℕ)
    (z : Site D) (hR : ∀ x ∈ Λ, siteDist x z ≤ R_max)
    (Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    ∑ r : Fin (R_max + 1), s8_canonShell Λ R_max z r Y = Y := by
  have htele : ∀ m : ℕ, (hm : m ≤ R_max) →
      (∑ r ∈ (Finset.univ : Finset (Fin (R_max + 1))).filter (fun r => r.val ≤ m),
        s8_canonShell Λ R_max z r Y) =
      s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ m) Y := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hset : ((Finset.univ : Finset (Fin (R_max + 1))).filter fun r => r.val ≤ 0) =
          {⟨0, Nat.zero_lt_succ R_max⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Nat.le_zero]
      rw [hset, Finset.sum_singleton]
      unfold s8_canonShell; simp
    | succ m ih =>
      intro hm
      have hsplit : ((Finset.univ : Finset (Fin (R_max + 1))).filter fun r => r.val ≤ m + 1) =
          insert ⟨m + 1, Nat.lt_succ_of_le hm⟩
            ((Finset.univ : Finset (Fin (R_max + 1))).filter fun r => r.val ≤ m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (R_max + 1)) ∉
          ((Finset.univ : Finset (Fin (R_max + 1))).filter fun r => r.val ≤ m) := by
        simp
      rw [hsplit, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hm)]
      unfold s8_canonShell
      simp [Nat.succ_ne_zero]
  have hall_filt : ((Finset.univ : Finset (Fin (R_max + 1))).filter fun r => r.val ≤ R_max) =
      Finset.univ := by
    ext r; simp; omega
  rw [← hall_filt, htele R_max le_rfl]
  have hball_eq : (Λ.filter fun x => siteDist x z ≤ R_max) = Λ :=
    Finset.filter_eq_self.mpr hR
  rw [hball_eq]
  exact s8_condExp_eq_self hd Λ Λ Λ (fun _ h => h) (s8_supportedOn_univ Λ Y)

lemma s8_canonShell_opNorm_of_hasShellWeights {D d : ℕ} (hd : 2 ≤ d)
    (Λ : Finset (Site D)) (R_max : ℕ) (z : Site D) {w₀ C lam : ℝ}
    (hlam : 0 < lam) (hC : 0 ≤ C) (hw₀ : 0 ≤ w₀)
    {Y : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hY : HasShellWeights (fun _ : Unit => z) (fun _ => w₀) C lam Y) :
    ∀ r : Fin (R_max + 1),
      opNorm (s8_canonShell Λ R_max z r Y) ≤
        (4 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * (r.val : ℝ))) := by
  obtain ⟨R', shell, hY_eq, hsupp, hnorm⟩ := hY
  rw [Fintype.sum_unique] at hY_eq
  have hexp_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_sub_pos : 0 < 1 - Real.exp (-lam) := sub_pos.mpr hexp_lt1
  have hgeom_tail : ∀ m : ℕ,
      (∑ k ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
        Real.exp (-(lam * (k.val : ℝ)))) ≤
      Real.exp (-(lam * (m : ℝ))) / (1 - Real.exp (-lam)) := by
    intro m
    let q := Real.exp (-lam)
    have hq_nn : 0 ≤ q := (Real.exp_pos _).le
    have hq_lt1 : q < 1 := hexp_lt1
    have hterm_eq : ∀ k : Fin (R' + 1), m ≤ k.val →
        Real.exp (-(lam * (k.val : ℝ))) =
          Real.exp (-(lam * (m : ℝ))) * q ^ (k.val - m) := fun k hmk => by
      dsimp only [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hk_cast : ((k.val - m : ℕ) : ℝ) = (k.val : ℝ) - (m : ℝ) := Nat.cast_sub hmk
      rw [hk_cast]; ring
    calc (∑ k ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
            Real.exp (-(lam * (k.val : ℝ))))
        = ∑ k ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
            Real.exp (-(lam * (m : ℝ))) * q ^ (k.val - m) :=
          Finset.sum_congr rfl fun k hk => hterm_eq k (Finset.mem_filter.mp hk).2
      _ = Real.exp (-(lam * (m : ℝ))) *
            ∑ k ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
              q ^ (k.val - m) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-(lam * (m : ℝ))) * ∑ n ∈ Finset.range (R' + 1), q ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
              ∀ k₂ ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => m ≤ k.val),
              k₁.val - m = k₂.val - m → k₁ = k₂ := by
            intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            exact Fin.ext (by omega)
          have himg : (((Finset.univ : Finset (Fin (R' + 1))).filter fun k => m ≤ k.val).image
              (fun k => k.val - m)) ⊆ Finset.range (R' + 1) := by
            intro n hn
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
            have := k.isLt
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hq_nn _
      _ ≤ Real.exp (-(lam * (m : ℝ))) * (1 / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hsum_rg : (1 - q) * ∑ n ∈ Finset.range (R' + 1), q ^ n = 1 - q ^ (R' + 1) := by
            have := geom_sum_mul_neg q (R' + 1)
            linarith
          rw [le_div_iff₀' h1_sub_pos, hsum_rg]
          linarith [pow_nonneg hq_nn (R' + 1)]
      _ = Real.exp (-(lam * (m : ℝ))) / (1 - Real.exp (-lam)) := by dsimp only [q]; ring
  have htail_diff : ∀ m : ℕ,
      opNorm (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ m) Y) ≤
        (2 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * ((m + 1 : ℕ) : ℝ))) := by
    intro m
    let Sm := Λ.filter fun x => siteDist x z ≤ m
    let F_le := (Finset.univ : Finset (Fin (R' + 1))).filter fun k => k.val ≤ m
    let F_gt := (Finset.univ : Finset (Fin (R' + 1))).filter fun k => m + 1 ≤ k.val
    have hpart : (∑ k : Fin (R' + 1), shell () k) =
        (∑ k ∈ F_le, shell () k) + (∑ k ∈ F_gt, shell () k) := by
      have hdisj : Disjoint F_le F_gt := Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : F_le ∪ F_gt = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          F_le, F_gt]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have hfix : s8_condExp Λ Sm (∑ k ∈ F_le, shell () k) = ∑ k ∈ F_le, shell () k := by
      refine s8_condExp_eq_self hd Λ Sm Sm (fun _ h => h)
        (s8_supportedOn_finset_sum F_le _ fun k hk => ?_)
      refine s8_supportedOn_mono (fun x hx => ?_) (hsupp () k)
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Finset.mem_filter.mp hk).2⟩
    have hdiff_eq : Y - s8_condExp Λ Sm Y =
        (∑ k ∈ F_gt, shell () k) - s8_condExp Λ Sm (∑ k ∈ F_gt, shell () k) := by
      rw [hY_eq, hpart, map_add, hfix]
      abel
    rw [hdiff_eq]
    calc opNorm ((∑ k ∈ F_gt, shell () k) - s8_condExp Λ Sm (∑ k ∈ F_gt, shell () k))
        ≤ opNorm (∑ k ∈ F_gt, shell () k) +
          opNorm (s8_condExp Λ Sm (∑ k ∈ F_gt, shell () k)) := s8_opNorm_sub _ _
      _ ≤ 2 * opNorm (∑ k ∈ F_gt, shell () k) := by
          linarith [s8_condExp_opNorm_le hd Λ Sm (∑ k ∈ F_gt, shell () k)]
      _ ≤ 2 * ∑ k ∈ F_gt, opNorm (shell () k) :=
          mul_le_mul_of_nonneg_left (s8_opNorm_finset_sum _ _) zero_le_two
      _ ≤ 2 * ∑ k ∈ F_gt, C * w₀ * Real.exp (-(lam * (k.val : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hnorm () k) zero_le_two
      _ = 2 * C * w₀ * ∑ k ∈ F_gt, Real.exp (-(lam * (k.val : ℝ))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * C * w₀ * (Real.exp (-(lam * ((m + 1 : ℕ) : ℝ))) / (1 - Real.exp (-lam))) :=
          mul_le_mul_of_nonneg_left (hgeom_tail (m + 1)) (by positivity)
      _ = (2 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * ((m + 1 : ℕ) : ℝ))) := by ring
  intro r
  unfold s8_canonShell
  by_cases hr0 : r.val = 0
  · rw [if_pos hr0, hr0]
    calc opNorm (s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ 0) Y)
        ≤ opNorm Y := s8_condExp_opNorm_le hd Λ _ Y
      _ ≤ ∑ k : Fin (R' + 1), opNorm (shell () k) := by
          rw [hY_eq]; exact s8_opNorm_finset_sum _ _
      _ ≤ ∑ k : Fin (R' + 1), C * w₀ * Real.exp (-(lam * (k.val : ℝ))) :=
          Finset.sum_le_sum fun k _ => hnorm () k
      _ = C * w₀ * ∑ k ∈ (Finset.univ : Finset (Fin (R' + 1))).filter (fun k => 0 ≤ k.val),
            Real.exp (-(lam * (k.val : ℝ))) := by
          have : ((Finset.univ : Finset (Fin (R' + 1))).filter fun k => 0 ≤ k.val) = Finset.univ := by
            ext k; simp
          rw [this, ← Finset.mul_sum]
      _ ≤ C * w₀ * (Real.exp (-(lam * ((0 : ℕ) : ℝ))) / (1 - Real.exp (-lam))) :=
          mul_le_mul_of_nonneg_left (hgeom_tail 0) (mul_nonneg hC hw₀)
      _ ≤ (4 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * ((0 : ℕ) : ℝ))) := by
          have hrew : C * w₀ * (Real.exp (-(lam * ((0 : ℕ) : ℝ))) / (1 - Real.exp (-lam))) =
              (1 / (1 - Real.exp (-lam))) * (w₀ * C * Real.exp (-(lam * ((0 : ℕ) : ℝ)))) := by ring
          have hrew4 : (4 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * ((0 : ℕ) : ℝ))) =
              (4 / (1 - Real.exp (-lam))) * (w₀ * C * Real.exp (-(lam * ((0 : ℕ) : ℝ)))) := by ring
          rw [hrew, hrew4]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) h1_sub_pos.le) (by positivity)
  · rw [if_neg hr0, LinearMap.sub_apply]
    have hsplit : s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) Y -
        s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val - 1) Y =
        (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val - 1) Y) -
        (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) Y) := by abel
    rw [hsplit]
    have hm1 : (r.val - 1) + 1 = r.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)
    have hbd1 := htail_diff (r.val - 1)
    rw [hm1] at hbd1
    have hbd2 := htail_diff r.val
    have hexp_le : Real.exp (-(lam * ((r.val + 1 : ℕ) : ℝ))) ≤ Real.exp (-(lam * (r.val : ℝ))) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hbd2' : opNorm (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) Y) ≤
        (2 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * (r.val : ℝ))) :=
      hbd2.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    calc opNorm ((Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val - 1) Y) -
            (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) Y))
        ≤ opNorm (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val - 1) Y) +
          opNorm (Y - s8_condExp Λ (Λ.filter fun x => siteDist x z ≤ r.val) Y) :=
          s8_opNorm_sub _ _
      _ ≤ (2 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * (r.val : ℝ))) +
          (2 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * (r.val : ℝ))) :=
          add_le_add hbd1 hbd2'
      _ = (4 / (1 - Real.exp (-lam))) * w₀ * C * Real.exp (-(lam * (r.val : ℝ))) := by ring


end TheoremD3

end ThermalTriviality
