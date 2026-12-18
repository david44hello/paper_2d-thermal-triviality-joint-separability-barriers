-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenTraces
public import ThermalTriviality.Proofs.HiddenProduct
public import ThermalTriviality.Proofs.HiddenNoise
public import ThermalTriviality.Proofs.HiddenBlock

/-!
# A common separable comparison and a separating joint test
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

open Filter

section
variable {m : ℕ}

lemma p1_sep_add {X Y : p1_M m} (hx : X ∈ SepCone (Arm m) (Arm m))
    (hy : Y ∈ SepCone (Arm m) (Arm m)) : X + Y ∈ SepCone (Arm m) (Arm m) :=
  (AddSubmonoid.closure (productPSD (Arm m) (Arm m))).add_mem hx hy

lemma p1_sep_smul {X : p1_M m} (hx : X ∈ SepCone (Arm m) (Arm m))
    {r : ℝ} (hr : 0 ≤ r) : r • X ∈ SepCone (Arm m) (Arm m) := by
  change X ∈ AddSubmonoid.closure (productPSD (Arm m) (Arm m)) at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem A h =>
    obtain ⟨B, C, hb, hc, rfl⟩ := h
    exact AddSubmonoid.subset_closure (s := productPSD (Arm m) (Arm m))
      ⟨r • B, C, hb.smul hr, hc, (smul_kronecker r B C).symm⟩
  | zero =>
    rw [smul_zero]
    exact (AddSubmonoid.closure (productPSD (Arm m) (Arm m))).zero_mem
  | add _ _ _ _ hx hy => rw [smul_add]; exact p1_sep_add hx hy

lemma p1_G₀_sep (m : ℕ) : p1_G₀ m ∈ SepCone (Arm m) (Arm m) := by
  have h (i j : Fin 2) : p1_P m i j ∈ SepCone (Arm m) (Arm m) := by
    apply AddSubmonoid.subset_closure
    refine ⟨_, _, posSemidef_self_mul_conjTranspose (p1_E m i),
      posSemidef_self_mul_conjTranspose (p1_E m j), ?_⟩
    rw [mul_kronecker_mul, ← conjTranspose_kronecker]
    rfl
  exact p1_sep_add (p1_sep_add (p1_sep_add (h 0 0) (h 0 1)) (h 1 0))
    (p1_sep_smul (h 1 1) (p1_e_pos m).le)

def p1_a (m : ℕ) : ℝ := (99 / 100) / p1_Z m
def p1_mix (X Y : p1_M m) : p1_M m := p1_a m • X + (1 / 100 : ℝ) • Y

lemma p1_a_pos (m : ℕ) : 0 < p1_a m := div_pos (by norm_num) (p1_Z_pos m)

lemma p1_mix_trace {X Y : p1_M m} (hx : X.trace = (p1_Z m : ℂ)) (hy : Y.trace = 1) :
    (p1_mix X Y).trace = 1 := by
  rw [p1_mix, trace_add, trace_smul, trace_smul, hx, hy, Complex.real_smul,
    Complex.real_smul, mul_one, ← Complex.ofReal_mul, p1_a,
    div_mul_cancel₀ _ (p1_Z_pos m).ne']
  norm_num

lemma p1_mix_lower {X Y : p1_M m} (hx : X.PosSemidef) {r : ℝ}
    (hy : ((1 / 100 : ℝ) • Y - r • (1 : p1_M m)).PosSemidef) :
    (p1_mix X Y - r • (1 : p1_M m)).PosSemidef := by
  rw [p1_mix, add_sub_assoc]
  exact (hx.smul (p1_a_pos m).le).add hy

lemma p1_pt_diag (t : p1_H m → ℂ) : partialTranspose₂ (diagonal t) = diagonal t := by
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose₂, diagonal_apply, Prod.mk.injEq, eq_comm (a := d)]
  split
  · rename_i h
    rw [h.2]
  · rfl

lemma p1_comparison (hm : 0 < m) {τ : p1_M m} (ht : τ ∈ SepState (Arm m) (Arm m)) :
    p1_mix (p1_G₀ m) τ ∈ SepState (Arm m) (Arm m) :=
  ⟨p1_sep_add (p1_sep_smul (p1_G₀_sep m) (p1_a_pos m).le)
    (p1_sep_smul ht.1 (by norm_num)), p1_mix_trace (p1_trG₀ hm) ht.2⟩

lemma p1_trace_err {X P : p1_M m} (hx : X.IsHermitian) (hp : P.PosSemidef) :
    -(P * X).trace.re ≤ traceNorm (psdSqrt P * X * psdSqrt P) := by
  rw [p1_sqrt hp]
  have h := isHermitian_mul_mul_conjTranspose (CFC.sqrt P) hx
  rw [(CFC.sqrt_nonneg P).posSemidef.isHermitian.eq] at h
  have he := p1_holder (Y := 1) h (PosSemidef.one.add PosSemidef.one)
    (by rw [sub_self]; exact PosSemidef.zero)
  rw [Matrix.mul_one, trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hp.nonneg] at he
  exact he

variable (V : Matrix (p1_R m) (p1_R m) ℂ)

/-- The same diagonal comparison works for all positive product tests. -/
lemma p1_product_test (hm : 0 < m) (hV : HiddenMatrixBounds m V) {τ : p1_M m}
    (ht : τ.PosSemidef) (A B : Matrix (Arm m) (Arm m) ℂ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    traceNorm (psdSqrt (A ⊗ₖ B) * (p1_mix (p1_G V) τ - p1_mix (p1_G₀ m) τ) *
      psdSqrt (A ⊗ₖ B)) ≤ p1_s m / (1 - p1_s m) *
        ((A ⊗ₖ B) * p1_mix (p1_G V) τ).trace.re := by
  let P := A ⊗ₖ B
  let S := p1_mix (p1_G₀ m) τ
  let ρ := p1_mix (p1_G V) τ
  have hd : ρ - S = (p1_a m * p1_s m) • p1_C V := by
    unfold ρ S p1_mix p1_G
    rw [add_sub_add_right_eq_sub, smul_add, add_sub_cancel_left, smul_smul]
  have hs := (p1_s_pos m).le
  have hpos := (p1_a_pos m).le
  have hp := ha.kronecker hb
  have he : traceNorm (psdSqrt P * (ρ - S) * psdSqrt P) ≤ p1_s m * (P * S).trace.re := by
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, p1_trace_smul _ _ (mul_nonneg hpos hs)]
    refine (mul_le_mul_of_nonneg_left (p1_product V hV A B ha hb)
      (mul_nonneg hpos hs)).trans ?_
    unfold S p1_mix
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    rw [mul_comm (p1_a m), mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (p1_tr_prod_nonneg hp ht))) hs
  have hh : (ρ - S).IsHermitian := by
    rw [hd]
    exact (isHermitian_add_transpose_self (p1_T V)).smul (IsSelfAdjoint.all _)
  have h := p1_trace_err hh hp
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  have hs1 : p1_s m < 1 := by
    have he : p1_e m < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Nat.cast_pos.mpr hm))
    simpa [p1_s] using Real.sqrt_lt_sqrt (p1_e_pos m).le he
  change traceNorm (psdSqrt P * (ρ - S) * psdSqrt P) ≤ p1_s m / (1 - p1_s m) * (P * ρ).trace.re
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hs1)]
  linarith only [he, mul_le_mul_of_nonneg_left h hs]

/-- The noise is diagonal, and the two opposite-flag sectors have total probability at most one. -/
lemma p1_noise_bound (hm : 0 < m) {t : p1_H m → ℂ} (ht : IsState (diagonal t)) :
    (p1_W V * diagonal t).trace.re ≤ 1 / 1000 := by
  have h := p1_order_identity hm 1 le_rfl
  rw [one_smul] at h
  have hp := p1_tr_prod_nonneg h ht.1
  have h0 := p1_tr_prod_nonneg (posSemidef_self_mul_conjTranspose (p1_J m 0 0)) ht.1
  change 0 ≤ (p1_P m 0 0 * diagonal t).trace.re at h0
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_sub, ht.2,
    Complex.sub_re, Complex.sub_re, Complex.one_re] at hp
  rw [p1_W, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_smul,
    trace_smul, p1_trCD V hm, smul_zero, sub_zero, Complex.smul_re, smul_eq_mul]
  linarith only [hp, h0]

lemma p1_signal_bound (hm : 0 < m) (hV : HiddenMatrixBounds m V) :
    p1_a m * (p1_W V * p1_G V).trace.re ≤ -(99 / 100) * (2 / 1000) := by
  have hd := p1_D_pos m
  have hv : 1 / 200 * p1_D m ≤ (Vᴴ * V).trace.re := (le_div_iff₀ hd).mp hV.2.2.1
  have he : p1_e m < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Nat.cast_pos.mpr hm))
  have hz : p1_Z m ≤ 4 * p1_D m := mul_le_mul_of_nonneg_right (by linarith) hd.le
  rw [p1_trWG V hm, p1_a, div_mul_eq_mul_div, div_le_iff₀ (p1_Z_pos m)]
  linarith only [hz, hv]

lemma p1_separation (hm : 0 < m) (hV : HiddenMatrixBounds m V)
    {t : p1_H m → ℂ} (ht : IsState (diagonal t))
    (hρ : (p1_mix (p1_G V) (diagonal t)).IsHermitian) :
    (1 / 2000 : ℝ) ≤ sepDist (p1_mix (p1_G V) (diagonal t)) (p1_Q m) := by
  obtain ⟨hQ, hlo, hhi⟩ := p1_order V hm hV
  have hw := p1_block V hm hV
  have hw' : BlockPositive ((1 / 2 : ℝ) • p1_W V) := by
    refine ⟨hw.1.smul (IsSelfAdjoint.all _), ?_⟩
    intro σ hσ
    rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    exact mul_nonneg (by norm_num) (hw.2 σ hσ)
  refine le_trans ?_ (eq_2_4_lower_proof _ _ _ hρ hQ hw' hlo hhi)
  rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, trace_mul_comm,
    p1_mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add,
    trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]
  linarith only [p1_signal_bound V hm hV, p1_noise_bound V hm ht]

end

/-- A full-rank state with positive partial transpose passes all product tests with
one separable comparison, while the averaged tilt has distance at least 1/2000.
The input supplies the register matrix of the hidden-coherence construction. -/
theorem prop_B_1_proof (hB2 : HiddenMatrixLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ ρ S : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ,
        IsState ρ ∧ (ρ - ((Real.exp (-(c * m)) : ℝ) : ℂ) • 1).PosSemidef ∧
        (partialTranspose₂ ρ).PosSemidef ∧
        S ∈ SepState (Arm m) (Arm m) ∧
        (∀ P₁ P₂ : Matrix (Arm m) (Arm m) ℂ, P₁.PosSemidef → P₂.PosSemidef →
          traceNorm (psdSqrt (P₁ ⊗ₖ P₂) * (ρ - S) * psdSqrt (P₁ ⊗ₖ P₂)) ≤
            Real.sqrt (Real.exp (-(m : ℝ))) / (1 - Real.sqrt (Real.exp (-(m : ℝ)))) *
              ((P₁ ⊗ₖ P₂) * ρ).trace.re) ∧
        ((1 : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ) * ρ).trace = 1 ∧
        (flagTilt m * ρ).trace = 1 ∧
        (1 / 2000 : ℝ) ≤ sepDist ρ ((1 / 2 : ℂ) • (1 + flagTilt m)) := by
  obtain ⟨c, hc, hnoise⟩ := p1_noise
  refine ⟨c, hc, ?_⟩
  filter_upwards [hB2, eventually_gt_atTop 0] with m hmat hm
  obtain ⟨V, hV⟩ := hmat
  obtain ⟨t, hs, htilt, hmin⟩ := hnoise m hm
  have ht : IsState (diagonal t) := ⟨p1_sep_psd hs.1, hs.2⟩
  obtain ⟨hg, hpt⟩ := p1_positive V hm hV
  have hρ : IsState (p1_mix (p1_G V) (diagonal t)) :=
    ⟨(hg.smul (p1_a_pos m).le).add (ht.1.smul (by norm_num)), p1_mix_trace (p1_trG V hm) ht.2⟩
  refine ⟨p1_mix (p1_G V) (diagonal t), p1_mix (p1_G₀ m) (diagonal t),
    hρ, ?_, ?_, p1_comparison hm hs, p1_product_test V hm hV ht.1, ?_, ?_,
    p1_separation V hm hV ht hρ.1.isHermitian⟩
  · rw [Complex.coe_smul]
    exact p1_mix_lower hg hmin
  · change (p1_a m • partialTranspose₂ (p1_G V) +
      (1 / 100 : ℝ) • partialTranspose₂ (diagonal t)).PosSemidef
    rw [p1_pt_diag]
    exact (hpt.smul (p1_a_pos m).le).add (ht.1.smul (by norm_num))
  · rw [Matrix.one_mul]
    exact hρ.2
  · rw [p1_mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact p1_mix_trace (p1_tilt_G V hm) htilt

end
end ThermalTriviality
