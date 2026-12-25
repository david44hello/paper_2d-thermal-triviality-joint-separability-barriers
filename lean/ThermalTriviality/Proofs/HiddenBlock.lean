-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenDefs

/-!
# Block positivity of the hidden-coherence witness

The product matrix element bound controls the coherence between the two equal-flag
sectors by the weight in the two opposite-flag sectors.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section Products

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem p1_block_factor {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A = CFC.sqrt A * (CFC.sqrt A)ᴴ := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]

-- Cycling the trace sums the quadratic forms of the columns of the two square roots.
private theorem p1_block_products (W : Matrix (ι × κ) (ι × κ) ℂ) (hW : W.IsHermitian)
    (h : ∀ (x : ι → ℂ) (y : κ → ℂ), 0 ≤ (prodElem W x y x y).re) :
    BlockPositive W := by
  refine ⟨hW, ?_⟩
  intro σ hσ
  change σ ∈ AddSubmonoid.closure (productPSD ι κ) at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hX
    rw [p1_block_factor hA, p1_block_factor hB, mul_kronecker_mul,
      ← conjTranspose_kronecker, trace_mul_cycle', trace, Complex.re_sum]
    apply Finset.sum_nonneg
    rintro ⟨i, j⟩ _
    exact h ((CFC.sqrt A).col i) ((CFC.sqrt B).col j)
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [mul_add, trace_add, Complex.add_re]
    exact add_nonneg hx hy

end Products

section Scaling

variable {ι : Type*} [Fintype ι]

private noncomputable def p1_block_length (x : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (x i))

private theorem p1_block_sq (x : ι → ℂ) :
    p1_block_length x ^ 2 = ∑ i, Complex.normSq (x i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem p1_block_unit [Nonempty ι] (x : ι → ℂ) :
    ∃ u, IsUnitVec u ∧ x = p1_block_length x • u := by
  classical
  by_cases h : p1_block_length x = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · simp [IsUnitVec, Pi.single_apply]
    · have hz : ∑ j, Complex.normSq (x j) = 0 := by rw [← p1_block_sq, h, zero_pow (by decide)]
      rw [h, zero_smul]
      funext j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hz j
          (Finset.mem_univ j))
  refine ⟨(p1_block_length x)⁻¹ • x, ?_, (smul_inv_smul₀ h x).symm⟩
  simp only [IsUnitVec, Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum, ← p1_block_sq]
  rw [← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h)]

omit [Fintype ι] in
private theorem p1_block_scale (r s : ℝ) (x y : ι → ℂ) :
    prodVec (r • x) (s • y) = (r * s) • prodVec x y := by
  funext p
  simp only [prodVec, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem p1_block_weight (x y : ι → ℂ) :
    (star (prodVec x y) ⬝ᵥ prodVec x y).re = p1_block_length x ^ 2 * p1_block_length y ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [Fintype.sum_prod_type, p1_block_sq, p1_block_sq, Finset.sum_mul]
  simp only [prodVec, map_mul, Finset.mul_sum]

end Scaling

variable {m : ℕ} (V : Matrix (p1_R m) (p1_R m) ℂ)

private theorem p1_block_elem (hV : HiddenMatrixBounds m V) (x y u v : Reg m → ℂ) :
    (prodElem V x y u v).re ≤
      (p1_block_length x * p1_block_length y) * (p1_block_length u * p1_block_length v) *
        (p1_s m / 1000) := by
  obtain ⟨a, ha, hx⟩ := p1_block_unit x
  obtain ⟨b, hb, hy⟩ := p1_block_unit y
  obtain ⟨c, hc, hu⟩ := p1_block_unit u
  obtain ⟨d, hd, hv⟩ := p1_block_unit v
  have h := (Complex.re_le_norm _).trans (hV.2.2.2 a b c d ha hb hc hd)
  conv_lhs => rw [hx, hy, hu, hv]
  rw [prodElem, p1_block_scale, p1_block_scale, star_smul, star_trivial, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (by unfold p1_block_length; positivity)

private theorem p1_block_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

private theorem p1_block_adjoint {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star x ⬝ᵥ (Aᴴ *ᵥ x)).re = (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [p1_block_left, conjTranspose_conjTranspose, star_dotProduct, Complex.star_def,
    Complex.conj_re]

private def p1_block_part (x : Arm m → ℂ) (i : Fin 2) : Reg m → ℂ :=
  fun r => x (fun _ => i, r)

private theorem p1_block_restrict (x y : Arm m → ℂ) (i j : Fin 2) :
    (p1_J m i j)ᴴ *ᵥ prodVec x y = prodVec (p1_block_part x i) (p1_block_part y j) := by
  funext ⟨r, s⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single ((fun _ => i, r), (fun _ => j, s))]
  · simp [conjTranspose_apply, p1_J, p1_E, prodVec, p1_block_part]
  · rintro ⟨a, b⟩ _ h
    by_cases ha : a = (fun _ => i, r)
    · have hb : b ≠ (fun _ => j, s) := fun hb => h (Prod.ext ha hb)
      simp [conjTranspose_apply, p1_J, p1_E, hb]
    · simp [conjTranspose_apply, p1_J, p1_E, ha]
  · simp

private theorem p1_block_diagonal (x y : Arm m → ℂ) (i j : Fin 2) :
    (prodElem (p1_P m i j) x y x y).re =
      p1_block_length (p1_block_part x i) ^ 2 * p1_block_length (p1_block_part y j) ^ 2 := by
  rw [prodElem, p1_P, ← mulVec_mulVec, p1_block_left, p1_block_restrict, p1_block_weight]

private theorem p1_block_coherence (x y : Arm m → ℂ) :
    (prodElem (p1_C V) x y x y).re =
      2 * (prodElem V (p1_block_part x 0) (p1_block_part y 0)
        (p1_block_part x 1) (p1_block_part y 1)).re := by
  rw [prodElem, p1_C, add_mulVec, dotProduct_add, Complex.add_re, p1_block_adjoint,
    p1_T, ← mulVec_mulVec, ← mulVec_mulVec, p1_block_left, p1_block_restrict, p1_block_restrict,
    two_mul, prodElem]

private theorem p1_block_amgm {a b c d z s : ℝ} (hs : 0 < s)
    (hz : z ≤ (a * b) * (c * d) * (s / 1000)) :
    0 ≤ 1 / 1000 * (a ^ 2 * d ^ 2 + c ^ 2 * b ^ 2) - s⁻¹ * (2 * z) := by
  rw [sub_nonneg, inv_mul_le_iff₀ hs]
  linarith only [hz, mul_nonneg hs.le (sq_nonneg (a * d - c * b))]

private theorem p1_block_rank_one (hV : HiddenMatrixBounds m V) (x y : Arm m → ℂ) :
    0 ≤ (prodElem (p1_W V) x y x y).re := by
  have hs : 0 < p1_s m := Real.sqrt_pos.2 (Real.exp_pos _)
  rw [prodElem, p1_W, sub_mulVec, dotProduct_sub, Complex.sub_re,
    smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    add_mulVec, dotProduct_add, Complex.add_re, ← prodElem, ← prodElem, ← prodElem,
    p1_block_diagonal, p1_block_diagonal, p1_block_coherence]
  exact p1_block_amgm hs (p1_block_elem V hV _ _ _ _)

/-- The hidden-coherence witness is nonnegative on the separable cone. -/
theorem p1_block (V : Matrix (p1_R m) (p1_R m) ℂ) (hm : 0 < m)
    (hV : HiddenMatrixBounds m V) : BlockPositive (p1_W V) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine p1_block_products _ ?_ (p1_block_rank_one V hV)
  have hP (i j : Fin 2) : (p1_P (n + 1) i j).IsHermitian :=
    isHermitian_mul_conjTranspose_self _
  have hC : (p1_C V).IsHermitian := isHermitian_add_transpose_self _
  exact (((hP 0 1).add (hP 1 0)).smul (IsSelfAdjoint.all _)).sub
    (hC.smul (IsSelfAdjoint.all _))

end ThermalTriviality
