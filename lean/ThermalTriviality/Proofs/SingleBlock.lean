-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The single-block barrier and two entrywise bounds

This file proves:

* every separable operator has single-block ratio `PR ≤ 1` (its partial transpose is positive
  semidefinite, and a positive semidefinite matrix has `|X x y|² ≤ X x x · X y y`);
* `PR` is unchanged by diagonal product congruences `ρ ↦ D ρ D†`;
* the single-block lower bound `d_ρ(Q) ≥ 2 (√PR_ρ - 1) x` for a diagonal weight `Q`, assuming the
  lower half of the duality formula: the witness is
  `W = a |s₁s₂'⟩⟨s₁s₂'| + b |s₁'s₂⟩⟨s₁'s₂| - √(ab) (e^{iφ} |s⟩⟨s'| + h.c.)`;
* an entrywise nonnegative contraction `V` has `⟨u ⊗ u| V |u ⊗ u⟩ ≥ ‖V‖₂² / d²` for the uniform
  vector `u` (every entry lies in `[0, 1]`);
* a uniform bound on product matrix elements bounds `Tr (V† V)` (every entry is a product matrix
  element of basis vectors).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section General

variable {n : Type*} [Fintype n]

omit [Fintype n] in
theorem h2_diag_im {X : Matrix n n ℂ} (hX : X.PosSemidef) (p : n) : (X p p).im = 0 :=
  (Complex.nonneg_iff.mp hX.diag_nonneg).2.symm

omit [Fintype n] in
theorem h2_diag_re {X : Matrix n n ℂ} (hX : X.PosSemidef) (p : n) : 0 ≤ (X p p).re :=
  (Complex.nonneg_iff.mp hX.diag_nonneg).1

omit [Fintype n] in
/-- The `2 × 2` minor inequality `|X p q|² ≤ X p p · X q q` of a positive semidefinite matrix. -/
theorem h2_norm_sq_le [DecidableEq n] {X : Matrix n n ℂ} (hX : X.PosSemidef) (p q : n) :
    ‖X p q‖ ^ 2 ≤ (X p p).re * (X q q).re := by
  have hdet := (hX.submatrix ![p, q]).det_nonneg
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hqp : X q p = star (X p q) := (hX.isHermitian.apply q p).symm
  have h := (Complex.le_def.mp hdet).1
  rw [hqp] at h
  have hn : (X p q * star (X p q)).re = ‖X p q‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [Complex.sub_re, hn, Complex.mul_re, h2_diag_im hX p, h2_diag_im hX q] at h
  simp at h
  linarith

/-- `Tr (V† V)` is the sum of the squared moduli of the entries. -/
theorem h2_trace_re (V : Matrix n n ℂ) : (Vᴴ * V).trace.re = ∑ p, ∑ q, ‖V p q‖ ^ 2 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  norm_cast

open scoped Matrix.Norms.L2Operator in
/-- Every entry of a matrix has modulus at most its operator norm. -/
theorem h2_entry_le {m : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ opNorm A := by
  unfold opNorm
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp

/-- A Hermitian complex matrix whose quadratic form has nonnegative real part is positive
semidefinite. -/
theorem h2_psd_of_re {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ y : n → ℂ, 0 ≤ (star y ⬝ᵥ (M *ᵥ y)).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun y => ?_
  refine Complex.nonneg_iff.mpr ⟨h y, ?_⟩
  have := hM.im_star_dotProduct_mulVec_self y
  simp only [RCLike.im_to_complex] at this
  exact this.symm

theorem h2_quad_single [DecidableEq n] (i j : n) (c : ℂ) (y : n → ℂ) :
    star y ⬝ᵥ (single i j c *ᵥ y) = star (y i) * c * y j := by
  rw [single_mulVec_eq, dotProduct_smul, dotProduct_single, Pi.star_apply, smul_eq_mul]
  ring

theorem h2_re_star_mul (w : ℂ) (r : ℝ) : (star w * (r : ℂ) * w).re = r * ‖w‖ ^ 2 := by
  have : star w * (r : ℂ) * w = ((r * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]; push_cast; rw [← Complex.mul_conj']; ring
  rw [this, Complex.ofReal_re]

theorem h2_quad_diag [DecidableEq n] (q : n → ℝ) (y : n → ℂ) :
    (star y ⬝ᵥ (diagonal (fun p => (q p : ℂ)) *ᵥ y)).re = ∑ p, q p * ‖y p‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, h2_re_star_mul]

theorem h2_sum_four [DecidableEq n] (f : n → ℝ) (hf : ∀ p, 0 ≤ f p) (u v s t : n) (huv : u ≠ v)
    (hus : u ≠ s) (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t) (hst : s ≠ t) :
    f u + f v + f s + f t ≤ ∑ p, f p := by
  have h := Finset.sum_le_univ_sum_of_nonneg (s := {u, v, s, t}) hf
  rw [Finset.sum_insert (by simp [huv, hus, hut]), Finset.sum_insert (by simp [hvs, hvt]),
    Finset.sum_pair hst] at h
  linarith

end General

section Scalar

theorem h2_amgm (P R m : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hm : m ^ 2 ≤ P * R) :
    2 * m ≤ P + R := by
  nlinarith [sq_nonneg (P - R), sq_nonneg (P + R - 2 * m)]

theorem h2_abs_re_le (z w : ℂ) : |(z * w).re| ≤ ‖z‖ * ‖w‖ := by
  simpa [norm_mul] using Complex.abs_re_le_norm (z * w)

theorem h2_abs_re_le' (w₁ z w₂ : ℂ) : |(star w₁ * z * w₂).re| ≤ ‖z‖ * (‖w₁‖ * ‖w₂‖) := by
  have := Complex.abs_re_le_norm (star w₁ * z * w₂)
  rw [norm_mul, norm_mul, norm_star] at this
  linarith [this]

/-- If `0 ≤ z` and `‖z‖ ≤ 1`, then `‖z‖² ≤ Re z`. -/
theorem h2_sq_le_re {z : ℂ} (hz : 0 ≤ z) (h1 : ‖z‖ ≤ 1) : ‖z‖ ^ 2 ≤ z.re := by
  rw [Complex.re_eq_norm.mpr hz]
  nlinarith [norm_nonneg z]

end Scalar

section Witness

/-- The witness `a |u⟩⟨u| + b |v⟩⟨v| + z |s⟩⟨t| + z̄ |t⟩⟨s|`. -/
noncomputable def h2_witness {n : Type*} [DecidableEq n] (u v s t : n) (a b : ℝ) (z : ℂ) :
    Matrix n n ℂ :=
  single u u (a : ℂ) + single v v (b : ℂ) + single s t z + single t s (star z)

variable {n : Type*} [Fintype n] [DecidableEq n] (u v s t : n) (a b : ℝ) (z : ℂ)

omit [Fintype n] in
theorem h2_witness_isHermitian : (h2_witness u v s t a b z).IsHermitian := by
  unfold h2_witness IsHermitian
  simp only [conjTranspose_add, conjTranspose_single, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  abel

theorem h2_witness_quad (y : n → ℂ) :
    (star y ⬝ᵥ (h2_witness u v s t a b z *ᵥ y)).re =
      a * ‖y u‖ ^ 2 + b * ‖y v‖ ^ 2 + (star (y s) * z * y t).re +
        (star (y t) * star z * y s).re := by
  simp only [h2_witness, add_mulVec, dotProduct_add, h2_quad_single, Complex.add_re,
    h2_re_star_mul]

theorem h2_trace_mul_witness (M : Matrix n n ℂ) :
    (M * h2_witness u v s t a b z).trace =
      M u u * a + M v v * b + M t s * z + M s t * star z := by
  simp only [h2_witness, Matrix.mul_add, trace_add, trace_mul_single,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

theorem h2_trace_witness_mul (M : Matrix n n ℂ) :
    (h2_witness u v s t a b z * M).trace =
      a * M u u + b * M v v + z * M t s + star z * M s t := by
  simp only [h2_witness, Matrix.add_mul, trace_add, trace_single_mul, smul_eq_mul]

/-- `W ≤ Q` for a diagonal `Q` that dominates the witness. -/
theorem h2_witness_sub_psd (q : n → ℝ) (hq : ∀ p, 0 ≤ q p) (huv : u ≠ v) (hus : u ≠ s)
    (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t) (hst : s ≠ t) (ha : a ≤ q u) (hb : b ≤ q v)
    (hz : ‖z‖ ^ 2 ≤ q s * q t) :
    (diagonal (fun p => (q p : ℂ)) - h2_witness u v s t a b z).PosSemidef := by
  have hQ : (diagonal (fun p => (q p : ℂ))).IsHermitian :=
    (PosSemidef.diagonal (fun p => show (0 : ℂ) ≤ (q p : ℂ) by exact_mod_cast hq p)).isHermitian
  refine h2_psd_of_re (hQ.sub (h2_witness_isHermitian u v s t a b z)) fun y => ?_
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, h2_quad_diag, h2_witness_quad]
  have hsum := h2_sum_four (fun p => q p * ‖y p‖ ^ 2)
    (fun p => mul_nonneg (hq p) (sq_nonneg _)) u v s t huv hus hut hvs hvt hst
  have h1 := (abs_le.mp (h2_abs_re_le' (y s) z (y t))).2
  have h2 := (abs_le.mp (h2_abs_re_le' (y t) (star z) (y s))).2
  rw [norm_star] at h2
  have hm := h2_amgm (q s * ‖y s‖ ^ 2) (q t * ‖y t‖ ^ 2) (‖z‖ * (‖y s‖ * ‖y t‖))
    (mul_nonneg (hq s) (sq_nonneg _)) (mul_nonneg (hq t) (sq_nonneg _)) (by
      have := mul_le_mul_of_nonneg_right hz (mul_nonneg (sq_nonneg ‖y s‖) (sq_nonneg ‖y t‖))
      nlinarith [this])
  have hu' : a * ‖y u‖ ^ 2 ≤ q u * ‖y u‖ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hv' : b * ‖y v‖ ^ 2 ≤ q v * ‖y v‖ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  nlinarith [hsum, h1, h2, hm, hu', hv']

/-- `-Q ≤ W` for a diagonal `Q` that dominates the off-diagonal part of the witness. -/
theorem h2_witness_add_psd (q : n → ℝ) (hq : ∀ p, 0 ≤ q p) (huv : u ≠ v) (hus : u ≠ s)
    (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t) (hst : s ≠ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ‖z‖ ^ 2 ≤ q s * q t) :
    (h2_witness u v s t a b z + diagonal (fun p => (q p : ℂ))).PosSemidef := by
  have hQ : (diagonal (fun p => (q p : ℂ))).IsHermitian :=
    (PosSemidef.diagonal (fun p => show (0 : ℂ) ≤ (q p : ℂ) by exact_mod_cast hq p)).isHermitian
  refine h2_psd_of_re ((h2_witness_isHermitian u v s t a b z).add hQ) fun y => ?_
  rw [add_mulVec, dotProduct_add, Complex.add_re, h2_quad_diag, h2_witness_quad]
  have hsum := h2_sum_four (fun p => q p * ‖y p‖ ^ 2)
    (fun p => mul_nonneg (hq p) (sq_nonneg _)) u v s t huv hus hut hvs hvt hst
  have h1 := (abs_le.mp (h2_abs_re_le' (y s) z (y t))).1
  have h2 := (abs_le.mp (h2_abs_re_le' (y t) (star z) (y s))).1
  rw [norm_star] at h2
  have hm := h2_amgm (q s * ‖y s‖ ^ 2) (q t * ‖y t‖ ^ 2) (‖z‖ * (‖y s‖ * ‖y t‖))
    (mul_nonneg (hq s) (sq_nonneg _)) (mul_nonneg (hq t) (sq_nonneg _)) (by
      have := mul_le_mul_of_nonneg_right hz (mul_nonneg (sq_nonneg ‖y s‖) (sq_nonneg ‖y t‖))
      nlinarith [this])
  have hu' : 0 ≤ a * ‖y u‖ ^ 2 := mul_nonneg ha (sq_nonneg _)
  have hv' : 0 ≤ b * ‖y v‖ ^ 2 := mul_nonneg hb (sq_nonneg _)
  have hu'' : 0 ≤ q u * ‖y u‖ ^ 2 := mul_nonneg (hq u) (sq_nonneg _)
  have hv'' : 0 ≤ q v * ‖y v‖ ^ 2 := mul_nonneg (hq v) (sq_nonneg _)
  nlinarith [hsum, h1, h2, hm, hu', hv']

end Witness

section B7

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- `(A ⊗ B)^{T₂} = A ⊗ Bᵀ`. -/
theorem h2_pt_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTranspose₂ (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext p q
  simp [partialTranspose₂, kroneckerMap_apply, transpose_apply]

/-- Separable operators have positive semidefinite partial transpose. -/
theorem h2_pt_posSemidef {σ : Matrix (ι × κ) (ι × κ) ℂ} (hσ : σ ∈ SepCone ι κ) :
    (partialTranspose₂ σ).PosSemidef := by
  change σ ∈ AddSubmonoid.closure (productPSD ι κ) at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    rw [h2_pt_kronecker]
    exact hA.kronecker hB.transpose
  | zero =>
    have : partialTranspose₂ (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := rfl
    rw [this]; exact PosSemidef.zero
  | add x y _ _ hx hy =>
    have : partialTranspose₂ (x + y) = partialTranspose₂ x + partialTranspose₂ y := rfl
    rw [this]; exact hx.add hy

theorem prop_9_12_i_proof (σ : Matrix (ι × κ) (ι × κ) ℂ) (hσ : σ ∈ SepCone ι κ) (s₁ s₁' : ι)
    (s₂ s₂' : κ) (h₁ : s₁ ≠ s₁') (h₂ : s₂ ≠ s₂') (hγ₁ : 0 < (σ (s₁, s₂') (s₁, s₂')).re)
    (hγ₂ : 0 < (σ (s₁', s₂) (s₁', s₂)).re) :
    PR σ s₁ s₁' s₂ s₂' ≤ 1 := by
  have h := h2_norm_sq_le (h2_pt_posSemidef hσ) (s₁, s₂') (s₁', s₂)
  simp only [partialTranspose₂] at h
  unfold PR
  rw [div_le_one (mul_pos hγ₁ hγ₂)]
  exact h

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem h2_conj_re {n : Type*} (d : n → ℂ) (X : Matrix n n ℂ) (p : n) :
    (d p * X p p * star (d p)).re = ‖d p‖ ^ 2 * (X p p).re := by
  rw [mul_comm (d p), mul_assoc, Complex.star_def, Complex.mul_conj']
  norm_cast
  rw [Complex.re_mul_ofReal]; ring

theorem prop_9_12_ii_proof (ρ : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) (y : κ → ℂ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (s₁ s₁' : ι) (s₂ s₂' : κ) :
    PR ((diagonal x ⊗ₖ diagonal y) * ρ * (diagonal x ⊗ₖ diagonal y)ᴴ) s₁ s₁' s₂ s₂' =
      PR ρ s₁ s₁' s₂ s₂' := by
  rw [diagonal_kronecker_diagonal, diagonal_conjTranspose]
  set d : ι × κ → ℂ := fun mn => x mn.1 * y mn.2 with hd
  have hentry : ∀ p q, (diagonal d * ρ * diagonal (star d)) p q = d p * ρ p q * star (d q) := by
    intro p q
    simp [mul_diagonal, diagonal_mul]
  unfold PR
  rw [hentry, hentry, hentry, h2_conj_re, h2_conj_re]
  simp only [norm_mul, norm_star, hd]
  have hK : 0 < ‖x s₁‖ ^ 2 * ‖y s₂‖ ^ 2 * ‖x s₁'‖ ^ 2 * ‖y s₂'‖ ^ 2 := by
    have := hx s₁; have := hx s₁'; have := hy s₂; have := hy s₂'
    positivity
  rw [← mul_div_mul_left (‖ρ (s₁, s₂) (s₁', s₂')‖ ^ 2) _ hK.ne']
  congr 1 <;> ring

omit [Fintype ι] [Fintype κ] in
/-- The pairing of the witness with a product `A ⊗ B` of positive semidefinite matrices is
nonnegative when `|z|² ≤ a b`. -/
theorem h2_product_nonneg {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (i k : ι) (j l : κ) (a b : ℝ) (z : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ‖z‖ ^ 2 ≤ a * b) :
    0 ≤ ((a : ℂ) * (A i i * B l l) + (b : ℂ) * (A k k * B j j) + z * (A k i * B l j) +
      star z * (A i k * B j l)).re := by
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  have e1 : (A i i * B l l).re = (A i i).re * (B l l).re := by
    simp [Complex.mul_re, h2_diag_im hA, h2_diag_im hB]
  have e2 : (A k k * B j j).re = (A k k).re * (B j j).re := by
    simp [Complex.mul_re, h2_diag_im hA, h2_diag_im hB]
  rw [e1, e2]
  have r1 := (abs_le.mp (h2_abs_re_le z (A k i * B l j))).1
  have r2 := (abs_le.mp (h2_abs_re_le (star z) (A i k * B j l))).1
  rw [norm_mul] at r1 r2
  rw [norm_star] at r2
  have hAki := h2_norm_sq_le hA k i
  have hAik := h2_norm_sq_le hA i k
  have hBlj := h2_norm_sq_le hB l j
  have hBjl := h2_norm_sq_le hB j l
  have hα := h2_diag_re hA i
  have hα' := h2_diag_re hA k
  have hβ := h2_diag_re hB j
  have hβ' := h2_diag_re hB l
  have hP : 0 ≤ a * ((A i i).re * (B l l).re) := by positivity
  have hR : 0 ≤ b * ((A k k).re * (B j j).re) := by positivity
  have hPR : a * ((A i i).re * (B l l).re) * (b * ((A k k).re * (B j j).re)) =
      (a * b) * (((A k k).re * (A i i).re) * ((B l l).re * (B j j).re)) := by ring
  have hPR' : a * ((A i i).re * (B l l).re) * (b * ((A k k).re * (B j j).re)) =
      (a * b) * (((A i i).re * (A k k).re) * ((B j j).re * (B l l).re)) := by ring
  have hm1 := h2_amgm _ _ (‖z‖ * (‖A k i‖ * ‖B l j‖)) hP hR (by
    rw [hPR]
    have := mul_le_mul hAki hBlj (sq_nonneg _) (mul_nonneg hα' hα)
    calc (‖z‖ * (‖A k i‖ * ‖B l j‖)) ^ 2 = ‖z‖ ^ 2 * (‖A k i‖ ^ 2 * ‖B l j‖ ^ 2) := by ring
      _ ≤ (a * b) * (((A k k).re * (A i i).re) * ((B l l).re * (B j j).re)) :=
        mul_le_mul hz this (by positivity) (mul_nonneg ha hb))
  have hm2 := h2_amgm _ _ (‖z‖ * (‖A i k‖ * ‖B j l‖)) hP hR (by
    rw [hPR']
    have := mul_le_mul hAik hBjl (sq_nonneg _) (mul_nonneg hα hα')
    calc (‖z‖ * (‖A i k‖ * ‖B j l‖)) ^ 2 = ‖z‖ ^ 2 * (‖A i k‖ ^ 2 * ‖B j l‖ ^ 2) := by ring
      _ ≤ (a * b) * (((A i i).re * (A k k).re) * ((B j j).re * (B l l).re)) :=
        mul_le_mul hz this (by positivity) (mul_nonneg ha hb))
  linarith

/-- The witness on the block `{s₁s₂', s₁'s₂}` with coherence `z` between `s₁s₂` and `s₁'s₂'` is
block-positive when `|z|² ≤ a b`. -/
theorem h2_witness_blockPositive (i k : ι) (j l : κ) (a b : ℝ) (z : ℂ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hz : ‖z‖ ^ 2 ≤ a * b) :
    BlockPositive (h2_witness (i, l) (k, j) (i, j) (k, l) a b z) := by
  refine ⟨h2_witness_isHermitian _ _ _ _ _ _ _, fun σ hσ => ?_⟩
  change σ ∈ AddSubmonoid.closure (productPSD ι κ) at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    rw [h2_trace_witness_mul]
    simp only [kroneckerMap_apply]
    exact h2_product_nonneg hA hB i k j l a b z ha hb hz
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, trace_add, Complex.add_re]
    exact add_nonneg hx hy

theorem prop_9_12_iii_of_dual
    (hdual : ∀ (ρ Q W : Matrix (ι × κ) (ι × κ) ℂ), ρ.IsHermitian → Q.PosDef → BlockPositive W →
       (Q - W).PosSemidef → (W + Q).PosSemidef → -(ρ * W).trace.re ≤ sepDist ρ Q)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) (s₁ s₁' : ι)
    (s₂ s₂' : κ) (h₁ : s₁ ≠ s₁') (h₂ : s₂ ≠ s₂') (hγ₁ : 0 < (ρ (s₁, s₂') (s₁, s₂')).re)
    (hγ₂ : 0 < (ρ (s₁', s₂) (s₁', s₂)).re) (q : ι × κ → ℝ) (hq : ∀ p, 0 < q p) (x : ℝ)
    (hx0 : 0 ≤ x) (hx₁ : x ≤ q (s₁, s₂') * (ρ (s₁, s₂') (s₁, s₂')).re)
    (hx₂ : x ≤ q (s₁', s₂) * (ρ (s₁', s₂) (s₁', s₂)).re)
    (hx₃ : x ≤ Real.sqrt (q (s₁, s₂) * q (s₁', s₂') * (ρ (s₁, s₂') (s₁, s₂')).re *
      (ρ (s₁', s₂) (s₁', s₂)).re)) :
    2 * (Real.sqrt (PR ρ s₁ s₁' s₂ s₂') - 1) * x ≤ sepDist ρ (diagonal fun p => (q p : ℂ)) := by
  have hρH := hρ.isHermitian
  have hts : ρ (s₁', s₂') (s₁, s₂) = star (ρ (s₁, s₂) (s₁', s₂')) :=
    (hρH.apply (s₁', s₂') (s₁, s₂)).symm
  unfold PR
  set γ₁ := (ρ (s₁, s₂') (s₁, s₂')).re with hγ₁def
  set γ₂ := (ρ (s₁', s₂) (s₁', s₂)).re with hγ₂def
  set c := ρ (s₁, s₂) (s₁', s₂') with hcdef
  have hγ : 0 < γ₁ * γ₂ := mul_pos hγ₁ hγ₂
  set g := Real.sqrt (γ₁ * γ₂) with hgdef
  have hg0 : 0 < g := Real.sqrt_pos.mpr hγ
  have hgsq : g ^ 2 = γ₁ * γ₂ := Real.sq_sqrt hγ.le
  set t := x / g with htdef
  have ht0 : 0 ≤ t := div_nonneg hx0 hg0.le
  set k := t / ‖c‖ with hkdef
  have hk0 : 0 ≤ k := div_nonneg ht0 (norm_nonneg c)
  set z : ℂ := -((k : ℝ) : ℂ) * c with hzdef
  have hzn : ‖z‖ = k * ‖c‖ := by rw [hzdef, norm_mul, norm_neg, Complex.norm_of_nonneg hk0]
  have hkc : k * ‖c‖ ≤ t := by
    rcases eq_or_ne ‖c‖ 0 with h | h
    · rw [h, mul_zero]; exact ht0
    · rw [hkdef, div_mul_cancel₀ _ h]
  have hzt : ‖z‖ ≤ t := hzn ▸ hkc
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have htab : t ^ 2 = (x / γ₁) * (x / γ₂) := by
    rw [htdef, div_pow, hgsq]; field_simp
  have hqq : 0 ≤ q (s₁, s₂) * q (s₁', s₂') := mul_nonneg (hq _).le (hq _).le
  have hqst : t ≤ Real.sqrt (q (s₁, s₂) * q (s₁', s₂')) := by
    rw [htdef, div_le_iff₀ hg0, hgdef, ← Real.sqrt_mul hqq]
    calc x ≤ _ := hx₃
      _ = _ := by ring_nf
  have hzq : ‖z‖ ^ 2 ≤ q (s₁, s₂) * q (s₁', s₂') := by
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (q (s₁, s₂) * q (s₁', s₂'))) ^ 2 :=
          pow_le_pow_left₀ hz0 (hzt.trans hqst) 2
      _ = _ := Real.sq_sqrt hqq
  have hzab : ‖z‖ ^ 2 ≤ (x / γ₁) * (x / γ₂) := by
    rw [← htab]; exact pow_le_pow_left₀ hz0 hzt 2
  have ha0 : 0 ≤ x / γ₁ := div_nonneg hx0 hγ₁.le
  have hb0 : 0 ≤ x / γ₂ := div_nonneg hx0 hγ₂.le
  have haq : x / γ₁ ≤ q (s₁, s₂') := by rw [div_le_iff₀ hγ₁]; exact hx₁
  have hbq : x / γ₂ ≤ q (s₁', s₂) := by rw [div_le_iff₀ hγ₂]; exact hx₂
  have huv : ((s₁, s₂') : ι × κ) ≠ (s₁', s₂) := by simp [h₁]
  have hus : ((s₁, s₂') : ι × κ) ≠ (s₁, s₂) := by simp [h₂.symm]
  have hut : ((s₁, s₂') : ι × κ) ≠ (s₁', s₂') := by simp [h₁]
  have hvs : ((s₁', s₂) : ι × κ) ≠ (s₁, s₂) := by simp [h₁.symm]
  have hvt : ((s₁', s₂) : ι × κ) ≠ (s₁', s₂') := by simp [h₂]
  have hst : ((s₁, s₂) : ι × κ) ≠ (s₁', s₂') := by simp [h₁]
  have key := hdual ρ (diagonal fun p => (q p : ℂ))
    (h2_witness (s₁, s₂') (s₁', s₂) (s₁, s₂) (s₁', s₂') (x / γ₁) (x / γ₂) z) hρH
    (PosDef.diagonal fun p => Complex.zero_lt_real.mpr (hq p))
    (h2_witness_blockPositive s₁ s₁' s₂ s₂' _ _ z ha0 hb0 hzab)
    (h2_witness_sub_psd _ _ _ _ _ _ z q (fun p => (hq p).le) huv hus hut hvs hvt hst haq hbq hzq)
    (h2_witness_add_psd _ _ _ _ _ _ z q (fun p => (hq p).le) huv hus hut hvs hvt hst ha0 hb0 hzq)
  refine le_trans ?_ key
  have e3 : star c * z = ((-(k * ‖c‖ ^ 2)) : ℝ) := by
    rw [hzdef, Complex.star_def]; push_cast; rw [← Complex.mul_conj']; ring
  have e4 : c * star z = ((-(k * ‖c‖ ^ 2)) : ℝ) := by
    rw [hzdef, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]; push_cast
    rw [← Complex.mul_conj']; ring
  have htr : (ρ * h2_witness (s₁, s₂') (s₁', s₂) (s₁, s₂) (s₁', s₂') (x / γ₁) (x / γ₂) z).trace.re
      = 2 * x - 2 * (k * ‖c‖ ^ 2) := by
    rw [h2_trace_mul_witness, hts]
    simp only [Complex.add_re, Complex.re_mul_ofReal]
    rw [e3, e4, Complex.ofReal_re, mul_div_cancel₀ x hγ₁.ne', mul_div_cancel₀ x hγ₂.ne']
    ring
  have hsq : Real.sqrt (‖c‖ ^ 2 / (γ₁ * γ₂)) = ‖c‖ / g := by
    rw [Real.sqrt_div' _ hγ.le, Real.sqrt_sq (norm_nonneg _)]
  have hkey : Real.sqrt (‖c‖ ^ 2 / (γ₁ * γ₂)) * x ≤ k * ‖c‖ ^ 2 := by
    rw [hsq]
    rcases eq_or_ne ‖c‖ 0 with h | h
    · rw [h]; simp
    · apply le_of_eq
      rw [hkdef, htdef]
      field_simp
  rw [htr]
  nlinarith [hkey]

end B7

section B10

/-- `⟨u ⊗ u| V |u ⊗ u⟩ = Σ V p q / d²` for the uniform vector `u`. -/
theorem h2_uniform_elem (d : ℕ) (hd : 0 < d) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (prodElem V (uniformVec d) (uniformVec d) (uniformVec d) (uniformVec d)).re =
      ∑ p, ∑ q, (V p q).re / (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : prodVec (uniformVec d) (uniformVec d) = fun _ => (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
    ext p
    simp only [prodVec, uniformVec]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hd'.le, one_div]
  simp only [prodElem, hw, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  field_simp

theorem prop_9_14_proof (d : ℕ) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV : ∀ p q, 0 ≤ V p q) (hnorm : opNorm V ≤ 1) :
    (Vᴴ * V).trace.re / (d : ℝ) ^ 2 ≤
      (prodElem V (uniformVec d) (uniformVec d) (uniformVec d) (uniformVec d)).re := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [prodElem, dotProduct]
  rw [h2_uniform_elem d hd, h2_trace_re, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun q _ => ?_
  have := h2_sq_le_re (hV p q) ((h2_entry_le V p q).trans hnorm)
  gcongr

end B10

section Hidden

theorem h2_prodVec_single {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    prodVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [prodVec, ha, hb]

theorem h2_prodElem_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix (ι × κ) (ι × κ) ℂ) (i k : ι) (j l : κ) :
    prodElem V (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      V (i, j) (k, l) := by
  simp [prodElem, h2_prodVec_single]

theorem h2_isUnitVec_single {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    IsUnitVec (Pi.single i (1 : ℂ)) := by
  simp [IsUnitVec, Pi.single_apply, apply_ite Complex.normSq]

theorem rem_B_3_i_proof (d : ℕ) (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hV : ∀ a b c e : Fin d → ℂ, IsUnitVec a → IsUnitVec b → IsUnitVec c → IsUnitVec e →
      ‖prodElem V a b c e‖ ≤ Real.sqrt ε / 1000) :
    (Vᴴ * V).trace.re / (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * ε / 10 ^ 6 := by
  have hentry : ∀ p q, ‖V p q‖ ^ 2 ≤ ε / 10 ^ 6 := by
    intro p q
    have h := hV _ _ _ _ (h2_isUnitVec_single p.1) (h2_isUnitVec_single p.2)
      (h2_isUnitVec_single q.1) (h2_isUnitVec_single q.2)
    rw [h2_prodElem_single] at h
    have h' : ‖V p q‖ ≤ Real.sqrt ε / 1000 := h
    calc ‖V p q‖ ^ 2 ≤ (Real.sqrt ε / 1000) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
      _ = ε / 10 ^ 6 := by rw [div_pow, Real.sq_sqrt hε]; norm_num
  have hsum : ∑ p, ∑ q, ‖V p q‖ ^ 2 ≤ ((d : ℝ) ^ 2) ^ 2 * (ε / 10 ^ 6) := by
    calc ∑ p, ∑ q, ‖V p q‖ ^ 2
        ≤ ∑ _p : Fin d × Fin d, ∑ _q : Fin d × Fin d, ε / 10 ^ 6 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hentry p q
      _ = ((d : ℝ) ^ 2) ^ 2 * (ε / 10 ^ 6) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  rw [h2_trace_re]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hd2]
    calc _ ≤ ((d : ℝ) ^ 2) ^ 2 * (ε / 10 ^ 6) := hsum
      _ = _ := by ring

end Hidden

end ThermalTriviality
