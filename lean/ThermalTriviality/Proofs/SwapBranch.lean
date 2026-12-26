-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Matrix.Order

/-!
# The swap test and the dominated-branch example

This file proves two barrier statements.

* The swap test: every separable operator has nonnegative expectation of the swap operator `F`,
  the normalized antisymmetric projector `ω = (I - F)/(d² - d)` is a state with `Tr (F ω) = -1`,
  and therefore every separable state is at trace distance at least one from `ω`.
* The dominated-branch example: for `ψ = √(1 - a²)|00⟩ + a|11⟩` with `0 < a < 1/√2` and
  `ρ = (1 - δ)|ψ⟩⟨ψ| + δ I/4`, the state `ρ` is within trace distance `2a + 2δ` of `|00⟩⟨00|`,
  yet any separable state `σ` with `q σ ≤ ρ` has `q ≤ 3δ/(4a²)`.

Two general facts about the trace norm are proved on the way: for a Hermitian `X` and
`-1 ≤ Y ≤ 1`, `|re Tr (X Y)| ≤ ‖X‖₁`; and `‖P - N‖₁ ≤ Tr P + Tr N` for positive semidefinite
`P` and `N`. Both use `‖X‖₁ = Σ |λᵢ(X)|` for Hermitian `X`, obtained from the functional calculus.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma h4_trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp

lemma h4_traceNorm_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have h1 : ((traceNorm X : ℝ) : ℂ) = (cfc Real.sqrt (Xᴴ * X)).trace := by
    rw [h4_trace_cfc (isHermitian_conjTranspose_mul_self X)]
    simp [traceNorm]
  have h2 : cfc Real.sqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    have hsq : Xᴴ * X = cfc (fun x : ℝ => x ^ 2) X := by
      rw [cfc_pow_id X 2 hsa, hX.eq, sq]
    rw [hsq, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hsa]
    congr 1
    funext x
    simp [Real.sqrt_sq_eq_abs]
  rw [h2, h4_trace_cfc hX] at h1
  exact_mod_cast h1

lemma h4_spectral {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Function.comp_def]

lemma h4_trace_mul_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) (Y : Matrix n n ℂ) :
    (X * Y).trace = ∑ i, (hX.eigenvalues i : ℂ) *
      (star (hX.eigenvectorUnitary : Matrix n n ℂ) * Y *
        (hX.eigenvectorUnitary : Matrix n n ℂ)) i i := by
  conv_lhs => rw [h4_spectral hX]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  simp [trace, diagonal_mul]


omit [DecidableEq n] in
lemma h4_re_diag_conj_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (U : Matrix n n ℂ) (i : n) :
    0 ≤ ((star U * A * U) i i).re := by
  have h := (hA.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rw [← star_eq_conjTranspose] at h
  exact (Complex.le_def.mp h).1

lemma h4_trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  rw [h4_trace_mul_eq hA.isHermitian, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hA.eigenvalues_nonneg i) (h4_re_diag_conj_nonneg hB _ i)

/-- For Hermitian `X` and `-1 ≤ Y ≤ 1`, `|re Tr (X Y)| ≤ ‖X‖₁`. -/
lemma h4_abs_re_trace_mul_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY1 : (1 - Y).PosSemidef) (hY2 : (1 + Y).PosSemidef) :
    |(X * Y).trace.re| ≤ traceNorm X := by
  rw [h4_traceNorm_eq hX, h4_trace_mul_eq hX, Complex.re_sum]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hbound : ∀ i, |((star U * Y * U) i i).re| ≤ 1 := by
    intro i
    have h1 := h4_re_diag_conj_nonneg hY1 U i
    have h2 := h4_re_diag_conj_nonneg hY2 U i
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.sub_apply, Complex.sub_re] at h1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.add_apply, Complex.add_re] at h2
    simp only [one_apply_eq, Complex.one_re] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.re_ofReal_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hbound i)

/-- If `X = P - N` with `P, N ≥ 0`, then `‖X‖₁ ≤ Tr P + Tr N`. -/
lemma h4_traceNorm_sub_le {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    traceNorm (P - N) ≤ P.trace.re + N.trace.re := by
  have hX : (P - N).IsHermitian := hP.isHermitian.sub hN.isHermitian
  rw [h4_traceNorm_eq hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hD : star U * (P - N) * U = diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
    conv_lhs => rw [h4_spectral hX]
    rw [← hU]
    have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
    simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have htr : ∀ M : Matrix n n ℂ, ∑ i, ((star U * M * U) i i).re = M.trace.re := by
    intro M
    rw [← Complex.re_sum]
    change (star U * M * U).trace.re = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [← htr P, ← htr N, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (hX.eigenvalues i : ℝ) = ((star U * P * U) i i).re - ((star U * N * U) i i).re := by
    have := congrArg (fun M => (M i i).re) hD
    simp only [diagonal_apply_eq, Complex.ofReal_re] at this
    rw [← this, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re]
  rw [hi, abs_le]
  have h1 := h4_re_diag_conj_nonneg hP U i
  have h2 := h4_re_diag_conj_nonneg hN U i
  constructor <;> linarith

end General

lemma h4_sepCone_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {σ : Matrix (ι × κ) (ι × κ) ℂ} (hσ : σ ∈ SepCone ι κ) : σ.PosSemidef := by
  unfold SepCone at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    exact hA.kronecker hB
  | zero => exact PosSemidef.zero
  | add x y _ _ hx hy => exact hx.add hy

variable {d : ℕ}

lemma h4_swap_mul_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p r : Fin d × Fin d) :
    (swapOp d * M) p r = M (p.2, p.1) r := by
  rw [mul_apply, Finset.sum_eq_single (p.2, p.1)]
  · simp [swapOp]
  · intro q _ hq
    have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun h => hq (Prod.ext h.2.symm h.1.symm)
    simp [swapOp, this]
  · simp

lemma h4_swap_mul_swap : swapOp d * swapOp d = 1 := by
  ext p r
  rw [h4_swap_mul_apply, one_apply]
  by_cases h : p = r
  · subst h; simp [swapOp]
  · have : ¬ (p.2 = r.2 ∧ p.1 = r.1) := fun h' => h (Prod.ext h'.2 h'.1)
    simp [swapOp, this, h]

lemma h4_swap_conjTranspose : (swapOp d)ᴴ = swapOp d := by
  ext p q
  simp only [conjTranspose_apply, swapOp]
  by_cases h : p.1 = q.2 ∧ p.2 = q.1
  · have h' : q.1 = p.2 ∧ q.2 = p.1 := ⟨h.2.symm, h.1.symm⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), star_one]
  · have h' : ¬ (q.1 = p.2 ∧ q.2 = p.1) := fun h' => h ⟨h'.2.symm, h'.1.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      star_zero]

lemma h4_swap_trace : (swapOp d).trace = d := by
  have hc : ∀ i j : Fin d, (i = j ∧ j = i) ↔ i = j :=
    fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  simp only [trace, diag_apply, swapOp, Fintype.sum_prod_type, hc, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma h4_swap_trace_kron (A B : Matrix (Fin d) (Fin d) ℂ) :
    (swapOp d * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [trace, diag_apply, h4_swap_mul_apply]
  simp only [kroneckerMap_apply, Fintype.sum_prod_type, mul_apply]
  rw [Finset.sum_comm]

lemma h4_swap_sep_nonneg (σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hσ : σ ∈ SepCone (Fin d) (Fin d)) : 0 ≤ (swapOp d * σ).trace.re := by
  unfold SepCone at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    rw [h4_swap_trace_kron]
    exact h4_trace_mul_nonneg hA hB
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, trace_add, Complex.add_re]
    exact add_nonneg hx hy

lemma h4_half_nonneg : (0 : ℂ) ≤ 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (by norm_num)

lemma h4_one_sub_swap_psd : (1 - swapOp d).PosSemidef := by
  have h : (1 - swapOp d) = (1 / 2 : ℂ) • ((1 - swapOp d)ᴴ * (1 - swapOp d)) := by
    rw [conjTranspose_sub, conjTranspose_one, h4_swap_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, h4_swap_mul_swap]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul h4_half_nonneg

lemma h4_one_add_swap_psd : (1 + swapOp d).PosSemidef := by
  have h : (1 + swapOp d) = (1 / 2 : ℂ) • ((1 + swapOp d)ᴴ * (1 + swapOp d)) := by
    rw [conjTranspose_add, conjTranspose_one, h4_swap_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, h4_swap_mul_swap]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul h4_half_nonneg


/-- The swap test: separable operators have nonnegative swap expectation, `ω` is a state with
swap expectation `-1`, and every separable state is at trace distance at least one from `ω`. -/
theorem barrier_B3_swap_proof (d : ℕ) (hd : 2 ≤ d) :
    (∀ σ ∈ SepCone (Fin d) (Fin d), 0 ≤ (swapOp d * σ).trace.re) ∧
      IsState (antisymState d) ∧ (swapOp d * antisymState d).trace = -1 ∧
      ∀ σ ∈ SepState (Fin d) (Fin d), 1 ≤ traceNorm (antisymState d - σ) := by
  have hc : 0 < (d : ℝ) ^ 2 - d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have htr1 : (1 - swapOp d).trace = (((d : ℝ) ^ 2 - d : ℝ) : ℂ) := by
    rw [trace_sub, h4_swap_trace, trace_one]
    simp [Fintype.card_prod]
    ring
  have hFtr : (swapOp d * (1 - swapOp d)).trace = (-((d : ℝ) ^ 2 - d) : ℝ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, h4_swap_mul_swap, trace_sub, h4_swap_trace, trace_one]
    simp [Fintype.card_prod]
    ring
  have hstate : IsState (antisymState d) := by
    refine ⟨h4_one_sub_swap_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)), ?_⟩
    rw [antisymState, trace_smul, htr1, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  have hFω : (swapOp d * antisymState d).trace = -1 := by
    rw [antisymState, Matrix.mul_smul, trace_smul, hFtr, smul_eq_mul, ← Complex.ofReal_mul,
      mul_neg, inv_mul_cancel₀ hc.ne', Complex.ofReal_neg, Complex.ofReal_one]
  refine ⟨fun σ hσ => h4_swap_sep_nonneg σ hσ, hstate, hFω, fun σ hσ => ?_⟩
  have hσpsd := h4_sepCone_posSemidef hσ.1
  have hX : (antisymState d - σ).IsHermitian := hstate.1.isHermitian.sub hσpsd.isHermitian
  have hT1 := h4_abs_re_trace_mul_le hX h4_one_sub_swap_psd h4_one_add_swap_psd
  have hFσ := h4_swap_sep_nonneg σ hσ.1
  have heq : ((antisymState d - σ) * swapOp d).trace.re = -1 - (swapOp d * σ).trace.re := by
    rw [trace_mul_comm, Matrix.mul_sub, trace_sub, hFω, Complex.sub_re, Complex.neg_re,
      Complex.one_re]
  rw [heq] at hT1
  refine le_trans ?_ hT1
  rw [le_abs]
  right
  linarith

/-! ### The dominated-branch example -/

/-- `|v⟩⟨v|` is idempotent for a unit vector `v`. -/
lemma h4_proj_mul_self {n : Type*} [Fintype n] (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    proj v * proj v = proj v := by
  ext i j
  simp only [proj, mul_apply, vecMulVec_apply]
  have h : ∑ k, v i * star v k * (v k * star v j) = v i * star v j * ∑ k, star v k * v k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  have hv' : ∑ k, star v k * v k = 1 := by simpa [dotProduct] using hv
  rw [hv', mul_one]

/-- `I - |v⟩⟨v|` is positive semidefinite for a unit vector `v`. -/
lemma h4_one_sub_proj_psd {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ)
    (hv : star v ⬝ᵥ v = 1) : (1 - proj v).PosSemidef := by
  have hH : (proj v)ᴴ = proj v := (posSemidef_vecMulVec_self_star v).isHermitian
  have h : 1 - proj v = (1 - proj v)ᴴ * (1 - proj v) := by
    rw [conjTranspose_sub, conjTranspose_one, hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h4_proj_mul_self v hv]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- Entry facts of a positive semidefinite `2 × 2` matrix. -/
lemma h4_psd2_facts {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    0 ≤ (A 0 0).re ∧ (A 0 0).im = 0 ∧ 0 ≤ (A 1 1).re ∧ (A 1 1).im = 0 ∧
      (A 1 0).re = (A 0 1).re ∧ (A 1 0).im = -(A 0 1).im ∧
      (A 0 1).re ^ 2 + (A 0 1).im ^ 2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := Complex.le_def.mp (hA.diag_nonneg (i := 0))
  have h1 := Complex.le_def.mp (hA.diag_nonneg (i := 1))
  have hs : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
  have hdet := Complex.le_def.mp hA.det_nonneg
  rw [det_fin_two, hs] at hdet
  simp only [Complex.zero_re, Complex.zero_im] at h0 h1 hdet
  have hre : (A 1 0).re = (A 0 1).re := by rw [hs]; rfl
  have him : (A 1 0).im = -(A 0 1).im := by rw [hs]; rfl
  refine ⟨h0.1, h0.2.symm, h1.1, h1.2.symm, hre, him, ?_⟩
  have := hdet.1
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at this
  rw [← h0.2, ← h1.2] at this
  nlinarith

/-- The scalar inequality behind the bound for product operators. -/
lemma h4_real_ineq (a c x y zr zi u v wr wi : ℝ) (hc2 : c * c = 1 - a ^ 2) (ha : 0 ≤ a)
    (hac : a ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : zr ^ 2 + zi ^ 2 ≤ x * y) (hw : wr ^ 2 + wi ^ 2 ≤ u * v) :
    a ^ 2 * ((x + y) * (u + v)) ≤
      (x + y) * (u + v) -
        (c * c * (x * u) + 2 * (c * a) * (zr * wr - zi * wi) + a * a * (y * v)) := by
  set S := zr * wr - zi * wi
  have hS2 : S ^ 2 ≤ (x * y) * (u * v) := by
    have : S ^ 2 ≤ (zr ^ 2 + zi ^ 2) * (wr ^ 2 + wi ^ 2) := by
      nlinarith [sq_nonneg (zr * wi + zi * wr)]
    exact this.trans (mul_le_mul hz hw (by positivity) (by positivity))
  have hT : 0 ≤ x * v + y * u := by positivity
  have h2S : 2 * S ≤ x * v + y * u := by
    have : (2 * S) ^ 2 ≤ (x * v + y * u) ^ 2 := by nlinarith [sq_nonneg (x * v - y * u)]
    exact (abs_le_of_sq_le_sq this hT).trans' (le_abs_self _)
  have hc0 : 0 ≤ c := ha.trans hac
  have hca : 0 ≤ c - a := by linarith
  have hc2a : 0 ≤ c * c - a * a := by nlinarith
  have hsub : (1 - a ^ 2) * ((x + y) * (u + v)) = c * c * ((x + y) * (u + v)) := by rw [hc2]
  have h1 := mul_nonneg (mul_nonneg hc0 hca) hT
  have h2 := mul_nonneg (mul_nonneg hc0 ha) (sub_nonneg.mpr h2S)
  have h3 := mul_nonneg hc2a (mul_nonneg hy hv)
  linarith

/-- Separable operators have weight at least `a² Tr σ` off `ψ`:
`Tr ((I - |ψ⟩⟨ψ|) σ) ≥ a² Tr σ`. -/
lemma h4_sep_offpsi (a : ℝ) (ha : 0 ≤ a) (hac : a ≤ Real.sqrt (1 - a ^ 2))
    (ha2 : a ^ 2 ≤ 1) (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hσ : σ ∈ SepCone (Fin 2) (Fin 2)) :
    a ^ 2 * σ.trace.re ≤ ((1 - proj (branchPsi a)) * σ).trace.re := by
  unfold SepCone at hσ
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    obtain ⟨hx0, hxi, hy0, hyi, hzr, hzi, hz⟩ := h4_psd2_facts hA
    obtain ⟨hu0, hui, hv0, hvi, hwr, hwi, hw⟩ := h4_psd2_facts hB
    have hc2 : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2) = 1 - a ^ 2 :=
      Real.mul_self_sqrt (by linarith)
    have key := h4_real_ineq a (Real.sqrt (1 - a ^ 2)) (A 0 0).re (A 1 1).re (A 0 1).re
      (A 0 1).im (B 0 0).re (B 1 1).re (B 0 1).re (B 0 1).im hc2 ha hac hx0 hy0 hu0 hv0 hz hw
    simp [trace, proj, mul_apply, vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      branchPsi, ket2, kroneckerMap_apply, Pi.single_apply, Matrix.sub_mul]
    simp only [hxi, hyi, hui, hvi, hzr, hzi, hwr, hwi]
    nlinarith [key]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, trace_add, trace_add, Complex.add_re, Complex.add_re]
    linarith

lemma h4_branchPsi_norm (a : ℝ) (ha2 : a ^ 2 ≤ 1) : star (branchPsi a) ⬝ᵥ branchPsi a = 1 := by
  have hc2 : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2) = 1 - a ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, branchPsi, ket2, Pi.single_apply]
  have : ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℝ) =
      ((1 - a ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hc2]
  push_cast at this
  linear_combination this

/-- `Tr ((I - |ψ⟩⟨ψ|) ρ) = 3δ/4`. -/
lemma h4_offpsi_rho (a δ : ℝ) (ha2 : a ^ 2 ≤ 1) :
    ((1 - proj (branchPsi a)) * branchRho a δ).trace = ((3 * δ / 4 : ℝ) : ℂ) := by
  have hv := h4_branchPsi_norm a ha2
  have hP := h4_proj_mul_self (branchPsi a) hv
  have htrP : (proj (branchPsi a)).trace = 1 := by
    rw [proj, trace_vecMulVec, dotProduct_comm, hv]
  rw [branchRho, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.one_mul, hP, sub_self, smul_zero, zero_add, Matrix.mul_one, trace_smul, trace_sub,
    htrP, trace_one]
  simp [Fintype.card_prod]
  ring

/-- The positive part of `ρ - |00⟩⟨00|` used in the trace-norm bound. -/
lemma h4_branch_pos_psd (a δ s t : ℝ) (hk : 0 ≤ (1 - δ) * (a / 2)) (hδ : 0 ≤ δ) :
    ((((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((s : ℂ) • ket2 0 0 + (t : ℂ) • ket2 1 1) +
        ((δ / 4 : ℝ) : ℂ) • (proj (ket2 0 1) + proj (ket2 1 0) + proj (ket2 1 1))).PosSemidef := by
  refine ((posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr hk)).add
    ((((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).add
      (posSemidef_vecMulVec_self_star _)).smul (Complex.zero_le_real.mpr (by linarith)))

/-- The negative part of `ρ - |00⟩⟨00|` used in the trace-norm bound. -/
lemma h4_branch_neg_psd (a δ s t : ℝ) (hk : 0 ≤ (1 - δ) * (a / 2)) (hδ : 0 ≤ δ) :
    ((((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((t : ℂ) • ket2 0 0 - (s : ℂ) • ket2 1 1) +
        ((3 * δ / 4 : ℝ) : ℂ) • proj (ket2 0 0)).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr hk)).add
    ((posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by linarith)))

/-- `ρ - |00⟩⟨00|` as a difference of the two positive parts, with `s = √(1 - a)`,
`t = √(1 + a)`. -/
lemma h4_branch_decomp (a δ s t : ℝ) (hc : Real.sqrt (1 - a ^ 2) = s * t) (hs : s * s = 1 - a)
    (ht : t * t = 1 + a) :
    branchRho a δ - proj (ket2 0 0) =
      (((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((s : ℂ) • ket2 0 0 + (t : ℂ) • ket2 1 1) +
        ((δ / 4 : ℝ) : ℂ) • (proj (ket2 0 1) + proj (ket2 1 0) + proj (ket2 1 1)) -
      ((((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((t : ℂ) • ket2 0 0 - (s : ℂ) • ket2 1 1) +
        ((3 * δ / 4 : ℝ) : ℂ) • proj (ket2 0 0)) := by
  have hsC : (s : ℂ) * s = 1 - a := by exact_mod_cast hs
  have htC : (t : ℂ) * t = 1 + a := by exact_mod_cast ht
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [branchRho, branchPsi, proj, ket2, vecMulVec_apply, hc, one_apply] <;>
    first
    | ring1
    | linear_combination ((1 - (δ : ℂ)) * ((t : ℂ) * t) - (1 - (δ : ℂ)) * ((a : ℂ) / 2)) * hsC +
        ((1 - (δ : ℂ)) * (1 - (a : ℂ)) + (1 - (δ : ℂ)) * ((a : ℂ) / 2)) * htC
    | linear_combination ((1 - (δ : ℂ)) * ((a : ℂ) / 2)) * hsC -
        ((1 - (δ : ℂ)) * ((a : ℂ) / 2)) * htC

/-- The traces of the two positive parts add up to `2 (1 - δ) a + 3δ/2`. -/
lemma h4_branch_trace (a δ s t : ℝ) (hs : s * s = 1 - a) (ht : t * t = 1 + a) :
    ((((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((s : ℂ) • ket2 0 0 + (t : ℂ) • ket2 1 1) +
        ((δ / 4 : ℝ) : ℂ) • (proj (ket2 0 1) + proj (ket2 1 0) + proj (ket2 1 1))).trace.re +
      ((((1 - δ) * (a / 2) : ℝ) : ℂ) • proj ((t : ℂ) • ket2 0 0 - (s : ℂ) • ket2 1 1) +
        ((3 * δ / 4 : ℝ) : ℂ) • proj (ket2 0 0)).trace.re = 2 * (1 - δ) * a + 3 * δ / 2 := by
  simp [trace, Fintype.sum_prod_type, Fin.sum_univ_two, proj, ket2, vecMulVec_apply]
  linear_combination ((1 - δ) * a) * hs + ((1 - δ) * a) * ht

/-- The dominated-branch example: `ρ` is close to `|00⟩⟨00|` in trace norm, yet any separable
state `σ` with `q σ ≤ ρ` has `q ≤ 3δ/(4a²)`. -/
theorem prop_9_13_c_proof (a δ : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / Real.sqrt 2) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    traceNorm (branchRho a δ - proj (ket2 0 0)) ≤ 2 * a + 2 * δ ∧
      ∀ σ ∈ SepState (Fin 2) (Fin 2), ∀ q : ℝ, (branchRho a δ - (q : ℂ) • σ).PosSemidef →
        q ≤ 3 * δ / (4 * a ^ 2) := by
  have ha2 : a ^ 2 < 1 / 2 := by
    have := pow_lt_pow_left₀ ha1 ha0.le (two_ne_zero : (2 : ℕ) ≠ 0)
    rwa [div_pow, Real.sq_sqrt (by norm_num), one_pow] at this
  have ha2' : a ^ 2 ≤ 1 := by linarith
  have hac : a ≤ Real.sqrt (1 - a ^ 2) := (Real.le_sqrt ha0.le (by linarith)).mpr (by linarith)
  have ha1' : a < 1 := by nlinarith
  constructor
  · have hs : Real.sqrt (1 - a) * Real.sqrt (1 - a) = 1 - a := Real.mul_self_sqrt (by linarith)
    have ht : Real.sqrt (1 + a) * Real.sqrt (1 + a) = 1 + a := Real.mul_self_sqrt (by linarith)
    have hc : Real.sqrt (1 - a ^ 2) = Real.sqrt (1 - a) * Real.sqrt (1 + a) := by
      rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring, Real.sqrt_mul (by linarith)]
    have hk : 0 ≤ (1 - δ) * (a / 2) := mul_nonneg (by linarith) (by linarith)
    rw [h4_branch_decomp a δ _ _ hc hs ht]
    refine (h4_traceNorm_sub_le (h4_branch_pos_psd a δ _ _ hk hδ0)
      (h4_branch_neg_psd a δ _ _ hk hδ0)).trans ?_
    rw [h4_branch_trace a δ _ _ hs ht]
    nlinarith
  · intro σ hσ q hq
    have hPi := h4_one_sub_proj_psd (branchPsi a) (h4_branchPsi_norm a ha2')
    have h0 := h4_trace_mul_nonneg hPi hq
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, h4_offpsi_rho a δ ha2',
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h0
    have hoff := h4_sep_offpsi a ha0.le hac ha2' σ hσ.1
    rw [hσ.2, Complex.one_re, mul_one] at hoff
    have hapos : 0 < 4 * a ^ 2 := by positivity
    rw [le_div_iff₀ hapos]
    rcases le_or_gt q 0 with hq0 | hq0
    · nlinarith
    · nlinarith

end ThermalTriviality
