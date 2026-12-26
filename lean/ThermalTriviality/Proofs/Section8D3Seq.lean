-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8D3Gauss

/-!
# Section 8.5 Sequential Multi-Reading & Multi-Arm Gaussian Kraus Calculus

Extends the single-reading Gaussian Kraus calculus in `Section8D3Gauss` to:
1. `d3_seqKraus`: sequential product `K_0(y_0) ⋯ K_{m-1}(y_{m-1})` of `m` Gaussian Kraus operators.
2. `d3_seqKraus_complete`: `∫_{ℝ^m} K_seq(y) K_seq(y)ᴴ dy = 1`.
3. `d3_seqKraus_moment_bound`: exponential moment bound for reading `r : Fin m` using completeness
   on `j > r`, Gaussian MGF at `r`, and dephasing + Grönwall conjugation on `j < r`.
4. `d3_armSeqKraus_complete`, `d3_armSeqKraus_moment_bound`, and
   `d3_gauss_instrument_traceNorm_int_le` on the `p`-arm enlarged lattice `geom.Uplus`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section D3Seq

open scoped Matrix.Norms.L2Operator

/-! ### Helper: pulling `(A * ·).trace.re` and `(· * A).trace.re` out of `s8_matIntegral` -/

lemma d3_integral_trace_re_mul_left {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (μ : Measure α) (A : Matrix n n ℂ)
    (f : α → Matrix n n ℂ) (hf : ∀ u v, Integrable (fun a => f a u v) μ) :
    Integrable (fun a => (A * f a).trace.re) μ ∧
    (∫ a, (A * f a).trace.re ∂μ) = (A * s8_matIntegral μ f).trace.re := by
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun M => A * M
      map_add' := fun X Y => Matrix.mul_add A X Y
      map_smul' := fun c X => Matrix.mul_smul A c X }
  have ⟨hint_L, hlin⟩ := s8_matIntegral_linear μ L f hf
  have hsum : (fun a => (A * f a).trace.re) = fun a => ∑ i : n, (L (f a) i i).re := by
    funext a; simp [L, Matrix.trace, Complex.re_sum]
  have hint_re : ∀ i : n, Integrable (fun a => (L (f a) i i).re) μ := fun i =>
    Complex.reCLM.integrable_comp (hint_L i i)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => hint_re i, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => hint_re i]
  change (∑ i : n, ∫ a, (L (f a) i i).re ∂μ) = (L (s8_matIntegral μ f)).trace.re
  rw [hlin]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hre := Complex.reCLM.integral_comp_comm (hint_L i i)
  simpa only [Complex.reCLM_apply, s8_matIntegral, of_apply] using hre

lemma d3_integrable_fin_prod_real {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ {p : ℕ} (f : Fin p → α → ℝ),
      (∀ i, Integrable (f i) volume) →
      Integrable (fun y : Fin p → α => ∏ i : Fin p, f i (y i)) volume
  | 0, _, _ => by
      have : IsFiniteMeasure (volume : Measure (Fin 0 → α)) := by
        constructor
        have hset : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi fun _ => Set.univ := by ext; simp
        rw [hset]
        change Measure.pi (fun _ : Fin 0 => (volume : Measure α)) (Set.univ.pi fun _ => Set.univ) < ⊤
        rw [Measure.pi_pi]; simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
  | p + 1, f, hf => by
      have hIH := d3_integrable_fin_prod_real (fun j : Fin p => f j.succ) (fun j => hf j.succ)
      have hprod : Integrable (fun q : α × (Fin p → α) => f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j))
          (volume.prod volume) := (hf 0).mul_prod hIH
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => α) 0
      refine (he.integrable_comp_of_integrable hprod).congr (Filter.Eventually.of_forall fun y => ?_)
      simp [Fin.prod_univ_succ, Fin.tail]

lemma d3_integrable_fin_prod_complex {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ {p : ℕ} (f : Fin p → α → ℂ),
      (∀ i, Integrable (f i) volume) →
      Integrable (fun y : Fin p → α => ∏ i : Fin p, f i (y i)) volume
  | 0, _, _ => by
      have : IsFiniteMeasure (volume : Measure (Fin 0 → α)) := by
        constructor
        have hset : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi fun _ => Set.univ := by ext; simp
        rw [hset]
        change Measure.pi (fun _ : Fin 0 => (volume : Measure α)) (Set.univ.pi fun _ => Set.univ) < ⊤
        rw [Measure.pi_pi]; simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
  | p + 1, f, hf => by
      have hIH := d3_integrable_fin_prod_complex (fun j : Fin p => f j.succ) (fun j => hf j.succ)
      have hprod : Integrable (fun q : α × (Fin p → α) => f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j))
          (volume.prod volume) := (hf 0).mul_prod hIH
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => α) 0
      refine (he.integrable_comp_of_integrable hprod).congr (Filter.Eventually.of_forall fun y => ?_)
      simp [Fin.prod_univ_succ, Fin.tail]

lemma d3_integral_fin_prod_complex {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ {p : ℕ} (f : Fin p → α → ℂ),
      (∫ y : Fin p → α, ∏ i : Fin p, f i (y i)) = ∏ i : Fin p, ∫ x : α, f i x
  | 0, _ => by
      have hvol : (volume : Measure (Fin 0 → α)).real Set.univ = 1 := by
        rw [measureReal_def]
        have hset : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi fun _ => Set.univ := by ext; simp
        rw [hset]
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure α))
          (Set.univ.pi fun _ => Set.univ)).toReal = 1
        rw [Measure.pi_pi]; simp
      simp [hvol]
  | p + 1, f => by
      have hIH := d3_integral_fin_prod_complex (fun j : Fin p => f j.succ)
      have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => α) 0).symm
      rw [← he.integral_comp']
      have hrew : (fun q : α × (Fin p → α) => ∏ i : Fin (p + 1), f i ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (p + 1) => α) 0).symm q i)) =
          fun q => f 0 q.1 * ∏ j : Fin p, f j.succ (q.2 j) := by
        funext q; rw [Fin.prod_univ_succ]; simp
      rw [hrew, Measure.volume_eq_prod,
        integral_prod_mul (f 0) (fun y : Fin p → α => ∏ j : Fin p, f j.succ (y j)),
        hIH, Fin.prod_univ_succ]

lemma d3_integral_trace_re_mul_right {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (μ : Measure α) (A : Matrix n n ℂ)
    (f : α → Matrix n n ℂ) (hf : ∀ u v, Integrable (fun a => f a u v) μ) :
    Integrable (fun a => (f a * A).trace.re) μ ∧
    (∫ a, (f a * A).trace.re ∂μ) = (s8_matIntegral μ f * A).trace.re := by
  have h1 := d3_integral_trace_re_mul_left μ A f hf
  have hrew : (fun a => (f a * A).trace.re) = fun a => (A * f a).trace.re := by
    funext a; rw [trace_mul_comm]
  rw [hrew, trace_mul_comm (s8_matIntegral μ f) A]
  exact h1

/-! ### Sequential Gaussian Kraus operator and Gaussian envelope -/

/-- Sequential product of `m` Gaussian Kraus operators `K_0(y 0) * K_1(y 1) * ⋯ * K_{m-1}(y (m-1))`. -/
noncomputable def d3_seqKraus {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ) : ∀ {m : ℕ}, (Fin m → Matrix n n ℂ) → (Fin m → n → ℝ) → (Fin m → ℝ) → Matrix n n ℂ
  | 0, _, _, _ => 1
  | _ + 1, Us, lams, y =>
      d3_gaussKraus g (Us 0) (lams 0) (y 0) *
        d3_seqKraus g (fun j => Us j.succ) (fun j => lams j.succ) (fun j => y j.succ)

/-- Envelope constant for a single Gaussian Kraus operator. -/
noncomputable def d3_gaussEnvConst {n : Type*} [Fintype n]
    (g : ℝ) (lam : n → ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
    Real.exp ((∑ q : n, |lam q|) ^ 2 / (4 * g))

lemma d3_gaussEnvConst_pos {n : Type*} [Fintype n] {g : ℝ} (hg : 0 < g) (lam : n → ℝ) :
    0 < d3_gaussEnvConst g lam := by
  unfold d3_gaussEnvConst
  have h1 : 0 < Real.sqrt (Real.sqrt (2 * Real.pi * g)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  positivity

lemma d3_gaussKraus_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (lam : n → ℝ) (y : ℝ) :
    opNorm (d3_gaussKraus g U lam y) ≤
      d3_gaussEnvConst g lam * Real.exp (-(y ^ 2 / (8 * g))) := by
  unfold d3_gaussKraus d3_gaussEnvConst
  have hC_nn : 0 ≤ (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
      Real.exp ((∑ q : n, |lam q|) ^ 2 / (4 * g)) * Real.exp (-(y ^ 2 / (8 * g))) := by
    positivity
  refine s8_opNorm_ud_le hU1 hU2 _ hC_nn fun q => ?_
  rw [abs_of_nonneg (by positivity)]
  have hM : |lam q| ≤ ∑ q' : n, |lam q'| :=
    Finset.single_le_sum (f := fun q' : n => |lam q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
  have hsq_lam : (lam q) ^ 2 ≤ (∑ q' : n, |lam q'|) ^ 2 := by
    rw [← sq_abs (lam q)]
    exact pow_le_pow_left₀ (abs_nonneg _) hM 2
  have hquad : y ^ 2 / 2 - (lam q) ^ 2 ≤ (lam q - y) ^ 2 := by
    nlinarith [sq_nonneg (y - 2 * lam q)]
  have hexp_le : Real.exp (-((lam q - y) ^ 2 / (4 * g))) ≤
      Real.exp ((∑ q' : n, |lam q'|) ^ 2 / (4 * g)) * Real.exp (-(y ^ 2 / (8 * g))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4g : 0 < 4 * g := by positivity
    have hnum : -((lam q - y) ^ 2) ≤ (∑ q' : n, |lam q'|) ^ 2 - y ^ 2 / 2 := by linarith
    calc -((lam q - y) ^ 2 / (4 * g)) = -((lam q - y) ^ 2) / (4 * g) := by ring
      _ ≤ ((∑ q' : n, |lam q'|) ^ 2 - y ^ 2 / 2) / (4 * g) :=
          div_le_div_of_nonneg_right hnum h4g.le
      _ = (∑ q' : n, |lam q'|) ^ 2 / (4 * g) + -(y ^ 2 / (8 * g)) := by field_simp [hg.ne']; ring
  calc (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ * Real.exp (-((lam q - y) ^ 2 / (4 * g)))
      ≤ (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
          (Real.exp ((∑ q' : n, |lam q'|) ^ 2 / (4 * g)) * Real.exp (-(y ^ 2 / (8 * g)))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = _ := by ring

lemma d3_seqKraus_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) : ∀ {m : ℕ} (Us : Fin m → Matrix n n ℂ)
    (hU1 : ∀ j, Us j * (Us j)ᴴ = 1) (hU2 : ∀ j, (Us j)ᴴ * Us j = 1)
    (lams : Fin m → n → ℝ) (y : Fin m → ℝ),
    opNorm (d3_seqKraus g Us lams y) ≤
      ∏ j : Fin m, (d3_gaussEnvConst g (lams j) * Real.exp (-(y j ^ 2 / (8 * g))))
  | 0, _, _, _, _, _ => by
      simp only [d3_seqKraus, Finset.univ_eq_empty, Finset.prod_empty]
      exact s8_opNorm_one_le
  | m + 1, Us, hU1, hU2, lams, y => by
      rw [d3_seqKraus, Fin.prod_univ_succ]
      calc opNorm (d3_gaussKraus g (Us 0) (lams 0) (y 0) *
              d3_seqKraus g (fun j => Us j.succ) (fun j => lams j.succ) (fun j => y j.succ))
          ≤ opNorm (d3_gaussKraus g (Us 0) (lams 0) (y 0)) *
              opNorm (d3_seqKraus g (fun j => Us j.succ) (fun j => lams j.succ) (fun j => y j.succ)) :=
            s8_opNorm_mul _ _
        _ ≤ (d3_gaussEnvConst g (lams 0) * Real.exp (-(y 0 ^ 2 / (8 * g)))) *
              ∏ j : Fin m, (d3_gaussEnvConst g (lams j.succ) * Real.exp (-(y j.succ ^ 2 / (8 * g)))) :=
            mul_le_mul (d3_gaussKraus_opNorm_le hg (hU1 0) (hU2 0) (lams 0) (y 0))
              (d3_seqKraus_opNorm_le hg (fun j => Us j.succ) (fun j => hU1 j.succ)
                (fun j => hU2 j.succ) (fun j => lams j.succ) (fun j => y j.succ))
              (s8_opNorm_nonneg _)
              (mul_nonneg (d3_gaussEnvConst_pos hg _).le (Real.exp_pos _).le)

lemma d3_gaussKraus_continuous {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ) (U : Matrix n n ℂ) (lam : n → ℝ) :
    Continuous (fun y : ℝ => d3_gaussKraus g U lam y) := by
  refine continuous_matrix fun a b => ?_
  unfold d3_gaussKraus
  have hrew : (fun y : ℝ => s8_ud U (fun q => (Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
      Real.exp (-((lam q - y) ^ 2 / (4 * g)))) a b) =
      fun y => ∑ q : n, U a q *
        (((Real.sqrt (Real.sqrt (2 * Real.pi * g)))⁻¹ *
          Real.exp (-((lam q - y) ^ 2 / (4 * g))) : ℝ) : ℂ) * star (U b q) := by
    funext y
    unfold s8_ud
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
  rw [hrew]
  refine continuous_finsetSum _ fun q _ => ?_
  refine (continuous_const.mul ?_).mul continuous_const
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    (Real.continuous_exp.comp ((((continuous_const.sub continuous_id).pow 2).div_const (4 * g)).neg)))

lemma d3_seqKraus_continuous {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ) : ∀ {m : ℕ} (Us : Fin m → Matrix n n ℂ) (lams : Fin m → n → ℝ),
    Continuous (fun y : Fin m → ℝ => d3_seqKraus g Us lams y)
  | 0, _, _ => continuous_const
  | m + 1, Us, lams => by
      have h0 : Continuous (fun y : Fin (m + 1) → ℝ => d3_gaussKraus g (Us 0) (lams 0) (y 0)) :=
        (d3_gaussKraus_continuous g (Us 0) (lams 0)).comp (continuous_apply 0)
      have ht : Continuous (fun y : Fin (m + 1) → ℝ =>
          d3_seqKraus g (fun j => Us j.succ) (fun j => lams j.succ) (fun j => y j.succ)) :=
        (d3_seqKraus_continuous g (fun j => Us j.succ) (fun j => lams j.succ)).comp
          (continuous_pi fun j => continuous_apply j.succ)
      exact h0.mul ht

/-- Integrability of a weighted Gaussian product `∏ j, C_j^2 * exp(-y_j^2 / (4g) + b_j * y_j)`. -/
lemma d3_integrable_prod_gauss_env {m : ℕ}
    {g : ℝ} (hg : 0 < g) (C : Fin m → ℝ) (b : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ =>
      ∏ j : Fin m, (C j ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)) + b j * y j))) volume := by
  refine d3_integrable_fin_prod_real
    (fun j t => C j ^ 2 * Real.exp (-(t ^ 2 / (4 * g)) + b j * t)) fun j => ?_
  have h1 : (fun t : ℝ => C j ^ 2 * Real.exp (-(t ^ 2 / (4 * g)) + b j * t)) =
      fun t => C j ^ 2 * Real.exp (-((1 / (4 * g)) * t ^ 2) + b j * t + 0) := by
    funext t; congr 2; ring
  rw [h1]
  exact (d3_integrable_exp_quad (by positivity) (b j) 0).const_mul _

/-- Entrywise bound on a matrix by its `opNorm`: `‖M a b‖ ≤ opNorm M`. -/
lemma d3_norm_entry_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a b : n) : ‖M a b‖ ≤ opNorm M := by
  let eb : n → ℂ := fun j => if j = b then 1 else 0
  have heb_sum : ∑ j : n, ‖eb j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp [eb]
    · intro j _ hj; simp [eb, hj]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hmul : (M *ᵥ eb) a = M a b := by
    simp [mulVec, dotProduct, eb]
  have hle := (s8_opNorm_le_iff_sum M (s8_opNorm_nonneg M)).mp le_rfl eb
  rw [heb_sum, mul_one] at hle
  have h1 : ‖M a b‖ ^ 2 ≤ opNorm M ^ 2 := by
    rw [← hmul]
    exact (Finset.single_le_sum (f := fun i => ‖(M *ᵥ eb) i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans hle
  nlinarith [norm_nonneg (M a b), s8_opNorm_nonneg M]

/-- Integrability of `y ↦ (∏ j, exp(b j * y j)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2`. -/
lemma d3_seqKraus_weighted_hsNorm_integrable {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {m : ℕ} (Us : Fin m → Matrix n n ℂ)
    (hU1 : ∀ j, Us j * (Us j)ᴴ = 1) (hU2 : ∀ j, (Us j)ᴴ * Us j = 1)
    (lams : Fin m → n → ℝ) (Φ : Matrix n n ℂ) (b : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ =>
      (∏ j : Fin m, Real.exp (b j * y j)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) volume := by
  have hcont : Continuous (fun y : Fin m → ℝ =>
      (∏ j : Fin m, Real.exp (b j * y j)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) := by
    refine (continuous_finsetProd _ fun j _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))).mul ?_
    have hhs : (fun y : Fin m → ℝ => hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) =
        fun y => ((Φ * d3_seqKraus g Us lams y)ᴴ * (Φ * d3_seqKraus g Us lams y)).trace.re := by
      funext y; exact s8_hsNorm_sq _
    rw [hhs]
    have hc1 : Continuous (fun y : Fin m → ℝ => Φ * d3_seqKraus g Us lams y) :=
      continuous_const.mul (d3_seqKraus_continuous g Us lams)
    have hM : Continuous (fun y : Fin m → ℝ =>
        (Φ * d3_seqKraus g Us lams y)ᴴ * (Φ * d3_seqKraus g Us lams y)) :=
      hc1.matrix_conjTranspose.mul hc1
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => hM.matrix_elem i i)
  refine ((d3_integrable_prod_gauss_env hg (fun j => d3_gaussEnvConst g (lams j)) b).const_mul
    (hsNorm Φ ^ 2)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (sq_nonneg _))]
  have hhs_le : hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2 ≤
      hsNorm Φ ^ 2 * opNorm (d3_seqKraus g Us lams y) ^ 2 := by
    have h1 := s8_hsNorm_mul_opNorm_right Φ (d3_seqKraus g Us lams y)
    have h2 := pow_le_pow_left₀ (s8_hsNorm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have hop_sq : opNorm (d3_seqKraus g Us lams y) ^ 2 ≤
      ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)))) := by
    have h1 := pow_le_pow_left₀ (s8_opNorm_nonneg _) (d3_seqKraus_opNorm_le hg Us hU1 hU2 lams y) 2
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  calc (∏ j : Fin m, Real.exp (b j * y j)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2
      ≤ (∏ j : Fin m, Real.exp (b j * y j)) *
          (hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g))))) :=
        mul_le_mul_of_nonneg_left (hhs_le.trans (mul_le_mul_of_nonneg_left hop_sq (sq_nonneg _)))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = hsNorm Φ ^ 2 * ∏ j : Fin m,
          (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)) + b j * y j)) := by
        have hprod : (∏ j : Fin m, Real.exp (b j * y j)) *
            (∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g))))) =
            ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)) + b j * y j)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.exp_add]; ring
        calc (∏ j : Fin m, Real.exp (b j * y j)) *
              (hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)))))
            = hsNorm Φ ^ 2 * ((∏ j : Fin m, Real.exp (b j * y j)) *
                (∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)))))) := by ring
          _ = _ := by rw [hprod]

/-- Entrywise integrability of `y ↦ (∏ j, exp(b j * y j)) • (K_seq y * (K_seq y)ᴴ)`. -/
lemma d3_seqKraus_prod_entry_integrable {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) {m : ℕ} (Us : Fin m → Matrix n n ℂ)
    (hU1 : ∀ j, Us j * (Us j)ᴴ = 1) (hU2 : ∀ j, (Us j)ᴴ * Us j = 1)
    (lams : Fin m → n → ℝ) (b : Fin m → ℝ) (a c : n) :
    Integrable (fun y : Fin m → ℝ =>
      (((∏ j : Fin m, Real.exp (b j * y j)) : ℝ) : ℂ) *
        (d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a c) volume := by
  have hcont : Continuous (fun y : Fin m → ℝ =>
      (((∏ j : Fin m, Real.exp (b j * y j)) : ℝ) : ℂ) *
        (d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a c) := by
    have hc1 : Continuous (fun y : Fin m → ℝ => d3_seqKraus g Us lams y) :=
      d3_seqKraus_continuous g Us lams
    exact (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun j _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply j)))).mul
      ((hc1.mul hc1.matrix_conjTranspose).matrix_elem a c)
  refine (d3_integrable_prod_gauss_env hg (fun j => d3_gaussEnvConst g (lams j)) b).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  have hent : ‖(d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a c‖ ≤
      opNorm (d3_seqKraus g Us lams y) ^ 2 := by
    calc ‖(d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a c‖
        ≤ opNorm (d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) :=
          d3_norm_entry_le_opNorm _ a c
      _ ≤ opNorm (d3_seqKraus g Us lams y) * opNorm (d3_seqKraus g Us lams y)ᴴ :=
          s8_opNorm_mul _ _
      _ = opNorm (d3_seqKraus g Us lams y) ^ 2 := by rw [s8_opNorm_conjTranspose, sq]
  have hop_sq : opNorm (d3_seqKraus g Us lams y) ^ 2 ≤
      ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)))) := by
    have h1 := pow_le_pow_left₀ (s8_opNorm_nonneg _) (d3_seqKraus_opNorm_le hg Us hU1 hU2 lams y) 2
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  calc (∏ j : Fin m, Real.exp (b j * y j)) *
        ‖(d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a c‖
      ≤ (∏ j : Fin m, Real.exp (b j * y j)) *
          ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)))) :=
        mul_le_mul_of_nonneg_left (hent.trans hop_sq) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = ∏ j : Fin m, (d3_gaussEnvConst g (lams j) ^ 2 * Real.exp (-(y j ^ 2 / (4 * g)) + b j * y j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Real.exp_add]; ring

/-! ### Sequential completeness: `∫ K_seq(y) K_seq(y)ᴴ dy = 1` -/

lemma d3_seqKraus_complete {n : Type*} [Fintype n] [DecidableEq n]
    {g : ℝ} (hg : 0 < g) : ∀ {m : ℕ} (Us : Fin m → Matrix n n ℂ)
    (hU1 : ∀ j, Us j * (Us j)ᴴ = 1) (hU2 : ∀ j, (Us j)ᴴ * Us j = 1)
    (lams : Fin m → n → ℝ),
    s8_matIntegral volume (fun y : Fin m → ℝ =>
      d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) = 1
  | 0, _, _, _, _ => by
      ext a b
      unfold s8_matIntegral d3_seqKraus
      simp only [of_apply, conjTranspose_one, Matrix.mul_one, integral_const]
      have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
        rw [measureReal_def]
        have hset : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ => Set.univ := by ext; simp
        rw [hset]
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
          (Set.univ.pi fun _ => Set.univ)).toReal = 1
        rw [Measure.pi_pi]
        simp
      rw [hvol, Complex.real_smul, Complex.ofReal_one, one_mul]
  | m + 1, Us, hU1, hU2, lams => by
      let U0 := Us 0
      let lam0 := lams 0
      let Us' : Fin m → Matrix n n ℂ := fun j => Us j.succ
      let lams' : Fin m → n → ℝ := fun j => lams j.succ
      have hIH := d3_seqKraus_complete hg Us' (fun j => hU1 j.succ) (fun j => hU2 j.succ) lams'
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have he_mp : MeasurePreserving e (volume.prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      ext a b
      unfold s8_matIntegral
      simp only [of_apply]
      rw [← he_mp.integral_comp']
      have hcomp_eq : ∀ p : ℝ × (Fin m → ℝ),
          (d3_seqKraus g Us lams (e p) * (d3_seqKraus g Us lams (e p))ᴴ) a b =
          (d3_gaussKraus g U0 lam0 p.1 *
            (d3_seqKraus g Us' lams' p.2 * (d3_seqKraus g Us' lams' p.2)ᴴ) *
            d3_gaussKraus g U0 lam0 p.1) a b := by
        intro p
        have h0 : e p 0 = p.1 := by simp [e]
        have hs : (fun j : Fin m => e p j.succ) = p.2 := by funext j; simp [e]
        dsimp only [d3_seqKraus]
        rw [h0, hs, conjTranspose_mul, (d3_gaussKraus_herm g U0 lam0 p.1).eq]
        simp only [Matrix.mul_assoc]
        rfl
      simp_rw [hcomp_eq]
      have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          (d3_gaussKraus g U0 lam0 p.1 *
            (d3_seqKraus g Us' lams' p.2 * (d3_seqKraus g Us' lams' p.2)ᴴ) *
            d3_gaussKraus g U0 lam0 p.1) a b) (volume.prod volume) := by
        have h1' : Integrable (fun y : Fin (m + 1) → ℝ =>
            (d3_seqKraus g Us lams y * (d3_seqKraus g Us lams y)ᴴ) a b) volume := by
          simpa using d3_seqKraus_prod_entry_integrable hg Us hU1 hU2 lams (fun _ => 0) a b
        exact (he_mp.integrable_comp_of_integrable h1').congr
          (Filter.Eventually.of_forall fun p => hcomp_eq p)
      rw [integral_prod _ hint_prod]
      have hinner : ∀ y0 : ℝ,
          (∫ yt : Fin m → ℝ, (d3_gaussKraus g U0 lam0 y0 *
            (d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ) *
            d3_gaussKraus g U0 lam0 y0) a b) =
          (d3_gaussKraus g U0 lam0 y0 * d3_gaussKraus g U0 lam0 y0) a b := fun y0 => by
        let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
          { toFun := fun X => d3_gaussKraus g U0 lam0 y0 * X * d3_gaussKraus g U0 lam0 y0
            map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c X => by simp }
        have hlin := (s8_matIntegral_linear volume L
          (fun yt : Fin m → ℝ => d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ)
          (fun r c => by
            simpa using d3_seqKraus_prod_entry_integrable hg Us' (fun j => hU1 j.succ)
              (fun j => hU2 j.succ) lams' (fun _ => 0) r c)).2
        rw [hIH] at hlin
        have hval := congrFun (congrFun hlin.symm a) b
        simpa only [s8_matIntegral, of_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mul_one] using hval
      simp_rw [hinner]
      have hfin := congrFun (congrFun (d3_gaussKraus_complete hg (hU1 0) (hU2 0) lam0) a) b
      simpa only [s8_matIntegral, of_apply] using hfin

/-! ### Sequential Gaussian moment bound (structural induction on `m` and `r : Fin m`) -/

lemma d3_seqKraus_moment_bound {n : Type*} [Fintype n] [DecidableEq n]
    {g M_c τ : ℝ} (hg : 0 < g) (hMc : 0 ≤ M_c) :
    ∀ {m : ℕ} (Us : Fin m → Matrix n n ℂ)
      (hU1 : ∀ j, Us j * (Us j)ᴴ = 1) (hU2 : ∀ j, (Us j)ᴴ * Us j = 1)
      (lams : Fin m → n → ℝ)
      (_hcomm : ∀ j r : Fin m, opNorm (hermPart (Complex.I •
        (NormedSpace.exp (((τ : ℝ) : ℂ) • s8_ud (Us r) (lams r)) *
          s8_ud (Us j) (lams j) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • s8_ud (Us r) (lams r))))) ≤ M_c * |τ|)
      (Φ : Matrix n n ℂ) (r : Fin m),
      (∫ y : Fin m → ℝ, Real.exp (-(2 * τ * y r)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) ≤
      Real.exp (2 * g * τ ^ 2) * (2 * Real.exp (M_c ^ 2 * τ ^ 2 / (2 * g))) ^ (r : ℕ) *
        hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • s8_ud (Us r) (lams r))) ^ 2
  | 0, _, _, _, _, _, _, r => Fin.elim0 r
  | m + 1, Us, hU1, hU2, lams, hcomm, Φ, r => by
      let U0 := Us 0
      let lam0 := lams 0
      let D0 := s8_ud U0 lam0
      let Us' : Fin m → Matrix n n ℂ := fun j => Us j.succ
      let lams' : Fin m → n → ℝ := fun j => lams j.succ
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have he_mp : MeasurePreserving e (volume.prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have hLHS_int_gen : ∀ r₀ : Fin (m + 1), Integrable (fun y : Fin (m + 1) → ℝ =>
          Real.exp (-(2 * τ * y r₀)) * hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) volume := fun r₀ => by
        let b : Fin (m + 1) → ℝ := fun j => if j = r₀ then -(2 * τ) else 0
        have hb : (fun y : Fin (m + 1) → ℝ => Real.exp (-(2 * τ * y r₀)) *
            hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2) =
            fun y => (∏ j : Fin (m + 1), Real.exp (b j * y j)) *
              hsNorm (Φ * d3_seqKraus g Us lams y) ^ 2 := by
          funext y; congr 1
          rw [Finset.prod_eq_single r₀]
          · simp [b]
          · intro j _ hj; simp [b, hj]
          · intro h; exact absurd (Finset.mem_univ r₀) h
        rw [hb]
        exact d3_seqKraus_weighted_hsNorm_integrable hg Us hU1 hU2 lams Φ b
      rw [← he_mp.integral_comp']
      have hhs_trace : ∀ (A B : Matrix n n ℂ),
          hsNorm (A * B) ^ 2 = (Aᴴ * A * (B * Bᴴ)).trace.re := fun A B => by
        rw [s8_hsNorm_sq]
        apply congrArg Complex.re
        rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Bᴴ]
        simp only [Matrix.mul_assoc]
      refine Fin.cases ?_ ?_ r
      · -- Base case `r = 0`: integrate `y_tail` out via completeness, then `y_0` via MGF!
        simp only [Fin.val_zero, pow_zero, mul_one]
        have hcomp_eq : ∀ p : ℝ × (Fin m → ℝ),
            Real.exp (-(2 * τ * e p 0)) * hsNorm (Φ * d3_seqKraus g Us lams (e p)) ^ 2 =
            Real.exp (-(2 * τ * p.1)) *
              ((Φᴴ * Φ * (d3_gaussKraus g U0 lam0 p.1 *
                (d3_seqKraus g Us' lams' p.2 * (d3_seqKraus g Us' lams' p.2)ᴴ) *
                d3_gaussKraus g U0 lam0 p.1)).trace.re) := fun p => by
          have h0 : e p 0 = p.1 := by simp [e]
          have hs : (fun j : Fin m => e p j.succ) = p.2 := by funext j; simp [e]
          rw [h0, hhs_trace]
          congr 1; apply congrArg Complex.re; congr 1; congr 1
          dsimp only [d3_seqKraus]
          rw [h0, hs, conjTranspose_mul, (d3_gaussKraus_herm g U0 lam0 p.1).eq]
          simp only [Matrix.mul_assoc]; rfl
        have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            Real.exp (-(2 * τ * e p 0)) * hsNorm (Φ * d3_seqKraus g Us lams (e p)) ^ 2)
            (volume.prod volume) := he_mp.integrable_comp_of_integrable (hLHS_int_gen 0)
        rw [integral_prod _ hint_p]
        have hinner : ∀ y0 : ℝ,
            (∫ yt : Fin m → ℝ, Real.exp (-(2 * τ * e (y0, yt) 0)) *
              hsNorm (Φ * d3_seqKraus g Us lams (e (y0, yt))) ^ 2) =
            ((Φᴴ * Φ * ((((Real.exp (-(2 * τ * y0)) : ℝ) : ℂ) •
              (d3_gaussKraus g U0 lam0 y0 * d3_gaussKraus g U0 lam0 y0)))).trace.re) := fun y0 => by
          simp_rw [hcomp_eq (y0, _)]
          rw [integral_const_mul]
          have htr := (d3_integral_trace_re_mul_left volume
            (d3_gaussKraus g U0 lam0 y0 * (Φᴴ * Φ) * d3_gaussKraus g U0 lam0 y0)
            (fun yt : Fin m → ℝ => d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ)
            (fun a b => by
              simpa using d3_seqKraus_prod_entry_integrable hg Us' (fun j => hU1 j.succ)
                (fun j => hU2 j.succ) lams' (fun _ => 0) a b)).2
          have hcyc : ∀ yt : Fin m → ℝ,
              (Φᴴ * Φ * (d3_gaussKraus g U0 lam0 y0 *
                (d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ) *
                d3_gaussKraus g U0 lam0 y0)).trace.re =
              ((d3_gaussKraus g U0 lam0 y0 * (Φᴴ * Φ) * d3_gaussKraus g U0 lam0 y0) *
                (d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ)).trace.re := fun yt => by
            apply congrArg Complex.re
            let K0 := d3_gaussKraus g U0 lam0 y0
            let Mt := d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ
            calc (Φᴴ * Φ * (K0 * Mt * K0)).trace
                = (((Φᴴ * Φ) * (K0 * Mt)) * K0).trace := by simp only [Matrix.mul_assoc]
              _ = (K0 * ((Φᴴ * Φ) * (K0 * Mt))).trace := trace_mul_comm _ K0
              _ = ((K0 * (Φᴴ * Φ) * K0) * Mt).trace := by simp only [Matrix.mul_assoc]
          simp_rw [hcyc]
          rw [htr, d3_seqKraus_complete hg Us' (fun j => hU1 j.succ) (fun j => hU2 j.succ) lams',
            Matrix.mul_one]
          have hcyc2 : (d3_gaussKraus g U0 lam0 y0 * (Φᴴ * Φ) * d3_gaussKraus g U0 lam0 y0).trace.re =
              (Φᴴ * Φ * (d3_gaussKraus g U0 lam0 y0 * d3_gaussKraus g U0 lam0 y0)).trace.re := by
            apply congrArg Complex.re
            let K0 := d3_gaussKraus g U0 lam0 y0
            calc (K0 * (Φᴴ * Φ) * K0).trace = (K0 * (K0 * (Φᴴ * Φ))).trace := trace_mul_comm _ K0
              _ = ((K0 * K0) * (Φᴴ * Φ)).trace := by simp only [Matrix.mul_assoc]
              _ = ((Φᴴ * Φ) * (K0 * K0)).trace := trace_mul_comm _ _
          rw [hcyc2, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        simp_rw [hinner]
        -- Integrate `y0` using `d3_gaussKraus_moment`!
        let f0 (y0 : ℝ) : Matrix n n ℂ :=
          ((Real.exp (-(2 * τ * y0)) : ℝ) : ℂ) •
            (d3_gaussKraus g U0 lam0 y0 * d3_gaussKraus g U0 lam0 y0)
        have hf0_int : ∀ a b : n, Integrable (fun y0 : ℝ => f0 y0 a b) volume := fun a b => by
          have h1 := d3_seqKraus_prod_entry_integrable hg (fun _ : Fin 1 => U0)
            (fun _ => hU1 0) (fun _ => hU2 0) (fun _ => lam0) (fun _ => -(2 * τ)) a b
          have hmp := (MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))).symm
          refine (hmp.integrable_comp_of_integrable h1).congr (Filter.Eventually.of_forall fun y0 => ?_)
          dsimp only [f0, d3_seqKraus, Function.comp_apply]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
            Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, MeasurableEquiv.piUnique_symm_apply]
          change (((Real.exp (-(2 * τ) * y0) : ℝ) : ℂ)) *
            (d3_gaussKraus g U0 lam0 y0 * (d3_gaussKraus g U0 lam0 y0)ᴴ) a b = _
          rw [(d3_gaussKraus_herm g U0 lam0 y0).eq]
          congr 2; ring
        have htr0 := (d3_integral_trace_re_mul_left volume (Φᴴ * Φ) f0 hf0_int).2
        change (∫ y0 : ℝ, (Φᴴ * Φ * f0 y0).trace.re) ≤ _
        rw [htr0, d3_gaussKraus_moment hg (hU1 0) (hU2 0) lam0 τ]
        have hexp_sq : NormedSpace.exp (((-(2 * τ) : ℝ) : ℂ) • D0) =
            NormedSpace.exp (((-τ : ℝ) : ℂ) • D0) * (NormedSpace.exp (((-τ : ℝ) : ℂ) • D0))ᴴ := by
          have hD0_h : D0.IsHermitian := s8_ud_conjTranspose U0 lam0
          rw [(s8_exp_real_smul_herm hD0_h (-τ)).eq,
            ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
            ← add_smul]
          congr 2; push_cast; ring
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hexp_sq, ← hhs_trace]
      · -- Inductive step `r = r'.succ`: dephase `y_0`, swap Fubini with `y_tail`, apply IH + Grönwall!
        intro r'
        have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            Real.exp (-(2 * τ * e p r'.succ)) * hsNorm (Φ * d3_seqKraus g Us lams (e p)) ^ 2)
            (volume.prod volume) := he_mp.integrable_comp_of_integrable (hLHS_int_gen r'.succ)
        rw [integral_prod_symm _ hint_p]
        let ρ_t (t : ℝ) : ℝ := Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t ^ 2))
        let rot (t : ℝ) : Matrix n n ℂ := NormedSpace.exp (((t : ℝ) : ℂ) • (Complex.I • D0))
        have hrot_ct : ∀ t : ℝ, (rot t)ᴴ = NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • D0)) := fun t => by
          dsimp only [rot]
          have hD0_h : D0.IsHermitian := s8_ud_conjTranspose U0 lam0
          rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_smul, hD0_h.eq,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg, ← neg_smul]
          congr 1; push_cast; ring
        have hrot_unit : ∀ t : ℝ, opNorm (rot t) ≤ 1 := fun t => by
          have h1 : (rot t)ᴴ * rot t = 1 := by
            rw [hrot_ct t]; dsimp only [rot]
            rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
              ← add_smul, show (((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ)) = 0 by push_cast; ring,
              zero_smul, NormedSpace.exp_zero]
          refine (s8_opNorm_le_iff_sum _ zero_le_one).mpr fun v => ?_
          have hdot : ∀ u : n → ℂ, (∑ i : n, ‖u i‖ ^ 2 : ℝ) = (star u ⬝ᵥ u).re := fun u => by
            simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          have hsq : ∑ i : n, ‖(rot t *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
            rw [hdot (rot t *ᵥ v), hdot v]
            apply congrArg Complex.re
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1,
              Matrix.vecMul_one]
          rw [hsq, one_pow, one_mul]
        have hdeph_inner : ∀ yt : Fin m → ℝ,
            (∫ y0 : ℝ, Real.exp (-(2 * τ * e (y0, yt) r'.succ)) *
              hsNorm (Φ * d3_seqKraus g Us lams (e (y0, yt))) ^ 2) =
            ∫ t0 : ℝ, ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
              hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2) := fun yt => by
          have hrew_y0 : ∀ y0 : ℝ,
              Real.exp (-(2 * τ * e (y0, yt) r'.succ)) *
                hsNorm (Φ * d3_seqKraus g Us lams (e (y0, yt))) ^ 2 =
              Real.exp (-(2 * τ * yt r')) *
                (Φᴴ * Φ * (d3_gaussKraus g U0 lam0 y0 *
                  (d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ) *
                  d3_gaussKraus g U0 lam0 y0)).trace.re := fun y0 => by
            have h0 : e (y0, yt) 0 = y0 := by simp [e]
            have hs : (fun j : Fin m => e (y0, yt) j.succ) = yt := by funext j; simp [e]
            have hr' : e (y0, yt) r'.succ = yt r' := by simp [e]
            rw [hr', hhs_trace]
            congr 1; apply congrArg Complex.re; congr 1; congr 1
            dsimp only [d3_seqKraus]
            rw [h0, hs, conjTranspose_mul, (d3_gaussKraus_herm g U0 lam0 y0).eq]
            simp only [Matrix.mul_assoc]; rfl
          simp_rw [hrew_y0]
          rw [integral_const_mul]
          let X := d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ
          let fL (y0 : ℝ) : Matrix n n ℂ := d3_gaussKraus g U0 lam0 y0 * X * d3_gaussKraus g U0 lam0 y0
          let fR (t0 : ℝ) : Matrix n n ℂ := (((ρ_t t0) : ℝ) : ℂ) • (rot t0 * X * (rot t0)ᴴ)
          have hmat_eq : s8_matIntegral volume fL = s8_matIntegral volume fR := by
            have hfR_eq : fR = fun t0 => (((Real.sqrt (2 * g / Real.pi) * Real.exp (-(2 * g * t0 ^ 2))) : ℝ) : ℂ) •
                (NormedSpace.exp (((t0 : ℝ) : ℂ) • (Complex.I • s8_ud U0 lam0)) * X *
                 NormedSpace.exp (((-t0 : ℝ) : ℂ) • (Complex.I • s8_ud U0 lam0))) := by
              funext t0; dsimp only [fR, ρ_t, rot, D0]; rw [hrot_ct t0]
            rw [hfR_eq]; exact d3_gaussKraus_dephase hg (hU1 0) (hU2 0) lam0 X
          have hfL_int : ∀ a b : n, Integrable (fun y0 : ℝ => fL y0 a b) volume := fun a b => by
            have hc := d3_gaussKraus_continuous g U0 lam0
            have hcont : Continuous (fun y0 : ℝ => fL y0 a b) :=
              ((hc.mul continuous_const).mul hc).matrix_elem a b
            have hdom : Integrable (fun y0 : ℝ =>
                (d3_gaussEnvConst g lam0 ^ 2 * opNorm X) * Real.exp (-(y0 ^ 2 / (4 * g)))) volume := by
              have h1 : (fun y0 : ℝ => (d3_gaussEnvConst g lam0 ^ 2 * opNorm X) * Real.exp (-(y0 ^ 2 / (4 * g)))) =
                  fun y0 => (d3_gaussEnvConst g lam0 ^ 2 * opNorm X) *
                    Real.exp (-((1 / (4 * g)) * y0 ^ 2) + 0 * y0 + 0) := by
                funext y0; congr 2; ring
              rw [h1]
              exact (d3_integrable_exp_quad (by positivity) 0 0).const_mul _
            refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y0 => ?_)
            have hbd := d3_gaussKraus_opNorm_le hg (hU1 0) (hU2 0) lam0 y0
            have h1 : ‖fL y0 a b‖ ≤ opNorm (d3_gaussKraus g U0 lam0 y0) ^ 2 * opNorm X := by
              calc ‖fL y0 a b‖ ≤ opNorm (fL y0) := d3_norm_entry_le_opNorm _ a b
                _ ≤ opNorm (d3_gaussKraus g U0 lam0 y0 * X) * opNorm (d3_gaussKraus g U0 lam0 y0) :=
                    s8_opNorm_mul _ _
                _ ≤ (opNorm (d3_gaussKraus g U0 lam0 y0) * opNorm X) * opNorm (d3_gaussKraus g U0 lam0 y0) :=
                    mul_le_mul_of_nonneg_right (s8_opNorm_mul _ _) (s8_opNorm_nonneg _)
                _ = opNorm (d3_gaussKraus g U0 lam0 y0) ^ 2 * opNorm X := by ring
            have hsq : opNorm (d3_gaussKraus g U0 lam0 y0) ^ 2 ≤
                d3_gaussEnvConst g lam0 ^ 2 * Real.exp (-(y0 ^ 2 / (4 * g))) := by
              have h2 := pow_le_pow_left₀ (s8_opNorm_nonneg _) hbd 2
              refine h2.trans (le_of_eq ?_)
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
            calc ‖fL y0 a b‖ ≤ opNorm (d3_gaussKraus g U0 lam0 y0) ^ 2 * opNorm X := h1
              _ ≤ (d3_gaussEnvConst g lam0 ^ 2 * Real.exp (-(y0 ^ 2 / (4 * g)))) * opNorm X :=
                  mul_le_mul_of_nonneg_right hsq (s8_opNorm_nonneg _)
              _ = _ := by ring
          have hfR_int : ∀ a b : n, Integrable (fun t0 : ℝ => fR t0 a b) volume := fun a b => by
            have hrot_cont : Continuous rot := by
              letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
              exact (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp
                ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
            have hcont : Continuous (fun t0 : ℝ => fR t0 a b) := by
              have hρ_cont : Continuous ρ_t := continuous_const.mul
                (Real.continuous_exp.comp (((continuous_pow 2).const_mul (2 * g)).neg))
              exact (Complex.continuous_ofReal.comp hρ_cont).mul
                (((hrot_cont.mul continuous_const).mul hrot_cont.matrix_conjTranspose).matrix_elem a b)
            have hdom : Integrable (fun t0 : ℝ => opNorm X * ρ_t t0) volume := by
              have h1 : (fun t0 : ℝ => opNorm X * ρ_t t0) =
                  fun t0 => (opNorm X * Real.sqrt (2 * g / Real.pi)) *
                    Real.exp (-((2 * g) * t0 ^ 2) + 0 * t0 + 0) := by
                funext t0; dsimp only [ρ_t]; simp [mul_assoc]
              rw [h1]
              exact (d3_integrable_exp_quad (mul_pos two_pos hg) 0 0).const_mul _
            refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t0 => ?_)
            dsimp only [fR]
            rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by dsimp only [ρ_t]; positivity)]
            have h1 : ‖(rot t0 * X * (rot t0)ᴴ) a b‖ ≤ opNorm X := by
              calc ‖(rot t0 * X * (rot t0)ᴴ) a b‖
                  ≤ opNorm (rot t0 * X * (rot t0)ᴴ) := d3_norm_entry_le_opNorm _ a b
                _ ≤ opNorm (rot t0 * X) * opNorm (rot t0)ᴴ := s8_opNorm_mul _ _
                _ ≤ (opNorm (rot t0) * opNorm X) * opNorm (rot t0) := by
                    rw [s8_opNorm_conjTranspose]
                    exact mul_le_mul_of_nonneg_right (s8_opNorm_mul _ _) (s8_opNorm_nonneg _)
                _ ≤ (1 * opNorm X) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hrot_unit t0) (s8_opNorm_nonneg _))
                      (hrot_unit t0) (s8_opNorm_nonneg _) (mul_nonneg zero_le_one (s8_opNorm_nonneg X))
                _ = opNorm X := by ring
            calc ρ_t t0 * ‖(rot t0 * X * (rot t0)ᴴ) a b‖ ≤ ρ_t t0 * opNorm X :=
                  mul_le_mul_of_nonneg_left h1 (by dsimp only [ρ_t]; positivity)
              _ = opNorm X * ρ_t t0 := mul_comm _ _
          rw [(d3_integral_trace_re_mul_left volume (Φᴴ * Φ) fL hfL_int).2, hmat_eq,
            ← (d3_integral_trace_re_mul_left volume (Φᴴ * Φ) fR hfR_int).2, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t0 => ?_)
          dsimp only [fR, X]
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
          have hhs_rot : (Φᴴ * Φ * (rot t0 * (d3_seqKraus g Us' lams' yt *
              (d3_seqKraus g Us' lams' yt)ᴴ) * (rot t0)ᴴ)).trace.re =
              hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2 := by
            rw [hhs_trace]
            apply congrArg Complex.re
            let Mt := d3_seqKraus g Us' lams' yt * (d3_seqKraus g Us' lams' yt)ᴴ
            calc (Φᴴ * Φ * (rot t0 * Mt * (rot t0)ᴴ)).trace
                = ((Φᴴ * Φ * rot t0 * Mt) * (rot t0)ᴴ).trace := by simp only [Matrix.mul_assoc]
              _ = ((rot t0)ᴴ * (Φᴴ * Φ * rot t0 * Mt)).trace := trace_mul_comm _ (rot t0)ᴴ
              _ = ((Φ * rot t0)ᴴ * (Φ * rot t0) * Mt).trace := by
                  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [hhs_rot]; ring
        simp_rw [hdeph_inner]
        -- Swap `∫ yt` and `∫ t0` via Fubini!
        have hint_swap : Integrable (Function.uncurry fun (yt : Fin m → ℝ) (t0 : ℝ) =>
            ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
              hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2)) (volume.prod volume) := by
          have hrot_cont : Continuous rot := by
            letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
            exact (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
          have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ =>
              ρ_t p.2 * (Real.exp (-(2 * τ * p.1 r')) *
                hsNorm ((Φ * rot p.2) * d3_seqKraus g Us' lams' p.1) ^ 2)) := by
            have hρ_cont : Continuous (fun p : (Fin m → ℝ) × ℝ => ρ_t p.2) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (((continuous_pow 2).const_mul (2 * g)).neg))).comp continuous_snd
            have hexp_cont : Continuous (fun p : (Fin m → ℝ) × ℝ => Real.exp (-(2 * τ * p.1 r'))) :=
              Real.continuous_exp.comp ((continuous_const.mul ((continuous_apply r').comp continuous_fst)).neg)
            have hM : Continuous (fun p : (Fin m → ℝ) × ℝ =>
                (Φ * rot p.2) * d3_seqKraus g Us' lams' p.1) :=
              (continuous_const.mul (hrot_cont.comp continuous_snd)).mul
                ((d3_seqKraus_continuous g Us' lams').comp continuous_fst)
            have hhs_cont : Continuous (fun p : (Fin m → ℝ) × ℝ =>
                hsNorm ((Φ * rot p.2) * d3_seqKraus g Us' lams' p.1) ^ 2) := by
              have h1 : (fun p : (Fin m → ℝ) × ℝ =>
                  hsNorm ((Φ * rot p.2) * d3_seqKraus g Us' lams' p.1) ^ 2) =
                  fun p => (((Φ * rot p.2) * d3_seqKraus g Us' lams' p.1)ᴴ *
                    ((Φ * rot p.2) * d3_seqKraus g Us' lams' p.1)).trace.re := by
                funext p; exact s8_hsNorm_sq _
              rw [h1]
              exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
                (hM.matrix_conjTranspose.mul hM).matrix_elem i i)
            exact hρ_cont.mul (hexp_cont.mul hhs_cont)
          let b' : Fin m → ℝ := fun j => if j = r' then -(2 * τ) else 0
          have hint_yt : Integrable (fun yt : Fin m → ℝ =>
              hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                Real.exp (-(yt j ^ 2 / (4 * g)) + b' j * yt j))) volume :=
            (d3_integrable_prod_gauss_env hg (fun j => d3_gaussEnvConst g (lams' j)) b').const_mul _
          have hint_t0 : Integrable ρ_t volume := by
            have h1 : ρ_t = fun t0 => Real.sqrt (2 * g / Real.pi) *
                Real.exp (-((2 * g) * t0 ^ 2) + 0 * t0 + 0) := by funext t0; dsimp only [ρ_t]; simp
            rw [h1]
            exact (d3_integrable_exp_quad (mul_pos two_pos hg) 0 0).const_mul _
          refine (hint_yt.mul_prod hint_t0).mono' hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ⟨yt, t0⟩ => ?_)
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (mul_nonneg (by dsimp only [ρ_t]; positivity)
            (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))]
          have hhs_le : hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2 ≤
              hsNorm Φ ^ 2 * opNorm (d3_seqKraus g Us' lams' yt) ^ 2 := by
            have h1 : hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ≤
                hsNorm Φ * opNorm (d3_seqKraus g Us' lams' yt) := by
              calc hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt)
                  ≤ hsNorm (Φ * rot t0) * opNorm (d3_seqKraus g Us' lams' yt) :=
                    s8_hsNorm_mul_opNorm_right _ _
                _ ≤ (hsNorm Φ * opNorm (rot t0)) * opNorm (d3_seqKraus g Us' lams' yt) :=
                    mul_le_mul_of_nonneg_right (s8_hsNorm_mul_opNorm_right _ _) (s8_opNorm_nonneg _)
                _ ≤ (hsNorm Φ * 1) * opNorm (d3_seqKraus g Us' lams' yt) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hrot_unit t0) (s8_hsNorm_nonneg _))
                      (s8_opNorm_nonneg _)
                _ = hsNorm Φ * opNorm (d3_seqKraus g Us' lams' yt) := by rw [mul_one]
            have h2 := pow_le_pow_left₀ (s8_hsNorm_nonneg _) h1 2
            rwa [mul_pow] at h2
          have hop_sq : opNorm (d3_seqKraus g Us' lams' yt) ^ 2 ≤
              ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 * Real.exp (-(yt j ^ 2 / (4 * g)))) := by
            have h1 := pow_le_pow_left₀ (s8_opNorm_nonneg _)
              (d3_seqKraus_opNorm_le hg Us' (fun j => hU1 j.succ) (fun j => hU2 j.succ) lams' yt) 2
            refine h1.trans (le_of_eq ?_)
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          have hb_eq : Real.exp (-(2 * τ * yt r')) = ∏ j : Fin m, Real.exp (b' j * yt j) := by
            rw [Finset.prod_eq_single r']
            · simp [b']
            · intro j _ hj; simp [b', hj]
            · intro h; exact absurd (Finset.mem_univ r') h
          calc ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
                hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2)
              ≤ ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
                  (hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                    Real.exp (-(yt j ^ 2 / (4 * g)))))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (hhs_le.trans (mul_le_mul_of_nonneg_left hop_sq (sq_nonneg _)))
                  (Real.exp_pos _).le) (by dsimp only [ρ_t]; positivity)
            _ = (hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                  Real.exp (-(yt j ^ 2 / (4 * g)) + b' j * yt j))) * ρ_t t0 := by
                rw [hb_eq]
                have hprod : (∏ j : Fin m, Real.exp (b' j * yt j)) *
                    (∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 * Real.exp (-(yt j ^ 2 / (4 * g))))) =
                    ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                      Real.exp (-(yt j ^ 2 / (4 * g)) + b' j * yt j)) := by
                  rw [← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun j _ => ?_
                  rw [Real.exp_add]; ring
                calc ρ_t t0 * ((∏ j : Fin m, Real.exp (b' j * yt j)) *
                      (hsNorm Φ ^ 2 * ∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                        Real.exp (-(yt j ^ 2 / (4 * g))))))
                    = (hsNorm Φ ^ 2 * ((∏ j : Fin m, Real.exp (b' j * yt j)) *
                        (∏ j : Fin m, (d3_gaussEnvConst g (lams' j) ^ 2 *
                          Real.exp (-(yt j ^ 2 / (4 * g))))))) * ρ_t t0 := by ring
                  _ = _ := by rw [hprod]
        rw [integral_integral_swap hint_swap]
        let Dr := s8_ud (Us r'.succ) (lams r'.succ)
        let C_IH := Real.exp (2 * g * τ ^ 2) * (2 * Real.exp (M_c ^ 2 * τ ^ 2 / (2 * g))) ^ (r' : ℕ)
        have hC_IH_nn : 0 ≤ C_IH := by dsimp only [C_IH]; positivity
        have hpt_t0 : ∀ t0 : ℝ,
            (∫ yt : Fin m → ℝ, ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
              hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2)) ≤
            (C_IH * hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) *
              (ρ_t t0 * Real.exp (2 * M_c * |τ| * |t0|)) := fun t0 => by
          rw [integral_const_mul]
          have hIH := d3_seqKraus_moment_bound hg hMc Us' (fun j => hU1 j.succ)
            (fun j => hU2 j.succ) lams' (fun j r₀ => hcomm j.succ r₀.succ) (Φ * rot t0) r'
          have hgron : hsNorm ((Φ * rot t0) * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2 ≤
              hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2 *
                Real.exp (2 * M_c * |τ| * |t0|) := by
            have hE_inv : NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr) *
                NormedSpace.exp (((τ : ℝ) : ℂ) • Dr) = 1 := by
              rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
                ← add_smul, show (((-τ : ℝ) : ℂ) + ((τ : ℝ) : ℂ)) = 0 by push_cast; ring,
                zero_smul, NormedSpace.exp_zero]
            have hfac : (Φ * rot t0) * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr) =
                (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) *
                  (NormedSpace.exp (((τ : ℝ) : ℂ) • Dr) * rot t0 *
                    NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) := by
              calc (Φ * rot t0) * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)
                  = Φ * (NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr) *
                      NormedSpace.exp (((τ : ℝ) : ℂ) • Dr)) * rot t0 *
                      NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr) := by rw [hE_inv, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
            have hconj_bd := d3_gronwall_unitary_conj Dr D0 hMc (hcomm 0 r'.succ) t0
            have h1 : hsNorm ((Φ * rot t0) * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ≤
                hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) *
                  Real.exp (M_c * |τ| * |t0|) := by
              rw [hfac]
              exact (s8_hsNorm_mul_opNorm_right _ _).trans
                (mul_le_mul_of_nonneg_left hconj_bd (s8_hsNorm_nonneg _))
            have h2 := pow_le_pow_left₀ (s8_hsNorm_nonneg _) h1 2
            refine h2.trans (le_of_eq ?_)
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
          calc ρ_t t0 * (∫ yt : Fin m → ℝ, Real.exp (-(2 * τ * yt r')) *
                hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2)
              ≤ ρ_t t0 * (C_IH * hsNorm ((Φ * rot t0) * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) :=
                mul_le_mul_of_nonneg_left hIH (by dsimp only [ρ_t]; positivity)
            _ ≤ ρ_t t0 * (C_IH * (hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2 *
                  Real.exp (2 * M_c * |τ| * |t0|))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgron hC_IH_nn)
                  (by dsimp only [ρ_t]; positivity)
            _ = _ := by ring
        have hint_rhs : Integrable (fun t0 : ℝ =>
            (C_IH * hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) *
              (ρ_t t0 * Real.exp (2 * M_c * |τ| * |t0|))) volume := by
          have hpos : Integrable (fun t0 : ℝ => ρ_t t0 * Real.exp ((2 * M_c * |τ|) * t0)) volume := by
            have h1 : (fun t0 : ℝ => ρ_t t0 * Real.exp ((2 * M_c * |τ|) * t0)) =
                fun t0 => Real.sqrt (2 * g / Real.pi) *
                  Real.exp (-((2 * g) * t0 ^ 2) + (2 * M_c * |τ|) * t0 + 0) := by
              funext t0; dsimp only [ρ_t]; rw [add_zero, Real.exp_add]; ring
            rw [h1]
            exact (d3_integrable_exp_quad (mul_pos two_pos hg) _ 0).const_mul _
          have hneg : Integrable (fun t0 : ℝ => ρ_t t0 * Real.exp ((-(2 * M_c * |τ|)) * t0)) volume := by
            have h1 : (fun t0 : ℝ => ρ_t t0 * Real.exp ((-(2 * M_c * |τ|)) * t0)) =
                fun t0 => Real.sqrt (2 * g / Real.pi) *
                  Real.exp (-((2 * g) * t0 ^ 2) + (-(2 * M_c * |τ|)) * t0 + 0) := by
              funext t0; dsimp only [ρ_t]; rw [add_zero, Real.exp_add]; ring
            rw [h1]
            exact (d3_integrable_exp_quad (mul_pos two_pos hg) _ 0).const_mul _
          have habs : Integrable (fun t0 : ℝ => ρ_t t0 * Real.exp (2 * M_c * |τ| * |t0|)) volume := by
            refine (hpos.add hneg).mono' ?_ (Filter.Eventually.of_forall fun t0 => ?_)
            · exact ((continuous_const.mul (Real.continuous_exp.comp
                (((continuous_pow 2).const_mul (2 * g)).neg))).mul
                (Real.continuous_exp.comp (continuous_abs.const_mul (2 * M_c * |τ|)))).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (by dsimp only [ρ_t]; positivity)]
              have hle : Real.exp (2 * M_c * |τ| * |t0|) ≤
                  Real.exp (2 * M_c * |τ| * t0) + Real.exp (-(2 * M_c * |τ|) * t0) := by
                rcases le_total 0 t0 with ht | ht
                · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * M_c * |τ|) * t0)]
                · rw [abs_of_nonpos ht]; have : 2 * M_c * |τ| * (-t0) = (-(2 * M_c * |τ|)) * t0 := by ring
                  rw [this]; linarith [Real.exp_pos (2 * M_c * |τ| * t0)]
              have hρ_nn : 0 ≤ ρ_t t0 := by dsimp only [ρ_t]; positivity
              have hm := mul_le_mul_of_nonneg_left hle hρ_nn
              dsimp only [Pi.add_apply]; linarith
          exact habs.const_mul _
        calc (∫ t0 : ℝ, ∫ yt : Fin m → ℝ, ρ_t t0 * (Real.exp (-(2 * τ * yt r')) *
                hsNorm ((Φ * rot t0) * d3_seqKraus g Us' lams' yt) ^ 2))
            ≤ ∫ t0 : ℝ, (C_IH * hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) *
                (ρ_t t0 * Real.exp (2 * M_c * |τ| * |t0|)) :=
              integral_mono hint_swap.integral_prod_right hint_rhs hpt_t0
          _ = (C_IH * hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) *
                ∫ t0 : ℝ, ρ_t t0 * Real.exp ((2 * M_c * |τ|) * |t0|) := by
              rw [integral_const_mul]
          _ ≤ (C_IH * hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2) *
                (2 * Real.exp ((2 * M_c * |τ|) ^ 2 / (8 * g))) :=
              mul_le_mul_of_nonneg_left
                (d3_gauss_abs_moment_le hg (by positivity))
                (mul_nonneg hC_IH_nn (sq_nonneg _))
          _ = Real.exp (2 * g * τ ^ 2) *
                (2 * Real.exp (M_c ^ 2 * τ ^ 2 / (2 * g))) ^ (r'.succ : ℕ) *
                hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • Dr)) ^ 2 := by
              rw [Fin.val_succ, pow_succ]
              have hexp_eq : (2 * M_c * |τ|) ^ 2 / (8 * g) = M_c ^ 2 * τ ^ 2 / (2 * g) := by
                have hsq : |τ| ^ 2 = τ ^ 2 := sq_abs τ
                calc (2 * M_c * |τ|) ^ 2 / (8 * g) = 4 * M_c ^ 2 * |τ| ^ 2 / (8 * g) := by ring
                  _ = 4 * M_c ^ 2 * τ ^ 2 / (8 * g) := by rw [hsq]
                  _ = M_c ^ 2 * τ ^ 2 / (2 * g) := by field_simp [hg.ne']; ring
              rw [hexp_eq]; ring

/-! ### Multi-arm lifting on `geom.Uplus` and continuous Gaussian instrument contractivity -/

/-- Lift a single-arm `Uplus i` matrix to the full lattice `Config Λ d`. -/
noncomputable def d3_liftPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (M : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  armEmbedPlus geom (s8_singleArmKron (fun l => Config (geom.Uplus l) d) i M)

lemma d3_singleArmKron_mul {p : ℕ} {α : Fin p → Type*} [∀ l, Fintype (α l)] [∀ l, DecidableEq (α l)]
    (i : Fin p) (A B : Matrix (α i) (α i) ℂ) :
    s8_singleArmKron α i (A * B) = s8_singleArmKron α i A * s8_singleArmKron α i B := by
  unfold s8_singleArmKron
  rw [kronPi_mul]
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma d3_liftPlus_one {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) :
    d3_liftPlus geom i (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) = 1 := by
  unfold d3_liftPlus
  rw [s8_singleArmKron_one, s8_armEmbedPlus_one]

lemma d3_liftPlus_mul {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (A B : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) :
    d3_liftPlus geom i (A * B) = d3_liftPlus geom i A * d3_liftPlus geom i B := by
  unfold d3_liftPlus
  rw [d3_singleArmKron_mul, s8_armEmbedPlus_mul]

lemma d3_liftPlus_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (A : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) :
    d3_liftPlus geom i Aᴴ = (d3_liftPlus geom i A)ᴴ := by
  unfold d3_liftPlus
  rw [← s8_singleArmKron_conjTranspose, s8_armEmbedPlus_conjTranspose]

lemma d3_liftPlus_ud {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (U : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (f : Config (geom.Uplus i) d → ℝ) :
    d3_liftPlus geom i (s8_ud U f) =
      s8_ud (d3_liftPlus geom i U) (fun c : Config Λ d => f (((s8_cfgEquivPlus geom).symm c).1 i)) := by
  unfold d3_liftPlus s8_ud
  rw [d3_singleArmKron_mul, d3_singleArmKron_mul, ← s8_singleArmKron_conjTranspose,
    s8_armEmbedPlus_mul, s8_armEmbedPlus_mul, s8_armEmbedPlus_conjTranspose]
  congr 2
  have hdiag : s8_singleArmKron (fun l => Config (geom.Uplus l) d) i
      (diagonal fun q => ((f q : ℝ) : ℂ)) =
      diagonal (fun z : ∀ l : Fin p, Config (geom.Uplus l) d => ((f (z i) : ℝ) : ℂ)) := by
    ext x y
    unfold s8_singleArmKron kronPi
    by_cases hxy : x = y
    · subst hxy
      rw [diagonal_apply_eq]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [diagonal_apply_ne _ hxy]
      have hex : ∃ j : Fin p, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hji, one_apply, hj]
  rw [hdiag, s8_armEmbedPlus_diagonal]

lemma d3_liftPlus_gaussKraus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) (g : ℝ)
    (U : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (lam : Config (geom.Uplus i) d → ℝ) (y : ℝ) :
    d3_liftPlus geom i (d3_gaussKraus g U lam y) =
      d3_gaussKraus g (d3_liftPlus geom i U)
        (fun c : Config Λ d => lam (((s8_cfgEquivPlus geom).symm c).1 i)) y :=
  d3_liftPlus_ud geom i U _

lemma d3_liftPlus_seqKraus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) (g : ℝ) :
    ∀ {m : ℕ}
      (Us : Fin m → Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
      (lams : Fin m → Config (geom.Uplus i) d → ℝ) (y : Fin m → ℝ),
      d3_liftPlus geom i (d3_seqKraus g Us lams y) =
        d3_seqKraus g (fun j => d3_liftPlus geom i (Us j))
          (fun j c => lams j (((s8_cfgEquivPlus geom).symm c).1 i)) y
  | 0, _, _, _ => d3_liftPlus_one geom i
  | _ + 1, Us, lams, y => by
      simp only [d3_seqKraus]
      rw [d3_liftPlus_mul, d3_liftPlus_gaussKraus, d3_liftPlus_seqKraus]

/-- Multi-arm sequential Kraus completeness: `∫_{ℝ^{pk}} K_tot(y) K_tot(y)ᴴ dy = 1`. -/
lemma d3_armSeqKraus_complete {D d p k : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {g : ℝ} (hg : 0 < g)
    (Us : ∀ i : Fin p, Fin k → Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (hU1 : ∀ i r, Us i r * (Us i r)ᴴ = 1) (hU2 : ∀ i r, (Us i r)ᴴ * Us i r = 1)
    (lams : ∀ i : Fin p, Fin k → Config (geom.Uplus i) d → ℝ) :
    let K_tot : (Fin p → Fin k → ℝ) → Matrix (Config Λ d) (Config Λ d) ℂ :=
      fun y => armEmbedPlus geom (kronPi fun i => d3_seqKraus g (Us i) (lams i) (y i))
    s8_matIntegral volume (fun y : Fin p → Fin k → ℝ => K_tot y * (K_tot y)ᴴ) = 1 := by
  intro K_tot
  let M_i (i : Fin p) (yi : Fin k → ℝ) :
      Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
    d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ
  have hK_eq : ∀ y : Fin p → Fin k → ℝ,
      K_tot y * (K_tot y)ᴴ = armEmbedPlus geom (kronPi fun i => M_i i (y i)) := fun y => by
    dsimp only [K_tot, M_i]
    rw [s8_armEmbedPlus_conjTranspose, kronPi_conjTranspose, ← s8_armEmbedPlus_mul, kronPi_mul]
  simp_rw [hK_eq]
  have hint_kron : ∀ x z, Integrable (fun y : Fin p → Fin k → ℝ =>
      kronPi (fun i => M_i i (y i)) x z) volume := fun x z => by
    simp only [kronPi]
    exact d3_integrable_fin_prod_complex (fun i yi => M_i i yi (x i) (z i)) fun i => by
      simpa using d3_seqKraus_prod_entry_integrable hg (Us i) (hU1 i) (hU2 i) (lams i) (fun _ => 0) (x i) (z i)
  let L_emb : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
      (∀ i : Fin p, Config (geom.Uplus i) d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
    { toFun := armEmbedPlus geom
      map_add' := s8_armEmbedPlus_add geom
      map_smul' := s8_armEmbedPlus_smul geom }
  have hlin := (s8_matIntegral_linear volume L_emb
    (fun y : Fin p → Fin k → ℝ => kronPi fun i => M_i i (y i)) hint_kron).2
  have hinner : s8_matIntegral volume (fun y : Fin p → Fin k → ℝ => kronPi fun i => M_i i (y i)) = 1 := by
    ext x z
    unfold s8_matIntegral
    simp only [of_apply, kronPi]
    rw [d3_integral_fin_prod_complex (fun i yi => M_i i yi (x i) (z i))]
    have h1 : ∀ i : Fin p, (∫ yi : Fin k → ℝ, M_i i yi (x i) (z i)) = (1 : Matrix _ _ ℂ) (x i) (z i) := fun i => by
      have h := congrFun (congrFun (d3_seqKraus_complete hg (Us i) (hU1 i) (hU2 i) (lams i)) (x i)) (z i)
      simpa only [s8_matIntegral, of_apply, M_i] using h
    simp_rw [h1]
    have h2 := congrFun (congrFun (kronPi_one (p := p) (α := fun i => Config (geom.Uplus i) d)) x) z
    simpa only [kronPi] using h2
  dsimp only [L_emb, LinearMap.coe_mk, AddHom.coe_mk] at hlin
  rw [← hlin, hinner, s8_armEmbedPlus_one]

/-- Multi-arm sequential Gaussian moment bound for arm `i₀` and reading `r₀`. -/
lemma d3_armSeqKraus_moment_bound {D d p k : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {g M_c τ : ℝ} (hg : 0 < g) (hMc : 0 ≤ M_c)
    (Us : ∀ i : Fin p, Fin k → Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (hU1 : ∀ i r, Us i r * (Us i r)ᴴ = 1) (hU2 : ∀ i r, (Us i r)ᴴ * Us i r = 1)
    (lams : ∀ i : Fin p, Fin k → Config (geom.Uplus i) d → ℝ)
    (D_loc : Fin p → Fin k → Matrix (Config Λ d) (Config Λ d) ℂ)
    (hD_eq : ∀ i r, D_loc i r = d3_liftPlus geom i (s8_ud (Us i r) (lams i r)))
    (hcomm : ∀ i r r', opNorm (hermPart (Complex.I •
      (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc i r) * D_loc i r' *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i r)))) ≤ M_c * |τ|)
    (Φ : Matrix (Config Λ d) (Config Λ d) ℂ) (i₀ : Fin p) (r₀ : Fin k) :
    let K_tot : (Fin p → Fin k → ℝ) → Matrix (Config Λ d) (Config Λ d) ℂ :=
      fun y => armEmbedPlus geom (kronPi fun i => d3_seqKraus g (Us i) (lams i) (y i))
    Integrable (fun y : Fin p → Fin k → ℝ => Real.exp (-(2 * τ * y i₀ r₀)) * hsNorm (Φ * K_tot y) ^ 2) volume ∧
    (∫ y : Fin p → Fin k → ℝ, Real.exp (-(2 * τ * y i₀ r₀)) * hsNorm (Φ * K_tot y) ^ 2) ≤
      Real.exp (2 * g * τ ^ 2) * (2 * Real.exp (M_c ^ 2 * τ ^ 2 / (2 * g))) ^ (r₀ : ℕ) *
        hsNorm (Φ * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc i₀ r₀)) ^ 2 := by
  intro K_tot
  let M_i (i : Fin p) (yi : Fin k → ℝ) :
      Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
    d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ
  let w_i (i : Fin p) (yi : Fin k → ℝ) : ℝ := if i = i₀ then Real.exp (-(2 * τ * yi r₀)) else 1
  let F_y (y : Fin p → Fin k → ℝ) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    (((Real.exp (-(2 * τ * y i₀ r₀)) : ℝ) : ℂ)) • (K_tot y * (K_tot y)ᴴ)
  have hF_eq : ∀ y : Fin p → Fin k → ℝ,
      F_y y = armEmbedPlus geom (kronPi fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i)) := fun y => by
    dsimp only [F_y, K_tot, M_i, w_i]
    rw [s8_armEmbedPlus_conjTranspose, kronPi_conjTranspose, ← s8_armEmbedPlus_mul, kronPi_mul,
      ← s8_armEmbedPlus_smul]
    congr 1; ext x z
    simp only [Matrix.smul_apply, smul_eq_mul, kronPi]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hint_kron : ∀ x z, Integrable (fun y : Fin p → Fin k → ℝ =>
      kronPi (fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i)) x z) volume := fun x z => by
    simp only [kronPi]
    refine d3_integrable_fin_prod_complex
      (fun i yi => (((w_i i yi : ℝ) : ℂ) • M_i i yi) (x i) (z i)) fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      let b : Fin k → ℝ := fun r => if r = r₀ then -(2 * τ) else 0
      have hb : ∀ yi : Fin k → ℝ, (((w_i i yi : ℝ) : ℂ) • M_i i yi) (x i) (z i) =
          (((∏ r : Fin k, Real.exp (b r * yi r)) : ℝ) : ℂ) * M_i i yi (x i) (z i) := fun yi => by
        simp only [w_i, ite_true, Matrix.smul_apply, smul_eq_mul]
        congr 2; rw [Finset.prod_eq_single r₀]
        · simp [b]
        · intro r _ hr; simp [b, hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      simp_rw [hb]
      exact d3_seqKraus_prod_entry_integrable hg (Us i) (hU1 i) (hU2 i) (lams i) b (x i) (z i)
    · have h1 : ∀ yi : Fin k → ℝ, (((w_i i yi : ℝ) : ℂ) • M_i i yi) (x i) (z i) =
          M_i i yi (x i) (z i) := fun yi => by simp [w_i, hi]
      simp_rw [h1]
      simpa using d3_seqKraus_prod_entry_integrable hg (Us i) (hU1 i) (hU2 i) (lams i) (fun _ => 0) (x i) (z i)
  let L_emb : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
      (∀ i : Fin p, Config (geom.Uplus i) d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
    { toFun := armEmbedPlus geom
      map_add' := s8_armEmbedPlus_add geom
      map_smul' := s8_armEmbedPlus_smul geom }
  have hlin_emb := s8_matIntegral_linear volume L_emb
    (fun y : Fin p → Fin k → ℝ => kronPi fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i)) hint_kron
  have hF_int : ∀ a b, Integrable (fun y : Fin p → Fin k → ℝ => F_y y a b) volume := fun a b => by
    simp_rw [hF_eq]; exact hlin_emb.1 a b
  have hhs_trace : ∀ (A B : Matrix (Config Λ d) (Config Λ d) ℂ),
      hsNorm (A * B) ^ 2 = (Aᴴ * A * (B * Bᴴ)).trace.re := fun A B => by
    rw [s8_hsNorm_sq]
    apply congrArg Complex.re
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Bᴴ]
    simp only [Matrix.mul_assoc]
  have hpt : (fun y : Fin p → Fin k → ℝ => Real.exp (-(2 * τ * y i₀ r₀)) * hsNorm (Φ * K_tot y) ^ 2) =
      fun y => (Φᴴ * Φ * F_y y).trace.re := by
    funext y; rw [hhs_trace]; dsimp only [F_y]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have ⟨hLHS_int, hLHS_eq⟩ := d3_integral_trace_re_mul_left volume (Φᴴ * Φ) F_y hF_int
  rw [hpt]
  refine ⟨hLHS_int, ?_⟩
  rw [hLHS_eq]
  -- Collapse `s8_matIntegral volume F_y` to arm `i₀`
  let F_arm (yi : Fin k → ℝ) : Matrix (Config Λ d) (Config Λ d) ℂ :=
    (((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ)) •
      (d3_liftPlus geom i₀ (d3_seqKraus g (Us i₀) (lams i₀) yi) *
       (d3_liftPlus geom i₀ (d3_seqKraus g (Us i₀) (lams i₀) yi))ᴴ)
  have hFy_collapse : s8_matIntegral volume F_y = s8_matIntegral volume F_arm := by
    have h1 : s8_matIntegral volume F_y =
        armEmbedPlus geom (s8_matIntegral volume (fun y : Fin p → Fin k → ℝ =>
          kronPi fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i))) := by
      rw [show F_y = fun y => L_emb (kronPi fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i)) from funext hF_eq]
      exact hlin_emb.2.symm
    let G0 : Matrix (Config (geom.Uplus i₀) d) (Config (geom.Uplus i₀) d) ℂ :=
      s8_matIntegral volume (fun yi : Fin k → ℝ =>
        ((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ) • M_i i₀ yi)
    have h2 : s8_matIntegral volume (fun y : Fin p → Fin k → ℝ =>
          kronPi fun i => ((w_i i (y i) : ℝ) : ℂ) • M_i i (y i)) =
        s8_singleArmKron (fun l => Config (geom.Uplus l) d) i₀ G0 := by
      ext x z
      unfold s8_matIntegral s8_singleArmKron
      simp only [of_apply, kronPi]
      rw [d3_integral_fin_prod_complex (fun i yi => (((w_i i yi : ℝ) : ℂ) • M_i i yi) (x i) (z i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [w_i, ite_true, dite_true, G0, s8_matIntegral, of_apply]
      · simp only [w_i, hi, ite_false, dite_false, Complex.ofReal_one, one_smul]
        have h := congrFun (congrFun (d3_seqKraus_complete hg (Us i) (hU1 i) (hU2 i) (lams i)) (x i)) (z i)
        simpa only [s8_matIntegral, of_apply, M_i] using h
    rw [h1, h2]
    let L_lift : Matrix (Config (geom.Uplus i₀) d) (Config (geom.Uplus i₀) d) ℂ →ₗ[ℂ]
        Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := d3_liftPlus geom i₀
        map_add' := fun X Y => by
          unfold d3_liftPlus
          rw [s8_singleArmKron_add, s8_armEmbedPlus_add]
        map_smul' := fun c X => by
          unfold d3_liftPlus
          rw [← s8_singleArmKron_smul, s8_armEmbedPlus_smul]; rfl }
    have hG0_int : ∀ a b, Integrable (fun yi : Fin k → ℝ =>
        (((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ) • M_i i₀ yi) a b) volume := fun a b => by
      let b' : Fin k → ℝ := fun r => if r = r₀ then -(2 * τ) else 0
      have hb : ∀ yi : Fin k → ℝ, (((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ) • M_i i₀ yi) a b =
          (((∏ r : Fin k, Real.exp (b' r * yi r)) : ℝ) : ℂ) * M_i i₀ yi a b := fun yi => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        congr 2; rw [Finset.prod_eq_single r₀]
        · simp [b']
        · intro r _ hr; simp [b', hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      simp_rw [hb]
      exact d3_seqKraus_prod_entry_integrable hg (Us i₀) (hU1 i₀) (hU2 i₀) (lams i₀) b' a b
    have hlinL := (s8_matIntegral_linear volume L_lift
      (fun yi : Fin k → ℝ => ((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ) • M_i i₀ yi) hG0_int).2
    change L_lift G0 = s8_matIntegral volume F_arm
    rw [hlinL]
    congr 1; funext yi
    rw [map_smul]
    dsimp only [L_lift, LinearMap.coe_mk, AddHom.coe_mk, F_arm, M_i]
    rw [d3_liftPlus_mul, d3_liftPlus_conjTranspose]
  -- Apply `d3_seqKraus_moment_bound` on `Config Λ d`
  let Us_lift : Fin k → Matrix (Config Λ d) (Config Λ d) ℂ := fun r => d3_liftPlus geom i₀ (Us i₀ r)
  let lams_lift : Fin k → Config Λ d → ℝ := fun r c => lams i₀ r (((s8_cfgEquivPlus geom).symm c).1 i₀)
  have hUl1 : ∀ r, Us_lift r * (Us_lift r)ᴴ = 1 := fun r => by
    dsimp only [Us_lift]; rw [← d3_liftPlus_conjTranspose, ← d3_liftPlus_mul, hU1 i₀ r, d3_liftPlus_one]
  have hUl2 : ∀ r, (Us_lift r)ᴴ * Us_lift r = 1 := fun r => by
    dsimp only [Us_lift]; rw [← d3_liftPlus_conjTranspose, ← d3_liftPlus_mul, hU2 i₀ r, d3_liftPlus_one]
  have hD_lift : ∀ r, s8_ud (Us_lift r) (lams_lift r) = D_loc i₀ r := fun r => by
    rw [hD_eq i₀ r, d3_liftPlus_ud]
  have hFarm_eq : ∀ yi : Fin k → ℝ,
      F_arm yi = (((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ)) •
        (d3_seqKraus g Us_lift lams_lift yi * (d3_seqKraus g Us_lift lams_lift yi)ᴴ) := fun yi => by
    dsimp only [F_arm]; rw [d3_liftPlus_seqKraus]
  have hFarm_int : ∀ a b, Integrable (fun yi : Fin k → ℝ => F_arm yi a b) volume := fun a b => by
    simp_rw [hFarm_eq]
    let b' : Fin k → ℝ := fun r => if r = r₀ then -(2 * τ) else 0
    have hb : ∀ yi : Fin k → ℝ,
        ((((Real.exp (-(2 * τ * yi r₀)) : ℝ) : ℂ)) •
          (d3_seqKraus g Us_lift lams_lift yi * (d3_seqKraus g Us_lift lams_lift yi)ᴴ)) a b =
        (((∏ r : Fin k, Real.exp (b' r * yi r)) : ℝ) : ℂ) *
          (d3_seqKraus g Us_lift lams_lift yi * (d3_seqKraus g Us_lift lams_lift yi)ᴴ) a b := fun yi => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      congr 2; rw [Finset.prod_eq_single r₀]
      · simp [b']
      · intro r _ hr; simp [b', hr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    simp_rw [hb]
    exact d3_seqKraus_prod_entry_integrable hg Us_lift hUl1 hUl2 lams_lift b' a b
  have hRHS_eq : (Φᴴ * Φ * s8_matIntegral volume F_arm).trace.re =
      ∫ yi : Fin k → ℝ, Real.exp (-(2 * τ * yi r₀)) * hsNorm (Φ * d3_seqKraus g Us_lift lams_lift yi) ^ 2 := by
    rw [← (d3_integral_trace_re_mul_left volume (Φᴴ * Φ) F_arm hFarm_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun yi => ?_)
    dsimp only
    rw [hFarm_eq yi, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hhs_trace]
  rw [hFy_collapse, hRHS_eq]
  have hbd := d3_seqKraus_moment_bound hg hMc Us_lift hUl1 hUl2 lams_lift
    (fun j r => by rw [hD_lift j, hD_lift r]; exact hcomm i₀ r j) Φ r₀
  rwa [hD_lift r₀] at hbd

/-- Continuity of `traceNorm` on finite-dimensional matrices. -/
lemma d3_continuous_traceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (traceNorm (n := n)) := by
  rw [Metric.continuous_iff]
  intro M ε hε
  let C_card : ℝ := (Fintype.card n : ℝ) + 1
  have hC_pos : 0 < C_card := by positivity
  refine ⟨ε / C_card, by positivity, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hdiff : |traceNorm N - traceNorm M| ≤ traceNorm (N - M) := by
    have h1 : traceNorm N ≤ traceNorm (N - M) + traceNorm M := by
      simpa [sub_add_cancel] using s8_traceNorm_triangle (N - M) M
    have h2 : traceNorm M ≤ traceNorm (M - N) + traceNorm N := by
      simpa [sub_add_cancel] using s8_traceNorm_triangle (M - N) N
    have hsym : traceNorm (M - N) = traceNorm (N - M) := by
      rw [← neg_sub N M, s8_traceNorm_neg]
    rw [abs_le]; constructor <;> linarith
  have hdist : opNorm (N - M) = dist N M := (dist_eq_norm N M).symm
  calc |traceNorm N - traceNorm M| ≤ traceNorm (N - M) := hdiff
    _ ≤ (Fintype.card n : ℝ) * opNorm (N - M) := s8_traceNorm_le_card_opNorm _
    _ ≤ C_card * dist N M := by
        rw [hdist]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_card]; linarith) dist_nonneg
    _ < C_card * (ε / C_card) := mul_lt_mul_of_pos_left hN hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Continuous Gaussian reference-arm instrument trace-norm contraction on doubled `Uplus`. -/
lemma d3_gauss_instrument_traceNorm_int_le {D d p k : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {g : ℝ} (hg : 0 < g)
    (Us : ∀ i : Fin p, Fin k → Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (hU1 : ∀ i r, Us i r * (Us i r)ᴴ = 1) (hU2 : ∀ i r, (Us i r)ᴴ * Us i r = 1)
    (lams : ∀ i : Fin p, Fin k → Config (geom.Uplus i) d → ℝ)
    {Δ : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ}
    (hΔ : Δ.IsHermitian) :
    let K_doub : (Fin p → Fin k → ℝ) →
        Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
               (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
      fun y => kronPi fun i =>
        (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
          (d3_seqKraus g (Us i) (lams i) (y i))ᵀ
    Integrable (fun y : Fin p → Fin k → ℝ =>
      traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ))) volume ∧
    (∫ y : Fin p → Fin k → ℝ,
      traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ))) ≤ traceNorm Δ := by
  intro K_doub
  obtain ⟨P, N, hP_psd, hN_psd, hΔ_eq, hPN_tr⟩ := s8_hermitian_posNeg_decomp hΔ
  have hKd_sq : ∀ y : Fin p → Fin k → ℝ,
      (K_doub y)ᴴ * K_doub y = kronPi fun i =>
        (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
          (d3_seqKraus g (Us i) (lams i) (y i) * (d3_seqKraus g (Us i) (lams i) (y i))ᴴ)ᵀ := fun y => by
    dsimp only [K_doub]
    rw [kronPi_conjTranspose, kronPi_mul]
    congr 1; funext i
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    have hct : ((d3_seqKraus g (Us i) (lams i) (y i))ᵀ)ᴴ =
        ((d3_seqKraus g (Us i) (lams i) (y i))ᴴ)ᵀ := by
      ext a b; simp [conjTranspose_apply, transpose_apply]
    rw [hct, ← transpose_mul]
  have hKd_int : ∀ x z, Integrable (fun y : Fin p → Fin k → ℝ =>
      ((K_doub y)ᴴ * K_doub y) x z) volume := fun x z => by
    simp_rw [hKd_sq]
    simp only [kronPi, kroneckerMap_apply, transpose_apply]
    refine d3_integrable_fin_prod_complex
      (fun i yi => (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) (x i).1 (z i).1 *
        (d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ) (z i).2 (x i).2)
      fun i => ?_
    have hi : Integrable (fun yi : Fin k → ℝ =>
        (d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ) (z i).2 (x i).2) volume := by
      simpa using d3_seqKraus_prod_entry_integrable hg (Us i) (hU1 i) (hU2 i) (lams i)
        (fun _ => 0) (z i).2 (x i).2
    exact hi.const_mul _
  have hKd_complete : s8_matIntegral volume (fun y : Fin p → Fin k → ℝ => (K_doub y)ᴴ * K_doub y) = 1 := by
    ext x z
    unfold s8_matIntegral
    simp only [of_apply]
    simp_rw [hKd_sq]
    simp only [kronPi, kroneckerMap_apply, transpose_apply]
    rw [d3_integral_fin_prod_complex (fun i yi =>
      (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) (x i).1 (z i).1 *
        (d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ) (z i).2 (x i).2)]
    have h1 : ∀ i : Fin p,
        (∫ yi : Fin k → ℝ, (1 : Matrix _ _ ℂ) (x i).1 (z i).1 *
          (d3_seqKraus g (Us i) (lams i) yi * (d3_seqKraus g (Us i) (lams i) yi)ᴴ) (z i).2 (x i).2) =
        (1 : Matrix (Config (geom.Uplus i) d × Config (geom.Uplus i) d) _ ℂ) (x i) (z i) := fun i => by
      rw [integral_const_mul]
      have hc := congrFun (congrFun (d3_seqKraus_complete hg (Us i) (hU1 i) (hU2 i) (lams i)) (z i).2) (x i).2
      simp only [s8_matIntegral, of_apply] at hc
      rw [hc]
      by_cases h1 : (x i).1 = (z i).1 <;> by_cases h2 : (x i).2 = (z i).2
      · have hxz : x i = z i := Prod.ext h1 h2
        rw [one_apply, one_apply, one_apply, if_pos h1, if_pos h2.symm, if_pos hxz, mul_one]
      · have hxz : x i ≠ z i := fun h => h2 (congrArg Prod.snd h)
        rw [one_apply, one_apply, one_apply, if_pos h1, if_neg (Ne.symm h2), if_neg hxz, mul_zero]
      · have hxz : x i ≠ z i := fun h => h1 (congrArg Prod.fst h)
        rw [one_apply, one_apply, one_apply, if_neg h1, if_neg hxz, zero_mul]
      · have hxz : x i ≠ z i := fun h => h1 (congrArg Prod.fst h)
        rw [one_apply, one_apply, one_apply, if_neg h1, if_neg hxz, zero_mul]
    simp_rw [h1]
    have h2 := congrFun (congrFun (kronPi_one (p := p)
      (α := fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d)) x) z
    simpa only [kronPi] using h2
  have htr_int : ∀ X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
      (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ,
      Integrable (fun y : Fin p → Fin k → ℝ =>
        (s8_traceDoubledPlusToU geom (K_doub y * X * (K_doub y)ᴴ)).trace.re) volume ∧
      (∫ y : Fin p → Fin k → ℝ,
        (s8_traceDoubledPlusToU geom (K_doub y * X * (K_doub y)ᴴ)).trace.re) = X.trace.re := by
    intro X
    have hrew : (fun y : Fin p → Fin k → ℝ =>
        (s8_traceDoubledPlusToU geom (K_doub y * X * (K_doub y)ᴴ)).trace.re) =
        fun y => (((K_doub y)ᴴ * K_doub y) * X).trace.re := by
      funext y; apply congrArg Complex.re
      rw [s8_traceDoubledPlusToU_trace, trace_mul_cycle]
    rw [hrew]
    have ⟨hi, heq⟩ := d3_integral_trace_re_mul_right volume X (fun y => (K_doub y)ᴴ * K_doub y) hKd_int
    refine ⟨hi, ?_⟩
    rw [heq, hKd_complete, Matrix.one_mul]
  have hpt_le : ∀ y : Fin p → Fin k → ℝ,
      traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ)) ≤
      (s8_traceDoubledPlusToU geom (K_doub y * P * (K_doub y)ᴴ)).trace.re +
      (s8_traceDoubledPlusToU geom (K_doub y * N * (K_doub y)ᴴ)).trace.re := fun y => by
    rw [hΔ_eq, Matrix.mul_sub, Matrix.sub_mul, s8_traceDoubledPlusToU_sub]
    exact s8_traceNorm_sub_posSemidef_le
      (s8_traceDoubledPlusToU_posSemidef geom (hP_psd.mul_mul_conjTranspose_same (K_doub y)))
      (s8_traceDoubledPlusToU_posSemidef geom (hN_psd.mul_mul_conjTranspose_same (K_doub y)))
  have hcont_tn : Continuous (fun y : Fin p → Fin k → ℝ =>
      traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ))) := by
    have hK_cont : Continuous K_doub := by
      refine continuous_matrix fun x z => ?_
      refine continuous_finsetProd _ fun i _ => continuous_const.mul ?_
      exact ((d3_seqKraus_continuous g (Us i) (lams i)).comp (continuous_apply i)).matrix_elem (z i).2 (x i).2
    let L_tr : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
        (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ →ₗ[ℂ]
        Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ :=
      { toFun := s8_traceDoubledPlusToU geom
        map_add' := s8_traceDoubledPlusToU_add geom
        map_smul' := fun c M => by
          ext a b
          change (∑ rest, (c • M) ((s8_doubledPlusToUEquiv geom) (a, rest))
            ((s8_doubledPlusToUEquiv geom) (b, rest))) =
            c * (∑ rest, M ((s8_doubledPlusToUEquiv geom) (a, rest))
              ((s8_doubledPlusToUEquiv geom) (b, rest)))
          simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] }
    have htr_cont : Continuous (fun y => s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ)) :=
      L_tr.toContinuousLinearMap.continuous.comp ((hK_cont.mul continuous_const).mul hK_cont.matrix_conjTranspose)
    exact d3_continuous_traceNorm.comp htr_cont
  have hint_lhs : Integrable (fun y : Fin p → Fin k → ℝ =>
      traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ))) volume :=
    ((htr_int P).1.add (htr_int N).1).mono' hcont_tn.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (s8_traceNorm_nonneg _)]; exact hpt_le y)
  refine ⟨hint_lhs, ?_⟩
  calc (∫ y, traceNorm (s8_traceDoubledPlusToU geom (K_doub y * Δ * (K_doub y)ᴴ)))
      ≤ ∫ y, ((s8_traceDoubledPlusToU geom (K_doub y * P * (K_doub y)ᴴ)).trace.re +
              (s8_traceDoubledPlusToU geom (K_doub y * N * (K_doub y)ᴴ)).trace.re) :=
        integral_mono hint_lhs ((htr_int P).1.add (htr_int N).1) hpt_le
    _ = (∫ y, (s8_traceDoubledPlusToU geom (K_doub y * P * (K_doub y)ᴴ)).trace.re) +
        (∫ y, (s8_traceDoubledPlusToU geom (K_doub y * N * (K_doub y)ᴴ)).trace.re) :=
        integral_add (htr_int P).1 (htr_int N).1
    _ = P.trace.re + N.trace.re := by rw [(htr_int P).2, (htr_int N).2]
    _ = traceNorm Δ := hPN_tr

end D3Seq

end ThermalTriviality
