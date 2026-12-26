-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Proofs.Arithmetic
public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Proofs.WitnessAndDuality
public import ThermalTriviality.Proofs.SwapBranch
public import ThermalTriviality.Proofs.SingleBlock
public import ThermalTriviality.Proofs.BarrierB5

/-!
# WP7 — Remaining Barrier Fragments

Unconditional proofs (plus `[CSW12]` for Barrier B3's CMI equality) for:
* **Proposition 9.11 (Barrier B5):** sum of product weights as a product weight with a cat-state
  (`GHZ_p`) resource, parts (a) and (b).
* **Proposition 9.13(a) (Barrier B9a):** recovered labels preserve the unlabelled law and achieve
  conditional independence `(M₁ M₂) ⊥ (N₁ N₂) | (L₁, L₂)`, while `I(L₂ : M₁ | M₂ N₁ N₂ L₁)` jumps
  from `0` to `log 2`.
* **Proposition 9.13(c) Corollary 9.7 remark:** behavior of the postselection penalty
  `-log q + p h₂(q) / q` as `q ↓ 0`, quantitative lower bound `≥ 1 - q > 0` on `(0, 1)`, and
  vanishing as `q ↑ 1`.
* **Barrier B3 CMI + antisymmetric swap/extension obstruction** from `[CSW12]`.
* **Remark B.3(2):** single-site flag-flip relative-entropy check (`π = 1 / (1 + e^{1/2})`, `m ≥ 2`)
  excluding the flag construction as a fixed-`(β, J)` local Gibbs marginal for large `m`.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-! ### Proposition 9.13(a) (Barrier B9a): recovered labels -/

section BarrierB9a

private lemma negMulLog_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]; ring

private lemma negMulLog_quarter : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow]
  push_cast; ring

private lemma negMulLog_eighth : Real.negMulLog (1 / 8 : ℝ) = (3 / 8 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog, show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow]
  push_cast; ring

private lemma negMulLog_sixteenth : Real.negMulLog (1 / 16 : ℝ) = (1 / 4 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog, show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv,
    Real.log_pow]
  push_cast; ring

/-- Proposition 9.13(a): regenerating `N₁ = N₂ = Z'` from a fresh fair bit preserves the unlabelled
law of `(M₁, M₂, N₁, N₂)`, makes `(M₁, M₂) ⊥ (N₁, N₂) | (L₁, L₂)`, and causes
`I(L₂ : M₁ | M₂, N₁, N₂, L₁)` to jump from `0` to `log 2`. -/
theorem prop_9_13_a_proof :
    (∀ m1 m2 n1 n2 : Bool,
      (∑ l1 : Bool, ∑ l2 : Bool, recoveredBefore (m1, m2, n1, n2, l1, l2)) =
      (∑ l1 : Bool, ∑ l2 : Bool, recoveredAfter (m1, m2, n1, n2, l1, l2))) ∧
    (classicalCMI (fun t : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) =>
      recoveredAfter (t.1.1, t.1.2, t.2.2.1, t.2.2.2, t.2.1.1, t.2.1.2)) = 0) ∧
    (classicalCMI (fun t : Bool × (Bool × Bool × Bool × Bool) × Bool =>
      recoveredBefore (t.2.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2, t.1)) = 0) ∧
    (classicalCMI (fun t : Bool × (Bool × Bool × Bool × Bool) × Bool =>
      recoveredAfter (t.2.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2, t.1)) =
        Real.log 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m1 m2 n1 n2
    cases m1 <;> cases m2 <;> cases n1 <;> cases n2 <;>
      norm_num [recoveredBefore, recoveredAfter, Fintype.sum_bool]
  · simp only [classicalCMI, shannonEntropyNats, Fintype.sum_prod_type, Fintype.sum_bool,
      recoveredAfter]
    norm_num [negMulLog_half, negMulLog_quarter, negMulLog_eighth, negMulLog_sixteenth]
    ring
  · simp only [classicalCMI, shannonEntropyNats, Fintype.sum_prod_type, Fintype.sum_bool,
      recoveredBefore]
    norm_num [negMulLog_half, negMulLog_quarter, negMulLog_eighth, negMulLog_sixteenth]
  · simp only [classicalCMI, shannonEntropyNats, Fintype.sum_prod_type, Fintype.sum_bool,
      recoveredAfter]
    norm_num [negMulLog_half, negMulLog_quarter, negMulLog_eighth, negMulLog_sixteenth]
    ring

/-- Proposition 9.13(c), Corollary 9.7 remark: the postselection penalty
`Φ(q) = -log q + p * h₂(q) / q` for `p ≥ 1` diverges as `q ↓ 0`, satisfies the quantitative lower
bound `1 - q ≤ Φ(q)` (hence `0 < Φ(q)`) on `(0, 1)`, and vanishes as `q ↑ 1`. -/
theorem prop_9_13_c_cor_9_7_remark_proof (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun q : ℝ => -Real.log q + (p : ℝ) * Real.binEntropy q / q) (𝓝[>] 0) atTop ∧
    (∀ q : ℝ, 0 < q → q < 1 → 1 - q ≤ -Real.log q + (p : ℝ) * Real.binEntropy q / q) ∧
    (∀ q : ℝ, 0 < q → q < 1 → 0 < -Real.log q + (p : ℝ) * Real.binEntropy q / q) ∧
    Tendsto (fun q : ℝ => -Real.log q + (p : ℝ) * Real.binEntropy q / q) (𝓝[<] 1) (𝓝 0) := by
  have hlower : ∀ q : ℝ, 0 < q → q < 1 → 1 - q ≤ -Real.log q + (p : ℝ) * Real.binEntropy q / q := by
    intro q hq0 hq1
    have hlog : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
    have hbin : 0 ≤ Real.binEntropy q := Real.binEntropy_nonneg hq0.le hq1.le
    have hterm : 0 ≤ (p : ℝ) * Real.binEntropy q / q := by positivity
    linarith
  refine ⟨?_, hlower, fun q hq0 hq1 => by linarith [hlower q hq0 hq1], ?_⟩
  · have hlogTop : Tendsto (fun q : ℝ => -Real.log q) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlogTop
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    have hbin : 0 ≤ Real.binEntropy q := Real.binEntropy_nonneg hq.1.le hq.2.le
    have hterm : 0 ≤ (p : ℝ) * Real.binEntropy q / q := div_nonneg (mul_nonneg (Nat.cast_nonneg p) hbin) hq.1.le
    linarith
  · have h1 : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun q : ℝ => -Real.log q) 1 :=
        (Real.continuousAt_log one_ne_zero).neg
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun q : ℝ => (p : ℝ) * Real.binEntropy q / q) (𝓝[<] 1) (𝓝 0) := by
      have hcont_bin : Continuous Real.binEntropy := by
        have heq : Real.binEntropy = fun q : ℝ => Real.negMulLog q + Real.negMulLog (1 - q) :=
          funext fun q => Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q
        rw [heq]
        exact Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
      have hbin : Tendsto Real.binEntropy (𝓝[<] 1) (𝓝 0) := by
        simpa [Real.binEntropy_one] using (hcont_bin.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (fun q : ℝ => (p : ℝ) * Real.binEntropy q) (𝓝[<] 1) (𝓝 0) := by
        simpa using hbin.const_mul (p : ℝ)
      have hdiv := hmul.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
      simpa [Pi.div_def, div_one] using hdiv
    simpa using h1.add h2

end BarrierB9a

/-! ### Barrier B3 CMI equality + antisymmetric entanglement floor from `[CSW12]` -/

section BarrierB3FirstEq

private lemma abs_re_trace_mul_unitary_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (X U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    |(X * U).trace.re| ≤ traceNorm X := by
  have hA := isHermitian_conjTranspose_mul_self X
  set V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hV_star : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have htr : (X * U).trace = (Vᴴ * (U * X) * V).trace := by
    rw [trace_mul_comm X U, trace_mul_comm (Vᴴ * (U * X)) V, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hre : |(X * U).trace.re| ≤ ‖(X * U).trace‖ := Complex.abs_re_le_norm _
  refine hre.trans ?_
  rw [htr, trace]
  simp only [diag_apply]
  calc ‖∑ i : n, (Vᴴ * (U * X) * V) i i‖
      ≤ ∑ i : n, ‖(Vᴴ * (U * X) * V) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, Real.sqrt (hA.eigenvalues i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hentry : (Vᴴ * (U * X) * V) i i =
          ∑ k : n, star ((Uᴴ * V) k i) * (X * V) k i := by
        have h1 : Vᴴ * (U * X) * V = (Uᴴ * V)ᴴ * (X * V) := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [conjTranspose_apply]
      rw [hentry]
      have hcs : ‖∑ k : n, star ((Uᴴ * V) k i) * (X * V) k i‖ ≤
          Real.sqrt (∑ k : n, ‖(Uᴴ * V) k i‖ ^ 2) * Real.sqrt (∑ k : n, ‖(X * V) k i‖ ^ 2) := by
        calc ‖∑ k : n, star ((Uᴴ * V) k i) * (X * V) k i‖
            ≤ ∑ k : n, ‖star ((Uᴴ * V) k i) * (X * V) k i‖ := norm_sum_le _ _
          _ = ∑ k : n, ‖(Uᴴ * V) k i‖ * ‖(X * V) k i‖ := by
              refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
          _ ≤ Real.sqrt (∑ k : n, ‖(Uᴴ * V) k i‖ ^ 2) *
              Real.sqrt (∑ k : n, ‖(X * V) k i‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      have hnorm1 : ∑ k : n, ‖(Uᴴ * V) k i‖ ^ 2 = 1 := by
        have hdiag : ((Uᴴ * V)ᴴ * (Uᴴ * V)) i i = 1 := by
          have : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
              ← Matrix.mul_assoc U Uᴴ V, hU, Matrix.one_mul, hV_star]
          rw [this, one_apply_eq]
        have hre1 : (((Uᴴ * V)ᴴ * (Uᴴ * V)) i i).re = 1 := by rw [hdiag]; simp
        rw [← hre1, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hnorm2 : ∑ k : n, ‖(X * V) k i‖ ^ 2 = hA.eigenvalues i := by
        have hspec := hA.spectral_theorem
        have hdiag : (Vᴴ * (Xᴴ * X) * V) i i = (hA.eigenvalues i : ℂ) := by
          have hD : Vᴴ * (Xᴴ * X) * V = diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
            conv_lhs => rw [hspec]
            simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, ← hV,
              ← star_eq_conjTranspose, Matrix.mul_assoc]
            have h1 : star V * V = 1 := hV_star
            rw [← Matrix.mul_assoc (star V) V, h1, Matrix.one_mul, Matrix.mul_one]
            rfl
          rw [hD, diagonal_apply_eq]
        have hre2 : ((Vᴴ * (Xᴴ * X) * V) i i).re = hA.eigenvalues i := by rw [hdiag]; simp
        have heq : (X * V)ᴴ * (X * V) = Vᴴ * (Xᴴ * X) * V := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        rw [← hre2, ← heq, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm1, hnorm2, Real.sqrt_one, one_mul] at hcs
      exact hcs

private lemma sepCone_smul_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {r : ℝ} (hr : 0 ≤ r) {σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hσ : σ ∈ SepCone ι κ) : ((r : ℝ) : ℂ) • σ ∈ SepCone ι κ := by
  unfold SepCone at hσ ⊢
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    apply AddSubmonoid.subset_closure
    refine ⟨((r : ℝ) : ℂ) • A, B, hA.smul (Complex.zero_le_real.mpr hr), hB, ?_⟩
    ext p q
    simp [kroneckerMap_apply, mul_assoc]
  | zero =>
    rw [smul_zero]
    exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact AddSubmonoid.add_mem _ hx hy

/-- Barrier B3 (Section 9.5): given `[CSW12]`'s marginal structure for the normalized projector
`ω` on `⋀^k ℂ^d` (`d ≥ 2` even, `k = d / 2 + 1`),
`ω_{MN} = antisymState d`, `I(M : N | E)_ω = log (C(d, k-1)² / (C(d, k-2) C(d, k))) = 2 log (1 + 2/d)`,
`‖ω_{MN} - σ‖₁ ≥ 1` for every separable state `σ`, and every classical extension of `ω_{MN}` has
average trace error at least `1` from any family of separable states. -/
theorem barrier_B3_cmi_proof (hCSW : CSW12Input) (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    let k := d / 2 + 1
    ∃ ω : Matrix (Fin d × (Fin (k - 2) → Fin d) × Fin d)
                 (Fin d × (Fin (k - 2) → Fin d) × Fin d) ℂ,
      IsState ω ∧
      partialTraceMiddle ω = antisymState d ∧
      condMutualInfo ω =
        Real.log (((d.choose (k - 1)) : ℝ) ^ 2 /
          (((d.choose (k - 2)) : ℝ) * (d.choose k : ℝ))) ∧
      condMutualInfo ω = 2 * Real.log (1 + 2 / (d : ℝ)) ∧
      (∀ σ ∈ SepState (Fin d) (Fin d), 1 ≤ traceNorm (partialTraceMiddle ω - σ)) ∧
      (∀ (L : Type) [Fintype L] (p : L → ℝ)
        (ρ_cond σ_sep : L → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        (∀ l, 0 ≤ p l) → (∑ l, p l = 1) →
        (∑ l, ((p l : ℝ) : ℂ) • ρ_cond l) = partialTraceMiddle ω →
        (∀ l, σ_sep l ∈ SepState (Fin d) (Fin d)) →
        1 ≤ ∑ l, p l * traceNorm (ρ_cond l - σ_sep l)) := by
  intro k
  have hk2 : 2 ≤ k := by omega
  have hkd : k ≤ d := by omega
  obtain ⟨ω, hω_state, hω_mid, hSk, hSkm1a, hSkm1b, hSkm2⟩ :=
    hCSW.antisym_state_marginals d k hd hk2 hkd
  have hc_km1 : (0 : ℝ) < (d.choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc_km2 : (0 : ℝ) < (d.choose (k - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc_k : (0 : ℝ) < (d.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkd)
  have hcmi : condMutualInfo ω =
      Real.log (((d.choose (k - 1)) : ℝ) ^ 2 /
        (((d.choose (k - 2)) : ℝ) * (d.choose k : ℝ))) := by
    unfold condMutualInfo
    rw [hSkm1a, hSkm1b, hSkm2, hSk,
      Real.log_div (pow_ne_zero 2 hc_km1.ne') (mul_ne_zero hc_km2.ne' hc_k.ne'),
      Real.log_pow, Real.log_mul hc_km2.ne' hc_k.ne']
    push_cast; ring
  have hform := barrier_B3_formula_proof.1 d hd heven
  have hkm1 : k - 1 = d / 2 := by omega
  have hkm2 : k - 2 = d / 2 - 1 := by omega
  have hcmi2 : condMutualInfo ω = 2 * Real.log (1 + 2 / (d : ℝ)) := by
    rw [hcmi, hkm1, hkm2, hform.1, hform.2]
  have hswap := barrier_B3_swap_proof d hd
  refine ⟨ω, hω_state, hω_mid, hcmi, hcmi2, ?_, ?_⟩
  · intro σ hσ
    rw [hω_mid]
    exact hswap.2.2.2 σ hσ
  · intro L _ p ρ_cond σ_sep hp hpsum havg hσ
    have hU : swapOp d * (swapOp d)ᴴ = 1 := by
      rw [h4_swap_conjTranspose, h4_swap_mul_swap]
    have hσ_avg_cone : (∑ l : L, ((p l : ℝ) : ℂ) • σ_sep l) ∈ SepCone (Fin d) (Fin d) := by
      classical
      have : ∀ s : Finset L, (∑ l ∈ s, ((p l : ℝ) : ℂ) • σ_sep l) ∈ SepCone (Fin d) (Fin d) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact AddSubmonoid.zero_mem _
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact AddSubmonoid.add_mem _ (sepCone_smul_nonneg (hp a) (hσ a).1) ih
      exact this Finset.univ
    have hswap_nonneg : 0 ≤ (swapOp d * ∑ l : L, ((p l : ℝ) : ℂ) • σ_sep l).trace.re :=
      hswap.1 _ hσ_avg_cone
    have hswap_ω : (swapOp d * antisymState d).trace.re = -1 := by
      rw [hswap.2.2.1]; simp
    have hdiff_eq : -((∑ l : L, ((p l : ℝ) : ℂ) • (ρ_cond l - σ_sep l)) * swapOp d).trace.re =
        1 + (swapOp d * ∑ l : L, ((p l : ℝ) : ℂ) • σ_sep l).trace.re := by
      have hsum_sub : (∑ l : L, ((p l : ℝ) : ℂ) • (ρ_cond l - σ_sep l)) =
          antisymState d - ∑ l : L, ((p l : ℝ) : ℂ) • σ_sep l := by
        simp only [smul_sub, Finset.sum_sub_distrib, havg, hω_mid]
      rw [hsum_sub, trace_mul_comm, Matrix.mul_sub, trace_sub, Complex.sub_re, hswap_ω]
      ring
    have h1 : 1 ≤ -((∑ l : L, ((p l : ℝ) : ℂ) • (ρ_cond l - σ_sep l)) * swapOp d).trace.re := by
      linarith
    have hlin : -((∑ l : L, ((p l : ℝ) : ℂ) • (ρ_cond l - σ_sep l)) * swapOp d).trace.re =
        ∑ l : L, p l * (-((ρ_cond l - σ_sep l) * swapOp d).trace.re) := by
      rw [Finset.sum_mul, trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    rw [hlin] at h1
    refine h1.trans (Finset.sum_le_sum fun l _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hp l)
    have hle := abs_re_trace_mul_unitary_le_traceNorm (ρ_cond l - σ_sep l) (swapOp d) hU
    exact (neg_le_abs _).trans hle

end BarrierB3FirstEq

/-! ### Remark B.3(2): flag-flip relative-entropy check -/

section RemarkB3Part2

private lemma binEntropy_le_log_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.binEntropy q ≤ Real.log 2 := by
  have h1 : Real.log (1 / (2 * q)) ≤ 1 / (2 * q) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (2 * (1 - q))) ≤ 1 / (2 * (1 - q)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos zero_lt_one (by linarith))
  have hl1 : Real.log (1 / (2 * q)) = -Real.log 2 - Real.log q := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hq0.ne']; ring
  have hl2 : Real.log (1 / (2 * (1 - q))) = -Real.log 2 - Real.log (1 - q) := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (by linarith)]; ring
  rw [hl1] at h1
  rw [hl2] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hq0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - q by linarith)
  have hqne : q ≠ 0 := hq0.ne'
  have h1qne : 1 - q ≠ 0 := by linarith
  have hs1 : q * (1 / (2 * q) - 1) = 1 / 2 - q := by field_simp
  have hs2 : (1 - q) * (1 / (2 * (1 - q)) - 1) = 1 / 2 - (1 - q) := by field_simp
  rw [hs1] at hm1
  rw [hs2] at hm2
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  nlinarith

private lemma gibbs_unitary_relEnt_bound {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (β J : ℝ) (hβ : 0 < β) (hJ : 0 < J)
    (H X : Matrix α α ℂ) (hH : H.IsHermitian) (hX1 : Xᴴ * X = 1) (hX2 : X * Xᴴ = 1)
    (hM : opNorm (Xᴴ * H * X - H) ≤ 2 * J) :
    let ρβ := gibbsState (((β : ℝ) : ℂ) • H)
    quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ =
      β * (ρβ * (Xᴴ * H * X - H)).trace.re ∧
    quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ ≤ 2 * β * J := by
  intro ρβ
  let Jmat : Matrix α α ℂ := ((β : ℝ) : ℂ) • H
  have hJmat : Jmat.IsHermitian := by
    change (((β : ℝ) : ℂ) • H)ᴴ = ((β : ℝ) : ℂ) • H
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  -- Spectral decomposition of Jmat to establish IsState ρβ
  let U : Matrix α α ℂ := (hJmat.eigenvectorUnitary : Matrix α α ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hJmat.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hJmat.eigenvectorUnitary
  let uU : (Matrix α α ℂ)ˣ := ⟨U, Uᴴ, hUU, hUstarU⟩
  have hJspec : Jmat = U * diagonal (fun i => (hJmat.eigenvalues i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hJmat.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, Function.comp_def, star_eq_conjTranspose]
  have hexp_spec : NormedSpace.exp (-Jmat) =
      U * diagonal (fun i => ((Real.exp (-hJmat.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    have hneg : -Jmat = (↑uU : Matrix α α ℂ) *
        diagonal (fun i => ((-hJmat.eigenvalues i : ℝ) : ℂ)) * (↑(uU⁻¹) : Matrix α α ℂ) := by
      conv_lhs => rw [hJspec]
      change -(U * diagonal (fun i => (hJmat.eigenvalues i : ℂ)) * Uᴴ) =
        U * diagonal (fun i => ((-hJmat.eigenvalues i : ℝ) : ℂ)) * Uᴴ
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 1; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hneg, Matrix.exp_units_conj uU, Matrix.exp_diagonal]
    congr 1; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    · simp [hij]
  have hZ_eq : gibbsPartition Jmat = ∑ i : α, Real.exp (-hJmat.eigenvalues i) := by
    unfold gibbsPartition
    rw [hexp_spec, trace_mul_cycle, hUstarU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_re]
  have hZ_pos : 0 < gibbsPartition Jmat := by
    rw [hZ_eq]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hρβ_state : IsState ρβ := by
    constructor
    · unfold ρβ gibbsState
      rw [hexp_spec]
      have hdiag : (diagonal (fun i => ((Real.exp (-hJmat.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact_mod_cast (Real.exp_pos _).le
      have hpsd := hdiag.mul_mul_conjTranspose_same U
      have hpos : (0 : ℝ) ≤ (gibbsPartition Jmat)⁻¹ := inv_nonneg.mpr hZ_pos.le
      have heq : (((gibbsPartition Jmat)⁻¹ : ℝ) : ℂ) •
            (U * diagonal (fun i => ((Real.exp (-hJmat.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) =
          (gibbsPartition Jmat)⁻¹ •
            (U * diagonal (fun i => ((Real.exp (-hJmat.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) := by
        ext x y; simp [Complex.real_smul]
      rw [heq]
      exact hpsd.smul hpos
    · unfold ρβ gibbsState
      rw [trace_smul, smul_eq_mul, hexp_spec, trace_mul_cycle, hUstarU, Matrix.one_mul,
        trace_diagonal, ← Complex.ofReal_sum, ← hZ_eq, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hZ_pos.ne', Complex.ofReal_one]
  have hXρβ_state : IsState (X * ρβ * Xᴴ) := by
    refine ⟨hρβ_state.1.mul_mul_conjTranspose_same X, ?_⟩
    rw [trace_mul_cycle, hX1, Matrix.one_mul, hρβ_state.2]
  -- Unitary invariance of vonNeumannEntropy via cfc Real.negMulLog
  have hS_eq : vonNeumannEntropy (X * ρβ * Xᴴ) = vonNeumannEntropy ρβ := by
    have h1 := hXρβ_state.1.isHermitian
    have h2 := hρβ_state.1.isHermitian
    rw [vonNeumannEntropy, dif_pos h1, vonNeumannEntropy, dif_pos h2,
      ← p1_trace_cfc _ h1, ← p1_trace_cfc _ h2]
    let V1 : Matrix α α ℂ := (h1.eigenvectorUnitary : Matrix α α ℂ)
    let V2 : Matrix α α ℂ := (h2.eigenvectorUnitary : Matrix α α ℂ)
    have hV1a : V1 * V1ᴴ = 1 := Unitary.coe_mul_star_self h1.eigenvectorUnitary
    have hV1b : V1ᴴ * V1 = 1 := Unitary.coe_star_mul_self h1.eigenvectorUnitary
    have hV2a : V2 * V2ᴴ = 1 := Unitary.coe_mul_star_self h2.eigenvectorUnitary
    have hV2b : V2ᴴ * V2 = 1 := Unitary.coe_star_mul_self h2.eigenvectorUnitary
    have hspec1 : X * ρβ * Xᴴ = V1 * diagonal (fun i => (h1.eigenvalues i : ℂ)) * V1ᴴ := by
      conv_lhs => rw [h1.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, V1, Function.comp_def, star_eq_conjTranspose]
    have hspec2 : ρβ = V2 * diagonal (fun i => (h2.eigenvalues i : ℂ)) * V2ᴴ := by
      conv_lhs => rw [h2.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, V2, Function.comp_def, star_eq_conjTranspose]
    have hcfc1 : cfc Real.negMulLog (X * ρβ * Xᴴ) =
        V1 * diagonal (fun i => (Real.negMulLog (h1.eigenvalues i) : ℂ)) * V1ᴴ := by
      rw [h1.cfc_eq]; simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, V1,
        Function.comp_def, star_eq_conjTranspose]
    have hcfc2 : cfc Real.negMulLog ρβ =
        V2 * diagonal (fun i => (Real.negMulLog (h2.eigenvalues i) : ℂ)) * V2ᴴ := by
      rw [h2.cfc_eq]; simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, V2,
        Function.comp_def, star_eq_conjTranspose]
    let W : Matrix α α ℂ := V1ᴴ * (X * V2)
    have hE : diagonal (fun i => (h1.eigenvalues i : ℂ)) * W =
        W * diagonal (fun i => (h2.eigenvalues i : ℂ)) := by
      have hL : V1ᴴ * (X * ρβ * Xᴴ) * (X * V2) =
          diagonal (fun i => (h1.eigenvalues i : ℂ)) * W := by
        conv_lhs => rw [hspec1]
        simp only [W, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V1ᴴ V1, hV1b, Matrix.one_mul, ← Matrix.mul_assoc V1ᴴ,
          ← Matrix.mul_assoc (diagonal _)]
      have hR : V1ᴴ * (X * ρβ * Xᴴ) * (X * V2) =
          W * diagonal (fun i => (h2.eigenvalues i : ℂ)) := by
        conv_lhs => rw [hspec2]
        have hXX : Xᴴ * X = 1 := hX1
        calc V1ᴴ * (X * (V2 * diagonal (fun i => (h2.eigenvalues i : ℂ)) * V2ᴴ) * Xᴴ) * (X * V2)
            = V1ᴴ * X * V2 * diagonal (fun i => (h2.eigenvalues i : ℂ)) * V2ᴴ * (Xᴴ * X) * V2 := by
                simp [Matrix.mul_assoc]
          _ = V1ᴴ * X * V2 * diagonal (fun i => (h2.eigenvalues i : ℂ)) * (V2ᴴ * V2) := by
                rw [hXX, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = W * diagonal (fun i => (h2.eigenvalues i : ℂ)) := by
                rw [hV2b, Matrix.mul_one]; simp [W, Matrix.mul_assoc]
      rw [← hL, hR]
    have hF : diagonal (fun i => (Real.negMulLog (h1.eigenvalues i) : ℂ)) * W =
        W * diagonal (fun i => (Real.negMulLog (h2.eigenvalues i) : ℂ)) := by
      ext i j
      have hij := congrFun (congrFun hE i) j
      simp only [diagonal_mul, mul_diagonal] at hij ⊢
      by_cases hw : W i j = 0
      · simp [hw]
      · have heq : (h1.eigenvalues i : ℂ) = (h2.eigenvalues j : ℂ) := by
          have : ((h1.eigenvalues i : ℂ) - (h2.eigenvalues j : ℂ)) * W i j = 0 := by
            rw [sub_mul]; exact sub_eq_zero.mpr (hij.trans (mul_comm _ _))
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hw)
        have heqR : h1.eigenvalues i = h2.eigenvalues j := Complex.ofReal_injective heq
        rw [heqR, mul_comm]
    have hmap : cfc Real.negMulLog (X * ρβ * Xᴴ) = X * cfc Real.negMulLog ρβ * Xᴴ := by
      rw [hcfc1, hcfc2]
      have hWW : W * (V2ᴴ * Xᴴ) = V1ᴴ := by
        calc (V1ᴴ * (X * V2)) * (V2ᴴ * Xᴴ)
            = V1ᴴ * X * (V2 * V2ᴴ) * Xᴴ := by simp [Matrix.mul_assoc]
          _ = V1ᴴ * (X * Xᴴ) := by rw [hV2a, Matrix.mul_one, Matrix.mul_assoc]
          _ = V1ᴴ := by rw [hX2, Matrix.mul_one]
      calc V1 * diagonal (fun i => (Real.negMulLog (h1.eigenvalues i) : ℂ)) * V1ᴴ
          = V1 * (diagonal (fun i => (Real.negMulLog (h1.eigenvalues i) : ℂ)) * W) * (V2ᴴ * Xᴴ) := by
              rw [← hWW]; simp [Matrix.mul_assoc]
        _ = V1 * (W * diagonal (fun i => (Real.negMulLog (h2.eigenvalues i) : ℂ))) * (V2ᴴ * Xᴴ) := by
              rw [hF]
        _ = (V1 * V1ᴴ) * X * V2 * diagonal (fun i => (Real.negMulLog (h2.eigenvalues i) : ℂ)) * V2ᴴ * Xᴴ := by
              simp [W, Matrix.mul_assoc]
        _ = X * (V2 * diagonal (fun i => (Real.negMulLog (h2.eigenvalues i) : ℂ)) * V2ᴴ) * Xᴴ := by
              rw [hV1a, Matrix.one_mul]; simp [Matrix.mul_assoc]
    rw [hmap, trace_mul_cycle, hX1, Matrix.one_mul]
  -- Apply gibbs_variational_identity to both X * ρβ * Xᴴ and ρβ
  have hid1 := (gibbs_variational_identity Jmat (X * ρβ * Xᴴ) hJmat hXρβ_state).1
  have hid2 := (gibbs_variational_identity Jmat ρβ hJmat hρβ_state).1
  have hD_self : quantumRelativeEntropy ρβ ρβ = 0 := by
    unfold quantumRelativeEntropy; simp
  rw [hD_self, sub_zero] at hid2
  have htr_diff : (Jmat * (X * ρβ * Xᴴ)).trace.re - (Jmat * ρβ).trace.re =
      β * (ρβ * (Xᴴ * H * X - H)).trace.re := by
    have hcyc : (Jmat * (X * ρβ * Xᴴ)).trace = (ρβ * (Xᴴ * Jmat * X)).trace := by
      calc (Jmat * (X * ρβ * Xᴴ)).trace
          = ((Jmat * X) * (ρβ * Xᴴ)).trace := by simp [Matrix.mul_assoc]
        _ = ((ρβ * Xᴴ) * (Jmat * X)).trace := trace_mul_comm _ _
        _ = (ρβ * (Xᴴ * Jmat * X)).trace := by simp [Matrix.mul_assoc]
    have hsub : (Jmat * (X * ρβ * Xᴴ)).trace - (Jmat * ρβ).trace =
        ((β : ℝ) : ℂ) * (ρβ * (Xᴴ * H * X - H)).trace := by
      rw [hcyc, trace_mul_comm Jmat ρβ, ← trace_sub, ← Matrix.mul_sub]
      have hmat : Xᴴ * Jmat * X - Jmat = ((β : ℝ) : ℂ) • (Xᴴ * H * X - H) := by
        simp [Jmat, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hmat, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have hre := congrArg Complex.re hsub
    simpa [Complex.sub_re, Complex.re_ofReal_mul] using hre
  have hrel_eq : quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ =
      β * (ρβ * (Xᴴ * H * X - H)).trace.re := by
    linarith [hS_eq, hid1, hid2, htr_diff]
  refine ⟨hrel_eq, ?_⟩
  rw [hrel_eq]
  -- Bound (ρβ * M).trace.re ≤ 2 * J via spectral norm of M = Xᴴ * H * X - H
  let M : Matrix α α ℂ := Xᴴ * H * X - H
  have hM_herm : M.IsHermitian := by
    change (Xᴴ * H * X - H)ᴴ = Xᴴ * H * X - H
    simp [conjTranspose_sub, conjTranspose_mul, hH.eq, Matrix.mul_assoc]
  have heig_le : ∀ i : α, hM_herm.eigenvalues i ≤ 2 * J := by
    intro i
    let v : EuclideanSpace ℂ α := hM_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
    have hv_eig : M *ᵥ WithLp.ofLp v = (hM_herm.eigenvalues i : ℂ) • WithLp.ofLp v :=
      hM_herm.mulVec_eigenvectorBasis i
    have hclm : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M v = (hM_herm.eigenvalues i : ℂ) • v := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.ofLp_toEuclideanCLM, hv_eig]
      rfl
    have hbd1 : ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M v‖ ≤ opNorm M * ‖v‖ := by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M) v
      have heq : opNorm M = ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M‖ := by
        unfold opNorm
        exact (Matrix.l2_opNorm_toEuclideanCLM M).symm
      rw [heq]
      exact h
    rw [hclm, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at hbd1
    exact (le_abs_self _).trans (hbd1.trans hM)
  have hdiff_psd : (((2 * J : ℝ) : ℂ) • (1 : Matrix α α ℂ) - M).PosSemidef := by
    let UM : Matrix α α ℂ := (hM_herm.eigenvectorUnitary : Matrix α α ℂ)
    have hUM : UM * UMᴴ = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    have hMspec : M = UM * diagonal (fun i => (hM_herm.eigenvalues i : ℂ)) * UMᴴ := by
      conv_lhs => rw [hM_herm.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, UM, Function.comp_def, star_eq_conjTranspose]
    have h1 : ((2 * J : ℝ) : ℂ) • (1 : Matrix α α ℂ) - M =
        UM * diagonal (fun i => ((2 * J - hM_herm.eigenvalues i : ℝ) : ℂ)) * UMᴴ := by
      conv_lhs => rw [hMspec, ← hUM]
      calc ((2 * J : ℝ) : ℂ) • (UM * UMᴴ) -
            UM * diagonal (fun i => (hM_herm.eigenvalues i : ℂ)) * UMᴴ
          = UM * (((2 * J : ℝ) : ℂ) • (1 : Matrix α α ℂ) -
              diagonal (fun i => (hM_herm.eigenvalues i : ℂ))) * UMᴴ := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = UM * diagonal (fun i => ((2 * J - hM_herm.eigenvalues i : ℝ) : ℂ)) * UMᴴ := by
              congr 1; congr 1; ext i j
              by_cases hij : i = j
              · subst hij; simp [Complex.ofReal_sub]
              · simp [hij]
    rw [h1]
    have hdiag : (diagonal (fun i => ((2 * J - hM_herm.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have : 0 ≤ 2 * J - hM_herm.eigenvalues i := sub_nonneg.mpr (heig_le i)
      exact_mod_cast this
    exact hdiag.mul_mul_conjTranspose_same UM
  have htr_nn : 0 ≤ (ρβ * (((2 * J : ℝ) : ℂ) • (1 : Matrix α α ℂ) - M)).trace.re :=
    p1_tr_prod_nonneg hρβ_state.1 hdiff_psd
  have htr_le : (ρβ * M).trace.re ≤ 2 * J := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, hρβ_state.2,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at htr_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left htr_le hβ.le
  linarith

/-- Remark B.3, second item: for the flag-qubit construction of Proposition B.1 with `m ≥ 2` and
`π = (1 - e^{-1/2}) / (e^{1/2} - e^{-1/2}) = 1 / (1 + e^{1/2})`, flipping one flag qubit on arm 1
and applying binary relative-entropy monotonicity to the event `E = {10…0}` (which has probability
`p = (1 / 100) * π * (1 - π)^(m - 1)` in `ρ` and `q ≥ (99 / 100) * (2 / (3 + e^{-m})) ≥ 0.495` in
`X ρ X†`) gives `d₂(q ‖ p) ≥ q log(1/p) - log 2 = Ω(m) > 2 β J` for all sufficiently large `m`,
contradicting the fixed-`(β, J)` local Gibbs unitary relative-entropy bound
`D(X ρ_β X† ‖ ρ_β) = β Tr[ρ_β(X† H X - H)] ≤ 2 β J` (proved as the fourth conjunct). -/
theorem rem_B_3_ii_proof (β J : ℝ) (hβ : 0 < β) (hJ : 0 < J) :
    let π : ℝ := 1 / (1 + Real.exp (1 / 2))
    ((1 - π) * Real.exp (-(1 / 2 : ℝ)) + π * Real.exp (1 / 2) = 1) ∧
    (∀ m : ℕ, 2 ≤ m →
      let p : ℝ := (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)
      let q_lo : ℝ := (99 / 100 : ℝ) * (2 / (3 + Real.exp (-(m : ℝ))))
      0 < p ∧ p < 1 ∧ (495 / 1000 : ℝ) ≤ q_lo ∧ q_lo < 1 ∧
      ∀ q : ℝ, q_lo ≤ q → q < 1 →
        q * Real.log (1 / p) - Real.log 2 ≤ binaryKL q p) ∧
    (∀ᶠ m : ℕ in atTop,
      let p : ℝ := (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)
      let q_lo : ℝ := (99 / 100 : ℝ) * (2 / (3 + Real.exp (-(m : ℝ))))
      ∀ q : ℝ, q_lo ≤ q → q < 1 → 2 * β * J < binaryKL q p) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        (H X : Matrix α α ℂ),
        H.IsHermitian → Xᴴ * X = 1 → X * Xᴴ = 1 →
        opNorm (Xᴴ * H * X - H) ≤ 2 * J →
        let ρβ := gibbsState (((β : ℝ) : ℂ) • H)
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ =
          β * (ρβ * (Xᴴ * H * X - H)).trace.re ∧
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ ≤ 2 * β * J) := by
  intro π
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hden_pos : 0 < 1 + Real.exp (1 / 2 : ℝ) := by linarith
  have hπ0 : 0 < π := div_pos zero_lt_one hden_pos
  have hπ1 : π < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have h1mπ0 : 0 < 1 - π := by linarith
  have h1mπ1 : 1 - π < 1 := by linarith
  have hnorm_π : (1 - π) * Real.exp (-(1 / 2 : ℝ)) + π * Real.exp (1 / 2) = 1 := by
    dsimp only [π]
    rw [Real.exp_neg]
    have hne1 : 1 + Real.exp (1 / 2 : ℝ) ≠ 0 := hden_pos.ne'
    have hne2 : Real.exp (1 / 2 : ℝ) ≠ 0 := hexp_pos.ne'
    field_simp
    ring
  have hmain : ∀ m : ℕ, 2 ≤ m →
      let p : ℝ := (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)
      let q_lo : ℝ := (99 / 100 : ℝ) * (2 / (3 + Real.exp (-(m : ℝ))))
      0 < p ∧ p < 1 ∧ (495 / 1000 : ℝ) ≤ q_lo ∧ q_lo < 1 ∧
      ∀ q : ℝ, q_lo ≤ q → q < 1 →
        q * Real.log (1 / p) - Real.log 2 ≤ binaryKL q p := by
    intro m hm p q_lo
    have hp0 : 0 < p := by positivity
    have hpow_le : (1 - π) ^ (m - 1) ≤ 1 := pow_le_one₀ h1mπ0.le h1mπ1.le
    have hp1 : p < 1 := by
      dsimp only [p]
      have : (1 / 100 : ℝ) * π * (1 - π) ^ (m - 1) ≤ (1 / 100 : ℝ) * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hπ1.le (by norm_num)) hpow_le (by positivity) (by norm_num)
      linarith
    have hem_pos : 0 < Real.exp (-(m : ℝ)) := Real.exp_pos _
    have hem_le : Real.exp (-(m : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hqlo_ge : (495 / 1000 : ℝ) ≤ q_lo := by
      dsimp only [q_lo]
      have : (2 : ℝ) / 4 ≤ 2 / (3 + Real.exp (-(m : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      linarith
    have hqlo_lt : q_lo < 1 := by
      dsimp only [q_lo]
      have : 2 / (3 + Real.exp (-(m : ℝ))) < 2 / 3 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    refine ⟨hp0, hp1, hqlo_ge, hqlo_lt, ?_⟩
    intro q hq_ge hq_lt
    have hq0 : 0 < q := by linarith
    have h1mp0 : 0 < 1 - p := by linarith
    have h1mq0 : 0 < 1 - q := by linarith
    have hkl : binaryKL q p =
        q * Real.log (1 / p) + (1 - q) * Real.log (1 / (1 - p)) - Real.binEntropy q := by
      unfold binaryKL
      rw [Real.log_div hq0.ne' hp0.ne', Real.log_div h1mq0.ne' h1mp0.ne',
        one_div, one_div, Real.log_inv, Real.log_inv,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      ring
    have h2nd : 0 ≤ (1 - q) * Real.log (1 / (1 - p)) := by
      apply mul_nonneg h1mq0.le
      apply Real.log_nonneg
      rw [one_le_div h1mp0]
      linarith
    have hbin : Real.binEntropy q ≤ Real.log 2 := binEntropy_le_log_two hq0 hq_lt
    linarith
  refine ⟨hnorm_π, hmain, ?_, fun H X hH hX1 hX2 hM => gibbs_unitary_relEnt_bound β J hβ hJ H X hH hX1 hX2 hM⟩
  have hlog_step : 0 < Real.log (1 / (1 - π)) :=
    Real.log_pos (by rw [one_lt_div h1mπ0]; linarith)
  have hconst_pos : 0 < Real.log (1 / ((1 / 100 : ℝ) * π)) :=
    Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * β * J + Real.log 2) / ((495 / 1000 : ℝ) * Real.log (1 / (1 - π))) + 2)
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right N 2) hm
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_left N 2) hm)
  obtain ⟨hp0, hp1, hqlo_ge, hqlo_lt, hkl_ge⟩ := hmain m hm2
  dsimp only
  intro q hq_ge hq_lt
  have hq_ge' : (495 / 1000 : ℝ) ≤ q := hqlo_ge.trans hq_ge
  have hlogp : Real.log (1 / ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1))) =
      Real.log (1 / ((1 / 100 : ℝ) * π)) + ((m - 1 : ℕ) : ℝ) * Real.log (1 / (1 - π)) := by
    have h1 : 1 / ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)) =
        (1 / ((1 / 100 : ℝ) * π)) * (1 / (1 - π)) ^ (m - 1) := by
      rw [_root_.one_div_pow]; field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlogp_pos : 0 < Real.log (1 / ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1))) :=
    Real.log_pos (by rw [one_lt_div hp0]; exact hp1)
  have hstep1 : (495 / 1000 : ℝ) * Real.log (1 / ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1))) - Real.log 2 ≤
      binaryKL q ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hq_ge' hlogp_pos.le
    linarith [hkl_ge q hq_ge hq_lt]
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hgt : 2 * β * J <
      (495 / 1000 : ℝ) * (((m - 1 : ℕ) : ℝ) * Real.log (1 / (1 - π))) - Real.log 2 := by
    rw [hm1_cast]
    have hden : (0 : ℝ) < (495 / 1000 : ℝ) * Real.log (1 / (1 - π)) := by positivity
    have hlt : (2 * β * J + Real.log 2) / ((495 / 1000 : ℝ) * Real.log (1 / (1 - π))) < (m : ℝ) - 1 := by
      linarith
    have := (div_lt_iff₀ hden).mp hlt
    linarith
  have hgt2 : 2 * β * J <
      (495 / 1000 : ℝ) * Real.log (1 / ((1 / 100 : ℝ) * π * (1 - π) ^ (m - 1))) - Real.log 2 := by
    rw [hlogp]
    nlinarith
  linarith

end RemarkB3Part2

end ThermalTriviality
