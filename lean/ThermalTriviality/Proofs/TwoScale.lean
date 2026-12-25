-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Proofs.VariationalComparison

/-!
# Section 9.3: Two-Scale Criterion (Proposition 9.9)

Formalizes **Proposition 9.9 (`prop:bar-twoscale`)** with explicit near/far leaf splits
`M_i = P_i ⊔ M_far_i`, `N_i = Q_i ⊔ N_far_i`, `X_i = C_i ⊔ F_i` (all defined in
`Defs/Variational.lean`), taking only a hub extension `ξ_{LAV}` of `γ_{AV}` together with per-leaf
compatible labelled extensions on `L × X_i × B_i` (`CompatibleLeafExtensions`), using ONLY the
published external inputs cited in the paper's proof (`[JRS+18]`, `[Win16]`, Uhlmann, Pinsker,
`[GoI, Prop 4.3]` star MED, and Lieb–Ruskai SSA). Also proves the exponential specialization
(`x ≤ e^{-c g}`, `z ≤ n^{-4} e^{-c g}`).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace ThermalTriviality

/-! ### Auxiliary matrix, entropy, trace-norm, purified-distance, and CPTP lemmas -/

section TwoScaleAux

variable {n m K C D P T : Type*}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype K] [DecidableEq K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
  [Fintype T] [DecidableEq T]

private lemma ts_spec_ex (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this

private lemma ts_eig_sum_fn (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) (d : m → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (d i) := by
  have h1 : A.charpoly.roots
      = Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val :=
    hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly.roots
      = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [h, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h3 := h1.symm.trans h2
  have h4 := congrArg (fun s : Multiset ℂ => (s.map (fun z : ℂ => f z.re)).sum) h3
  simp only [Multiset.map_map] at h4
  exact h4

private lemma ts_ent_submatrix (e : m ≃ n) (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    vonNeumannEntropy (A.submatrix e e) = vonNeumannEntropy A := by
  have h : (A.submatrix e e).charpoly = A.charpoly := by
    have := Matrix.charpoly_reindex e.symm A
    simpa [Matrix.reindex_apply] using this
  rw [vonNeumannEntropy, dif_pos (hA.submatrix e), vonNeumannEntropy, dif_pos hA]
  exact ts_eig_sum_fn (A.submatrix e e) (hA.submatrix e) Real.negMulLog hA.eigenvalues
    (by rw [h]; exact hA.charpoly_eq)

private lemma ts_ent_conj (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (d : n → ℝ)
    (h : A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  rw [vonNeumannEntropy, dif_pos hA]
  apply ts_eig_sum_fn A hA Real.negMulLog d
  rw [h, Matrix.charpoly_mul_comm, ← mul_assoc, hU', one_mul, Matrix.charpoly_diagonal]

private lemma ts_ent_block (M : K → Matrix C C ℂ) (hM : ∀ k, (M k).IsHermitian) :
    vonNeumannEntropy (blockDiagonal M) = ∑ k, vonNeumannEntropy (M k) := by
  choose U hU hUM using fun k => ts_spec_ex (M k) (hM k)
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  have h1 : blockDiagonal U * (blockDiagonal U)ᴴ = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hU]
    exact blockDiagonal_one
  have h2 : blockDiagonal M = blockDiagonal U *
      diagonal (fun i : C × K => (((hM i.2).eigenvalues i.1 : ℝ) : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [blockDiagonal_conjTranspose,
      ← blockDiagonal_diagonal (fun k c => (((hM k).eigenvalues c : ℝ) : ℂ)),
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg _ (funext fun k => hUM k)
  rw [ts_ent_conj _ hH _ h1 _ h2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vonNeumannEntropy, dif_pos (hM k)]

private lemma ts_block_eq (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X = (blockDiagonal M).submatrix ((e.symm.trans (Equiv.prodComm K C)))
      ((e.symm.trans (Equiv.prodComm K C))) := by
  ext x y
  obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨k', c'⟩, rfl⟩ := e.surjective y
  rw [h]
  simp [blockDiagonal_apply]

private lemma ts_ent_block' (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).IsHermitian)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    vonNeumannEntropy X = ∑ k, vonNeumannEntropy (M k) := by
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  rw [ts_block_eq e X M h, ts_ent_submatrix _ _ hH, ts_ent_block M hM]

private lemma ts_block_psd (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).PosSemidef)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.PosSemidef := by
  rw [ts_block_eq e X M h]
  apply Matrix.PosSemidef.submatrix
  have : blockDiagonal M = ∑ k, (diagonal (fun x : C × K => if x.2 = k then (1 : ℂ) else 0))ᴴ *
      ((M k).submatrix Prod.fst Prod.fst) *
      (diagonal (fun x : C × K => if x.2 = k then (1 : ℂ) else 0)) := by
    ext ⟨c, k⟩ ⟨c', k'⟩
    simp only [Matrix.sum_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      submatrix_apply, blockDiagonal_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [this]
  exact Matrix.posSemidef_sum _ fun k _ =>
    ((hM k).submatrix Prod.fst).conjTranspose_mul_mul_same _

private lemma ts_block_trace (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.trace = ∑ k, (M k).trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [h]

private lemma ts_ent_zero : vonNeumannEntropy (0 : Matrix K K ℂ) = 0 := by
  have hH : (0 : Matrix K K ℂ).IsHermitian := Matrix.isHermitian_zero
  rw [ts_ent_conj 0 hH 1 (by simp) (fun _ => 0) (by simp)]
  simp

private lemma ts_submatrix_state (e : m ≃ n) {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    IsState (ρ.submatrix e e) := by
  refine ⟨hρ.1.submatrix e, ?_⟩
  rw [← hρ.2]
  unfold Matrix.trace
  rw [← e.sum_comp]
  rfl

private def ts_mg (e : P × D ≃ T) (ρ : Matrix T T ℂ) : Matrix P P ℂ :=
  fun a b => ∑ d, ρ (e (a, d)) (e (b, d))

private lemma ts_mg_psd (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : ρ.PosSemidef) :
    (ts_mg e ρ).PosSemidef := by
  have : ts_mg e ρ = ∑ d, ρ.submatrix (fun a => e (a, d)) (fun a => e (a, d)) := by
    ext a b
    simp [ts_mg, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun d _ => h.submatrix _

private lemma ts_mg_trace (e : P × D ≃ T) (ρ : Matrix T T ℂ) : (ts_mg e ρ).trace = ρ.trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma ts_mg_state (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : IsState ρ) :
    IsState (ts_mg e ρ) := ⟨ts_mg_psd e h.1, by rw [ts_mg_trace, h.2]⟩

private lemma ts_mg_sum {I : Type*} (e : P × D ≃ T) (s : Finset I) (c : I → ℂ)
    (ρ : I → Matrix T T ℂ) :
    ts_mg e (∑ l ∈ s, c l • ρ l) = ∑ l ∈ s, c l • ts_mg e (ρ l) := by
  ext a b
  simp only [ts_mg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma ts_mg_trace_mul (e : P × D ≃ T) (O : Matrix P P ℂ) (E ρ : Matrix T T ℂ)
    (hE : ∀ a d b d', E (e (a, d)) (e (b, d')) = if d = d' then O a b else 0) :
    (E * ρ).trace = (O * ts_mg e ρ).trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diag_apply, mul_apply, ts_mg, Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  have h : ∀ d, ∑ t, E (e (a, d)) t * ρ t (e (a, d))
      = ∑ b, O a b * ρ (e (b, d)) (e (a, d)) := by
    intro d
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hE]
  exact Finset.sum_congr rfl fun d _ => h d

private lemma ts_mix_state {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (σ : I → Matrix C C ℂ) (hσ : ∀ l, IsState (σ l)) :
    IsState (∑ l, ((p l : ℝ) : ℂ) • σ l) := by
  constructor
  · refine Matrix.posSemidef_sum _ fun l _ => (hσ l).1.smul ?_
    exact_mod_cast hp l
  · simp only [Matrix.trace_sum, Matrix.trace_smul, (hσ _).2, smul_eq_mul, mul_one]
    exact_mod_cast h1

private lemma ts_kron_state {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsState A) (hB : IsState B) : IsState (A ⊗ₖ B) := by
  constructor
  · obtain ⟨U, -, hUA⟩ := ts_spec_ex A hA.1.isHermitian
    obtain ⟨V, -, hVB⟩ := ts_spec_ex B hB.1.isHermitian
    have hAB : A ⊗ₖ B = (U ⊗ₖ V) *
        diagonal (fun i : n × m =>
          ((hA.1.isHermitian.eigenvalues i.1 * hB.1.isHermitian.eigenvalues i.2 : ℝ) : ℂ)) *
        (U ⊗ₖ V)ᴴ := by
      conv_lhs => rw [hUA, hVB]
      rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
        conjTranspose_kronecker]
      simp
    rw [hAB]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr
      (mul_nonneg (hA.1.eigenvalues_nonneg i.1) (hB.1.eigenvalues_nonneg i.2))
  · rw [trace_kronecker, hA.2, hB.2, one_mul]

private lemma ts_ptR_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceRight ρ) :=
  ts_mg_state (Equiv.refl _) h

private lemma ts_ptL_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceLeft ρ) :=
  ts_mg_state (Equiv.prodComm _ _) h

private lemma ts_ptR_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hB : B.trace = 1) :
    partialTraceRight (A ⊗ₖ B) = A := by
  ext a a'
  have : partialTraceRight (A ⊗ₖ B) a a' = ∑ j, A a a' * B j j := rfl
  rw [this, ← Finset.mul_sum]
  have h : ∑ j, B j j = 1 := hB
  rw [h, mul_one]

private lemma ts_ptL_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.trace = 1) :
    partialTraceLeft (A ⊗ₖ B) = B := by
  ext a a'
  have : partialTraceLeft (A ⊗ₖ B) a a' = ∑ j, A j j * B a a' := rfl
  rw [this, ← Finset.sum_mul]
  have h : ∑ j, A j j = 1 := hA
  rw [h, one_mul]

private lemma ts_trace_mix {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] (p : I → ℝ)
    (H : Matrix ι ι ℂ) (ρ : I → Matrix ι ι ℂ) :
    (H * ∑ l, ((p l : ℝ) : ℂ) • ρ l).trace.re = ∑ l, p l * (H * ρ l).trace.re := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-! ### Trace-norm and purified-distance properties -/

private lemma ts_traceNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma ts_traceNorm_conjTranspose (X : Matrix n n ℂ) :
    traceNorm Xᴴ = traceNorm X := by
  unfold traceNorm
  apply ts_eig_sum_fn ((Xᴴ)ᴴ * Xᴴ) (isHermitian_conjTranspose_mul_self Xᴴ) Real.sqrt
    (isHermitian_conjTranspose_mul_self X).eigenvalues
  rw [conjTranspose_conjTranspose, Matrix.charpoly_mul_comm]
  exact (isHermitian_conjTranspose_mul_self X).charpoly_eq

private lemma ts_traceNorm_eq_sum_abs {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  obtain ⟨U, hU, hUX⟩ := ts_spec_ex X hX
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hsq : Xᴴ * X = U * diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hX.eq]
    calc X * X
        = (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
          conv_lhs => rw [hUX]
      _ = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
          diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
          rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]
  unfold traceNorm
  have hcp : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hsq, Matrix.charpoly_mul_comm, ← mul_assoc, hU', one_mul, Matrix.charpoly_diagonal]
  rw [ts_eig_sum_fn (Xᴴ * X) (isHermitian_conjTranspose_mul_self X) Real.sqrt
    (fun i => hX.eigenvalues i ^ 2) hcp]
  refine Finset.sum_congr rfl fun i _ => Real.sqrt_sq_eq_abs _

private lemma ts_traceNorm_submatrix (e : m ≃ n) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    traceNorm (X.submatrix e e) = traceNorm X := by
  have hcp : (X.submatrix e e).charpoly = X.charpoly := by
    have := Matrix.charpoly_reindex e.symm X
    simpa [Matrix.reindex_apply] using this
  rw [ts_traceNorm_eq_sum_abs (hX.submatrix e), ts_traceNorm_eq_sum_abs hX]
  exact ts_eig_sum_fn (X.submatrix e e) (hX.submatrix e) abs hX.eigenvalues
    (by rw [hcp]; exact hX.charpoly_eq)

private lemma ts_opNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ opNorm X := norm_nonneg X

private lemma ts_abs_diag_conj_le_opNorm (U Y : Matrix n n ℂ) (hU' : Uᴴ * U = 1) (i : n) :
    ‖(Uᴴ * Y * U) i i‖ ≤ opNorm Y := by
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => U j i)
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : n, ‖U j i‖ ^ 2 = 1 := by
      have h1 : (Uᴴ * U) i i = 1 := by rw [hU', one_apply_eq]
      rw [Matrix.mul_apply] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, sq, mul_comm]
    rw [show (∑ j : n, ‖u.ofLp j‖ ^ 2) = ∑ j : n, ‖U j i‖ ^ 2 from rfl, hsum, Real.sqrt_one]
  have hinner : (Uᴴ * Y * U) i i = @inner ℂ _ _ u (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_assoc, Matrix.mul_apply]
    have hof : WithLp.ofLp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y u) = Y *ᵥ WithLp.ofLp u :=
      Matrix.ofLp_toEuclideanCLM Y u
    rw [hof]
    simp only [conjTranspose_apply, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, u]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hinner]
  calc ‖@inner ℂ _ _ u (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y u)‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y u‖ := norm_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y u‖ := by rw [hu, one_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y) u
    _ = opNorm Y := by
        rw [hu, mul_one, opNorm, Matrix.l2_opNorm_toEuclideanCLM]

private lemma ts_abs_re_trace_mul_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian) :
    |(Y * X).trace.re| ≤ opNorm Y * traceNorm X := by
  obtain ⟨U, hU, hUX⟩ := ts_spec_ex X hX
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have htr : (Y * X).trace =
      ∑ i, ((hX.eigenvalues i : ℝ) : ℂ) * (Uᴴ * Y * U) i i := by
    calc (Y * X).trace
        = (Y * (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ)).trace := by
          conv_lhs => rw [hUX]
      _ = ((Y * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (Y * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * Y * U) * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * Y * U)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ∑ i, ((hX.eigenvalues i : ℝ) : ℂ) * (Uᴴ * Y * U) i i := by
          simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum, ts_traceNorm_eq_sum_abs hX, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.re_ofReal_mul, abs_mul, mul_comm (opNorm Y)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (ts_abs_diag_conj_le_opNorm U Y hU' i))
    (abs_nonneg _)

private lemma ts_opNorm_unitary_le_one (S : Matrix n n ℂ) (hS : Sᴴ * S = 1) :
    opNorm S ≤ 1 := by
  rw [opNorm, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) S v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hof : WithLp.ofLp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) S v) = S *ᵥ WithLp.ofLp v :=
      Matrix.ofLp_toEuclideanCLM S v
    rw [hof]
    have h1 : (star (S *ᵥ v.ofLp) ⬝ᵥ (S *ᵥ v.ofLp)) = star v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS, Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
    convert hre using 1 <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;>
      · rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq, mul_comm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

private lemma ts_traceNorm_add_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have hAB : (A + B).IsHermitian := hA.add hB
  obtain ⟨U, hU, hUAB⟩ := ts_spec_ex (A + B) hAB
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  let s : n → ℝ := fun i => if 0 ≤ hAB.eigenvalues i then 1 else -1
  let S : Matrix n n ℂ := U * diagonal (fun i => ((s i : ℝ) : ℂ)) * Uᴴ
  have hS_unit : Sᴴ * S = 1 := by
    have hSh : Sᴴ = S := by
      simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
        Matrix.mul_assoc]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hSh]
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have hd : diagonal (fun i => ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, one_apply_eq, s]; split_ifs <;> norm_num
      · simp [hij]
    rw [hd, Matrix.one_mul, hU]
  have htr : (S * (A + B)).trace.re = traceNorm (A + B) := by
    rw [ts_traceNorm_eq_sum_abs hAB]
    have hmul : S * (A + B) = U * diagonal (fun i => ((s i * hAB.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hUAB]
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
        diagonal_mul_diagonal]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_re, s]
    split_ifs with hi
    · rw [one_mul, abs_of_nonneg hi]
    · push_neg at hi; rw [neg_one_mul, abs_of_neg hi]
  rw [← htr, mul_add, trace_add, Complex.add_re]
  have hS1 : opNorm S ≤ 1 := ts_opNorm_unitary_le_one S hS_unit
  have h1 := (le_abs_self _).trans ((ts_abs_re_trace_mul_le (Y := S) hA).trans
    (mul_le_of_le_one_left (ts_traceNorm_nonneg A) hS1))
  have h2 := (le_abs_self _).trans ((ts_abs_re_trace_mul_le (Y := S) hB).trans
    (mul_le_of_le_one_left (ts_traceNorm_nonneg B) hS1))
  linarith

private lemma ts_traceNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) :
    traceNorm (((c : ℝ) : ℂ) • X) = c * traceNorm X := by
  have hcX : (((c : ℝ) : ℂ) • X).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_smul, hX.eq]; simp
  obtain ⟨U, hU, hUX⟩ := ts_spec_ex X hX
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hcp : (((c : ℝ) : ℂ) • X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((c * hX.eigenvalues i : ℝ) : ℂ)) := by
    have h2 : ((c : ℝ) : ℂ) • X =
        U * diagonal (fun i => ((c * hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hUX]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h2, Matrix.charpoly_mul_comm, ← mul_assoc, hU', one_mul, Matrix.charpoly_diagonal]
  rw [ts_traceNorm_eq_sum_abs hcX, ts_traceNorm_eq_sum_abs hX, Finset.mul_sum]
  rw [ts_eig_sum_fn _ hcX abs (fun i => c * hX.eigenvalues i) hcp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg hc]

private lemma ts_traceNorm_sum_le {I : Type*} (s : Finset I) (c : I → ℝ)
    (hc : ∀ l ∈ s, 0 ≤ c l) (A : I → Matrix n n ℂ) (hA : ∀ l ∈ s, (A l).IsHermitian) :
    traceNorm (∑ l ∈ s, ((c l : ℝ) : ℂ) • A l) ≤ ∑ l ∈ s, c l * traceNorm (A l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : traceNorm (0 : Matrix n n ℂ) = 0 := by
      rw [ts_traceNorm_eq_sum_abs Matrix.isHermitian_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := (Matrix.isHermitian_zero (n := n) (α := ℂ)).eigenvalues_eq i
      simp at this; rw [this, abs_zero]
    linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have haH : (((c a : ℝ) : ℂ) • A a).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, (hA a (Finset.mem_insert_self a s)).eq]; simp
    have hsH : (∑ l ∈ s, ((c l : ℝ) : ℂ) • A l).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [conjTranspose_smul, (hA l (Finset.mem_insert_of_mem hl)).eq]; simp
    have h1 := ts_traceNorm_add_le haH hsH
    rw [ts_traceNorm_smul_nonneg (hc a (Finset.mem_insert_self a s))
      (hA a (Finset.mem_insert_self a s))] at h1
    have h2 := ih (fun l hl => hc l (Finset.mem_insert_of_mem hl))
      (fun l hl => hA l (Finset.mem_insert_of_mem hl))
    linarith

private lemma ts_traceNorm_block (M : K → Matrix C C ℂ) (hM : ∀ k, (M k).IsHermitian) :
    traceNorm (blockDiagonal M) = ∑ k, traceNorm (M k) := by
  choose U hU hUM using fun k => ts_spec_ex (M k) (hM k)
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  have h1 : blockDiagonal U * (blockDiagonal U)ᴴ = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hU]
    exact blockDiagonal_one
  have h1' : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := mul_eq_one_comm.mp h1
  have h2 : blockDiagonal M = blockDiagonal U *
      diagonal (fun i : C × K => (((hM i.2).eigenvalues i.1 : ℝ) : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [blockDiagonal_conjTranspose,
      ← blockDiagonal_diagonal (fun k c => (((hM k).eigenvalues c : ℝ) : ℂ)),
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg _ (funext fun k => hUM k)
  have hcp : (blockDiagonal M).charpoly =
      ∏ i : C × K, (Polynomial.X - Polynomial.C (((hM i.2).eigenvalues i.1 : ℝ) : ℂ)) := by
    rw [h2, Matrix.charpoly_mul_comm, ← mul_assoc, h1', one_mul, Matrix.charpoly_diagonal]
  rw [ts_traceNorm_eq_sum_abs hH,
    ts_eig_sum_fn _ hH abs (fun i : C × K => (hM i.2).eigenvalues i.1) hcp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => (ts_traceNorm_eq_sum_abs (hM k)).symm

private lemma ts_traceNorm_block' (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).IsHermitian)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    traceNorm X = ∑ k, traceNorm (M k) := by
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  rw [ts_block_eq e X M h, ts_traceNorm_submatrix _ hH, ts_traceNorm_block M hM]

private lemma ts_psdSqrt_herm {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (psdSqrt ρ).IsHermitian := by
  unfold psdSqrt
  have h : IsSelfAdjoint (cfc Real.sqrt ρ) := IsSelfAdjoint.cfc
  exact h

private lemma ts_purified_symm {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    purifiedDistance ρ σ = purifiedDistance σ ρ := by
  unfold purifiedDistance fidelity
  have h : (psdSqrt ρ * psdSqrt σ)ᴴ = psdSqrt σ * psdSqrt ρ := by
    rw [conjTranspose_mul, (ts_psdSqrt_herm hσ).eq, (ts_psdSqrt_herm hρ).eq]
  rw [← h, ts_traceNorm_conjTranspose]

private lemma ts_purified_nonneg (ρ σ : Matrix n n ℂ) : 0 ≤ purifiedDistance ρ σ :=
  Real.sqrt_nonneg _

/-! ### CPTP map combinators -/

private def ts_permMat {α β : Type*} [DecidableEq β] (e : α ≃ β) : Matrix β α ℂ :=
  fun b a => if e a = b then 1 else 0

private def ts_cptpReindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) : CPTPMap α β where
  numKraus := 1
  kraus := fun _ => ts_permMat e
  trace_preserving := by
    simp only [Fin.sum_univ_one]
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, ts_permMat]
    rw [Finset.sum_eq_single (e a)]
    · by_cases h : a = a'
      · subst h; simp
      · have hne : e a' ≠ e a := fun he => h (e.injective he.symm)
        simp [h, hne]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma ts_cptpReindex_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ : Matrix α α ℂ) :
    (ts_cptpReindex e).apply ρ = ρ.submatrix e.symm e.symm := by
  ext b b'
  change (∑ a : Fin 1, ts_permMat e * ρ * (ts_permMat e)ᴴ) b b' = ρ (e.symm b) (e.symm b')
  rw [Fin.sum_univ_one]
  simp only [Matrix.mul_apply, conjTranspose_apply, ts_permMat]
  rw [Finset.sum_eq_single (e.symm b')]
  · rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ ha
      have : e a ≠ b := fun h => ha (by rw [← h, e.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    have : e a' ≠ b' := fun h => ha' (by rw [← h, e.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def ts_cptpTraceLeft (E α : Type*) [Fintype E] [DecidableEq E]
    [Fintype α] [DecidableEq α] : CPTPMap (E × α) α where
  numKraus := Fintype.card E
  kraus := fun k => fun a (e, a') =>
    if e = (Fintype.equivFin E).symm k ∧ a = a' then 1 else 0
  trace_preserving := by
    let K (k : Fin (Fintype.card E)) : Matrix α (E × α) ℂ :=
      fun a x => if x.1 = (Fintype.equivFin E).symm k ∧ a = x.2 then 1 else 0
    have hK : ∀ k x a, (K k)ᴴ x a = star (K k a x) := fun _ _ _ => rfl
    change (∑ k : Fin (Fintype.card E), (K k)ᴴ * K k) = 1
    ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fintype.equivFin E e₁)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
      · rw [hK]
        simp only [K, Equiv.symm_apply_apply, apply_ite star, star_one,
          star_zero, true_and, and_self, ite_true, one_mul]
        by_cases h : (e₁, a₁) = (e₂, a₂)
        · cases h; simp
        · have hne : ¬ (e₂ = e₁ ∧ a₁ = a₂) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2)
          simp [h, hne]
      · intro b _ hb
        rw [hK]
        simp only [K, Equiv.symm_apply_apply, apply_ite star, star_one,
          star_zero, true_and, hb, ite_false, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : e₁ ≠ (Fintype.equivFin E).symm k := fun h =>
        hk (by rw [h, Equiv.apply_symm_apply])
      rw [hK]
      simp only [K, apply_ite star, star_one, star_zero, hne, false_and,
        ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma ts_cptpTraceLeft_apply (E α : Type*) [Fintype E] [DecidableEq E]
    [Fintype α] [DecidableEq α] (ρ : Matrix (E × α) (E × α) ℂ) :
    (ts_cptpTraceLeft E α).apply ρ = partialTraceLeft ρ := by
  let K (k : Fin (Fintype.card E)) : Matrix α (E × α) ℂ :=
    fun a x => if x.1 = (Fintype.equivFin E).symm k ∧ a = x.2 then 1 else 0
  have hK : ∀ k x a, (K k)ᴴ x a = star (K k a x) := fun _ _ _ => rfl
  ext a a'
  change (∑ k : Fin (Fintype.card E), K k * ρ * (K k)ᴴ) a a' = ∑ e : E, ρ (e, a) (e, a')
  rw [Matrix.sum_apply, ← (Fintype.equivFin E).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Fintype.equivFin E).symm k, a')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ((Fintype.equivFin E).symm k, a)]
    · rw [hK]
      simp only [K, apply_ite star, star_one, star_zero, and_self, ite_true,
        one_mul, mul_one]
    · intro x _ hx
      have : ¬ (x.1 = (Fintype.equivFin E).symm k ∧ a = x.2) :=
        fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2.symm)
      simp only [K, this, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have : ¬ (x.1 = (Fintype.equivFin E).symm k ∧ a' = x.2) :=
      fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2.symm)
    rw [hK]
    simp only [K, apply_ite star, star_one, star_zero, this, ite_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private def ts_cptpTensorRight {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : CPTPMap ι κ) (E : Type*) [Fintype E] [DecidableEq E] :
    CPTPMap (ι × E) (κ × E) where
  numKraus := Φ.numKraus
  kraus := fun a => Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ)
  trace_preserving := by
    have h : (∑ a : Fin Φ.numKraus,
        (Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ))) =
        (∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix E E ℂ) := by
      ext ⟨i₁, e₁⟩ ⟨i₂, e₂⟩
      simp only [Matrix.sum_apply, conjTranspose_kronecker, ← mul_kronecker_mul,
        conjTranspose_one, Matrix.one_mul, kronecker_apply, Finset.sum_mul]
    rw [h, Φ.trace_preserving, one_kronecker_one]

private lemma ts_cptpTensorRight_apply {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]
    (Φ : CPTPMap ι κ) (ρ : Matrix (ι × E) (ι × E) ℂ) :
    (ts_cptpTensorRight Φ E).apply ρ = Φ.applyLeft ρ := rfl

private lemma ts_cptpTensorRight_kron {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]
    (Φ : CPTPMap ι κ) (σ₁ : Matrix ι ι ℂ) (σ₂ : Matrix E E ℂ) :
    (ts_cptpTensorRight Φ E).apply (σ₁ ⊗ₖ σ₂) = Φ.apply σ₁ ⊗ₖ σ₂ := by
  ext ⟨k₁, e₁⟩ ⟨k₂, e₂⟩
  simp only [ts_cptpTensorRight, CPTPMap.apply, Matrix.sum_apply, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, kronecker_apply]
  exact (Finset.sum_mul Finset.univ (fun a => (Φ.kraus a * σ₁ * (Φ.kraus a)ᴴ) k₁ k₂) (σ₂ e₁ e₂)).symm

private lemma ts_applyLeft_apply {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]
    (Φ : CPTPMap ι κ) (ρ : Matrix (ι × E) (ι × E) ℂ) (k₁ k₂ : κ) (e₁ e₂ : E) :
    Φ.applyLeft ρ (k₁, e₁) (k₂, e₂) =
      ∑ a : Fin Φ.numKraus, ∑ i₁ : ι, ∑ i₂ : ι,
        Φ.kraus a k₁ i₁ * ρ (i₁, e₁) (i₂, e₂) * star (Φ.kraus a k₂ i₂) := by
  unfold CPTPMap.applyLeft
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ i₂ : ι,
      (∑ e : E, ((Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ)) * ρ) (k₁, e₁) (i₂, e) *
        (Φ.kraus a ⊗ₖ (1 : Matrix E E ℂ))ᴴ (i₂, e) (k₂, e₂)) =
      (∑ i₁ : ι, Φ.kraus a k₁ i₁ * ρ (i₁, e₁) (i₂, e₂)) * star (Φ.kraus a k₂ i₂) := by
    intro i₂
    rw [Finset.sum_eq_single e₂]
    · simp only [conjTranspose_kronecker, conjTranspose_one, kronecker_apply, conjTranspose_apply,
        Matrix.one_apply_eq, mul_one]
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single e₁]
      · simp only [kronecker_apply, Matrix.one_apply_eq, mul_one]
      · intro e _ he; simp only [kronecker_apply, Matrix.one_apply_ne (Ne.symm he), mul_zero, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro e _ he
      simp only [conjTranspose_kronecker, conjTranspose_one, kronecker_apply, Matrix.one_apply_ne he,
        mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  simp_rw [h1, Finset.sum_mul]
  exact Finset.sum_comm

private def ts_cptpComp {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (Ψ : CPTPMap β γ) (Φ : CPTPMap α β) : CPTPMap α γ where
  numKraus := Ψ.numKraus * Φ.numKraus
  kraus := fun k =>
    let ab := finProdFinEquiv.symm k
    Ψ.kraus ab.1 * Φ.kraus ab.2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, conjTranspose_mul, Matrix.mul_assoc]
    have hstep : ∀ a : Fin Ψ.numKraus,
        (∑ b : Fin Φ.numKraus, (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * (Ψ.kraus a * Φ.kraus b))) =
        ∑ b : Fin Φ.numKraus, (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
      intro a; refine Finset.sum_congr rfl fun b _ => by simp [Matrix.mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin Φ.numKraus,
        (∑ a : Fin Ψ.numKraus, (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b) =
        (Φ.kraus b)ᴴ * Φ.kraus b := by
      intro b
      have hfactor : (∑ a : Fin Ψ.numKraus, (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b) =
          (Φ.kraus b)ᴴ * (∑ a : Fin Ψ.numKraus, (Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
      rw [hfactor, Ψ.trace_preserving, Matrix.mul_one]
    simp_rw [hinner]
    exact Φ.trace_preserving

private lemma ts_cptpComp_apply {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (Ψ : CPTPMap β γ) (Φ : CPTPMap α β) (ρ : Matrix α α ℂ) :
    (ts_cptpComp Ψ Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  unfold CPTPMap.apply
  change (∑ k : Fin (Ψ.numKraus * Φ.numKraus),
      (Ψ.kraus (finProdFinEquiv.symm k).1 * Φ.kraus (finProdFinEquiv.symm k).2) * ρ *
      (Ψ.kraus (finProdFinEquiv.symm k).1 * Φ.kraus (finProdFinEquiv.symm k).2)ᴴ) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma ts_cptp_isState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (Φ : CPTPMap α β) {ρ : Matrix α α ℂ} (hρ : IsState ρ) :
    IsState (Φ.apply ρ) := by
  constructor
  · exact Matrix.posSemidef_sum _ fun a _ => hρ.1.mul_mul_conjTranspose_same (Φ.kraus a)
  · simp only [CPTPMap.apply, Matrix.trace_sum]
    have h1 : ∀ a, (Φ.kraus a * ρ * (Φ.kraus a)ᴴ).trace = ((Φ.kraus a)ᴴ * Φ.kraus a * ρ).trace := by
      intro a
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [h1, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.trace_preserving, Matrix.one_mul]
    exact hρ.2

private lemma ts_purified_submatrix (hExt : TwoScaleExternalInputs)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) {ρ σ : Matrix α α ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    purifiedDistance (ρ.submatrix e e) (σ.submatrix e e) = purifiedDistance ρ σ := by
  apply le_antisymm
  · have h := hExt.purified_dpi (ts_cptpReindex e.symm) ρ σ hρ hσ
    simpa [ts_cptpReindex_apply] using h
  · have h := hExt.purified_dpi (ts_cptpReindex e) (ρ.submatrix e e) (σ.submatrix e e)
      (ts_submatrix_state e hρ) (ts_submatrix_state e hσ)
    have h1 : (ρ.submatrix e e).submatrix e.symm e.symm = ρ := by
      ext a b; simp [submatrix_apply]
    have h2 : (σ.submatrix e e).submatrix e.symm e.symm = σ := by
      ext a b; simp [submatrix_apply]
    simpa [ts_cptpReindex_apply, h1, h2] using h

private lemma ts_purified_ptL_le (hExt : TwoScaleExternalInputs)
    {E α : Type} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
    {ρ σ : Matrix (E × α) (E × α) ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    purifiedDistance (partialTraceLeft ρ) (partialTraceLeft σ) ≤ purifiedDistance ρ σ := by
  have h := hExt.purified_dpi (ts_cptpTraceLeft E α) ρ σ hρ hσ
  simpa [ts_cptpTraceLeft_apply] using h

private lemma ts_purified_mg_le (hExt : TwoScaleExternalInputs)
    {P D T : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
    [Fintype T] [DecidableEq T] (e : P × D ≃ T) {ρ σ : Matrix T T ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) :
    purifiedDistance (ts_mg e ρ) (ts_mg e σ) ≤ purifiedDistance ρ σ := by
  let e' : D × P ≃ T := (Equiv.prodComm D P).trans e
  have h1 : ts_mg e ρ = partialTraceLeft (ρ.submatrix e' e') := by
    ext a b; rfl
  have h2 : ts_mg e σ = partialTraceLeft (σ.submatrix e' e') := by
    ext a b; rfl
  rw [h1, h2]
  exact (ts_purified_ptL_le hExt (ts_submatrix_state e' hρ) (ts_submatrix_state e' hσ)).trans_eq
    (ts_purified_submatrix hExt e' hρ hσ)

/-! ### Binary entropy and Cauchy–Schwarz helpers -/

private lemma ts_binEntropy_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    Real.binEntropy a ≤ Real.binEntropy b := by
  have hmono : MonotoneOn Real.binEntropy (Set.Icc 0 2⁻¹) := Real.binEntropy_strictMonoOn.monotoneOn
  have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [h2] at hmono
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

private lemma ts_winter_binEntropy_le {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 2) :
    (1 + ε) * Real.binEntropy (ε / (1 + ε)) ≤ 2 * Real.binEntropy δ := by
  have h1p : (1 : ℝ) ≤ 1 + ε := by linarith
  have hdiv_nonneg : 0 ≤ ε / (1 + ε) := div_nonneg hε (by linarith)
  have hdiv_le : ε / (1 + ε) ≤ ε := div_le_self hε h1p
  have hbe : Real.binEntropy (ε / (1 + ε)) ≤ Real.binEntropy δ :=
    ts_binEntropy_le_of_le hdiv_nonneg (hdiv_le.trans hεδ) hδ
  have hbe_nonneg : 0 ≤ Real.binEntropy δ :=
    Real.binEntropy_nonneg (hε.trans hεδ) (by linarith)
  nlinarith

private lemma ts_sum_mul_sqrt_le {I : Type*} [Fintype I] (p a : I → ℝ)
    (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1) (ha : ∀ l, 0 ≤ a l) :
    ∑ l, p l * Real.sqrt (a l) ≤ Real.sqrt (∑ l, p l * a l) := by
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun l => Real.sqrt (p l)) (fun l => Real.sqrt (p l) * Real.sqrt (a l))
  have hL : ∑ l : I, Real.sqrt (p l) * (Real.sqrt (p l) * Real.sqrt (a l)) =
      ∑ l : I, p l * Real.sqrt (a l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp l)]
  have hR1 : ∑ l : I, Real.sqrt (p l) ^ 2 = 1 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun l _ => Real.sq_sqrt (hp l)
  have hR2 : ∑ l : I, (Real.sqrt (p l) * Real.sqrt (a l)) ^ 2 = ∑ l : I, p l * a l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp l), Real.sq_sqrt (ha l)]
  rw [hL, hR1, hR2, one_mul] at hcs
  exact hcs

private lemma ts_mutualInfo_nonneg (hSSA : StrongSubadditivityInput)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    0 ≤ mutualInfo ρ := by
  let e : α × Unit × β ≃ α × β :=
    { toFun := fun x => (x.1, x.2.2)
      invFun := fun x => (x.1, (), x.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h := hSSA.ssa (ρ.submatrix e e) (ts_submatrix_state e hρ)
  unfold condMutualInfo at h
  unfold mutualInfo
  have h1 : vonNeumannEntropy (ρ.submatrix e e) = vonNeumannEntropy ρ :=
    ts_ent_submatrix e ρ hρ.1.isHermitian
  have h2 : vonNeumannEntropy (partialTraceRight (assocMatrix (ρ.submatrix e e))) =
      vonNeumannEntropy (partialTraceRight ρ) := by
    let e1 : α × Unit ≃ α := Equiv.prodPUnit α
    have hsub : partialTraceRight (assocMatrix (ρ.submatrix e e)) =
        (partialTraceRight ρ).submatrix e1 e1 := by
      ext ⟨a, _⟩ ⟨a', _⟩; rfl
    rw [hsub, ts_ent_submatrix e1 _ (ts_ptR_state hρ).1.isHermitian]
  have h3 : vonNeumannEntropy (partialTraceLeft (ρ.submatrix e e)) =
      vonNeumannEntropy (partialTraceLeft ρ) := by
    let e2 : Unit × β ≃ β := Equiv.punitProd β
    have hsub : partialTraceLeft (ρ.submatrix e e) =
        (partialTraceLeft ρ).submatrix e2 e2 := by
      ext ⟨_, b⟩ ⟨_, b'⟩; rfl
    rw [hsub, ts_ent_submatrix e2 _ (ts_ptL_state hρ).1.isHermitian]
  have h4 : vonNeumannEntropy (partialTraceRight (partialTraceLeft (ρ.submatrix e e))) = 0 := by
    have htr1 : partialTraceRight (partialTraceLeft (ρ.submatrix e e)) = (1 : Matrix Unit Unit ℂ) := by
      ext ⟨⟩ ⟨⟩
      have htr : (ρ.submatrix e e).trace = 1 := (ts_submatrix_state e hρ).2
      simp only [partialTraceRight, partialTraceLeft, one_apply_eq]
      rw [← htr]
      unfold Matrix.trace
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.diag_apply]
      exact Finset.sum_comm
    rw [htr1]
    rw [ts_ent_conj 1 Matrix.isHermitian_one 1 (by simp) (fun _ => 1) (by simp)]
    simp
  rw [h1, h2, h3, h4] at h
  linarith

end TwoScaleAux

/-! ### SSA leaf chain and full-Hamiltonian trace decomposition -/

section TwoScaleGeometry

private lemma ts_ssa_mg (hSSA : StrongSubadditivityInput) {α β γ T : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype T] [DecidableEq T] (e : α × β × γ ≃ T) (ρ : Matrix T T ℂ) (hρ : IsState ρ) :
    0 ≤ vonNeumannEntropy (fun x y : α × β => ∑ c, ρ (e (x.1, x.2, c)) (e (y.1, y.2, c))) +
      vonNeumannEntropy (fun x y : β × γ => ∑ a, ρ (e (a, x)) (e (a, y))) -
      vonNeumannEntropy (fun x y : β => ∑ c, ∑ a, ρ (e (a, x, c)) (e (a, y, c))) -
      vonNeumannEntropy ρ := by
  have hs := ts_submatrix_state e hρ
  have h := hSSA.ssa (ρ.submatrix e e) hs
  unfold condMutualInfo at h
  rw [ts_ent_submatrix e ρ hρ.1.isHermitian] at h
  exact h

private def ts_gl {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) : ∀ j, β j :=
  fun j => if h : j = i then h ▸ m else o ⟨j, h⟩

private lemma ts_gl_self {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    ts_gl i m o i = m := by simp [ts_gl]

private lemma ts_gl_ne {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) {j : J} (h : j ≠ i) :
    ts_gl i m o j = o ⟨j, h⟩ := by simp [ts_gl, h]

private lemma ts_gl_res {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    (fun j : {j : J // j ≠ i} => ts_gl i m o j.1) = o :=
  funext fun j => ts_gl_ne i m o j.2

private lemma ts_gl_eta {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (f : ∀ j, β j) : ts_gl i (f i) (fun j => f j.1) = f := by
  funext j
  by_cases h : j = i
  · subst h; rw [ts_gl_self]
  · rw [ts_gl_ne i _ _ h]

private lemma ts_gl_ne_iff {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m m' : β i) (o o' : ∀ j : {j : J // j ≠ i}, β j.1) :
    (∀ j, j ≠ i → ts_gl i m o j = ts_gl i m' o' j) ↔ o = o' := by
  constructor
  · intro h; funext j; have := h j.1 j.2
    rwa [ts_gl_ne i m o j.2, ts_gl_ne i m' o' j.2] at this
  · rintro rfl j hj; rw [ts_gl_ne i m o hj, ts_gl_ne i m' o hj]

private def ts_eR {J : Type} [DecidableEq J] {β : J → Type} (H : Type) (i : J) :
    β i × (H × (∀ j : {j : J // j ≠ i}, β j.1)) ≃ H × (∀ j, β j) where
  toFun x := (x.2.1, ts_gl i x.1 x.2.2)
  invFun z := (z.2 i, (z.1, fun j => z.2 j.1))
  left_inv := by rintro ⟨m, h, o⟩; exact Prod.ext (ts_gl_self i m o) (Prod.ext rfl (ts_gl_res i m o))
  right_inv := by rintro ⟨h, f⟩; exact Prod.ext rfl (ts_gl_eta i f)

private def ts_spl {J : Type} [DecidableEq J] {β : J → Type} (i : J) :
    β i × (∀ j : {j : J // j ≠ i}, β j.1) ≃ (∀ j, β j) where
  toFun x := ts_gl i x.1 x.2
  invFun z := (z i, fun j => z j.1)
  left_inv := by rintro ⟨m, o⟩; exact Prod.ext (ts_gl_self i m o) (ts_gl_res i m o)
  right_inv := fun f => ts_gl_eta i f

private lemma ts_sum_gl {J : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] (i : J) (F : (∀ j, β j) → ℂ) :
    ∑ x, F x = ∑ t, ∑ o, F (ts_gl i t o) := by
  rw [← (ts_spl (β := β) i).sum_comp, Fintype.sum_prod_type]; rfl

private lemma ts_sum_reset {J : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (k : J) (c : β k) (g : (∀ j, β j) → ℂ) :
    ∑ o : ∀ j, β j, (if o k = c then ∑ t, g (ts_gl k t (fun j => o j.1)) else 0) = ∑ o, g o := by
  rw [ts_sum_gl k, ts_sum_gl k]
  simp only [ts_gl_self, ts_gl_res]
  rw [Finset.sum_eq_single c]
  · simp only [ite_true]; exact Finset.sum_comm
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ c) h

private def ts_RR {J H : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (x0 : ∀ j, β j) (k : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ :=
  fun z z' => if z.2 k = x0 k ∧ z'.2 k = x0 k then
    ∑ t, ρ (z.1, ts_gl k t (fun j => z.2 j.1)) (z'.1, ts_gl k t (fun j => z'.2 j.1)) else 0

private def ts_NN {J H : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (k : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (H × (∀ j : {j : J // j ≠ k}, β j.1)) (H × (∀ j : {j : J // j ≠ k}, β j.1)) ℂ :=
  ts_mg ((Equiv.prodComm _ _).trans (ts_eR H k)) ρ

private lemma ts_RR_apply {J H : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (x0 : ∀ j, β j) (k : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ)
    (t : β k) (w : H × (∀ j : {j : J // j ≠ k}, β j.1))
    (t' : β k) (w' : H × (∀ j : {j : J // j ≠ k}, β j.1)) :
    ts_RR x0 k ρ (ts_eR H k (t, w)) (ts_eR H k (t', w')) =
      if t = t' then (if t = x0 k then ts_NN k ρ else 0) w w' else 0 := by
  have h1 : ts_RR x0 k ρ (ts_eR H k (t, w)) (ts_eR H k (t', w')) =
      if ts_gl k t w.2 k = x0 k ∧ ts_gl k t' w'.2 k = x0 k then
        ∑ s, ρ (w.1, ts_gl k s (fun j => ts_gl k t w.2 j.1))
          (w'.1, ts_gl k s (fun j => ts_gl k t' w'.2 j.1)) else 0 := rfl
  rw [h1]; simp only [ts_gl_self, ts_gl_res]
  by_cases ht : t = x0 k
  · by_cases ht' : t' = x0 k
    · rw [if_pos ⟨ht, ht'⟩, if_pos (ht.trans ht'.symm), if_pos ht]; rfl
    · rw [if_neg (fun h => ht' h.2), if_neg (fun h : t = t' => ht' (h ▸ ht))]
  · rw [if_neg (fun h => ht h.1), if_neg ht]; simp

private def ts_eL {J H B D : Type} [DecidableEq J] {β : J → Type}
    (b : B × D ≃ H) (i : J) :
    (β i × B) × (D × (∀ j : {j : J // j ≠ i}, β j.1)) ≃ H × (∀ j, β j) where
  toFun x := (b (x.1.2, x.2.1), ts_gl i x.1.1 x.2.2)
  invFun z := ((z.2 i, (b.symm z.1).1), ((b.symm z.1).2, fun j => z.2 j.1))
  left_inv := by rintro ⟨⟨t, b0⟩, ⟨d, o⟩⟩; simp only [ts_gl_self, ts_gl_res, Equiv.symm_apply_apply]
  right_inv := by rintro ⟨h, f⟩; simp only [ts_gl_eta, Prod.mk.eta, Equiv.apply_symm_apply]

private def ts_leaf {J H B D : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] [Fintype D]
    (b : B × D ≃ H) (i : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (β i × B) (β i × B) ℂ :=
  fun x y => ∑ d, ∑ o, ρ (b (x.2, d), ts_gl i x.1 o) (b (y.2, d), ts_gl i y.1 o)

private lemma ts_leaf_chain {J H : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {β : J → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    (hSSA : StrongSubadditivityInput) (x0 : ∀ j, β j)
    {B D : J → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (b : ∀ i, B i × D i ≃ H)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) (h : IsState ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (partialTraceRight ρ) +
      ∑ i, condEntropy (ts_leaf (b i) i ρ) := by
  have hNN_st : ∀ k {η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ},
      IsState η → IsState (ts_NN k η) := fun k _ hη => ts_mg_state _ hη
  have hRR_st : ∀ k {η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ},
      IsState η → IsState (ts_RR x0 k η) := by
    intro k η hη
    refine ⟨ts_block_psd (ts_eR H k) _ (fun t => if t = x0 k then ts_NN k η else 0)
      (fun t => by split_ifs; exact (hNN_st k hη).1; exact Matrix.PosSemidef.zero)
      (fun t w t' w' => ts_RR_apply x0 k η t w t' w'), ?_⟩
    rw [ts_block_trace (ts_eR H k) _ (fun t => if t = x0 k then ts_NN k η else 0)
      (fun t w t' w' => ts_RR_apply x0 k η t w t' w'), Finset.sum_eq_single (x0 k)]
    · simp only [ite_true]; exact (hNN_st k hη).2
    · intro c _ hc; simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hRR_ent : ∀ k {η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ},
      IsState η → vonNeumannEntropy (ts_RR x0 k η) = vonNeumannEntropy (ts_NN k η) := by
    intro k η hη
    rw [ts_ent_block' (ts_eR H k) _ (fun t => if t = x0 k then ts_NN k η else 0)
      (fun t => by split_ifs; exact (hNN_st k hη).1.isHermitian; exact Matrix.isHermitian_zero)
      (fun t w t' w' => ts_RR_apply x0 k η t w t' w'), Finset.sum_eq_single (x0 k)]
    · simp only [ite_true]
    · intro c _ hc; simp only [hc, ite_false]; exact ts_ent_zero
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hRR_ptR : ∀ k (η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ),
      partialTraceRight (ts_RR x0 k η) = partialTraceRight η := by
    intro k η; ext a a'
    have := ts_sum_reset k (x0 k) (fun x => η (a, x) (a', x))
    rw [partialTraceRight, partialTraceRight, ← this]
    exact Finset.sum_congr rfl fun x _ => by simp only [ts_RR, and_self]
  have hRR_leaf : ∀ k i (hik : i ≠ k) (η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ),
      ts_leaf (b i) i (ts_RR x0 k η) = ts_leaf (b i) i η := by
    intro k i hik η; ext x y; unfold ts_leaf
    refine Finset.sum_congr rfl fun d _ => ?_
    have hs := ts_sum_reset (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ (x0 k)
      (fun o => η (b i (x.2, d), ts_gl i x.1 o) (b i (y.2, d), ts_gl i y.1 o))
    rw [← hs]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hg : ∀ (m : β i) (t : β k),
        ts_gl k t (fun j => ts_gl i m o j.1) =
          ts_gl i m (ts_gl (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ t
            (fun j => o j.1)) := by
      intro m t; funext j
      by_cases hj : j = k
      · subst hj; rw [ts_gl_self, ts_gl_ne i _ _ hik.symm]
        exact (ts_gl_self (β := fun j : {j : J // j ≠ i} => β j.1) ⟨j, hik.symm⟩ t _).symm
      · rw [ts_gl_ne k _ _ hj]
        by_cases hji : j = i
        · subst hji; rw [ts_gl_self, ts_gl_self]
        · rw [ts_gl_ne i _ _ hji, ts_gl_ne i _ _ hji]
          exact (ts_gl_ne (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ t
            (fun j1 => o j1.1) (j := ⟨j, hji⟩) (fun h => hj (congrArg Subtype.val h))).symm
    simp only [ts_RR, hg, ts_gl_ne i _ _ hik.symm, and_self]
  have hstep : ∀ k {η : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ}, IsState η →
      vonNeumannEntropy η ≤ vonNeumannEntropy (ts_RR x0 k η) + condEntropy (ts_leaf (b k) k η) := by
    intro k η hη
    have hs := ts_ssa_mg hSSA ((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) η hη
    let e' : B k × (D k × (∀ j : {j : J // j ≠ k}, β j.1)) ≃
        H × (∀ j : {j : J // j ≠ k}, β j.1) :=
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (b k) (Equiv.refl _))
    have t1 : vonNeumannEntropy (fun x y : β k × B k =>
        ∑ c, η (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (x.1, x.2, c))
          (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (y.1, y.2, c)))
        = vonNeumannEntropy (ts_leaf (b k) k η) := by
      congr 1; ext x y; rw [Fintype.sum_prod_type]; rfl
    have t2 : vonNeumannEntropy (fun x y : B k × (D k × (∀ j : {j : J // j ≠ k}, β j.1)) =>
        ∑ a, η (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (a, x))
          (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (a, y)))
        = vonNeumannEntropy (ts_NN k η) := by
      rw [← ts_ent_submatrix e' (ts_NN k η) (hNN_st k hη).1.isHermitian]; rfl
    have t3 : vonNeumannEntropy (fun x y : B k =>
        ∑ c, ∑ a, η (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (a, x, c))
          (((Equiv.prodAssoc _ _ _).symm.trans (ts_eL (b k) k)) (a, y, c)))
        = vonNeumannEntropy (partialTraceLeft (ts_leaf (b k) k η)) := by
      congr 1; ext x y; rw [partialTraceLeft, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]; rfl
    rw [t1, t2, t3] at hs; rw [hRR_ent k hη, condEntropy]; linarith
  have haux : ∀ s : Finset J, ∃ ρ' : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ, IsState ρ' ∧
      partialTraceRight ρ' = partialTraceRight ρ ∧
      (∀ i, i ∉ s → ts_leaf (b i) i ρ' = ts_leaf (b i) i ρ) ∧
      (∀ i ∈ s, ∀ z z', (z.2 i ≠ x0 i ∨ z'.2 i ≠ x0 i) → ρ' z z' = 0) ∧
      vonNeumannEntropy ρ ≤ vonNeumannEntropy ρ' + ∑ i ∈ s, condEntropy (ts_leaf (b i) i ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨ρ, h, rfl, fun _ _ => rfl, by simp, by simp⟩
    | insert k s hk ih =>
      obtain ⟨ρ', h1, h2, h3, h4, h5⟩ := ih
      refine ⟨ts_RR x0 k ρ', hRR_st k h1, (hRR_ptR k ρ').trans h2, ?_, ?_, ?_⟩
      · intro i hi; rw [Finset.mem_insert, not_or] at hi
        rw [hRR_leaf k i hi.1 ρ', h3 i hi.2]
      · intro i hi z z' hz
        by_cases hik : i = k
        · subst hik; unfold ts_RR; rw [if_neg]; rintro ⟨a1, a2⟩; rcases hz with hz | hz <;> tauto
        · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
          unfold ts_RR; split_ifs
          · refine Finset.sum_eq_zero fun t _ => h4 i his _ _ ?_
            simp only [ts_gl_ne k t _ hik]; exact hz
          · rfl
      · have := hstep k h1; rw [h3 k hk] at this; rw [Finset.sum_insert hk]; linarith
  obtain ⟨ρ', h1, h2, -, h4, h5⟩ := haux Finset.univ
  have hz : ∀ z z', (z.2 ≠ x0 ∨ z'.2 ≠ x0) → ρ' z z' = 0 := by
    intro z z' hzz; rcases hzz with hzz | hzz
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz; exact h4 i (Finset.mem_univ i) z z' (Or.inl hi)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz; exact h4 i (Finset.mem_univ i) z z' (Or.inr hi)
  have hpt : ∀ a a', partialTraceRight ρ' a a' = ρ' (a, x0) (a', x0) := by
    intro a a'; unfold partialTraceRight
    rw [Finset.sum_eq_single x0]
    · intro x _ hx; exact hz _ _ (Or.inl hx)
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hps : IsState (partialTraceRight ρ') := ts_ptR_state h1
  have he : vonNeumannEntropy ρ' = vonNeumannEntropy (partialTraceRight ρ') := by
    rw [ts_ent_block' (Equiv.prodComm _ _) ρ'
      (fun x => if x = x0 then partialTraceRight ρ' else 0)]
    · rw [Finset.sum_eq_single x0]
      · simp only [ite_true]
      · intro x _ hx; simp only [hx, ite_false]; exact ts_ent_zero
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro x; by_cases hx : x = x0
      · simp only [hx, ite_true]; exact hps.1.isHermitian
      · simp only [hx, ite_false]; exact Matrix.isHermitian_zero
    · intro x a x' a'
      change ρ' (a, x) (a', x') = _
      by_cases hx : x = x0
      · by_cases hx' : x' = x0
        · subst hx; subst hx'; simp only [ite_true]; exact (hpt a a').symm
        · rw [hz _ _ (Or.inr hx'), if_neg (fun h : x = x' => hx' (h ▸ hx))]
      · rw [hz _ _ (Or.inl hx), if_neg hx]; simp
  rw [he, h2] at h5; exact h5

private abbrev ts_OM (G : VariationalGeometry) (i : Fin G.p) : Type :=
  G.A_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.M j.1)
private abbrev ts_ON (G : VariationalGeometry) (i : Fin G.p) : Type :=
  G.V_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.N j.1)

private def ts_eBB (G : VariationalGeometry) (i : Fin G.p) :
    G.B i × (ts_OM G i × ts_ON G i) ≃ G.A × G.V :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (ts_eR (β := G.M) G.A_rest i) (ts_eR (β := G.N) G.V_rest i))

private lemma ts_traceAVToB_eq (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    G.traceAVToB i ρ = ts_mg (ts_eBB G i) ρ := by
  ext x y; rw [ts_mg, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]; rfl

private lemma ts_traceAVToB_kron (G : VariationalGeometry) (i : Fin G.p)
    (θ : Matrix G.A G.A ℂ) (β : Matrix G.V G.V ℂ) :
    G.traceAVToB i (θ ⊗ₖ β) = G.traceToM i θ ⊗ₖ G.traceToN i β := by
  ext ⟨m, n⟩ ⟨m', n'⟩
  simp only [VariationalGeometry.traceAVToB, VariationalGeometry.traceToM,
    VariationalGeometry.traceToN, kronecker_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun oM _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rV _ => ?_
  rw [Finset.mul_sum]

private lemma ts_traceAVToB_ptR (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    partialTraceRight (G.traceAVToB i ρ) = G.traceToM i (partialTraceRight ρ) := by
  ext m m'
  simp only [partialTraceRight, VariationalGeometry.traceAVToB, VariationalGeometry.traceToM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun oM _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun rV _ => ?_
  rw [ts_sum_gl (β := G.N) i]
  rfl

private lemma ts_traceAVToB_ptL (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    partialTraceLeft (G.traceAVToB i ρ) = G.traceToN i (partialTraceLeft ρ) := by
  ext n n'
  simp only [partialTraceLeft, VariationalGeometry.traceAVToB, VariationalGeometry.traceToN]
  have hswap : ∀ (F : G.M i → G.A_rest → (∀ j : {j : Fin G.p // j ≠ i}, G.M j) →
      G.V_rest → (∀ j : {j : Fin G.p // j ≠ i}, G.N j) → ℂ),
      (∑ m, ∑ rA, ∑ oM, ∑ rV, ∑ oN, F m rA oM rV oN) =
      ∑ rV, ∑ oN, ∑ rA, ∑ m, ∑ oM, F m rA oM rV oN := by
    intro F
    calc ∑ m, ∑ rA, ∑ oM, ∑ rV, ∑ oN, F m rA oM rV oN
        = ∑ m, ∑ rA, ∑ rV, ∑ oM, ∑ oN, F m rA oM rV oN :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun rA _ => Finset.sum_comm
      _ = ∑ m, ∑ rV, ∑ rA, ∑ oM, ∑ oN, F m rA oM rV oN :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ rV, ∑ m, ∑ rA, ∑ oM, ∑ oN, F m rA oM rV oN := Finset.sum_comm
      _ = ∑ rV, ∑ m, ∑ rA, ∑ oN, ∑ oM, F m rA oM rV oN :=
          Finset.sum_congr rfl fun rV _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun rA _ => Finset.sum_comm
      _ = ∑ rV, ∑ m, ∑ oN, ∑ rA, ∑ oM, F m rA oM rV oN :=
          Finset.sum_congr rfl fun rV _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ rV, ∑ oN, ∑ m, ∑ rA, ∑ oM, F m rA oM rV oN :=
          Finset.sum_congr rfl fun rV _ => Finset.sum_comm
      _ = ∑ rV, ∑ oN, ∑ rA, ∑ m, ∑ oM, F m rA oM rV oN :=
          Finset.sum_congr rfl fun rV _ => Finset.sum_congr rfl fun oN _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun rV _ => Finset.sum_congr rfl fun oN _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [ts_sum_gl (β := G.M) i]
  rfl

private lemma ts_trace_full (G : VariationalGeometry)
    (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) :
    (G.fullHamiltonian HA HV Hleaf * ρ).trace.re =
      (HA * partialTraceRight (partialTraceRight (assocMatrix ρ))).trace.re +
      (HV * partialTraceLeft (partialTraceRight (assocMatrix ρ))).trace.re +
      ∑ i, (Hleaf i * G.traceAVXToLeaf i ρ).trace.re := by
  have h1 : (G.embedA HA * ρ).trace =
      (HA * partialTraceRight (partialTraceRight (assocMatrix ρ))).trace := by
    rw [ts_mg_trace_mul (Equiv.refl (G.A × (G.V × G.X))) HA (G.embedA HA) ρ]
    · congr 2; ext a b; rw [ts_mg, Fintype.sum_prod_type]; rfl
    · intro a d b d'
      change (HA ⊗ₖ (1 : Matrix (G.V × G.X) (G.V × G.X) ℂ)) (a, d) (b, d') = _
      rw [kronecker_apply, Matrix.one_apply]; simp
  have h2 : (G.embedV HV * ρ).trace =
      (HV * partialTraceLeft (partialTraceRight (assocMatrix ρ))).trace := by
    let e : G.V × (G.A × G.X) ≃ G.A × G.V × G.X :=
      { toFun := fun x => (x.2.1, x.1, x.2.2)
        invFun := fun x => (x.2.1, x.1, x.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ts_mg_trace_mul e HV (G.embedV HV) ρ]
    · congr 2; ext a b; rw [ts_mg, Fintype.sum_prod_type]; rfl
    · rintro v ⟨a, x⟩ v' ⟨a', x'⟩
      change ((1 : Matrix G.A G.A ℂ) ⊗ₖ (HV ⊗ₖ (1 : Matrix G.X G.X ℂ))) (a, v, x) (a', v', x') = _
      rw [kronecker_apply, kronecker_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = a' <;> by_cases h' : x = x' <;> simp [h, h']
  have h3 : ∀ i, (G.embedLeaf i (Hleaf i) * ρ).trace =
      (Hleaf i * G.traceAVXToLeaf i ρ).trace := by
    classical
    intro i
    let e := (ts_eL (β := G.X_leaf) (ts_eBB G i) i).trans (Equiv.prodAssoc G.A G.V G.X)
    rw [ts_mg_trace_mul e (Hleaf i) (G.embedLeaf i (Hleaf i)) ρ]
    · congr 2; ext x y
      rw [ts_mg, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      have hcomm : ∀ (F : G.A_rest → (∀ j : {j : Fin G.p // j ≠ i}, G.M j) →
          G.V_rest → (∀ j : {j : Fin G.p // j ≠ i}, G.N j) →
          (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j) → ℂ),
          (∑ rA, ∑ oM, ∑ rV, ∑ oN, ∑ oX, F rA oM rV oN oX) =
          (∑ rA, ∑ oM, ∑ rV, ∑ oN, ∑ oX, F rA oM rV oN oX) := fun _ => rfl
      rfl
    · rintro ⟨t, m, v⟩ ⟨⟨⟨rA, oM⟩, ⟨rV, oN⟩⟩, oX⟩ ⟨t', m', v'⟩ ⟨⟨⟨rA', oM'⟩, ⟨rV', oN'⟩⟩, oX'⟩
      change (if rA = rA' ∧ (∀ j, j ≠ i → ts_gl i m oM j = ts_gl i m' oM' j) ∧ rV = rV' ∧
          (∀ j, j ≠ i → ts_gl i v oN j = ts_gl i v' oN' j) ∧
          (∀ j, j ≠ i → ts_gl i t oX j = ts_gl i t' oX' j) then
          Hleaf i (ts_gl i t oX i, ts_gl i m oM i, ts_gl i v oN i)
                  (ts_gl i t' oX' i, ts_gl i m' oM' i, ts_gl i v' oN' i)
          else 0) = _
      simp only [ts_gl_ne_iff, ts_gl_self, Prod.mk.injEq, and_assoc]
  unfold VariationalGeometry.fullHamiltonian
  rw [add_mul, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum,
    h1, h2, Complex.add_re, Complex.add_re, Complex.re_sum]
  simp only [h3]

private lemma ts_full_herm (G : VariationalGeometry)
    (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hA : HA.IsHermitian) (hV : HV.IsHermitian) (hl : ∀ i, (Hleaf i).IsHermitian) :
    (G.fullHamiltonian HA HV Hleaf).IsHermitian := by
  have h1 : (G.embedA HA).IsHermitian := by
    unfold VariationalGeometry.embedA Matrix.IsHermitian
    rw [conjTranspose_kronecker, hA.eq, conjTranspose_one]
  have h2 : (G.embedV HV).IsHermitian := by
    unfold VariationalGeometry.embedV Matrix.IsHermitian
    rw [conjTranspose_kronecker, conjTranspose_kronecker, hV.eq, conjTranspose_one,
      conjTranspose_one]
  have h3 : ∀ i, (G.embedLeaf i (Hleaf i)).IsHermitian := by
    intro i
    ext x y
    rw [conjTranspose_apply]
    unfold VariationalGeometry.embedLeaf
    by_cases hc : x.1.1 = y.1.1 ∧ (∀ j, j ≠ i → x.1.2 j = y.1.2 j) ∧
        x.2.1.1 = y.2.1.1 ∧ (∀ j, j ≠ i → x.2.1.2 j = y.2.1.2 j) ∧
        (∀ j, j ≠ i → x.2.2 j = y.2.2 j)
    · have hcs : y.1.1 = x.1.1 ∧ (∀ j, j ≠ i → y.1.2 j = x.1.2 j) ∧
          y.2.1.1 = x.2.1.1 ∧ (∀ j, j ≠ i → y.2.1.2 j = x.2.1.2 j) ∧
          (∀ j, j ≠ i → y.2.2 j = x.2.2 j) :=
        ⟨hc.1.symm, fun j hj => (hc.2.1 j hj).symm, hc.2.2.1.symm,
         fun j hj => (hc.2.2.2.1 j hj).symm, fun j hj => (hc.2.2.2.2 j hj).symm⟩
      rw [if_pos hcs, if_pos hc]
      exact (hl i).apply _ _
    · have hcs : ¬ (y.1.1 = x.1.1 ∧ (∀ j, j ≠ i → y.1.2 j = x.1.2 j) ∧
          y.2.1.1 = x.2.1.1 ∧ (∀ j, j ≠ i → y.2.1.2 j = x.2.1.2 j) ∧
          (∀ j, j ≠ i → y.2.2 j = x.2.2 j)) := fun h =>
        hc ⟨h.1.symm, fun j hj => (h.2.1 j hj).symm, h.2.2.1.symm,
            fun j hj => (h.2.2.2.1 j hj).symm, fun j hj => (h.2.2.2.2 j hj).symm⟩
      rw [if_neg hcs, if_neg hc, star_zero]
  unfold VariationalGeometry.fullHamiltonian Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_sum, h1.eq, h2.eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h3 i

private lemma ts_entropy_leaf_chain (G : VariationalGeometry) (hSSA : StrongSubadditivityInput)
    (γ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) (hγ : IsState γ) :
    vonNeumannEntropy γ ≤ vonNeumannEntropy (partialTraceRight (assocMatrix γ)) +
      ∑ i : Fin G.p, condEntropy (G.traceAVXToLeaf i γ) := by
  have hassoc : IsState (assocMatrix γ) :=
    ts_submatrix_state (Equiv.prodAssoc G.A G.V G.X) hγ
  have hEnt : vonNeumannEntropy (assocMatrix γ) = vonNeumannEntropy γ :=
    ts_ent_submatrix (Equiv.prodAssoc G.A G.V G.X) γ hγ.1.isHermitian
  have hx0 : G.X := fun i => Classical.arbitrary (G.X_leaf i)
  have hch := ts_leaf_chain (β := G.X_leaf) hSSA hx0 (ts_eBB G) (assocMatrix γ) hassoc
  rw [hEnt] at hch
  have hleaf : ∀ i : Fin G.p, ts_leaf (ts_eBB G i) i (assocMatrix γ) = G.traceAVXToLeaf i γ := by
    intro i; ext x y
    simp only [ts_leaf, VariationalGeometry.traceAVXToLeaf, Fintype.sum_prod_type]
    rfl
  simp_rw [hleaf] at hch
  exact hch

end TwoScaleGeometry

/-! ### Per-leaf two-scale construction and error bounds -/

section PerLeafConstruction

/-- For a classical-quantum family on `K × B`, splitting `B ≃ B_near × B_far`, bound the
difference in joint entropy `|S(K × B)_σ - S(K × B)_ρ|` via Winter's continuity applied
separately to `B_near | K B_far` and `B_far | K`. -/
private lemma ts_cq_split_entropy_diff
    (hExt : TwoScaleExternalInputs)
    {K B B_near B_far : Type}
    [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [Fintype B_near] [DecidableEq B_near] [Nonempty B_near]
    [Fintype B_far] [DecidableEq B_far] [Nonempty B_far]
    (eB : B ≃ B_near × B_far)
    {L : Type} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (h1 : ∑ l, p l = 1)
    (f : L → K)
    (σ ρ : L → Matrix B B ℂ)
    (hσ : ∀ l, IsState (σ l)) (hρ : ∀ l, IsState (ρ l))
    {ε_full ε_far δ : ℝ} (hεf0 : 0 ≤ ε_full) (hεfar0 : 0 ≤ ε_far)
    (hεf_le : ε_full ≤ δ) (hεfar_le : ε_far ≤ δ) (hδ : δ ≤ 1 / 2)
    (hdist_full : (∑ l, p l * (traceNorm (σ l - ρ l) / 2)) ≤ ε_full)
    (hdist_far : (∑ l, p l *
      (traceNorm (partialTraceLeft ((σ l).submatrix eB.symm eB.symm) -
                  partialTraceLeft ((ρ l).submatrix eB.symm eB.symm)) / 2)) ≤ ε_far) :
    let mkKB (η : L → Matrix B B ℂ) : Matrix (K × B) (K × B) ℂ :=
      fun x y => if x.1 = y.1 then
        ∑ l : L, if f l = x.1 then ((p l : ℝ) : ℂ) * η l x.2 y.2 else 0
      else 0
    |vonNeumannEntropy (mkKB σ) - vonNeumannEntropy (mkKB ρ)| ≤
      2 * ε_full * Real.log (Fintype.card B_near : ℝ) +
      2 * ε_far * Real.log (Fintype.card B_far : ℝ) +
      4 * Real.binEntropy δ := by
  intro mkKB
  -- Reindex `K × B` to `B_near × (K × B_far)`
  let e1 : B_near × (K × B_far) ≃ K × B :=
    { toFun := fun x => (x.2.1, eB.symm (x.1, x.2.2))
      invFun := fun y => ((eB y.2).1, (y.1, (eB y.2).2))
      left_inv := fun ⟨bn, k, bf⟩ => by simp
      right_inv := fun ⟨k, b⟩ => by simp }
  let e2 : B_far × K ≃ K × B_far := Equiv.prodComm B_far K
  -- Helper: `mkKB η` is a state
  have hmk_st : ∀ η : L → Matrix B B ℂ, (∀ l, IsState (η l)) → IsState (mkKB η) := by
    intro η hη
    let blk : K → Matrix B B ℂ := fun k =>
      ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) • η l else 0
    have hblk : ∀ k b k' b', mkKB η (k, b) (k', b') = if k = k' then blk k b b' else 0 := by
      intro k b k' b'; simp only [mkKB, blk, Matrix.sum_apply]
      split_ifs <;> try rfl
      refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    have hblk_psd : ∀ k, (blk k).PosSemidef := fun k =>
      Matrix.posSemidef_sum _ fun l _ => by
        split_ifs
        · exact (hη l).1.smul (Complex.zero_le_real.mpr (hp l))
        · exact Matrix.PosSemidef.zero
    refine ⟨ts_block_psd (Equiv.refl _) _ blk hblk_psd hblk, ?_⟩
    rw [ts_block_trace (Equiv.refl _) _ blk hblk]
    have htr : ∀ k, (blk k).trace = ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) else 0 := by
      intro k; simp only [blk, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ => by
        split_ifs
        · rw [trace_smul, (hη l).2, smul_eq_mul, mul_one]
        · exact Matrix.trace_zero _ _
    simp_rw [htr]; rw [Finset.sum_comm]
    have hsum1 : ∀ l : L, (∑ k : K, if f l = k then ((p l : ℝ) : ℂ) else 0) = ((p l : ℝ) : ℂ) := by
      intro l; rw [Finset.sum_eq_single (f l)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [hsum1]; exact_mod_cast h1
  let ρ1_σ := (mkKB σ).submatrix e1 e1
  let ρ1_ρ := (mkKB ρ).submatrix e1 e1
  have h1σ : IsState ρ1_σ := ts_submatrix_state e1 (hmk_st σ hσ)
  have h1ρ : IsState ρ1_ρ := ts_submatrix_state e1 (hmk_st ρ hρ)
  let ρ2_σ := (partialTraceLeft ρ1_σ).submatrix e2 e2
  let ρ2_ρ := (partialTraceLeft ρ1_ρ).submatrix e2 e2
  have h2σ : IsState ρ2_σ := ts_submatrix_state e2 (ts_ptL_state h1σ)
  have h2ρ : IsState ρ2_ρ := ts_submatrix_state e2 (ts_ptL_state h1ρ)
  -- Key identity: `partialTraceLeft ρ2_σ = partialTraceLeft ρ2_ρ` (the classical `K` marginal!)
  have hK_eq : partialTraceLeft ρ2_σ = partialTraceLeft ρ2_ρ := by
    ext k k'
    have hK_eval : ∀ η : L → Matrix B B ℂ, (∀ l, IsState (η l)) →
        partialTraceLeft ((partialTraceLeft ((mkKB η).submatrix e1 e1)).submatrix e2 e2) k k' =
        if k = k' then ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) else 0 else 0 := by
      intro η hη
      change (∑ bf : B_far, ∑ bn : B_near,
        if k = k' then ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) * η l (eB.symm (bn, bf)) (eB.symm (bn, bf)) else 0
        else 0) = _
      by_cases hk : k = k'
      · subst hk; simp only [ite_true]
        have hswap : (∑ bf : B_far, ∑ bn : B_near, ∑ l : L,
            if f l = k then ((p l : ℝ) : ℂ) * η l (eB.symm (bn, bf)) (eB.symm (bn, bf)) else 0) =
            ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) *
              (∑ p_ : B_near × B_far, η l (eB.symm p_) (eB.symm p_)) else 0 := by
          calc ∑ bf : B_far, ∑ bn : B_near, ∑ l : L,
                (if f l = k then ((p l : ℝ) : ℂ) * η l (eB.symm (bn, bf)) (eB.symm (bn, bf)) else 0)
              = ∑ bf : B_far, ∑ l : L, ∑ bn : B_near,
                (if f l = k then ((p l : ℝ) : ℂ) * η l (eB.symm (bn, bf)) (eB.symm (bn, bf)) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : L, ∑ bf : B_far, ∑ bn : B_near,
                (if f l = k then ((p l : ℝ) : ℂ) * η l (eB.symm (bn, bf)) (eB.symm (bn, bf)) else 0) :=
                Finset.sum_comm
            _ = ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) *
                  (∑ p_ : B_near × B_far, η l (eB.symm p_) (eB.symm p_)) else 0 := by
                refine Finset.sum_congr rfl fun l _ => ?_
                by_cases hl : f l = k
                · simp only [hl, ite_true, Fintype.sum_prod_type, Finset.mul_sum]
                  exact Finset.sum_comm
                · simp [hl]
        rw [hswap]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · have htr : ∑ p_ : B_near × B_far, η l (eB.symm p_) (eB.symm p_) = (η l).trace :=
            eB.symm.sum_comp (fun b => η l b b)
          rw [htr, (hη l).2, mul_one]
        · rfl
      · simp only [hk, ite_false, Finset.sum_const_zero]
    rw [hK_eval σ hσ, hK_eval ρ hρ]
  -- Telescoping entropy identity
  have htele : vonNeumannEntropy (mkKB σ) - vonNeumannEntropy (mkKB ρ) =
      (condEntropy ρ1_σ - condEntropy ρ1_ρ) + (condEntropy ρ2_σ - condEntropy ρ2_ρ) := by
    have hE1σ : vonNeumannEntropy ρ1_σ = vonNeumannEntropy (mkKB σ) :=
      ts_ent_submatrix e1 _ (hmk_st σ hσ).1.isHermitian
    have hE1ρ : vonNeumannEntropy ρ1_ρ = vonNeumannEntropy (mkKB ρ) :=
      ts_ent_submatrix e1 _ (hmk_st ρ hρ).1.isHermitian
    have hE2σ : vonNeumannEntropy ρ2_σ = vonNeumannEntropy (partialTraceLeft ρ1_σ) :=
      ts_ent_submatrix e2 _ (ts_ptL_state h1σ).1.isHermitian
    have hE2ρ : vonNeumannEntropy ρ2_ρ = vonNeumannEntropy (partialTraceLeft ρ1_ρ) :=
      ts_ent_submatrix e2 _ (ts_ptL_state h1ρ).1.isHermitian
    unfold condEntropy
    rw [hE1σ, hE1ρ, hE2σ, hE2ρ, hK_eq]
    ring
  -- Bound trace distance `½ ‖ρ1_σ - ρ1_ρ‖₁ ≤ ε_full`
  have htd1 : traceNorm (ρ1_σ - ρ1_ρ) / 2 ≤ ε_full := by
    have hsub : ρ1_σ - ρ1_ρ = (mkKB σ - mkKB ρ).submatrix e1 e1 := rfl
    have hH : (mkKB σ - mkKB ρ).IsHermitian :=
      (hmk_st σ hσ).1.isHermitian.sub (hmk_st ρ hρ).1.isHermitian
    rw [hsub, ts_traceNorm_submatrix e1 hH]
    let M : K → Matrix B B ℂ := fun k =>
      ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) • (σ l - ρ l) else 0
    have hMH : ∀ k, (M k).IsHermitian := fun k => by
      unfold Matrix.IsHermitian; rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun l _ => by
        split_ifs
        · rw [conjTranspose_smul, ((hσ l).1.isHermitian.sub (hρ l).1.isHermitian).eq]; simp
        · exact conjTranspose_zero
    have hblk : ∀ k b k' b', (mkKB σ - mkKB ρ) (k, b) (k', b') =
        if k = k' then M k b b' else 0 := by
      intro k b k' b'
      rw [Matrix.sub_apply]
      dsimp only [mkKB, M]
      by_cases hkk : k = k'
      · subst hkk
        simp only [ite_true, Matrix.sum_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by
          split_ifs <;> simp [mul_sub]
      · simp [hkk]
    rw [ts_traceNorm_block' (Equiv.refl _) (mkKB σ - mkKB ρ) M hMH hblk]
    have hsumM : ∑ k : K, traceNorm (M k) ≤ ∑ l : L, p l * traceNorm (σ l - ρ l) := by
      have hterm : ∀ k : K, traceNorm (M k) ≤
          ∑ l : L, (if f l = k then p l else 0) * traceNorm (σ l - ρ l) := by
        intro k
        have hMk : M k = ∑ l : L, (((if f l = k then p l else 0 : ℝ) : ℂ) • (σ l - ρ l)) := by
          refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
        rw [hMk]
        exact ts_traceNorm_sum_le Finset.univ (fun l => if f l = k then p l else 0)
          (fun l _ => by split_ifs; exact hp l; exact le_rfl)
          (fun l => σ l - ρ l) (fun l _ => (hσ l).1.isHermitian.sub (hρ l).1.isHermitian)
      calc ∑ k : K, traceNorm (M k)
          ≤ ∑ k : K, ∑ l : L, (if f l = k then p l else 0) * traceNorm (σ l - ρ l) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ∑ l : L, ∑ k : K, (if f l = k then p l else 0) * traceNorm (σ l - ρ l) :=
            Finset.sum_comm
        _ = ∑ l : L, p l * traceNorm (σ l - ρ l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_eq_single (f l)]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hc; exact absurd (Finset.mem_univ _) hc
    have hdiv : (∑ l : L, p l * traceNorm (σ l - ρ l)) / 2 =
        ∑ l : L, p l * (traceNorm (σ l - ρ l) / 2) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    linarith
  -- Bound trace distance `½ ‖ρ2_σ - ρ2_ρ‖₁ ≤ ε_far`
  have htd2 : traceNorm (ρ2_σ - ρ2_ρ) / 2 ≤ ε_far := by
    have hsub : ρ2_σ - ρ2_ρ = (partialTraceLeft ρ1_σ - partialTraceLeft ρ1_ρ).submatrix e2 e2 := rfl
    have hH : (partialTraceLeft ρ1_σ - partialTraceLeft ρ1_ρ).IsHermitian :=
      (ts_ptL_state h1σ).1.isHermitian.sub (ts_ptL_state h1ρ).1.isHermitian
    rw [hsub, ts_traceNorm_submatrix e2 hH]
    let far (η : L → Matrix B B ℂ) (l : L) : Matrix B_far B_far ℂ :=
      partialTraceLeft ((η l).submatrix eB.symm eB.symm)
    let M : K → Matrix B_far B_far ℂ := fun k =>
      ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) • (far σ l - far ρ l) else 0
    have hfarH : ∀ l, (far σ l - far ρ l).IsHermitian := fun l =>
      (ts_ptL_state (ts_submatrix_state eB.symm (hσ l))).1.isHermitian.sub
        (ts_ptL_state (ts_submatrix_state eB.symm (hρ l))).1.isHermitian
    have hMH : ∀ k, (M k).IsHermitian := fun k => by
      unfold Matrix.IsHermitian; rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun l _ => by
        split_ifs
        · rw [conjTranspose_smul, (hfarH l).eq]; simp
        · exact conjTranspose_zero
    have hblk : ∀ k bf k' bf',
        (partialTraceLeft ρ1_σ - partialTraceLeft ρ1_ρ) (k, bf) (k', bf') =
          if k = k' then M k bf bf' else 0 := by
      intro k bf k' bf'
      change (∑ bn : B_near, if k = k' then ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) * σ l (eB.symm (bn, bf)) (eB.symm (bn, bf')) else 0 else 0) -
        (∑ bn : B_near, if k = k' then ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) * ρ l (eB.symm (bn, bf)) (eB.symm (bn, bf')) else 0 else 0) =
        if k = k' then M k bf bf' else 0
      by_cases hkk : k = k'
      · subst hkk
        simp only [ite_true, M, Matrix.sum_apply]
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ bn : B_near,
            ((∑ l : L, if f l = k then ((p l : ℝ) : ℂ) * σ l (eB.symm (bn, bf)) (eB.symm (bn, bf')) else 0) -
             (∑ l : L, if f l = k then ((p l : ℝ) : ℂ) * ρ l (eB.symm (bn, bf)) (eB.symm (bn, bf')) else 0)) =
            ∑ l : L, if f l = k then ((p l : ℝ) : ℂ) *
              (σ l (eB.symm (bn, bf)) (eB.symm (bn, bf')) - ρ l (eB.symm (bn, bf)) (eB.symm (bn, bf'))) else 0 := by
          intro bn; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [mul_sub]
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : f l = k
        · simp only [hl, ite_true, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
            far, partialTraceLeft, submatrix_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
        · simp [hl]
      · simp only [hkk, ite_false, Finset.sum_const_zero, sub_zero]
    rw [ts_traceNorm_block' (Equiv.refl _) _ M hMH hblk]
    have hsumM : ∑ k : K, traceNorm (M k) ≤ ∑ l : L, p l * traceNorm (far σ l - far ρ l) := by
      have hterm : ∀ k : K, traceNorm (M k) ≤
          ∑ l : L, (if f l = k then p l else 0) * traceNorm (far σ l - far ρ l) := by
        intro k
        have hMk : M k = ∑ l : L, (((if f l = k then p l else 0 : ℝ) : ℂ) • (far σ l - far ρ l)) := by
          refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
        rw [hMk]
        exact ts_traceNorm_sum_le Finset.univ (fun l => if f l = k then p l else 0)
          (fun l _ => by split_ifs; exact hp l; exact le_rfl)
          (fun l => far σ l - far ρ l) (fun l _ => hfarH l)
      calc ∑ k : K, traceNorm (M k)
          ≤ ∑ k : K, ∑ l : L, (if f l = k then p l else 0) * traceNorm (far σ l - far ρ l) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ∑ l : L, ∑ k : K, (if f l = k then p l else 0) * traceNorm (far σ l - far ρ l) :=
            Finset.sum_comm
        _ = ∑ l : L, p l * traceNorm (far σ l - far ρ l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_eq_single (f l)]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hc; exact absurd (Finset.mem_univ _) hc
    have hdiv : (∑ l : L, p l * traceNorm (far σ l - far ρ l)) / 2 =
        ∑ l : L, p l * (traceNorm (far σ l - far ρ l) / 2) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    linarith
  -- Apply Winter's continuity to both terms
  have hw1 := hExt.winter_continuity ρ1_σ ρ1_ρ h1σ h1ρ
  have hw2 := hExt.winter_continuity ρ2_σ ρ2_ρ h2σ h2ρ
  have hlog1 : 0 ≤ Real.log (Fintype.card B_near : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B_near))
  have hlog2 : 0 ≤ Real.log (Fintype.card B_far : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B_far))
  have hbe1 : (1 + traceNorm (ρ1_σ - ρ1_ρ) / 2) *
      Real.binEntropy ((traceNorm (ρ1_σ - ρ1_ρ) / 2) / (1 + traceNorm (ρ1_σ - ρ1_ρ) / 2)) ≤
      2 * Real.binEntropy δ :=
    ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
      (htd1.trans hεf_le) hδ
  have hbe2 : (1 + traceNorm (ρ2_σ - ρ2_ρ) / 2) *
      Real.binEntropy ((traceNorm (ρ2_σ - ρ2_ρ) / 2) / (1 + traceNorm (ρ2_σ - ρ2_ρ) / 2)) ≤
      2 * Real.binEntropy δ :=
    ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
      (htd2.trans hεfar_le) hδ
  rw [htele]
  have habs := abs_add_le (condEntropy ρ1_σ - condEntropy ρ1_ρ) (condEntropy ρ2_σ - condEntropy ρ2_ρ)
  have hm1 : 2 * (traceNorm (ρ1_σ - ρ1_ρ) / 2) * Real.log (Fintype.card B_near : ℝ) ≤
      2 * ε_full * Real.log (Fintype.card B_near : ℝ) := by nlinarith
  have hm2 : 2 * (traceNorm (ρ2_σ - ρ2_ρ) / 2) * Real.log (Fintype.card B_far : ℝ) ≤
      2 * ε_far * Real.log (Fintype.card B_far : ℝ) := by nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- Per-leaf 5-step construction on a single leaf `i`: produces a consistent leaf state `Ω'_i`
matching the product marginal `∑_l p_l (α^l_{M_i} ⊗ β^l_{N_i})` on `B_i`, together with
per-branch purified-distance bounds on `X_i × B_i`, on `B_i`, on `F_i × Mfar_i × Nfar_i`, and on
`Mfar_i × Nfar_i`. -/
private lemma ts_build_leaf
    (G : VariationalGeometry) (S : TwoScaleSplit G)
    (hSSA : StrongSubadditivityInput) (hExt : TwoScaleExternalInputs)
    (ξ : HubLabelledTrial G)
    (γ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ)
    (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hleafCompat : CompatibleLeafExtensions ξ γ leafExt)
    (z x : ℝ) (hz0 : 0 < z) (hzx : z ≤ x)
    (hCMI : TwoScaleCMIBounds S ξ leafExt z x)
    (i : Fin G.p) :
    let eB : G.B i ≃ (S.P i × S.Q i) × (S.Mfar i × S.Nfar i) :=
      (Equiv.prodCongr (S.eqM i) (S.eqN i)).trans (Equiv.prodProdProdComm _ _ _ _)
    ∃ (ω' : ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ),
      (∀ l, IsState (ω' l)) ∧
      (∀ l, partialTraceLeft (ω' l) =
        G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) ∧
      (∑ l : ξ.L, ξ.prob l * (traceNorm (ω' l - leafExt i l) / 2)) ≤ 3 * Real.sqrt x ∧
      (∑ l : ξ.L, ξ.prob l *
        (traceNorm ((G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
                    G.traceAVToB i (ξ.branchAV l)) / 2)) ≤ 3 * Real.sqrt x ∧
      (∑ l : ξ.L, ξ.prob l *
        (traceNorm (partialTraceLeft ((G.traceToM i (ξ.alpha l) ⊗ₖ
                      G.traceToN i (ξ.beta l)).submatrix eB.symm eB.symm) -
                    partialTraceLeft ((G.traceAVToB i (ξ.branchAV l)).submatrix eB.symm eB.symm)) / 2))
        ≤ Real.sqrt z ∧
      let farOf (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
          Matrix (S.Ffar i × S.Mfar i × S.Nfar i) (S.Ffar i × S.Mfar i × S.Nfar i) ℂ :=
        fun a b => ∑ c : S.Cnear i, ∑ p_ : S.P i, ∑ q : S.Q i,
          S.leafToSplit i η ((c, a.1), (p_, a.2.1), (q, a.2.2))
                            ((c, b.1), (p_, b.2.1), (q, b.2.2))
      (∑ l : ξ.L, ξ.prob l * (traceNorm (farOf (ω' l) - farOf (leafExt i l)) / 2)) ≤
        3 * Real.sqrt z := by
  dsimp only
  set C := S.Cnear i
  set F := S.Ffar i
  set P := S.P i
  set M := S.Mfar i
  set Q := S.Q i
  set N := S.Nfar i
  let eB : G.B i ≃ (P × Q) × (M × N) :=
    (Equiv.prodCongr (S.eqM i) (S.eqN i)).trans (Equiv.prodProdProdComm _ _ _ _)
  have heB_symm : ∀ (pq : P × Q) (mn : M × N),
      eB.symm (pq, mn) = ((S.eqM i).symm (pq.1, mn.1), (S.eqN i).symm (pq.2, mn.2)) :=
    fun _ _ => rfl
  let eLeaf : (C × F) × (P × M) × (Q × N) ≃ G.X_leaf i × G.B i :=
    Equiv.prodCongr (S.eqX i).symm (Equiv.prodCongr (S.eqM i).symm (S.eqN i).symm)
  -- Split-basis state `ρ₀ l`
  let ρ₀ : ξ.L → Matrix ((C × F) × (P × M) × (Q × N)) ((C × F) × (P × M) × (Q × N)) ℂ :=
    fun l => S.leafToSplit i (leafExt i l)
  have hρ₀_eq : ∀ l, ρ₀ l = (leafExt i l).submatrix eLeaf eLeaf := fun _ => rfl
  have hρ₀_st : ∀ l, IsState (ρ₀ l) := fun l => ts_submatrix_state eLeaf (hleafCompat.1 i l)
  -- The marginals of `ρ₀ l`
  let ω_MN (l : ξ.L) : Matrix (M × N) (M × N) ℂ :=
    fun a b => ∑ c : C, ∑ f : F, ∑ p_ : P, ∑ q : Q,
      ρ₀ l ((c, f), (p_, a.1), (q, a.2)) ((c, f), (p_, b.1), (q, b.2))
  let ω_PMFN (l : ξ.L) : Matrix (P × M × (F × N)) (P × M × (F × N)) ℂ :=
    fun a b => ∑ c : C, ∑ q : Q,
      ρ₀ l ((c, a.2.2.1), (a.1, a.2.1), (q, a.2.2.2))
           ((c, b.2.2.1), (b.1, b.2.1), (q, b.2.2.2))
  let ω_QNFM (l : ξ.L) : Matrix (Q × N × (F × M)) (Q × N × (F × M)) ℂ :=
    fun a b => ∑ c : C, ∑ p_ : P,
      ρ₀ l ((c, a.2.2.1), (p_, a.2.2.2), (a.1, a.2.1))
           ((c, b.2.2.1), (p_, b.2.2.2), (b.1, b.2.1))
  let ω_PMFNQ (l : ξ.L) : Matrix (P × M × (F × N × Q)) (P × M × (F × N × Q)) ℂ :=
    fun a b => ∑ c : C,
      ρ₀ l ((c, a.2.2.1), (a.1, a.2.1), (a.2.2.2.2, a.2.2.2.1))
           ((c, b.2.2.1), (b.1, b.2.1), (b.2.2.2.2, b.2.2.2.1))
  let ω_MNF (l : ξ.L) : Matrix ((M × N) × F) ((M × N) × F) ℂ :=
    fun a b => ∑ c : C, ∑ p_ : P, ∑ q : Q,
      ρ₀ l ((c, a.2), (p_, a.1.1), (q, a.1.2)) ((c, b.2), (p_, b.1.1), (q, b.1.2))
  let ω_FPMQN (l : ξ.L) : Matrix (F × (P × M) × (Q × N)) (F × (P × M) × (Q × N)) ℂ :=
    fun a b => ∑ c : C, ρ₀ l ((c, a.1), a.2) ((c, b.1), b.2)
  let ω_FMN (l : ξ.L) : Matrix (F × M × N) (F × M × N) ℂ :=
    fun a b => ∑ c : C, ∑ p_ : P, ∑ q : Q,
      ρ₀ l ((c, a.1), (p_, a.2.1), (q, a.2.2)) ((c, b.1), (p_, b.2.1), (q, b.2.2))
  -- Equivalences showing all these are `ts_mg` of `ρ₀ l` (hence `IsState`)
  let e_MN : (M × N) × (C × F × P × Q) ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨m, n⟩, c, f, p_, q⟩ => ((c, f), (p_, m), (q, n))
      invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((m, n), c, f, p_, q)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e_PMFN : (P × M × (F × N)) × (C × Q) ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨p_, m, f, n⟩, c, q⟩ => ((c, f), (p_, m), (q, n))
      invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((p_, m, f, n), c, q)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e_QNFM : (Q × N × (F × M)) × (C × P) ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨q, n, f, m⟩, c, p_⟩ => ((c, f), (p_, m), (q, n))
      invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((q, n, f, m), c, p_)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e_PMFNQ : (P × M × (F × N × Q)) × C ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨p_, m, f, n, q⟩, c⟩ => ((c, f), (p_, m), (q, n))
      invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((p_, m, f, n, q), c)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e_MNF : ((M × N) × F) × (C × P × Q) ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨⟨m, n⟩, f⟩, c, p_, q⟩ => ((c, f), (p_, m), (q, n))
      invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => (((m, n), f), c, p_, q)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e_FPMQN : (F × (P × M) × (Q × N)) × C ≃ (C × F) × (P × M) × (Q × N) :=
    { toFun := fun ⟨⟨f, pm, qn⟩, c⟩ => ((c, f), pm, qn)
      invFun := fun ⟨⟨c, f⟩, pm, qn⟩ => ((f, pm, qn), c)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hMN_st : ∀ l, IsState (ω_MN l) := fun l => by
    have : ω_MN l = ts_mg e_MN (ρ₀ l) := by
      ext a b; simp only [ω_MN, ts_mg, Fintype.sum_prod_type]; rfl
    rw [this]; exact ts_mg_state e_MN (hρ₀_st l)
  have hPMFN_st : ∀ l, IsState (ω_PMFN l) := fun l => by
    have : ω_PMFN l = ts_mg e_PMFN (ρ₀ l) := by
      ext a b; simp only [ω_PMFN, ts_mg, Fintype.sum_prod_type]; rfl
    rw [this]; exact ts_mg_state e_PMFN (hρ₀_st l)
  have hQNFM_st : ∀ l, IsState (ω_QNFM l) := fun l => by
    have : ω_QNFM l = ts_mg e_QNFM (ρ₀ l) := by
      ext a b; simp only [ω_QNFM, ts_mg, Fintype.sum_prod_type]; rfl
    rw [this]; exact ts_mg_state e_QNFM (hρ₀_st l)
  have hPMFNQ_st : ∀ l, IsState (ω_PMFNQ l) := fun l => by
    have : ω_PMFNQ l = ts_mg e_PMFNQ (ρ₀ l) := by
      ext a b; rfl
    rw [this]; exact ts_mg_state e_PMFNQ (hρ₀_st l)
  have hMNF_st : ∀ l, IsState (ω_MNF l) := fun l => by
    have : ω_MNF l = ts_mg e_MNF (ρ₀ l) := by
      ext a b; simp only [ω_MNF, ts_mg, Fintype.sum_prod_type]; rfl
    rw [this]; exact ts_mg_state e_MNF (hρ₀_st l)
  have hFPMQN_st : ∀ l, IsState (ω_FPMQN l) := fun l => by
    have : ω_FPMQN l = ts_mg e_FPMQN (ρ₀ l) := by ext a b; rfl
    rw [this]; exact ts_mg_state e_FPMQN (hρ₀_st l)
  -- Per-branch construction: construct `ω' l` with all 4 purified-distance bounds
  have hbranch : ∀ l : ξ.L,
      ∃ ωl : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ,
        IsState ωl ∧
        partialTraceLeft ωl = G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l) ∧
        purifiedDistance ωl (leafExt i l) ≤
          Real.sqrt (mutualInfo (ω_MN l)) +
          Real.sqrt (condMutualInfo (ω_QNFM l)) +
          Real.sqrt (condMutualInfo (ω_PMFNQ l)) ∧
        purifiedDistance
          (fun a b : F × M × N => ∑ c : C, ∑ p_ : P, ∑ q : Q,
            S.leafToSplit i ωl ((c, a.1), (p_, a.2.1), (q, a.2.2))
                               ((c, b.1), (p_, b.2.1), (q, b.2.2)))
          (ω_FMN l) ≤
          Real.sqrt (mutualInfo (ω_MN l)) +
          Real.sqrt (condMutualInfo (ω_QNFM l)) +
          Real.sqrt (condMutualInfo (ω_PMFN l)) := by
    intro l
    let ω_M := partialTraceRight (ω_MN l)
    let ω_N := partialTraceLeft (ω_MN l)
    let ω_PM := partialTraceRight (assocMatrix (ω_PMFNQ l))
    let ω_QN := partialTraceRight (assocMatrix (ω_QNFM l))
    have hM_st : IsState ω_M := ts_ptR_state (hMN_st l)
    have hN_st : IsState ω_N := ts_ptL_state (hMN_st l)
    have hPM_st : IsState ω_PM := ts_ptR_state (ts_submatrix_state (Equiv.prodAssoc _ _ _) (hPMFNQ_st l))
    have hQN_st : IsState ω_QN := ts_ptR_state (ts_submatrix_state (Equiv.prodAssoc _ _ _) (hQNFM_st l))
    -- Match `ω_PM`, `ω_QN` marginals with `ω_M`, `ω_N` and with `α^l_{M_i}`, `β^l_{N_i}`
    have hPM_eq_FN : partialTraceRight (assocMatrix (ω_PMFN l)) = ω_PM := by
      ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
      simp only [ω_PM, partialTraceRight, assocMatrix, ω_PMFN, ω_PMFNQ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun n _ => ?_
      exact Finset.sum_comm
    have hPM_ptL : partialTraceLeft ω_PM = ω_M := by
      ext m₁ m₂
      simp only [ω_M, ω_PM, partialTraceLeft, partialTraceRight, assocMatrix, ω_MN, ω_PMFNQ,
        Fintype.sum_prod_type]
      have h1 : ∀ p_ : P, ∀ f : F,
          (∑ n : N, ∑ q : Q, ∑ c : C, ρ₀ l ((c, f), (p_, m₁), (q, n)) ((c, f), (p_, m₂), (q, n))) =
          ∑ n : N, ∑ c : C, ∑ q : Q, ρ₀ l ((c, f), (p_, m₁), (q, n)) ((c, f), (p_, m₂), (q, n)) :=
        fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ p_ : P,
          (∑ f : F, ∑ n : N, ∑ c : C, ∑ q : Q, ρ₀ l ((c, f), (p_, m₁), (q, n)) ((c, f), (p_, m₂), (q, n))) =
          ∑ n : N, ∑ c : C, ∑ f : F, ∑ q : Q, ρ₀ l ((c, f), (p_, m₁), (q, n)) ((c, f), (p_, m₂), (q, n)) := by
        intro p_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    have hQN_ptL : partialTraceLeft ω_QN = ω_N := by
      ext n₁ n₂
      simp only [ω_N, ω_QN, partialTraceLeft, partialTraceRight, assocMatrix, ω_MN, ω_QNFM,
        Fintype.sum_prod_type]
      have h1 : ∀ q : Q,
          (∑ f : F, ∑ m : M, ∑ c : C, ∑ p_ : P, ρ₀ l ((c, f), (p_, m), (q, n₁)) ((c, f), (p_, m), (q, n₂))) =
          ∑ m : M, ∑ c : C, ∑ f : F, ∑ p_ : P, ρ₀ l ((c, f), (p_, m), (q, n₁)) ((c, f), (p_, m), (q, n₂)) := by
        intro q
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
    have hPM_alpha : ω_PM = (G.traceToM i (ξ.alpha l)).submatrix (S.eqM i).symm (S.eqM i).symm := by
      have hcompat := hleafCompat.2.1 i l
      have hM : G.traceToM i (ξ.alpha l) = partialTraceRight (partialTraceLeft (leafExt i l)) := by
        rw [hcompat, ts_traceAVToB_ptR]; rfl
      rw [hM]
      ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
      simp only [ω_PM, partialTraceRight, assocMatrix, ω_PMFNQ, ρ₀, TwoScaleSplit.leafToSplit,
        submatrix_apply, partialTraceLeft, Fintype.sum_prod_type]
      rw [← (S.eqN i).symm.sum_comp, Fintype.sum_prod_type]
      have hXsum : ∀ n : G.N i, ∑ x : G.X_leaf i,
          leafExt i l (x, (S.eqM i).symm (p₁, m₁), n) (x, (S.eqM i).symm (p₂, m₂), n) =
          ∑ c : C, ∑ f : F, leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p₁, m₁), n)
            ((S.eqX i).symm (c, f), (S.eqM i).symm (p₂, m₂), n) := fun n => by
        rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [hXsum]
      have h1 : ∀ f : F,
          (∑ n : N, ∑ q : Q, ∑ c : C,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p₁, m₁), (S.eqN i).symm (q, n))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p₂, m₂), (S.eqN i).symm (q, n))) =
          ∑ q : Q, ∑ n : N, ∑ c : C,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p₁, m₁), (S.eqN i).symm (q, n))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p₂, m₂), (S.eqN i).symm (q, n)) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
    have hQN_beta : ω_QN = (G.traceToN i (ξ.beta l)).submatrix (S.eqN i).symm (S.eqN i).symm := by
      have hcompat := hleafCompat.2.1 i l
      have hN : G.traceToN i (ξ.beta l) = partialTraceLeft (partialTraceLeft (leafExt i l)) := by
        rw [hcompat, ts_traceAVToB_ptL]; rfl
      rw [hN]
      ext ⟨q₁, n₁⟩ ⟨q₂, n₂⟩
      simp only [ω_QN, partialTraceRight, assocMatrix, ω_QNFM, ρ₀, TwoScaleSplit.leafToSplit,
        submatrix_apply, partialTraceLeft, Fintype.sum_prod_type]
      rw [← (S.eqM i).symm.sum_comp, Fintype.sum_prod_type]
      have hXsum : ∀ m : G.M i, ∑ x : G.X_leaf i,
          leafExt i l (x, m, (S.eqN i).symm (q₁, n₁)) (x, m, (S.eqN i).symm (q₂, n₂)) =
          ∑ c : C, ∑ f : F, leafExt i l ((S.eqX i).symm (c, f), m, (S.eqN i).symm (q₁, n₁))
            ((S.eqX i).symm (c, f), m, (S.eqN i).symm (q₂, n₂)) := fun m => by
        rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [hXsum]
      have h1 : ∀ f : F, ∀ m : M,
          (∑ c : C, ∑ p_ : P,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₁, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₂, n₂))) =
          ∑ p_ : P, ∑ c : C,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₁, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₂, n₂)) :=
        fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ f : F,
          (∑ m : M, ∑ p_ : P, ∑ c : C,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₁, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₂, n₂))) =
          ∑ p_ : P, ∑ m : M, ∑ c : C,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₁, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q₂, n₂)) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p_ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    -- Step 1: Far product purified distance
    have hstep1 : purifiedDistance (ω_M ⊗ₖ ω_N) (ω_MN l) ≤ Real.sqrt (mutualInfo (ω_MN l)) := by
      rw [ts_purified_symm (ts_kron_state hM_st hN_st).1 (hMN_st l).1]
      exact hExt.purified_le_sqrt_mi (ω_MN l) (hMN_st l)
    -- Step 2: Uhlmann extension of `ω_M ⊗ₖ ω_N` to `(M × N) × F`
    have hMNF_ptR : partialTraceRight (ω_MNF l) = ω_MN l := by
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      simp only [partialTraceRight, ω_MNF, ω_MN]
      exact Finset.sum_comm
    obtain ⟨ν, hν_st, hν_ptR, hν_dist⟩ :=
      hExt.uhlmann_extension (ω_MNF l) (ω_M ⊗ₖ ω_N) (hMNF_st l) (ts_kron_state hM_st hN_st)
    rw [hMNF_ptR] at hν_dist
    have hν_le : purifiedDistance ν (ω_MNF l) ≤ Real.sqrt (mutualInfo (ω_MN l)) :=
      hν_dist.le.trans hstep1
    -- Step 3: Universal recovery maps `R_P` and `R_Q`
    obtain ⟨R_P, hRP_exact, hRP_rec⟩ := hExt.jrsww_recovery ω_PM hPM_st
    obtain ⟨R_Q, hRQ_exact, hRQ_rec⟩ := hExt.jrsww_recovery ω_QN hQN_st
    rw [hPM_ptL] at hRP_exact
    rw [hQN_ptL] at hRQ_exact
    -- Define `Φ_Q : (M × N) × F → M × (Q × N) × F` and `Φ_P : M × (Q × N) × F → F × (P × M) × (Q × N)`
    let eQ_in : (M × N) × F ≃ N × (F × M) :=
      { toFun := fun ⟨⟨m, n⟩, f⟩ => (n, f, m)
        invFun := fun ⟨n, f, m⟩ => ((m, n), f)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eQ_out : (Q × N) × (F × M) ≃ M × (Q × N) × F :=
      { toFun := fun ⟨qn, f, m⟩ => (m, qn, f)
        invFun := fun ⟨m, qn, f⟩ => (qn, f, m)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let Φ_Q : CPTPMap ((M × N) × F) (M × (Q × N) × F) :=
      ts_cptpComp (ts_cptpReindex eQ_out)
        (ts_cptpComp (ts_cptpTensorRight R_Q (F × M)) (ts_cptpReindex eQ_in))
    let eP_in : M × (Q × N) × F ≃ M × (F × N × Q) :=
      { toFun := fun ⟨m, ⟨q, n⟩, f⟩ => (m, f, n, q)
        invFun := fun ⟨m, f, n, q⟩ => (m, (q, n), f)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eP_out : (P × M) × (F × N × Q) ≃ F × (P × M) × (Q × N) :=
      { toFun := fun ⟨pm, f, n, q⟩ => (f, pm, q, n)
        invFun := fun ⟨f, pm, q, n⟩ => (pm, f, n, q)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let Φ_P : CPTPMap (M × (Q × N) × F) (F × (P × M) × (Q × N)) :=
      ts_cptpComp (ts_cptpReindex eP_out)
        (ts_cptpComp (ts_cptpTensorRight R_P (F × N × Q)) (ts_cptpReindex eP_in))
    let μ : Matrix (F × (P × M) × (Q × N)) (F × (P × M) × (Q × N)) ℂ :=
      (ts_cptpComp Φ_P Φ_Q).apply ν
    have hμ_st : IsState μ := ts_cptp_isState _ hν_st
    -- Check `partialTraceLeft μ = ω_PM ⊗ₖ ω_QN`!
    have hμ_ptL : partialTraceLeft μ = ω_PM ⊗ₖ ω_QN := by
      have h_tr_comm : ∀ (η : Matrix ((M × N) × F) ((M × N) × F) ℂ),
          partialTraceLeft ((ts_cptpComp Φ_P Φ_Q).apply η) =
          ((ts_cptpTensorRight R_P (Q × N)).apply
            (((ts_cptpTensorRight R_Q M).apply
              ((partialTraceRight η).submatrix (Equiv.prodComm N M) (Equiv.prodComm N M))).submatrix
              (Equiv.prodComm M (Q × N)) (Equiv.prodComm M (Q × N)))) := by
        intro η
        ext ⟨pm₁, qn₁⟩ ⟨pm₂, qn₂⟩
        simp only [Φ_P, Φ_Q, ts_cptpComp_apply, ts_cptpReindex_apply, ts_cptpTensorRight_apply,
          partialTraceLeft, partialTraceRight, submatrix_apply, eP_out, eP_in, eQ_out, eQ_in,
          Equiv.coe_fn_symm_mk, Equiv.prodComm_apply, Prod.swap_prod_mk]
        simp_rw [ts_applyLeft_apply]
        simp only [submatrix_apply, eP_in, eQ_out, eQ_in, Equiv.coe_fn_symm_mk,
          Equiv.prodComm_apply, Prod.swap_prod_mk]
        simp_rw [ts_applyLeft_apply]
        simp only [submatrix_apply, eQ_in, Equiv.coe_fn_symm_mk, Equiv.prodComm_apply,
          Prod.swap_prod_mk]
        have hLHS :
            (∑ f : F, ∑ aP : Fin R_P.numKraus, ∑ m₁ : M, ∑ m₂ : M,
              R_P.kraus aP pm₁ m₁ *
                (∑ aQ : Fin R_Q.numKraus, ∑ n₁ : N, ∑ n₂ : N,
                  R_Q.kraus aQ qn₁ n₁ * η ((m₁, n₁), f) ((m₂, n₂), f) * star (R_Q.kraus aQ qn₂ n₂)) *
                star (R_P.kraus aP pm₂ m₂)) =
            ∑ aP : Fin R_P.numKraus, ∑ m₁ : M, ∑ m₂ : M,
              R_P.kraus aP pm₁ m₁ *
                (∑ aQ : Fin R_Q.numKraus, ∑ n₁ : N, ∑ n₂ : N,
                  R_Q.kraus aQ qn₁ n₁ * (∑ f : F, η ((m₁, n₁), f) ((m₂, n₂), f)) *
                    star (R_Q.kraus aQ qn₂ n₂)) *
                star (R_P.kraus aP pm₂ m₂) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun aP _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun aQ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact hLHS
      rw [h_tr_comm ν, hν_ptR]
      have hswap1 : (ω_M ⊗ₖ ω_N).submatrix (Equiv.prodComm N M) (Equiv.prodComm N M) =
          ω_N ⊗ₖ ω_M := by
        ext ⟨n₁, m₁⟩ ⟨n₂, m₂⟩
        simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, kronecker_apply]; ring
      rw [hswap1, ts_cptpTensorRight_kron, hRQ_exact]
      have hswap2 : (ω_QN ⊗ₖ ω_M).submatrix (Equiv.prodComm M (Q × N)) (Equiv.prodComm M (Q × N)) =
          ω_M ⊗ₖ ω_QN := by
        ext ⟨m₁, qn₁⟩ ⟨m₂, qn₂⟩
        simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, kronecker_apply]; ring
      rw [hswap2, ts_cptpTensorRight_kron, hRP_exact]
    -- Bound Step 3a: `P(Φ_Q(ω_MNF l), ω_MQNF) ≤ √I(Q : FM | N)_l`
    let ω_MQNF : Matrix (M × (Q × N) × F) (M × (Q × N) × F) ℂ :=
      (assocMatrix (ω_QNFM l)).submatrix eQ_out.symm eQ_out.symm
    have hMQNF_st : IsState ω_MQNF :=
      ts_submatrix_state eQ_out.symm (ts_submatrix_state (Equiv.prodAssoc _ _ _) (hQNFM_st l))
    have hstepQ_dist : purifiedDistance (Φ_Q.apply (ω_MNF l)) ω_MQNF ≤
        Real.sqrt (condMutualInfo (ω_QNFM l)) := by
      have h_in : (ω_MNF l).submatrix eQ_in.symm eQ_in.symm = partialTraceLeft (ω_QNFM l) := by
        ext ⟨n₁, f₁, m₁⟩ ⟨n₂, f₂, m₂⟩
        simp only [submatrix_apply, eQ_in, Equiv.coe_fn_symm_mk, ω_MNF, partialTraceLeft, ω_QNFM]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      have hPhiQ : Φ_Q.apply (ω_MNF l) =
          (R_Q.applyLeft (partialTraceLeft (ω_QNFM l))).submatrix eQ_out.symm eQ_out.symm := by
        simp only [Φ_Q, ts_cptpComp_apply, ts_cptpReindex_apply, ts_cptpTensorRight_apply, h_in]
      have hRQ_st : IsState (R_Q.applyLeft (partialTraceLeft (ω_QNFM l))) :=
        ts_cptp_isState (ts_cptpTensorRight R_Q (F × M)) (ts_ptL_state (hQNFM_st l))
      have hAQ_st : IsState (assocMatrix (ω_QNFM l)) :=
        ts_submatrix_state (Equiv.prodAssoc _ _ _) (hQNFM_st l)
      rw [hPhiQ]
      change purifiedDistance
        ((R_Q.applyLeft (partialTraceLeft (ω_QNFM l))).submatrix eQ_out.symm eQ_out.symm)
        ((assocMatrix (ω_QNFM l)).submatrix eQ_out.symm eQ_out.symm) ≤ _
      rw [ts_purified_submatrix hExt eQ_out.symm hRQ_st hAQ_st,
        ts_purified_symm hRQ_st.1 hAQ_st.1]
      exact hRQ_rec (ω_QNFM l) (hQNFM_st l) rfl
    -- Bound Step 3b (full): `P(Φ_P(ω_MQNF), ω_FPMQN l) ≤ √I(P : FNQ | M)_l`
    have hstepP_full : purifiedDistance (Φ_P.apply ω_MQNF) (ω_FPMQN l) ≤
        Real.sqrt (condMutualInfo (ω_PMFNQ l)) := by
      have h_in : ω_MQNF.submatrix eP_in.symm eP_in.symm = partialTraceLeft (ω_PMFNQ l) := by
        ext ⟨m₁, f₁, n₁, q₁⟩ ⟨m₂, f₂, n₂, q₂⟩
        simp only [ω_MQNF, submatrix_apply, eP_in, eQ_out, Equiv.coe_fn_symm_mk, assocMatrix,
          ω_QNFM, partialTraceLeft, ω_PMFNQ]
        exact Finset.sum_comm
      have h_out : ω_FPMQN l = (assocMatrix (ω_PMFNQ l)).submatrix eP_out.symm eP_out.symm := by
        ext ⟨f₁, ⟨p₁, m₁⟩, ⟨q₁, n₁⟩⟩ ⟨f₂, ⟨p₂, m₂⟩, ⟨q₂, n₂⟩⟩; rfl
      have hPhiP : Φ_P.apply ω_MQNF =
          (R_P.applyLeft (partialTraceLeft (ω_PMFNQ l))).submatrix eP_out.symm eP_out.symm := by
        simp only [Φ_P, ts_cptpComp_apply, ts_cptpReindex_apply, ts_cptpTensorRight_apply, h_in]
      have hRP_st : IsState (R_P.applyLeft (partialTraceLeft (ω_PMFNQ l))) :=
        ts_cptp_isState (ts_cptpTensorRight R_P (F × N × Q)) (ts_ptL_state (hPMFNQ_st l))
      have hAP_st : IsState (assocMatrix (ω_PMFNQ l)) :=
        ts_submatrix_state (Equiv.prodAssoc _ _ _) (hPMFNQ_st l)
      rw [hPhiP, h_out, ts_purified_submatrix hExt eP_out.symm hRP_st hAP_st,
        ts_purified_symm hRP_st.1 hAP_st.1]
      exact hRP_rec (ω_PMFNQ l) (hPMFNQ_st l) rfl
    -- Full distance `P(μ, ω_FPMQN l)` by 3-step triangle inequality
    have hμ_full_dist : purifiedDistance μ (ω_FPMQN l) ≤
        Real.sqrt (mutualInfo (ω_MN l)) +
        Real.sqrt (condMutualInfo (ω_QNFM l)) +
        Real.sqrt (condMutualInfo (ω_PMFNQ l)) := by
      have ht1 := hExt.purified_triangle μ ((ts_cptpComp Φ_P Φ_Q).apply (ω_MNF l)) (ω_FPMQN l)
        hμ_st (ts_cptp_isState _ (hMNF_st l)) (hFPMQN_st l)
      have ht2 := hExt.purified_triangle (Φ_P.apply (Φ_Q.apply (ω_MNF l)))
        (Φ_P.apply ω_MQNF) (ω_FPMQN l)
        (ts_cptp_isState Φ_P (ts_cptp_isState Φ_Q (hMNF_st l)))
        (ts_cptp_isState Φ_P hMQNF_st) (hFPMQN_st l)
      have hd1 := hExt.purified_dpi (ts_cptpComp Φ_P Φ_Q) ν (ω_MNF l) hν_st (hMNF_st l)
      have hd1' : purifiedDistance μ (Φ_P.apply (Φ_Q.apply (ω_MNF l))) ≤ purifiedDistance ν (ω_MNF l) := by
        simpa only [μ, ts_cptpComp_apply] using hd1
      have hd2 := hExt.purified_dpi Φ_P (Φ_Q.apply (ω_MNF l)) ω_MQNF
        (ts_cptp_isState Φ_Q (hMNF_st l)) hMQNF_st
      rw [ts_cptpComp_apply] at ht1
      linarith
    -- Far distance `P(Tr_{PQ}(μ), ω_FMN l)` by 3-step triangle inequality
    let ePQ_split : (P × Q) × (F × M × N) ≃ F × (P × M) × (Q × N) :=
      { toFun := fun ⟨⟨p_, q⟩, f, m, n⟩ => (f, (p_, m), (q, n))
        invFun := fun ⟨f, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((p_, q), f, m, n)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let TrPQ : CPTPMap (F × (P × M) × (Q × N)) (F × M × N) :=
      ts_cptpComp (ts_cptpTraceLeft (P × Q) (F × M × N)) (ts_cptpReindex ePQ_split.symm)
    let eQ_split : Q × (M × (F × N)) ≃ M × (Q × N) × F :=
      { toFun := fun ⟨q, m, f, n⟩ => (m, (q, n), f)
        invFun := fun ⟨m, ⟨q, n⟩, f⟩ => (q, m, f, n)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let TrQ : CPTPMap (M × (Q × N) × F) (M × (F × N)) :=
      ts_cptpComp (ts_cptpTraceLeft Q (M × (F × N))) (ts_cptpReindex eQ_split.symm)
    let eP_far : (P × M) × (F × N) ≃ P × (F × M × N) :=
      { toFun := fun ⟨⟨p_, m⟩, f, n⟩ => (p_, f, m, n)
        invFun := fun ⟨p_, f, m, n⟩ => ((p_, m), f, n)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let Φ_P_far : CPTPMap (M × (F × N)) (F × M × N) :=
      ts_cptpComp (ts_cptpTraceLeft P (F × M × N))
        (ts_cptpComp (ts_cptpReindex eP_far) (ts_cptpTensorRight R_P (F × N)))
    -- Commutation: `TrPQ (Φ_P X) = Φ_P_far (TrQ X)`
    have hcomm_far : ∀ (X : Matrix (M × (Q × N) × F) (M × (Q × N) × F) ℂ),
        TrPQ.apply (Φ_P.apply X) = Φ_P_far.apply (TrQ.apply X) := by
      intro X
      ext ⟨f₁, m₁, n₁⟩ ⟨f₂, m₂, n₂⟩
      simp only [TrPQ, Φ_P, Φ_P_far, TrQ, ts_cptpComp_apply, ts_cptpTraceLeft_apply,
        ts_cptpReindex_apply, ts_cptpTensorRight_apply, partialTraceLeft, submatrix_apply,
        ePQ_split, eP_out, eP_in, eQ_split, eP_far, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
        Equiv.symm_symm, Fintype.sum_prod_type, ts_applyLeft_apply]
      refine Finset.sum_congr rfl fun p_ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂' _ => ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hTrQ_MQNF : TrQ.apply ω_MQNF = partialTraceLeft (ω_PMFN l) := by
      ext ⟨m₁, f₁, n₁⟩ ⟨m₂, f₂, n₂⟩
      simp only [TrQ, ts_cptpComp_apply, ts_cptpTraceLeft_apply, ts_cptpReindex_apply,
        partialTraceLeft, submatrix_apply, eQ_split, Equiv.coe_fn_symm_mk,
        ω_MQNF, assocMatrix, ω_QNFM, ω_PMFN, eQ_out, Equiv.symm_symm, Equiv.coe_fn_mk]
      have h1 : ∀ q : Q,
          (∑ c : C, ∑ p_ : P, ρ₀ l ((c, f₁), (p_, m₁), (q, n₁)) ((c, f₂), (p_, m₂), (q, n₂))) =
          ∑ p_ : P, ∑ c : C, ρ₀ l ((c, f₁), (p_, m₁), (q, n₁)) ((c, f₂), (p_, m₂), (q, n₂)) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p_ _ => Finset.sum_comm
    have hFMN_eq : ω_FMN l =
        (ts_cptpComp (ts_cptpTraceLeft P (F × M × N)) (ts_cptpReindex eP_far)).apply
          (assocMatrix (ω_PMFN l)) := by
      ext ⟨f₁, m₁, n₁⟩ ⟨f₂, m₂, n₂⟩
      simp only [ts_cptpComp_apply, ts_cptpTraceLeft_apply, ts_cptpReindex_apply, partialTraceLeft,
        submatrix_apply, assocMatrix, ω_PMFN, ω_FMN, eP_far, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_comm]
    have hFMN_st : IsState (ω_FMN l) := by
      rw [hFMN_eq]
      exact ts_cptp_isState _ (ts_submatrix_state (Equiv.prodAssoc _ _ _) (hPMFN_st l))
    have hstepP_far : purifiedDistance (Φ_P_far.apply (TrQ.apply ω_MQNF)) (ω_FMN l) ≤
        Real.sqrt (condMutualInfo (ω_PMFN l)) := by
      rw [hTrQ_MQNF, hFMN_eq]
      let Ψ_tr := ts_cptpComp (ts_cptpTraceLeft P (F × M × N)) (ts_cptpReindex eP_far)
      have hRP_far_st : IsState (R_P.applyLeft (partialTraceLeft (ω_PMFN l))) :=
        ts_cptp_isState (ts_cptpTensorRight R_P (F × N)) (ts_ptL_state (hPMFN_st l))
      have hAP_far_st : IsState (assocMatrix (ω_PMFN l)) :=
        ts_submatrix_state (Equiv.prodAssoc _ _ _) (hPMFN_st l)
      have hd := hExt.purified_dpi Ψ_tr (R_P.applyLeft (partialTraceLeft (ω_PMFN l)))
        (assocMatrix (ω_PMFN l)) hRP_far_st hAP_far_st
      have hrec := hRP_rec (ω_PMFN l) (hPMFN_st l) hPM_eq_FN
      rw [ts_purified_symm hRP_far_st.1 hAP_far_st.1] at hd
      have hPhiP_far : Φ_P_far.apply (partialTraceLeft (ω_PMFN l)) =
          Ψ_tr.apply (R_P.applyLeft (partialTraceLeft (ω_PMFN l))) := by
        simp only [Φ_P_far, Ψ_tr, ts_cptpComp_apply, ts_cptpTensorRight_apply]
      rw [hPhiP_far]
      exact hd.trans hrec
    have hμ_far_dist : purifiedDistance (TrPQ.apply μ) (ω_FMN l) ≤
        Real.sqrt (mutualInfo (ω_MN l)) +
        Real.sqrt (condMutualInfo (ω_QNFM l)) +
        Real.sqrt (condMutualInfo (ω_PMFN l)) := by
      have ht1 := hExt.purified_triangle (TrPQ.apply μ)
        (TrPQ.apply ((ts_cptpComp Φ_P Φ_Q).apply (ω_MNF l))) (ω_FMN l)
        (ts_cptp_isState TrPQ hμ_st)
        (ts_cptp_isState TrPQ (ts_cptp_isState _ (hMNF_st l))) hFMN_st
      have hd1 := hExt.purified_dpi (ts_cptpComp TrPQ (ts_cptpComp Φ_P Φ_Q)) ν (ω_MNF l)
        hν_st (hMNF_st l)
      have hrew : TrPQ.apply ((ts_cptpComp Φ_P Φ_Q).apply (ω_MNF l)) =
          Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l))) := by
        rw [ts_cptpComp_apply Φ_P Φ_Q, hcomm_far]
      have hd1' : purifiedDistance (TrPQ.apply μ) (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l)))) ≤
          purifiedDistance ν (ω_MNF l) := by
        rw [← hrew]
        simpa only [μ, ts_cptpComp_apply] using hd1
      have ht2 := hExt.purified_triangle
        (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l))))
        (Φ_P_far.apply (TrQ.apply ω_MQNF)) (ω_FMN l)
        (ts_cptp_isState Φ_P_far (ts_cptp_isState TrQ (ts_cptp_isState Φ_Q (hMNF_st l))))
        (ts_cptp_isState Φ_P_far (ts_cptp_isState TrQ hMQNF_st)) hFMN_st
      have hd2 := hExt.purified_dpi (ts_cptpComp Φ_P_far TrQ) (Φ_Q.apply (ω_MNF l)) ω_MQNF
        (ts_cptp_isState Φ_Q (hMNF_st l)) hMQNF_st
      have hd2' : purifiedDistance (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l))))
          (Φ_P_far.apply (TrQ.apply ω_MQNF)) ≤ purifiedDistance (Φ_Q.apply (ω_MNF l)) ω_MQNF := by
        simpa only [ts_cptpComp_apply] using hd2
      rw [hrew] at ht1
      calc purifiedDistance (TrPQ.apply μ) (ω_FMN l)
          ≤ purifiedDistance (TrPQ.apply μ) (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l)))) +
            purifiedDistance (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l)))) (ω_FMN l) := ht1
        _ ≤ purifiedDistance ν (ω_MNF l) +
            (purifiedDistance (Φ_P_far.apply (TrQ.apply (Φ_Q.apply (ω_MNF l))))
              (Φ_P_far.apply (TrQ.apply ω_MQNF)) +
             purifiedDistance (Φ_P_far.apply (TrQ.apply ω_MQNF)) (ω_FMN l)) := add_le_add hd1' ht2
        _ ≤ Real.sqrt (mutualInfo (ω_MN l)) +
            (purifiedDistance (Φ_Q.apply (ω_MNF l)) ω_MQNF +
             Real.sqrt (condMutualInfo (ω_PMFN l))) := add_le_add hν_le (add_le_add hd2' hstepP_far)
        _ ≤ Real.sqrt (mutualInfo (ω_MN l)) +
            (Real.sqrt (condMutualInfo (ω_QNFM l)) + Real.sqrt (condMutualInfo (ω_PMFN l))) :=
            add_le_add le_rfl (add_le_add hstepQ_dist le_rfl)
        _ = Real.sqrt (mutualInfo (ω_MN l)) + Real.sqrt (condMutualInfo (ω_QNFM l)) +
            Real.sqrt (condMutualInfo (ω_PMFN l)) := by ring
    -- Step 4: Uhlmann extension of `μ` to `(F × (P × M) × (Q × N)) × C`
    have hρ₀_reidx_ptR : partialTraceRight ((ρ₀ l).submatrix e_FPMQN e_FPMQN) = ω_FPMQN l := by
      ext a b; rfl
    obtain ⟨ω'_ext, hω'_ext_st, hω'_ext_ptR, hω'_ext_dist⟩ :=
      hExt.uhlmann_extension ((ρ₀ l).submatrix e_FPMQN e_FPMQN) μ
        (ts_submatrix_state e_FPMQN (hρ₀_st l)) hμ_st
    rw [hρ₀_reidx_ptR] at hω'_ext_dist
    -- Reindex back to `G.X_leaf i × G.B i`
    let eBack : G.X_leaf i × G.B i ≃ (F × (P × M) × (Q × N)) × C :=
      eLeaf.symm.trans e_FPMQN.symm
    let ωl : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
      ω'_ext.submatrix eBack eBack
    have hωl_st : IsState ωl := ts_submatrix_state eBack hω'_ext_st
    refine ⟨ωl, hωl_st, ?_, ?_, ?_⟩
    · -- Marginal on `B_i`
      have hsplit : S.leafToSplit i ωl = ω'_ext.submatrix e_FPMQN.symm e_FPMQN.symm := by
        ext x y; simp [TwoScaleSplit.leafToSplit, ωl, eBack, eLeaf, submatrix_apply]
      have hptL_split : partialTraceLeft (S.leafToSplit i ωl) = ω_PM ⊗ₖ ω_QN := by
        rw [← hμ_ptL, ← hω'_ext_ptR, hsplit]
        ext a b
        simp only [partialTraceLeft, partialTraceRight, submatrix_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]; rfl
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      rw [kronecker_apply]
      have h1 := congrArg (fun M => M (S.eqM i m₁, S.eqN i n₁) (S.eqM i m₂, S.eqN i n₂)) hptL_split
      simp only [partialTraceLeft, TwoScaleSplit.leafToSplit, kronecker_apply, hPM_alpha, hQN_beta,
        submatrix_apply, Equiv.symm_apply_apply] at h1
      rw [← h1]
      unfold partialTraceLeft
      rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
    · -- Full purified distance `P(ωl, leafExt i l)`
      have hle : leafExt i l = ((ρ₀ l).submatrix e_FPMQN e_FPMQN).submatrix eBack eBack := by
        ext x y; simp [ρ₀, TwoScaleSplit.leafToSplit, eBack, eLeaf, submatrix_apply]
      rw [hle, ts_purified_submatrix hExt eBack hω'_ext_st
        (ts_submatrix_state e_FPMQN (hρ₀_st l)), hω'_ext_dist]
      exact hμ_full_dist
    · -- Far purified distance
      have hfar_eq : (fun a b : F × M × N => ∑ c : C, ∑ p_ : P, ∑ q : Q,
          S.leafToSplit i ωl ((c, a.1), (p_, a.2.1), (q, a.2.2))
                             ((c, b.1), (p_, b.2.1), (q, b.2.2))) = TrPQ.apply μ := by
        ext ⟨f₁, m₁, n₁⟩ ⟨f₂, m₂, n₂⟩
        rw [← hω'_ext_ptR]
        simp only [TrPQ, ts_cptpComp_apply, ts_cptpTraceLeft_apply, ts_cptpReindex_apply,
          partialTraceLeft, partialTraceRight, submatrix_apply, TwoScaleSplit.leafToSplit, ωl,
          eBack, eLeaf, e_FPMQN, ePQ_split, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
          Equiv.symm_symm, Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.apply_symm_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p_ _ => Finset.sum_comm
      rw [hfar_eq]
      exact hμ_far_dist
  -- Extract `ω'` via `Classical.choose`
  choose ω' hω'_st hω'_ptL hω'_full hω'_far using hbranch
  -- Extract the 4 CMI bounds from `hCMI i`
  obtain ⟨hcmi1, hcmi2, hcmi3, hcmi4, -⟩ := hCMI i
  have hmi_nn : ∀ l, 0 ≤ mutualInfo (ω_MN l) := fun l => ts_mutualInfo_nonneg hSSA (hMN_st l)
  have hcmi2_nn : ∀ l, 0 ≤ condMutualInfo (ω_PMFN l) := fun l => hSSA.ssa (ω_PMFN l) (hPMFN_st l)
  have hcmi3_nn : ∀ l, 0 ≤ condMutualInfo (ω_QNFM l) := fun l => hSSA.ssa (ω_QNFM l) (hQNFM_st l)
  have hcmi4_nn : ∀ l, 0 ≤ condMutualInfo (ω_PMFNQ l) := fun l => hSSA.ssa (ω_PMFNQ l) (hPMFNQ_st l)
  have hs1 : ∑ l : ξ.L, ξ.prob l * Real.sqrt (mutualInfo (ω_MN l)) ≤ Real.sqrt z :=
    (ts_sum_mul_sqrt_le ξ.prob (fun l => mutualInfo (ω_MN l)) ξ.prob_nonneg ξ.prob_sum_one hmi_nn).trans
      (Real.sqrt_le_sqrt hcmi1)
  have hs2 : ∑ l : ξ.L, ξ.prob l * Real.sqrt (condMutualInfo (ω_PMFN l)) ≤ Real.sqrt z :=
    (ts_sum_mul_sqrt_le ξ.prob (fun l => condMutualInfo (ω_PMFN l)) ξ.prob_nonneg ξ.prob_sum_one hcmi2_nn).trans
      (Real.sqrt_le_sqrt hcmi2)
  have hs3 : ∑ l : ξ.L, ξ.prob l * Real.sqrt (condMutualInfo (ω_QNFM l)) ≤ Real.sqrt z :=
    (ts_sum_mul_sqrt_le ξ.prob (fun l => condMutualInfo (ω_QNFM l)) ξ.prob_nonneg ξ.prob_sum_one hcmi3_nn).trans
      (Real.sqrt_le_sqrt hcmi3)
  have hs4 : ∑ l : ξ.L, ξ.prob l * Real.sqrt (condMutualInfo (ω_PMFNQ l)) ≤ Real.sqrt x :=
    (ts_sum_mul_sqrt_le ξ.prob (fun l => condMutualInfo (ω_PMFNQ l)) ξ.prob_nonneg ξ.prob_sum_one hcmi4_nn).trans
      (Real.sqrt_le_sqrt hcmi4)
  have hsqz_le_x : Real.sqrt z ≤ Real.sqrt x := Real.sqrt_le_sqrt hzx
  refine ⟨ω', hω'_st, hω'_ptL, ?_, ?_, ?_, ?_⟩
  · -- Full leaf trace distance `≤ 3 √x`
    calc ∑ l : ξ.L, ξ.prob l * (traceNorm (ω' l - leafExt i l) / 2)
        ≤ ∑ l : ξ.L, ξ.prob l *
            (Real.sqrt (mutualInfo (ω_MN l)) +
             Real.sqrt (condMutualInfo (ω_QNFM l)) +
             Real.sqrt (condMutualInfo (ω_PMFNQ l))) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
            ((hExt.traceDist_le_purified (ω' l) (leafExt i l) (hω'_st l) (hleafCompat.1 i l)).trans
              (hω'_full l)) (ξ.prob_nonneg l)
      _ = (∑ l, ξ.prob l * Real.sqrt (mutualInfo (ω_MN l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_QNFM l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_PMFNQ l))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 3 * Real.sqrt x := by linarith
  · -- `B_i` trace distance `≤ 3 √x`
    calc ∑ l : ξ.L, ξ.prob l *
          (traceNorm ((G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
                      G.traceAVToB i (ξ.branchAV l)) / 2)
        ≤ ∑ l : ξ.L, ξ.prob l *
            (Real.sqrt (mutualInfo (ω_MN l)) +
             Real.sqrt (condMutualInfo (ω_QNFM l)) +
             Real.sqrt (condMutualInfo (ω_PMFNQ l))) := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ξ.prob_nonneg l)
          rw [← hω'_ptL l, ← hleafCompat.2.1 i l]
          exact (hExt.traceDist_le_purified _ _ (ts_ptL_state (hω'_st l))
            (ts_ptL_state (hleafCompat.1 i l))).trans
            ((ts_purified_ptL_le hExt (hω'_st l) (hleafCompat.1 i l)).trans (hω'_full l))
      _ = (∑ l, ξ.prob l * Real.sqrt (mutualInfo (ω_MN l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_QNFM l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_PMFNQ l))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 3 * Real.sqrt x := by linarith
  · -- `B_far = Mfar × Nfar` trace distance `≤ √z`
    refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ξ.prob_nonneg l)).trans hs1
    have hfar_prod : partialTraceLeft ((G.traceToM i (ξ.alpha l) ⊗ₖ
        G.traceToN i (ξ.beta l)).submatrix eB.symm eB.symm) =
        partialTraceRight (ω_MN l) ⊗ₖ partialTraceLeft (ω_MN l) := by
      have hcompat := hleafCompat.2.1 i l
      have hM : G.traceToM i (ξ.alpha l) = partialTraceRight (partialTraceLeft (leafExt i l)) := by
        rw [hcompat, ts_traceAVToB_ptR]; rfl
      have hN : G.traceToN i (ξ.beta l) = partialTraceLeft (partialTraceLeft (leafExt i l)) := by
        rw [hcompat, ts_traceAVToB_ptL]; rfl
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      simp only [partialTraceLeft, partialTraceRight, submatrix_apply, heB_symm, kronecker_apply,
        ω_MN, ρ₀, TwoScaleSplit.leafToSplit]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hM, hN]
      congr 1
      · simp only [partialTraceRight, partialTraceLeft]
        have hNsum : ∀ p_ : P,
            (∑ n' : G.N i, ∑ x : G.X_leaf i,
              leafExt i l (x, (S.eqM i).symm (p_, m₁), n') (x, (S.eqM i).symm (p_, m₂), n')) =
            ∑ n : N, ∑ c : C, ∑ f : F, ∑ q : Q,
              leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n))
                          ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n)) := by
          intro p_
          rw [← (S.eqN i).symm.sum_comp, Fintype.sum_prod_type]
          have hX : ∀ q n, (∑ x : G.X_leaf i,
              leafExt i l (x, (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n))
                          (x, (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n))) =
              ∑ c : C, ∑ f : F,
                leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n))
                            ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n)) :=
            fun _ _ => by rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
          simp_rw [hX]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        simp_rw [hNsum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
      · simp only [partialTraceRight, partialTraceLeft]
        have hMsum : ∀ q : Q,
            (∑ m' : G.M i, ∑ x : G.X_leaf i,
              leafExt i l (x, m', (S.eqN i).symm (q, n₁)) (x, m', (S.eqN i).symm (q, n₂))) =
            ∑ m : M, ∑ c : C, ∑ f : F, ∑ p_ : P,
              leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₁))
                          ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₂)) := by
          intro q
          rw [← (S.eqM i).symm.sum_comp, Fintype.sum_prod_type]
          have hX : ∀ p_ m, (∑ x : G.X_leaf i,
              leafExt i l (x, (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₁))
                          (x, (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₂))) =
              ∑ c : C, ∑ f : F,
                leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₁))
                            ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m), (S.eqN i).symm (q, n₂)) :=
            fun _ _ => by rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
          simp_rw [hX]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        simp_rw [hMsum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
    have hfar_orig : partialTraceLeft ((G.traceAVToB i (ξ.branchAV l)).submatrix eB.symm eB.symm) =
        ω_MN l := by
      rw [← hleafCompat.2.1 i l]
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      simp only [partialTraceLeft, submatrix_apply, heB_symm, ω_MN, ρ₀, TwoScaleSplit.leafToSplit]
      rw [Fintype.sum_prod_type]
      have hX : ∀ p_ q,
          (∑ x : G.X_leaf i,
            leafExt i l (x, (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                        (x, (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))) =
          ∑ c : C, ∑ f : F,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) :=
        fun _ _ => by rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [hX]
      have h1 : ∀ p_ : P,
          (∑ q : Q, ∑ c : C, ∑ f : F,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))) =
          ∑ c : C, ∑ f : F, ∑ q : Q,
            leafExt i l ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                        ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) := by
        intro p_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [hfar_prod, hfar_orig]
    have hst_prod := ts_kron_state (ts_ptR_state (hMN_st l)) (ts_ptL_state (hMN_st l))
    exact (hExt.traceDist_le_purified _ _ hst_prod (hMN_st l)).trans (by
      rw [ts_purified_symm hst_prod.1 (hMN_st l).1]
      exact hExt.purified_le_sqrt_mi (ω_MN l) (hMN_st l))
  · -- Far `F × M × N` trace distance `≤ 3 √z`
    let farOf (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
        Matrix (F × M × N) (F × M × N) ℂ :=
      fun a b => ∑ c : C, ∑ p_ : P, ∑ q : Q,
        S.leafToSplit i η ((c, a.1), (p_, a.2.1), (q, a.2.2))
                          ((c, b.1), (p_, b.2.1), (q, b.2.2))
    let e_FMN : (F × M × N) × (C × P × Q) ≃ (C × F) × (P × M) × (Q × N) :=
      { toFun := fun ⟨⟨f, m, n⟩, c, p_, q⟩ => ((c, f), (p_, m), (q, n))
        invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((f, m, n), c, p_, q)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hfar_st : ∀ η, IsState η → IsState (farOf η) := fun η hη => by
      have : farOf η = ts_mg e_FMN (S.leafToSplit i η) := by
        ext a b; simp only [farOf, ts_mg, Fintype.sum_prod_type]; rfl
      rw [this]; exact ts_mg_state e_FMN (ts_submatrix_state eLeaf hη)
    calc ∑ l : ξ.L, ξ.prob l * (traceNorm (farOf (ω' l) - farOf (leafExt i l)) / 2)
        ≤ ∑ l : ξ.L, ξ.prob l *
            (Real.sqrt (mutualInfo (ω_MN l)) +
             Real.sqrt (condMutualInfo (ω_QNFM l)) +
             Real.sqrt (condMutualInfo (ω_PMFN l))) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
            ((hExt.traceDist_le_purified _ _ (hfar_st (ω' l) (hω'_st l))
              (hfar_st (leafExt i l) (hleafCompat.1 i l))).trans (hω'_far l)) (ξ.prob_nonneg l)
      _ = (∑ l, ξ.prob l * Real.sqrt (mutualInfo (ω_MN l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_QNFM l))) +
          (∑ l, ξ.prob l * Real.sqrt (condMutualInfo (ω_PMFN l))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 3 * Real.sqrt z := by linarith

end PerLeafConstruction

/-! ### Main Theorem: Proposition 9.9 (Two-Scale Criterion) -/

set_option maxHeartbeats 800000 in
/-- Proposition 9.9 (Two-scale criterion, display (9.9) and its exponential specialization):
There exist constants `x₀ > 0` and `C' > 0` depending only on the fixed data `(p, C₁, J_loc)` such
that under Assumption 9.2, `[GoI, Prop 4.3]`, Lieb–Ruskai SSA, and `TwoScaleExternalInputs`, for
any hub extension `ξ` of `γ_{AV}` and per-leaf compatible labelled extensions `leafExt` satisfying
the two-scale bounds (9.8) with `0 < z ≤ x ≤ x₀`:
1. `log Z(J_+) ≥ log Z(J_-) - δ₀ - δ_⋆ - b_*(ξ) - C' * ((1 + h²) √x + (1 + n) √z + h₂(C' √x))`.
2. In particular, if `x ≤ e^{-c g} ≤ x₀` and `z ≤ n^{-4} e^{-c g}` (`c > 0`, `g ≥ 1`), then
   `log Z(J_+) ≥ log Z(J_-) - δ₀ - δ_⋆ - b_*(ξ) - C' * ((1 + h²) e^{-c g / 2} + 2 n⁻¹ e^{-c g / 2} + h₂(C' e^{-c g / 2}))`. -/
theorem prop_9_9_proof (p : ℕ) (C₁ J_loc : ℝ) (hC₁ : 0 < C₁) (hJloc : 0 < J_loc) :
    ∃ x₀ C' : ℝ, 0 < x₀ ∧ 0 < C' ∧ C' * Real.sqrt x₀ ≤ 1 / 2 ∧
      ∀ (G : VariationalGeometry) (hp : G.p = p)
        (S : TwoScaleSplit G) (hSC : S.C₁ = C₁) (hSJ : S.J_loc = J_loc)
        (hSSA : StrongSubadditivityInput) (hExt : TwoScaleExternalInputs)
        (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
        (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
        (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
        (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
        (hEsplit : LeafEnergySplit S Hleaf)
        (δ₀ δ_star z x : ℝ)
        (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
        (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
        (ξ : HubLabelledTrial G)
        (hext : ξ.unlabelledAV =
          partialTraceRight (assocMatrix (gibbsState (G.fullHamiltonian HAminus HV Hleaf))))
        (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
        (hleafCompat : CompatibleLeafExtensions ξ
          (gibbsState (G.fullHamiltonian HAminus HV Hleaf)) leafExt)
        (hz0 : 0 < z) (hzx : z ≤ x) (hxx0 : x ≤ x₀)
        (hCMI : TwoScaleCMIBounds S ξ leafExt z x),
        let Jplus := G.fullHamiltonian HAplus HV Hleaf
        let Jminus := G.fullHamiltonian HAminus HV Hleaf
        (Real.log (gibbsPartition Jplus) ≥
          Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
          C' * ((1 + S.h ^ 2) * Real.sqrt x + (1 + S.n_sites) * Real.sqrt z +
            Real.binEntropy (C' * Real.sqrt x))) ∧
        (∀ c g : ℝ, 0 < c → 1 ≤ g →
          x ≤ Real.exp (-(c * g)) →
          Real.exp (-(c * g)) ≤ x₀ →
          z ≤ S.n_sites ^ (-4 : ℝ) * Real.exp (-(c * g)) →
          Real.log (gibbsPartition Jplus) ≥
            Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
            C' * ((1 + S.h ^ 2) * Real.exp (-(c * g / 2)) +
              2 * S.n_sites⁻¹ * Real.exp (-(c * g / 2)) +
              Real.binEntropy (C' * Real.exp (-(c * g / 2))))) := by
  let C' : ℝ := 3 + 16 * (p : ℝ) + (p : ℝ) * (30 + 6 * J_loc) * C₁
  have hC'_ge3 : 3 ≤ C' := by
    have h1 : 0 ≤ 16 * (p : ℝ) := by positivity
    have h2 : 0 ≤ (p : ℝ) * (30 + 6 * J_loc) * C₁ := by positivity
    linarith
  have hC'_pos : 0 < C' := by linarith
  let x₀ : ℝ := (1 / (2 * C')) ^ 2
  have hx₀_pos : 0 < x₀ := by positivity
  have hCx₀ : C' * Real.sqrt x₀ = 1 / 2 := by
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * C'))]
    field_simp
  refine ⟨x₀, C', hx₀_pos, hC'_pos, hCx₀.le, ?_⟩
  intro G hp S hSC hSJ hSSA hExt HAplus HAminus HV Hleaf hJp hJm hHV hHl hEsplit
    δ₀ δ_star z x hAssump hStar ξ hext leafExt hleafCompat hz0 hzx hxx0 hCMI
  dsimp only
  set Jplus := G.fullHamiltonian HAplus HV Hleaf
  set Jminus := G.fullHamiltonian HAminus HV Hleaf
  set γ := gibbsState Jminus
  set γAV := ξ.unlabelledAV
  have hx0 : 0 < x := hz0.trans_le hzx
  have hsqx_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqz_nn : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have h3sqx_le : 3 * Real.sqrt x ≤ C' * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hC'_ge3 hsqx_nn
  have hCsqx_le_half : C' * Real.sqrt x ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxx0) hC'_pos.le
    linarith [hCx₀]
  have h3sqx_le_half : 3 * Real.sqrt x ≤ 1 / 2 := h3sqx_le.trans hCsqx_le_half
  have hsqz_le_3sqx : Real.sqrt z ≤ 3 * Real.sqrt x := by
    have := Real.sqrt_le_sqrt hzx; linarith
  have h3sqz_le_3sqx : 3 * Real.sqrt z ≤ 3 * Real.sqrt x := by
    have := Real.sqrt_le_sqrt hzx; linarith
  -- Step 1: Call Proposition 9.8 (part 1) to get optimal `θ^l` and hub entropy bound
  obtain ⟨⟨θ, hθ_st, hθ_M, hθ_opt⟩, h98_all⟩ :=
    prop_9_8_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar ξ hext
  have h98 := (h98_all θ hθ_st hθ_M hθ_opt).1
  set τAV := ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (θ l ⊗ₖ ξ.beta l)
  set d_err : Fin G.p → ℝ := fun i =>
    |cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
     cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l))|
  have hτAV_st : IsState τAV :=
    ts_mix_state ξ.prob ξ.prob_nonneg ξ.prob_sum_one _
      (fun l => ts_kron_state (hθ_st l) (ts_ptL_state (ξ.branchAV_state l)))
  -- Step 2: Gibbs variational identity + SSA leaf chain on `γ = gibbsState Jminus`
  have hJm_full : Jminus.IsHermitian := ts_full_herm G HAminus HV Hleaf hJm hHV hHl
  have hγ_st : IsState γ := by
    have h1 := gibbs_variational_identity Jminus γ hJm_full
    -- Construct `IsState (gibbsState Jminus)` directly from spectral theorem
    obtain ⟨U, hU, hUJ⟩ := ts_spec_ex Jminus hJm_full
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hexp : NormedSpace.exp (-Jminus) =
        U * diagonal (fun k => ((Real.exp (-hJm_full.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
      have hneg : -Jminus = U * diagonal (fun k => ((-hJm_full.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hUJ]
        rw [← Matrix.neg_mul, ← Matrix.mul_neg]
        congr 2; ext a b; by_cases h : a = b <;> simp [h]
      rw [hneg]
      have hconj : NormedSpace.exp (U * diagonal (fun k => ((-hJm_full.eigenvalues k : ℝ) : ℂ)) * Uᴴ) =
          U * NormedSpace.exp (diagonal (fun k => ((-hJm_full.eigenvalues k : ℝ) : ℂ))) * Uᴴ := by
        have hunit : IsUnit U := ⟨⟨U, Uᴴ, hU, hU'⟩, rfl⟩
        have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU
        rw [← hinv]
        exact Matrix.exp_conj U _ hunit
      have hd : NormedSpace.exp (fun k => ((-hJm_full.eigenvalues k : ℝ) : ℂ)) =
          fun k => ((Real.exp (-hJm_full.eigenvalues k) : ℝ) : ℂ) := by
        funext k
        refine (Pi.coe_exp (𝔸 := fun _ : G.A × G.V × G.X => ℂ)
          (fun k => ((-hJm_full.eigenvalues k : ℝ) : ℂ)) k).trans ?_
        rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
      rw [hconj, Matrix.exp_diagonal, hd]
    have hZ_eq : gibbsPartition Jminus = ∑ k, Real.exp (-hJm_full.eigenvalues k) := by
      unfold gibbsPartition
      rw [hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => rfl
    have hZ_pos : 0 < gibbsPartition Jminus := by
      rw [hZ_eq]
      exact Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
    constructor
    · unfold γ gibbsState
      rw [hexp]
      refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (inv_nonneg.mpr hZ_pos.le))
      exact Matrix.PosSemidef.mul_mul_conjTranspose_same
        (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (Real.exp_pos _).le) U
    · unfold γ gibbsState
      rw [trace_smul, smul_eq_mul, hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU',
        Matrix.one_mul, trace_diagonal, hZ_eq]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hZ_eq ▸ hZ_pos]),
        Complex.ofReal_one]
  have hgibbs_id := (gibbs_variational_identity Jminus γ hJm_full hγ_st).1
  have hrel0 : quantumRelativeEntropy γ (gibbsState Jminus) = 0 := by
    unfold quantumRelativeEntropy; simp [γ]
  rw [hrel0, sub_zero] at hgibbs_id
  have hchain := ts_entropy_leaf_chain G hSSA γ hγ_st
  rw [← hext] at hchain
  have htr_Jm := ts_trace_full G HAminus HV Hleaf γ
  rw [← hext] at htr_Jm
  -- Check `τ_A`, `τ_V = γ_V`, and separate-field comparison summed over `l`
  have hτ_A : partialTraceRight τAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • θ l := by
    ext a a'
    simp only [τAV, partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    have h := congrArg (fun M => M a a') (ts_ptR_kron (θ l) (ξ.beta l) (ts_ptL_state (ξ.branchAV_state l)).2)
    simpa [partialTraceRight] using congrArg (((ξ.prob l : ℝ) : ℂ) * ·) h
  have hτ_V : partialTraceLeft τAV = partialTraceLeft γAV := by
    have h1 : partialTraceLeft τAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.beta l := by
      ext v v'
      simp only [τAV, partialTraceLeft, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      have h := congrArg (fun M => M v v') (ts_ptL_kron (θ l) (ξ.beta l) (hθ_st l).2)
      simpa [partialTraceLeft] using congrArg (((ξ.prob l : ℝ) : ℂ) * ·) h
    have h2 : partialTraceLeft γAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.beta l := by
      ext v v'
      simp only [γAV, HubLabelledTrial.unlabelledAV, HubLabelledTrial.beta, partialTraceLeft,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
  have hγ_A : partialTraceRight γAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.alpha l := by
    ext a a'
    simp only [γAV, HubLabelledTrial.unlabelledAV, HubLabelledTrial.alpha, partialTraceRight,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  -- By Lemma 9.4 monotonicity on each `l`: `S(θ l) - Tr(HAplus θ l) ≥ S(α l) - Tr(HAminus α l) - δ₀`
  have h94_sum :
      (∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) - vonNeumannEntropy (ξ.alpha l))) -
        (HAplus * partialTraceRight τAV).trace.re +
        (HAminus * partialTraceRight γAV).trace.re ≥ -δ₀ := by
    rw [hτ_A, hγ_A, ts_trace_mix, ts_trace_mix]
    have hpt : ∀ l : ξ.L,
        vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re ≥
        vonNeumannEntropy (ξ.alpha l) - (HAminus * ξ.alpha l).trace.re - δ₀ := by
      intro l
      have hα_st : IsState (ξ.alpha l) := ts_ptR_state (ξ.branchAV_state l)
      have hmono := lem_9_4_mono_proof G HAplus HAminus hJp hJm δ₀ hAssump
        (fun i => G.traceToM i (ξ.alpha l)) ⟨ξ.alpha l, hα_st, fun _ => rfl⟩
      have hle : vonNeumannEntropy (ξ.alpha l) - (HAminus * ξ.alpha l).trace.re ≤
          constrainedFreeEntropy G HAminus (fun i => G.traceToM i (ξ.alpha l)) := by
        unfold constrainedFreeEntropy
        apply le_csSup
        · refine ⟨Real.log (gibbsPartition HAminus), ?_⟩
          rintro r ⟨η, hη, -, rfl⟩
          exact (gibbs_variational_identity HAminus η hJm hη).2
        · exact ⟨ξ.alpha l, hα_st, fun _ => rfl, rfl⟩
      linarith [hθ_opt l]
    have hweighted := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt l) (ξ.prob_nonneg l)
    have hsum1 : ∑ l : ξ.L, ξ.prob l * δ₀ = δ₀ := by
      rw [← Finset.sum_mul, ξ.prob_sum_one, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hweighted ⊢
    linarith
  -- Step 3: Per-leaf construction & error bounds for every `i : Fin G.p`
  have hleaf_err : ∀ i : Fin G.p,
      ∃ Ω'i : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ,
        IsState Ω'i ∧
        partialTraceLeft Ω'i = G.traceAVToB i τAV ∧
        d_err i +
          |condEntropy Ω'i - condEntropy (G.traceAVXToLeaf i γ)| +
          |(Hleaf i * (Ω'i - G.traceAVXToLeaf i γ)).trace.re| ≤
          (30 + 6 * J_loc) * C₁ * S.h ^ 2 * Real.sqrt x +
          (10 + 6 * J_loc) * C₁ * S.n_sites * Real.sqrt z +
          16 * Real.binEntropy (3 * Real.sqrt x) := by
    intro i
    let eB : G.B i ≃ (S.P i × S.Q i) × (S.Mfar i × S.Nfar i) :=
      (Equiv.prodCongr (S.eqM i) (S.eqN i)).trans (Equiv.prodProdProdComm _ _ _ _)
    obtain ⟨ω', hω'_st, hω'_ptL, hω'_td_full, hω'_td_B, hω'_td_Bfar, hω'_td_far⟩ :=
      ts_build_leaf G S hSSA hExt ξ γ leafExt hleafCompat z x hz0 hzx hCMI i
    let Ω'i : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
      ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ω' l
    have hΩ'i_st : IsState Ω'i := ts_mix_state ξ.prob ξ.prob_nonneg ξ.prob_sum_one ω' hω'_st
    have hΩ'i_ptL : partialTraceLeft Ω'i = G.traceAVToB i τAV := by
      ext b b'
      simp only [Ω'i, τAV, partialTraceLeft, ts_traceAVToB_eq, ts_mg_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      have h1 := congrArg (fun M => M b b') (hω'_ptL l)
      have h2 := congrArg (fun M => M b b') (ts_traceAVToB_kron G i (θ l) (ξ.beta l))
      rw [hθ_M l i, ts_traceAVToB_eq] at h2
      simpa [partialTraceLeft] using congrArg (((ξ.prob l : ℝ) : ℂ) * ·) (h1.trans h2.symm)
    -- Dimension log bounds from `S.near_dim_bound i` and `S.far_dim_bound i`
    have hlogP_nn : 0 ≤ Real.log (Fintype.card (S.P i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.P i))
    have hlogQ_nn : 0 ≤ Real.log (Fintype.card (S.Q i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.Q i))
    have hlogC_nn : 0 ≤ Real.log (Fintype.card (S.Cnear i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.Cnear i))
    have hlogM_nn : 0 ≤ Real.log (Fintype.card (S.Mfar i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.Mfar i))
    have hlogN_nn : 0 ≤ Real.log (Fintype.card (S.Nfar i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.Nfar i))
    have hlogF_nn : 0 ≤ Real.log (Fintype.card (S.Ffar i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.Ffar i))
    have hnear := S.near_dim_bound i
    have hfar := S.far_dim_bound i
    rw [hSC] at hnear hfar
    have hlogPQ : Real.log (Fintype.card (S.P i × S.Q i) : ℝ) ≤ C₁ * S.h ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul
        (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
      linarith
    have hlogC : Real.log (Fintype.card (S.Cnear i) : ℝ) ≤ C₁ * S.h ^ 2 := by linarith
    have hlogMN : Real.log (Fintype.card (S.Mfar i × S.Nfar i) : ℝ) ≤ C₁ * S.n_sites := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul
        (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
      linarith
    have hlogF : Real.log (Fintype.card (S.Ffar i) : ℝ) ≤ C₁ * S.n_sites := by linarith
    -- (A) Bound `d_err i ≤ 12 C₁ h² √x + 4 C₁ n √z + 8 h₂(3 √x)`
    have hd_err_le : d_err i ≤
        12 * C₁ * S.h ^ 2 * Real.sqrt x + 4 * C₁ * S.n_sites * Real.sqrt z +
        8 * Real.binEntropy (3 * Real.sqrt x) := by
      let σB : ξ.L → Matrix (G.B i) (G.B i) ℂ :=
        fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)
      let ρB : ξ.L → Matrix (G.B i) (G.B i) ℂ :=
        fun l => G.traceAVToB i (ξ.branchAV l)
      have hσB_st : ∀ l, IsState (σB l) := fun l => by
        dsimp only [σB]; rw [← hω'_ptL l]; exact ts_ptL_state (hω'_st l)
      have hρB_st : ∀ l, IsState (ρB l) := fun l => by
        dsimp only [ρB]; rw [← hleafCompat.2.1 i l]; exact ts_ptL_state (hleafCompat.1 i l)
      -- Compare `cqStepMI i ξ.prob σB - cqStepMI i ξ.prob ρB`
      let f_lt : ξ.L → (∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) := fun l j => l j.1
      let f_le : ξ.L → (ξ.Label i × ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) :=
        fun l => (l i, fun j => l j.1)
      let mkLT (η : ξ.L → Matrix (G.B i) (G.B i) ℂ) :
          Matrix ((∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) × G.B i)
                 ((∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) × G.B i) ℂ :=
        fun x y => if x.1 = y.1 then
          ∑ l : ξ.L, if f_lt l = x.1 then ((ξ.prob l : ℝ) : ℂ) * η l x.2 y.2 else 0
        else 0
      let mkLE (η : ξ.L → Matrix (G.B i) (G.B i) ℂ) :
          Matrix ((ξ.Label i × ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) × G.B i)
                 ((ξ.Label i × ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) × G.B i) ℂ :=
        fun x y => if x.1 = y.1 then
          ∑ l : ξ.L, if f_le l = x.1 then ((ξ.prob l : ℝ) : ℂ) * η l x.2 y.2 else 0
        else 0
      have h_ptL_eq : ∀ η : ξ.L → Matrix (G.B i) (G.B i) ℂ,
          partialTraceLeft (cqPrefixStep i ξ.prob η) = mkLT η := by
        intro η; ext ⟨u, b⟩ ⟨u', b'⟩
        unfold partialTraceLeft cqPrefixStep
        dsimp only [mkLT, f_lt]
        by_cases hu : u = u'
        · subst hu
          simp only [and_self, ite_true]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single (l i)]
          · simp [funext_iff]
          · intro a _ ha; simp [Ne.symm ha]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp [hu]
      have h_assoc_eq : ∀ η : ξ.L → Matrix (G.B i) (G.B i) ℂ,
          assocMatrix (cqPrefixStep i ξ.prob η) = mkLE η := by
        intro η; ext ⟨⟨a, u⟩, b⟩ ⟨⟨a', u'⟩, b'⟩
        simp only [assocMatrix, cqPrefixStep, mkLE, f_le, Prod.mk.injEq, funext_iff]
      have h_cls_eq : ∀ η : ξ.L → Matrix (G.B i) (G.B i) ℂ, (∀ l, IsState (η l)) →
          partialTraceRight (assocMatrix (cqPrefixStep i ξ.prob η)) =
          (fun x y => if x = y then
            ∑ l : ξ.L, if f_le l = x then ((ξ.prob l : ℝ) : ℂ) else 0 else 0) := by
        intro η hη; ext x y
        rw [h_assoc_eq]
        unfold partialTraceRight
        dsimp only [mkLE]
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : f_le l = x
          · simp only [hl, ite_true, ← Finset.mul_sum]
            have htr : ∑ b : G.B i, η l b b = (η l).trace := rfl
            rw [htr, (hη l).2, mul_one]
          · simp [hl]
        · simp [hxy]
      have h_cls2_eq : ∀ η : ξ.L → Matrix (G.B i) (G.B i) ℂ, (∀ l, IsState (η l)) →
          partialTraceRight (partialTraceLeft (cqPrefixStep i ξ.prob η)) =
          (fun x y => if x = y then
            ∑ l : ξ.L, if f_lt l = x then ((ξ.prob l : ℝ) : ℂ) else 0 else 0) := by
        intro η hη; ext x y
        rw [h_ptL_eq]
        unfold partialTraceRight
        dsimp only [mkLT]
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : f_lt l = x
          · simp only [hl, ite_true, ← Finset.mul_sum]
            have htr : ∑ b : G.B i, η l b b = (η l).trace := rfl
            rw [htr, (hη l).2, mul_one]
          · simp [hl]
        · simp [hxy]
      have hdiff_eq : cqStepMI i ξ.prob σB - cqStepMI i ξ.prob ρB =
          (vonNeumannEntropy (mkLT σB) - vonNeumannEntropy (mkLT ρB)) -
          (vonNeumannEntropy (mkLE σB) - vonNeumannEntropy (mkLE ρB)) := by
        unfold cqStepMI condMutualInfo
        have hS_full : ∀ η : ξ.L → Matrix (G.B i) (G.B i) ℂ, (∀ l, IsState (η l)) →
            vonNeumannEntropy (cqPrefixStep i ξ.prob η) = vonNeumannEntropy (mkLE η) := by
          intro η hη
          have hH : (cqPrefixStep i ξ.prob η).IsHermitian := by
            ext ⟨a, u, b⟩ ⟨a', u', b'⟩
            simp only [conjTranspose_apply, cqPrefixStep]
            by_cases h : a = a' ∧ u = u'
            · rcases h with ⟨rfl, rfl⟩
              simp only [and_self, ite_true, star_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs
              · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
                have hHη := (hη l).1.isHermitian.apply b b'
                rw [← Complex.star_def, hHη, mul_comm]
              · simp
            · have h' : ¬ (a' = a ∧ u' = u) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
              simp [h, h']
          rw [← h_assoc_eq]
          exact (ts_ent_submatrix (Equiv.prodAssoc _ _ _) _ hH).symm
        rw [h_cls_eq σB hσB_st, h_cls_eq ρB hρB_st,
            h_cls2_eq σB hσB_st, h_cls2_eq ρB hρB_st,
            h_ptL_eq σB, h_ptL_eq ρB,
            hS_full σB hσB_st, hS_full ρB hρB_st]
        ring
      have hLT := ts_cq_split_entropy_diff hExt eB ξ.prob ξ.prob_nonneg ξ.prob_sum_one
        f_lt σB ρB hσB_st hρB_st (by positivity) (by positivity) le_rfl hsqz_le_3sqx
        h3sqx_le_half hω'_td_B hω'_td_Bfar
      have hLE := ts_cq_split_entropy_diff hExt eB ξ.prob ξ.prob_nonneg ξ.prob_sum_one
        f_le σB ρB hσB_st hρB_st (by positivity) (by positivity) le_rfl hsqz_le_3sqx
        h3sqx_le_half hω'_td_B hω'_td_Bfar
      change |cqStepMI i ξ.prob σB - cqStepMI i ξ.prob ρB| ≤ _
      rw [hdiff_eq]
      have habs := abs_sub (vonNeumannEntropy (mkLT σB) - vonNeumannEntropy (mkLT ρB))
        (vonNeumannEntropy (mkLE σB) - vonNeumannEntropy (mkLE ρB))
      have hmPQ : 2 * (3 * Real.sqrt x) * Real.log (Fintype.card (S.P i × S.Q i) : ℝ) ≤
          6 * C₁ * S.h ^ 2 * Real.sqrt x := by
        have hm := mul_le_mul_of_nonneg_left hlogPQ (show 0 ≤ 2 * (3 * Real.sqrt x) by positivity)
        linarith
      have hmMN : 2 * Real.sqrt z * Real.log (Fintype.card (S.Mfar i × S.Nfar i) : ℝ) ≤
          2 * C₁ * S.n_sites * Real.sqrt z := by
        have hm := mul_le_mul_of_nonneg_left hlogMN (show 0 ≤ 2 * Real.sqrt z by positivity)
        linarith
      linarith
    -- (B) Leaf trace distances `½ ‖Ω'i - γ_i‖₁ ≤ 3 √x` and far `½ ‖Ω'i_FMN - γ_i_FMN‖₁ ≤ 3 √z`
    set γ_i := G.traceAVXToLeaf i γ
    have hγi_eq : γ_i = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • leafExt i l := (hleafCompat.2.2 i).symm
    have hγi_st : IsState γ_i := by
      rw [hγi_eq]; exact ts_mix_state ξ.prob ξ.prob_nonneg ξ.prob_sum_one _ (hleafCompat.1 i)
    have htd_leaf : traceNorm (Ω'i - γ_i) / 2 ≤ 3 * Real.sqrt x := by
      have hsub : Ω'i - γ_i = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (ω' l - leafExt i l) := by
        rw [hγi_eq]; simp only [Ω'i, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      have hsum := ts_traceNorm_sum_le Finset.univ ξ.prob (fun l _ => ξ.prob_nonneg l)
        (fun l => ω' l - leafExt i l)
        (fun l _ => (hω'_st l).1.isHermitian.sub (hleafCompat.1 i l).1.isHermitian)
      have hdiv : (∑ l : ξ.L, ξ.prob l * traceNorm (ω' l - leafExt i l)) / 2 =
          ∑ l : ξ.L, ξ.prob l * (traceNorm (ω' l - leafExt i l) / 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      linarith
    let farOf (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :
        Matrix (S.Ffar i × S.Mfar i × S.Nfar i) (S.Ffar i × S.Mfar i × S.Nfar i) ℂ :=
      fun a b => ∑ c : S.Cnear i, ∑ p_ : S.P i, ∑ q : S.Q i,
        S.leafToSplit i η ((c, a.1), (p_, a.2.1), (q, a.2.2))
                          ((c, b.1), (p_, b.2.1), (q, b.2.2))
    let eLeaf : (S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i) ≃
        G.X_leaf i × G.B i :=
      Equiv.prodCongr (S.eqX i).symm (Equiv.prodCongr (S.eqM i).symm (S.eqN i).symm)
    let e_FMN : (S.Ffar i × S.Mfar i × S.Nfar i) × (S.Cnear i × S.P i × S.Q i) ≃
        (S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i) :=
      { toFun := fun ⟨⟨f, m, n⟩, c, p_, q⟩ => ((c, f), (p_, m), (q, n))
        invFun := fun ⟨⟨c, f⟩, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((f, m, n), c, p_, q)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hfar_mg : ∀ η, farOf η = ts_mg (e_FMN.trans eLeaf) η := fun η => by
      ext a b; simp only [farOf, ts_mg, TwoScaleSplit.leafToSplit, Fintype.sum_prod_type]; rfl
    have hfar_st : ∀ η, IsState η → IsState (farOf η) := fun η hη => by
      rw [hfar_mg]; exact ts_mg_state _ hη
    have htd_far : traceNorm (farOf Ω'i - farOf γ_i) / 2 ≤ 3 * Real.sqrt z := by
      have hsub : farOf Ω'i - farOf γ_i =
          ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (farOf (ω' l) - farOf (leafExt i l)) := by
        rw [hfar_mg Ω'i, hfar_mg γ_i, hγi_eq]
        dsimp only [Ω'i]
        rw [ts_mg_sum, ts_mg_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← smul_sub, ← hfar_mg, ← hfar_mg]
      rw [hsub]
      have hsum := ts_traceNorm_sum_le Finset.univ ξ.prob (fun l _ => ξ.prob_nonneg l)
        (fun l => farOf (ω' l) - farOf (leafExt i l))
        (fun l _ => (hfar_st _ (hω'_st l)).1.isHermitian.sub
          (hfar_st _ (hleafCompat.1 i l)).1.isHermitian)
      have hdiv : (∑ l : ξ.L, ξ.prob l * traceNorm (farOf (ω' l) - farOf (leafExt i l))) / 2 =
          ∑ l : ξ.L, ξ.prob l * (traceNorm (farOf (ω' l) - farOf (leafExt i l)) / 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      linarith
    -- (C) Leaf energy difference `≤ 6 J_loc C₁ h² √x + 6 J_loc C₁ n √z`
    have henergy_le : |(Hleaf i * (Ω'i - γ_i)).trace.re| ≤
        6 * J_loc * C₁ * S.h ^ 2 * Real.sqrt x + 6 * J_loc * C₁ * S.n_sites * Real.sqrt z := by
      obtain ⟨Hnear, Hfar, _, _, hHn_bd, hHf_bd, hsplit_H⟩ := hEsplit i
      rw [hSC, hSJ] at hHn_bd hHf_bd
      have htr_split : (Hleaf i * (Ω'i - γ_i)).trace =
          (Hnear * (Ω'i - γ_i)).trace + (Hfar * (farOf Ω'i - farOf γ_i)).trace := by
        have hsub_tr : ∀ (A B : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ),
            (A * B).trace = (S.leafToSplit i A * S.leafToSplit i B).trace := by
          intro A B
          unfold Matrix.trace
          rw [← eLeaf.sum_comp]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [diag_apply, mul_apply, TwoScaleSplit.leafToSplit]
          exact (eLeaf.sum_comp _).symm
        rw [hsub_tr (Hleaf i) (Ω'i - γ_i), hsub_tr Hnear (Ω'i - γ_i)]
        let Hfar_emb : Matrix ((S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i))
            ((S.Cnear i × S.Ffar i) × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i)) ℂ :=
          fun x y => if x.1.1 = y.1.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2.1 = y.2.2.1 then
            Hfar (x.1.2, x.2.1.2, x.2.2.2) (y.1.2, y.2.1.2, y.2.2.2) else 0
        have hHeq : S.leafToSplit i (Hleaf i) = S.leafToSplit i Hnear + Hfar_emb := by
          ext x y; exact hsplit_H x y
        rw [hHeq, add_mul, trace_add]
        congr 1
        rw [ts_mg_trace_mul e_FMN Hfar Hfar_emb (S.leafToSplit i (Ω'i - γ_i))]
        · congr 2
          ext a b
          simp only [ts_mg, farOf, Matrix.sub_apply, TwoScaleSplit.leafToSplit,
            Fintype.sum_prod_type, Finset.sum_sub_distrib]
          rfl
        · rintro ⟨f₁, m₁, n₁⟩ ⟨c₁, p₁, q₁⟩ ⟨f₂, m₂, n₂⟩ ⟨c₂, p₂, q₂⟩
          simp only [Hfar_emb, e_FMN, Equiv.coe_fn_mk, Prod.mk.injEq, and_assoc]
      rw [htr_split, Complex.add_re]
      have h1 := ts_abs_re_trace_mul_le (Y := Hnear) (hΩ'i_st.1.isHermitian.sub hγi_st.1.isHermitian)
      have h2 := ts_abs_re_trace_mul_le (Y := Hfar)
        ((hfar_st Ω'i hΩ'i_st).1.isHermitian.sub (hfar_st γ_i hγi_st).1.isHermitian)
      have htr1 : traceNorm (Ω'i - γ_i) ≤ 6 * Real.sqrt x := by linarith
      have htr2 : traceNorm (farOf Ω'i - farOf γ_i) ≤ 6 * Real.sqrt z := by linarith
      have habs := abs_add_le (Hnear * (Ω'i - γ_i)).trace.re (Hfar * (farOf Ω'i - farOf γ_i)).trace.re
      have hn_nn : 0 ≤ S.n_sites := by linarith [S.hn]
      have hb1 : opNorm Hnear * traceNorm (Ω'i - γ_i) ≤ 6 * J_loc * C₁ * S.h ^ 2 * Real.sqrt x := by
        have hmul := mul_le_mul hHn_bd htr1 (ts_traceNorm_nonneg _) (by positivity)
        linarith
      have hb2 : opNorm Hfar * traceNorm (farOf Ω'i - farOf γ_i) ≤
          6 * J_loc * C₁ * S.n_sites * Real.sqrt z := by
        have hmul := mul_le_mul hHf_bd htr2 (ts_traceNorm_nonneg _) (by positivity)
        linarith
      linarith
    -- (D) Leaf conditional entropy difference `≤ 18 C₁ h² √x + 6 C₁ n √z + 8 h₂(3 √x)`
    have hcond_le : |condEntropy Ω'i - condEntropy γ_i| ≤
        18 * C₁ * S.h ^ 2 * Real.sqrt x + 6 * C₁ * S.n_sites * Real.sqrt z +
        8 * Real.binEntropy (3 * Real.sqrt x) := by
      -- Build the 4 subsystems in the telescoping identity:
      --   1: `C | (F × P × M × Q × N)`
      --   2: `F | (M × N)`
      --   3: `(P × Q) | (M × N)`
      --   4: `(P × Q) | (F × M × N)`
      let e1 : S.Cnear i × (S.Ffar i × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i)) ≃
          G.X_leaf i × G.B i :=
        ({ toFun := fun ⟨c, f, pm, qn⟩ => ((c, f), pm, qn)
           invFun := fun ⟨⟨c, f⟩, pm, qn⟩ => (c, f, pm, qn)
           left_inv := fun _ => rfl, right_inv := fun _ => rfl } : _ ≃ _).trans eLeaf
      let e4_to_1 : (S.P i × S.Q i) × (S.Ffar i × S.Mfar i × S.Nfar i) ≃
          S.Ffar i × (S.P i × S.Mfar i) × (S.Q i × S.Nfar i) :=
        { toFun := fun ⟨⟨p_, q⟩, f, m, n⟩ => (f, (p_, m), (q, n))
          invFun := fun ⟨f, ⟨p_, m⟩, ⟨q, n⟩⟩ => ((p_, q), f, m, n)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let e3_to_B : (S.P i × S.Q i) × (S.Mfar i × S.Nfar i) ≃ G.B i := eB.symm
      let mk1 (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) := η.submatrix e1 e1
      let mk4 (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :=
        (partialTraceLeft (mk1 η)).submatrix e4_to_1 e4_to_1
      let mk2 (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) := farOf η
      let mk3 (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ) :=
        (partialTraceLeft η).submatrix e3_to_B e3_to_B
      -- Exact telescoping identity:
      -- `condEntropy η = condEntropy (mk1 η) + condEntropy (mk2 η) - condEntropy (mk3 η) + condEntropy (mk4 η)`
      have htele_leaf : ∀ (η : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ), IsState η →
          condEntropy η =
            condEntropy (mk1 η) + condEntropy (mk2 η) - condEntropy (mk3 η) + condEntropy (mk4 η) := by
        intro η hη
        have h1_st : IsState (mk1 η) := ts_submatrix_state e1 hη
        have h4_st : IsState (mk4 η) := ts_submatrix_state e4_to_1 (ts_ptL_state h1_st)
        have h3_st : IsState (mk3 η) := ts_submatrix_state e3_to_B (ts_ptL_state hη)
        have hE1 : vonNeumannEntropy (mk1 η) = vonNeumannEntropy η :=
          ts_ent_submatrix e1 η hη.1.isHermitian
        have hE4 : vonNeumannEntropy (mk4 η) = vonNeumannEntropy (partialTraceLeft (mk1 η)) :=
          ts_ent_submatrix e4_to_1 _ (ts_ptL_state h1_st).1.isHermitian
        have hE3 : vonNeumannEntropy (mk3 η) = vonNeumannEntropy (partialTraceLeft η) :=
          ts_ent_submatrix e3_to_B _ (ts_ptL_state hη).1.isHermitian
        have h4_ptL : partialTraceLeft (mk4 η) = mk2 η := by
          ext ⟨f₁, m₁, n₁⟩ ⟨f₂, m₂, n₂⟩
          simp only [partialTraceLeft, mk4, mk1, mk2, farOf, submatrix_apply, Fintype.sum_prod_type,
            TwoScaleSplit.leafToSplit, e4_to_1, e1, eLeaf, Equiv.trans_apply, Equiv.coe_fn_mk,
            Equiv.prodCongr_apply, Prod.map_apply]
          calc ∑ p_ : S.P i, ∑ q : S.Q i, ∑ c : S.Cnear i,
                η ((S.eqX i).symm (c, f₁), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f₂), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))
              = ∑ p_ : S.P i, ∑ c : S.Cnear i, ∑ q : S.Q i,
                η ((S.eqX i).symm (c, f₁), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f₂), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c : S.Cnear i, ∑ p_ : S.P i, ∑ q : S.Q i,
                η ((S.eqX i).symm (c, f₁), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f₂), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) :=
                Finset.sum_comm
        have h23_ptL : partialTraceLeft (mk2 η) = partialTraceLeft (mk3 η) := by
          ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
          change (∑ f : S.Ffar i, ∑ c : S.Cnear i, ∑ p_ : S.P i, ∑ q : S.Q i,
            η ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
              ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))) =
            ∑ pq : S.P i × S.Q i, ∑ x : G.X_leaf i,
              η (x, (S.eqM i).symm (pq.1, m₁), (S.eqN i).symm (pq.2, n₁))
                (x, (S.eqM i).symm (pq.1, m₂), (S.eqN i).symm (pq.2, n₂))
          rw [Fintype.sum_prod_type]
          have hX : ∀ p_ q,
              (∑ x : G.X_leaf i,
                η (x, (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  (x, (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))) =
              ∑ c : S.Cnear i, ∑ f : S.Ffar i,
                η ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) :=
            fun _ _ => by rw [← (S.eqX i).symm.sum_comp, Fintype.sum_prod_type]
          simp_rw [hX]
          rw [Finset.sum_comm]
          have h2 : ∀ c : S.Cnear i,
              (∑ f : S.Ffar i, ∑ p_ : S.P i, ∑ q : S.Q i,
                η ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂))) =
              ∑ p_ : S.P i, ∑ q : S.Q i, ∑ f : S.Ffar i,
                η ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₁), (S.eqN i).symm (q, n₁))
                  ((S.eqX i).symm (c, f), (S.eqM i).symm (p_, m₂), (S.eqN i).symm (q, n₂)) := by
            intro c; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [h2]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p_ _ => Finset.sum_comm
        unfold condEntropy
        rw [hE1, hE4, hE3, h4_ptL, h23_ptL]
        ring
      -- Trace distances of `mk1, mk2, mk3, mk4` between `Ω'i` and `γ_i`
      have htd1 : traceNorm (mk1 Ω'i - mk1 γ_i) / 2 ≤ 3 * Real.sqrt x := by
        have hsub : mk1 Ω'i - mk1 γ_i = (Ω'i - γ_i).submatrix e1 e1 := rfl
        rw [hsub, ts_traceNorm_submatrix e1 (hΩ'i_st.1.isHermitian.sub hγi_st.1.isHermitian)]
        exact htd_leaf
      have htd2 : traceNorm (mk2 Ω'i - mk2 γ_i) / 2 ≤ 3 * Real.sqrt z := htd_far
      have htd3 : traceNorm (mk3 Ω'i - mk3 γ_i) / 2 ≤ 3 * Real.sqrt x := by
        have hsub : mk3 Ω'i - mk3 γ_i = (partialTraceLeft Ω'i - partialTraceLeft γ_i).submatrix e3_to_B e3_to_B := rfl
        rw [hsub, ts_traceNorm_submatrix e3_to_B
          ((ts_ptL_state hΩ'i_st).1.isHermitian.sub (ts_ptL_state hγi_st).1.isHermitian)]
        have hdiff_B : partialTraceLeft Ω'i - partialTraceLeft γ_i =
            ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) •
              ((G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
               G.traceAVToB i (ξ.branchAV l)) := by
          rw [hγi_eq]
          ext b b'
          simp only [Ω'i, partialTraceLeft, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
          have h1 := congrArg (fun M => M b b') (hω'_ptL l)
          have h2 := congrArg (fun M => M b b') (hleafCompat.2.1 i l)
          simp only [partialTraceLeft] at h1 h2
          rw [Finset.sum_sub_distrib, h1, h2]
        rw [hdiff_B]
        have hsum := ts_traceNorm_sum_le Finset.univ ξ.prob (fun l _ => ξ.prob_nonneg l)
          (fun l => (G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
                    G.traceAVToB i (ξ.branchAV l))
          (fun l _ => by
            rw [← hω'_ptL l, ← hleafCompat.2.1 i l]
            exact (ts_ptL_state (hω'_st l)).1.isHermitian.sub
              (ts_ptL_state (hleafCompat.1 i l)).1.isHermitian)
        have hdiv : (∑ l : ξ.L, ξ.prob l *
            traceNorm ((G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
                       G.traceAVToB i (ξ.branchAV l))) / 2 =
            ∑ l : ξ.L, ξ.prob l *
              (traceNorm ((G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
                          G.traceAVToB i (ξ.branchAV l)) / 2) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
        linarith
      have htd4 : traceNorm (mk4 Ω'i - mk4 γ_i) / 2 ≤ 3 * Real.sqrt x := by
        have hsub : mk4 Ω'i - mk4 γ_i =
            (partialTraceLeft (mk1 Ω'i) - partialTraceLeft (mk1 γ_i)).submatrix e4_to_1 e4_to_1 := rfl
        rw [hsub, ts_traceNorm_submatrix e4_to_1
          ((ts_ptL_state (ts_submatrix_state e1 hΩ'i_st)).1.isHermitian.sub
           (ts_ptL_state (ts_submatrix_state e1 hγi_st)).1.isHermitian)]
        -- Bound by averaging per-branch `traceNorm (partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l)))`
        have hdiff_4 : partialTraceLeft (mk1 Ω'i) - partialTraceLeft (mk1 γ_i) =
            ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) •
              (partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l))) := by
          rw [hγi_eq]
          ext a b
          simp only [Ω'i, mk1, partialTraceLeft, submatrix_apply, Matrix.sub_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hdiff_4]
        have hsum := ts_traceNorm_sum_le Finset.univ ξ.prob (fun l _ => ξ.prob_nonneg l)
          (fun l => partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l)))
          (fun l _ => (ts_ptL_state (ts_submatrix_state e1 (hω'_st l))).1.isHermitian.sub
            (ts_ptL_state (ts_submatrix_state e1 (hleafCompat.1 i l))).1.isHermitian)
        -- Use traceNorm contraction under partialTraceLeft via sign unitary `I ⊗ S`!
        have hptL_contr : ∀ {E α : Type} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
            (X : Matrix (E × α) (E × α) ℂ), X.IsHermitian →
            traceNorm (partialTraceLeft X) ≤ traceNorm X := by
          intro E α _ _ _ _ X hX
          have hH : (partialTraceLeft X).IsHermitian := by
            ext a b; simp only [conjTranspose_apply, partialTraceLeft, star_sum]
            exact Finset.sum_congr rfl fun e _ => hX.apply (e, a) (e, b)
          obtain ⟨U, hU, hUpt⟩ := ts_spec_ex (partialTraceLeft X) hH
          have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
          let s : α → ℝ := fun k => if 0 ≤ hH.eigenvalues k then 1 else -1
          let S : Matrix α α ℂ := U * diagonal (fun k => ((s k : ℝ) : ℂ)) * Uᴴ
          have hS_unit : Sᴴ * S = 1 := by
            have hSh : Sᴴ = S := by
              simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
                Matrix.mul_assoc]
              congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
            rw [hSh]; simp only [S, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
              diagonal_mul_diagonal]
            have hd : diagonal (fun k => ((s k : ℝ) : ℂ) * ((s k : ℝ) : ℂ)) = 1 := by
              ext a b; by_cases hab : a = b
              · subst hab; simp only [diagonal_apply_eq, one_apply_eq, s]; split_ifs <;> norm_num
              · simp [hab]
            rw [hd, Matrix.one_mul, hU]
          have htr1 : traceNorm (partialTraceLeft X) = (S * partialTraceLeft X).trace.re := by
            rw [ts_traceNorm_eq_sum_abs hH]
            have hmul : S * partialTraceLeft X =
                U * diagonal (fun k => ((s k * hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
              conv_lhs => rw [hUpt]
              simp only [S, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
                diagonal_mul_diagonal]
              congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
            rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal,
              Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Complex.ofReal_re, s]
            split_ifs with hk
            · rw [one_mul, abs_of_nonneg hk]
            · push_neg at hk; rw [neg_one_mul, abs_of_neg hk]
          have htr2 : (S * partialTraceLeft X).trace =
              (((1 : Matrix E E ℂ) ⊗ₖ S) * X).trace := by
            rw [ts_mg_trace_mul (Equiv.prodComm α E) S ((1 : Matrix E E ℂ) ⊗ₖ S) X]
            · rfl
            · intro a e b e'
              simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kronecker_apply, Matrix.one_apply]
              by_cases he : e = e' <;> simp [he]
          have hIS_unit : ((1 : Matrix E E ℂ) ⊗ₖ S)ᴴ * ((1 : Matrix E E ℂ) ⊗ₖ S) = 1 := by
            rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
              hS_unit, one_kronecker_one]
          rw [htr1, htr2]
          exact (le_abs_self _).trans ((ts_abs_re_trace_mul_le hX).trans
            (mul_le_of_le_one_left (ts_traceNorm_nonneg X) (ts_opNorm_unitary_le_one _ hIS_unit)))
        have hper : ∀ l : ξ.L,
            traceNorm (partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l))) ≤
              traceNorm (ω' l - leafExt i l) := by
          intro l
          have hsub1 : partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l)) =
              partialTraceLeft ((ω' l - leafExt i l).submatrix e1 e1) := by
            ext a b; simp [partialTraceLeft, mk1, Finset.sum_sub_distrib]
          rw [hsub1]
          have hH := (hω'_st l).1.isHermitian.sub (hleafCompat.1 i l).1.isHermitian
          exact (hptL_contr _ (hH.submatrix e1)).trans_eq (ts_traceNorm_submatrix e1 hH)
        have hsum2 : ∑ l : ξ.L, ξ.prob l *
            traceNorm (partialTraceLeft (mk1 (ω' l)) - partialTraceLeft (mk1 (leafExt i l))) ≤
            ∑ l : ξ.L, ξ.prob l * traceNorm (ω' l - leafExt i l) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hper l) (ξ.prob_nonneg l)
        have hdiv : (∑ l : ξ.L, ξ.prob l * traceNorm (ω' l - leafExt i l)) / 2 =
            ∑ l : ξ.L, ξ.prob l * (traceNorm (ω' l - leafExt i l) / 2) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
        linarith
      -- Apply Winter's continuity to all 4 terms
      have hw1 := hExt.winter_continuity (mk1 Ω'i) (mk1 γ_i)
        (ts_submatrix_state e1 hΩ'i_st) (ts_submatrix_state e1 hγi_st)
      have hw2 := hExt.winter_continuity (mk2 Ω'i) (mk2 γ_i)
        (hfar_st Ω'i hΩ'i_st) (hfar_st γ_i hγi_st)
      have hw3 := hExt.winter_continuity (mk3 Ω'i) (mk3 γ_i)
        (ts_submatrix_state e3_to_B (ts_ptL_state hΩ'i_st))
        (ts_submatrix_state e3_to_B (ts_ptL_state hγi_st))
      have hw4 := hExt.winter_continuity (mk4 Ω'i) (mk4 γ_i)
        (ts_submatrix_state e4_to_1 (ts_ptL_state (ts_submatrix_state e1 hΩ'i_st)))
        (ts_submatrix_state e4_to_1 (ts_ptL_state (ts_submatrix_state e1 hγi_st)))
      have hbe1 := ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
        htd1 h3sqx_le_half
      have hbe2 := ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
        (htd2.trans h3sqz_le_3sqx) h3sqx_le_half
      have hbe3 := ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
        htd3 h3sqx_le_half
      have hbe4 := ts_winter_binEntropy_le (div_nonneg (ts_traceNorm_nonneg _) (by norm_num))
        htd4 h3sqx_le_half
      have hlogPQ_nn : 0 ≤ Real.log (Fintype.card (S.P i × S.Q i) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := S.P i × S.Q i))
      have h1_bd : |condEntropy (mk1 Ω'i) - condEntropy (mk1 γ_i)| ≤
          6 * C₁ * S.h ^ 2 * Real.sqrt x + 2 * Real.binEntropy (3 * Real.sqrt x) := by
        have hm := mul_le_mul htd1 hlogC hlogC_nn (by positivity)
        linarith
      have h2_bd : |condEntropy (mk2 Ω'i) - condEntropy (mk2 γ_i)| ≤
          6 * C₁ * S.n_sites * Real.sqrt z + 2 * Real.binEntropy (3 * Real.sqrt x) := by
        have hm := mul_le_mul htd2 hlogF hlogF_nn (by positivity)
        linarith
      have h3_bd : |condEntropy (mk3 Ω'i) - condEntropy (mk3 γ_i)| ≤
          6 * C₁ * S.h ^ 2 * Real.sqrt x + 2 * Real.binEntropy (3 * Real.sqrt x) := by
        have hm := mul_le_mul htd3 hlogPQ hlogPQ_nn (by positivity)
        linarith
      have h4_bd : |condEntropy (mk4 Ω'i) - condEntropy (mk4 γ_i)| ≤
          6 * C₁ * S.h ^ 2 * Real.sqrt x + 2 * Real.binEntropy (3 * Real.sqrt x) := by
        have hm := mul_le_mul htd4 hlogPQ hlogPQ_nn (by positivity)
        linarith
      rw [htele_leaf Ω'i hΩ'i_st, htele_leaf γ_i hγi_st]
      have hrearr :
          (condEntropy (mk1 Ω'i) + condEntropy (mk2 Ω'i) - condEntropy (mk3 Ω'i) + condEntropy (mk4 Ω'i)) -
          (condEntropy (mk1 γ_i) + condEntropy (mk2 γ_i) - condEntropy (mk3 γ_i) + condEntropy (mk4 γ_i)) =
          ((condEntropy (mk1 Ω'i) - condEntropy (mk1 γ_i)) +
           (condEntropy (mk2 Ω'i) - condEntropy (mk2 γ_i))) +
          ((-(condEntropy (mk3 Ω'i) - condEntropy (mk3 γ_i))) +
           (condEntropy (mk4 Ω'i) - condEntropy (mk4 γ_i))) := by ring
      rw [hrearr]
      have ha1 := abs_add_le
        ((condEntropy (mk1 Ω'i) - condEntropy (mk1 γ_i)) + (condEntropy (mk2 Ω'i) - condEntropy (mk2 γ_i)))
        ((-(condEntropy (mk3 Ω'i) - condEntropy (mk3 γ_i))) + (condEntropy (mk4 Ω'i) - condEntropy (mk4 γ_i)))
      have ha2 := abs_add_le (condEntropy (mk1 Ω'i) - condEntropy (mk1 γ_i))
        (condEntropy (mk2 Ω'i) - condEntropy (mk2 γ_i))
      have ha3 := abs_add_le (-(condEntropy (mk3 Ω'i) - condEntropy (mk3 γ_i)))
        (condEntropy (mk4 Ω'i) - condEntropy (mk4 γ_i))
      rw [abs_neg] at ha3
      linarith
    refine ⟨Ω'i, hΩ'i_st, hΩ'i_ptL, ?_⟩
    linarith
  -- Step 4: Choose `Ω' : ∀ i, ...` and apply `hStar`
  choose Ω' hΩ'_st hΩ'_ptL hΩ'_err using hleaf_err
  have hstar_ineq := hStar τAV Ω' hτAV_st hΩ'_st hΩ'_ptL
  -- Sum the per-leaf error bounds over `i : Fin G.p`
  have hsum_err :
      (∑ i : Fin G.p, d_err i) +
      (∑ i : Fin G.p, (condEntropy (G.traceAVXToLeaf i γ) - condEntropy (Ω' i))) +
      (∑ i : Fin G.p, ((Hleaf i * Ω' i).trace.re - (Hleaf i * G.traceAVXToLeaf i γ).trace.re)) ≤
      C' * ((1 + S.h ^ 2) * Real.sqrt x + (1 + S.n_sites) * Real.sqrt z +
        Real.binEntropy (C' * Real.sqrt x)) := by
    have hterm_le : ∀ i : Fin G.p,
        d_err i +
        (condEntropy (G.traceAVXToLeaf i γ) - condEntropy (Ω' i)) +
        ((Hleaf i * Ω' i).trace.re - (Hleaf i * G.traceAVXToLeaf i γ).trace.re) ≤
        (30 + 6 * J_loc) * C₁ * S.h ^ 2 * Real.sqrt x +
        (10 + 6 * J_loc) * C₁ * S.n_sites * Real.sqrt z +
        16 * Real.binEntropy (3 * Real.sqrt x) := by
      intro i
      have he1 : condEntropy (G.traceAVXToLeaf i γ) - condEntropy (Ω' i) ≤
          |condEntropy (Ω' i) - condEntropy (G.traceAVXToLeaf i γ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have he2 : (Hleaf i * Ω' i).trace.re - (Hleaf i * G.traceAVXToLeaf i γ).trace.re ≤
          |(Hleaf i * (Ω' i - G.traceAVXToLeaf i γ)).trace.re| := by
        rw [mul_sub, trace_sub, Complex.sub_re]; exact le_abs_self _
      linarith [hΩ'_err i]
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hp] at hsum1
    have hbe_mono : Real.binEntropy (3 * Real.sqrt x) ≤ Real.binEntropy (C' * Real.sqrt x) :=
      ts_binEntropy_le_of_le (by positivity) h3sqx_le hCsqx_le_half
    have hbe_nn : 0 ≤ Real.binEntropy (C' * Real.sqrt x) :=
      Real.binEntropy_nonneg (by positivity) (by linarith)
    have h1 : (p : ℝ) * ((30 + 6 * J_loc) * C₁ * S.h ^ 2 * Real.sqrt x) ≤
        C' * ((1 + S.h ^ 2) * Real.sqrt x) := by
      have hcoef : (p : ℝ) * (30 + 6 * J_loc) * C₁ ≤ C' := by
        have : 0 ≤ 16 * (p : ℝ) := by positivity
        dsimp only [C']; linarith
      have hhs : S.h ^ 2 * Real.sqrt x ≤ (1 + S.h ^ 2) * Real.sqrt x := by
        have := mul_le_mul_of_nonneg_right (show S.h ^ 2 ≤ 1 + S.h ^ 2 by linarith) hsqx_nn
        exact this
      have hm := mul_le_mul hcoef hhs (by positivity) hC'_pos.le
      linarith
    have h2 : (p : ℝ) * ((10 + 6 * J_loc) * C₁ * S.n_sites * Real.sqrt z) ≤
        C' * ((1 + S.n_sites) * Real.sqrt z) := by
      have hcoef : (p : ℝ) * (10 + 6 * J_loc) * C₁ ≤ C' := by
        have hp_nn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
        have hsub : (p : ℝ) * (10 + 6 * J_loc) * C₁ ≤ (p : ℝ) * (30 + 6 * J_loc) * C₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp_nn) hC₁.le
        have : 0 ≤ 16 * (p : ℝ) := by positivity
        dsimp only [C']; linarith
      have hn_nn : 0 ≤ S.n_sites := by linarith [S.hn]
      have hns : S.n_sites * Real.sqrt z ≤ (1 + S.n_sites) * Real.sqrt z :=
        mul_le_mul_of_nonneg_right (show S.n_sites ≤ 1 + S.n_sites by linarith) hsqz_nn
      have hm := mul_le_mul hcoef hns (by positivity) hC'_pos.le
      linarith
    have h3 : (p : ℝ) * (16 * Real.binEntropy (3 * Real.sqrt x)) ≤
        C' * Real.binEntropy (C' * Real.sqrt x) := by
      have hcoef : 16 * (p : ℝ) ≤ C' := by
        have : 0 ≤ (p : ℝ) * (30 + 6 * J_loc) * C₁ := by positivity
        dsimp only [C']; linarith
      have hm := mul_le_mul hcoef hbe_mono (Real.binEntropy_nonneg (by positivity) (by linarith)) hC'_pos.le
      linarith
    linarith
  -- Part 1: combine `hgibbs_id`, `hchain`, `htr_Jm`, `h98`, `h94_sum`, `hτ_V`, `hstar_ineq`, `hsum_err`
  have hpart1 : Real.log (gibbsPartition Jplus) ≥
      Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
      C' * ((1 + S.h ^ 2) * Real.sqrt x + (1 + S.n_sites) * Real.sqrt z +
        Real.binEntropy (C' * Real.sqrt x)) := by
    simp only [Finset.sum_sub_distrib] at hsum_err
    rw [hτ_V] at hstar_ineq
    linarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: exponential specialization
  intro c g hc hg hxe hex0 hze
  have hsqrt_exp : Real.sqrt (Real.exp (-(c * g))) = Real.exp (-(c * g / 2)) := by
    rw [← Real.exp_half]; congr 1; ring
  have hsqx_exp : Real.sqrt x ≤ Real.exp (-(c * g / 2)) := by
    rw [← hsqrt_exp]; exact Real.sqrt_le_sqrt hxe
  have hCexp_le_half : C' * Real.exp (-(c * g / 2)) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hex0) hC'_pos.le
    rw [hsqrt_exp] at h
    linarith [hCx₀]
  have hbe_exp : Real.binEntropy (C' * Real.sqrt x) ≤
      Real.binEntropy (C' * Real.exp (-(c * g / 2))) :=
    ts_binEntropy_le_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hsqx_exp hC'_pos.le) hCexp_le_half
  have hn_pos : 0 < S.n_sites := by linarith [S.hn]
  have hsqz_exp : Real.sqrt z ≤ (S.n_sites ^ 2)⁻¹ * Real.exp (-(c * g / 2)) := by
    have hpow : S.n_sites ^ (-4 : ℝ) = ((S.n_sites ^ 2)⁻¹) ^ 2 := by
      have h4 : (-4 : ℝ) = ((-4 : ℤ) : ℝ) := by norm_num
      rw [h4, Real.rpow_intCast, _root_.zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
      field_simp
    rw [hpow] at hze
    calc Real.sqrt z ≤ Real.sqrt (((S.n_sites ^ 2)⁻¹) ^ 2 * Real.exp (-(c * g))) :=
          Real.sqrt_le_sqrt hze
      _ = Real.sqrt (((S.n_sites ^ 2)⁻¹) ^ 2) * Real.sqrt (Real.exp (-(c * g))) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (S.n_sites ^ 2)⁻¹ * Real.exp (-(c * g / 2)) := by
          rw [Real.sqrt_sq (by positivity), hsqrt_exp]
  have hn_ratio : (1 + S.n_sites) * (S.n_sites ^ 2)⁻¹ ≤ 2 * S.n_sites⁻¹ := by
    have h1 : (S.n_sites ^ 2)⁻¹ ≤ S.n_sites⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hn_pos]
      have hsq : S.n_sites * 1 ≤ S.n_sites * S.n_sites :=
        mul_le_mul_of_nonneg_left S.hn hn_pos.le
      linarith [show S.n_sites ^ 2 = S.n_sites * S.n_sites by ring]
    have h2 : S.n_sites * (S.n_sites ^ 2)⁻¹ = S.n_sites⁻¹ := by field_simp
    have hexp : (1 + S.n_sites) * (S.n_sites ^ 2)⁻¹ = (S.n_sites ^ 2)⁻¹ + S.n_sites * (S.n_sites ^ 2)⁻¹ := by ring
    linarith
  have hz_term : (1 + S.n_sites) * Real.sqrt z ≤
      2 * S.n_sites⁻¹ * Real.exp (-(c * g / 2)) := by
    calc (1 + S.n_sites) * Real.sqrt z
        ≤ (1 + S.n_sites) * ((S.n_sites ^ 2)⁻¹ * Real.exp (-(c * g / 2))) :=
          mul_le_mul_of_nonneg_left hsqz_exp (by linarith)
      _ = ((1 + S.n_sites) * (S.n_sites ^ 2)⁻¹) * Real.exp (-(c * g / 2)) := by ring
      _ ≤ (2 * S.n_sites⁻¹) * Real.exp (-(c * g / 2)) :=
          mul_le_mul_of_nonneg_right hn_ratio (Real.exp_nonneg _)
  have hx_term : (1 + S.h ^ 2) * Real.sqrt x ≤ (1 + S.h ^ 2) * Real.exp (-(c * g / 2)) :=
    mul_le_mul_of_nonneg_left hsqx_exp (by positivity)
  have hsum_terms :
      (1 + S.h ^ 2) * Real.sqrt x + (1 + S.n_sites) * Real.sqrt z + Real.binEntropy (C' * Real.sqrt x) ≤
      (1 + S.h ^ 2) * Real.exp (-(c * g / 2)) + 2 * S.n_sites⁻¹ * Real.exp (-(c * g / 2)) +
        Real.binEntropy (C' * Real.exp (-(c * g / 2))) := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_terms hC'_pos.le
  linarith

end ThermalTriviality
