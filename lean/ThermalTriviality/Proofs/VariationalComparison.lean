-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Proofs.WitnessAndDuality
public import ThermalTriviality.Proofs.Theorem96

/-!
# Section 9.2–9.3: Variational Comparison (Theorem 9.6), Postselected Labels (Corollary 9.7), and Per-Pair Criterion (Proposition 9.8)

* **Theorem 9.6 (`thm:bar-variational`):** under Assumption 9.2 and the star MED estimate
  `[GoI, Prop 4.3]`, any labelled trial `Ω` satisfying `(P)` (with `b₀ = b^+(Ω)`) or `(P')`
  (with `b₀ = b(Ω)`) satisfies
  `log Z(J_+) - log Z(J_-) ≥ -δ₀ - δ_⋆ - D(Ω_{AVX} ‖ γ) - b₀ + I(A : V | L)_Ω`.
* **Corollary 9.7 (`cor:bar-herald`):** for a labelled extension `ξ` of `γ` with `b^+(ξ) ≤ ε₁`
  and a classical flag `S ∈ {0, 1}` with `q = Pr[S = 1] > 0` whose postselected state
  `Ω = ξ_{· | S = 1}` satisfies `(P)`,
  `log Z(J_+) - log Z(J_-) ≥ -δ₀ - δ_⋆ + log q - (ε₁ + p h₂(q)) / q`.
* **Proposition 9.8 (`prop:bar-pairs`):** for any hub classical extension `ξ_{LAV}` of `γ_{AV}`
  (no global extension to `X` required) and any optimizers `θ^l` of `P(H_A^+ | (α^l_{M_i})_i)`,
  the hub entropy bound (9.6) with error `∑_i d_i`, and the exact-product corollary (9.7) with
  `d_i = 0`, `τ_{B_i} = γ_{B_i}`, and `log Z(J_+) ≥ log Z(J_-) - δ₀ - δ_⋆ - b_*(ξ)`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-! ### Auxiliary lemmas for Corollary 9.7 and Proposition 9.8 -/

section VarCompAux

variable {n m K C D P T : Type*}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype K] [DecidableEq K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
  [Fintype T] [DecidableEq T]

private lemma vc_spec_ex (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this

private lemma vc_ent_of_charpoly (A : Matrix n n ℂ) (hA : A.IsHermitian) (d : m → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  have h1 : A.charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val :=
    hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly.roots =
      Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [h, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h3 := h1.symm.trans h2
  have h4 := congrArg (fun s : Multiset ℂ => (s.map (fun z : ℂ => Real.negMulLog z.re)).sum) h3
  rw [vonNeumannEntropy, dif_pos hA]
  simp only [Multiset.map_map] at h4
  exact h4

private lemma vc_ent_submatrix (e : m ≃ n) (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    vonNeumannEntropy (A.submatrix e e) = vonNeumannEntropy A := by
  have h : (A.submatrix e e).charpoly = A.charpoly := by
    have := Matrix.charpoly_reindex e.symm A
    simpa [Matrix.reindex_apply] using this
  rw [vc_ent_of_charpoly (A.submatrix e e) (hA.submatrix e) hA.eigenvalues
    (by rw [h]; exact hA.charpoly_eq), vonNeumannEntropy, dif_pos hA]

private lemma vc_ent_conj (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (d : n → ℝ)
    (h : A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  apply vc_ent_of_charpoly A hA
  rw [h, Matrix.charpoly_mul_comm, ← mul_assoc, hU', one_mul, Matrix.charpoly_diagonal]

private lemma vc_ent_block (M : K → Matrix C C ℂ) (hM : ∀ k, (M k).IsHermitian) :
    vonNeumannEntropy (blockDiagonal M) = ∑ k, vonNeumannEntropy (M k) := by
  choose U hU hUM using fun k => vc_spec_ex (M k) (hM k)
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian; rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  have h1 : blockDiagonal U * (blockDiagonal U)ᴴ = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]; simp only [hU]; exact blockDiagonal_one
  have h2 : blockDiagonal M = blockDiagonal U *
      diagonal (fun i : C × K => (((hM i.2).eigenvalues i.1 : ℝ) : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [blockDiagonal_conjTranspose,
      ← blockDiagonal_diagonal (fun k c => (((hM k).eigenvalues c : ℝ) : ℂ)),
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg _ (funext fun k => hUM k)
  rw [vc_ent_conj _ hH _ h1 _ h2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vonNeumannEntropy, dif_pos (hM k)]

private lemma vc_block_eq (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X = (blockDiagonal M).submatrix ((e.symm.trans (Equiv.prodComm K C)))
      ((e.symm.trans (Equiv.prodComm K C))) := by
  ext x y
  obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨k', c'⟩, rfl⟩ := e.surjective y
  rw [h]; simp [blockDiagonal_apply]

private lemma vc_ent_block' (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).IsHermitian)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    vonNeumannEntropy X = ∑ k, vonNeumannEntropy (M k) := by
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian; rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  rw [vc_block_eq e X M h, vc_ent_submatrix _ _ hH, vc_ent_block M hM]

private lemma vc_block_psd (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).PosSemidef)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.PosSemidef := by
  rw [vc_block_eq e X M h]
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
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [this]
  exact Matrix.posSemidef_sum _ fun k _ =>
    ((hM k).submatrix Prod.fst).conjTranspose_mul_mul_same _

private lemma vc_block_trace (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.trace = ∑ k, (M k).trace := by
  unfold Matrix.trace; rw [← e.sum_comp, Fintype.sum_prod_type]; simp [h]

private lemma vc_ent_diag (q : K → ℝ) (X : Matrix K K ℂ)
    (h : ∀ a b, X a b = if a = b then ((q a : ℝ) : ℂ) else 0) :
    vonNeumannEntropy X = ∑ k, Real.negMulLog (q k) := by
  have hX : X = diagonal (fun k => ((q k : ℝ) : ℂ)) := by ext a b; rw [h, diagonal_apply]
  have hH : X.IsHermitian := by
    rw [hX]; unfold Matrix.IsHermitian; rw [diagonal_conjTranspose]; congr 1; ext k; simp
  exact vc_ent_conj X hH 1 (by simp) q (by simp [hX])

private lemma vc_ent_zero : vonNeumannEntropy (0 : Matrix K K ℂ) = 0 := by
  rw [vc_ent_diag (fun _ => 0) (0 : Matrix K K ℂ) (by simp)]; simp

private lemma vc_submatrix_state (e : m ≃ n) {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    IsState (ρ.submatrix e e) := by
  refine ⟨hρ.1.submatrix e, ?_⟩
  rw [← hρ.2]; unfold Matrix.trace; rw [← e.sum_comp]; rfl

private lemma vc_ent_smul_gen (p : ℝ) {M : Matrix C C ℂ} (hM : M.IsHermitian) :
    vonNeumannEntropy (((p : ℝ) : ℂ) • M) =
      M.trace.re * Real.negMulLog p + p * vonNeumannEntropy M := by
  obtain ⟨U, hU, hUM⟩ := vc_spec_ex M hM
  have hH : (((p : ℝ) : ℂ) • M).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_smul, hM.eq]; simp
  have h2 : ((p : ℝ) : ℂ) • M =
      U * diagonal (fun i => ((p * hM.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hUM]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have htr : M.trace.re = ∑ i, hM.eigenvalues i := by
    have h := hM.trace_eq_sum_eigenvalues
    have h' := congrArg Complex.re h
    rw [Complex.re_sum] at h'
    simpa using h'
  rw [vc_ent_conj _ hH U hU _ h2, vonNeumannEntropy, dif_pos hM, htr]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma vc_kron_spec {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ U : Matrix (n × m) (n × m) ℂ, U * Uᴴ = 1 ∧
      A ⊗ₖ B = U * diagonal
        (fun i => ((hA.eigenvalues i.1 * hB.eigenvalues i.2 : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨U, hU, hUA⟩ := vc_spec_ex A hA
  obtain ⟨V, hV, hVB⟩ := vc_spec_ex B hB
  refine ⟨U ⊗ₖ V, ?_, ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  · conv_lhs => rw [hUA, hVB]
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      conjTranspose_kronecker]; simp

private lemma vc_kron_state {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsState A) (hB : IsState B) : IsState (A ⊗ₖ B) := by
  constructor
  · obtain ⟨U, -, h⟩ := vc_kron_spec hA.1.isHermitian hB.1.isHermitian
    rw [h]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr
      (mul_nonneg (hA.1.eigenvalues_nonneg i.1) (hB.1.eigenvalues_nonneg i.2))
  · rw [trace_kronecker, hA.2, hB.2, one_mul]

private lemma vc_ent_kron {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsState A) (hB : IsState B) :
    vonNeumannEntropy (A ⊗ₖ B) = vonNeumannEntropy A + vonNeumannEntropy B := by
  obtain ⟨U, hU, h⟩ := vc_kron_spec hA.1.isHermitian hB.1.isHermitian
  have htrA : ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
    have := congrArg Complex.re (hA.2.symm.trans hA.1.isHermitian.trace_eq_sum_eigenvalues)
    rw [Complex.re_sum] at this; simpa using this.symm
  have htrB : ∑ i, hB.1.isHermitian.eigenvalues i = 1 := by
    have := congrArg Complex.re (hB.2.symm.trans hB.1.isHermitian.trace_eq_sum_eigenvalues)
    rw [Complex.re_sum] at this; simpa using this.symm
  rw [vc_ent_conj _ (vc_kron_state hA hB).1.isHermitian U hU _ h, Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [htrA, htrB, one_mul, one_mul]
  conv_rhs => rw [vonNeumannEntropy, dif_pos hA.1.isHermitian, vonNeumannEntropy,
    dif_pos hB.1.isHermitian]

private def vc_mg (e : P × D ≃ T) (ρ : Matrix T T ℂ) : Matrix P P ℂ :=
  fun a b => ∑ d, ρ (e (a, d)) (e (b, d))

private lemma vc_mg_psd (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : ρ.PosSemidef) :
    (vc_mg e ρ).PosSemidef := by
  have : vc_mg e ρ = ∑ d, ρ.submatrix (fun a => e (a, d)) (fun a => e (a, d)) := by
    ext a b; simp [vc_mg, Matrix.sum_apply]
  rw [this]; exact Matrix.posSemidef_sum _ fun d _ => h.submatrix _

private lemma vc_mg_trace (e : P × D ≃ T) (ρ : Matrix T T ℂ) : (vc_mg e ρ).trace = ρ.trace := by
  unfold Matrix.trace; rw [← e.sum_comp, Fintype.sum_prod_type]; rfl

private lemma vc_mg_state (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : IsState ρ) :
    IsState (vc_mg e ρ) := ⟨vc_mg_psd e h.1, by rw [vc_mg_trace, h.2]⟩

private lemma vc_mg_sum {I : Type*} (e : P × D ≃ T) (s : Finset I) (c : I → ℂ)
    (ρ : I → Matrix T T ℂ) :
    vc_mg e (∑ l ∈ s, c l • ρ l) = ∑ l ∈ s, c l • vc_mg e (ρ l) := by
  ext a b
  simp only [vc_mg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma vc_mg_trace_mul (e : P × D ≃ T) (O : Matrix P P ℂ) (E ρ : Matrix T T ℂ)
    (hE : ∀ a d b d', E (e (a, d)) (e (b, d')) = if d = d' then O a b else 0) :
    (E * ρ).trace = (O * vc_mg e ρ).trace := by
  unfold Matrix.trace; rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diag_apply, mul_apply, vc_mg, Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  have h : ∀ d, ∑ t, E (e (a, d)) t * ρ t (e (a, d))
      = ∑ b, O a b * ρ (e (b, d)) (e (a, d)) := by
    intro d; rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_; simp [hE]
  exact Finset.sum_congr rfl fun d _ => h d

private lemma vc_mix_state {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (σ : I → Matrix C C ℂ) (hσ : ∀ l, IsState (σ l)) :
    IsState (∑ l, ((p l : ℝ) : ℂ) • σ l) := by
  constructor
  · refine Matrix.posSemidef_sum _ fun l _ => (hσ l).1.smul ?_; exact_mod_cast hp l
  · simp only [Matrix.trace_sum, Matrix.trace_smul, (hσ _).2, smul_eq_mul, mul_one]; exact_mod_cast h1

private lemma vc_ptR_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceRight ρ) :=
  vc_mg_state (Equiv.refl _) h

private lemma vc_ptL_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceLeft ρ) :=
  vc_mg_state (Equiv.prodComm _ _) h

private lemma vc_ptR_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hB : B.trace = 1) :
    partialTraceRight (A ⊗ₖ B) = A := by
  ext a a'
  have : partialTraceRight (A ⊗ₖ B) a a' = ∑ j, A a a' * B j j := rfl
  rw [this, ← Finset.mul_sum]; have h : ∑ j, B j j = 1 := hB; rw [h, mul_one]

private lemma vc_ptL_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.trace = 1) :
    partialTraceLeft (A ⊗ₖ B) = B := by
  ext a a'
  have : partialTraceLeft (A ⊗ₖ B) a a' = ∑ j, A j j * B a a' := rfl
  rw [this, ← Finset.sum_mul]; have h : ∑ j, A j j = 1 := hA; rw [h, one_mul]

private lemma vc_trace_mix {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] (p : I → ℝ)
    (H : Matrix ι ι ℂ) (ρ : I → Matrix ι ι ℂ) :
    (H * ∑ l, ((p l : ℝ) : ℂ) • ρ l).trace.re = ∑ l, p l * (H * ρ l).trace.re := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma vc_ssa_mg (hSSA : StrongSubadditivityInput) {α β γ T : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype T] [DecidableEq T] (e : α × β × γ ≃ T) (ρ : Matrix T T ℂ) (hρ : IsState ρ) :
    0 ≤ vonNeumannEntropy (fun x y : α × β => ∑ c, ρ (e (x.1, x.2, c)) (e (y.1, y.2, c))) +
      vonNeumannEntropy (fun x y : β × γ => ∑ a, ρ (e (a, x)) (e (a, y))) -
      vonNeumannEntropy (fun x y : β => ∑ c, ∑ a, ρ (e (a, x, c)) (e (a, y, c))) -
      vonNeumannEntropy ρ := by
  have hs := vc_submatrix_state e hρ
  have h := hSSA.ssa (ρ.submatrix e e) hs
  unfold condMutualInfo at h
  rw [vc_ent_submatrix e ρ hρ.1.isHermitian] at h
  exact h

private lemma vc_mutualInfo_nonneg (hSSA : StrongSubadditivityInput)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    0 ≤ mutualInfo ρ := by
  let e : α × Unit × β ≃ α × β :=
    { toFun := fun x => (x.1, x.2.2)
      invFun := fun x => (x.1, (), x.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h := hSSA.ssa (ρ.submatrix e e) (vc_submatrix_state e hρ)
  unfold condMutualInfo at h; unfold mutualInfo
  have h1 : vonNeumannEntropy (ρ.submatrix e e) = vonNeumannEntropy ρ :=
    vc_ent_submatrix e ρ hρ.1.isHermitian
  have h2 : vonNeumannEntropy (partialTraceRight (assocMatrix (ρ.submatrix e e))) =
      vonNeumannEntropy (partialTraceRight ρ) := by
    let e1 : α × Unit ≃ α := Equiv.prodPUnit α
    have hsub : partialTraceRight (assocMatrix (ρ.submatrix e e)) =
        (partialTraceRight ρ).submatrix e1 e1 := by ext ⟨a, _⟩ ⟨a', _⟩; rfl
    rw [hsub, vc_ent_submatrix e1 _ (vc_ptR_state hρ).1.isHermitian]
  have h3 : vonNeumannEntropy (partialTraceLeft (ρ.submatrix e e)) =
      vonNeumannEntropy (partialTraceLeft ρ) := by
    let e2 : Unit × β ≃ β := Equiv.punitProd β
    have hsub : partialTraceLeft (ρ.submatrix e e) =
        (partialTraceLeft ρ).submatrix e2 e2 := by ext ⟨_, b⟩ ⟨_, b'⟩; rfl
    rw [hsub, vc_ent_submatrix e2 _ (vc_ptL_state hρ).1.isHermitian]
  have h4 : vonNeumannEntropy (partialTraceRight (partialTraceLeft (ρ.submatrix e e))) = 0 := by
    have htr1 : partialTraceRight (partialTraceLeft (ρ.submatrix e e)) = (1 : Matrix Unit Unit ℂ) := by
      ext ⟨⟩ ⟨⟩
      have htr : (ρ.submatrix e e).trace = 1 := (vc_submatrix_state e hρ).2
      simp only [partialTraceRight, partialTraceLeft, one_apply_eq]
      rw [← htr]; unfold Matrix.trace
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.diag_apply]
      exact Finset.sum_comm
    rw [htr1, vc_ent_conj 1 Matrix.isHermitian_one 1 (by simp) (fun _ => 1) (by simp)]; simp
  rw [h1, h2, h3, h4] at h; linarith

/-- Classical-quantum conditional entropy nonnegativity `S(K W) ≥ S(W)` (via SSA on a classical
copy `(K, W, K')` with `K = K'`). -/
private lemma vc_cq_cond_ent_nonneg (hSSA : StrongSubadditivityInput)
    {K W : Type} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    (M : K → Matrix W W ℂ) (hM : ∀ k, (M k).PosSemidef)
    (htr : ∑ k, (M k).trace = 1) :
    vonNeumannEntropy (∑ k, M k) ≤ ∑ k, vonNeumannEntropy (M k) := by
  let η : Matrix (K × W × K) (K × W × K) ℂ :=
    fun x y => if x.1 = x.2.2 ∧ y.1 = y.2.2 ∧ x.1 = y.1 then M x.1 x.2.1 y.2.1 else 0
  let e_copy : (K × K) × W ≃ K × W × K :=
    { toFun := fun ⟨⟨k₁, k₂⟩, w⟩ => (k₁, w, k₂)
      invFun := fun ⟨k₁, w, k₂⟩ => ((k₁, k₂), w)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hη_blk : ∀ (kk : K × K) (w : W) (kk' : K × K) (w' : W),
      η (e_copy (kk, w)) (e_copy (kk', w')) =
        if kk = kk' then (if kk.1 = kk.2 then M kk.1 else 0) w w' else 0 := by
    rintro ⟨k₁, k₂⟩ w ⟨k₁', k₂'⟩ w'
    simp only [η, e_copy, Equiv.coe_fn_mk, Prod.mk.injEq]
    by_cases h1 : k₁ = k₂ <;> by_cases h2 : k₁' = k₂' <;>
      by_cases h3 : k₁ = k₁' <;> by_cases h4 : k₂ = k₂' <;> simp_all
  have hη_st : IsState η := by
    refine ⟨vc_block_psd e_copy η (fun kk => if kk.1 = kk.2 then M kk.1 else 0)
      (fun kk => by split_ifs; exact hM kk.1; exact Matrix.PosSemidef.zero) hη_blk, ?_⟩
    rw [vc_block_trace e_copy η _ hη_blk, Fintype.sum_prod_type]
    have hdiag : ∀ k₁ : K, (∑ k₂ : K, (if k₁ = k₂ then M k₁ else 0).trace) = (M k₁).trace := by
      intro k₁; rw [Finset.sum_eq_single k₁]
      · simp
      · intro k₂ _ hk₂; simp [Ne.symm hk₂]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [hdiag]; exact htr
  have hssa := hSSA.ssa η hη_st
  unfold condMutualInfo at hssa
  have hE_η : vonNeumannEntropy η = ∑ k, vonNeumannEntropy (M k) := by
    rw [vc_ent_block' e_copy η (fun kk => if kk.1 = kk.2 then M kk.1 else 0)
      (fun kk => by split_ifs; exact (hM kk.1).isHermitian; exact Matrix.isHermitian_zero) hη_blk,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hk₂; simp [Ne.symm hk₂, vc_ent_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hE_KW : vonNeumannEntropy (partialTraceRight (assocMatrix η)) = ∑ k, vonNeumannEntropy (M k) := by
    apply vc_ent_block' (Equiv.refl _) _ M (fun k => (hM k).isHermitian)
    intro k w k' w'
    simp only [partialTraceRight, assocMatrix, Equiv.refl_apply, η]
    by_cases hk : k = k'
    · subst hk; simp only [ite_true]
      rw [Finset.sum_eq_single k]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hk, ite_false]
      exact Finset.sum_eq_zero fun c _ => by simp [hk]
  have hE_WK : vonNeumannEntropy (partialTraceLeft η) = ∑ k, vonNeumannEntropy (M k) := by
    apply vc_ent_block' (Equiv.prodComm K W) _ M (fun k => (hM k).isHermitian)
    intro k w k' w'
    simp only [partialTraceLeft, Equiv.prodComm_apply, Prod.swap_prod_mk, η]
    by_cases hk : k = k'
    · subst hk; simp only [ite_true]
      rw [Finset.sum_eq_single k]
      · simp
      · intro c _ hc; simp [hc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hk, ite_false]
      exact Finset.sum_eq_zero fun c _ => by
        by_cases h1 : c = k
        · subst h1; simp [hk]
        · simp [h1]
  have hE_W : partialTraceRight (partialTraceLeft η) = ∑ k, M k := by
    ext w w'
    simp only [partialTraceRight, partialTraceLeft, η, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro c _ hc; simp [hc]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hE_η, hE_KW, hE_WK, hE_W] at hssa
  linarith

/-! ### Classical-quantum `phi`, `chi_sum`, and `step_mono` -/

private noncomputable def vc_phi {C : Type*} [Fintype C] [DecidableEq C] (M : Matrix C C ℂ) : ℝ :=
  vonNeumannEntropy M - Real.negMulLog M.trace.re

private lemma vc_phi_zero {C : Type*} [Fintype C] [DecidableEq C] :
    vc_phi (0 : Matrix C C ℂ) = 0 := by simp [vc_phi, vc_ent_zero]

private lemma vc_phi_smul {C : Type*} [Fintype C] [DecidableEq C]
    (q : ℝ) {M : Matrix C C ℂ} (hM : M.IsHermitian) :
    vc_phi (((q : ℝ) : ℂ) • M) = q * vc_phi M := by
  unfold vc_phi
  rw [vc_ent_smul_gen q hM, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Real.negMulLog_mul]
  ring

private def vc_ww {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)] [∀ j, DecidableEq (Label j)]
    {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (s : Finset (∀ j, Label j)) : Matrix C C ℂ :=
  ∑ l ∈ s, ((prob l : ℝ) : ℂ) • σ l

private lemma vc_ww_psd {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (hp : ∀ l, 0 ≤ prob l) (hσ : ∀ l, IsState (σ l)) (s : Finset (∀ j, Label j)) :
    (vc_ww prob σ s).PosSemidef :=
  Matrix.posSemidef_sum _ fun l _ => (hσ l).1.smul (Complex.zero_le_real.mpr (hp l))

private lemma vc_ww_trace {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (hσ : ∀ l, IsState (σ l)) (s : Finset (∀ j, Label j)) :
    (vc_ww prob σ s).trace = ((∑ l ∈ s, prob l : ℝ) : ℂ) := by
  simp [vc_ww, Matrix.trace_sum, Matrix.trace_smul, (hσ _).2]

private def vc_f1 {n : ℕ} {Label : Fin n → Type} (i : Fin n) (l : ∀ j, Label j) :
    Label i × (∀ j : {j : Fin n // j < i}, Label j.1) := (l i, fun j => l j.1)

private def vc_f0 {n : ℕ} {Label : Fin n → Type} (i : Fin n) (l : ∀ j, Label j) :
    (∀ j : {j : Fin n // j < i}, Label j.1) := fun j => l j.1

private def vc_W1 {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)] [∀ j, DecidableEq (Label j)]
    {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (i : Fin n) (k : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) : Matrix C C ℂ :=
  vc_ww prob σ (Finset.univ.filter (fun l => vc_f1 i l = k))

private def vc_W0 {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)] [∀ j, DecidableEq (Label j)]
    {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1) : Matrix C C ℂ :=
  vc_ww prob σ (Finset.univ.filter (fun l => vc_f0 i l = u))

private lemma vc_step_apply {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ) (i : Fin n)
    (a : Label i) (u : ∀ j : {j : Fin n // j < i}, Label j.1) (c : C)
    (a' : Label i) (u' : ∀ j : {j : Fin n // j < i}, Label j.1) (c' : C) :
    cqPrefixStep i prob σ (a, u, c) (a', u', c') =
      if (a, u) = (a', u') then vc_W1 prob σ i (a, u) c c' else 0 := by
  unfold cqPrefixStep vc_W1 vc_ww
  simp only [Prod.mk.injEq]
  split_ifs with h
  · rw [Matrix.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [vc_f1, Prod.mk.injEq, funext_iff, Matrix.smul_apply, smul_eq_mul]
  · rfl

private lemma vc_W0_eq {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1) :
    vc_W0 prob σ i u = ∑ a, vc_W1 prob σ i (a, u) := by
  unfold vc_W0 vc_W1 vc_ww
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : ∀ a, (vc_f1 i l = (a, u)) ↔ (a = l i ∧ vc_f0 i l = u) := by
    intro a; simp only [vc_f1, vc_f0, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  simp only [h, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma vc_step_left {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1) (c : C)
    (u' : ∀ j : {j : Fin n // j < i}, Label j.1) (c' : C) :
    ∑ a, cqPrefixStep i prob σ (a, u, c) (a, u', c') =
      if u = u' then vc_W0 prob σ i u c c' else 0 := by
  simp only [vc_step_apply, Prod.mk.injEq, true_and]
  split_ifs with h
  · rw [vc_W0_eq, Matrix.sum_apply]
  · simp

private lemma vc_step_form {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (hp : ∀ l, 0 ≤ prob l) (hσ : ∀ l, IsState (σ l)) (i : Fin n) :
    cqStepMI i prob σ = ∑ u, vc_phi (vc_W0 prob σ i u) - ∑ k, vc_phi (vc_W1 prob σ i k) := by
  have hr : ∀ s, (vc_ww prob σ s).trace = (((vc_ww prob σ s).trace.re : ℝ) : ℂ) := by
    intro s; rw [vc_ww_trace prob σ hσ]; simp
  have t1 : vonNeumannEntropy (cqPrefixStep i prob σ) = ∑ k, vonNeumannEntropy (vc_W1 prob σ i k) := by
    apply vc_ent_block' (Equiv.prodAssoc _ _ _) _ (vc_W1 prob σ i)
      (fun k => (vc_ww_psd prob σ hp hσ _).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'; exact vc_step_apply prob σ i a u c a' u' c'
  have t2 : vonNeumannEntropy (partialTraceRight (assocMatrix (cqPrefixStep i prob σ))) =
      ∑ k, Real.negMulLog (vc_W1 prob σ i k).trace.re := by
    apply vc_ent_diag; rintro ⟨a, u⟩ ⟨a', u'⟩
    have : partialTraceRight (assocMatrix (cqPrefixStep i prob σ)) (a, u) (a', u') =
        ∑ c, cqPrefixStep i prob σ (a, u, c) (a', u', c) := rfl
    rw [this]; simp only [vc_step_apply]; split_ifs with h; exact hr _; simp
  have t3 : vonNeumannEntropy (partialTraceLeft (cqPrefixStep i prob σ)) =
      ∑ u, vonNeumannEntropy (vc_W0 prob σ i u) := by
    apply vc_ent_block' (Equiv.refl _) _ (vc_W0 prob σ i)
      (fun k => (vc_ww_psd prob σ hp hσ _).isHermitian)
    intro u c u' c'; exact vc_step_left prob σ i u c u' c'
  have t4 : vonNeumannEntropy (partialTraceRight (partialTraceLeft (cqPrefixStep i prob σ))) =
      ∑ u, Real.negMulLog (vc_W0 prob σ i u).trace.re := by
    apply vc_ent_diag; intro u u'
    have : partialTraceRight (partialTraceLeft (cqPrefixStep i prob σ)) u u' =
        ∑ c, ∑ a, cqPrefixStep i prob σ (a, u, c) (a, u', c) := rfl
    rw [this]; simp only [vc_step_left]; split_ifs with h; exact hr _; simp
  unfold cqStepMI condMutualInfo
  rw [t1, t2, t3, t4]
  simp only [vc_phi, Finset.sum_sub_distrib]; ring

private lemma vc_sum_fib {L K : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    (f : L → K) (ψ : Finset L → ℝ) (h0 : ψ ∅ = 0) :
    ∑ k, ψ (Finset.univ.filter (fun l => f l = k)) =
      ∑ s ∈ Finset.univ.image (fun l => Finset.univ.filter (fun l' => f l' = f l)), ψ s := by
  have h1 : Finset.univ.image (fun l => Finset.univ.filter (fun l' => f l' = f l)) =
      (Finset.univ.image f).image (fun k => Finset.univ.filter (fun l' => f l' = k)) := by
    rw [Finset.image_image]; rfl
  rw [h1, Finset.sum_image]
  · symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk
    have : Finset.univ.filter (fun l => f l = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro l _ hl
      exact hk (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)
    rw [this, h0]
  · intro a ha b _ hab
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    have h2 : l ∈ Finset.univ.filter (fun l' => f l' = f l) := by simp
    have hab' : Finset.univ.filter (fun l' => f l' = f l) =
        Finset.univ.filter (fun l' => f l' = b) := hab
    rw [hab'] at h2; simpa using h2

private lemma vc_chi_sum {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C : Type} [Fintype C] [DecidableEq C]
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (hp : ∀ l, 0 ≤ prob l) (h1 : ∑ l, prob l = 1) (hσ : ∀ l, IsState (σ l)) :
    ∑ i, cqStepMI i prob σ =
      vonNeumannEntropy (∑ l, ((prob l : ℝ) : ℂ) • σ l) -
        ∑ l, prob l * vonNeumannEntropy (σ l) := by
  let fib (k : ℕ) (l : ∀ j, Label j) : Finset (∀ j, Label j) :=
    Finset.univ.filter (fun l' => ∀ j : Fin n, j.val < k → l' j = l j)
  let FF (k : ℕ) : ℝ := ∑ s ∈ Finset.univ.image (fib k), vc_phi (vc_ww prob σ s)
  have hstep : ∀ i : Fin n, cqStepMI i prob σ = FF i.val - FF (i.val + 1) := by
    intro i; rw [vc_step_form prob σ hp hσ]
    have h0 : vc_phi (vc_ww prob σ ∅) = 0 := by simp [vc_ww, vc_phi_zero]
    congr 1
    · have := vc_sum_fib (vc_f0 (Label := Label) i) (fun s => vc_phi (vc_ww prob σ s)) h0
      unfold vc_W0; dsimp only [FF]; rw [this]
      refine Finset.sum_congr ?_ fun _ _ => rfl; congr 1; funext l; ext l'
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, vc_f0, funext_iff, Subtype.forall]
      exact Iff.rfl
    · have := vc_sum_fib (vc_f1 (Label := Label) i) (fun s => vc_phi (vc_ww prob σ s)) h0
      unfold vc_W1; dsimp only [FF]; rw [this]
      refine Finset.sum_congr ?_ fun _ _ => rfl; congr 1; funext l; ext l'
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, vc_f1, funext_iff, Subtype.forall,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1', h2'⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h2' j h
        · have : j = i := Fin.ext h; subst this; exact h1'
      · intro h; exact ⟨h i (Nat.lt_succ_self _), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩
  have e1 : ∑ i : Fin n, cqStepMI i prob σ = FF 0 - FF n := by
    simp only [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k => FF k - FF (k + 1)) n, Finset.sum_range_sub']
  have hne : Nonempty (∀ j, Label j) := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  have e2 : FF 0 = vonNeumannEntropy (∑ l, ((prob l : ℝ) : ℂ) • σ l) := by
    have : Finset.univ.image (fib 0) = {Finset.univ} := by
      ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hf : ∀ l : (∀ j, Label j), fib 0 l = Finset.univ := fun l => by simp [fib]
      exact ⟨fun ⟨l, hl⟩ => hl ▸ hf l, fun h => ⟨hne.some, by rw [h, hf]⟩⟩
    dsimp only [FF]; rw [this, Finset.sum_singleton]; unfold vc_phi
    rw [vc_ww_trace prob σ hσ, h1]; simp [vc_ww]
  have e3 : FF n = ∑ l, prob l * vonNeumannEntropy (σ l) := by
    have hf : ∀ l : (∀ j, Label j), fib n l = {l} := fun l => by
      ext l'; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => h j j.2, fun h j _ => by rw [h]⟩
    dsimp only [FF]; rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hf]; unfold vc_phi; rw [vc_ww_trace prob σ hσ]; simp only [vc_ww, Finset.sum_singleton]
      rw [vc_ent_smul_gen _ (hσ l).1.isHermitian, (hσ l).2, Complex.one_re, one_mul, Complex.ofReal_re]
      ring
    · intro a _ b _ hab; have hab' : fib n a = fib n b := hab
      rw [hf, hf] at hab'; exact Finset.singleton_injective hab'
  rw [e1, e2, e3]

private lemma vc_step_mono {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)]
    [∀ j, DecidableEq (Label j)] {C C' D : Type} [Fintype C] [DecidableEq C]
    [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]
    (hSSA : StrongSubadditivityInput) (e : C' × D ≃ C)
    (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (hp : ∀ l, 0 ≤ prob l) (h1 : ∑ l, prob l = 1) (hσ : ∀ l, IsState (σ l)) (i : Fin n) :
    cqStepMI i prob (fun l => vc_mg e (σ l)) ≤ cqStepMI i prob σ := by
  rw [vc_step_form prob σ hp hσ, vc_step_form prob _ hp (fun l => vc_mg_state e (hσ l))]
  have hst : IsState (cqPrefixStep i prob σ) := by
    have hb : ∀ (k : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) (c : C)
        (k' : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) (c' : C),
        cqPrefixStep i prob σ (Equiv.prodAssoc _ _ _ (k, c)) (Equiv.prodAssoc _ _ _ (k', c'))
          = if k = k' then vc_W1 prob σ i k c c' else 0 := by
      rintro ⟨a, u⟩ c ⟨a', u'⟩ c'; exact vc_step_apply prob σ i a u c a' u' c'
    refine ⟨vc_block_psd (Equiv.prodAssoc _ _ _) _ (vc_W1 prob σ i)
      (fun k => vc_ww_psd prob σ hp hσ _) hb, ?_⟩
    rw [vc_block_trace (Equiv.prodAssoc _ _ _) _ (vc_W1 prob σ i) hb]
    unfold vc_W1; simp only [vc_ww_trace prob σ hσ]
    rw [← Complex.ofReal_sum, Finset.sum_fiberwise, h1, Complex.ofReal_one]
  let U := ∀ j : {j : Fin n // j < i}, Label j.1
  let eB : (U × C') × D ≃ U × C := (Equiv.prodAssoc U C' D).trans (Equiv.prodCongr (Equiv.refl U) e)
  let eT : Label i × (U × C') × D ≃ Label i × U × C := Equiv.prodCongr (Equiv.refl _) eB
  have hs := vc_ssa_mg hSSA eT (cqPrefixStep i prob σ) hst
  have t1 : vonNeumannEntropy (cqPrefixStep i prob σ) = ∑ k, vonNeumannEntropy (vc_W1 prob σ i k) := by
    apply vc_ent_block' (Equiv.prodAssoc _ _ _) _ (vc_W1 prob σ i)
      (fun k => (vc_ww_psd prob σ hp hσ _).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'; exact vc_step_apply prob σ i a u c a' u' c'
  have t2 : vonNeumannEntropy (fun x y : Label i × (U × C') =>
      ∑ d, cqPrefixStep i prob σ (eT (x.1, x.2, d)) (eT (y.1, y.2, d)))
      = ∑ k, vonNeumannEntropy (vc_mg e (vc_W1 prob σ i k)) := by
    apply vc_ent_block' (Equiv.prodAssoc _ _ _) _ (fun k => vc_mg e (vc_W1 prob σ i k))
      (fun k => (vc_mg_psd e (vc_ww_psd prob σ hp hσ _)).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'
    change ∑ d, cqPrefixStep i prob σ (a, u, e (c, d)) (a', u', e (c', d)) = _
    simp only [vc_step_apply]; split_ifs with h; rfl; simp
  have t3 : vonNeumannEntropy (fun x y : (U × C') × D =>
      ∑ a, cqPrefixStep i prob σ (eT (a, x)) (eT (a, y)))
      = ∑ u, vonNeumannEntropy (vc_W0 prob σ i u) := by
    apply vc_ent_block' eB.symm _ (vc_W0 prob σ i)
      (fun k => (vc_ww_psd prob σ hp hσ _).isHermitian)
    intro u c u' c'
    have hx : ∀ a z, eT (a, eB.symm z) = (a, z) := fun a z => by
      change (a, eB (eB.symm z)) = (a, z); rw [Equiv.apply_symm_apply]
    simp only [hx]; exact vc_step_left prob σ i u c u' c'
  have t4 : vonNeumannEntropy (fun x y : U × C' =>
      ∑ d, ∑ a, cqPrefixStep i prob σ (eT (a, x, d)) (eT (a, y, d)))
      = ∑ u, vonNeumannEntropy (vc_mg e (vc_W0 prob σ i u)) := by
    apply vc_ent_block' (Equiv.refl _) _ (fun u => vc_mg e (vc_W0 prob σ i u))
      (fun k => (vc_mg_psd e (vc_ww_psd prob σ hp hσ _)).isHermitian)
    intro u c u' c'
    change ∑ d, ∑ a, cqPrefixStep i prob σ (a, u, e (c, d)) (a, u', e (c', d)) = _
    simp only [vc_step_left]; split_ifs with h; rfl; simp
  rw [t1, t2, t3, t4] at hs
  have hww_mg : ∀ s, vc_ww prob (fun l => vc_mg e (σ l)) s = vc_mg e (vc_ww prob σ s) := fun s => by
    unfold vc_ww; rw [vc_mg_sum]
  have q0 : ∀ u, vc_phi (vc_W0 prob (fun l => vc_mg e (σ l)) i u) =
      vonNeumannEntropy (vc_mg e (vc_W0 prob σ i u)) - Real.negMulLog (vc_W0 prob σ i u).trace.re := by
    intro u; unfold vc_W0; rw [hww_mg, vc_phi, vc_mg_trace]
  have q1 : ∀ k, vc_phi (vc_W1 prob (fun l => vc_mg e (σ l)) i k) =
      vonNeumannEntropy (vc_mg e (vc_W1 prob σ i k)) - Real.negMulLog (vc_W1 prob σ i k).trace.re := by
    intro k; unfold vc_W1; rw [hww_mg, vc_phi, vc_mg_trace]
  simp only [q0, q1]
  simp only [vc_phi, Finset.sum_sub_distrib]
  linarith

/-! ### Geometry helpers (shared between Corollary 9.7 and Proposition 9.8) -/

private def vc_gl {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) : ∀ j, β j :=
  fun j => if h : j = i then h ▸ m else o ⟨j, h⟩

private lemma vc_gl_self {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    vc_gl i m o i = m := by simp [vc_gl]

private lemma vc_gl_ne {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) {j : J} (h : j ≠ i) :
    vc_gl i m o j = o ⟨j, h⟩ := by simp [vc_gl, h]

private lemma vc_gl_res {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    (fun j : {j : J // j ≠ i} => vc_gl i m o j.1) = o :=
  funext fun j => vc_gl_ne i m o j.2

private lemma vc_gl_eta {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (f : ∀ j, β j) : vc_gl i (f i) (fun j => f j.1) = f := by
  funext j; by_cases h : j = i; subst h; rw [vc_gl_self]; rw [vc_gl_ne i _ _ h]

private lemma vc_gl_ne_iff {J : Type} [DecidableEq J] {β : J → Type}
    (i : J) (m m' : β i) (o o' : ∀ j : {j : J // j ≠ i}, β j.1) :
    (∀ j, j ≠ i → vc_gl i m o j = vc_gl i m' o' j) ↔ o = o' := by
  constructor
  · intro h; funext j; have := h j.1 j.2
    rwa [vc_gl_ne i m o j.2, vc_gl_ne i m' o' j.2] at this
  · rintro rfl j hj; rw [vc_gl_ne i m o hj, vc_gl_ne i m' o hj]

private def vc_eR {J : Type} [DecidableEq J] {β : J → Type} (H : Type) (i : J) :
    β i × (H × (∀ j : {j : J // j ≠ i}, β j.1)) ≃ H × (∀ j, β j) where
  toFun x := (x.2.1, vc_gl i x.1 x.2.2)
  invFun z := (z.2 i, (z.1, fun j => z.2 j.1))
  left_inv := by rintro ⟨m, h, o⟩; exact Prod.ext (vc_gl_self i m o) (Prod.ext rfl (vc_gl_res i m o))
  right_inv := by rintro ⟨h, f⟩; exact Prod.ext rfl (vc_gl_eta i f)

private def vc_spl {J : Type} [DecidableEq J] {β : J → Type} (i : J) :
    β i × (∀ j : {j : J // j ≠ i}, β j.1) ≃ (∀ j, β j) where
  toFun x := vc_gl i x.1 x.2
  invFun z := (z i, fun j => z j.1)
  left_inv := by rintro ⟨m, o⟩; exact Prod.ext (vc_gl_self i m o) (vc_gl_res i m o)
  right_inv := fun f => vc_gl_eta i f

private lemma vc_sum_gl {J : Type} [Fintype J] [DecidableEq J] {β : J → Type}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] (i : J) (F : (∀ j, β j) → ℂ) :
    ∑ x, F x = ∑ t, ∑ o, F (vc_gl i t o) := by
  rw [← (vc_spl (β := β) i).sum_comp, Fintype.sum_prod_type]; rfl

private abbrev vc_OM (G : VariationalGeometry) (i : Fin G.p) : Type :=
  G.A_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.M j.1)
private abbrev vc_ON (G : VariationalGeometry) (i : Fin G.p) : Type :=
  G.V_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.N j.1)

private def vc_eBB (G : VariationalGeometry) (i : Fin G.p) :
    G.B i × (vc_OM G i × vc_ON G i) ≃ G.A × G.V :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (vc_eR (β := G.M) G.A_rest i) (vc_eR (β := G.N) G.V_rest i))

private lemma vc_traceAVToB_eq (G : VariationalGeometry) (i : Fin G.p)
    (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    G.traceAVToB i ρ = vc_mg (vc_eBB G i) ρ := by
  ext x y; rw [vc_mg, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]; rfl

private lemma vc_traceAVToB_kron (G : VariationalGeometry) (i : Fin G.p)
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

private lemma vc_full_herm (G : VariationalGeometry)
    (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hA : HA.IsHermitian) (hV : HV.IsHermitian) (hl : ∀ i, (Hleaf i).IsHermitian) :
    (G.fullHamiltonian HA HV Hleaf).IsHermitian := by
  have h1 : (G.embedA HA).IsHermitian := by
    unfold VariationalGeometry.embedA Matrix.IsHermitian
    rw [conjTranspose_kronecker, hA.eq, conjTranspose_one]
  have h2 : (G.embedV HV).IsHermitian := by
    unfold VariationalGeometry.embedV Matrix.IsHermitian
    rw [conjTranspose_kronecker, conjTranspose_kronecker, hV.eq, conjTranspose_one, conjTranspose_one]
  have h3 : ∀ i, (G.embedLeaf i (Hleaf i)).IsHermitian := by
    intro i; ext x y; rw [conjTranspose_apply]; unfold VariationalGeometry.embedLeaf
    by_cases hc : x.1.1 = y.1.1 ∧ (∀ j, j ≠ i → x.1.2 j = y.1.2 j) ∧
        x.2.1.1 = y.2.1.1 ∧ (∀ j, j ≠ i → x.2.1.2 j = y.2.1.2 j) ∧
        (∀ j, j ≠ i → x.2.2 j = y.2.2 j)
    · have hcs : y.1.1 = x.1.1 ∧ (∀ j, j ≠ i → y.1.2 j = x.1.2 j) ∧
          y.2.1.1 = x.2.1.1 ∧ (∀ j, j ≠ i → y.2.1.2 j = x.2.1.2 j) ∧
          (∀ j, j ≠ i → y.2.2 j = x.2.2 j) :=
        ⟨hc.1.symm, fun j hj => (hc.2.1 j hj).symm, hc.2.2.1.symm,
         fun j hj => (hc.2.2.2.1 j hj).symm, fun j hj => (hc.2.2.2.2 j hj).symm⟩
      rw [if_pos hcs, if_pos hc]; exact (hl i).apply _ _
    · have hcs : ¬ (y.1.1 = x.1.1 ∧ (∀ j, j ≠ i → y.1.2 j = x.1.2 j) ∧
          y.2.1.1 = x.2.1.1 ∧ (∀ j, j ≠ i → y.2.1.2 j = x.2.1.2 j) ∧
          (∀ j, j ≠ i → y.2.2 j = x.2.2 j)) := fun h =>
        hc ⟨h.1.symm, fun j hj => (h.2.1 j hj).symm, h.2.2.1.symm,
            fun j hj => (h.2.2.2.1 j hj).symm, fun j hj => (h.2.2.2.2 j hj).symm⟩
      rw [if_neg hcs, if_neg hc, star_zero]
  unfold VariationalGeometry.fullHamiltonian Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_sum, h1.eq, h2.eq]
  congr 1; exact Finset.sum_congr rfl fun i _ => h3 i

private lemma vc_gibbs_posDef_and_state {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : Matrix α α ℂ) (hH : H.IsHermitian) :
    (gibbsState H).PosDef ∧ IsState (gibbsState H) := by
  obtain ⟨U, hU, hUH⟩ := vc_spec_ex H hH
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hexp : NormedSpace.exp (-H) =
      U * diagonal (fun k => ((Real.exp (-hH.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
    have hneg : -H = U * diagonal (fun k => ((-hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hUH]
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hneg]
    have hunit : IsUnit U := ⟨⟨U, Uᴴ, hU, hU'⟩, rfl⟩
    have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU
    have hd : NormedSpace.exp (fun k => ((-hH.eigenvalues k : ℝ) : ℂ)) =
        fun k => ((Real.exp (-hH.eigenvalues k) : ℝ) : ℂ) := by
      funext k
      refine (Pi.coe_exp (𝔸 := fun _ : α => ℂ) (fun k => ((-hH.eigenvalues k : ℝ) : ℂ)) k).trans ?_
      rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, hd]
  have hZ_eq : gibbsPartition H = ∑ k, Real.exp (-hH.eigenvalues k) := by
    unfold gibbsPartition
    rw [hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => rfl
  have hZ_pos : 0 < gibbsPartition H := by
    rw [hZ_eq]; exact Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hpd : (gibbsState H).PosDef := by
    unfold gibbsState; rw [hexp]
    have hmul : (((gibbsPartition H)⁻¹ : ℝ) : ℂ) •
        (U * diagonal (fun k => ((Real.exp (-hH.eigenvalues k) : ℝ) : ℂ)) * Uᴴ) =
        U * diagonal (fun k => (((gibbsPartition H)⁻¹ * Real.exp (-hH.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hmul]
    have hdiag_pd : (diagonal (fun k =>
        (((gibbsPartition H)⁻¹ * Real.exp (-hH.eigenvalues k) : ℝ) : ℂ))).PosDef :=
      posDef_diagonal_iff.mpr fun k => Complex.zero_lt_real.mpr (by positivity)
    have hU_inj : Function.Injective Uᴴ.mulVec := fun x y hxy => by
      have := congrArg U.mulVec hxy; simpa [Matrix.mulVec_mulVec, hU] using this
    have h4 := hdiag_pd.conjTranspose_mul_mul_same (B := Uᴴ) hU_inj
    rwa [conjTranspose_conjTranspose] at h4
  refine ⟨hpd, hpd.posSemidef, ?_⟩
  unfold gibbsState
  rw [trace_smul, smul_eq_mul, hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU',
    Matrix.one_mul, trace_diagonal, hZ_eq, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by linarith [hZ_eq ▸ hZ_pos]), Complex.ofReal_one]

/-- Operator-monotonicity bound: if `IsState ρ`, `γ.PosDef`, `0 < q`, and `q • ρ ≤ γ`, then
`quantumRelativeEntropy ρ γ ≤ -Real.log q`. -/
private lemma vc_relEnt_le_neg_log_of_smul_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (hSSA : StrongSubadditivityInput)
    {ρ γ : Matrix α α ℂ} (hρ : IsState ρ) (hγ : γ.PosDef)
    {q : ℝ} (hq : 0 < q) (hle : (γ - ((q : ℝ) : ℂ) • ρ).PosSemidef) :
    quantumRelativeEntropy ρ γ ≤ -Real.log q := by
  have hcfc_ud : ∀ (U : Matrix α α ℂ) (hU : U * Uᴴ = 1) (d : α → ℝ) (f : ℝ → ℝ),
      cfc f (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) =
        U * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Uᴴ := by
    intro U hU d f
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hH : (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext a b; by_cases h : a = b <;> simp [h]
    let V : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
    have hV1 : V * Vᴴ = 1 := by simpa [V, star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hV2 : Vᴴ * V = 1 := mul_eq_one_comm.mp hV1
    have hA : U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ =
        V * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
      have := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this
      simpa [V, star_eq_conjTranspose, Function.comp_def] using this
    have hf : cfc f (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) =
        V * diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) * Vᴴ := by
      have := hH.cfc_eq f; rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at this
      simpa [V, star_eq_conjTranspose, Function.comp_def] using this
    rw [hf]
    have hc : ∀ x : α → ℝ, Vᴴ * (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ) * U =
        diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U) := fun x => by
      calc Vᴴ * (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ) * U
          = (Vᴴ * V) * (diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV2, Matrix.one_mul]
    have hc' : ∀ x : α → ℝ, Vᴴ * (U * diagonal (fun i => ((x i : ℝ) : ℂ)) * Uᴴ) * U =
        (Vᴴ * U) * diagonal (fun i => ((x i : ℝ) : ℂ)) := fun x => by
      calc Vᴴ * (U * diagonal (fun i => ((x i : ℝ) : ℂ)) * Uᴴ) * U
          = Vᴴ * U * diagonal (fun i => ((x i : ℝ) : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.mul_one]
    have hE : diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Vᴴ * U) =
        (Vᴴ * U) * diagonal (fun i => ((d i : ℝ) : ℂ)) := by rw [← hc, ← hc', ← hA]
    have hF : diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * U) =
        (Vᴴ * U) * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
      ext i j
      have h := congrFun (congrFun hE i) j
      rw [diagonal_mul, mul_diagonal] at h; rw [diagonal_mul, mul_diagonal]
      by_cases hz : (Vᴴ * U) i j = 0
      · rw [hz]; simp
      · have h6 : hH.eigenvalues i = d j :=
          Complex.ofReal_injective (mul_right_cancel₀ hz (h.trans (mul_comm _ _)))
        rw [h6, mul_comm]
    have hG : Vᴴ * (V * diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) * Vᴴ) * U =
        Vᴴ * (U * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Uᴴ) * U := by rw [hc, hc', hF]
    have hback : ∀ X : Matrix α α ℂ, V * (Vᴴ * X * U) * Uᴴ = X := fun X => by
      calc V * (Vᴴ * X * U) * Uᴴ = (V * Vᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV1, hU, Matrix.one_mul, Matrix.mul_one]
    rw [← hback (V * diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) * Vᴴ), hG, hback]
  have htr_psd : ∀ {A B : Matrix α α ℂ}, A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace.re := by
    intro A B hA hB
    obtain ⟨U, hU, hUA⟩ := vc_spec_ex A hA.isHermitian
    have htr : (A * B).trace = ∑ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
      calc (A * B).trace
          = ((U * diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ) * B).trace := by
            conv_lhs => rw [hUA]
        _ = (U * (diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ∑ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
            simp [Matrix.trace, Matrix.diagonal_mul]
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_ofReal_mul]
    have hdiag := (hB.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    exact mul_nonneg (hA.eigenvalues_nonneg i) (Complex.le_def.mp hdiag).1
  -- Spectral decompositions of `ρ` and `γ`
  obtain ⟨U, hU, hUρ⟩ := vc_spec_ex ρ hρ.1.isHermitian
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  obtain ⟨V, hV, hVγ⟩ := vc_spec_ex γ hγ.isHermitian
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  have hγ_eig_pos : ∀ i, 0 < hγ.isHermitian.eigenvalues i := fun i => hγ.eigenvalues_pos i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hγ.isHermitian.eigenvalues Finset.univ_nonempty
  set μ_min := hγ.isHermitian.eigenvalues i₀
  have hμ_pos : 0 < μ_min := hγ_eig_pos i₀
  have hμ_le : ∀ i, μ_min ≤ hγ.isHermitian.eigenvalues i := fun i => hi₀ i (Finset.mem_univ i)
  -- For every `ε > 0`, show `quantumRelativeEntropy ρ γ + Real.log q ≤ ε / μ_min`
  have h_eps : ∀ ε : ℝ, 0 < ε → quantumRelativeEntropy ρ γ + Real.log q ≤ ε / μ_min := by
    intro ε hε
    let Aε := ((q : ℝ) : ℂ) • ρ + ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)
    let Bε := γ + ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)
    have hAε_eq : Aε = U * diagonal (fun i => ((q * hρ.1.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [Aε]
      calc ((q : ℝ) : ℂ) • ρ + ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)
          = ((q : ℝ) : ℂ) • (U * diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ) +
            ((ε : ℝ) : ℂ) • (U * (1 : Matrix α α ℂ) * Uᴴ) := by
            conv_lhs => rw [hUρ]
            rw [Matrix.mul_one, hU]
        _ = U * (((q : ℝ) : ℂ) • diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) +
              ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)) * Uᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
        _ = U * diagonal (fun i => ((q * hρ.1.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
    have hBε_eq : Bε = V * diagonal (fun i => ((hγ.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Vᴴ := by
      dsimp only [Bε]
      calc γ + ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)
          = V * diagonal (fun i => ((hγ.isHermitian.eigenvalues i : ℝ) : ℂ)) * Vᴴ +
            ((ε : ℝ) : ℂ) • (V * (1 : Matrix α α ℂ) * Vᴴ) := by
            conv_lhs => rw [hVγ]
            rw [Matrix.mul_one, hV]
        _ = V * (diagonal (fun i => ((hγ.isHermitian.eigenvalues i : ℝ) : ℂ)) +
              ((ε : ℝ) : ℂ) • (1 : Matrix α α ℂ)) * Vᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
        _ = V * diagonal (fun i => ((hγ.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * Vᴴ := by
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
    have hAε_pd : Aε.PosDef := by
      rw [hAε_eq]
      have hU_inj : Function.Injective Uᴴ.mulVec := fun x y hxy => by
        have := congrArg U.mulVec hxy; simpa [Matrix.mulVec_mulVec, hU] using this
      have hdiag : (diagonal (fun i => ((q * hρ.1.isHermitian.eigenvalues i + ε : ℝ) : ℂ))).PosDef :=
        posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (by
          have hnn := mul_nonneg hq.le (hρ.1.eigenvalues_nonneg i); linarith)
      have h4 := hdiag.conjTranspose_mul_mul_same (B := Uᴴ) hU_inj
      rwa [conjTranspose_conjTranspose] at h4
    have hBε_pd : Bε.PosDef := by
      rw [hBε_eq]
      have hV_inj : Function.Injective Vᴴ.mulVec := fun x y hxy => by
        have := congrArg V.mulVec hxy; simpa [Matrix.mulVec_mulVec, hV] using this
      have hdiag : (diagonal (fun i => ((hγ.isHermitian.eigenvalues i + ε : ℝ) : ℂ))).PosDef :=
        posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (by linarith [hγ_eig_pos i])
      have h4 := hdiag.conjTranspose_mul_mul_same (B := Vᴴ) hV_inj
      rwa [conjTranspose_conjTranspose] at h4
    have hBA_psd : (Bε - Aε).PosSemidef := by
      have : Bε - Aε = γ - ((q : ℝ) : ℂ) • ρ := by simp only [Aε, Bε]; abel
      rw [this]; exact hle
    have hmono := hSSA.log_mono Aε Bε hAε_pd hBε_pd hBA_psd
    have hstep1 : (ρ * cfc Real.log Aε).trace.re ≤ (ρ * cfc Real.log Bε).trace.re := by
      have hnn := htr_psd hρ.1 hmono
      rw [mul_sub, trace_sub, Complex.sub_re] at hnn; linarith
    -- Lower bound `(ρ * cfc log Aε).trace.re ≥ Real.log q + (ρ * cfc log ρ).trace.re`
    have hlow : Real.log q + (ρ * cfc Real.log ρ).trace.re ≤ (ρ * cfc Real.log Aε).trace.re := by
      have hcfcA : cfc Real.log Aε =
          U * diagonal (fun i => ((Real.log (q * hρ.1.isHermitian.eigenvalues i + ε) : ℝ) : ℂ)) * Uᴴ := by
        rw [hAε_eq, hcfc_ud U hU]
      have hcfcρ : cfc Real.log ρ =
          U * diagonal (fun i => ((Real.log (hρ.1.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hUρ]
        exact hcfc_ud U hU _ _
      have htr_diag : ∀ f : α → ℝ,
          (ρ * (U * diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ)).trace.re =
            ∑ i, hρ.1.isHermitian.eigenvalues i * f i := by
        intro f
        have hmul : ρ * (U * diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ) =
            U * diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i * f i : ℝ) : ℂ)) * Uᴴ := by
          conv_lhs => rw [hUρ]
          calc U * diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ *
                (U * diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ)
              = U * diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
                diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) *
                diagonal (fun i => ((f i : ℝ) : ℂ))) * Uᴴ := by
                rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * diagonal (fun i => ((hρ.1.isHermitian.eigenvalues i * f i : ℝ) : ℂ)) * Uᴴ := by
                rw [diagonal_mul_diagonal]; congr 2; ext a b; by_cases h : a = b <;> simp [h]
        rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_diagonal,
          Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => rfl
      rw [hcfcA, hcfcρ, htr_diag, htr_diag]
      have hsum1 : ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := by
        have := congrArg Complex.re (hρ.2.symm.trans hρ.1.isHermitian.trace_eq_sum_eigenvalues)
        rw [Complex.re_sum] at this; simpa using this.symm
      have hrew : Real.log q + ∑ i, hρ.1.isHermitian.eigenvalues i * Real.log (hρ.1.isHermitian.eigenvalues i) =
          ∑ i, hρ.1.isHermitian.eigenvalues i * (Real.log q + Real.log (hρ.1.isHermitian.eigenvalues i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      rw [hrew]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases eq_or_lt_of_le (hρ.1.eigenvalues_nonneg i) with h0 | hpos
      · rw [← h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rw [← Real.log_mul hq.ne' hpos.ne']
        exact Real.log_le_log (by positivity) (by linarith)
    -- Upper bound `(ρ * cfc log Bε).trace.re ≤ (ρ * cfc log γ).trace.re + ε / μ_min`
    have hhigh : (ρ * cfc Real.log Bε).trace.re ≤ (ρ * cfc Real.log γ).trace.re + ε / μ_min := by
      have hcfcB : cfc Real.log Bε =
          V * diagonal (fun i => ((Real.log (hγ.isHermitian.eigenvalues i + ε) : ℝ) : ℂ)) * Vᴴ := by
        rw [hBε_eq, hcfc_ud V hV]
      have hcfcγ : cfc Real.log γ =
          V * diagonal (fun i => ((Real.log (hγ.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Vᴴ := by
        conv_lhs => rw [hVγ]
        exact hcfc_ud V hV _ _
      have hdiff_psd : (cfc Real.log γ + ((ε / μ_min : ℝ) : ℂ) • (1 : Matrix α α ℂ) -
          cfc Real.log Bε).PosSemidef := by
        have heq : cfc Real.log γ + ((ε / μ_min : ℝ) : ℂ) • (1 : Matrix α α ℂ) - cfc Real.log Bε =
            V * diagonal (fun i =>
              ((Real.log (hγ.isHermitian.eigenvalues i) + ε / μ_min -
                Real.log (hγ.isHermitian.eigenvalues i + ε) : ℝ) : ℂ)) * Vᴴ := by
          rw [hcfcγ, hcfcB]
          have h1V : ((ε / μ_min : ℝ) : ℂ) • (1 : Matrix α α ℂ) =
              V * (((ε / μ_min : ℝ) : ℂ) • (1 : Matrix α α ℂ)) * Vᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
          rw [h1V]
          simp only [← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_sub, ← Matrix.sub_mul]
          congr 2; ext a b; by_cases h : a = b
          · subst h
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              diagonal_apply_eq, one_apply_eq, mul_one, Complex.ofReal_add, Complex.ofReal_sub]
          · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
        rw [heq]
        apply Matrix.PosSemidef.mul_mul_conjTranspose_same
        apply Matrix.PosSemidef.diagonal
        intro i
        apply Complex.zero_le_real.mpr
        set μi := hγ.isHermitian.eigenvalues i
        have hμi : 0 < μi := hγ_eig_pos i
        have hlog1 : Real.log (μi + ε) - Real.log μi = Real.log (1 + ε / μi) := by
          rw [← Real.log_div (by linarith) hμi.ne']; congr 1; field_simp
        have hlog2 : Real.log (1 + ε / μi) ≤ ε / μi := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / μi by positivity)
          linarith
        have hdiv_le : ε / μi ≤ ε / μ_min :=
          div_le_div_of_nonneg_left hε.le hμ_pos (hμ_le i)
        linarith
      have hnn := htr_psd hρ.1 hdiff_psd
      rw [mul_sub, mul_add, trace_sub, trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul,
        hρ.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hnn
      linarith
    unfold quantumRelativeEntropy
    rw [mul_sub, trace_sub, Complex.sub_re]
    linarith
  by_contra hlt
  push_neg at hlt
  set δ := quantumRelativeEntropy ρ γ + Real.log q
  have hδ : 0 < δ := by linarith
  have hbad := h_eps (δ * μ_min / 2) (by positivity)
  have hsimp : δ * μ_min / 2 / μ_min = δ / 2 := by field_simp
  rw [hsimp] at hbad
  linarith

end VarCompAux

/-! ### Corollary 9.7 (Postselected Labels) -/

section Corollary97

/-- Corollary 9.7 (Postselected labels): if forgetting `S` gives an extension `ξ` of `γ` with
`b^+(ξ) ≤ ε₁`, `q = Pr[S = 1] > 0`, and the postselected state `Ω = ξ_{· | S = 1}` satisfies `(P)`,
then `log Z(J_+) - log Z(J_-) ≥ -δ₀ - δ_⋆ + log q - (ε₁ + p h₂(q)) / q`. -/
theorem cor_9_7_proof (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star ε₁ : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (F : FlaggedLabelledTrial G) (hq : 0 < F.flagProb)
    (hext : F.forgetFlag.unlabelledAVX = gibbsState (G.fullHamiltonian HAminus HV Hleaf))
    (hcost : F.forgetFlag.labelCostPlus ≤ ε₁)
    (hP : (F.postselect hq).SatisfiesPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let q := F.flagProb
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star + Real.log q - (ε₁ + (G.p : ℝ) * Real.binEntropy q) / q := by
  dsimp only
  classical
  set Jplus := G.fullHamiltonian HAplus HV Hleaf
  set Jminus := G.fullHamiltonian HAminus HV Hleaf
  set γ := gibbsState Jminus
  set q := F.flagProb
  set Ω := F.postselect hq
  set ξ := F.forgetFlag
  -- Step 1: Apply Theorem 9.6 under `(P)` to `Ω`
  have h96 := thm_9_6_prefixP_proof G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl
    δ₀ δ_star hAssump hStar Ω hP
  -- Step 2: `Ω.condMI_AV_given_L ≥ 0`
  have hMI_nn : 0 ≤ Ω.condMI_AV_given_L := by
    unfold LabelledTrial.condMI_AV_given_L
    refine Finset.sum_nonneg fun l _ => mul_nonneg (Ω.prob_nonneg l) ?_
    exact vc_mutualInfo_nonneg hSSA (vc_ptR_state (vc_submatrix_state (Equiv.prodAssoc _ _ _) (Ω.branch_state l)))
  -- Step 3: `γ - q • Ω.unlabelledAVX ≥ 0`, hence `D(Ω_{AVX} ‖ γ) ≤ -log q`
  have hforget_eq : ∀ l : ξ.L,
      ((ξ.prob l : ℝ) : ℂ) • ξ.branch l =
        ((F.jointProb l 0 : ℝ) : ℂ) • F.branch l 0 +
        ((F.jointProb l 1 : ℝ) : ℂ) • F.branch l 1 := by
    intro l
    simp only [ξ, FlaggedLabelledTrial.forgetFlag]
    split_ifs with hp
    · rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have h0 : (F.jointProb l 0 + F.jointProb l 1) *
          (F.jointProb l 0 / (F.jointProb l 0 + F.jointProb l 1)) = F.jointProb l 0 :=
        mul_div_cancel₀ _ hp.ne'
      have h1 : (F.jointProb l 0 + F.jointProb l 1) *
          (F.jointProb l 1 / (F.jointProb l 0 + F.jointProb l 1)) = F.jointProb l 1 :=
        mul_div_cancel₀ _ hp.ne'
      rw [h0, h1]
    · have hnn0 := F.jointProb_nonneg l 0
      have hnn1 := F.jointProb_nonneg l 1
      have h0 : F.jointProb l 0 = 0 := by linarith
      have h1 : F.jointProb l 1 = 0 := by linarith
      simp [h0, h1]
  have hγ_sub_psd : (γ - ((q : ℝ) : ℂ) • Ω.unlabelledAVX).PosSemidef := by
    have heq : γ - ((q : ℝ) : ℂ) • Ω.unlabelledAVX =
        ∑ l : ξ.L, ((F.jointProb l 0 : ℝ) : ℂ) • F.branch l 0 := by
      rw [← hext]
      unfold LabelledTrial.unlabelledAVX
      simp_rw [hforget_eq, Finset.sum_add_distrib]
      have hqΩ : ((q : ℝ) : ℂ) • (∑ l : Ω.L, ((Ω.prob l : ℝ) : ℂ) • Ω.branch l) =
          ∑ l : ξ.L, ((F.jointProb l 1 : ℝ) : ℂ) • F.branch l 1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Ω, FlaggedLabelledTrial.postselect, smul_smul, ← Complex.ofReal_mul]
        congr 1; exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hq.ne')
      rw [hqΩ]; abel
    rw [heq]
    exact Matrix.posSemidef_sum _ fun l _ =>
      (F.branch_state l 0).1.smul (Complex.zero_le_real.mpr (F.jointProb_nonneg l 0))
  have hΩ_st : IsState Ω.unlabelledAVX :=
    vc_mix_state Ω.prob Ω.prob_nonneg Ω.prob_sum_one Ω.branch Ω.branch_state
  have hγ_pd : γ.PosDef := (vc_gibbs_posDef_and_state Jminus (vc_full_herm G HAminus HV Hleaf hJm hHV hHl)).1
  have hD_le : quantumRelativeEntropy Ω.unlabelledAVX γ ≤ -Real.log q :=
    vc_relEnt_le_neg_log_of_smul_le hSSA hΩ_st hγ_pd hq hγ_sub_psd
  -- Step 4: `q * Ω.labelCostPlus ≤ ξ.labelCostPlus + G.p * binEntropy q`
  have hq_le1 : q ≤ 1 := by
    have hsum : ∑ l, F.jointProb l 0 + q = 1 := by
      have h := F.jointProb_sum_one
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib] at h
      exact h
    have h0nn : 0 ≤ ∑ l, F.jointProb l 0 := Finset.sum_nonneg fun l _ => F.jointProb_nonneg l 0
    linarith
  have hstep_cost : ∀ i : Fin G.p,
      q * (cqStepMI i Ω.prob Ω.branchAV -
           cqStepMI i Ω.prob (fun l => G.traceAVToB i (Ω.branchAV l))) ≤
      (cqStepMI i ξ.prob ξ.branchAV -
       cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l))) +
      Real.binEntropy q := by
    intro i
    classical
    -- Unnormalized flag-conditioned branch states on `AV`
    let brAV (s : Fin 2) (l : ξ.L) : Matrix (G.A × G.V) (G.A × G.V) ℂ :=
      partialTraceRight (assocMatrix (F.branch l s))
    have hbrAV_st : ∀ s l, IsState (brAV s l) := fun s l =>
      vc_ptR_state (vc_submatrix_state (Equiv.prodAssoc _ _ _) (F.branch_state l s))
    have hξ_brAV : ∀ l : ξ.L,
        ((ξ.prob l : ℝ) : ℂ) • ξ.branchAV l =
          ((F.jointProb l 0 : ℝ) : ℂ) • brAV 0 l +
          ((F.jointProb l 1 : ℝ) : ℂ) • brAV 1 l := by
      intro l
      have h := hforget_eq l
      ext a a'
      have hpt : ∀ (M : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ),
          partialTraceRight (assocMatrix M) a a' = ∑ x : G.X, M (a.1, a.2, x) (a'.1, a'.2, x) :=
        fun _ => rfl
      simp only [LabelledTrial.branchAV, brAV, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hpt, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := congrArg (fun M => M (a.1, a.2, x) (a'.1, a'.2, x)) h
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hx
    -- Block matrices indexed by `(s, u)` and `(s, k)` on `AV` and on `B_i`
    let W0_s (s : Fin 2) (u : ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) :
        Matrix (G.A × G.V) (G.A × G.V) ℂ :=
      vc_W0 (fun l => F.jointProb l s) (brAV s) i u
    let W1_s (s : Fin 2) (k : ξ.Label i × ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1) :
        Matrix (G.A × G.V) (G.A × G.V) ℂ :=
      vc_W1 (fun l => F.jointProb l s) (brAV s) i k
    have hW0_psd : ∀ s u, (W0_s s u).PosSemidef := fun s u =>
      vc_ww_psd _ _ (fun l => F.jointProb_nonneg l s) (hbrAV_st s) _
    have hW1_psd : ∀ s k, (W1_s s k).PosSemidef := fun s k =>
      vc_ww_psd _ _ (fun l => F.jointProb_nonneg l s) (hbrAV_st s) _
    have hW0_sum : ∀ u, vc_W0 ξ.prob ξ.branchAV i u = W0_s 0 u + W0_s 1 u := by
      intro u; simp only [W0_s, vc_W0, vc_ww, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => hξ_brAV l
    have hW1_sum : ∀ k, vc_W1 ξ.prob ξ.branchAV i k = W1_s 0 k + W1_s 1 k := by
      intro k; simp only [W1_s, vc_W1, vc_ww, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => hξ_brAV l
    have hW0_1_eq : ∀ u, W0_s 1 u = ((q : ℝ) : ℂ) • vc_W0 Ω.prob Ω.branchAV i u := by
      intro u; simp only [W0_s, vc_W0, vc_ww, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Ω, FlaggedLabelledTrial.postselect, LabelledTrial.branchAV, brAV, smul_smul,
        ← Complex.ofReal_mul]
      congr 1; exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hq.ne').symm
    have hW1_1_eq : ∀ k, W1_s 1 k = ((q : ℝ) : ℂ) • vc_W1 Ω.prob Ω.branchAV i k := by
      intro k; simp only [W1_s, vc_W1, vc_ww, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Ω, FlaggedLabelledTrial.postselect, LabelledTrial.branchAV, brAV, smul_smul,
        ← Complex.ofReal_mul]
      congr 1; exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hq.ne').symm
    -- Express `q * (step_AV(Ω) - step_B(Ω))` in terms of `W0_s 1` and `W1_s 1`
    have hq_step_Ω :
        q * (cqStepMI i Ω.prob Ω.branchAV -
             cqStepMI i Ω.prob (fun l => G.traceAVToB i (Ω.branchAV l))) =
        (∑ u, vonNeumannEntropy (W0_s 1 u) - ∑ k, vonNeumannEntropy (W1_s 1 k)) -
        (∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 1 u)) -
         ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 1 k))) := by
      have hΩ_brAV : ∀ l, IsState (Ω.branchAV l) := fun l =>
        vc_ptR_state (vc_submatrix_state (Equiv.prodAssoc _ _ _) (Ω.branch_state l))
      have hB_eq : (fun l => G.traceAVToB i (Ω.branchAV l)) =
          (fun l => vc_mg (vc_eBB G i) (Ω.branchAV l)) := funext fun l => vc_traceAVToB_eq G i _
      rw [hB_eq, vc_step_form Ω.prob Ω.branchAV Ω.prob_nonneg hΩ_brAV i,
        vc_step_form Ω.prob (fun l => vc_mg (vc_eBB G i) (Ω.branchAV l)) Ω.prob_nonneg
          (fun l => vc_mg_state (vc_eBB G i) (hΩ_brAV l)) i]
      have hmg0 : ∀ u, vc_W0 Ω.prob (fun l => vc_mg (vc_eBB G i) (Ω.branchAV l)) i u =
          vc_mg (vc_eBB G i) (vc_W0 Ω.prob Ω.branchAV i u) := fun u => by
        unfold vc_W0 vc_ww; rw [vc_mg_sum]
      have hmg1 : ∀ k, vc_W1 Ω.prob (fun l => vc_mg (vc_eBB G i) (Ω.branchAV l)) i k =
          vc_mg (vc_eBB G i) (vc_W1 Ω.prob Ω.branchAV i k) := fun k => by
        unfold vc_W1 vc_ww; rw [vc_mg_sum]
      simp_rw [hmg0, hmg1]
      have hphi_sub : ∀ (M : Matrix (G.A × G.V) (G.A × G.V) ℂ), M.IsHermitian →
          q * (vc_phi M - vc_phi (vc_mg (vc_eBB G i) M)) =
          vonNeumannEntropy (((q : ℝ) : ℂ) • M) -
          vonNeumannEntropy (vc_mg (vc_eBB G i) (((q : ℝ) : ℂ) • M)) := by
        intro M hM
        have hmg_smul : vc_mg (vc_eBB G i) (((q : ℝ) : ℂ) • M) =
            ((q : ℝ) : ℂ) • vc_mg (vc_eBB G i) M := by
          ext a b; simp only [vc_mg, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        have hmg_H : (vc_mg (vc_eBB G i) M).IsHermitian := by
          ext a b; simp only [conjTranspose_apply, vc_mg, star_sum]
          exact Finset.sum_congr rfl fun d _ => hM.apply _ _
        rw [hmg_smul, mul_sub, ← vc_phi_smul q hM, ← vc_phi_smul q hmg_H]
        unfold vc_phi
        rw [trace_smul, trace_smul, vc_mg_trace]
        ring
      have hU0 : ∑ u, q * (vc_phi (vc_W0 Ω.prob Ω.branchAV i u) -
          vc_phi (vc_mg (vc_eBB G i) (vc_W0 Ω.prob Ω.branchAV i u))) =
          ∑ u, (vonNeumannEntropy (W0_s 1 u) -
            vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 1 u))) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hH0 : (vc_W0 Ω.prob Ω.branchAV i u).IsHermitian :=
          (vc_ww_psd Ω.prob Ω.branchAV Ω.prob_nonneg hΩ_brAV _).isHermitian
        rw [hphi_sub (vc_W0 Ω.prob Ω.branchAV i u) hH0, ← hW0_1_eq u]
      have hK1 : ∑ k, q * (vc_phi (vc_W1 Ω.prob Ω.branchAV i k) -
          vc_phi (vc_mg (vc_eBB G i) (vc_W1 Ω.prob Ω.branchAV i k))) =
          ∑ k, (vonNeumannEntropy (W1_s 1 k) -
            vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 1 k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hH1 : (vc_W1 Ω.prob Ω.branchAV i k).IsHermitian :=
          (vc_ww_psd Ω.prob Ω.branchAV Ω.prob_nonneg hΩ_brAV _).isHermitian
        rw [hphi_sub (vc_W1 Ω.prob Ω.branchAV i k) hH1, ← hW1_1_eq k]
      simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at hU0 hK1 ⊢
      linarith
    -- Same for `s = 0` (`≥ 0` by `vc_step_mono`!)
    have hs0_nn : 0 ≤ (∑ u, vonNeumannEntropy (W0_s 0 u) - ∑ k, vonNeumannEntropy (W1_s 0 k)) -
        (∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 0 u)) -
         ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 0 k))) := by
      set q0 := ∑ l, F.jointProb l 0
      have hq0_nn : 0 ≤ q0 := Finset.sum_nonneg fun l _ => F.jointProb_nonneg l 0
      rcases eq_or_lt_of_le hq0_nn with hq0_zero | hq0_pos
      · have hzero : ∀ l, F.jointProb l 0 = 0 := fun l =>
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ => F.jointProb_nonneg l 0).mp hq0_zero.symm
            l (Finset.mem_univ l)
        have hW0_0 : ∀ u, W0_s 0 u = 0 := fun u => by simp [W0_s, vc_W0, vc_ww, hzero]
        have hW1_0 : ∀ k, W1_s 0 k = 0 := fun k => by simp [W1_s, vc_W1, vc_ww, hzero]
        have hmg0 : vc_mg (vc_eBB G i) (0 : Matrix (G.A × G.V) (G.A × G.V) ℂ) = 0 := by
          ext a b; simp [vc_mg]
        simp [hW0_0, hW1_0, hmg0, vc_ent_zero]
      · let p0 : ξ.L → ℝ := fun l => F.jointProb l 0 / q0
        have hp0_nn : ∀ l, 0 ≤ p0 l := fun l => div_nonneg (F.jointProb_nonneg l 0) hq0_pos.le
        have hp0_1 : ∑ l, p0 l = 1 := by
          dsimp only [p0]; rw [← Finset.sum_div]; exact div_self hq0_pos.ne'
        have hmono0 := vc_step_mono hSSA (vc_eBB G i) p0 (brAV 0) hp0_nn hp0_1 (hbrAV_st 0) i
        have hW0_0_eq : ∀ u, W0_s 0 u = ((q0 : ℝ) : ℂ) • vc_W0 p0 (brAV 0) i u := by
          intro u; simp only [W0_s, vc_W0, vc_ww, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [p0, smul_smul, ← Complex.ofReal_mul]
          congr 1; exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hq0_pos.ne').symm
        have hW1_0_eq : ∀ k, W1_s 0 k = ((q0 : ℝ) : ℂ) • vc_W1 p0 (brAV 0) i k := by
          intro k; simp only [W1_s, vc_W1, vc_ww, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [p0, smul_smul, ← Complex.ofReal_mul]
          congr 1; exact congrArg (fun r : ℝ => (r : ℂ)) (mul_div_cancel₀ _ hq0_pos.ne').symm
        rw [vc_step_form p0 (brAV 0) hp0_nn (hbrAV_st 0),
            vc_step_form p0 _ hp0_nn (fun l => vc_mg_state (vc_eBB G i) (hbrAV_st 0 l))] at hmono0
        have hmg0 : ∀ u, vc_W0 p0 (fun l => vc_mg (vc_eBB G i) (brAV 0 l)) i u =
            vc_mg (vc_eBB G i) (vc_W0 p0 (brAV 0) i u) := fun u => by unfold vc_W0 vc_ww; rw [vc_mg_sum]
        have hmg1 : ∀ k, vc_W1 p0 (fun l => vc_mg (vc_eBB G i) (brAV 0 l)) i k =
            vc_mg (vc_eBB G i) (vc_W1 p0 (brAV 0) i k) := fun k => by unfold vc_W1 vc_ww; rw [vc_mg_sum]
        simp_rw [hmg0, hmg1] at hmono0
        have hphi_sub : ∀ (M : Matrix (G.A × G.V) (G.A × G.V) ℂ), M.IsHermitian →
            q0 * (vc_phi M - vc_phi (vc_mg (vc_eBB G i) M)) =
            vonNeumannEntropy (((q0 : ℝ) : ℂ) • M) -
            vonNeumannEntropy (vc_mg (vc_eBB G i) (((q0 : ℝ) : ℂ) • M)) := by
          intro M hM
          have hmg_smul : vc_mg (vc_eBB G i) (((q0 : ℝ) : ℂ) • M) =
              ((q0 : ℝ) : ℂ) • vc_mg (vc_eBB G i) M := by
            ext a b; simp only [vc_mg, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          have hmg_H : (vc_mg (vc_eBB G i) M).IsHermitian := by
            ext a b; simp only [conjTranspose_apply, vc_mg, star_sum]
            exact Finset.sum_congr rfl fun d _ => hM.apply _ _
          rw [hmg_smul, mul_sub, ← vc_phi_smul q0 hM, ← vc_phi_smul q0 hmg_H]
          unfold vc_phi; rw [trace_smul, trace_smul, vc_mg_trace]; ring
        have hU0 : ∑ u, q0 * (vc_phi (vc_W0 p0 (brAV 0) i u) -
            vc_phi (vc_mg (vc_eBB G i) (vc_W0 p0 (brAV 0) i u))) =
            ∑ u, (vonNeumannEntropy (W0_s 0 u) -
              vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 0 u))) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hH0 : (vc_W0 p0 (brAV 0) i u).IsHermitian :=
            (vc_ww_psd p0 (brAV 0) hp0_nn (hbrAV_st 0) _).isHermitian
          rw [hphi_sub (vc_W0 p0 (brAV 0) i u) hH0, ← hW0_0_eq u]
        have hK1 : ∑ k, q0 * (vc_phi (vc_W1 p0 (brAV 0) i k) -
            vc_phi (vc_mg (vc_eBB G i) (vc_W1 p0 (brAV 0) i k))) =
            ∑ k, (vonNeumannEntropy (W1_s 0 k) -
              vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 0 k))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hH1 : (vc_W1 p0 (brAV 0) i k).IsHermitian :=
            (vc_ww_psd p0 (brAV 0) hp0_nn (hbrAV_st 0) _).isHermitian
          rw [hphi_sub (vc_W1 p0 (brAV 0) i k) hH1, ← hW1_0_eq k]
        have hmul_nn : 0 ≤ q0 * ((∑ u, vc_phi (vc_W0 p0 (brAV 0) i u) -
            ∑ k, vc_phi (vc_W1 p0 (brAV 0) i k)) -
            (∑ u, vc_phi (vc_mg (vc_eBB G i) (vc_W0 p0 (brAV 0) i u)) -
             ∑ k, vc_phi (vc_mg (vc_eBB G i) (vc_W1 p0 (brAV 0) i k)))) :=
          mul_nonneg hq0_pos.le (by linarith)
        simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at hU0 hK1 hmul_nn
        linarith
    -- Express `step_AV(ξ) - step_B(ξ)` in terms of `W0_ξ` and `W1_ξ`
    have hξ_step :
        cqStepMI i ξ.prob ξ.branchAV -
        cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)) =
        (∑ u, vonNeumannEntropy (W0_s 0 u + W0_s 1 u) -
         ∑ k, vonNeumannEntropy (W1_s 0 k + W1_s 1 k)) -
        (∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 0 u) + vc_mg (vc_eBB G i) (W0_s 1 u)) -
         ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 0 k) + vc_mg (vc_eBB G i) (W1_s 1 k))) := by
      have hξ_brAV_st : ∀ l, IsState (ξ.branchAV l) := fun l =>
        vc_ptR_state (vc_submatrix_state (Equiv.prodAssoc _ _ _) (ξ.branch_state l))
      have hB_eq : (fun l => G.traceAVToB i (ξ.branchAV l)) =
          (fun l => vc_mg (vc_eBB G i) (ξ.branchAV l)) := funext fun l => vc_traceAVToB_eq G i _
      rw [hB_eq, vc_step_form ξ.prob ξ.branchAV ξ.prob_nonneg hξ_brAV_st i,
        vc_step_form ξ.prob (fun l => vc_mg (vc_eBB G i) (ξ.branchAV l)) ξ.prob_nonneg
          (fun l => vc_mg_state (vc_eBB G i) (hξ_brAV_st l)) i]
      have hmg0 : ∀ u, vc_W0 ξ.prob (fun l => vc_mg (vc_eBB G i) (ξ.branchAV l)) i u =
          vc_mg (vc_eBB G i) (vc_W0 ξ.prob ξ.branchAV i u) := fun u => by unfold vc_W0 vc_ww; rw [vc_mg_sum]
      have hmg1 : ∀ k, vc_W1 ξ.prob (fun l => vc_mg (vc_eBB G i) (ξ.branchAV l)) i k =
          vc_mg (vc_eBB G i) (vc_W1 ξ.prob ξ.branchAV i k) := fun k => by unfold vc_W1 vc_ww; rw [vc_mg_sum]
      have hmg_add : ∀ A B : Matrix (G.A × G.V) (G.A × G.V) ℂ,
          vc_mg (vc_eBB G i) (A + B) = vc_mg (vc_eBB G i) A + vc_mg (vc_eBB G i) B := fun A B => by
        ext a b; simp [vc_mg, Finset.sum_add_distrib]
      simp_rw [hmg0, hmg1, vc_phi, vc_mg_trace, Finset.sum_sub_distrib, hW0_sum, hW1_sum, hmg_add]
      ring
    -- Build the joint state `Ψ` on `Fin 2 × (L_{<i} × B_i) × L_i` to prove `I(S : L_i | L_{<i} B_i) ≥ 0`
    let U := ∀ j : {j : Fin G.p // j < i}, ξ.Label j.1
    let Ψ_B : Matrix (Fin 2 × (U × G.B i) × ξ.Label i) (Fin 2 × (U × G.B i) × ξ.Label i) ℂ :=
      fun x y => if x.1 = y.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2 = y.2.2 then
        vc_mg (vc_eBB G i) (W1_s x.1 (x.2.2, x.2.1.1)) x.2.1.2 y.2.1.2
      else 0
    let eΨB : (Fin 2 × (ξ.Label i × U)) × G.B i ≃ Fin 2 × (U × G.B i) × ξ.Label i :=
      { toFun := fun ⟨⟨s, a, u⟩, b⟩ => (s, (u, b), a)
        invFun := fun ⟨s, ⟨u, b⟩, a⟩ => ((s, a, u), b)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hΨB_blk : ∀ (sk : Fin 2 × (ξ.Label i × U)) (b : G.B i)
        (sk' : Fin 2 × (ξ.Label i × U)) (b' : G.B i),
        Ψ_B (eΨB (sk, b)) (eΨB (sk', b')) =
          if sk = sk' then vc_mg (vc_eBB G i) (W1_s sk.1 sk.2) b b' else 0 := by
      rintro ⟨s, a, u⟩ b ⟨s', a', u'⟩ b'
      simp only [Ψ_B, eΨB, Equiv.coe_fn_mk, Prod.mk.injEq]
      by_cases h : s = s' ∧ a = a' ∧ u = u'
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have h' : ¬ (s = s' ∧ u = u' ∧ a = a') := fun ⟨h1, h2, h3⟩ => h ⟨h1, h3, h2⟩
        simp [h, h']
    have hW1_tr_sum : ∑ s : Fin 2, ∑ k, (W1_s s k).trace = 1 := by
      have hs : ∀ s : Fin 2, ∑ k, (W1_s s k).trace = ((∑ l, F.jointProb l s : ℝ) : ℂ) := by
        intro s; simp only [W1_s, vc_W1]
        simp_rw [vc_ww_trace (fun l => F.jointProb l s) (brAV s) (hbrAV_st s)]
        rw [← Complex.ofReal_sum]
        congr 1
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        change (∑ k : F.Label i × (∀ j : {j : Fin G.p // j < i}, F.Label j.1),
          if vc_f1 (Label := F.Label) i l = k then F.jointProb l s else 0) = F.jointProb l s
        simp [Finset.sum_ite_eq]
      simp_rw [hs, ← Complex.ofReal_sum]
      rw [Finset.sum_comm]
      exact_mod_cast F.jointProb_sum_one
    have hΨB_st : IsState Ψ_B := by
      refine ⟨vc_block_psd eΨB Ψ_B (fun sk => vc_mg (vc_eBB G i) (W1_s sk.1 sk.2))
        (fun sk => vc_mg_psd _ (hW1_psd sk.1 sk.2)) hΨB_blk, ?_⟩
      rw [vc_block_trace eΨB Ψ_B _ hΨB_blk, Fintype.sum_prod_type]
      simp_rw [vc_mg_trace]; exact hW1_tr_sum
    have hI_B_nn : 0 ≤ condMutualInfo Ψ_B := hSSA.ssa Ψ_B hΨB_st
    have hW0_from_W1 : ∀ s u, W0_s s u = ∑ a, W1_s s (a, u) := fun s u => vc_W0_eq _ _ i u
    have hI_B_eval : condMutualInfo Ψ_B =
        (∑ s : Fin 2, ∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s s u))) +
        (∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 0 k) + vc_mg (vc_eBB G i) (W1_s 1 k))) -
        (∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 0 u) + vc_mg (vc_eBB G i) (W0_s 1 u))) -
        (∑ s : Fin 2, ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s s k))) := by
      unfold condMutualInfo
      have e1 : vonNeumannEntropy Ψ_B = ∑ s : Fin 2, ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s s k)) := by
        rw [vc_ent_block' eΨB Ψ_B (fun sk => vc_mg (vc_eBB G i) (W1_s sk.1 sk.2))
          (fun sk => (vc_mg_psd _ (hW1_psd sk.1 sk.2)).isHermitian) hΨB_blk, Fintype.sum_prod_type]
      have e2 : vonNeumannEntropy (partialTraceRight (assocMatrix Ψ_B)) =
          ∑ s : Fin 2, ∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s s u)) := by
        let eSU : (Fin 2 × U) × G.B i ≃ Fin 2 × (U × G.B i) := Equiv.prodAssoc _ _ _
        rw [vc_ent_block' eSU _ (fun su => vc_mg (vc_eBB G i) (W0_s su.1 su.2))
          (fun su => (vc_mg_psd _ (hW0_psd su.1 su.2)).isHermitian), Fintype.sum_prod_type]
        rintro ⟨s, u⟩ b ⟨s', u'⟩ b'
        simp only [partialTraceRight, assocMatrix, Ψ_B, eSU, Equiv.prodAssoc_apply, Prod.mk.injEq]
        by_cases h : s = s' ∧ u = u'
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, true_and, ite_true, hW0_from_W1, vc_mg, Matrix.sum_apply]
          exact Finset.sum_comm
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : ¬ (s = s' ∧ u = u' ∧ True) := fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
          rw [if_neg hne]
      have e3 : vonNeumannEntropy (partialTraceLeft Ψ_B) =
          ∑ k, vonNeumannEntropy (vc_mg (vc_eBB G i) (W1_s 0 k) + vc_mg (vc_eBB G i) (W1_s 1 k)) := by
        let eKU : (ξ.Label i × U) × G.B i ≃ (U × G.B i) × ξ.Label i :=
          { toFun := fun ⟨⟨a, u⟩, b⟩ => ((u, b), a)
            invFun := fun ⟨⟨u, b⟩, a⟩ => ((a, u), b)
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        apply vc_ent_block' eKU _ (fun k => vc_mg (vc_eBB G i) (W1_s 0 k) + vc_mg (vc_eBB G i) (W1_s 1 k))
          (fun k => ((vc_mg_psd _ (hW1_psd 0 k)).add (vc_mg_psd _ (hW1_psd 1 k))).isHermitian)
        rintro ⟨a, u⟩ b ⟨a', u'⟩ b'
        simp only [partialTraceLeft, Ψ_B, eKU, Equiv.coe_fn_mk, Prod.mk.injEq, Fin.sum_univ_two]
        by_cases h : a = a' ∧ u = u'
        · rcases h with ⟨rfl, rfl⟩; simp
        · have h' : ¬ (u = u' ∧ a = a') := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
          simp [h, h']
      have e4 : vonNeumannEntropy (partialTraceRight (partialTraceLeft Ψ_B)) =
          ∑ u, vonNeumannEntropy (vc_mg (vc_eBB G i) (W0_s 0 u) + vc_mg (vc_eBB G i) (W0_s 1 u)) := by
        apply vc_ent_block' (Equiv.refl _) _
          (fun u => vc_mg (vc_eBB G i) (W0_s 0 u) + vc_mg (vc_eBB G i) (W0_s 1 u))
          (fun u => ((vc_mg_psd _ (hW0_psd 0 u)).add (vc_mg_psd _ (hW0_psd 1 u))).isHermitian)
        intro u b u' b'
        simp only [partialTraceRight, partialTraceLeft, Ψ_B, Equiv.refl_apply, Fin.sum_univ_two]
        by_cases hu : u = u'
        · subst hu
          simp only [and_self, true_and, ite_true, Matrix.add_apply, Finset.sum_add_distrib,
            hW0_from_W1, vc_mg, Matrix.sum_apply]
          congr 1 <;> exact Finset.sum_comm
        · simp only [hu, ite_false]
          exact Finset.sum_eq_zero fun a _ => by simp [hu]
      rw [e1, e2, e3, e4]
    -- Now bound `I(S : L_i | L_{<i} AV) ≤ binEntropy q` via `S(S L_{<i} AV) - S(L_{<i} AV) ≤ S(S)`
    -- and `S(S L_{≤i} AV) - S(L_{≤i} AV) ≥ 0`!
    -- (1) `S(S L_{<i} AV) - S(L_{<i} AV) ≤ binEntropy q` (by subadditivity `I(S : L_{<i} AV) ≥ 0`!)
    let ρ_SUAV : Matrix (Fin 2 × (U × G.A × G.V)) (Fin 2 × (U × G.A × G.V)) ℂ :=
      fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 then W0_s x.1 x.2.1 x.2.2 y.2.2 else 0
    let eSUAV : (Fin 2 × U) × (G.A × G.V) ≃ Fin 2 × (U × G.A × G.V) := Equiv.prodAssoc _ _ _
    have hSUAV_blk : ∀ (su : Fin 2 × U) (v : G.A × G.V) (su' : Fin 2 × U) (v' : G.A × G.V),
        ρ_SUAV (eSUAV (su, v)) (eSUAV (su', v')) = if su = su' then W0_s su.1 su.2 v v' else 0 := by
      rintro ⟨s, u⟩ v ⟨s', u'⟩ v'
      change (if s = s' ∧ u = u' then W0_s s u v v' else 0) =
        if (s, u) = (s', u') then W0_s s u v v' else 0
      by_cases h : s = s' ∧ u = u'
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : (s, u) ≠ (s', u') := fun he => h (Prod.mk.inj he)
        rw [if_neg h, if_neg h']
    have hW0_tr_sum : ∀ s : Fin 2, ∑ u, (W0_s s u).trace = ((∑ l, F.jointProb l s : ℝ) : ℂ) := by
      intro s; simp only [W0_s, vc_W0]
      simp_rw [vc_ww_trace (fun l => F.jointProb l s) (brAV s) (hbrAV_st s)]
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (∑ u : ∀ j : {j : Fin G.p // j < i}, F.Label j.1,
        if vc_f0 (Label := F.Label) i l = u then F.jointProb l s else 0) = F.jointProb l s
      simp [Finset.sum_ite_eq]
    have hSUAV_st : IsState ρ_SUAV := by
      refine ⟨vc_block_psd eSUAV ρ_SUAV (fun su => W0_s su.1 su.2)
        (fun su => hW0_psd su.1 su.2) hSUAV_blk, ?_⟩
      rw [vc_block_trace eSUAV ρ_SUAV _ hSUAV_blk, Fintype.sum_prod_type]
      have hsum_s : ∀ s : Fin 2, ∑ u : U, (W0_s s u).trace = ((∑ l, F.jointProb l s : ℝ) : ℂ) :=
        fun s => hW0_tr_sum s
      simp_rw [hsum_s]
      rw [← Complex.ofReal_sum, Finset.sum_comm]
      exact_mod_cast F.jointProb_sum_one
    have hMI_S_nn : 0 ≤ mutualInfo ρ_SUAV := vc_mutualInfo_nonneg hSSA hSUAV_st
    have hE_SUAV : vonNeumannEntropy ρ_SUAV = ∑ s : Fin 2, ∑ u, vonNeumannEntropy (W0_s s u) := by
      rw [vc_ent_block' eSUAV ρ_SUAV (fun su => W0_s su.1 su.2)
        (fun su => (hW0_psd su.1 su.2).isHermitian) hSUAV_blk, Fintype.sum_prod_type]
    have hE_UAV : vonNeumannEntropy (partialTraceLeft ρ_SUAV) =
        ∑ u, vonNeumannEntropy (W0_s 0 u + W0_s 1 u) := by
      apply vc_ent_block' (Equiv.refl _) _ (fun u => W0_s 0 u + W0_s 1 u)
        (fun u => ((hW0_psd 0 u).add (hW0_psd 1 u)).isHermitian)
      intro u v u' v'
      simp only [partialTraceLeft, ρ_SUAV, Equiv.refl_apply, Fin.sum_univ_two]
      by_cases hu : u = u'
      · subst hu; simp
      · simp [hu]
    have hE_S : vonNeumannEntropy (partialTraceRight ρ_SUAV) = Real.binEntropy q := by
      have hdiag : ∀ s s' : Fin 2, partialTraceRight ρ_SUAV s s' =
          if s = s' then ((∑ l, F.jointProb l s : ℝ) : ℂ) else 0 := by
        intro s s'
        simp only [partialTraceRight, ρ_SUAV]
        rw [Fintype.sum_prod_type]
        by_cases hs : s = s'
        · subst hs; simp only [true_and, ite_true]
          have h1 : (∑ u : U, ∑ x : G.A × G.V, W0_s s u x x) = ∑ u : U, (W0_s s u).trace := rfl
          rw [h1, hW0_tr_sum]
        · simp [hs]
      rw [vc_ent_diag (fun s => ∑ l, F.jointProb l s) _ hdiag, Fin.sum_univ_two,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have h0 : ∑ l, F.jointProb l 0 = 1 - q := by
        have h := F.jointProb_sum_one
        simp only [Fin.sum_univ_two, Finset.sum_add_distrib] at h
        have hq_def : q = ∑ l, F.jointProb l 1 := rfl
        linarith
      rw [h0]; change Real.negMulLog (1 - q) + Real.negMulLog q = Real.negMulLog q + Real.negMulLog (1 - q)
      ring
    have hMI_S_exp : 0 ≤ vonNeumannEntropy (partialTraceRight ρ_SUAV) +
        vonNeumannEntropy (partialTraceLeft ρ_SUAV) - vonNeumannEntropy ρ_SUAV := hMI_S_nn
    rw [hE_S, hE_UAV, hE_SUAV] at hMI_S_exp
    -- (2) `S(S L_{≤i} AV) ≥ S(L_{≤i} AV)` via `vc_cq_cond_ent_nonneg`!
    let M_s : Fin 2 → Matrix ((ξ.Label i × U) × (G.A × G.V)) ((ξ.Label i × U) × (G.A × G.V)) ℂ :=
      fun s x y => if x.1 = y.1 then W1_s s x.1 x.2 y.2 else 0
    have hMs_psd : ∀ s, (M_s s).PosSemidef := fun s =>
      vc_block_psd (Equiv.refl _) (M_s s) (W1_s s) (hW1_psd s) (fun _ _ _ _ => rfl)
    have hMs_tr : ∑ s : Fin 2, (M_s s).trace = 1 := by
      have h1 : ∀ s, (M_s s).trace = ∑ k, (W1_s s k).trace := fun s =>
        vc_block_trace (Equiv.refl _) (M_s s) (W1_s s) (fun _ _ _ _ => rfl)
      simp_rw [h1]; exact hW1_tr_sum
    have hcond_nn := vc_cq_cond_ent_nonneg hSSA M_s hMs_psd hMs_tr
    have hE_Ms : ∀ s, vonNeumannEntropy (M_s s) = ∑ k, vonNeumannEntropy (W1_s s k) := fun s =>
      vc_ent_block' (Equiv.refl _) (M_s s) (W1_s s) (fun k => (hW1_psd s k).isHermitian)
        (fun _ _ _ _ => rfl)
    have hE_Msum : vonNeumannEntropy (∑ s : Fin 2, M_s s) =
        ∑ k, vonNeumannEntropy (W1_s 0 k + W1_s 1 k) := by
      apply vc_ent_block' (Equiv.refl _) _ (fun k => W1_s 0 k + W1_s 1 k)
        (fun k => ((hW1_psd 0 k).add (hW1_psd 1 k)).isHermitian)
      intro k v k' v'
      rw [Matrix.sum_apply, Fin.sum_univ_two]
      dsimp only [M_s, Equiv.refl_apply]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk]
    simp_rw [hE_Ms] at hcond_nn
    rw [hE_Msum] at hcond_nn
    -- Combine all 5 pieces by `linarith`!
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hI_B_eval
    rw [Fin.sum_univ_two] at hMI_S_exp hcond_nn
    linarith
  have hsum_cost := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_cost i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_cost
  change q * Ω.labelCostPlus ≤ ξ.labelCostPlus + (G.p : ℝ) * Real.binEntropy q at hsum_cost
  have hΩ_cost_le : Ω.labelCostPlus ≤ (ε₁ + (G.p : ℝ) * Real.binEntropy q) / q := by
    rw [le_div_iff₀ hq]; linarith
  linarith

end Corollary97

/-! ### Proposition 9.8 (Per-Pair Criterion) -/

section Proposition98

set_option maxHeartbeats 800000 in
/-- Proposition 9.8 (Per-pair criterion):
Let `ξ : HubLabelledTrial G` be any classical extension of `γ_{AV}` (no global extension to `X`
required), with `α^l = ξ_{A|l}`, `β^l = ξ_{V|l}`, and
`d_i = |I(L_i : B_i | L_{<i})_ω - I(L_i : B_i | L_{<i})_ξ|`.
For EVERY family `θ^l` of states on `A` attaining `P(H_A^+ | (α^l_{M_i})_i)` (which exists by
Lemma 9.4), letting `τ_{AV} = ∑_l p_l θ^l ⊗ β^l`:
1. `S(τ_{AV}) - S(γ_{AV}) ≥ ∑_l p_l [S(θ^l) - S(α^l)] - b_*(ξ) - ∑_i d_i`.
2. If moreover `ξ_{M_i N_i | l} = α^l_{M_i} ⊗ β^l_{N_i}` for every `i` and `l` with `p_l > 0`,
   then every `d_i = 0`, `τ_{B_i} = γ_{B_i}` for every `i`, and
   `log Z(J_+) ≥ log Z(J_-) - δ₀ - δ_⋆ - b_*(ξ)`. -/
theorem prop_9_8_proof (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (ξ : HubLabelledTrial G)
    (hext : ξ.unlabelledAV =
      partialTraceRight (assocMatrix (gibbsState (G.fullHamiltonian HAminus HV Hleaf)))) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γAV := ξ.unlabelledAV
    let d_err : Fin G.p → ℝ := fun i =>
      |cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
       cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l))|
    (∃ θ : ξ.L → Matrix G.A G.A ℂ,
      (∀ l, IsState (θ l)) ∧
      (∀ l i, G.traceToM i (θ l) = G.traceToM i (ξ.alpha l)) ∧
      (∀ l, vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re =
        constrainedFreeEntropy G HAplus (fun i => G.traceToM i (ξ.alpha l)))) ∧
    (∀ θ : ξ.L → Matrix G.A G.A ℂ,
      (∀ l, IsState (θ l)) →
      (∀ l i, G.traceToM i (θ l) = G.traceToM i (ξ.alpha l)) →
      (∀ l, vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re =
        constrainedFreeEntropy G HAplus (fun i => G.traceToM i (ξ.alpha l))) →
      let τAV := ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (θ l ⊗ₖ ξ.beta l)
      (vonNeumannEntropy τAV - vonNeumannEntropy γAV ≥
        (∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) - vonNeumannEntropy (ξ.alpha l))) -
        ξ.labelCostPlus - ∑ i : Fin G.p, d_err i) ∧
      ((∀ (i : Fin G.p) (l : ξ.L), 0 < ξ.prob l →
          G.traceAVToB i (ξ.branchAV l) = G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) →
        (∀ i : Fin G.p, d_err i = 0) ∧
        (∀ i : Fin G.p, G.traceAVToB i τAV = G.traceAVToB i γAV) ∧
        Real.log (gibbsPartition Jplus) ≥
          Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus)) := by
  dsimp only
  classical
  set Jplus := G.fullHamiltonian HAplus HV Hleaf
  set Jminus := G.fullHamiltonian HAminus HV Hleaf
  set γ := gibbsState Jminus
  set γAV := ξ.unlabelledAV
  set d_err : Fin G.p → ℝ := fun i =>
    |cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) -
     cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l))|
  have hα_st : ∀ l, IsState (ξ.alpha l) := fun l => vc_ptR_state (ξ.branchAV_state l)
  have hβ_st : ∀ l, IsState (ξ.beta l) := fun l => vc_ptL_state (ξ.branchAV_state l)
  constructor
  · -- Part 1: Existence of optimizers `θ` via Lemma 9.4
    have hex : ∀ l : ξ.L, ∃ θl : Matrix G.A G.A ℂ,
        IsState θl ∧
        (∀ i, G.traceToM i θl = G.traceToM i (ξ.alpha l)) ∧
        vonNeumannEntropy θl - (HAplus * θl).trace.re =
          constrainedFreeEntropy G HAplus (fun i => G.traceToM i (ξ.alpha l)) := fun l =>
      (lem_9_4_proof G HAplus hJp (fun i => G.traceToM i (ξ.alpha l))
        ⟨ξ.alpha l, hα_st l, fun _ => rfl⟩).1
    choose θ h1 h2 h3 using hex
    exact ⟨θ, h1, h2, h3⟩
  · -- Part 2: For any optimal `θ`
    intro θ hθ_st hθ_M hθ_opt
    set τAV := ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • (θ l ⊗ₖ ξ.beta l)
    have hτl : ∀ l, IsState (θ l ⊗ₖ ξ.beta l) := fun l => vc_kron_state (hθ_st l) (hβ_st l)
    have hτAV_st : IsState τAV := vc_mix_state ξ.prob ξ.prob_nonneg ξ.prob_sum_one _ hτl
    -- Part 2(a): Hub entropy inequality
    have h_ent : vonNeumannEntropy τAV - vonNeumannEntropy γAV ≥
        (∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) - vonNeumannEntropy (ξ.alpha l))) -
        ξ.labelCostPlus - ∑ i : Fin G.p, d_err i := by
      have c1 : ∑ i : Fin G.p, cqStepMI i ξ.prob (fun l => θ l ⊗ₖ ξ.beta l) =
          vonNeumannEntropy τAV - ∑ l, ξ.prob l * vonNeumannEntropy (θ l ⊗ₖ ξ.beta l) :=
        vc_chi_sum ξ.prob (fun l => θ l ⊗ₖ ξ.beta l) ξ.prob_nonneg ξ.prob_sum_one hτl
      have c2 : ∑ i : Fin G.p, cqStepMI i ξ.prob ξ.branchAV =
          vonNeumannEntropy γAV - ∑ l, ξ.prob l * vonNeumannEntropy (ξ.branchAV l) :=
        vc_chi_sum ξ.prob ξ.branchAV ξ.prob_nonneg ξ.prob_sum_one ξ.branchAV_state
      have hsubadd : ∑ l : ξ.L, ξ.prob l * vonNeumannEntropy (ξ.branchAV l) ≤
          ∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (ξ.alpha l) + vonNeumannEntropy (ξ.beta l)) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ξ.prob_nonneg l)
        have hmi := vc_mutualInfo_nonneg hSSA (ξ.branchAV_state l)
        unfold mutualInfo at hmi
        change 0 ≤ vonNeumannEntropy (ξ.alpha l) + vonNeumannEntropy (ξ.beta l) -
          vonNeumannEntropy (ξ.branchAV l) at hmi
        linarith
      have hkron_sum : ∑ l : ξ.L, ξ.prob l * vonNeumannEntropy (θ l ⊗ₖ ξ.beta l) =
          ∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) + vonNeumannEntropy (ξ.beta l)) :=
        Finset.sum_congr rfl fun l _ => by rw [vc_ent_kron (hθ_st l) (hβ_st l)]
      have hstep_le : ∀ i : Fin G.p,
          cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)) - d_err i ≤
            cqStepMI i ξ.prob (fun l => θ l ⊗ₖ ξ.beta l) := by
        intro i
        have hmono := vc_step_mono hSSA (vc_eBB G i) ξ.prob (fun l => θ l ⊗ₖ ξ.beta l)
          ξ.prob_nonneg ξ.prob_sum_one hτl i
        have hmg_eq : (fun l => vc_mg (vc_eBB G i) (θ l ⊗ₖ ξ.beta l)) =
            (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) := by
          funext l; rw [← vc_traceAVToB_eq, vc_traceAVToB_kron, hθ_M l i]
        rw [hmg_eq] at hmono
        have habs : cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)) -
            cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) ≤
            d_err i := by
          dsimp only [d_err]; rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_le i
      simp only [Finset.sum_sub_distrib] at hsum_step
      unfold HubLabelledTrial.labelCostPlus
      simp only [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib] at hsubadd hkron_sum ⊢
      linarith
    refine ⟨h_ent, ?_⟩
    -- Part 2(b): Exact-product corollary
    intro hprod
    have hd0 : ∀ i : Fin G.p, d_err i = 0 := by
      intro i
      dsimp only [d_err]
      have hceq : cqPrefixStep i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) =
          cqPrefixStep i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)) := by
        ext ⟨a, u, b⟩ ⟨a', u', b'⟩
        simp only [cqPrefixStep]
        split_ifs with h
        · refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with hl
          · rcases eq_or_lt_of_le (ξ.prob_nonneg l) with hp0 | hppos
            · rw [← hp0]; simp
            · rw [hprod i l hppos]
          · rfl
        · rfl
      have hmi_eq : cqStepMI i ξ.prob (fun l => G.traceToM i (ξ.alpha l) ⊗ₖ G.traceToN i (ξ.beta l)) =
          cqStepMI i ξ.prob (fun l => G.traceAVToB i (ξ.branchAV l)) := by
        unfold cqStepMI; rw [hceq]
      rw [hmi_eq, sub_self, abs_zero]
    have hB_eq : ∀ i : Fin G.p, G.traceAVToB i τAV = G.traceAVToB i γAV := by
      intro i
      rw [vc_traceAVToB_eq, vc_traceAVToB_eq]
      dsimp only [τAV, γAV, HubLabelledTrial.unlabelledAV]
      rw [vc_mg_sum, vc_mg_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← vc_traceAVToB_eq, ← vc_traceAVToB_eq, vc_traceAVToB_kron, hθ_M l i]
      rcases eq_or_lt_of_le (ξ.prob_nonneg l) with hp0 | hppos
      · rw [← hp0]; simp
      · rw [hprod i l hppos]
    refine ⟨hd0, hB_eq, ?_⟩
    -- Free-energy comparison via the star estimate and the SSA leaf chain on `γ`.
    have hJm_full : Jminus.IsHermitian := vc_full_herm G HAminus HV Hleaf hJm hHV hHl
    have hγ_st : IsState γ := (vc_gibbs_posDef_and_state Jminus hJm_full).2
    -- Prove the SSA leaf chain `S(γ) ≤ S(γAV) + ∑_i S(X_i | B_i)_γ`.
    have hchain : vonNeumannEntropy γ ≤ vonNeumannEntropy γAV +
        ∑ i : Fin G.p, condEntropy (G.traceAVXToLeaf i γ) := by
      -- Prove leaf chain by induction on `s : Finset (Fin G.p)` resetting `X_leaf` coordinates to `x0`
      let x0 : G.X := fun j => Classical.arbitrary (G.X_leaf j)
      let H := G.A × G.V
      let ρ0 : Matrix (H × G.X) (H × G.X) ℂ := assocMatrix γ
      have hρ0_st : IsState ρ0 := vc_submatrix_state (Equiv.prodAssoc G.A G.V G.X) hγ_st
      let RR (k : Fin G.p) (η : Matrix (H × G.X) (H × G.X) ℂ) : Matrix (H × G.X) (H × G.X) ℂ :=
        fun z z' => if z.2 k = x0 k ∧ z'.2 k = x0 k then
          ∑ t, η (z.1, vc_gl k t (fun j => z.2 j.1)) (z'.1, vc_gl k t (fun j => z'.2 j.1)) else 0
      let NN (k : Fin G.p) (η : Matrix (H × G.X) (H × G.X) ℂ) :=
        vc_mg ((Equiv.prodComm _ _).trans (vc_eR (β := G.X_leaf) H k)) η
      have hRR_ap : ∀ k η t w t' w',
          RR k η (vc_eR (β := G.X_leaf) H k (t, w)) (vc_eR (β := G.X_leaf) H k (t', w')) =
            if t = t' then (if t = x0 k then NN k η else 0) w w' else 0 := by
        intro k η t w t' w'
        have h1 : RR k η (vc_eR (β := G.X_leaf) H k (t, w)) (vc_eR (β := G.X_leaf) H k (t', w')) =
            if vc_gl k t w.2 k = x0 k ∧ vc_gl k t' w'.2 k = x0 k then
              ∑ s, η (w.1, vc_gl k s (fun j => vc_gl k t w.2 j.1))
                (w'.1, vc_gl k s (fun j => vc_gl k t' w'.2 j.1)) else 0 := rfl
        rw [h1]; simp only [vc_gl_self, vc_gl_res]
        by_cases ht : t = x0 k
        · by_cases ht' : t' = x0 k
          · rw [if_pos ⟨ht, ht'⟩, if_pos (ht.trans ht'.symm), if_pos ht]; rfl
          · rw [if_neg (fun h => ht' h.2), if_neg (fun h : t = t' => ht' (h ▸ ht))]
        · rw [if_neg (fun h => ht h.1), if_neg ht]; simp
      have hNN_st : ∀ k {η}, IsState η → IsState (NN k η) := fun k _ hη => vc_mg_state _ hη
      have hRR_st : ∀ k {η}, IsState η → IsState (RR k η) := by
        intro k η hη
        refine ⟨vc_block_psd (vc_eR H k) _ (fun t => if t = x0 k then NN k η else 0)
          (fun t => by split_ifs; exact (hNN_st k hη).1; exact Matrix.PosSemidef.zero)
          (fun t w t' w' => hRR_ap k η t w t' w'), ?_⟩
        rw [vc_block_trace (vc_eR H k) _ (fun t => if t = x0 k then NN k η else 0)
          (fun t w t' w' => hRR_ap k η t w t' w'), Finset.sum_eq_single (x0 k)]
        · simp only [ite_true]; exact (hNN_st k hη).2
        · intro c _ hc; simp [hc]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hRR_ent : ∀ k {η}, IsState η → vonNeumannEntropy (RR k η) = vonNeumannEntropy (NN k η) := by
        intro k η hη
        rw [vc_ent_block' (vc_eR H k) _ (fun t => if t = x0 k then NN k η else 0)
          (fun t => by split_ifs; exact (hNN_st k hη).1.isHermitian; exact Matrix.isHermitian_zero)
          (fun t w t' w' => hRR_ap k η t w t' w'), Finset.sum_eq_single (x0 k)]
        · simp only [ite_true]
        · intro c _ hc; simp only [hc, ite_false]; exact vc_ent_zero
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hsum_reset : ∀ {J : Type} [Fintype J] [DecidableEq J] {β : J → Type}
          [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] (k : J) (c : β k) (g : (∀ j, β j) → ℂ),
          ∑ o : ∀ j, β j, (if o k = c then ∑ t, g (vc_gl k t (fun j => o j.1)) else 0) = ∑ o, g o := by
        intro J _ _ β _ _ k c g
        rw [vc_sum_gl k, vc_sum_gl k]; simp only [vc_gl_self, vc_gl_res]
        rw [Finset.sum_eq_single c]
        · simp only [ite_true]; exact Finset.sum_comm
        · intro b _ hb; simp [hb]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      have hRR_ptR : ∀ k η, partialTraceRight (RR k η) = partialTraceRight η := by
        intro k η; ext a a'
        have := hsum_reset k (x0 k) (fun x => η (a, x) (a', x))
        rw [partialTraceRight, partialTraceRight, ← this]
        exact Finset.sum_congr rfl fun x _ => by simp only [RR, and_self]
      let eL (i : Fin G.p) : (G.X_leaf i × G.B i) ×
          ((vc_OM G i × vc_ON G i) × (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j.1)) ≃ H × G.X :=
        { toFun := fun x => (vc_eBB G i (x.1.2, x.2.1), vc_gl i x.1.1 x.2.2)
          invFun := fun z => ((z.2 i, ((vc_eBB G i).symm z.1).1),
            (((vc_eBB G i).symm z.1).2, fun j => z.2 j.1))
          left_inv := fun ⟨⟨t, b0⟩, ⟨d, o⟩⟩ => by simp only [vc_gl_self, vc_gl_res, Equiv.symm_apply_apply]
          right_inv := fun ⟨h, f⟩ => by simp only [vc_gl_eta, Prod.mk.eta, Equiv.apply_symm_apply] }
      let leaf (i : Fin G.p) (η : Matrix (H × G.X) (H × G.X) ℂ) : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
        fun x y => ∑ d, ∑ o, η (vc_eBB G i (x.2, d), vc_gl i x.1 o) (vc_eBB G i (y.2, d), vc_gl i y.1 o)
      have hRR_leaf : ∀ k i (hik : i ≠ k) η, leaf i (RR k η) = leaf i η := by
        intro k i hik η; ext x y; dsimp only [leaf]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hs := hsum_reset (β := fun j : {j : Fin G.p // j ≠ i} => G.X_leaf j.1) ⟨k, hik.symm⟩ (x0 k)
          (fun o => η (vc_eBB G i (x.2, d), vc_gl i x.1 o) (vc_eBB G i (y.2, d), vc_gl i y.1 o))
        rw [← hs]; refine Finset.sum_congr rfl fun o _ => ?_
        have hg : ∀ (m : G.X_leaf i) (t : G.X_leaf k),
            vc_gl k t (fun j => vc_gl i m o j.1) =
              vc_gl i m (vc_gl (β := fun j : {j : Fin G.p // j ≠ i} => G.X_leaf j.1)
                ⟨k, hik.symm⟩ t (fun j => o j.1)) := by
          intro m t; funext j
          by_cases hj : j = k
          · subst hj; rw [vc_gl_self, vc_gl_ne i _ _ hik.symm]
            exact (vc_gl_self (β := fun j : {j : Fin G.p // j ≠ i} => G.X_leaf j.1) ⟨j, hik.symm⟩ t _).symm
          · rw [vc_gl_ne k _ _ hj]
            by_cases hji : j = i
            · subst hji; rw [vc_gl_self, vc_gl_self]
            · rw [vc_gl_ne i _ _ hji, vc_gl_ne i _ _ hji]
              exact (vc_gl_ne (β := fun j : {j : Fin G.p // j ≠ i} => G.X_leaf j.1) ⟨k, hik.symm⟩ t
                (fun j1 => o j1.1) (j := ⟨j, hji⟩) (fun h => hj (congrArg Subtype.val h))).symm
        simp only [RR, hg, vc_gl_ne i _ _ hik.symm, and_self]
      have hstep : ∀ k {η}, IsState η →
          vonNeumannEntropy η ≤ vonNeumannEntropy (RR k η) + condEntropy (leaf k η) := by
        intro k η hη
        have hs := vc_ssa_mg hSSA ((Equiv.prodAssoc _ _ _).symm.trans (eL k)) η hη
        let e' : G.B k × ((vc_OM G k × vc_ON G k) × (∀ j : {j : Fin G.p // j ≠ k}, G.X_leaf j.1)) ≃
            H × (∀ j : {j : Fin G.p // j ≠ k}, G.X_leaf j.1) :=
          (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (vc_eBB G k) (Equiv.refl _))
        have t1 : vonNeumannEntropy (fun x y : G.X_leaf k × G.B k =>
            ∑ c, η (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (x.1, x.2, c))
              (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (y.1, y.2, c))) =
            vonNeumannEntropy (leaf k η) := by congr 1; ext x y; rw [Fintype.sum_prod_type]; rfl
        have t2 : vonNeumannEntropy (fun x y : G.B k × ((vc_OM G k × vc_ON G k) ×
              (∀ j : {j : Fin G.p // j ≠ k}, G.X_leaf j.1)) =>
            ∑ a, η (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (a, x))
              (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (a, y))) =
            vonNeumannEntropy (NN k η) := by
          rw [← vc_ent_submatrix e' (NN k η) (hNN_st k hη).1.isHermitian]; rfl
        have t3 : vonNeumannEntropy (fun x y : G.B k =>
            ∑ c, ∑ a, η (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (a, x, c))
              (((Equiv.prodAssoc _ _ _).symm.trans (eL k)) (a, y, c))) =
            vonNeumannEntropy (partialTraceLeft (leaf k η)) := by
          congr 1; ext x y; rw [partialTraceLeft, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Fintype.sum_prod_type]; rfl
        rw [t1, t2, t3] at hs; rw [hRR_ent k hη, condEntropy]; linarith
      have haux : ∀ s : Finset (Fin G.p), ∃ ρ' : Matrix (H × G.X) (H × G.X) ℂ, IsState ρ' ∧
          partialTraceRight ρ' = partialTraceRight ρ0 ∧
          (∀ i, i ∉ s → leaf i ρ' = leaf i ρ0) ∧
          (∀ i ∈ s, ∀ z z', (z.2 i ≠ x0 i ∨ z'.2 i ≠ x0 i) → ρ' z z' = 0) ∧
          vonNeumannEntropy ρ0 ≤ vonNeumannEntropy ρ' + ∑ i ∈ s, condEntropy (leaf i ρ0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨ρ0, hρ0_st, rfl, fun _ _ => rfl, by simp, by simp⟩
        | insert k s hk ih =>
          obtain ⟨ρ', h1, h2, h3, h4, h5⟩ := ih
          refine ⟨RR k ρ', hRR_st k h1, (hRR_ptR k ρ').trans h2, ?_, ?_, ?_⟩
          · intro i hi; rw [Finset.mem_insert, not_or] at hi
            rw [hRR_leaf k i hi.1 ρ', h3 i hi.2]
          · intro i hi z z' hz
            by_cases hik : i = k
            · subst hik; dsimp only [RR]; rw [if_neg]; rintro ⟨a1, a2⟩; rcases hz with hz | hz <;> tauto
            · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
              dsimp only [RR]; split_ifs
              · refine Finset.sum_eq_zero fun t _ => h4 i his _ _ ?_
                simp only [vc_gl_ne k t _ hik]; exact hz
              · rfl
          · have := hstep k h1; rw [h3 k hk] at this; rw [Finset.sum_insert hk]; linarith
      obtain ⟨ρ', h1, h2, -, h4, h5⟩ := haux Finset.univ
      have hz : ∀ z z', (z.2 ≠ x0 ∨ z'.2 ≠ x0) → ρ' z z' = 0 := by
        intro z z' hzz; rcases hzz with hzz | hzz
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz; exact h4 i (Finset.mem_univ i) z z' (Or.inl hi)
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz; exact h4 i (Finset.mem_univ i) z z' (Or.inr hi)
      have hpt : ∀ a a', partialTraceRight ρ' a a' = ρ' (a, x0) (a', x0) := by
        intro a a'; unfold partialTraceRight; rw [Finset.sum_eq_single x0]
        · intro x _ hx; exact hz _ _ (Or.inl hx)
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have he : vonNeumannEntropy ρ' = vonNeumannEntropy (partialTraceRight ρ') := by
        rw [vc_ent_block' (Equiv.prodComm _ _) ρ'
          (fun x => if x = x0 then partialTraceRight ρ' else 0)]
        · rw [Finset.sum_eq_single x0]
          · simp only [ite_true]
          · intro x _ hx; simp only [hx, ite_false]; exact vc_ent_zero
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro x; by_cases hx : x = x0
          · simp only [hx, ite_true]; exact (vc_ptR_state h1).1.isHermitian
          · simp only [hx, ite_false]; exact Matrix.isHermitian_zero
        · intro x a x' a'; change ρ' (a, x) (a', x') = _
          by_cases hx : x = x0
          · by_cases hx' : x' = x0
            · subst hx; subst hx'; simp only [ite_true]; exact (hpt a a').symm
            · rw [hz _ _ (Or.inr hx'), if_neg (fun h : x = x' => hx' (h ▸ hx))]
          · rw [hz _ _ (Or.inl hx), if_neg hx]; simp
      have hE0 : vonNeumannEntropy ρ0 = vonNeumannEntropy γ :=
        vc_ent_submatrix (Equiv.prodAssoc G.A G.V G.X) γ hγ_st.1.isHermitian
      have hlf : ∀ i, leaf i ρ0 = G.traceAVXToLeaf i γ := fun i => by
        ext x y; simp only [leaf, ρ0, assocMatrix, VariationalGeometry.traceAVXToLeaf,
          Fintype.sum_prod_type]; rfl
      rw [he, h2, hE0] at h5
      simp_rw [hlf] at h5
      have hγAV : partialTraceRight ρ0 = γAV := hext.symm
      rw [hγAV] at h5; exact h5
    -- Apply `hStar` to `τAV` and `leaves i := G.traceAVXToLeaf i γ`
    have hleaves_st : ∀ i, IsState (G.traceAVXToLeaf i γ) := by
      intro i
      let eL : (G.X_leaf i × G.B i) ×
          ((vc_OM G i × vc_ON G i) × (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j.1)) ≃
          (G.A × G.V) × G.X :=
        { toFun := fun x => (vc_eBB G i (x.1.2, x.2.1), vc_gl i x.1.1 x.2.2)
          invFun := fun z => ((z.2 i, ((vc_eBB G i).symm z.1).1),
            (((vc_eBB G i).symm z.1).2, fun j => z.2 j.1))
          left_inv := fun ⟨⟨t, b0⟩, ⟨d, o⟩⟩ => by simp only [vc_gl_self, vc_gl_res, Equiv.symm_apply_apply]
          right_inv := fun ⟨h, f⟩ => by simp only [vc_gl_eta, Prod.mk.eta, Equiv.apply_symm_apply] }
      have heq : G.traceAVXToLeaf i γ = vc_mg eL (assocMatrix γ) := by
        ext x y; simp only [VariationalGeometry.traceAVXToLeaf, vc_mg, assocMatrix,
          Fintype.sum_prod_type]; rfl
      rw [heq]; exact vc_mg_state eL (vc_submatrix_state (Equiv.prodAssoc G.A G.V G.X) hγ_st)
    have hleaves_ptL : ∀ i, partialTraceLeft (G.traceAVXToLeaf i γ) = G.traceAVToB i τAV := by
      intro i; rw [hB_eq i, hext]
      ext x y
      simp only [partialTraceLeft, VariationalGeometry.traceAVXToLeaf, VariationalGeometry.traceAVToB,
        partialTraceRight, assocMatrix]
      have hX : ∀ (rA : G.A_rest) (oM : ∀ j : {j : Fin G.p // j ≠ i}, G.M j)
          (rV : G.V_rest) (oN : ∀ j : {j : Fin G.p // j ≠ i}, G.N j),
          (∑ m : G.X_leaf i, ∑ oX : ∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j,
            γ ((rA, fun j => if h : j = i then h ▸ x.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ x.2 else oN ⟨j, h⟩),
               vc_gl i m oX)
              ((rA, fun j => if h : j = i then h ▸ y.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ y.2 else oN ⟨j, h⟩),
               vc_gl i m oX)) =
          ∑ z : G.X,
            γ ((rA, fun j => if h : j = i then h ▸ x.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ x.2 else oN ⟨j, h⟩), z)
              ((rA, fun j => if h : j = i then h ▸ y.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ y.2 else oN ⟨j, h⟩), z) :=
        fun rA oM rV oN => (vc_sum_gl (β := G.X_leaf) i (fun z =>
            γ ((rA, fun j => if h : j = i then h ▸ x.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ x.2 else oN ⟨j, h⟩), z)
              ((rA, fun j => if h : j = i then h ▸ y.1 else oM ⟨j, h⟩),
               (rV, fun j => if h : j = i then h ▸ y.2 else oN ⟨j, h⟩), z))).symm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rA _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun oM _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rV _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun oN _ => ?_
      exact hX rA oM rV oN
    have hstar_ineq := hStar τAV (fun i => G.traceAVXToLeaf i γ) hτAV_st hleaves_st hleaves_ptL
    -- Energy decomposition of `Jminus` on `γ`
    have htr_Jm : (Jminus * γ).trace.re =
        (HAminus * partialTraceRight γAV).trace.re +
        (HV * partialTraceLeft γAV).trace.re +
        ∑ i, (Hleaf i * G.traceAVXToLeaf i γ).trace.re := by
      have h1 : (G.embedA HAminus * γ).trace = (HAminus * partialTraceRight γAV).trace := by
        rw [hext, vc_mg_trace_mul (Equiv.refl (G.A × (G.V × G.X))) HAminus (G.embedA HAminus) γ]
        · congr 2; ext a b; rw [vc_mg, Fintype.sum_prod_type]; rfl
        · intro a d b d'
          change (HAminus ⊗ₖ (1 : Matrix (G.V × G.X) (G.V × G.X) ℂ)) (a, d) (b, d') = _
          rw [kronecker_apply, Matrix.one_apply]; simp
      have h2 : (G.embedV HV * γ).trace = (HV * partialTraceLeft γAV).trace := by
        let e : G.V × (G.A × G.X) ≃ G.A × G.V × G.X :=
          { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2)
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [hext, vc_mg_trace_mul e HV (G.embedV HV) γ]
        · congr 2; ext a b; rw [vc_mg, Fintype.sum_prod_type]; rfl
        · rintro v ⟨a, x⟩ v' ⟨a', x'⟩
          change ((1 : Matrix G.A G.A ℂ) ⊗ₖ (HV ⊗ₖ (1 : Matrix G.X G.X ℂ))) (a, v, x) (a', v', x') = _
          rw [kronecker_apply, kronecker_apply, Matrix.one_apply, Matrix.one_apply]
          by_cases h : a = a' <;> by_cases h' : x = x' <;> simp [h, h']
      have h3 : ∀ i, (G.embedLeaf i (Hleaf i) * γ).trace = (Hleaf i * G.traceAVXToLeaf i γ).trace := by
        classical
        intro i
        let eL : (G.X_leaf i × G.B i) ×
            ((vc_OM G i × vc_ON G i) × (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j.1)) ≃
            G.A × G.V × G.X :=
          ({ toFun := fun x => (vc_eBB G i (x.1.2, x.2.1), vc_gl i x.1.1 x.2.2)
             invFun := fun z => ((z.2 i, ((vc_eBB G i).symm z.1).1),
               (((vc_eBB G i).symm z.1).2, fun j => z.2 j.1))
             left_inv := fun ⟨⟨t, b0⟩, ⟨d, o⟩⟩ => by simp only [vc_gl_self, vc_gl_res, Equiv.symm_apply_apply]
             right_inv := fun ⟨h, f⟩ => by simp only [vc_gl_eta, Prod.mk.eta, Equiv.apply_symm_apply] } :
            _ ≃ (G.A × G.V) × G.X).trans (Equiv.prodAssoc G.A G.V G.X)
        rw [vc_mg_trace_mul eL (Hleaf i) (G.embedLeaf i (Hleaf i)) γ]
        · congr 2; ext x y
          simp only [vc_mg, VariationalGeometry.traceAVXToLeaf, Fintype.sum_prod_type]; rfl
        · rintro ⟨t, m, v⟩ ⟨⟨⟨rA, oM⟩, ⟨rV, oN⟩⟩, oX⟩ ⟨t', m', v'⟩ ⟨⟨⟨rA', oM'⟩, ⟨rV', oN'⟩⟩, oX'⟩
          change (if rA = rA' ∧ (∀ j, j ≠ i → vc_gl i m oM j = vc_gl i m' oM' j) ∧ rV = rV' ∧
              (∀ j, j ≠ i → vc_gl i v oN j = vc_gl i v' oN' j) ∧
              (∀ j, j ≠ i → vc_gl i t oX j = vc_gl i t' oX' j) then
              Hleaf i (vc_gl i t oX i, vc_gl i m oM i, vc_gl i v oN i)
                      (vc_gl i t' oX' i, vc_gl i m' oM' i, vc_gl i v' oN' i) else 0) = _
          simp only [vc_gl_ne_iff, vc_gl_self, Prod.mk.injEq, and_assoc]
      unfold Jminus VariationalGeometry.fullHamiltonian
      rw [add_mul, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum,
        h1, h2, Complex.add_re, Complex.add_re, Complex.re_sum]
      simp only [h3]
    -- Marginals of `τAV` and `γAV` + Lemma 9.4 monotonicity
    have hτ_A : partialTraceRight τAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • θ l := by
      ext a a'; simp only [τAV, partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      have h := congrArg (fun M => M a a') (vc_ptR_kron (θ l) (ξ.beta l) (hβ_st l).2)
      simpa [partialTraceRight] using congrArg (((ξ.prob l : ℝ) : ℂ) * ·) h
    have hτ_V : partialTraceLeft τAV = partialTraceLeft γAV := by
      have h1 : partialTraceLeft τAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.beta l := by
        ext v v'; simp only [τAV, partialTraceLeft, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
        have h := congrArg (fun M => M v v') (vc_ptL_kron (θ l) (ξ.beta l) (hθ_st l).2)
        simpa [partialTraceLeft] using congrArg (((ξ.prob l : ℝ) : ℂ) * ·) h
      have h2 : partialTraceLeft γAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.beta l := by
        ext v v'; simp only [γAV, HubLabelledTrial.unlabelledAV, HubLabelledTrial.beta, partialTraceLeft,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      rw [h1, h2]
    have hγ_A : partialTraceRight γAV = ∑ l : ξ.L, ((ξ.prob l : ℝ) : ℂ) • ξ.alpha l := by
      ext a a'; simp only [γAV, HubLabelledTrial.unlabelledAV, HubLabelledTrial.alpha, partialTraceRight,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have h94_sum :
        (∑ l : ξ.L, ξ.prob l * (vonNeumannEntropy (θ l) - vonNeumannEntropy (ξ.alpha l))) -
          (HAplus * partialTraceRight τAV).trace.re +
          (HAminus * partialTraceRight γAV).trace.re ≥ -δ₀ := by
      rw [hτ_A, hγ_A, vc_trace_mix, vc_trace_mix]
      have hpt : ∀ l : ξ.L,
          vonNeumannEntropy (θ l) - (HAplus * θ l).trace.re ≥
          vonNeumannEntropy (ξ.alpha l) - (HAminus * ξ.alpha l).trace.re - δ₀ := by
        intro l
        have hmono := lem_9_4_mono_proof G HAplus HAminus hJp hJm δ₀ hAssump
          (fun i => G.traceToM i (ξ.alpha l)) ⟨ξ.alpha l, hα_st l, fun _ => rfl⟩
        have hle : vonNeumannEntropy (ξ.alpha l) - (HAminus * ξ.alpha l).trace.re ≤
            constrainedFreeEntropy G HAminus (fun i => G.traceToM i (ξ.alpha l)) := by
          unfold constrainedFreeEntropy
          apply le_csSup
          · refine ⟨Real.log (gibbsPartition HAminus), ?_⟩
            rintro r ⟨η, hη, -, rfl⟩; exact (gibbs_variational_identity HAminus η hJm hη).2
          · exact ⟨ξ.alpha l, hα_st l, fun _ => rfl, rfl⟩
        linarith [hθ_opt l]
      have hweighted := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt l) (ξ.prob_nonneg l)
      have hsum1 : ∑ l : ξ.L, ξ.prob l * δ₀ = δ₀ := by
        rw [← Finset.sum_mul, ξ.prob_sum_one, one_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hweighted ⊢
      linarith
    have hgibbs := (gibbs_variational_identity Jminus γ hJm_full hγ_st).1
    have hrel0 : quantumRelativeEntropy γ (gibbsState Jminus) = 0 := by
      unfold quantumRelativeEntropy; simp [γ]
    rw [hrel0, sub_zero] at hgibbs
    have hsum_d0 : ∑ i : Fin G.p, d_err i = 0 := Finset.sum_eq_zero fun i _ => hd0 i
    rw [hsum_d0, sub_zero] at h_ent
    rw [hτ_V] at hstar_ineq
    linarith

end Proposition98

end ThermalTriviality
