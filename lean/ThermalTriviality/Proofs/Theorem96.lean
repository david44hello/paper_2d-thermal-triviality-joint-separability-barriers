-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Proofs.WitnessAndDuality

/-!
# Theorem 9.6 (Variational Comparison)

Proves **Theorem 9.6 (`thm:bar-variational`)** under both prefix condition `(P)` (`b₀ = b^+(Ω)`)
and strong prefix condition `(P')` (`b₀ = b(Ω)`), using Lemma 9.4 (`lem_9_4`, `lem_9_4_mono`),
the Gibbs variational identity (`gibbs_variational_identity`), the star MED estimate
`StarMEDEstimate` (`[GoI, Prop 4.3]`), and `StrongSubadditivityInput` (Lieb–Ruskai SSA).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-! ### Auxiliary lemmas: entropy of diagonalized and block matrices -/

section Aux

variable {n m K C D P T : Type*}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype K] [DecidableEq K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
  [Fintype T] [DecidableEq T]

private lemma ent_of_charpoly (A : Matrix n n ℂ) (hA : A.IsHermitian) (d : m → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  have h1 : A.charpoly.roots
      = Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val :=
    hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly.roots
      = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [h, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h3 := h1.symm.trans h2
  have h4 := congrArg (fun s : Multiset ℂ => (s.map (fun z : ℂ => Real.negMulLog z.re)).sum) h3
  rw [vonNeumannEntropy, dif_pos hA]
  simp only [Multiset.map_map] at h4
  exact h4

private lemma ent_submatrix (e : m ≃ n) (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    vonNeumannEntropy (A.submatrix e e) = vonNeumannEntropy A := by
  have h : (A.submatrix e e).charpoly = A.charpoly := by
    have := Matrix.charpoly_reindex e.symm A
    simpa [Matrix.reindex_apply] using this
  rw [ent_of_charpoly (A.submatrix e e) (hA.submatrix e) hA.eigenvalues
    (by rw [h]; exact hA.charpoly_eq)]
  rw [vonNeumannEntropy, dif_pos hA]

private lemma ent_conj (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (d : n → ℝ)
    (h : A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  apply ent_of_charpoly A hA
  rw [h, Matrix.charpoly_mul_comm, ← mul_assoc, hU', one_mul, Matrix.charpoly_diagonal]

private lemma spec_ex (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this

private lemma ent_block (M : K → Matrix C C ℂ) (hM : ∀ k, (M k).IsHermitian) :
    vonNeumannEntropy (blockDiagonal M) = ∑ k, vonNeumannEntropy (M k) := by
  choose U hU hUM using fun k => spec_ex (M k) (hM k)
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
  rw [ent_conj _ hH _ h1 _ h2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vonNeumannEntropy, dif_pos (hM k)]

private lemma block_eq (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X = (blockDiagonal M).submatrix ((e.symm.trans (Equiv.prodComm K C)))
      ((e.symm.trans (Equiv.prodComm K C))) := by
  ext x y
  obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨k', c'⟩, rfl⟩ := e.surjective y
  rw [h]
  simp [blockDiagonal_apply]

private lemma ent_block' (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).IsHermitian)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    vonNeumannEntropy X = ∑ k, vonNeumannEntropy (M k) := by
  have hH : (blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg _ (funext fun k => hM k)
  rw [block_eq e X M h, ent_submatrix _ _ hH, ent_block M hM]

private lemma block_psd (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (hM : ∀ k, (M k).PosSemidef)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.PosSemidef := by
  rw [block_eq e X M h]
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

private lemma block_trace (e : K × C ≃ T) (X : Matrix T T ℂ) (M : K → Matrix C C ℂ)
    (h : ∀ k c k' c', X (e (k, c)) (e (k', c')) = if k = k' then M k c c' else 0) :
    X.trace = ∑ k, (M k).trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [h]

private lemma ent_diag (q : K → ℝ) (X : Matrix K K ℂ)
    (h : ∀ a b, X a b = if a = b then ((q a : ℝ) : ℂ) else 0) :
    vonNeumannEntropy X = ∑ k, Real.negMulLog (q k) := by
  have hX : X = diagonal (fun k => ((q k : ℝ) : ℂ)) := by
    ext a b; rw [h, diagonal_apply]
  have hH : X.IsHermitian := by
    rw [hX]
    unfold Matrix.IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
    ext k
    simp
  exact ent_conj X hH 1 (by simp) q (by simp [hX])

private lemma ent_zero : vonNeumannEntropy (0 : Matrix K K ℂ) = 0 := by
  rw [ent_diag (fun _ => 0) (0 : Matrix K K ℂ) (by simp)]
  simp

private lemma eig_sum {σ : Matrix C C ℂ} (hσ : IsState σ) :
    ∑ c, hσ.1.isHermitian.eigenvalues c = 1 := by
  have h : σ.trace = ∑ c, ((hσ.1.isHermitian.eigenvalues c : ℝ) : ℂ) :=
    hσ.1.isHermitian.trace_eq_sum_eigenvalues
  have h' := congrArg Complex.re (hσ.2.symm.trans h)
  rw [Complex.re_sum] at h'
  simp only [Complex.ofReal_re, Complex.one_re] at h'
  exact h'.symm

private lemma smul_herm (p : ℝ) {σ : Matrix C C ℂ} (hσ : σ.IsHermitian) :
    (((p : ℝ) : ℂ) • σ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hσ.eq]
  simp

private lemma ent_smul (p : ℝ) {σ : Matrix C C ℂ} (hσ : IsState σ) :
    vonNeumannEntropy (((p : ℝ) : ℂ) • σ) = Real.negMulLog p + p * vonNeumannEntropy σ := by
  have hH := hσ.1.isHermitian
  obtain ⟨U, hU, hUσ⟩ := spec_ex σ hH
  have h2 : ((p : ℝ) : ℂ) • σ
      = U * diagonal (fun i => ((p * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hUσ]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [ent_conj _ (smul_herm p hH) U hU _ h2, vonNeumannEntropy, dif_pos hH]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [eig_sum hσ, one_mul]

private lemma kron_spec {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ U : Matrix (n × m) (n × m) ℂ, U * Uᴴ = 1 ∧
      A ⊗ₖ B = U * diagonal
        (fun i => ((hA.eigenvalues i.1 * hB.eigenvalues i.2 : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨U, hU, hUA⟩ := spec_ex A hA
  obtain ⟨V, hV, hVB⟩ := spec_ex B hB
  refine ⟨U ⊗ₖ V, ?_, ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  · conv_lhs => rw [hUA, hVB]
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
      conjTranspose_kronecker]
    simp

private lemma kron_state {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsState A) (hB : IsState B) : IsState (A ⊗ₖ B) := by
  constructor
  · obtain ⟨U, -, h⟩ := kron_spec hA.1.isHermitian hB.1.isHermitian
    rw [h]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    have := mul_nonneg (hA.1.eigenvalues_nonneg i.1) (hB.1.eigenvalues_nonneg i.2)
    exact Complex.zero_le_real.mpr this
  · rw [trace_kronecker, hA.2, hB.2, one_mul]

private lemma ent_kron {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsState A) (hB : IsState B) :
    vonNeumannEntropy (A ⊗ₖ B) = vonNeumannEntropy A + vonNeumannEntropy B := by
  obtain ⟨U, hU, h⟩ := kron_spec hA.1.isHermitian hB.1.isHermitian
  rw [ent_conj _ (kron_state hA hB).1.isHermitian U hU _ h, Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [eig_sum hA, eig_sum hB, one_mul, one_mul]
  conv_rhs => rw [vonNeumannEntropy, dif_pos hA.1.isHermitian, vonNeumannEntropy,
    dif_pos hB.1.isHermitian]

/-! ### Marginals along a splitting of the index type -/

private def mg (e : P × D ≃ T) (ρ : Matrix T T ℂ) : Matrix P P ℂ :=
  fun a b => ∑ d, ρ (e (a, d)) (e (b, d))

private lemma mg_psd (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : ρ.PosSemidef) :
    (mg e ρ).PosSemidef := by
  have : mg e ρ = ∑ d, ρ.submatrix (fun a => e (a, d)) (fun a => e (a, d)) := by
    ext a b
    simp [mg, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun d _ => h.submatrix _

private lemma mg_trace (e : P × D ≃ T) (ρ : Matrix T T ℂ) : (mg e ρ).trace = ρ.trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma mg_state (e : P × D ≃ T) {ρ : Matrix T T ℂ} (h : IsState ρ) :
    IsState (mg e ρ) := ⟨mg_psd e h.1, by rw [mg_trace, h.2]⟩

private lemma mg_sum {I : Type*} (e : P × D ≃ T) (s : Finset I) (c : I → ℂ)
    (ρ : I → Matrix T T ℂ) :
    mg e (∑ l ∈ s, c l • ρ l) = ∑ l ∈ s, c l • mg e (ρ l) := by
  ext a b
  simp only [mg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma mg_trace_mul (e : P × D ≃ T) (O : Matrix P P ℂ) (E ρ : Matrix T T ℂ)
    (hE : ∀ a d b d', E (e (a, d)) (e (b, d')) = if d = d' then O a b else 0) :
    (E * ρ).trace = (O * mg e ρ).trace := by
  unfold Matrix.trace
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diag_apply, mul_apply, mg, Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  have h : ∀ d, ∑ t, E (e (a, d)) t * ρ t (e (a, d))
      = ∑ b, O a b * ρ (e (b, d)) (e (a, d)) := by
    intro d
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hE]
  exact Finset.sum_congr rfl fun d _ => h d

private lemma mix_state {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ l, 0 ≤ p l)
    (h1 : ∑ l, p l = 1) (σ : I → Matrix C C ℂ) (hσ : ∀ l, IsState (σ l)) :
    IsState (∑ l, ((p l : ℝ) : ℂ) • σ l) := by
  constructor
  · refine Matrix.posSemidef_sum _ fun l _ => (hσ l).1.smul ?_
    exact_mod_cast hp l
  · simp only [Matrix.trace_sum, Matrix.trace_smul, (hσ _).2, smul_eq_mul, mul_one]
    exact_mod_cast h1

end Aux

private lemma ssa_mg (hSSA : StrongSubadditivityInput) {α β γ T : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype T] [DecidableEq T] (e : α × β × γ ≃ T) (ρ : Matrix T T ℂ) (hρ : IsState ρ) :
    0 ≤ vonNeumannEntropy (fun x y : α × β => ∑ c, ρ (e (x.1, x.2, c)) (e (y.1, y.2, c))) +
      vonNeumannEntropy (fun x y : β × γ => ∑ a, ρ (e (a, x)) (e (a, y))) -
      vonNeumannEntropy (fun x y : β => ∑ c, ∑ a, ρ (e (a, x, c)) (e (a, y, c))) -
      vonNeumannEntropy ρ := by
  have hs : IsState (ρ.submatrix e e) := by
    refine ⟨hρ.1.submatrix e, ?_⟩
    rw [← hρ.2]
    unfold Matrix.trace
    rw [← e.sum_comp]
    rfl
  have h := hSSA.ssa (ρ.submatrix e e) hs
  unfold condMutualInfo at h
  rw [ent_submatrix e ρ hρ.1.isHermitian] at h
  exact h

/-! ### Classical-quantum families, organised by fibres of label maps -/

section CQ

variable {n : ℕ} {Label : Fin n → Type} [∀ j, Fintype (Label j)] [∀ j, DecidableEq (Label j)]
  {C : Type} [Fintype C] [DecidableEq C]

private def ww (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)
    (s : Finset (∀ j, Label j)) : Matrix C C ℂ :=
  ∑ l ∈ s, ((prob l : ℝ) : ℂ) • σ l

private noncomputable def phi (M : Matrix C C ℂ) : ℝ :=
  vonNeumannEntropy M - Real.negMulLog M.trace.re

private lemma phi_zero : phi (0 : Matrix C C ℂ) = 0 := by
  simp [phi, ent_zero]

private def fib (k : ℕ) (l : ∀ j, Label j) : Finset (∀ j, Label j) :=
  Finset.univ.filter (fun l' => ∀ j : Fin n, j.val < k → l' j = l j)

private noncomputable def FF (prob : (∀ j, Label j) → ℝ)
    (σ : (∀ j, Label j) → Matrix C C ℂ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.image (fib (Label := Label) k), phi (ww prob σ s)

private lemma sum_fib {L K : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    (f : L → K) (ψ : Finset L → ℝ) (h0 : ψ ∅ = 0) :
    ∑ k, ψ (Finset.univ.filter (fun l => f l = k)) =
      ∑ s ∈ Finset.univ.image (fun l => Finset.univ.filter (fun l' => f l' = f l)), ψ s := by
  have h1 : Finset.univ.image (fun l => Finset.univ.filter (fun l' => f l' = f l)) =
      (Finset.univ.image f).image (fun k => Finset.univ.filter (fun l' => f l' = k)) := by
    rw [Finset.image_image]; rfl
  rw [h1, Finset.sum_image]
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have : Finset.univ.filter (fun l => f l = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _ hl
      exact hk (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)
    rw [this, h0]
  · intro a ha b _ hab
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    have h2 : l ∈ Finset.univ.filter (fun l' => f l' = f l) := by simp
    have hab' : Finset.univ.filter (fun l' => f l' = f l)
      = Finset.univ.filter (fun l' => f l' = b) := hab
    rw [hab'] at h2
    simpa using h2

variable (prob : (∀ j, Label j) → ℝ) (σ : (∀ j, Label j) → Matrix C C ℂ)

private lemma ww_psd (hp : ∀ l, 0 ≤ prob l) (hσ : ∀ l, IsState (σ l))
    (s : Finset (∀ j, Label j)) : (ww prob σ s).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun l _ => (hσ l).1.smul ?_
  exact_mod_cast hp l

private lemma ww_trace (hσ : ∀ l, IsState (σ l)) (s : Finset (∀ j, Label j)) :
    (ww prob σ s).trace = ((∑ l ∈ s, prob l : ℝ) : ℂ) := by
  simp [ww, Matrix.trace_sum, Matrix.trace_smul, (hσ _).2]

private def f1 (i : Fin n) (l : ∀ j, Label j) :
    Label i × (∀ j : {j : Fin n // j < i}, Label j.1) := (l i, fun j => l j.1)

private def f0 (i : Fin n) (l : ∀ j, Label j) :
    (∀ j : {j : Fin n // j < i}, Label j.1) := fun j => l j.1

private def W1 (i : Fin n) (k : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) :
    Matrix C C ℂ := ww prob σ (Finset.univ.filter (fun l => f1 i l = k))

private def W0 (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1) :
    Matrix C C ℂ := ww prob σ (Finset.univ.filter (fun l => f0 i l = u))

private lemma step_apply (i : Fin n) (a : Label i) (u : ∀ j : {j : Fin n // j < i}, Label j.1)
    (c : C) (a' : Label i) (u' : ∀ j : {j : Fin n // j < i}, Label j.1) (c' : C) :
    cqPrefixStep i prob σ (a, u, c) (a', u', c') =
      if (a, u) = (a', u') then W1 prob σ i (a, u) c c' else 0 := by
  unfold cqPrefixStep W1 ww
  simp only [Prod.mk.injEq]
  split_ifs with h
  · rw [Matrix.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [f1, Prod.mk.injEq, funext_iff, Matrix.smul_apply, smul_eq_mul]
  · rfl

private lemma W0_eq (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1) :
    W0 prob σ i u = ∑ a, W1 prob σ i (a, u) := by
  unfold W0 W1 ww
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : ∀ a, (f1 i l = (a, u)) ↔ (a = l i ∧ f0 i l = u) := by
    intro a
    simp only [f1, f0, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  simp only [h, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma step_left (i : Fin n) (u : ∀ j : {j : Fin n // j < i}, Label j.1)
    (c : C) (u' : ∀ j : {j : Fin n // j < i}, Label j.1) (c' : C) :
    ∑ a, cqPrefixStep i prob σ (a, u, c) (a, u', c') =
      if u = u' then W0 prob σ i u c c' else 0 := by
  simp only [step_apply, Prod.mk.injEq, true_and]
  split_ifs with h
  · rw [W0_eq, Matrix.sum_apply]
  · simp

private lemma step_form (hp : ∀ l, 0 ≤ prob l) (hσ : ∀ l, IsState (σ l)) (i : Fin n) :
    cqStepMI i prob σ = ∑ u, phi (W0 prob σ i u) - ∑ k, phi (W1 prob σ i k) := by
  have hr : ∀ s, (ww prob σ s).trace = (((ww prob σ s).trace.re : ℝ) : ℂ) := by
    intro s; rw [ww_trace prob σ hσ]; simp
  have t1 : vonNeumannEntropy (cqPrefixStep i prob σ)
      = ∑ k, vonNeumannEntropy (W1 prob σ i k) := by
    apply ent_block' (Equiv.prodAssoc _ _ _) _ (W1 prob σ i)
      (fun k => (ww_psd prob σ hp hσ _).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'
    exact step_apply prob σ i a u c a' u' c'
  have t2 : vonNeumannEntropy (partialTraceRight (assocMatrix (cqPrefixStep i prob σ)))
      = ∑ k, Real.negMulLog (W1 prob σ i k).trace.re := by
    apply ent_diag
    rintro ⟨a, u⟩ ⟨a', u'⟩
    have : partialTraceRight (assocMatrix (cqPrefixStep i prob σ)) (a, u) (a', u')
      = ∑ c, cqPrefixStep i prob σ (a, u, c) (a', u', c) := rfl
    rw [this]
    simp only [step_apply]
    split_ifs with h
    · exact hr _
    · simp
  have t3 : vonNeumannEntropy (partialTraceLeft (cqPrefixStep i prob σ))
      = ∑ u, vonNeumannEntropy (W0 prob σ i u) := by
    apply ent_block' (Equiv.refl _) _ (W0 prob σ i)
      (fun k => (ww_psd prob σ hp hσ _).isHermitian)
    intro u c u' c'
    exact step_left prob σ i u c u' c'
  have t4 : vonNeumannEntropy (partialTraceRight (partialTraceLeft (cqPrefixStep i prob σ)))
      = ∑ u, Real.negMulLog (W0 prob σ i u).trace.re := by
    apply ent_diag
    intro u u'
    have : partialTraceRight (partialTraceLeft (cqPrefixStep i prob σ)) u u'
      = ∑ c, ∑ a, cqPrefixStep i prob σ (a, u, c) (a, u', c) := rfl
    rw [this]
    simp only [step_left]
    split_ifs with h
    · exact hr _
    · simp
  unfold cqStepMI condMutualInfo
  rw [t1, t2, t3, t4]
  simp only [phi, Finset.sum_sub_distrib]
  ring

private lemma step_FF (hp : ∀ l, 0 ≤ prob l) (hσ : ∀ l, IsState (σ l)) (i : Fin n) :
    cqStepMI i prob σ = FF prob σ i.val - FF prob σ (i.val + 1) := by
  rw [step_form prob σ hp hσ]
  have h0 : phi (ww prob σ ∅) = 0 := by
    simp [ww, phi_zero]
  congr 1
  · have := sum_fib (f0 (Label := Label) i) (fun s => phi (ww prob σ s)) h0
    unfold W0 FF
    rw [this]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    congr 1
    funext l
    unfold fib
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0, funext_iff, Subtype.forall]
    exact Iff.rfl
  · have := sum_fib (f1 (Label := Label) i) (fun s => phi (ww prob σ s)) h0
    unfold W1 FF
    rw [this]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    congr 1
    funext l
    unfold fib
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f1, funext_iff, Subtype.forall,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h2 j h
      · have : j = i := Fin.ext h
        subst this; exact h1
    · intro h
      exact ⟨h i (Nat.lt_succ_self _), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

private lemma chi_sum (hp : ∀ l, 0 ≤ prob l) (h1 : ∑ l, prob l = 1)
    (hσ : ∀ l, IsState (σ l)) :
    ∑ i, cqStepMI i prob σ =
      vonNeumannEntropy (∑ l, ((prob l : ℝ) : ℂ) • σ l) -
        ∑ l, prob l * vonNeumannEntropy (σ l) := by
  have e1 : ∑ i : Fin n, cqStepMI i prob σ = FF prob σ 0 - FF prob σ n := by
    simp only [step_FF prob σ hp hσ]
    rw [Fin.sum_univ_eq_sum_range (fun k => FF prob σ k - FF prob σ (k + 1)) n,
      Finset.sum_range_sub']
  have hne : Nonempty (∀ j, Label j) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have e2 : FF prob σ 0 = vonNeumannEntropy (∑ l, ((prob l : ℝ) : ℂ) • σ l) := by
    have : Finset.univ.image (fib (Label := Label) 0) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hf : ∀ l : (∀ j, Label j), fib 0 l = Finset.univ := by
        intro l; unfold fib; simp
      constructor
      · rintro ⟨l, rfl⟩; exact hf l
      · rintro rfl; exact ⟨hne.some, hf _⟩
    unfold FF
    rw [this, Finset.sum_singleton]
    unfold phi
    rw [ww_trace prob σ hσ, h1]
    simp [ww]
  have e3 : FF prob σ n = ∑ l, prob l * vonNeumannEntropy (σ l) := by
    have hf : ∀ l : (∀ j, Label j), fib n l = {l} := by
      intro l; unfold fib; ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => h j j.2, fun h j _ => by rw [h]⟩
    unfold FF
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hf]
      unfold phi
      rw [ww_trace prob σ hσ]
      simp only [ww, Finset.sum_singleton]
      rw [ent_smul _ (hσ l), Complex.ofReal_re]
      ring
    · intro a _ b _ hab
      have hab' : fib n a = fib n b := hab
      rw [hf, hf] at hab'
      exact Finset.singleton_injective hab'
  rw [e1, e2, e3]
private lemma ww_mg {C' D : Type} [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]
    (e : C' × D ≃ C) (s : Finset (∀ j, Label j)) :
    ww prob (fun l => mg e (σ l)) s = mg e (ww prob σ s) := by
  unfold ww; rw [mg_sum]

private lemma step_mono (hSSA : StrongSubadditivityInput) {C' D : Type} [Fintype C']
    [DecidableEq C'] [Fintype D] [DecidableEq D] (e : C' × D ≃ C)
    (hp : ∀ l, 0 ≤ prob l) (h1 : ∑ l, prob l = 1) (hσ : ∀ l, IsState (σ l)) (i : Fin n) :
    cqStepMI i prob (fun l => mg e (σ l)) ≤ cqStepMI i prob σ := by
  rw [step_form prob σ hp hσ, step_form prob _ hp (fun l => mg_state e (hσ l))]
  have hst : IsState (cqPrefixStep i prob σ) := by
    have hb : ∀ (k : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) (c : C)
        (k' : Label i × (∀ j : {j : Fin n // j < i}, Label j.1)) (c' : C),
        cqPrefixStep i prob σ (Equiv.prodAssoc _ _ _ (k, c)) (Equiv.prodAssoc _ _ _ (k', c'))
          = if k = k' then W1 prob σ i k c c' else 0 := by
      rintro ⟨a, u⟩ c ⟨a', u'⟩ c'
      exact step_apply prob σ i a u c a' u' c'
    refine ⟨block_psd (Equiv.prodAssoc _ _ _) _ (W1 prob σ i)
      (fun k => ww_psd prob σ hp hσ _) hb, ?_⟩
    rw [block_trace (Equiv.prodAssoc _ _ _) _ (W1 prob σ i) hb]
    unfold W1
    simp only [ww_trace prob σ hσ]
    rw [← Complex.ofReal_sum, Finset.sum_fiberwise, h1, Complex.ofReal_one]
  let U := ∀ j : {j : Fin n // j < i}, Label j.1
  let eB : (U × C') × D ≃ U × C := (Equiv.prodAssoc U C' D).trans (Equiv.prodCongr (Equiv.refl U) e)
  let eT : Label i × (U × C') × D ≃ Label i × U × C := Equiv.prodCongr (Equiv.refl _) eB
  have hs := ssa_mg hSSA eT (cqPrefixStep i prob σ) hst
  have t1 : vonNeumannEntropy (cqPrefixStep i prob σ)
      = ∑ k, vonNeumannEntropy (W1 prob σ i k) := by
    apply ent_block' (Equiv.prodAssoc _ _ _) _ (W1 prob σ i)
      (fun k => (ww_psd prob σ hp hσ _).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'
    exact step_apply prob σ i a u c a' u' c'
  have t2 : vonNeumannEntropy (fun x y : Label i × (U × C') =>
      ∑ d, cqPrefixStep i prob σ (eT (x.1, x.2, d)) (eT (y.1, y.2, d)))
      = ∑ k, vonNeumannEntropy (mg e (W1 prob σ i k)) := by
    apply ent_block' (Equiv.prodAssoc _ _ _) _ (fun k => mg e (W1 prob σ i k))
      (fun k => (mg_psd e (ww_psd prob σ hp hσ _)).isHermitian)
    rintro ⟨a, u⟩ c ⟨a', u'⟩ c'
    change ∑ d, cqPrefixStep i prob σ (a, u, e (c, d)) (a', u', e (c', d)) = _
    simp only [step_apply]
    split_ifs with h
    · rfl
    · simp
  have t3 : vonNeumannEntropy (fun x y : (U × C') × D =>
      ∑ a, cqPrefixStep i prob σ (eT (a, x)) (eT (a, y)))
      = ∑ u, vonNeumannEntropy (W0 prob σ i u) := by
    apply ent_block' eB.symm _ (W0 prob σ i)
      (fun k => (ww_psd prob σ hp hσ _).isHermitian)
    intro u c u' c'
    have hx : ∀ a z, eT (a, eB.symm z) = (a, z) := by
      intro a z
      change (a, eB (eB.symm z)) = (a, z)
      rw [Equiv.apply_symm_apply]
    simp only [hx]
    exact step_left prob σ i u c u' c'
  have t4 : vonNeumannEntropy (fun x y : U × C' =>
      ∑ d, ∑ a, cqPrefixStep i prob σ (eT (a, x, d)) (eT (a, y, d)))
      = ∑ u, vonNeumannEntropy (mg e (W0 prob σ i u)) := by
    apply ent_block' (Equiv.refl _) _ (fun u => mg e (W0 prob σ i u))
      (fun k => (mg_psd e (ww_psd prob σ hp hσ _)).isHermitian)
    intro u c u' c'
    change ∑ d, ∑ a, cqPrefixStep i prob σ (a, u, e (c, d)) (a, u', e (c', d)) = _
    simp only [step_left]
    split_ifs with h
    · rfl
    · simp
  rw [t1, t2, t3, t4] at hs
  have q0 : ∀ u, phi (W0 prob (fun l => mg e (σ l)) i u)
      = vonNeumannEntropy (mg e (W0 prob σ i u)) - Real.negMulLog (W0 prob σ i u).trace.re := by
    intro u
    have : W0 prob (fun l => mg e (σ l)) i u = mg e (W0 prob σ i u) := ww_mg prob σ e _
    rw [this, phi, mg_trace]
  have q1 : ∀ k, phi (W1 prob (fun l => mg e (σ l)) i k)
      = vonNeumannEntropy (mg e (W1 prob σ i k)) - Real.negMulLog (W1 prob σ i k).trace.re := by
    intro k
    have : W1 prob (fun l => mg e (σ l)) i k = mg e (W1 prob σ i k) := ww_mg prob σ e _
    rw [this, phi, mg_trace]
  simp only [q0, q1]
  simp only [phi, Finset.sum_sub_distrib]
  linarith

/-- Prefix agreement gives equality of the step states. -/
private lemma step_agree (σ' : (∀ j, Label j) → Matrix C C ℂ) (i : Fin n)
    (h : ∀ u : (∀ j : {j : Fin n // j ≤ i}, Label j.1),
      (∑ l : ∀ j, Label j, if (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) then
        ((prob l : ℝ) : ℂ) • σ l else 0) =
      (∑ l : ∀ j, Label j, if (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) then
        ((prob l : ℝ) : ℂ) • σ' l else 0)) :
    cqStepMI i prob σ = cqStepMI i prob σ' := by
  unfold cqStepMI
  congr 1
  have hW : ∀ k, W1 prob σ i k = W1 prob σ' i k := by
    intro k
    by_cases hk : ∃ l0, f1 i l0 = k
    · obtain ⟨l0, rfl⟩ := hk
      have hiff : ∀ l : ∀ j, Label j, (f1 i l = f1 i l0) ↔
          (∀ j : {j : Fin n // j ≤ i}, l j.1 = l0 j.1) := by
        intro l
        simp only [f1, Prod.mk.injEq, funext_iff, Subtype.forall]
        constructor
        · rintro ⟨a1, a2⟩ j hj
          rcases lt_or_eq_of_le hj with hj | hj
          · exact a2 j hj
          · subst hj; exact a1
        · intro a
          exact ⟨a i le_rfl, fun j hj => a j hj.le⟩
      have := h (fun j => l0 j.1)
      unfold W1 ww
      simp only [Finset.sum_filter, hiff]
      exact this
    · have he : Finset.univ.filter (fun l => f1 i l = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l _ hl
        exact hk ⟨l, hl⟩
      unfold W1
      rw [he]
      simp [ww]
  ext ⟨a, u, c⟩ ⟨a', u', c'⟩
  rw [step_apply, step_apply, hW]

private lemma total_agree (σ' : (∀ j, Label j) → Matrix C C ℂ) (i : Fin n)
    (h : ∀ u : (∀ j : {j : Fin n // j ≤ i}, Label j.1),
      (∑ l : ∀ j, Label j, if (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) then
        ((prob l : ℝ) : ℂ) • σ l else 0) =
      (∑ l : ∀ j, Label j, if (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) then
        ((prob l : ℝ) : ℂ) • σ' l else 0)) :
    ∑ l, ((prob l : ℝ) : ℂ) • σ l = ∑ l, ((prob l : ℝ) : ℂ) • σ' l := by
  have key : ∀ τ : (∀ j, Label j) → Matrix C C ℂ,
      ∑ l, ((prob l : ℝ) : ℂ) • τ l = ∑ u : (∀ j : {j : Fin n // j ≤ i}, Label j.1),
        ∑ l : ∀ j, Label j, if (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) then
        ((prob l : ℝ) : ℂ) • τ l else 0 := by
    intro τ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi : ∀ u : (∀ j : {j : Fin n // j ≤ i}, Label j.1),
        (∀ j : {j : Fin n // j ≤ i}, l j.1 = u j) ↔ (fun j : {j : Fin n // j ≤ i} => l j.1) = u := by
      intro u; rw [funext_iff]
    simp only [hi, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [key σ, key σ']
  exact Finset.sum_congr rfl fun u _ => h u

end CQ

/-! ### Gluing one coordinate of a product, and the chain rule over the leaves -/

section Glue

variable {J : Type} [Fintype J] [DecidableEq J] {β : J → Type}

private def gl (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) : ∀ j, β j :=
  fun j => if h : j = i then h ▸ m else o ⟨j, h⟩

private lemma gl_self (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    gl i m o i = m := by
  simp [gl]

private lemma gl_ne (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) {j : J} (h : j ≠ i) :
    gl i m o j = o ⟨j, h⟩ := by
  simp [gl, h]

private lemma gl_res (i : J) (m : β i) (o : ∀ j : {j : J // j ≠ i}, β j.1) :
    (fun j : {j : J // j ≠ i} => gl i m o j.1) = o :=
  funext fun j => gl_ne i m o j.2

private lemma gl_eta (i : J) (f : ∀ j, β j) : gl i (f i) (fun j => f j.1) = f := by
  funext j
  by_cases h : j = i
  · subst h; rw [gl_self]
  · rw [gl_ne i _ _ h]

private lemma gl_ne_iff (i : J) (m m' : β i) (o o' : ∀ j : {j : J // j ≠ i}, β j.1) :
    (∀ j, j ≠ i → gl i m o j = gl i m' o' j) ↔ o = o' := by
  constructor
  · intro h
    funext j
    have := h j.1 j.2
    rwa [gl_ne i m o j.2, gl_ne i m' o' j.2] at this
  · rintro rfl j hj
    rw [gl_ne i m o hj, gl_ne i m' o hj]

private def eR (H : Type) (i : J) :
    β i × (H × (∀ j : {j : J // j ≠ i}, β j.1)) ≃ H × (∀ j, β j) where
  toFun x := (x.2.1, gl i x.1 x.2.2)
  invFun z := (z.2 i, (z.1, fun j => z.2 j.1))
  left_inv := by
    rintro ⟨m, h, o⟩
    exact Prod.ext (gl_self i m o) (Prod.ext rfl (gl_res i m o))
  right_inv := by
    rintro ⟨h, f⟩
    exact Prod.ext rfl (gl_eta i f)

private def spl (i : J) : β i × (∀ j : {j : J // j ≠ i}, β j.1) ≃ (∀ j, β j) where
  toFun x := gl i x.1 x.2
  invFun z := (z i, fun j => z j.1)
  left_inv := by
    rintro ⟨m, o⟩
    exact Prod.ext (gl_self i m o) (gl_res i m o)
  right_inv := by
    intro f
    exact gl_eta i f

variable [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

private lemma sum_gl (i : J) (F : (∀ j, β j) → ℂ) :
    ∑ x, F x = ∑ t, ∑ o, F (gl i t o) := by
  rw [← (spl (β := β) i).sum_comp, Fintype.sum_prod_type]
  rfl

private lemma sum_reset (k : J) (c : β k) (g : (∀ j, β j) → ℂ) :
    ∑ o : ∀ j, β j, (if o k = c then ∑ t, g (gl k t (fun j => o j.1)) else 0) = ∑ o, g o := by
  rw [sum_gl k, sum_gl k]
  simp only [gl_self, gl_res]
  rw [Finset.sum_eq_single c]
  · simp only [if_true]
    exact Finset.sum_comm
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ c) h

variable {H : Type} [Fintype H] [DecidableEq H]

private def RR (x0 : ∀ j, β j) (k : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ :=
  fun z z' => if z.2 k = x0 k ∧ z'.2 k = x0 k then
    ∑ t, ρ (z.1, gl k t (fun j => z.2 j.1)) (z'.1, gl k t (fun j => z'.2 j.1)) else 0

private def NN (k : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (H × (∀ j : {j : J // j ≠ k}, β j.1)) (H × (∀ j : {j : J // j ≠ k}, β j.1)) ℂ :=
  mg ((Equiv.prodComm _ _).trans (eR H k)) ρ

private lemma RR_apply (x0 : ∀ j, β j) (k : J)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ)
    (t : β k) (w : H × (∀ j : {j : J // j ≠ k}, β j.1))
    (t' : β k) (w' : H × (∀ j : {j : J // j ≠ k}, β j.1)) :
    RR x0 k ρ (eR H k (t, w)) (eR H k (t', w')) =
      if t = t' then (if t = x0 k then NN k ρ else 0) w w' else 0 := by
  have h1 : RR x0 k ρ (eR H k (t, w)) (eR H k (t', w')) =
      if gl k t w.2 k = x0 k ∧ gl k t' w'.2 k = x0 k then
        ∑ s, ρ (w.1, gl k s (fun j => gl k t w.2 j.1))
          (w'.1, gl k s (fun j => gl k t' w'.2 j.1)) else 0 := rfl
  rw [h1]
  simp only [gl_self, gl_res]
  by_cases ht : t = x0 k
  · by_cases ht' : t' = x0 k
    · rw [if_pos ⟨ht, ht'⟩, if_pos (ht.trans ht'.symm), if_pos ht]
      rfl
    · rw [if_neg (fun h => ht' h.2), if_neg (fun h : t = t' => ht' (h ▸ ht))]
  · rw [if_neg (fun h => ht h.1), if_neg ht]
    simp

private lemma NN_state (k : J) {ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ}
    (h : IsState ρ) : IsState (NN k ρ) := mg_state _ h

private lemma RR_state (x0 : ∀ j, β j) (k : J)
    {ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ} (h : IsState ρ) :
    IsState (RR x0 k ρ) := by
  constructor
  · apply block_psd (eR H k) _ (fun t => if t = x0 k then NN k ρ else 0) _
      (fun t w t' w' => RR_apply x0 k ρ t w t' w')
    intro t
    by_cases ht : t = x0 k
    · simp only [ht, if_true]; exact (NN_state k h).1
    · simp only [ht, if_false]; exact Matrix.PosSemidef.zero
  · rw [block_trace (eR H k) _ (fun t => if t = x0 k then NN k ρ else 0)
      (fun t w t' w' => RR_apply x0 k ρ t w t' w')]
    rw [Finset.sum_eq_single (x0 k)]
    · simp only [if_true]; exact (NN_state k h).2
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma RR_ent (x0 : ∀ j, β j) (k : J)
    {ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ} (h : IsState ρ) :
    vonNeumannEntropy (RR x0 k ρ) = vonNeumannEntropy (NN k ρ) := by
  rw [ent_block' (eR H k) _ (fun t => if t = x0 k then NN k ρ else 0) _
      (fun t w t' w' => RR_apply x0 k ρ t w t' w')]
  · rw [Finset.sum_eq_single (x0 k)]
    · simp only [if_true]
    · intro b _ hb; simp only [hb, if_false]; exact ent_zero
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t
    by_cases ht : t = x0 k
    · simp only [ht, if_true]; exact (NN_state k h).1.isHermitian
    · simp only [ht, if_false]; exact Matrix.isHermitian_zero

private lemma RR_ptR (x0 : ∀ j, β j) (k : J)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    partialTraceRight (RR x0 k ρ) = partialTraceRight ρ := by
  ext h h'
  have := sum_reset k (x0 k) (fun x => ρ (h, x) (h', x))
  rw [partialTraceRight, partialTraceRight, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [RR, and_self]

variable {B D : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

private def eL (b : B × D ≃ H) (i : J) :
    (β i × B) × (D × (∀ j : {j : J // j ≠ i}, β j.1)) ≃ H × (∀ j, β j) where
  toFun x := (b (x.1.2, x.2.1), gl i x.1.1 x.2.2)
  invFun z := ((z.2 i, (b.symm z.1).1), ((b.symm z.1).2, fun j => z.2 j.1))
  left_inv := by
    rintro ⟨⟨t, b0⟩, ⟨d, o⟩⟩
    simp only [gl_self, gl_res, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨h, f⟩
    simp only [gl_eta, Prod.mk.eta, Equiv.apply_symm_apply]

private def leaf (b : B × D ≃ H) (i : J) (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    Matrix (β i × B) (β i × B) ℂ :=
  fun x y => ∑ d, ∑ o, ρ (b (x.2, d), gl i x.1 o) (b (y.2, d), gl i y.1 o)

private lemma leaf_eq (b : B × D ≃ H) (i : J)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) : leaf b i ρ = mg (eL b i) ρ := by
  ext x y
  rw [mg, Fintype.sum_prod_type]
  rfl

private lemma RR_leaf (x0 : ∀ j, β j) (k i : J) (hik : i ≠ k) (b : B × D ≃ H)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) :
    leaf b i (RR x0 k ρ) = leaf b i ρ := by
  ext x y
  unfold leaf
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs := sum_reset (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ (x0 k)
    (fun o => ρ (b (x.2, d), gl i x.1 o) (b (y.2, d), gl i y.1 o))
  rw [← hs]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hg : ∀ (m : β i) (t : β k),
      gl k t (fun j => gl i m o j.1) =
        gl i m (gl (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ t
          (fun j => o j.1)) := by
    intro m t
    funext j
    by_cases hj : j = k
    · subst hj
      rw [gl_self, gl_ne i _ _ hik.symm]
      exact (gl_self (β := fun j : {j : J // j ≠ i} => β j.1) ⟨j, hik.symm⟩ t
        (fun j1 => o j1.1)).symm
    · rw [gl_ne k _ _ hj]
      by_cases hji : j = i
      · subst hji; rw [gl_self, gl_self]
      · rw [gl_ne i _ _ hji, gl_ne i _ _ hji]
        exact (gl_ne (β := fun j : {j : J // j ≠ i} => β j.1) ⟨k, hik.symm⟩ t
          (fun j1 => o j1.1)
          (j := ⟨j, hji⟩) (fun h => hj (congrArg Subtype.val h))).symm
  simp only [RR, hg, gl_ne i _ _ hik.symm, and_self]

private lemma leaf_step (hSSA : StrongSubadditivityInput) (x0 : ∀ j, β j) (k : J)
    (b : B × D ≃ H) {ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ} (h : IsState ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (RR x0 k ρ) + condEntropy (leaf b k ρ) := by
  have hs := ssa_mg hSSA ((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) ρ h
  let e' : B × (D × (∀ j : {j : J // j ≠ k}, β j.1)) ≃ H × (∀ j : {j : J // j ≠ k}, β j.1) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr b (Equiv.refl _))
  have t1 : vonNeumannEntropy (fun x y : β k × B =>
      ∑ c, ρ (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (x.1, x.2, c))
        (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (y.1, y.2, c)))
      = vonNeumannEntropy (leaf b k ρ) := by
    rw [leaf_eq]; rfl
  have t2 : vonNeumannEntropy (fun x y : B × (D × (∀ j : {j : J // j ≠ k}, β j.1)) =>
      ∑ a, ρ (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (a, x))
        (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (a, y)))
      = vonNeumannEntropy (NN k ρ) := by
    rw [← ent_submatrix e' (NN k ρ) (NN_state k h).1.isHermitian]
    rfl
  have t3 : vonNeumannEntropy (fun x y : B =>
      ∑ c, ∑ a, ρ (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (a, x, c))
        (((Equiv.prodAssoc _ _ _).symm.trans (eL b k)) (a, y, c)))
      = vonNeumannEntropy (partialTraceLeft (leaf b k ρ)) := by
    congr 1
    ext x y
    rw [leaf_eq, partialTraceLeft, Finset.sum_comm]
    rfl
  rw [t1, t2, t3] at hs
  rw [RR_ent x0 k h, condEntropy]
  linarith

private lemma chain_aux (hSSA : StrongSubadditivityInput) (x0 : ∀ j, β j)
    {B D : J → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (b : ∀ i, B i × D i ≃ H)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) (h : IsState ρ) (s : Finset J) :
    ∃ ρ' : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ, IsState ρ' ∧
      partialTraceRight ρ' = partialTraceRight ρ ∧
      (∀ i, i ∉ s → leaf (b i) i ρ' = leaf (b i) i ρ) ∧
      (∀ i ∈ s, ∀ z z', (z.2 i ≠ x0 i ∨ z'.2 i ≠ x0 i) → ρ' z z' = 0) ∧
      vonNeumannEntropy ρ ≤ vonNeumannEntropy ρ' + ∑ i ∈ s, condEntropy (leaf (b i) i ρ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨ρ, h, rfl, fun _ _ => rfl, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨ρ', h1, h2, h3, h4, h5⟩ := ih
    refine ⟨RR x0 k ρ', RR_state x0 k h1, (RR_ptR x0 k ρ').trans h2, ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rw [RR_leaf x0 k i hi.1 (b i) ρ', h3 i hi.2]
    · intro i hi z z' hz
      by_cases hik : i = k
      · subst hik
        unfold RR
        rw [if_neg]
        rintro ⟨a1, a2⟩
        rcases hz with hz | hz
        · exact hz a1
        · exact hz a2
      · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
        unfold RR
        split_ifs
        · refine Finset.sum_eq_zero fun t _ => h4 i his _ _ ?_
          simp only [gl_ne k t _ hik]
          exact hz
        · rfl
    · have := leaf_step hSSA x0 k (b k) h1
      rw [h3 k hk] at this
      rw [Finset.sum_insert hk]
      linarith

private lemma chain (hSSA : StrongSubadditivityInput) (x0 : ∀ j, β j)
    {B D : J → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (b : ∀ i, B i × D i ≃ H)
    (ρ : Matrix (H × (∀ j, β j)) (H × (∀ j, β j)) ℂ) (h : IsState ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (partialTraceRight ρ) +
      ∑ i, condEntropy (leaf (b i) i ρ) := by
  obtain ⟨ρ', h1, h2, -, h4, h5⟩ := chain_aux hSSA x0 b ρ h Finset.univ
  have hz : ∀ z z', (z.2 ≠ x0 ∨ z'.2 ≠ x0) → ρ' z z' = 0 := by
    intro z z' hzz
    rcases hzz with hzz | hzz
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz
      exact h4 i (Finset.mem_univ i) z z' (Or.inl hi)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz
      exact h4 i (Finset.mem_univ i) z z' (Or.inr hi)
  have hpt : ∀ a a', partialTraceRight ρ' a a' = ρ' (a, x0) (a', x0) := by
    intro a a'
    unfold partialTraceRight
    rw [Finset.sum_eq_single x0]
    · intro x _ hx; exact hz _ _ (Or.inl hx)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hps : IsState (partialTraceRight ρ') := mg_state (Equiv.refl _) h1
  have he : vonNeumannEntropy ρ' = vonNeumannEntropy (partialTraceRight ρ') := by
    rw [ent_block' (Equiv.prodComm _ _) ρ'
      (fun x => if x = x0 then partialTraceRight ρ' else 0)]
    · rw [Finset.sum_eq_single x0]
      · simp only [if_true]
      · intro x _ hx; simp only [hx, if_false]; exact ent_zero
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x
      by_cases hx : x = x0
      · simp only [hx, if_true]; exact hps.1.isHermitian
      · simp only [hx, if_false]; exact Matrix.isHermitian_zero
    · intro x a x' a'
      change ρ' (a, x) (a', x') = _
      by_cases hx : x = x0
      · by_cases hx' : x' = x0
        · subst hx; subst hx'
          simp only [if_true]
          exact (hpt a a').symm
        · rw [hz _ _ (Or.inr hx'), if_neg (fun h : x = x' => hx' (h ▸ hx))]
      · rw [hz _ _ (Or.inl hx), if_neg hx]
        simp
  rw [he, h2] at h5
  exact h5

end Glue

/-! ### The geometry: all partial traces are marginals along a splitting -/

section Geometry

variable (G : VariationalGeometry)

private abbrev OM (i : Fin G.p) : Type := G.A_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.M j.1)
private abbrev ON (i : Fin G.p) : Type := G.V_rest × (∀ j : {j : Fin G.p // j ≠ i}, G.N j.1)

private instance decOM (i : Fin G.p) : DecidableEq (OM G i) := inferInstance
private instance decON (i : Fin G.p) : DecidableEq (ON G i) := inferInstance

private def eBB (i : Fin G.p) : G.B i × (OM G i × ON G i) ≃ G.A × G.V :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (eR (β := G.M) G.A_rest i) (eR (β := G.N) G.V_rest i))
private def eMV (i : Fin G.p) : (G.M i × G.V) × OM G i ≃ G.A × G.V where
  toFun x := (eR (β := G.M) G.A_rest i (x.1.1, x.2), x.1.2)
  invFun z := ((((eR (β := G.M) G.A_rest i).symm z.1).1, z.2),
    ((eR (β := G.M) G.A_rest i).symm z.1).2)
  left_inv := by
    rintro ⟨⟨m, v⟩, d⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨a, v⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

private lemma traceToM_eq (i : Fin G.p) (θ : Matrix G.A G.A ℂ) :
    G.traceToM i θ = mg (eR (β := G.M) G.A_rest i) θ := by
  ext x y
  rw [mg, Fintype.sum_prod_type]
  rfl

private lemma traceToN_eq (i : Fin G.p) (θ : Matrix G.V G.V ℂ) :
    G.traceToN i θ = mg (eR (β := G.N) G.V_rest i) θ := by
  ext x y
  rw [mg, Fintype.sum_prod_type]
  rfl

private lemma traceAVToB_eq (i : Fin G.p) (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    G.traceAVToB i ρ = mg (eBB G i) ρ := by
  ext x y
  rw [mg, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma traceAVToMV_eq (i : Fin G.p) (ρ : Matrix (G.A × G.V) (G.A × G.V) ℂ) :
    G.traceAVToMV i ρ = mg (eMV G i) ρ := by
  ext x y
  rw [mg, Fintype.sum_prod_type]
  rfl

private lemma traceLeaf_eq (i : Fin G.p)
    (ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) :
    G.traceAVXToLeaf i ρ = leaf (β := G.X_leaf) (eBB G i) i (assocMatrix ρ) := by
  ext x y
  rw [leaf, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma traceAVToB_kron (i : Fin G.p) (θ : Matrix G.A G.A ℂ) (β : Matrix G.V G.V ℂ) :
    mg (eBB G i) (θ ⊗ₖ β) = G.traceToM i θ ⊗ₖ G.traceToN i β := by
  ext x y
  rw [kronecker_apply, traceToM_eq, traceToN_eq, mg, mg, mg, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  rfl

private lemma traceAVToMV_kron (i : Fin G.p) (θ : Matrix G.A G.A ℂ) (β : Matrix G.V G.V ℂ) :
    mg (eMV G i) (θ ⊗ₖ β) = G.traceToM i θ ⊗ₖ β := by
  ext x y
  rw [kronecker_apply, traceToM_eq, mg, mg, Finset.sum_mul]
  rfl

private lemma B_of_MV (i : Fin G.p) (ρ ρ' : Matrix (G.A × G.V) (G.A × G.V) ℂ)
    (h : mg (eMV G i) ρ = mg (eMV G i) ρ') : G.traceAVToB i ρ = G.traceAVToB i ρ' := by
  have key : ∀ (τ : Matrix (G.A × G.V) (G.A × G.V) ℂ) (x y : G.B i), G.traceAVToB i τ x y =
      ∑ d : ON G i, mg (eMV G i) τ (x.1, eR (β := G.N) G.V_rest i (x.2, d))
        (y.1, eR (β := G.N) G.V_rest i (y.2, d)) := by
    intro τ x y
    rw [traceAVToB_eq, mg, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  ext x y
  rw [key, key, h]

private lemma leaf_ptL (i : Fin G.p) (ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) :
    partialTraceLeft (G.traceAVXToLeaf i ρ) =
      G.traceAVToB i (partialTraceRight (assocMatrix ρ)) := by
  ext x y
  rw [traceLeaf_eq, traceAVToB_eq, partialTraceLeft, mg]
  simp only [leaf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [partialTraceRight, sum_gl (β := G.X_leaf) i]

private lemma assoc_state {ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ}
    (h : IsState ρ) : IsState (assocMatrix ρ) := by
  refine ⟨h.1.submatrix (Equiv.prodAssoc G.A G.V G.X), ?_⟩
  rw [← h.2]
  unfold Matrix.trace
  rw [← (Equiv.prodAssoc G.A G.V G.X).sum_comp]
  rfl

private lemma embedLeaf_apply (i : Fin G.p)
    (Hi : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (a : G.X_leaf i × G.B i)
    (d : (OM G i × ON G i) × (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j.1))
    (b : G.X_leaf i × G.B i)
    (d' : (OM G i × ON G i) × (∀ j : {j : Fin G.p // j ≠ i}, G.X_leaf j.1)) :
    G.embedLeaf i Hi
      (((eL (β := G.X_leaf) (eBB G i) i).trans (Equiv.prodAssoc G.A G.V G.X)) (a, d))
      (((eL (β := G.X_leaf) (eBB G i) i).trans (Equiv.prodAssoc G.A G.V G.X)) (b, d')) =
      if d = d' then Hi a b else 0 := by
  obtain ⟨t, m, v⟩ := a
  obtain ⟨t', m', v'⟩ := b
  obtain ⟨⟨⟨rA, oM⟩, ⟨rV, oN⟩⟩, oX⟩ := d
  obtain ⟨⟨⟨rA', oM'⟩, ⟨rV', oN'⟩⟩, oX'⟩ := d'
  change (if rA = rA' ∧ (∀ j, j ≠ i → gl i m oM j = gl i m' oM' j) ∧ rV = rV' ∧
      (∀ j, j ≠ i → gl i v oN j = gl i v' oN' j) ∧
      (∀ j, j ≠ i → gl i t oX j = gl i t' oX' j) then
      Hi (gl i t oX i, gl i m oM i, gl i v oN i) (gl i t' oX' i, gl i m' oM' i, gl i v' oN' i)
      else 0) = _
  simp only [gl_ne_iff, gl_self, Prod.mk.injEq, and_assoc]

private lemma trace_full (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (ρ : Matrix (G.A × G.V × G.X) (G.A × G.V × G.X) ℂ) :
    (G.fullHamiltonian HA HV Hleaf * ρ).trace.re =
      (HA * partialTraceRight (partialTraceRight (assocMatrix ρ))).trace.re +
      (HV * partialTraceLeft (partialTraceRight (assocMatrix ρ))).trace.re +
      ∑ i, (Hleaf i * G.traceAVXToLeaf i ρ).trace.re := by
  have h1 : (G.embedA HA * ρ).trace =
      (HA * partialTraceRight (partialTraceRight (assocMatrix ρ))).trace := by
    rw [mg_trace_mul (Equiv.refl (G.A × (G.V × G.X))) HA (G.embedA HA) ρ]
    · congr 2
      ext a b
      rw [mg, Fintype.sum_prod_type]
      rfl
    · intro a d b d'
      change (HA ⊗ₖ (1 : Matrix (G.V × G.X) (G.V × G.X) ℂ)) (a, d) (b, d') = _
      rw [kronecker_apply, Matrix.one_apply]
      simp
  have h2 : (G.embedV HV * ρ).trace =
      (HV * partialTraceLeft (partialTraceRight (assocMatrix ρ))).trace := by
    let e : G.V × (G.A × G.X) ≃ G.A × G.V × G.X :=
      { toFun := fun x => (x.2.1, x.1, x.2.2)
        invFun := fun x => (x.2.1, x.1, x.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [mg_trace_mul e HV (G.embedV HV) ρ]
    · congr 2
      ext a b
      rw [mg, Fintype.sum_prod_type]
      rfl
    · rintro v ⟨a, x⟩ v' ⟨a', x'⟩
      change ((1 : Matrix G.A G.A ℂ) ⊗ₖ (HV ⊗ₖ (1 : Matrix G.X G.X ℂ))) (a, v, x) (a', v', x') = _
      rw [kronecker_apply, kronecker_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = a' <;> by_cases h' : x = x' <;> simp [h, h']
  have h3 : ∀ i, (G.embedLeaf i (Hleaf i) * ρ).trace =
      (Hleaf i * G.traceAVXToLeaf i ρ).trace := by
    intro i
    rw [mg_trace_mul _ (Hleaf i) (G.embedLeaf i (Hleaf i)) ρ (embedLeaf_apply G i (Hleaf i)),
      traceLeaf_eq, leaf_eq]
    rfl
  unfold VariationalGeometry.fullHamiltonian
  rw [add_mul, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum,
    h1, h2, Complex.add_re, Complex.add_re, Complex.re_sum]
  simp only [h3]

private lemma full_herm (HA : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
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
    let e := (eL (β := G.X_leaf) (eBB G i) i).trans (Equiv.prodAssoc G.A G.V G.X)
    obtain ⟨⟨a, d⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨b, d'⟩, rfl⟩ := e.surjective y
    rw [conjTranspose_apply]
    rw [embedLeaf_apply G i (Hleaf i) b d' a d, embedLeaf_apply G i (Hleaf i) a d b d']
    by_cases hd : d = d'
    · subst hd
      simp only [if_true]
      exact (hl i).apply a b
    · rw [if_neg hd, if_neg (Ne.symm hd), star_zero]
  unfold VariationalGeometry.fullHamiltonian Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_sum, h1.eq, h2.eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h3 i

end Geometry

/-! ### Theorem 9.6 for an abstract family of marginals `C_i` -/

private lemma free_le (G : VariationalGeometry) (HA : Matrix G.A G.A ℂ) (hA : HA.IsHermitian)
    (α : Matrix G.A G.A ℂ) (hα : IsState α) :
    vonNeumannEntropy α - (HA * α).trace.re ≤
      constrainedFreeEntropy G HA (fun i => G.traceToM i α) := by
  unfold constrainedFreeEntropy
  apply le_csSup
  · refine ⟨Real.log (gibbsPartition HA), ?_⟩
    rintro r ⟨θ, hθ, -, rfl⟩
    exact (gibbs_variational_identity HA θ hA hθ).2
  · exact ⟨α, hα, fun _ => rfl, rfl⟩

private lemma ptR_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceRight ρ) :=
  mg_state (Equiv.refl _) h

private lemma ptL_state {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsState ρ) : IsState (partialTraceLeft ρ) :=
  mg_state (Equiv.prodComm _ _) h

private lemma ptR_mix {I ι κ : Type} [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (c : I → ℂ) (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (∑ l, c l • ρ l) = ∑ l, c l • partialTraceRight (ρ l) :=
  mg_sum (Equiv.refl _) Finset.univ c ρ

private lemma ptL_mix {I ι κ : Type} [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (c : I → ℂ) (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (∑ l, c l • ρ l) = ∑ l, c l • partialTraceLeft (ρ l) :=
  mg_sum (Equiv.prodComm _ _) Finset.univ c ρ

private lemma ptR_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hB : B.trace = 1) :
    partialTraceRight (A ⊗ₖ B) = A := by
  ext a a'
  have : partialTraceRight (A ⊗ₖ B) a a' = ∑ j, A a a' * B j j := rfl
  rw [this, ← Finset.mul_sum]
  have h : ∑ j, B j j = 1 := hB
  rw [h, mul_one]

private lemma ptL_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.trace = 1) :
    partialTraceLeft (A ⊗ₖ B) = B := by
  ext a a'
  have : partialTraceLeft (A ⊗ₖ B) a a' = ∑ j, A j j * B a a' := rfl
  rw [this, ← Finset.sum_mul]
  have h : ∑ j, A j j = 1 := hA
  rw [h, one_mul]

private lemma trace_mix {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] (p : I → ℝ)
    (H : Matrix ι ι ℂ) (ρ : I → Matrix ι ι ℂ) :
    (H * ∑ l, ((p l : ℝ) : ℂ) • ρ l).trace.re = ∑ l, p l * (H * ρ l).trace.re := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma core (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (Ω : LabelledTrial G)
    {C' D' : Fin G.p → Type} [∀ i, Fintype (C' i)] [∀ i, DecidableEq (C' i)]
    [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)] (e : ∀ i, C' i × D' i ≃ G.A × G.V)
    (hag : ∀ θ : Ω.L → Matrix G.A G.A ℂ,
      (∀ l i, G.traceToM i (θ l) = G.traceToM i (Ω.alpha l)) →
      ∀ (i : Fin G.p) (u : Ω.Lle i),
      (∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
        ((Ω.prob l : ℝ) : ℂ) • mg (e i) (θ l ⊗ₖ Ω.beta l) else 0) =
      (∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
        ((Ω.prob l : ℝ) : ℂ) • mg (e i) (Ω.branchAV l) else 0))
    (hB : ∀ i (ρ ρ' : Matrix (G.A × G.V) (G.A × G.V) ℂ), mg (e i) ρ = mg (e i) ρ' →
      G.traceAVToB i ρ = G.traceAVToB i ρ') :
    Real.log (gibbsPartition (G.fullHamiltonian HAplus HV Hleaf)) -
      Real.log (gibbsPartition (G.fullHamiltonian HAminus HV Hleaf)) ≥
      -δ₀ - δ_star - quantumRelativeEntropy Ω.unlabelledAVX
          (gibbsState (G.fullHamiltonian HAminus HV Hleaf)) -
        (∑ i : Fin G.p, (cqStepMI i Ω.prob Ω.branchAV -
          cqStepMI i Ω.prob (fun l => mg (e i) (Ω.branchAV l)))) + Ω.condMI_AV_given_L := by
  have hp := Ω.prob_nonneg
  have hp1 := Ω.prob_sum_one
  have hAV : ∀ l, IsState (Ω.branchAV l) := fun l =>
    ptR_state (assoc_state G (Ω.branch_state l))
  have hα : ∀ l, IsState (Ω.alpha l) := fun l => ptR_state (hAV l)
  have hβ : ∀ l, IsState (Ω.beta l) := fun l => ptL_state (hAV l)
  -- Step 1: the new hub
  have hex : ∀ l, ∃ θ : Matrix G.A G.A ℂ, IsState θ ∧
      (∀ i, G.traceToM i θ = G.traceToM i (Ω.alpha l)) ∧
      vonNeumannEntropy (Ω.alpha l) - (HAminus * Ω.alpha l).trace.re - δ₀ ≤
        vonNeumannEntropy θ - (HAplus * θ).trace.re := by
    intro l
    have hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧
        ∀ i, G.traceToM i θ₀ = (fun i => G.traceToM i (Ω.alpha l)) i :=
      ⟨Ω.alpha l, hα l, fun _ => rfl⟩
    obtain ⟨θ, h1, h2, h3⟩ := (lem_9_4_proof G HAplus hJp _ hfeas).1
    refine ⟨θ, h1, h2, ?_⟩
    have h4 := lem_9_4_mono_proof G HAplus HAminus hJp hJm δ₀ hAssump _ hfeas
    have h5 := free_le G HAminus hJm (Ω.alpha l) (hα l)
    rw [h3]
    linarith
  choose θ hθ hθM hθF using hex
  have hτl : ∀ l, IsState (θ l ⊗ₖ Ω.beta l) := fun l => kron_state (hθ l) (hβ l)
  have hτ := mix_state Ω.prob hp hp1 _ hτl
  have hagθ := hag θ hθM
  -- Step 2: entropy comparison of the hubs
  have c1 := chi_sum Ω.prob (fun l => θ l ⊗ₖ Ω.beta l) hp hp1 hτl
  have c2 := chi_sum Ω.prob Ω.branchAV hp hp1 hAV
  have c3 : ∑ i, cqStepMI i Ω.prob (fun l => mg (e i) (Ω.branchAV l)) ≤
      ∑ i, cqStepMI i Ω.prob (fun l => θ l ⊗ₖ Ω.beta l) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← step_agree Ω.prob (fun l => mg (e i) (θ l ⊗ₖ Ω.beta l))
      (fun l => mg (e i) (Ω.branchAV l)) i (hagθ i)]
    exact step_mono Ω.prob _ hSSA (e i) hp hp1 hτl i
  have c4 : ∑ l, Ω.prob l * vonNeumannEntropy (θ l ⊗ₖ Ω.beta l) =
      ∑ l, Ω.prob l * vonNeumannEntropy (θ l) +
        ∑ l, Ω.prob l * vonNeumannEntropy (Ω.beta l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ent_kron (hθ l) (hβ l), mul_add]
  have c5 : Ω.condMI_AV_given_L = ∑ l, Ω.prob l * vonNeumannEntropy (Ω.alpha l) +
      ∑ l, Ω.prob l * vonNeumannEntropy (Ω.beta l) -
      ∑ l, Ω.prob l * vonNeumannEntropy (Ω.branchAV l) := by
    unfold LabelledTrial.condMI_AV_given_L
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : mutualInfo (Ω.branchAV l) = vonNeumannEntropy (Ω.alpha l) +
      vonNeumannEntropy (Ω.beta l) - vonNeumannEntropy (Ω.branchAV l) := rfl
    rw [this]; ring
  have c6 : ∑ l, Ω.prob l * vonNeumannEntropy (Ω.alpha l) -
      ∑ l, Ω.prob l * (HAminus * Ω.alpha l).trace.re - δ₀ ≤
      ∑ l, Ω.prob l * vonNeumannEntropy (θ l) -
      ∑ l, Ω.prob l * (HAplus * θ l).trace.re := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      fun l _ => mul_le_mul_of_nonneg_left (hθF l) (hp l)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
    rw [hp1, one_mul] at h
    exact h
  -- the marginals of the hubs
  have m1 : partialTraceRight (∑ l, ((Ω.prob l : ℝ) : ℂ) • (θ l ⊗ₖ Ω.beta l)) =
      ∑ l, ((Ω.prob l : ℝ) : ℂ) • θ l := by
    rw [ptR_mix]
    exact Finset.sum_congr rfl fun l _ => by rw [ptR_kron _ _ (hβ l).2]
  have m2 : partialTraceLeft (∑ l, ((Ω.prob l : ℝ) : ℂ) • (θ l ⊗ₖ Ω.beta l)) =
      ∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.beta l := by
    rw [ptL_mix]
    exact Finset.sum_congr rfl fun l _ => by rw [ptL_kron _ _ (hθ l).2]
  have m3 : partialTraceRight (assocMatrix Ω.unlabelledAVX) =
      ∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.branchAV l := by
    have : assocMatrix Ω.unlabelledAVX =
        ∑ l, ((Ω.prob l : ℝ) : ℂ) • assocMatrix (Ω.branch l) := by
      ext x y
      simp only [assocMatrix, LabelledTrial.unlabelledAVX, Matrix.sum_apply, Matrix.smul_apply]
    rw [this, ptR_mix]
    rfl
  have m4 : partialTraceRight (∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.branchAV l) =
      ∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.alpha l := ptR_mix _ _
  have m5 : partialTraceLeft (∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.branchAV l) =
      ∑ l, ((Ω.prob l : ℝ) : ℂ) • Ω.beta l := ptL_mix _ _
  have hΩ : IsState Ω.unlabelledAVX := mix_state Ω.prob hp hp1 _ Ω.branch_state
  -- Step 3: the star estimate
  have s3 := hStar _ (fun i => G.traceAVXToLeaf i Ω.unlabelledAVX) hτ
    (fun i => by
      rw [traceLeaf_eq, leaf_eq]
      exact mg_state _ (assoc_state G hΩ))
    (fun i => by
      rw [leaf_ptL, m3]
      apply hB
      rw [mg_sum, mg_sum]
      exact (total_agree Ω.prob _ _ i (hagθ i)).symm)
  rw [m1, m2, trace_mix, trace_mix] at s3
  -- Step 4: the lower bound
  have x0 : ∀ j, G.X_leaf j := fun j => Classical.arbitrary _
  have s4 := chain (β := G.X_leaf) hSSA x0 (eBB G) (assocMatrix Ω.unlabelledAVX)
    (assoc_state G hΩ)
  have s5 : vonNeumannEntropy (assocMatrix Ω.unlabelledAVX) =
      vonNeumannEntropy Ω.unlabelledAVX :=
    ent_submatrix (Equiv.prodAssoc G.A G.V G.X) Ω.unlabelledAVX hΩ.1.isHermitian
  have s6 := (gibbs_variational_identity (G.fullHamiltonian HAminus HV Hleaf) Ω.unlabelledAVX
    (full_herm G HAminus HV Hleaf hJm hHV hHl) hΩ).1
  rw [trace_full, m3, m4, m5, trace_mix, trace_mix] at s6
  rw [s5, m3] at s4
  simp only [← traceLeaf_eq] at s4
  rw [Finset.sum_sub_distrib]
  linarith

private lemma zero_prefix {G : VariationalGeometry} (Ω : LabelledTrial G) (i : Fin G.p)
    (u : Ω.Lle i) (h : ¬ 0 < Ω.prefixProb i u) {C : Type} (σ : Ω.L → Matrix C C ℂ) :
    (∑ l : Ω.L, if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then
      ((Ω.prob l : ℝ) : ℂ) • σ l else 0) = 0 := by
  have hnn : ∀ l ∈ (Finset.univ : Finset Ω.L),
      0 ≤ (if (∀ j : {j : Fin G.p // j ≤ i}, l j.1 = u j) then Ω.prob l else 0) := by
    intro l _
    split_ifs
    · exact Ω.prob_nonneg l
    · exact le_rfl
  have h0 : Ω.prefixProb i u = 0 := le_antisymm (not_lt.mp h) (Finset.sum_nonneg hnn)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  refine Finset.sum_eq_zero fun l hl => ?_
  have h2 := h1 l hl
  split_ifs at h2 ⊢
  · rw [h2]; simp
  · rfl

/-- Theorem 9.6 (Variational comparison, prefix condition `(P)`):
under Assumption 9.2, the star MED estimate `[GoI, Prop 4.3]` for `J_+`, and Lieb–Ruskai strong
subadditivity, any labelled trial `Ω` satisfying `(P)` satisfies
`log Z(J_+) - log Z(J_-) ≥ -δ₀ - δ_⋆ - D(Ω_{AVX} ‖ γ) - b^+(Ω) + I(A : V | L)_Ω`. -/
theorem thm_9_6_prefixP_proof (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (Ω : LabelledTrial G) (hP : Ω.SatisfiesPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γ := gibbsState Jminus
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star - quantumRelativeEntropy Ω.unlabelledAVX γ -
        Ω.labelCostPlus + Ω.condMI_AV_given_L := by
  intro Jplus Jminus γ
  have h := core G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar Ω
    (eBB G)
    (by
      intro θ hθ i u
      by_cases hu : 0 < Ω.prefixProb i u
      · have h1 := hP i u hu
        unfold LabelledTrial.prefixBUnnorm LabelledTrial.prefixBProdUnnorm at h1
        simp only [traceAVToB_eq] at h1
        simp only [traceAVToB_kron, hθ]
        exact h1.symm
      · rw [zero_prefix Ω i u hu, zero_prefix Ω i u hu])
    (by
      intro i ρ ρ' h1
      rw [traceAVToB_eq, traceAVToB_eq, h1])
  simp only [← traceAVToB_eq] at h
  exact h

/-- Theorem 9.6 (Variational comparison, strong prefix condition `(P')`):
under `(P')` one may replace `b^+(Ω)` by the smaller label cost `b(Ω)`. -/
theorem thm_9_6_strongPrefixP_proof (G : VariationalGeometry)
    (hSSA : StrongSubadditivityInput)
    (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
    (Hleaf : ∀ i : Fin G.p, Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (hHV : HV.IsHermitian) (hHl : ∀ i, (Hleaf i).IsHermitian)
    (δ₀ δ_star : ℝ)
    (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (hStar : StarMEDEstimate G HAplus HV Hleaf δ_star)
    (Ω : LabelledTrial G) (hP' : Ω.SatisfiesStrongPrefixP) :
    let Jplus := G.fullHamiltonian HAplus HV Hleaf
    let Jminus := G.fullHamiltonian HAminus HV Hleaf
    let γ := gibbsState Jminus
    Real.log (gibbsPartition Jplus) - Real.log (gibbsPartition Jminus) ≥
      -δ₀ - δ_star - quantumRelativeEntropy Ω.unlabelledAVX γ -
        Ω.labelCost + Ω.condMI_AV_given_L := by
  intro Jplus Jminus γ
  have h := core G hSSA HAplus HAminus HV Hleaf hJp hJm hHV hHl δ₀ δ_star hAssump hStar Ω
    (eMV G)
    (by
      intro θ hθ i u
      by_cases hu : 0 < Ω.prefixProb i u
      · have h1 := hP' i u hu
        simp only [traceAVToMV_eq] at h1
        simp only [traceAVToMV_kron, hθ]
        exact h1.symm
      · rw [zero_prefix Ω i u hu, zero_prefix Ω i u hu])
    (B_of_MV G)
  simp only [← traceAVToMV_eq] at h
  exact h

end ThermalTriviality
