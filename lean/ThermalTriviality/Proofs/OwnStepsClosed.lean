-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.TwoScaleLattice
public import ThermalTriviality.Proofs.Section8Core
public import ThermalTriviality.Proofs.BarrierFragments
public import ThermalTriviality.Proofs.WitnessAndDuality
public import ThermalTriviality.Proofs.TwoScale

/-!
# Machine-checked proofs closing the three one-sentence own-paper steps

1. **Remark B.3(ii) (`rem_B_3_ii_lattice_proof`):** derives `‖X† H X - H‖ ≤ 2 J` for any
   single-site unitary `X` (`SupportedOn {x₀} X`) and finite-lattice local Hamiltonian
   `H : LocalHamiltonian Λ` with `maxDegree * strength ≤ J` from disjoint-support commutation
   (`SupportedOn.commute_of_disjoint`) and the operator-norm triangle inequality.
2. **Remark 9.3 (`rem_9_3_ratio_dist_lattice_proof`):** derives both triangle inequalities,
   `(3/4) g ≤ b_i(x)`, `b_i(x)/33 ≤ dist(x, y)`, and `g/44 ≤ dist(x, y)` directly on `Site D`
   from `dist(K_i, K_other) ≥ g`, `x ∈ V_i(1/3)`, and `y ∉ V_i(3/8)`.
3. **Proposition 9.9 (`prop_9_9_lattice_proof`):** proves `LeafEnergySplit` (as well as
   `TwoScaleSplit.near_dim_bound` and `far_dim_bound`) directly from a bounded-strength
   bounded-degree `LocalHamiltonian` on the six pairwise-disjoint site regions of each leaf,
   splitting the local terms into those touching `P_i ∪ Q_i ∪ C_i` (`O(h²)`) and those supported
   inside `F_i ∪ M_i ∪ N_i` (`O(n)`).
-/

@[expose] public section

open Matrix Filter Topology
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace ThermalTriviality

private lemma isHermitian_finset_sum_local {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian := by
  change (∑ k ∈ s, f k)ᴴ = ∑ k ∈ s, f k
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk => (hf k hk).eq

/-! ### Part 1: Remark B.3(ii) single-site unitary energy bound on a local lattice Hamiltonian -/

section RemarkB3Lattice

private lemma opNorm_mul_le_local {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  exact Matrix.l2_opNorm_mul A B

private lemma opNorm_sub_le_local {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  exact norm_sub_le A B

private lemma opNorm_sum_le_local {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    opNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, opNorm (f k) := by
  unfold opNorm
  exact norm_sum_le s f

private lemma opNorm_nonneg_local {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : 0 ≤ opNorm A := by
  unfold opNorm
  exact norm_nonneg A

private lemma opNorm_conj_sub_le_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX1 : Xᴴ * X = 1) (hX2 : X * Xᴴ = 1) :
    opNorm (Xᴴ * A * X - A) ≤ 2 * opNorm A := by
  have hX_le : opNorm X ≤ 1 := opNorm_le_one_of_conjTranspose_mul_self hX1
  have hXh_le : opNorm Xᴴ ≤ 1 := by
    refine opNorm_le_one_of_conjTranspose_mul_self ?_
    simpa [conjTranspose_conjTranspose] using hX2
  have hA0 : 0 ≤ opNorm A := opNorm_nonneg_local A
  have hX0 : 0 ≤ opNorm X := opNorm_nonneg_local X
  have hXhA_le : opNorm (Xᴴ * A) ≤ opNorm A := by
    calc opNorm (Xᴴ * A)
        ≤ opNorm Xᴴ * opNorm A := opNorm_mul_le_local Xᴴ A
      _ ≤ 1 * opNorm A := mul_le_mul_of_nonneg_right hXh_le hA0
      _ = opNorm A := one_mul _
  have hconj : opNorm (Xᴴ * A * X) ≤ opNorm A := by
    calc opNorm (Xᴴ * A * X)
        ≤ opNorm (Xᴴ * A) * opNorm X := opNorm_mul_le_local (Xᴴ * A) X
      _ ≤ opNorm A * opNorm X := mul_le_mul_of_nonneg_right hXhA_le hX0
      _ ≤ opNorm A * 1 := mul_le_mul_of_nonneg_left hX_le hA0
      _ = opNorm A := mul_one _
  calc opNorm (Xᴴ * A * X - A)
      ≤ opNorm (Xᴴ * A * X) + opNorm A := opNorm_sub_le_local _ _
    _ ≤ opNorm A + opNorm A := by linarith
    _ = 2 * opNorm A := by ring

/-- Single-site unitary energy-change bound on a finite-lattice local Hamiltonian:
if `X` is a unitary supported on `{x₀}` (`x₀ ∈ Λ`) and `H` is a `LocalHamiltonian` on `Λ` with
`H.maxDegree * H.strength ≤ J`, then `‖X† H X - H‖ ≤ 2 J`. -/
theorem opNorm_singleSiteUnitary_conj_sub_le {D d : ℕ} {Λ : Finset (Site D)}
    (H : LocalHamiltonian (d := d) Λ)
    (J : ℝ) (hJ_bound : (H.maxDegree : ℝ) * H.strength ≤ J)
    (x₀ : Site D) (hx₀ : x₀ ∈ Λ)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hX1 : Xᴴ * X = 1) (hX2 : X * Xᴴ = 1) (hXsupp : SupportedOn {x₀} X) :
    opNorm (Xᴴ * H.total * X - H.total) ≤ 2 * J := by
  let T₀ : Finset (Fin H.numTerms) := Finset.univ.filter (fun k => x₀ ∈ H.supp k)
  have hdiff :
      Xᴴ * H.total * X - H.total =
        ∑ k ∈ T₀, (Xᴴ * H.term k * X - H.term k) := by
    unfold LocalHamiltonian.total
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hxnot : x₀ ∉ H.supp k := by
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    have hdisj : Disjoint ({x₀} : Finset (Site D)) (H.supp k) :=
      Finset.disjoint_singleton_left.mpr hxnot
    have hcomm : X * H.term k = H.term k * X :=
      SupportedOn.commute_of_disjoint hXsupp (H.term_supp k) hdisj
    have hcomm' : H.term k * X = X * H.term k := hcomm.symm
    calc Xᴴ * H.term k * X - H.term k
        = Xᴴ * (H.term k * X) - H.term k := by rw [Matrix.mul_assoc]
      _ = Xᴴ * (X * H.term k) - H.term k := by rw [hcomm']
      _ = (Xᴴ * X) * H.term k - H.term k := by rw [Matrix.mul_assoc]
      _ = 1 * H.term k - H.term k := by rw [hX1]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  rw [hdiff]
  have hcard : (T₀.card : ℝ) ≤ (H.maxDegree : ℝ) := by
    exact_mod_cast H.degree_bound x₀ hx₀
  calc opNorm (∑ k ∈ T₀, (Xᴴ * H.term k * X - H.term k))
      ≤ ∑ k ∈ T₀, opNorm (Xᴴ * H.term k * X - H.term k) := opNorm_sum_le_local _ _
    _ ≤ ∑ _k ∈ T₀, (2 * H.strength) := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc opNorm (Xᴴ * H.term k * X - H.term k)
            ≤ 2 * opNorm (H.term k) := opNorm_conj_sub_le_of_unitary hX1 hX2
          _ ≤ 2 * H.strength := by linarith [H.term_norm k]
    _ = (T₀.card : ℝ) * (2 * H.strength) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.maxDegree : ℝ) * (2 * H.strength) := by
        exact mul_le_mul_of_nonneg_right hcard (by linarith [H.strength_nonneg])
    _ = 2 * ((H.maxDegree : ℝ) * H.strength) := by ring
    _ ≤ 2 * J := by linarith

/-- Remark B.3(ii) with the single-site unitary local-Hamiltonian energy bound `‖X† H X - H‖ ≤ 2 J`
proved directly in Lean rather than assumed. -/
theorem rem_B_3_ii_lattice_proof (β J : ℝ) (hβ : 0 < β) (hJ : 0 < J) :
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
    (∀ {D d : ℕ} (_hd : 1 ≤ d) {Λ : Finset (Site D)}
        (H : LocalHamiltonian (d := d) Λ),
        (H.maxDegree : ℝ) * H.strength ≤ J →
        ∀ (x₀ : Site D), x₀ ∈ Λ →
        ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        Xᴴ * X = 1 → X * Xᴴ = 1 → SupportedOn {x₀} X →
        let ρβ := gibbsState (((β : ℝ) : ℂ) • H.total)
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ =
          β * (ρβ * (Xᴴ * H.total * X - H.total)).trace.re ∧
        quantumRelativeEntropy (X * ρβ * Xᴴ) ρβ ≤ 2 * β * J) := by
  have hbase := rem_B_3_ii_proof β J hβ hJ
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  intro D d hd Λ H hJ_bound x₀ hx₀ X hX1 hX2 hXsupp
  have : Nonempty (Config Λ d) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hH_herm : H.total.IsHermitian := by
    unfold LocalHamiltonian.total
    exact isHermitian_finset_sum_local Finset.univ H.term fun k _ => H.term_herm k
  have hM : opNorm (Xᴴ * H.total * X - H.total) ≤ 2 * J :=
    opNorm_singleSiteUnitary_conj_sub_le H J hJ_bound x₀ hx₀ X hX1 hX2 hXsupp
  exact hbase.2.2.2 H.total X hH_herm hX1 hX2 hM

end RemarkB3Lattice

/-! ### Part 2: Remark 9.3 geometric ratio-cell distance bound on `Site D` -/

section Remark93Lattice

private lemma distToSet_attained {D : ℕ} (x : Site D) {S : Finset (Site D)} (hS : S.Nonempty) :
    ∃ u ∈ S, siteDist x u = distToSet x S := by
  unfold distToSet
  rw [dif_pos hS]
  have hmem := Finset.min'_mem (S.image (siteDist x)) (hS.image _)
  rcases Finset.mem_image.mp hmem with ⟨u, huS, hu_eq⟩
  exact ⟨u, huS, hu_eq⟩

private lemma distToSet_le_siteDist {D : ℕ} (x : Site D) {S : Finset (Site D)}
    {u : Site D} (hu : u ∈ S) : distToSet x S ≤ siteDist x u := by
  have hS : S.Nonempty := ⟨u, hu⟩
  unfold distToSet
  rw [dif_pos hS]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

private lemma distToSet_triangle_nat {D : ℕ} (x y : Site D) {S : Finset (Site D)}
    (hS : S.Nonempty) : distToSet y S ≤ distToSet x S + siteDist x y := by
  rcases distToSet_attained x hS with ⟨u, huS, hu_eq⟩
  calc distToSet y S
      ≤ siteDist y u := distToSet_le_siteDist y huS
    _ ≤ siteDist y x + siteDist x u := siteDist_triangle y x u
    _ = siteDist x y + distToSet x S := by rw [siteDist_symm y x, hu_eq]
    _ = distToSet x S + siteDist x y := Nat.add_comm _ _

/-- Remark 9.3 on `Site D`: for nonempty regions `K_i, K_other ⊆ ℤ^D` at mutual `ℓ₁`-distance
at least `g`, every `x ∈ V_i(1/3)` (`d_i(x) ≤ (1/3) b_i(x)`) and every `y` outside `V_i(3/8)`
(`(3/8) b_i(y) ≤ d_i(y)`) satisfy `b_i(x)/33 ≤ dist(x, y)`, `(3/4) g ≤ b_i(x)`, and
`g/44 ≤ dist(x, y)`. Both triangle inequalities and `(3/4) g ≤ b_i(x)` are proved directly. -/
theorem rem_9_3_ratio_dist_lattice_proof {D : ℕ} (K_i K_other : Finset (Site D))
    (hKi : K_i.Nonempty) (hKo : K_other.Nonempty)
    (g : ℕ) (hsep : ∀ u ∈ K_i, ∀ v ∈ K_other, g ≤ siteDist u v)
    (x y : Site D)
    (hU : (distToSet x K_i : ℝ) ≤ (1 / 3 : ℝ) * (distToSet x K_other : ℝ))
    (hExt : (3 / 8 : ℝ) * (distToSet y K_other : ℝ) ≤ (distToSet y K_i : ℝ)) :
    (distToSet x K_other : ℝ) / 33 ≤ (siteDist x y : ℝ) ∧
    (3 / 4 : ℝ) * (g : ℝ) ≤ (distToSet x K_other : ℝ) ∧
    (g : ℝ) / 44 ≤ (siteDist x y : ℝ) := by
  have htri_d_nat : distToSet y K_i ≤ distToSet x K_i + siteDist x y :=
    distToSet_triangle_nat x y hKi
  have htri_b_nat : distToSet x K_other ≤ distToSet y K_other + siteDist x y := by
    simpa [siteDist_symm y x] using distToSet_triangle_nat y x hKo
  have htri_d : (distToSet y K_i : ℝ) ≤ (distToSet x K_i : ℝ) + (siteDist x y : ℝ) := by
    exact_mod_cast htri_d_nat
  have htri_b : (distToSet x K_other : ℝ) - (siteDist x y : ℝ) ≤ (distToSet y K_other : ℝ) := by
    have hcast : (distToSet x K_other : ℝ) ≤ (distToSet y K_other : ℝ) + (siteDist x y : ℝ) := by
      exact_mod_cast htri_b_nat
    linarith
  have hsep_add_nat : g ≤ distToSet x K_i + distToSet x K_other := by
    rcases distToSet_attained x hKi with ⟨u, hu, hu_eq⟩
    rcases distToSet_attained x hKo with ⟨v, hv, hv_eq⟩
    calc g ≤ siteDist u v := hsep u hu v hv
      _ ≤ siteDist u x + siteDist x v := siteDist_triangle u x v
      _ = siteDist x u + siteDist x v := by rw [siteDist_symm u x]
      _ = distToSet x K_i + distToSet x K_other := by rw [hu_eq, hv_eq]
  have hsep_add : (g : ℝ) ≤ (distToSet x K_i : ℝ) + (distToSet x K_other : ℝ) := by
    exact_mod_cast hsep_add_nat
  have hbi : (3 / 4 : ℝ) * (g : ℝ) ≤ (distToSet x K_other : ℝ) := by linarith
  have hbase := rem_9_3_ratio_dist_proof
    (distToSet x K_i : ℝ) (distToSet x K_other : ℝ)
    (distToSet y K_i : ℝ) (distToSet y K_other : ℝ)
    (siteDist x y : ℝ) (g : ℝ) hU hExt htri_b htri_d
  exact ⟨hbase.1, hbi, hbase.2 hbi⟩

end Remark93Lattice

/-! ### Part 3: Proposition 9.9 — proving `LeafEnergySplit` from local lattice terms -/

section Prop99Lattice

private lemma opNorm_reindexMat_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (A : Matrix α α ℂ) :
    opNorm (reindexMat e A) ≤ opNorm A := by
  have hA0 : 0 ≤ opNorm A := opNorm_nonneg_local A
  rw [opNorm_le_iff_sum_sq (reindexMat e A) hA0]
  intro v
  let w : α → ℂ := fun a => v (e.symm a)
  have hmul : ∀ b : β, ((reindexMat e A) *ᵥ v) b = (A *ᵥ w) (e b) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, reindexMat, w]
    exact Fintype.sum_equiv e (fun b' => A (e b) (e b') * v b')
      (fun a' => A (e b) a' * v (e.symm a')) (fun b' => by simp)
  have hsum_lhs : ∑ b : β, ‖((reindexMat e A) *ᵥ v) b‖ ^ 2 = ∑ a : α, ‖(A *ᵥ w) a‖ ^ 2 := by
    calc ∑ b : β, ‖((reindexMat e A) *ᵥ v) b‖ ^ 2
        = ∑ b : β, ‖(A *ᵥ w) (e b)‖ ^ 2 := Finset.sum_congr rfl fun b _ => by rw [hmul b]
      _ = ∑ a : α, ‖(A *ᵥ w) a‖ ^ 2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hsum_rhs : ∑ b : β, ‖v b‖ ^ 2 = ∑ a : α, ‖w a‖ ^ 2 := by
    exact Fintype.sum_equiv e (fun b => ‖v b‖ ^ 2) (fun a => ‖w a‖ ^ 2) (fun b => by simp [w])
  rw [hsum_lhs, hsum_rhs]
  exact (opNorm_le_iff_sum_sq A hA0).mp le_rfl w

private lemma isHermitian_reindexMat {α β : Type*} (e : β ≃ α) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) : (reindexMat e A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, reindexMat]
  have hxy := congrFun (congrFun hA.eq (e x)) (e y)
  simpa [Matrix.conjTranspose_apply] using hxy

/-- Cardinality of a set of local terms whose support intersects a region `R ⊆ Λ` is bounded by
`H.maxDegree * R.card`. -/
private lemma card_terms_touching_le {D d : ℕ} {Λ : Finset (Site D)}
    (H : LocalHamiltonian (d := d) Λ) {R : Finset (Site D)} (hR : R ⊆ Λ)
    (T : Finset (Fin H.numTerms)) (hT : ∀ k ∈ T, ∃ x ∈ R, x ∈ H.supp k) :
    T.card ≤ H.maxDegree * R.card := by
  have hsub : T ⊆ R.biUnion (fun x => Finset.univ.filter fun k : Fin H.numTerms => x ∈ H.supp k) := by
    intro k hk
    rcases hT k hk with ⟨x, hxR, hxk⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxR, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩⟩
  calc T.card
      ≤ (R.biUnion (fun x => Finset.univ.filter fun k : Fin H.numTerms => x ∈ H.supp k)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ R, (Finset.univ.filter fun k : Fin H.numTerms => x ∈ H.supp k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ R, H.maxDegree :=
        Finset.sum_le_sum fun x hx => H.degree_bound x (hR hx)
    _ = R.card * H.maxDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ = H.maxDegree * R.card := Nat.mul_comm _ _

/-- Restricting a block-diagonal operator `A` (acting as identity on the first factor `α`) to the
second factor `β` preserves `opNorm` up to `≤`. -/
private lemma opNorm_block_restrict_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (a₀ : α) (A : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ)
    (hAB : ∀ p q : α × β, A p q = if p.1 = q.1 then B p.2 q.2 else 0) :
    opNorm B ≤ opNorm A := by
  have hA0 : 0 ≤ opNorm A := opNorm_nonneg_local A
  rw [opNorm_le_iff_sum_sq B hA0]
  intro v
  let v_ext : α × β → ℂ := fun p => if p.1 = a₀ then v p.2 else 0
  have hAv : ∀ p : α × β, (A *ᵥ v_ext) p = if p.1 = a₀ then (B *ᵥ v) p.2 else 0 := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α,
        ∑ b : β, A p (a, b) * v_ext (a, b) =
          if a = a₀ then ∑ b : β, A p (a₀, b) * v b else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp [v_ext]
      · simp [v_ext, ha]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ a₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hp : p.1 = a₀
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hAB p (a₀, b), if_pos hp]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hAB p (a₀, b), if_neg hp, zero_mul]
  have hlhs : ∑ p : α × β, ‖(A *ᵥ v_ext) p‖ ^ 2 = ∑ b : β, ‖(B *ᵥ v) b‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : α,
        ∑ b : β, ‖(A *ᵥ v_ext) (a, b)‖ ^ 2 =
          if a = a₀ then ∑ b : β, ‖(B *ᵥ v) b‖ ^ 2 else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp [hAv]
      · simp [hAv, ha]
    simp_rw [hrow]
    rw [Finset.sum_ite_eq' Finset.univ a₀]
    simp
  have hrhs : ∑ p : α × β, ‖v_ext p‖ ^ 2 = ∑ b : β, ‖v b‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : α,
        ∑ b : β, ‖v_ext (a, b)‖ ^ 2 = if a = a₀ then ∑ b : β, ‖v b‖ ^ 2 else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp [v_ext]
      · simp [v_ext, ha]
    simp_rw [hrow]
    rw [Finset.sum_ite_eq' Finset.univ a₀]
    simp
  have hbound := (opNorm_le_iff_sum_sq A hA0).mp le_rfl v_ext
  rw [hlhs, hrhs] at hbound
  exact hbound

/-- Prove `LeafEnergySplit` directly from bounded-strength, bounded-degree local lattice leaf
Hamiltonians `H_lat` on `L.leafSites i` (with nonempty term supports). -/
theorem leafEnergySplit_of_localHamiltonian {D d maxDeg : ℕ} {hd : 2 ≤ d}
    {J_loc : ℝ} (hJloc : 0 < J_loc) {G : VariationalGeometry}
    (L : LatticeTwoScaleSplit (D := D) hd G)
    (H_lat : ∀ i : Fin G.p, LocalHamiltonian (d := d) (L.leafSites i))
    (hDeg : ∀ i, (H_lat i).maxDegree ≤ maxDeg)
    (hStr : ∀ i, (H_lat i).strength ≤ J_loc)
    (hNonemptySupp : ∀ i k, ((H_lat i).supp k).Nonempty) :
    LeafEnergySplit (L.toTwoScaleSplit maxDeg J_loc hJloc) (L.leafHamiltonian H_lat) := by
  classical
  intro i
  set S := L.toTwoScaleSplit maxDeg J_loc hJloc
  set H := H_lat i
  let T_near : Finset (Fin H.numTerms) :=
    Finset.univ.filter fun k => ¬ Disjoint (H.supp k) (L.nearSites i)
  let T_far : Finset (Fin H.numTerms) :=
    Finset.univ.filter fun k => Disjoint (H.supp k) (L.nearSites i)
  let Hnear_lat : Matrix (Config (L.leafSites i) d) (Config (L.leafSites i) d) ℂ :=
    ∑ k ∈ T_near, H.term k
  let Hfar_lat : Matrix (Config (L.leafSites i) d) (Config (L.leafSites i) d) ℂ :=
    ∑ k ∈ T_far, H.term k
  have hsplit_lat : H.total = Hnear_lat + Hfar_lat := by
    unfold LocalHamiltonian.total
    symm
    exact Finset.sum_filter_not_add_sum_filter Finset.univ
      (fun k => Disjoint (H.supp k) (L.nearSites i)) H.term
  -- Hermitian properties
  have hHnear_lat_herm : Hnear_lat.IsHermitian :=
    isHermitian_finset_sum_local T_near H.term fun k _ => H.term_herm k
  have hHfar_lat_herm : Hfar_lat.IsHermitian :=
    isHermitian_finset_sum_local T_far H.term fun k _ => H.term_herm k
  -- Transport Hnear to G.X_leaf i × G.B i
  let Hnear : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
    reindexMat (L.leafConfigEquiv i) Hnear_lat
  have hHnear_herm : Hnear.IsHermitian := isHermitian_reindexMat _ hHnear_lat_herm
  -- Support of Hfar_lat on farSites i
  have hHfar_supp : SupportedOn (L.farSites i) Hfar_lat := by
    refine SupportedOn.sum T_far (L.farSites i) (fun k => H.term k) fun k hk => ?_
    have hdisj : Disjoint (H.supp k) (L.nearSites i) := (Finset.mem_filter.mp hk).2
    have hsub_far : H.supp k ⊆ L.farSites i := by
      intro x hx
      have hxleaf := H.supp_sub k hx
      rcases Finset.mem_union.mp hxleaf with hxnear | hxfar
      · exact absurd hxnear (Finset.disjoint_left.mp hdisj hx)
      · exact hxfar
    exact SupportedOn.mono hsub_far (H.term_supp k)
  -- Dummy near configurations (using d ≥ 2 -> 0 : Fin d)
  let c₀ : Config (L.C_sites i) d := fun _ => ⟨0, by omega⟩
  let p₀ : Config (L.P_sites i) d := fun _ => ⟨0, by omega⟩
  let q₀ : Config (L.Q_sites i) d := fun _ => ⟨0, by omega⟩
  -- Define Hfar on F_i × M_i × N_i by evaluating Hfar_lat at dummy near configuration
  let Hfar : Matrix (Config (L.F_sites i) d × Config (L.M_sites i) d × Config (L.N_sites i) d)
                    (Config (L.F_sites i) d × Config (L.M_sites i) d × Config (L.N_sites i) d) ℂ :=
    fun a b =>
      Hfar_lat (L.splitToConfigEquiv i ((c₀, a.1), (p₀, a.2.1), (q₀, a.2.2)))
               (L.splitToConfigEquiv i ((c₀, b.1), (p₀, b.2.1), (q₀, b.2.2)))
  have hHfar_herm : Hfar.IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply]
    have h := congrFun (congrFun hHfar_lat_herm.eq
      (L.splitToConfigEquiv i ((c₀, a.1), (p₀, a.2.1), (q₀, a.2.2))))
      (L.splitToConfigEquiv i ((c₀, b.1), (p₀, b.2.1), (q₀, b.2.2)))
    simpa [Hfar, Matrix.conjTranspose_apply] using h
  -- Equivalence of agreement outside farSites i with near-component equality
  have hagree_iff :
      ∀ (x y : (Config (L.C_sites i) d × Config (L.F_sites i) d) ×
               (Config (L.P_sites i) d × Config (L.M_sites i) d) ×
               (Config (L.Q_sites i) d × Config (L.N_sites i) d)),
        (∀ z : {z : Site D // z ∈ L.leafSites i}, z.1 ∉ L.farSites i →
          L.splitToConfigEquiv i x z = L.splitToConfigEquiv i y z) ↔
        (x.1.1 = y.1.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2.1 = y.2.2.1) := by
    intro x y
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · funext z
        have hnot : z.1 ∉ L.farSites i :=
          Finset.disjoint_left.mp (L.disj_near_far i) (by simp [LatticeTwoScaleSplit.nearSites, z.2])
        have hz := hall ⟨z.1, by simp [LatticeTwoScaleSplit.leafSites, LatticeTwoScaleSplit.nearSites, z.2]⟩ hnot
        simpa [LatticeTwoScaleSplit.splitToConfigEquiv, z.2] using hz
      · funext z
        have hnot : z.1 ∉ L.farSites i :=
          Finset.disjoint_left.mp (L.disj_near_far i) (by simp [LatticeTwoScaleSplit.nearSites, z.2])
        have hC : z.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_PC i) z.2
        have hF : z.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_PF i) z.2
        have hz := hall ⟨z.1, by simp [LatticeTwoScaleSplit.leafSites, LatticeTwoScaleSplit.nearSites, z.2]⟩ hnot
        simpa [LatticeTwoScaleSplit.splitToConfigEquiv, hC, hF, z.2] using hz
      · funext z
        have hnot : z.1 ∉ L.farSites i :=
          Finset.disjoint_left.mp (L.disj_near_far i) (by simp [LatticeTwoScaleSplit.nearSites, z.2])
        have hC : z.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_QC i) z.2
        have hF : z.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_QF i) z.2
        have hP : z.1 ∉ L.P_sites i := Finset.disjoint_right.mp (L.disj_PQ i) z.2
        have hM : z.1 ∉ L.M_sites i := Finset.disjoint_right.mp (L.disj_MQ i) z.2
        have hz := hall ⟨z.1, by simp [LatticeTwoScaleSplit.leafSites, LatticeTwoScaleSplit.nearSites, z.2]⟩ hnot
        simpa [LatticeTwoScaleSplit.splitToConfigEquiv, hC, hF, hP, hM, z.2] using hz
    · rintro ⟨hCeq, hPeq, hQeq⟩ z hznot
      have hznear : z.1 ∈ L.nearSites i := by
        rcases Finset.mem_union.mp z.2 with h1 | h2
        · exact h1
        · exact absurd h2 hznot
      have hFnot : z.1 ∉ L.F_sites i := fun hF =>
        hznot (by simp [LatticeTwoScaleSplit.farSites, hF])
      have hMnot : z.1 ∉ L.M_sites i := fun hM =>
        hznot (by simp [LatticeTwoScaleSplit.farSites, hM])
      simp only [LatticeTwoScaleSplit.splitToConfigEquiv, Equiv.coe_fn_mk, hFnot, hMnot, ↓reduceDIte]
      by_cases hC : z.1 ∈ L.C_sites i
      · simp [hC, hCeq]
      · by_cases hP : z.1 ∈ L.P_sites i
        · simp [hC, hP, hPeq]
        · have hQ : z.1 ∈ L.Q_sites i := by
            simp only [LatticeTwoScaleSplit.nearSites, Finset.mem_union] at hznear
            rcases hznear with (hp | hq) | hc
            · exact absurd hp hP
            · exact hq
            · exact absurd hc hC
          simp [hC, hP, hQ, hQeq]
  -- Verify matrix entry decomposition on split coordinates
  have hHfar_entry :
      ∀ x y : (Config (L.C_sites i) d × Config (L.F_sites i) d) ×
              (Config (L.P_sites i) d × Config (L.M_sites i) d) ×
              (Config (L.Q_sites i) d × Config (L.N_sites i) d),
        Hfar_lat (L.splitToConfigEquiv i x) (L.splitToConfigEquiv i y) =
          if x.1.1 = y.1.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2.1 = y.2.2.1 then
            Hfar (x.1.2, x.2.1.2, x.2.2.2) (y.1.2, y.2.1.2, y.2.2.2)
          else 0 := by
    rcases hHfar_supp with ⟨Hloc, hHloc⟩
    intro x y
    have hfar_eq : ∀ t : (Config (L.C_sites i) d × Config (L.F_sites i) d) ×
                         (Config (L.P_sites i) d × Config (L.M_sites i) d) ×
                         (Config (L.Q_sites i) d × Config (L.N_sites i) d),
        ∀ z : {z : Site D // z ∈ L.farSites i ∩ L.leafSites i},
          L.splitToConfigEquiv i t ⟨z.1, (Finset.mem_inter.mp z.2).2⟩ =
          L.splitToConfigEquiv i ((c₀, t.1.2), (p₀, t.2.1.2), (q₀, t.2.2.2))
            ⟨z.1, (Finset.mem_inter.mp z.2).2⟩ := by
      intro t z
      have hzfar : z.1 ∈ L.farSites i := (Finset.mem_inter.mp z.2).1
      have hC : z.1 ∉ L.C_sites i := fun h =>
        Finset.disjoint_left.mp (L.disj_near_far i)
          (by simp [LatticeTwoScaleSplit.nearSites, h]) hzfar
      have hP : z.1 ∉ L.P_sites i := fun h =>
        Finset.disjoint_left.mp (L.disj_near_far i)
          (by simp [LatticeTwoScaleSplit.nearSites, h]) hzfar
      have hQ : z.1 ∉ L.Q_sites i := fun h =>
        Finset.disjoint_left.mp (L.disj_near_far i)
          (by simp [LatticeTwoScaleSplit.nearSites, h]) hzfar
      simp [LatticeTwoScaleSplit.splitToConfigEquiv, hC, hP, hQ]
    rw [hHloc]
    by_cases hcond : x.1.1 = y.1.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2.1 = y.2.2.1
    · rw [if_pos ((hagree_iff x y).mpr hcond), if_pos hcond]
      dsimp only [Hfar]
      rw [hHloc]
      have h0 : ∀ z : {z : Site D // z ∈ L.leafSites i}, z.1 ∉ L.farSites i →
          L.splitToConfigEquiv i ((c₀, x.1.2), (p₀, x.2.1.2), (q₀, x.2.2.2)) z =
          L.splitToConfigEquiv i ((c₀, y.1.2), (p₀, y.2.1.2), (q₀, y.2.2.2)) z :=
        (hagree_iff ((c₀, x.1.2), (p₀, x.2.1.2), (q₀, x.2.2.2))
                    ((c₀, y.1.2), (p₀, y.2.1.2), (q₀, y.2.2.2))).mpr ⟨rfl, rfl, rfl⟩
      rw [if_pos h0]
      congr 1 <;> funext z
      · exact hfar_eq x z
      · exact hfar_eq y z
    · rw [if_neg (fun h => hcond ((hagree_iff x y).mp h)), if_neg hcond]
  -- Operator norm of Hnear
  have hT_near_card : T_near.card ≤ H.maxDegree * (L.nearSites i).card := by
    refine card_terms_touching_le H Finset.subset_union_left T_near fun k hk => ?_
    have hnd : ¬ Disjoint (H.supp k) (L.nearSites i) := (Finset.mem_filter.mp hk).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxk, hxnear⟩
    exact ⟨x, hxnear, hxk⟩
  have hnear_card : (L.nearSites i).card ≤ (L.P_sites i).card + (L.Q_sites i).card + (L.C_sites i).card := by
    unfold LatticeTwoScaleSplit.nearSites
    calc ((L.P_sites i ∪ L.Q_sites i) ∪ L.C_sites i).card
        ≤ (L.P_sites i ∪ L.Q_sites i).card + (L.C_sites i).card := Finset.card_union_le _ _
      _ ≤ (L.P_sites i).card + (L.Q_sites i).card + (L.C_sites i).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hJC_bound : (maxDeg : ℝ) * J_loc * max L.C₁ 1 ≤ S.J_loc * S.C₁ := by
    change (maxDeg : ℝ) * J_loc * max L.C₁ 1 ≤
      LatticeTwoScaleSplit.effJ d maxDeg J_loc * LatticeTwoScaleSplit.effC₁ d L.C₁
    unfold LatticeTwoScaleSplit.effJ LatticeTwoScaleSplit.effC₁
    have hlog : 0 < Real.log (d : ℝ) := LatticeTwoScaleSplit.log_d_pos hd
    have hlog_ne : Real.log (d : ℝ) ≠ 0 := hlog.ne'
    have hmc : 0 ≤ max L.C₁ 1 := le_trans zero_le_one (le_max_right _ _)
    have hcalc :
        ((maxDeg : ℝ) * J_loc / Real.log (d : ℝ) + 1) * (max L.C₁ 1 * Real.log (d : ℝ)) =
          (maxDeg : ℝ) * J_loc * max L.C₁ 1 + max L.C₁ 1 * Real.log (d : ℝ) := by
      field_simp
    rw [hcalc]
    nlinarith
  have hHnear_norm : opNorm Hnear ≤ S.J_loc * S.C₁ * S.h ^ 2 := by
    have h1 : opNorm Hnear ≤ opNorm Hnear_lat := opNorm_reindexMat_le _ _
    have h2 : opNorm Hnear_lat ≤ (T_near.card : ℝ) * H.strength := by
      calc opNorm Hnear_lat
          ≤ ∑ k ∈ T_near, opNorm (H.term k) := opNorm_sum_le_local _ _
        _ ≤ ∑ _k ∈ T_near, H.strength := Finset.sum_le_sum fun k _ => H.term_norm k
        _ = (T_near.card : ℝ) * H.strength := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (T_near.card : ℝ) ≤ (maxDeg : ℝ) * (L.C₁ * L.h ^ 2) := by
      have hdegR : (H.maxDegree : ℝ) ≤ (maxDeg : ℝ) := by exact_mod_cast hDeg i
      have hcardR : ((L.nearSites i).card : ℝ) ≤ L.C₁ * L.h ^ 2 := by
        have hnc : ((L.nearSites i).card : ℝ) ≤
            ((L.P_sites i).card + (L.Q_sites i).card + (L.C_sites i).card : ℝ) := by
          exact_mod_cast hnear_card
        exact hnc.trans (L.near_site_bound i)
      have htR : (T_near.card : ℝ) ≤ (H.maxDegree : ℝ) * ((L.nearSites i).card : ℝ) := by
        exact_mod_cast hT_near_card
      calc (T_near.card : ℝ)
          ≤ (H.maxDegree : ℝ) * ((L.nearSites i).card : ℝ) := htR
        _ ≤ (maxDeg : ℝ) * (L.C₁ * L.h ^ 2) :=
            mul_le_mul hdegR hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h4 : (T_near.card : ℝ) * H.strength ≤ (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.h ^ 2 := by
      have hstr := hStr i
      have hC_le : L.C₁ ≤ max L.C₁ 1 := le_max_left _ _
      have hC0 : 0 ≤ L.C₁ := L.hC₁.le
      have hsq : 0 ≤ L.h ^ 2 := sq_nonneg L.h
      have hMJ : 0 ≤ (maxDeg : ℝ) * J_loc := mul_nonneg (Nat.cast_nonneg _) hJloc.le
      have hMJC_nn : 0 ≤ (maxDeg : ℝ) * (L.C₁ * L.h ^ 2) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC0 hsq)
      calc (T_near.card : ℝ) * H.strength
          ≤ ((maxDeg : ℝ) * (L.C₁ * L.h ^ 2)) * J_loc :=
            mul_le_mul h3 hstr H.strength_nonneg hMJC_nn
        _ = L.C₁ * ((maxDeg : ℝ) * J_loc * L.h ^ 2) := by ring
        _ ≤ max L.C₁ 1 * ((maxDeg : ℝ) * J_loc * L.h ^ 2) :=
            mul_le_mul_of_nonneg_right hC_le (mul_nonneg hMJ hsq)
        _ = (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.h ^ 2 := by ring
    have h5 : (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.h ^ 2 ≤ S.J_loc * S.C₁ * S.h ^ 2 := by
      change (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.h ^ 2 ≤ S.J_loc * S.C₁ * L.h ^ 2
      exact mul_le_mul_of_nonneg_right hJC_bound (sq_nonneg L.h)
    linarith
  -- Operator norm of Hfar
  have hT_far_card : T_far.card ≤ H.maxDegree * (L.farSites i).card := by
    refine card_terms_touching_le H Finset.subset_union_right T_far fun k hk => ?_
    have hdisj : Disjoint (H.supp k) (L.nearSites i) := (Finset.mem_filter.mp hk).2
    rcases hNonemptySupp i k with ⟨x, hxk⟩
    have hxleaf := H.supp_sub k hxk
    rcases Finset.mem_union.mp hxleaf with hxnear | hxfar
    · exact absurd hxnear (Finset.disjoint_left.mp hdisj hxk)
    · exact ⟨x, hxfar, hxk⟩
  have hfar_card : (L.farSites i).card ≤ (L.M_sites i).card + (L.N_sites i).card + (L.F_sites i).card := by
    unfold LatticeTwoScaleSplit.farSites
    calc ((L.F_sites i ∪ L.M_sites i) ∪ L.N_sites i).card
        ≤ (L.F_sites i ∪ L.M_sites i).card + (L.N_sites i).card := Finset.card_union_le _ _
      _ ≤ (L.F_sites i).card + (L.M_sites i).card + (L.N_sites i).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = (L.M_sites i).card + (L.N_sites i).card + (L.F_sites i).card := by omega
  -- Pair near/far tuple to apply opNorm_block_restrict_le
  let eNF :
      ((Config (L.C_sites i) d × Config (L.P_sites i) d × Config (L.Q_sites i) d) ×
       (Config (L.F_sites i) d × Config (L.M_sites i) d × Config (L.N_sites i) d)) ≃
      Config (L.leafSites i) d :=
    { toFun := fun t => L.splitToConfigEquiv i ((t.1.1, t.2.1), (t.1.2.1, t.2.2.1), (t.1.2.2, t.2.2.2))
      invFun := fun σ =>
        let s := (L.splitToConfigEquiv i).symm σ
        ((s.1.1, s.2.1.1, s.2.2.1), (s.1.2, s.2.1.2, s.2.2.2))
      left_inv := fun t => by simp
      right_inv := fun σ => by simp }
  have hHfar_le_lat : opNorm Hfar ≤ opNorm Hfar_lat := by
    calc opNorm Hfar
        ≤ opNorm (reindexMat eNF Hfar_lat) := by
          refine opNorm_block_restrict_le (c₀, p₀, q₀) (reindexMat eNF Hfar_lat) Hfar fun p q => ?_
          change Hfar_lat (L.splitToConfigEquiv i ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
                          (L.splitToConfigEquiv i ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2))) = _
          rw [hHfar_entry]
          have hiff : (p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.1.2.2) ↔ p.1 = q.1 := by
            rcases p.1 with ⟨c1, p1, q1⟩
            rcases q.1 with ⟨c2, p2, q2⟩
            simp [Prod.mk.injEq]
          by_cases hpq : p.1 = q.1
          · rw [if_pos (hiff.mpr hpq), if_pos hpq]
          · rw [if_neg (fun h => hpq (hiff.mp h)), if_neg hpq]
      _ ≤ opNorm Hfar_lat := opNorm_reindexMat_le eNF Hfar_lat
  have hHfar_norm : opNorm Hfar ≤ S.J_loc * S.C₁ * S.n_sites := by
    have h2 : opNorm Hfar_lat ≤ (T_far.card : ℝ) * H.strength := by
      calc opNorm Hfar_lat
          ≤ ∑ k ∈ T_far, opNorm (H.term k) := opNorm_sum_le_local _ _
        _ ≤ ∑ _k ∈ T_far, H.strength := Finset.sum_le_sum fun k _ => H.term_norm k
        _ = (T_far.card : ℝ) * H.strength := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (T_far.card : ℝ) ≤ (maxDeg : ℝ) * L.n_sites := by
      have hdegR : (H.maxDegree : ℝ) ≤ (maxDeg : ℝ) := by exact_mod_cast hDeg i
      have hcardR : ((L.farSites i).card : ℝ) ≤ L.n_sites := by
        have hfc : ((L.farSites i).card : ℝ) ≤
            ((L.M_sites i).card + (L.N_sites i).card + (L.F_sites i).card : ℝ) := by
          exact_mod_cast hfar_card
        exact hfc.trans (L.far_site_bound i)
      have htR : (T_far.card : ℝ) ≤ (H.maxDegree : ℝ) * ((L.farSites i).card : ℝ) := by
        exact_mod_cast hT_far_card
      calc (T_far.card : ℝ)
          ≤ (H.maxDegree : ℝ) * ((L.farSites i).card : ℝ) := htR
        _ ≤ (maxDeg : ℝ) * L.n_sites :=
            mul_le_mul hdegR hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h4 : (T_far.card : ℝ) * H.strength ≤ (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.n_sites := by
      have hstr := hStr i
      have h1_le : (1 : ℝ) ≤ max L.C₁ 1 := le_max_right _ _
      have hn0 : 0 ≤ L.n_sites := by linarith [L.hn]
      have hMJ : 0 ≤ (maxDeg : ℝ) * J_loc := mul_nonneg (Nat.cast_nonneg _) hJloc.le
      calc (T_far.card : ℝ) * H.strength
          ≤ ((maxDeg : ℝ) * L.n_sites) * J_loc :=
            mul_le_mul h3 hstr H.strength_nonneg (mul_nonneg (Nat.cast_nonneg _) hn0)
        _ = 1 * ((maxDeg : ℝ) * J_loc * L.n_sites) := by ring
        _ ≤ max L.C₁ 1 * ((maxDeg : ℝ) * J_loc * L.n_sites) :=
            mul_le_mul_of_nonneg_right h1_le (mul_nonneg hMJ hn0)
        _ = (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.n_sites := by ring
    have h5 : (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.n_sites ≤ S.J_loc * S.C₁ * S.n_sites := by
      change (maxDeg : ℝ) * J_loc * max L.C₁ 1 * L.n_sites ≤ S.J_loc * S.C₁ * L.n_sites
      exact mul_le_mul_of_nonneg_right hJC_bound (by linarith [L.hn])
    linarith
  -- Assemble LeafEnergySplit witness
  refine ⟨Hnear, Hfar, hHnear_herm, hHfar_herm, hHnear_norm, hHfar_norm, ?_⟩
  intro x y
  rcases x with ⟨⟨xc, xf⟩, ⟨xp, xm⟩, ⟨xq, xn⟩⟩
  rcases y with ⟨⟨yc, yf⟩, ⟨yp, ym⟩, ⟨yq, yn⟩⟩
  have htuple : ∀ (a : Config (L.C_sites i) d × Config (L.F_sites i) d)
      (b : Config (L.P_sites i) d × Config (L.M_sites i) d)
      (c : Config (L.Q_sites i) d × Config (L.N_sites i) d),
      L.leafConfigEquiv i ((L.eqX i).symm a, (L.eqM i).symm b, (L.eqN i).symm c) =
        L.splitToConfigEquiv i (a, b, c) := by
    intro a b c
    change L.splitToConfigEquiv i ((L.eqX i) ((L.eqX i).symm a),
      (L.eqM i) ((L.eqM i).symm b), (L.eqN i) ((L.eqN i).symm c)) =
      L.splitToConfigEquiv i (a, b, c)
    rw [(L.eqX i).apply_symm_apply, (L.eqM i).apply_symm_apply, (L.eqN i).apply_symm_apply]
  have hleaf_eq :
      S.leafToSplit i (L.leafHamiltonian H_lat i) ((xc, xf), (xp, xm), (xq, xn))
        ((yc, yf), (yp, ym), (yq, yn)) =
        H.total (L.splitToConfigEquiv i ((xc, xf), (xp, xm), (xq, xn)))
                (L.splitToConfigEquiv i ((yc, yf), (yp, ym), (yq, yn))) := by
    change H.total (L.leafConfigEquiv i ((L.eqX i).symm (xc, xf), (L.eqM i).symm (xp, xm),
        (L.eqN i).symm (xq, xn)))
      (L.leafConfigEquiv i ((L.eqX i).symm (yc, yf), (L.eqM i).symm (yp, ym),
        (L.eqN i).symm (yq, yn))) = _
    rw [htuple, htuple]
  have hnear_eq :
      S.leafToSplit i Hnear ((xc, xf), (xp, xm), (xq, xn))
        ((yc, yf), (yp, ym), (yq, yn)) =
        Hnear_lat (L.splitToConfigEquiv i ((xc, xf), (xp, xm), (xq, xn)))
                  (L.splitToConfigEquiv i ((yc, yf), (yp, ym), (yq, yn))) := by
    change Hnear_lat (L.leafConfigEquiv i ((L.eqX i).symm (xc, xf), (L.eqM i).symm (xp, xm),
        (L.eqN i).symm (xq, xn)))
      (L.leafConfigEquiv i ((L.eqX i).symm (yc, yf), (L.eqM i).symm (yp, ym),
        (L.eqN i).symm (yq, yn))) = _
    rw [htuple, htuple]
  rw [hleaf_eq, hnear_eq, hsplit_lat, Matrix.add_apply, hHfar_entry]
  dsimp only
  congr 1

/-- Proposition 9.9 on the paper's local-term lattice setup: `LeafEnergySplit` and both
log-dimension bounds are proved in Lean rather than assumed. -/
theorem prop_9_9_lattice_proof (D d p maxDeg : ℕ) (C₁ J_loc : ℝ)
    (hd : 2 ≤ d) (hC₁ : 0 < C₁) (hJloc : 0 < J_loc) :
    ∃ x₀ C' : ℝ, 0 < x₀ ∧ 0 < C' ∧ C' * Real.sqrt x₀ ≤ 1 / 2 ∧
      ∀ (G : VariationalGeometry) (hp : G.p = p)
        (L : LatticeTwoScaleSplit (D := D) hd G) (hLC : L.C₁ = C₁)
        (hSSA : StrongSubadditivityInput) (hExt : TwoScaleExternalInputs)
        (HAplus HAminus : Matrix G.A G.A ℂ) (HV : Matrix G.V G.V ℂ)
        (H_lat : ∀ i : Fin G.p, LocalHamiltonian (d := d) (L.leafSites i))
        (hDeg : ∀ i, (H_lat i).maxDegree ≤ maxDeg)
        (hStr : ∀ i, (H_lat i).strength ≤ J_loc)
        (hNonemptySupp : ∀ i k, ((H_lat i).supp k).Nonempty)
        (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
        (hHV : HV.IsHermitian)
        (δ₀ δ_star z x : ℝ)
        (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
        (hStar : StarMEDEstimate G HAplus HV (L.leafHamiltonian H_lat) δ_star)
        (ξ : HubLabelledTrial G)
        (hext : ξ.unlabelledAV =
          partialTraceRight (assocMatrix (gibbsState
            (G.fullHamiltonian HAminus HV (L.leafHamiltonian H_lat)))))
        (leafExt : ∀ i : Fin G.p, ξ.L → Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ)
        (hleafCompat : CompatibleLeafExtensions ξ
          (gibbsState (G.fullHamiltonian HAminus HV (L.leafHamiltonian H_lat))) leafExt)
        (hz0 : 0 < z) (hzx : z ≤ x) (hxx0 : x ≤ x₀)
        (hCMI : TwoScaleCMIBounds (L.toTwoScaleSplit maxDeg J_loc hJloc) ξ leafExt z x),
        let Hleaf := L.leafHamiltonian H_lat
        let Jplus := G.fullHamiltonian HAplus HV Hleaf
        let Jminus := G.fullHamiltonian HAminus HV Hleaf
        (Real.log (gibbsPartition Jplus) ≥
          Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
          C' * ((1 + L.h ^ 2) * Real.sqrt x + (1 + L.n_sites) * Real.sqrt z +
            Real.binEntropy (C' * Real.sqrt x))) ∧
        (∀ c g : ℝ, 0 < c → 1 ≤ g →
          x ≤ Real.exp (-(c * g)) →
          Real.exp (-(c * g)) ≤ x₀ →
          z ≤ L.n_sites ^ (-4 : ℝ) * Real.exp (-(c * g)) →
          Real.log (gibbsPartition Jplus) ≥
            Real.log (gibbsPartition Jminus) - δ₀ - δ_star - ξ.labelCostPlus -
            C' * ((1 + L.h ^ 2) * Real.exp (-(c * g / 2)) +
              2 * L.n_sites⁻¹ * Real.exp (-(c * g / 2)) +
              Real.binEntropy (C' * Real.exp (-(c * g / 2))))) := by
  have hC₁_eff : 0 < LatticeTwoScaleSplit.effC₁ d C₁ := LatticeTwoScaleSplit.effC₁_pos hd C₁
  have hJ_eff : 0 < LatticeTwoScaleSplit.effJ d maxDeg J_loc :=
    LatticeTwoScaleSplit.effJ_pos hd maxDeg hJloc
  rcases prop_9_9_proof p (LatticeTwoScaleSplit.effC₁ d C₁)
      (LatticeTwoScaleSplit.effJ d maxDeg J_loc) hC₁_eff hJ_eff with
    ⟨x₀, C', hx₀, hC', hCx₀, hmain⟩
  refine ⟨x₀, C', hx₀, hC', hCx₀, ?_⟩
  intro G hp L hLC hSSA hExt HAplus HAminus HV H_lat hDeg hStr hNonemptySupp
    hJp hJm hHV δ₀ δ_star z x hAssump hStar ξ hext leafExt hleafCompat hz0 hzx hxx0 hCMI
  let S := L.toTwoScaleSplit maxDeg J_loc hJloc
  have hSC : S.C₁ = LatticeTwoScaleSplit.effC₁ d C₁ := by
    show LatticeTwoScaleSplit.effC₁ d L.C₁ = LatticeTwoScaleSplit.effC₁ d C₁
    rw [hLC]
  have hSJ : S.J_loc = LatticeTwoScaleSplit.effJ d maxDeg J_loc := rfl
  have hHl : ∀ i, (L.leafHamiltonian H_lat i).IsHermitian := fun i =>
    isHermitian_reindexMat (L.leafConfigEquiv i)
      (isHermitian_finset_sum_local Finset.univ (H_lat i).term fun k _ => (H_lat i).term_herm k)
  have hEsplit : LeafEnergySplit S (L.leafHamiltonian H_lat) :=
    leafEnergySplit_of_localHamiltonian hJloc L H_lat hDeg hStr hNonemptySupp
  exact hmain G hp S hSC hSJ hSSA hExt HAplus HAminus HV (L.leafHamiltonian H_lat)
    hJp hJm hHV hHl hEsplit δ₀ δ_star z x hAssump hStar ξ hext leafExt hleafCompat
    hz0 hzx hxx0 hCMI

end Prop99Lattice

end ThermalTriviality
