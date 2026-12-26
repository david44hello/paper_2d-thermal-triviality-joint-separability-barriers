-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Defs.LatticeTheoremD

/-!
# Lattice two-scale leaf setup for Proposition 9.9

Realizes the near/far region split `M_i = P_i ⊔ Mfar_i`, `N_i = Q_i ⊔ Nfar_i`,
`X_i = C_i ⊔ F_i` of Proposition 9.9 directly on six pairwise disjoint finite subsets of `ℤ^D`
with local spin dimension `d ≥ 2`. From the site-count bounds `|P_i| + |Q_i| + |C_i| ≤ C₁ h²`
and `|Mfar_i| + |Nfar_i| + |F_i| ≤ n_sites`, the near and far log-dimension bounds are proved
directly, and a local leaf Hamiltonian `H_i : LocalHamiltonian (leafSites i)` lifts to
`G.X_leaf i × G.B i` via the canonical configuration equivalence `leafConfigEquiv`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-- Lattice two-scale split on `ℤ^D` with local spin dimension `d ≥ 2`: for each leaf `i : Fin G.p`,
the six regions `P_i, M_i, Q_i, N_i, C_i, F_i` are pairwise disjoint finite site sets realizing
`G.M i`, `G.N i`, `G.X_leaf i` as spin configuration spaces, with `|P_i| + |Q_i| + |C_i| ≤ C₁ h²`
and `|M_i| + |N_i| + |F_i| ≤ n_sites`. -/
structure LatticeTwoScaleSplit {D d : ℕ} (hd : 2 ≤ d) (G : VariationalGeometry) where
  P_sites : Fin G.p → Finset (Site D)
  M_sites : Fin G.p → Finset (Site D)
  Q_sites : Fin G.p → Finset (Site D)
  N_sites : Fin G.p → Finset (Site D)
  C_sites : Fin G.p → Finset (Site D)
  F_sites : Fin G.p → Finset (Site D)
  disj_PM : ∀ i, Disjoint (P_sites i) (M_sites i)
  disj_PQ : ∀ i, Disjoint (P_sites i) (Q_sites i)
  disj_PN : ∀ i, Disjoint (P_sites i) (N_sites i)
  disj_PC : ∀ i, Disjoint (P_sites i) (C_sites i)
  disj_PF : ∀ i, Disjoint (P_sites i) (F_sites i)
  disj_MQ : ∀ i, Disjoint (M_sites i) (Q_sites i)
  disj_MN : ∀ i, Disjoint (M_sites i) (N_sites i)
  disj_MC : ∀ i, Disjoint (M_sites i) (C_sites i)
  disj_MF : ∀ i, Disjoint (M_sites i) (F_sites i)
  disj_QN : ∀ i, Disjoint (Q_sites i) (N_sites i)
  disj_QC : ∀ i, Disjoint (Q_sites i) (C_sites i)
  disj_QF : ∀ i, Disjoint (Q_sites i) (F_sites i)
  disj_NC : ∀ i, Disjoint (N_sites i) (C_sites i)
  disj_NF : ∀ i, Disjoint (N_sites i) (F_sites i)
  disj_CF : ∀ i, Disjoint (C_sites i) (F_sites i)
  eqM : ∀ i, G.M i ≃ Config (P_sites i) d × Config (M_sites i) d
  eqN : ∀ i, G.N i ≃ Config (Q_sites i) d × Config (N_sites i) d
  eqX : ∀ i, G.X_leaf i ≃ Config (C_sites i) d × Config (F_sites i) d
  h : ℝ
  n_sites : ℝ
  C₁ : ℝ
  hh : 1 ≤ h
  hn : 1 ≤ n_sites
  hC₁ : 0 < C₁
  near_site_bound : ∀ i,
    ((P_sites i).card + (Q_sites i).card + (C_sites i).card : ℝ) ≤ C₁ * h ^ 2
  far_site_bound : ∀ i,
    ((M_sites i).card + (N_sites i).card + (F_sites i).card : ℝ) ≤ n_sites

namespace LatticeTwoScaleSplit

variable {D d : ℕ} {hd : 2 ≤ d} {G : VariationalGeometry}

/-- Near sites `P_i ∪ Q_i ∪ C_i` of leaf `i`. -/
def nearSites (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) : Finset (Site D) :=
  L.P_sites i ∪ L.Q_sites i ∪ L.C_sites i

/-- Far sites `F_i ∪ M_i ∪ N_i` of leaf `i`. -/
def farSites (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) : Finset (Site D) :=
  L.F_sites i ∪ L.M_sites i ∪ L.N_sites i

/-- All sites of leaf `i`: `nearSites i ∪ farSites i`. -/
def leafSites (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) : Finset (Site D) :=
  L.nearSites i ∪ L.farSites i

lemma disj_near_far (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) :
    Disjoint (L.nearSites i) (L.farSites i) := by
  rw [nearSites, farSites]
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
  exact ⟨⟨⟨⟨L.disj_PF i, L.disj_QF i⟩, L.disj_CF i⟩,
          ⟨⟨L.disj_PM i, (L.disj_MQ i).symm⟩, (L.disj_MC i).symm⟩⟩,
         ⟨⟨L.disj_PN i, L.disj_QN i⟩, (L.disj_NC i).symm⟩⟩

/-- Canonical bijection between the split configuration tuple on the six regions of leaf `i`
and `Config (L.leafSites i) d`. -/
def splitToConfigEquiv (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) :
    ((Config (L.C_sites i) d × Config (L.F_sites i) d) ×
     (Config (L.P_sites i) d × Config (L.M_sites i) d) ×
     (Config (L.Q_sites i) d × Config (L.N_sites i) d)) ≃ Config (L.leafSites i) d where
  toFun t x :=
    if hC : x.1 ∈ L.C_sites i then t.1.1 ⟨x.1, hC⟩
    else if hF : x.1 ∈ L.F_sites i then t.1.2 ⟨x.1, hF⟩
    else if hP : x.1 ∈ L.P_sites i then t.2.1.1 ⟨x.1, hP⟩
    else if hM : x.1 ∈ L.M_sites i then t.2.1.2 ⟨x.1, hM⟩
    else if hQ : x.1 ∈ L.Q_sites i then t.2.2.1 ⟨x.1, hQ⟩
    else
      have hN : x.1 ∈ L.N_sites i := by
        have hx := x.2
        simp only [leafSites, nearSites, farSites, Finset.mem_union] at hx
        rcases hx with ((h1 | h2) | h3) | ((h4 | h5) | h6)
        · exact absurd h1 hP
        · exact absurd h2 hQ
        · exact absurd h3 hC
        · exact absurd h4 hF
        · exact absurd h5 hM
        · exact h6
      t.2.2.2 ⟨x.1, hN⟩
  invFun σ :=
    ((fun x => σ ⟨x.1, by simp [leafSites, nearSites, x.2]⟩,
      fun x => σ ⟨x.1, by simp [leafSites, farSites, x.2]⟩),
     (fun x => σ ⟨x.1, by simp [leafSites, nearSites, x.2]⟩,
      fun x => σ ⟨x.1, by simp [leafSites, farSites, x.2]⟩),
     (fun x => σ ⟨x.1, by simp [leafSites, nearSites, x.2]⟩,
      fun x => σ ⟨x.1, by simp [leafSites, farSites, x.2]⟩))
  left_inv t := by
    ext x
    · simp [x.2]
    · have hC : x.1 ∉ L.C_sites i := Finset.disjoint_right.mp (L.disj_CF i) x.2
      simp [hC, x.2]
    · have hC : x.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_PC i) x.2
      have hF : x.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_PF i) x.2
      simp [hC, hF, x.2]
    · have hC : x.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_MC i) x.2
      have hF : x.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_MF i) x.2
      have hP : x.1 ∉ L.P_sites i := Finset.disjoint_right.mp (L.disj_PM i) x.2
      simp [hC, hF, hP, x.2]
    · have hC : x.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_QC i) x.2
      have hF : x.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_QF i) x.2
      have hP : x.1 ∉ L.P_sites i := Finset.disjoint_right.mp (L.disj_PQ i) x.2
      have hM : x.1 ∉ L.M_sites i := Finset.disjoint_right.mp (L.disj_MQ i) x.2
      simp [hC, hF, hP, hM, x.2]
    · have hC : x.1 ∉ L.C_sites i := Finset.disjoint_left.mp (L.disj_NC i) x.2
      have hF : x.1 ∉ L.F_sites i := Finset.disjoint_left.mp (L.disj_NF i) x.2
      have hP : x.1 ∉ L.P_sites i := Finset.disjoint_right.mp (L.disj_PN i) x.2
      have hM : x.1 ∉ L.M_sites i := Finset.disjoint_right.mp (L.disj_MN i) x.2
      have hQ : x.1 ∉ L.Q_sites i := Finset.disjoint_right.mp (L.disj_QN i) x.2
      simp [hC, hF, hP, hM, hQ]
  right_inv σ := by
    ext x
    by_cases hC : x.1 ∈ L.C_sites i
    · simp [hC]
    · by_cases hF : x.1 ∈ L.F_sites i
      · simp [hC, hF]
      · by_cases hP : x.1 ∈ L.P_sites i
        · simp [hC, hF, hP]
        · by_cases hM : x.1 ∈ L.M_sites i
          · simp [hC, hF, hP, hM]
          · by_cases hQ : x.1 ∈ L.Q_sites i
            · simp [hC, hF, hP, hM, hQ]
            · simp [hC, hF, hP, hM, hQ]

/-- Canonical bijection between leaf configurations `G.X_leaf i × G.B i` and
`Config (L.leafSites i) d`. -/
def leafConfigEquiv (L : LatticeTwoScaleSplit (D := D) hd G) (i : Fin G.p) :
    G.X_leaf i × G.B i ≃ Config (L.leafSites i) d :=
  (Equiv.prodCongr (L.eqX i) (Equiv.prodCongr (L.eqM i) (L.eqN i))).trans
    (L.splitToConfigEquiv i)

/-- Transport a family of local leaf Hamiltonians on `L.leafSites i` to `G.X_leaf i × G.B i`. -/
def leafHamiltonian (L : LatticeTwoScaleSplit (D := D) hd G)
    (H_lat : ∀ i : Fin G.p, LocalHamiltonian (d := d) (L.leafSites i))
    (i : Fin G.p) : Matrix (G.X_leaf i × G.B i) (G.X_leaf i × G.B i) ℂ :=
  reindexMat (L.leafConfigEquiv i) (H_lat i).total

/-- Effective dimension constant `max C₁ 1 * log d > 0` determined solely by `(d, C₁)`. -/
noncomputable def effC₁ (d : ℕ) (C₁ : ℝ) : ℝ :=
  max C₁ 1 * Real.log (d : ℝ)

/-- Effective energy constant `(maxDeg * J_loc) / log d + 1 > 0` determined solely by
`(d, maxDeg, J_loc)`. -/
noncomputable def effJ (d maxDeg : ℕ) (J_loc : ℝ) : ℝ :=
  (maxDeg : ℝ) * J_loc / Real.log (d : ℝ) + 1

lemma log_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.log (d : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < d by omega))

lemma effC₁_pos {d : ℕ} (hd : 2 ≤ d) (C₁ : ℝ) : 0 < effC₁ d C₁ :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)) (log_d_pos hd)

lemma effJ_pos {d : ℕ} (hd : 2 ≤ d) (maxDeg : ℕ) {J_loc : ℝ} (hJ : 0 < J_loc) :
    0 < effJ d maxDeg J_loc := by
  unfold effJ
  have hlog : 0 < Real.log (d : ℝ) := log_d_pos hd
  have h0 : 0 ≤ (maxDeg : ℝ) * J_loc / Real.log (d : ℝ) := by positivity
  linarith

lemma card_config_eq {D d : ℕ} (S : Finset (Site D)) :
    Fintype.card (Config S d) = d ^ S.card := by
  simp [Config, Fintype.card_pi, Fintype.card_fin]

lemma log_card_config {D d : ℕ} (S : Finset (Site D)) :
    Real.log (Fintype.card (Config S d) : ℝ) = (S.card : ℝ) * Real.log (d : ℝ) := by
  rw [card_config_eq, Nat.cast_pow, Real.log_pow]

/-- Construct a `TwoScaleSplit G` from `LatticeTwoScaleSplit` by proving both `near_dim_bound`
and `far_dim_bound` directly from the site-count bounds and `|Config S d| = d^{|S|}`. -/
noncomputable def toTwoScaleSplit (L : LatticeTwoScaleSplit (D := D) hd G)
    (maxDeg : ℕ) (J_loc : ℝ) (hJ : 0 < J_loc) : TwoScaleSplit G where
  P := fun i => Config (L.P_sites i) d
  Mfar := fun i => Config (L.M_sites i) d
  Q := fun i => Config (L.Q_sites i) d
  Nfar := fun i => Config (L.N_sites i) d
  Cnear := fun i => Config (L.C_sites i) d
  Ffar := fun i => Config (L.F_sites i) d
  neP := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  neMf := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  neQ := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  neNf := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  neC := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  neF := fun _ => ⟨fun _ => ⟨0, by omega⟩⟩
  eqM := L.eqM
  eqN := L.eqN
  eqX := L.eqX
  h := L.h
  n_sites := L.n_sites
  C₁ := effC₁ d L.C₁
  J_loc := effJ d maxDeg J_loc
  hh := L.hh
  hn := L.hn
  hC₁ := effC₁_pos hd L.C₁
  hJloc := effJ_pos hd maxDeg hJ
  near_dim_bound := fun i => by
    rw [log_card_config, log_card_config, log_card_config]
    have hlog : 0 ≤ Real.log (d : ℝ) := (log_d_pos hd).le
    have h1 := mul_le_mul_of_nonneg_right (L.near_site_bound i) hlog
    have h2 : L.C₁ * L.h ^ 2 * Real.log (d : ℝ) ≤ effC₁ d L.C₁ * L.h ^ 2 := by
      unfold effC₁
      have hc : L.C₁ ≤ max L.C₁ 1 := le_max_left _ _
      have hhl : 0 ≤ L.h ^ 2 * Real.log (d : ℝ) := mul_nonneg (sq_nonneg L.h) hlog
      have hmul := mul_le_mul_of_nonneg_right hc hhl
      linarith
    linarith
  far_dim_bound := fun i => by
    rw [log_card_config, log_card_config, log_card_config]
    have hlog : 0 ≤ Real.log (d : ℝ) := (log_d_pos hd).le
    have h1 := mul_le_mul_of_nonneg_right (L.far_site_bound i) hlog
    have h2 : L.n_sites * Real.log (d : ℝ) ≤ effC₁ d L.C₁ * L.n_sites := by
      unfold effC₁
      have hc : (1 : ℝ) ≤ max L.C₁ 1 := le_max_right _ _
      have hnl : 0 ≤ L.n_sites * Real.log (d : ℝ) := mul_nonneg (by linarith [L.hn]) hlog
      have hmul := mul_le_mul_of_nonneg_right hc hnl
      linarith
    linarith

end LatticeTwoScaleSplit

end ThermalTriviality
