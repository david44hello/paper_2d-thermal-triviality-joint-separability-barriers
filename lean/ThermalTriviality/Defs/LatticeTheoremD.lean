-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.QuantumInfo
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Real-object definitions for Section 8 (Theorem D, Lemmas 8.2 & 8.3)

* Finite `D`-dimensional lattice `Λ : Finset (Site D)` with local spin dimension `d ≥ 2`,
  configuration space `Config Λ d = Λ → Fin d`, and operators `Matrix (Config Λ d) (Config Λ d) ℂ`.
* Support predicates `SupportedOn S O`, finite-range bounded-strength bounded-degree Hamiltonians
  `LocalHamiltonian`, and `p`-arm geometry `ArmGeometry` with enlarged buffered regions `Uplus`
  (`K_i ⊆ U_i ⊆ Uplus_i ⊆ Λ`, `Uplus_i` pairwise disjoint) for both ordinary separated geometry and
  planar widening ratio-cell geometry (`[GoI, Section 2]`).
* Canonical Hermitian orthonormal site basis `SiteBasis d` starting with identity, tensor strings
  `tensorString`, single-arm canonical field decomposition `ArmCanonicalField`, and canonical
  coefficient norms `u = ∑ |a_j|`, `v = ∑ a_j²`, `w`.
* Exact spectral multipliers `spectralMult`, `erfAdH`, `expErfcAdH`, and Gaussian smearing
  `gaussSmear`.
* Single-rate (`HasShellWeights`) and uniform all-rate (`HasAllShellWeights`) shell-weight
  decompositions, `[GoI, Def 2.5]` ball-conjugation predicate `SatisfiesBallConj`, admissible
  all-rate line evolutions `IsAdmissibleLineEvol` (excluding arbitrary scalars from shell budgets),
  doubled purification `ketMat`, tilted states `tiltedZ`/`tiltedJ`/`tiltedPsi`/`tiltedGamma`,
  variance `stateVar`, and Gaussian Kraus operator `gaussianKraus`.
* Split Aim-1 named-input interfaces strictly matching the published primitive theorems:
  1. `GoILocalityInputs`: standard real-time Lieb–Robinson propagation on a single ball-supported
     operator (`lr_realtime_ball`) and `[GoI, Lemma 3.2]` all-rate line conjugation + ball bound
     (`lem_3_2_conj`).
  2. `GoIDoubledGibbsInputs`: `[GoI, Theorem 7.1]` filter logarithm/polar splitting and
     `[GoI, Theorem 4.1]` doubled-arm Gibbs separability with arbitrary separate terminal terms on
     `Uplus` (packaged together in `exists_threshold` with the ordinary-geometry threshold
     `c_star > 0`).
  3. `GoILemma318Input`: `[GoI, Lemma 3.18]` two-test pair separability for `SepStateP` with
     constant `C_p` depending solely on `p`.

Local-Hamiltonian shell commutators (`lr_comm`), Gaussian smearing bounds (`gaussSmear` and
`e^H gaussSmear e^{-H}`), `erfAdH`/`expErfcAdH` shell bounds, canonical-field admissibility,
positive-filter doubled separability (`doubled_sep_of_admissible_product_filter`), and polar-unitary
reduction are proved in Lean rather than assumed.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

section LatticeBasics

/-- A lattice site in `ℤ^D`. -/
abbrev Site (D : ℕ) : Type := Fin D → ℤ

/-- Graph (`ℓ₁`) distance between two lattice sites in `ℤ^D`. -/
def siteDist {D : ℕ} (x y : Site D) : ℕ :=
  ∑ k : Fin D, (x k - y k).natAbs

/-- Distance from a site `x` to a nonempty finite region `S` (0 if `S` is empty). -/
def distToSet {D : ℕ} (x : Site D) (S : Finset (Site D)) : ℕ :=
  if h : S.Nonempty then (S.image (siteDist x)).min' (h.image _) else 0

/-- Spin configuration on a finite lattice `Λ` with local dimension `d`. -/
abbrev Config {D : ℕ} (Λ : Finset (Site D)) (d : ℕ) : Type :=
  {x : Site D // x ∈ Λ} → Fin d

/-- An operator `O` on `Λ` is supported on `S ⊆ Λ` if it acts as identity outside `S` and its
matrix elements depend only on the coordinates in `S ∩ Λ`. -/
def SupportedOn {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (O : Matrix (Config Λ d) (Config Λ d) ℂ) : Prop :=
  ∃ O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ,
    ∀ (p q : Config Λ d),
      O p q =
        if ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x then
          O_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
                (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
        else 0

/-- A finite-range, bounded-strength, bounded-degree Hermitian lattice Hamiltonian `H = ∑_k h_k` on
`Λ` with interaction range `≤ range`, local term strength `≤ strength`, and at most `maxDegree`
interaction terms touching any given site `x ∈ Λ`. -/
structure LocalHamiltonian {D d : ℕ} (Λ : Finset (Site D)) where
  range : ℕ
  strength : ℝ
  strength_nonneg : 0 ≤ strength
  maxDegree : ℕ
  numTerms : ℕ
  supp : Fin numTerms → Finset (Site D)
  supp_sub : ∀ k, supp k ⊆ Λ
  supp_diam : ∀ k, ∀ x ∈ supp k, ∀ y ∈ supp k, siteDist x y ≤ range
  degree_bound : ∀ x ∈ Λ, (Finset.univ.filter fun k : Fin numTerms => x ∈ supp k).card ≤ maxDegree
  term : Fin numTerms → Matrix (Config Λ d) (Config Λ d) ℂ
  term_herm : ∀ k, (term k).IsHermitian
  term_supp : ∀ k, SupportedOn (supp k) (term k)
  term_norm : ∀ k, opNorm (term k) ≤ strength

/-- Total Hamiltonian `H = ∑_k h_k`. -/
def LocalHamiltonian.total {D d : ℕ} {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  ∑ k : Fin H.numTerms, H.term k

/-- Canonical Hermitian orthonormal basis at a single site `ℂ^d` for normalized trace
`d⁻¹ Tr(B_a B_b) = δ_{ab}`, starting with `B_0 = I`. -/
structure SiteBasis (d : ℕ) where
  hd : 2 ≤ d
  elem : Fin (d ^ 2) → Matrix (Fin d) (Fin d) ℂ
  elem_zero : elem ⟨0, by nlinarith⟩ = 1
  elem_herm : ∀ a, (elem a).IsHermitian
  orthonormal : ∀ a b : Fin (d ^ 2),
    ((elem a * elem b).trace) = if a = b then (d : ℂ) else 0

/-- A tensor-string index assigns a site-basis index to every site of `Λ`. -/
abbrev StringIdx {D : ℕ} (Λ : Finset (Site D)) (d : ℕ) : Type :=
  {x : Site D // x ∈ Λ} → Fin (d ^ 2)

/-- The tensor-string operator `P_s = ⨂_{x ∈ Λ} B_{s(x)}`. -/
def tensorString {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d) (s : StringIdx Λ d) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun p q => ∏ x : {x : Site D // x ∈ Λ}, B.elem (s x) (p x) (q x)

/-- Support of a tensor string `s`: sites where `s(x) ≠ 0`. -/
def stringSupp {D d : ℕ} {Λ : Finset (Site D)} (s : StringIdx Λ d) : Finset (Site D) :=
  (Finset.univ.filter fun x : {x : Site D // x ∈ Λ} => (s x).val ≠ 0).image Subtype.val

/-- A canonical finite-range Hermitian line field `A = a₀ I + ∑_j a_j P_j` expanded in distinct
non-identity tensor strings with chosen centers `z_j ∈ supp(P_j)`. -/
structure CanonicalField {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d) where
  scalar : ℝ
  numStrings : ℕ
  idx : Fin numStrings → StringIdx Λ d
  idx_inj : Function.Injective idx
  idx_nonid : ∀ j, (stringSupp (idx j)).Nonempty
  coeff : Fin numStrings → ℝ
  center : Fin numStrings → Site D
  center_mem : ∀ j, center j ∈ stringSupp (idx j)
  maxRange : ℕ
  maxCoeff : ℝ
  range_bound : ∀ j, ∀ x ∈ stringSupp (idx j), siteDist x (center j) ≤ maxRange
  coeff_bound : ∀ j, |coeff j| ≤ maxCoeff

/-- Operator represented by a `CanonicalField`: `a₀ I + ∑_j a_j P_j`. -/
def CanonicalField.toMatrix {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : Matrix (Config Λ d) (Config Λ d) ℂ :=
  ((A.scalar : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
    ∑ j : Fin A.numStrings, ((A.coeff j : ℝ) : ℂ) • tensorString B (A.idx j)

/-- Canonical `ℓ₂²` norm `v = ∑_j a_j²` (excluding the scalar part). -/
def CanonicalField.normV {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : ℝ :=
  ∑ j : Fin A.numStrings, (A.coeff j) ^ 2

/-- Canonical `ℓ₁` norm `u = ∑_j |a_j|` (excluding the scalar part). -/
def CanonicalField.normU {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : ℝ :=
  ∑ j : Fin A.numStrings, |A.coeff j|

/-- A possibly non-Hermitian complex canonical generator `B = b₀ I + ∑_j b_j P_j` for `F = ∏_r e^{B_r}`. -/
structure ComplexCanonicalField {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d) where
  scalar : ℂ
  numStrings : ℕ
  idx : Fin numStrings → StringIdx Λ d
  idx_inj : Function.Injective idx
  idx_nonid : ∀ j, (stringSupp (idx j)).Nonempty
  coeff : Fin numStrings → ℂ
  center : Fin numStrings → Site D
  center_mem : ∀ j, center j ∈ stringSupp (idx j)
  maxRange : ℕ
  maxCoeff : ℝ
  range_bound : ∀ j, ∀ x ∈ stringSupp (idx j), siteDist x (center j) ≤ maxRange
  coeff_bound : ∀ j, ‖coeff j‖ ≤ maxCoeff

/-- Operator represented by a `ComplexCanonicalField`. -/
def ComplexCanonicalField.toMatrix {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (G : ComplexCanonicalField (Λ := Λ) B) : Matrix (Config Λ d) (Config Λ d) ℂ :=
  G.scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
    ∑ j : Fin G.numStrings, G.coeff j • tensorString B (G.idx j)

/-- Squared nonscalar coefficient norm `∑_j ‖b_j‖²` of a generator. -/
noncomputable def ComplexCanonicalField.normW {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (G : ComplexCanonicalField (Λ := Λ) B) : ℝ :=
  ∑ j : Fin G.numStrings, ‖G.coeff j‖ ^ 2

/-- A `p`-arm geometry inside `Λ`: comparison arms `U_i` containing nonempty contacts `K_i ⊆ U_i`,
embedded in pairwise disjoint enlarged buffered regions `Uplus_i` (`U_i ⊆ Uplus_i ⊆ Λ`), with
separation scale `g ≥ 1`. -/
structure ArmGeometry {D : ℕ} (Λ : Finset (Site D)) (p : ℕ) where
  U : Fin p → Finset (Site D)
  Uplus : Fin p → Finset (Site D)
  K : Fin p → Finset (Site D)
  U_sub_plus : ∀ i, U i ⊆ Uplus i
  Uplus_sub : ∀ i, Uplus i ⊆ Λ
  K_sub : ∀ i, K i ⊆ U i
  K_nonempty : ∀ i, (K i).Nonempty
  Uplus_disj : Pairwise fun i j => Disjoint (Uplus i) (Uplus j)
  g : ℝ
  hg : 1 ≤ g

lemma ArmGeometry.U_sub {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) (i : Fin p) :
    geom.U i ⊆ Λ :=
  (geom.U_sub_plus i).trans (geom.Uplus_sub i)

lemma ArmGeometry.U_disj {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    Pairwise fun i j => Disjoint (geom.U i) (geom.U j) :=
  fun _ _ hij => (geom.Uplus_disj hij).mono (geom.U_sub_plus _) (geom.U_sub_plus _)

/-- Ordinary separated geometry condition: original arms separated by `≥ g`, enlarged regions
`Uplus_i` contain the `g/8`-buffer around `K_i` and remain mutually separated by `≥ g/2`, and
`log |Λ| ≤ c_* g`. -/
def ArmGeometry.IsOrdinary {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (c_star : ℝ) : Prop :=
  (∀ i j : Fin p, i ≠ j → ∀ x ∈ geom.U i, ∀ y ∈ geom.U j, geom.g ≤ (siteDist x y : ℝ)) ∧
  (∀ i : Fin p, ∀ x ∈ Λ, (distToSet x (geom.K i) : ℝ) ≤ geom.g / 8 → x ∈ geom.Uplus i) ∧
  (∀ i j : Fin p, i ≠ j → ∀ x ∈ geom.Uplus i, ∀ y ∈ geom.Uplus j,
    geom.g / 2 ≤ (siteDist x y : ℝ)) ∧
  Real.log (Λ.card : ℝ) ≤ c_star * geom.g

/-- Widening ratio-cell geometry condition (`D = 2`, `[GoI, Section 2]`): `Λ` lies in the box
`[-H_side, H_side]²` (`1 ≤ H_side`), contacts are at pairwise distance `≥ g`, `U_i ⊆ V_i(1/3)`,
enlarged regions satisfy `Uplus_i = V_i(1/3)` (both inclusions), two-contact neighborhood count
abstracts the side-anchored planar bound (`[GoI, Lemma 2.6]`) with constant `≤ C_geom`, and
`log(2 H_side) ≤ C_geom * g`. -/
def ArmGeometry.IsWidening {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (H_side C_geom : ℝ) : Prop :=
  D = 2 ∧
  1 ≤ H_side ∧
  (∀ x ∈ Λ, ∀ k : Fin D, |(x k : ℝ)| ≤ H_side) ∧
  (∀ i j : Fin p, i ≠ j → ∀ x ∈ geom.K i, ∀ y ∈ geom.K j, geom.g ≤ (siteDist x y : ℝ)) ∧
  (∀ i : Fin p, ∀ x ∈ geom.U i, ∀ j : Fin p, j ≠ i →
    3 * (distToSet x (geom.K i) : ℝ) ≤ (distToSet x (geom.K j) : ℝ)) ∧
  (∀ i : Fin p, ∀ x ∈ Λ,
    (∀ j : Fin p, j ≠ i → 3 * (distToSet x (geom.K i) : ℝ) ≤ (distToSet x (geom.K j) : ℝ)) →
    x ∈ geom.Uplus i) ∧
  (∀ i : Fin p, ∀ x ∈ geom.Uplus i, ∀ j : Fin p, j ≠ i →
    3 * (distToSet x (geom.K i) : ℝ) ≤ (distToSet x (geom.K j) : ℝ)) ∧
  (∀ i j : Fin p, i ≠ j → ∀ r : ℕ,
    ((Λ.filter fun x => distToSet x (geom.K i) ≤ r ∧ distToSet x (geom.K j) ≤ r).card : ℝ) ≤
      C_geom * (1 + (r : ℝ)) ^ 2) ∧
  Real.log (2 * H_side) ≤ C_geom * geom.g

/-- Either ordinary separated geometry (`c_star`) or planar widening ratio-cell geometry (`C_geom`). -/
def ArmGeometry.IsAdmissibleGeom {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (c_star C_geom : ℝ) : Prop :=
  geom.IsOrdinary c_star ∨ ∃ H_side : ℝ, geom.IsWidening H_side C_geom

/-- A single-arm decomposed canonical Hermitian field `A = ∑_{i : Fin p} A_i`, where each `A_i`
acts strictly within contact `K_i` with range `≤ R_A`, coefficient bound `≤ J_A`, and exact
Manhattan-distance level count bound `≤ L_max` (`[GoI, Lemma 3.2]`). -/
structure ArmCanonicalField {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (B : SiteBasis d) (R_A L_max : ℕ) (J_A : ℝ) where
  arm : Fin p → CanonicalField (Λ := Λ) B
  arm_supp : ∀ i j, stringSupp ((arm i).idx j) ⊆ geom.K i
  arm_range : ∀ i, (arm i).maxRange ≤ R_A
  arm_coeff : ∀ i, (arm i).maxCoeff ≤ J_A
  arm_level : ∀ i (x : Site D) (r : ℕ),
    (Finset.univ.filter fun j => siteDist x ((arm i).center j) = r).card ≤ L_max

/-- Total matrix `A = ∑_i A_i` of an `ArmCanonicalField`. -/
def ArmCanonicalField.toMatrix {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : Matrix (Config Λ d) (Config Λ d) ℂ :=
  ∑ i : Fin p, (A.arm i).toMatrix

/-- Total canonical `ℓ₂²` norm `v = ∑_i v_i` of an `ArmCanonicalField`. -/
def ArmCanonicalField.normV {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : ℝ :=
  ∑ i : Fin p, (A.arm i).normV

/-- Total canonical `ℓ₁` norm `u = ∑_i u_i` of an `ArmCanonicalField`. -/
def ArmCanonicalField.normU {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : ℝ :=
  ∑ i : Fin p, (A.arm i).normU

/-- A complex canonical generator `G` supported within contacts `K_i` (each string in one `K_i`)
with range `≤ R_A`, coefficient bound `≤ J_A`, and exact Manhattan-distance level count `≤ L_max`. -/
def IsBoundedArmGen {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    {B : SiteBasis d} (R_A L_max : ℕ) (J_A : ℝ) (G : ComplexCanonicalField (Λ := Λ) B) : Prop :=
  (∀ j, ∃ i : Fin p, stringSupp (G.idx j) ⊆ geom.K i) ∧
  G.maxRange ≤ R_A ∧
  G.maxCoeff ≤ J_A ∧
  (∀ (x : Site D) (r : ℕ),
    (Finset.univ.filter fun j => siteDist x (G.center j) = r).card ≤ L_max)

/-- Environment sites in `Λ` outside all arms `U_i`. -/
def ArmGeometry.envSites {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    Finset (Site D) :=
  Λ.filter fun v => ∀ i : Fin p, v ∉ geom.U i

/-- Environment sites in `Λ` outside all enlarged arms `Uplus_i`. -/
def ArmGeometry.envSitesPlus {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    Finset (Site D) :=
  Λ.filter fun v => ∀ i : Fin p, v ∉ geom.Uplus i

/-- Marginal of a full-lattice matrix on the `p`-arm product Hilbert space `∀ i, Config (U_i) d`. -/
noncomputable def armMarginal {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (ρ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ :=
  fun x y =>
    ∑ env : Config geom.envSites d,
      let lift (z : ∀ i : Fin p, Config (geom.U i) d) : Config Λ d :=
        fun v =>
          if h : ∃ i : Fin p, v.1 ∈ geom.U i then
            let i := Classical.choose h
            z i ⟨v.1, Classical.choose_spec h⟩
          else
            env ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
      ρ (lift x) (lift y)

/-- Embed an operator on the contacts `∀ i, Config (K_i) d` into the full lattice `Λ`. -/
def armEmbedK {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun x y =>
    if ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.K i) → x v = y v then
      Q (fun i u => x ⟨u.1, geom.U_sub i (geom.K_sub i u.2)⟩)
        (fun i u => y ⟨u.1, geom.U_sub i (geom.K_sub i u.2)⟩)
    else 0

/-- Embed an operator on `∀ i, Config (U_i) d` into the full lattice `Λ`. -/
def armEmbed {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun x y =>
    if ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.U i) → x v = y v then
      Q (fun i u => x ⟨u.1, geom.U_sub i u.2⟩) (fun i u => y ⟨u.1, geom.U_sub i u.2⟩)
    else 0

/-- Embed an operator on the enlarged arms `∀ i, Config (Uplus_i) d` into the full lattice `Λ`. -/
def armEmbedPlus {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.Uplus i) d) (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun x y =>
    if ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v then
      Q (fun i u => x ⟨u.1, geom.Uplus_sub i u.2⟩) (fun i u => y ⟨u.1, geom.Uplus_sub i u.2⟩)
    else 0

end LatticeBasics

section SpectralAndShells

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral multiplier `f(ad_H)(X)` defined in the eigenbasis of a Hermitian matrix `H`:
`(f(ad_H)(X))_{ab} = f(E_a - E_b) X_{ab}` where `H = U diag(E) U†`. -/
noncomputable def spectralMult {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let M : Matrix n n ℂ := Uᴴ * X * U
  U * (Matrix.of fun a b => ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) * M a b) * Uᴴ

/-- Thermal mirror operator `erf(σ ad_H)(X)`. -/
noncomputable def erfAdH {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralMult hH (fun ν => realErf (σ * ν)) X

/-- Complementary thermal mirror `e^{ad_H / 2} erfc(σ ad_H)(X)`. -/
noncomputable def expErfcAdH {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralMult hH (fun ν => Real.exp (ν / 2) * realErfc (σ * ν)) X

/-- Gaussian spectral smearing `G_λ(X) = exp(-λ² ad_H²)(X)`. -/
noncomputable def gaussSmear {H : Matrix n n ℂ} (hH : H.IsHermitian) (lam : ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralMult hH (fun ν => Real.exp (-(lam ^ 2 * ν ^ 2))) X

/-- Single-rate exponential shell-weight decomposition centered at sites `z_j` with weights `b_j`
and rate `λ > 0`: `X = ∑_j ∑_{r = 0}^R X_{j,r}` with `X_{j,r}` supported in the ball of radius `r`
around `z_j` and `‖X_{j,r}‖ ≤ C * b_j * e^{-λ r}`. -/
def HasShellWeights {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    (centers : J → Site D) (weights : J → ℝ) (C lam : ℝ)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) : Prop :=
  ∃ (R : ℕ) (shell : J → Fin (R + 1) → Matrix (Config Λ d) (Config Λ d) ℂ),
    X = ∑ j : J, ∑ r : Fin (R + 1), shell j r ∧
    (∀ j r, SupportedOn (Λ.filter fun x => siteDist x (centers j) ≤ r.val) (shell j r)) ∧
    (∀ j r, opNorm (shell j r) ≤ C * weights j * Real.exp (-(lam * (r.val : ℝ))))

/-- Uniform all-rate shell-weight decomposition with decay profile `profile : ℝ → ℝ`:
for EVERY fixed rate `λ > 0`, `X` admits a shell-weight decomposition with constant `profile λ`
at rate `λ` (as required by Section 8.2 and `[GoI, Lemma 3.2]`). -/
def HasAllShellWeights {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    (centers : J → Site D) (weights : J → ℝ) (profile : ℝ → ℝ)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) : Prop :=
  ∀ lam : ℝ, 0 < lam → HasShellWeights centers weights (profile lam) lam X

/-- `[GoI, Definition 2.5]` ball-conjugation bound with exponent `C_ball`:
`M` is invertible and for every operator `O` supported in a radius-`r` ball,
`‖M O M⁻¹‖ ≤ e^{C_ball (1 + r)} ‖O‖` and `‖M⁻¹ O M‖ ≤ e^{C_ball (1 + r)} ‖O‖`. -/
def SatisfiesBallConj {D d : ℕ} {Λ : Finset (Site D)} (C_ball : ℝ)
    (M : Matrix (Config Λ d) (Config Λ d) ℂ) : Prop :=
  IsUnit M ∧
  ∀ (x : Site D) (r : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
    SupportedOn (Λ.filter fun y => siteDist y x ≤ r) O →
    opNorm (M * O * M⁻¹) ≤ Real.exp (C_ball * (1 + (r : ℝ))) * opNorm O ∧
    opNorm (M⁻¹ * O * M) ≤ Real.exp (C_ball * (1 + (r : ℝ))) * opNorm O

/-- Matrix-to-ket purification vector `|Z⟩ = ∑_{i,j} Z_{ij} |i⟩ ⊗ |j⟩` on `n × n`. -/
def ketMat (Z : Matrix n n ℂ) : n × n → ℂ :=
  fun p => Z p.1 p.2

/-- Density matrix `|Z⟩⟨Z|` of the purification vector `|Z⟩`. -/
def ketMatState (Z : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  vecMulVec (ketMat Z) (star (ketMat Z))

/-- Tilted partition function `Z(t) = Tr(ρ₀ e^{t A})` for Section 8. -/
noncomputable def tiltedZ (ρ₀ A : Matrix n n ℂ) (t : ℝ) : ℝ :=
  (ρ₀ * NormedSpace.exp (((t : ℝ) : ℂ) • A)).trace.re

/-- Tilted operator `J_t = e^{t A / 2} F`. -/
noncomputable def tiltedJ (A F : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * F

/-- Tilted purification matrix `Ψ_t = J_t Ω / √Z(t)`. -/
noncomputable def tiltedPsi (ρ₀ A F Ω : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ : ℝ) : ℂ) • (tiltedJ A F t * Ω)

/-- Tilted physical state `γ_t = Ψ_t Ψ_t†`. -/
noncomputable def tiltedGamma (ρ₀ A F Ω : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  tiltedPsi ρ₀ A F Ω t * (tiltedPsi ρ₀ A F Ω t)ᴴ

/-- Variance of Hermitian `A` in state `γ`: `Var_γ(A) = Tr(γ A²) - (Tr(γ A))²`. -/
noncomputable def stateVar (γ A : Matrix n n ℂ) : ℝ :=
  (γ * (A * A)).trace.re - ((γ * A).trace.re) ^ 2

/-- Gaussian Kraus operator `K_y(D^T) = (2 π g)^{-1/4} exp(-(D^T - y I)² / (4 g))` (Section 8.5). -/
noncomputable def gaussianKraus (Dmat : Matrix n n ℂ) (g y : ℝ) : Matrix n n ℂ :=
  (((2 * Real.pi * g) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
    NormedSpace.exp (((-(1 / (4 * g) : ℝ) : ℂ) • ((Dmatᵀ - ((y : ℝ) : ℂ) • 1) ^ 2)))

end SpectralAndShells

section GoITheoremDInterface

/-- An admissible local line evolution `M` in `[GoI, Lemma 3.2]`, with at most `m_max` exponential
factors `exp(gens r)` whose nonscalar parts `gens r - a • 1` have centers on the contacts `K_i`,
satisfy the `[GoI, Lem 3.2]` exact level-count bound `|{j : dist(x, z_j) = r}| ≤ L_max`,
have bounded weights `≤ J_max`, and satisfy uniform all-rate shell bounds `genProfile`. -/
def IsAdmissibleLineEvol {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (m_max L_max : ℕ) (genProfile : ℝ → ℝ) (J_max : ℝ)
    (M : Matrix (Config Λ d) (Config Λ d) ℂ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ m_max) (gens : Fin m → Matrix (Config Λ d) (Config Λ d) ℂ),
    (∀ r : Fin m, ∃ (a : ℂ) (J : Type) (_ : Fintype J) (centers : J → Site D) (weights : J → ℝ),
      (∀ j, ∃ i : Fin p, centers j ∈ geom.K i) ∧
      (∀ (x : Site D) (rad : ℕ),
        (Finset.univ.filter fun j : J => siteDist x (centers j) = rad).card ≤ L_max) ∧
      (∀ j, 0 ≤ weights j ∧ weights j ≤ J_max) ∧
      HasAllShellWeights centers weights genProfile (gens r - a • 1)) ∧
    M = (List.ofFn fun r => NormedSpace.exp (gens r)).prod

/-- Doubled-arm marginal of `|Ψ⟩⟨Ψ|` on the original arms `∀ i, Config (U_i) d × Config (U_i) d`. -/
noncomputable def doubledArmMarginal {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    Matrix (∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d)
           (∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d) ℂ :=
  fun x y =>
    ∑ envP : Config geom.envSites d,
    ∑ envR : Config geom.envSites d,
      let liftP (z : ∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d) : Config Λ d :=
        fun v =>
          if h : ∃ i : Fin p, v.1 ∈ geom.U i then
            let i := Classical.choose h
            (z i).1 ⟨v.1, Classical.choose_spec h⟩
          else envP ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
      let liftR (z : ∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d) : Config Λ d :=
        fun v =>
          if h : ∃ i : Fin p, v.1 ∈ geom.U i then
            let i := Classical.choose h
            (z i).2 ⟨v.1, Classical.choose_spec h⟩
          else envR ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
      Ψ (liftP x) (liftR x) * star (Ψ (liftP y) (liftR y))

/-- Doubled-arm marginal of `|Ψ⟩⟨Ψ|` on the enlarged arms
`∀ i, Config (Uplus_i) d × Config (Uplus_i) d`. -/
noncomputable def doubledArmMarginalPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
           (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
  fun x y =>
    ∑ envP : Config geom.envSitesPlus d,
    ∑ envR : Config geom.envSitesPlus d,
      let liftP (z : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) : Config Λ d :=
        fun v =>
          if h : ∃ i : Fin p, v.1 ∈ geom.Uplus i then
            let i := Classical.choose h
            (z i).1 ⟨v.1, Classical.choose_spec h⟩
          else envP ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
      let liftR (z : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) : Config Λ d :=
        fun v =>
          if h : ∃ i : Fin p, v.1 ∈ geom.Uplus i then
            let i := Classical.choose h
            (z i).2 ⟨v.1, Classical.choose_spec h⟩
          else envR ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
      Ψ (liftP x) (liftR x) * star (Ψ (liftP y) (liftR y))

/-- Published locality primitives used by Lemmas 8.2–8.3 and Theorem D:
1. **Standard Lieb–Robinson propagation (`lr_realtime_ball`):** for a single operator `O` supported
   on a radius-`r` ball around `x`, real-time Heisenberg evolution `e^{i s H} O e^{-i s H}` admits
   an exponential shell expansion around `x` at any requested rate `λ > 0`.
2. **`[GoI, Lemma 3.2]` (`lem_3_2_conj`):** conjugation by an admissible all-rate line evolution
   (`≤ m_max` factors, level-count bound `L_max`) preserves `HasAllShellWeights` with a uniform
   output profile AND obeys the `[GoI, Def 2.5]` ball-conjugation bound `SatisfiesBallConj C_ball`.

Local-Hamiltonian shell commutators (`lr_comm`), Gaussian smearing bounds (`G_λ(X) - X` and
`e^H G_λ(X) e^{-H}`), `erfAdH`/`expErfcAdH` shell bounds, and canonical-field admissibility are
proved in Lean from these primitives. -/
structure GoILocalityInputs (D d p R_H maxDeg m_max : ℕ) (J_H : ℝ) : Prop where
  /-- Standard Lieb–Robinson real-time propagation on a single ball-supported operator, uniform
  over all finite lattices `Λ` and Hamiltonians `H` with fixed `(R_H, maxDeg, J_H)`. -/
  lr_realtime_ball : ∀ (lam : ℝ), 0 < lam →
    ∃ C_LR v_LR : ℝ, 0 < C_LR ∧ 0 < v_LR ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ (x : Site D) (r : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ) (s : ℝ),
          SupportedOn (Λ.filter fun y => siteDist y x ≤ r) O →
          HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
            (C_LR * (1 + (r : ℝ)) ^ D * Real.exp (v_LR * |s| + lam * (r : ℝ))) lam
            (NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H.total) * O *
             NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H.total))
  /-- `[GoI, Lemma 3.2]`: Conjugation by an admissible all-rate line evolution (`≤ m_max` factors,
  level-count bound `L_max`) preserves uniform all-rate shell weights and satisfies the
  ball-conjugation bound `SatisfiesBallConj C_ball M`. -/
  lem_3_2_conj : ∀ (L_max : ℕ) (J_max : ℝ) (genProfile inputProfile : ℝ → ℝ),
    0 ≤ J_max →
    (∀ lam, 0 < lam → 0 < genProfile lam) →
    (∀ lam, 0 < lam → 0 < inputProfile lam) →
    ∃ (C_ball : ℝ) (outputProfile : ℝ → ℝ),
      0 < C_ball ∧ (∀ lam, 0 < lam → 0 < outputProfile lam) ∧
      ∀ {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
        {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
        (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
        IsAdmissibleLineEvol geom m_max L_max genProfile J_max M →
        SatisfiesBallConj C_ball M ∧
        (HasAllShellWeights centers weights inputProfile X →
          HasAllShellWeights centers weights outputProfile (M * X * M⁻¹))

/-- Published `[GoI]` filter-splitting and doubled-Gibbs separability primitives used by Theorem D
(packaged in `exists_threshold`):
1. **`[GoI, Theorem 7.1]`:** for a positive arm-product filter `R = ⨂_i R_i`
   supported on contacts `K_i` satisfying the ball-conjugation bound `C_ball`, the logarithm
   correction `V(H, R) = -log(R e^{-H} R) - H` and polar unitary
   `P(H, R) = e^{-H'/2} R^{-1} e^{H/2}` split into separate Hermitian `V_i` and unitary `P_i` on
   the enlarged regions `Uplus_i` to norm error `C_split e^{-c_split g}`.
2. **`[GoI, Theorem 4.1]`:** supplies the ordinary-geometry threshold
   `c_star > 0` and constants `C_sep, c_sep > 0` such that for any admissible geometry and any
   separate Hermitian terminal terms `V_i` supported on `Uplus_i`, the doubled-arm marginal of
   `|√γ'⟩⟨√γ'|` (`γ' = gibbsState (H + ∑_i V_i)`) on `Uplus` is within `C_sep e^{-c_sep g}` in
   unhalved trace norm of a separable state in `SepStateP`.

Section 8.4's derivation of doubled-arm separability for the positive polar part `R = (G† G)^{1/2}`
of a non-Hermitian admissible line evolution `G = U_pol R` is proved in Lean from these primitives. -/
structure GoIDoubledGibbsInputs (D d p R_H maxDeg : ℕ) (J_H C_geom : ℝ) : Prop where
  /-- `[GoI, Theorems 4.1 & 7.1]`: for any ball-conjugation constant `C_ball > 0`, supplies an
  ordinary-geometry threshold `c_* > 0` (allowed to depend on `C_ball`) such that both (1) filter
  logarithm/polar splitting (`[GoI, Theorem 7.1]`) and (2) doubled-arm Gibbs separability with
  arbitrary separate Hermitian terminal terms on `Uplus` (`[GoI, Theorem 4.1]`) hold uniformly over
  all admissible geometries `geom.IsAdmissibleGeom c_* C_geom`. -/
  exists_threshold : ∀ (C_ball : ℝ), 0 < C_ball →
    ∃ c_star_max : ℝ, 0 < c_star_max ∧
      (∃ C_split c_split : ℝ, 0 < C_split ∧ 0 < c_split ∧
        ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ) (geom : ArmGeometry Λ p),
          H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
          geom.IsAdmissibleGeom c_star_max C_geom →
          ∀ (R_i : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ),
            (∀ i, (R_i i).PosDef) →
            let R_full := armEmbedK geom (kronPi R_i)
            SatisfiesBallConj C_ball R_full →
            let H' := -cfc Real.log (R_full * NormedSpace.exp (-H.total) * R_full)
            let V_corr := H' - H.total
            let P_corr :=
              NormedSpace.exp ((-(1 / 2 : ℂ)) • H') * R_full⁻¹ *
                NormedSpace.exp ((1 / 2 : ℂ) • H.total)
            ∃ (V_i : Fin p → Matrix (Config Λ d) (Config Λ d) ℂ)
              (P_i : ∀ i : Fin p,
                Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ),
              (∀ i, (V_i i).IsHermitian ∧ SupportedOn (geom.Uplus i) (V_i i)) ∧
              (∀ i, (P_i i)ᴴ * P_i i = 1) ∧
              opNorm (V_corr - ∑ i : Fin p, V_i i) +
                opNorm (P_corr - armEmbedPlus geom (kronPi P_i)) ≤
                C_split * Real.exp (-(c_split * geom.g))) ∧
      (∃ C_sep c_sep : ℝ, 0 < C_sep ∧ 0 < c_sep ∧
        ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ) (geom : ArmGeometry Λ p),
          H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
          geom.IsAdmissibleGeom c_star_max C_geom →
          ∀ (V_i : Fin p → Matrix (Config Λ d) (Config Λ d) ℂ),
            (∀ i, (V_i i).IsHermitian ∧ SupportedOn (geom.Uplus i) (V_i i)) →
            let γ' := gibbsState (H.total + ∑ i : Fin p, V_i i)
            ∃ σ ∈ SepStateP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d),
              traceNorm (doubledArmMarginalPlus geom (psdSqrt γ') - σ) ≤
                C_sep * Real.exp (-(c_sep * geom.g)))

/-- Published `[GoI, Lemma 3.18]` (second assertion): two-test pair separability bound with
constant `C_p` depending solely on the arm count `p ≥ 1`, stated on separable states `SepStateP`. -/
structure GoILemma318Input : Prop where
  lem_3_18_pair : ∀ (p : ℕ), 1 ≤ p →
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {α : Fin p → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
        (ρ₀_U A_U : Matrix (∀ i, α i) (∀ i, α i) ℂ)
        (Ai : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
        (η μ : ℝ),
        IsState ρ₀_U → A_U.IsHermitian →
        (∀ i, (Ai i).IsHermitian) →
        NormedSpace.exp A_U = kronPi (fun i => NormedSpace.exp (Ai i)) →
        (ρ₀_U * NormedSpace.exp A_U).trace = 1 →
        0 ≤ η → 0 ≤ μ →
        (∃ σ₀ ∈ SepStateP α, traceNorm (ρ₀_U - σ₀) ≤ η) →
        (∃ σ₁ ∈ SepStateP α,
          traceNorm (NormedSpace.exp ((1 / 2 : ℂ) • A_U) * ρ₀_U *
            NormedSpace.exp ((1 / 2 : ℂ) • A_U) - σ₁) ≤ η) →
        traceNorm (ρ₀_U * NormedSpace.exp ((1 / 2 : ℂ) • A_U)) ≤ μ →
        sepDistP ρ₀_U ((1 / 2 : ℂ) • (1 + NormedSpace.exp A_U)) ≤
          C_p * (max η μ) ^ ((1 : ℝ) / (8 * (p : ℝ)))

end GoITheoremDInterface

end ThermalTriviality
