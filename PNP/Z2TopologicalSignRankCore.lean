/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS10ForsterSignRankCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# `ℤ₂`-Topological Sign-Rank Framework, Combinatorial Tucker / Borsuk–Ulam, & Vietoris–Rips `GHD^n_k`

This module formalizes the `ℤ₂`-equivariant topological framework for sign-rank lower bounds
introduced by Florian Frick, Kaave Hosseini, and Aliaksei Vasileuski,
*"A `ℤ₂`-Topological Framework for Sign-rank Lower Bounds"* (`arXiv:2604.01510`), together with a
purely combinatorial parity proof of the general `d`-dimensional grid Ky Fan / Tucker lemma and the
resulting continuous Borsuk–Ulam theorem on `S^d` without unverified axioms:

1. **Partial Sign Matrices & Sign-Rank Bridge (`Section 1`):**
   - Defines partial sign matrices `PartialSignMatrix X Y` over `{+1, -1, *}`, `HasPartialSignRankLe`,
     and `partialSignRank`.
   - Proves exact agreement with `PNP.RS10ForsterSignRankCore.HasSignRankLe` and `signRank` on total
     sign matrices, completion monotonicity (`partialSignRank_le_completion`), submatrix monotonicity,
     and transpose invariance.

2. **Free `ℤ₂`-Simplicial Complexes, Sign Complex `S(A)`, Universality, & Nerve Duality (`Section 2`):**
   - Formalizes finite free `ℤ₂`-simplicial complexes `Z2SimplicialComplex V` and the sign complex
     `signComplex A` on `SignedCol Y = Y × Bool` (`arXiv:2604.01510`, Section 3.1).
   - Proves universality of sign complexes (`z2Complex_iso_signComplex`, Lemma 15) and transpose-nerve
     duality (`rowCoverNerve_iso_transpose_signComplex`, Claim 24).

3. **Exact Linear `ℤ₂`-Index Characterization of Sign-Rank (`Section 3`):**
   - Proves `hasPartialSignRankLe_iff_linearZ2OriginAvoidance` (`arXiv:2604.01510`, Section 3.2):
     `HasPartialSignRankLe A d` holds if and only if there exists a linear map `ℝ^Y → ℝ^d` avoiding
     the origin on every simplex of `|S(A)|`, using compact simplex minimization for the converse.

4. **Combinatorial Grid Ky Fan / Tucker Lemma & Continuous Borsuk–Ulam Theorem (`Section 4`):**
   - Proves the `d`-dimensional Kuhn-grid Ky Fan parity theorem (`grid_ky_fan_parity`) and grid
     Tucker lemma (`grid_tucker_lemma`) for every `d ≥ 0` and grid resolution `N ≥ 1` by pure finite
     double-counting modulo `2`.
   - Derives the full continuous Borsuk–Ulam theorem on the unit `L∞`-sphere `CubeBdry (d + 1)`
     (`borsuk_ulam_cube_boundary`) and on the Euclidean sphere `S^d` (`borsuk_ulam_sphere`).

5. **Vietoris–Rips Complexes `VR(Q_n, k)`, `GHD^n_k` Bounds, VC-Dimension, & Hadamard Height (`Section 5`):**
   - Defines `HasZ2CoindexGe K d` and proves `partialSignRank_ge_of_z2Coindex` (`arXiv:2604.01510`,
     Corollary 2): `HasZ2CoindexGe (signComplex A) d → d + 1 ≤ partialSignRank A`.
   - Defines the Gap Hamming Distance partial matrix `GHD n k` (`2 * k < n`), proves the exact upper
     bound `partialSignRank (GHD n k) ≤ 2 * k + 1` (Fact 16), the `ℤ₂`-map from `VR(Q_n, k)` into
     `S(GHD^n_k)` (Lemma 20), and the unconditional moment-curve lower bound
     `k + 1 ≤ partialSignRank (GHD n k)` (Theorem 17), plus exact sharpness `partialSignRank (GHD 3 1) = 3`.
   - Formalizes the sparse-regime Chernoff binomial-tail estimate (`chernoff_upper_binomial_tail`,
     `fhv_claim23_alpha_bound`, `fhv_maximal_t_asymp`) and `t`-face subcomplex `vrSubcomplex n k t`
     underlying the sharp `(1 - o_k(1)) 2k` bound (`arXiv:2604.01510`, Section 4.2–4.3).
   - Proves VC-dimension lower bounds (`vc_le_z2Coindex_add_one`), the `1`-vs-`(k+1)` VC collapse
     on `GHD n k` for `4 * k < n`, and the exact Hadamard intersection-poset height bound
     `hadamard_poset_height_le` (`≤ n + 1`, `arXiv:2604.01510`, Lemma 31).

## References

- Florian Frick, Kaave Hosseini, and Aliaksei Vasileuski,
  *"A `ℤ₂`-Topological Framework for Sign-rank Lower Bounds"*, `arXiv:2604.01510`.
- Hamed Hatami, Kaave Hosseini, and Xiang Meng,
  *"A Borsuk–Ulam Lower Bound for Sign-Rank and Its Applications"*,
  *STOC '23*, `doi:10.1145/3564246.3585210`, `ECCC TR22-130`.
- Prior Lean 4 sign-rank foundations credited: `https://github.com/cslib-community/cslib-frontier`
  (`Communication/{SignRank,Forster,QuadFormSignRank,PaturiSimon}.lean`) and
  `https://github.com/open-goat/pequalnp-proofs` (`SignRank.lean`).
-/

set_option autoImplicit false

namespace PNP.Z2TopologicalSignRankCore

open scoped BigOperators Matrix
open PNP.RS10ForsterSignRankCore
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (HasSignRankLe)

/-! ## Section 1: Partial Sign Matrices & Exact Bridge to `RS10ForsterSignRankCore` -/

/-- Entry of a partial sign matrix in `{+1, -1, *}`. -/
inductive PartialSign where
  -- Positive sign entry `+1`.
  | pos
  -- Negative sign entry `-1`.
  | neg
  -- Unspecified (don't-care) entry `*`.
  | star
  deriving DecidableEq, Repr

/-- Real value associated to a `PartialSign` (`+1`, `-1`, or `0` for `*`). -/
def PartialSign.toReal : PartialSign → ℝ
  | .pos => 1
  | .neg => -1
  | .star => 0

/-- Flip the sign of a `PartialSign`, leaving `*` fixed. -/
def PartialSign.negSign : PartialSign → PartialSign
  | .pos => .neg
  | .neg => .pos
  | .star => .star

/-- Convert a Boolean to a total `PartialSign` consistent with `sgn` (`false ↦ +1`, `true ↦ -1`). -/
def PartialSign.ofBool (b : Bool) : PartialSign :=
  if b then .neg else .pos

/-- A partial sign matrix over row index `X` and column index `Y`. -/
abbrev PartialSignMatrix (X Y : Type) := X → Y → PartialSign

/-- Convert a real matrix to a partial sign matrix, sending `+1 ↦ pos`, `-1 ↦ neg`, else `star`. -/
noncomputable def ofTotalSignMatrix {X Y : Type} (M : Matrix X Y ℝ) : PartialSignMatrix X Y := by
  classical
  exact fun x y => if M x y = 1 then .pos else if M x y = -1 then .neg else .star

/-- Transpose of a partial sign matrix. -/
def transposePartial {X Y : Type} (A : PartialSignMatrix X Y) : PartialSignMatrix Y X :=
  fun y x => A x y

/-- A real matrix `M` is a total sign-matrix completion of a partial sign matrix `A` if `M` is a
sign matrix agreeing with `A` on every specified (`pos` or `neg`) entry. -/
def IsCompletionOf {X Y : Type} (M : Matrix X Y ℝ) (A : PartialSignMatrix X Y) : Prop :=
  IsSignMatrix M ∧ ∀ x y, (A x y = .pos → M x y = 1) ∧ (A x y = .neg → M x y = -1)

/-- Partial sign-rank upper bound `rank_±(A) ≤ r`: there exist `u : X → Fin r → ℝ` and
`v : Y → Fin r → ℝ` matching the strict sign of `A` on every specified entry. -/
def HasPartialSignRankLe {X Y : Type} (A : PartialSignMatrix X Y) (r : ℕ) : Prop :=
  ∃ (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ),
    ∀ x y, (A x y = .pos → 0 < dotProduct (u x) (v y)) ∧
      (A x y = .neg → dotProduct (u x) (v y) < 0)

/-- Exact partial sign-rank `partialSignRank A : ℕ` defined as the least `r` satisfying
`HasPartialSignRankLe A r`. -/
noncomputable def partialSignRank {X Y : Type} (A : PartialSignMatrix X Y) : ℕ :=
  sInf { r : ℕ | HasPartialSignRankLe A r }

/-- Monotonicity of `HasPartialSignRankLe` in the dimension `r`. -/
theorem hasPartialSignRankLe_mono {X Y : Type} {A : PartialSignMatrix X Y} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h : HasPartialSignRankLe A r₁) : HasPartialSignRankLe A r₂ := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨fun x i => if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0,
    fun y i => if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0, fun x y => ?_⟩
  have hdot : dotProduct (fun i : Fin r₂ => if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0)
      (fun i : Fin r₂ => if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0) =
      dotProduct (u x) (v y) := by
    dsimp only [dotProduct]
    have hsplit : ∀ i : Fin r₂,
        (if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0) *
          (if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0) =
        if hi : i.val < r₁ then u x ⟨i.val, hi⟩ * v y ⟨i.val, hi⟩ else 0 := fun i => by
      by_cases hi : i.val < r₁ <;> simp [hi]
    simp_rw [hsplit]
    let S : Finset (Fin r₂) := Finset.univ.filter fun i : Fin r₂ => i.val < r₁
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin r₂)), i ∉ S →
        (if hi : i.val < r₁ then u x ⟨i.val, hi⟩ * v y ⟨i.val, hi⟩ else 0) = 0 := by
      intro i _ hi
      have hlt : ¬ i.val < r₁ := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      simp [hlt]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi; simp [(Finset.mem_filter.mp hi).2]
  rw [hdot]
  exact huv x y

/-- Every finite partial sign matrix admits a trivial sign-representation of dimension `|X|`. -/
theorem hasPartialSignRankLe_card_left {X Y : Type} [Fintype X] (A : PartialSignMatrix X Y) :
    HasPartialSignRankLe A (Fintype.card X) := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun x i => if e x = i then 1 else 0,
    fun y i => (A (e.symm i) y).toReal, fun x y => ?_⟩
  have hdot : dotProduct (fun i : Fin (Fintype.card X) => if e x = i then (1 : ℝ) else 0)
      (fun i => (A (e.symm i) y).toReal) = (A x y).toReal := by
    simp [dotProduct, e.symm_apply_apply]
  rw [hdot]
  constructor <;> intro h <;> rw [h] <;> norm_num [PartialSign.toReal]

/-- Every finite partial sign matrix admits a trivial sign-representation of dimension `|Y|`. -/
theorem hasPartialSignRankLe_card_right {X Y : Type} [Fintype Y] (A : PartialSignMatrix X Y) :
    HasPartialSignRankLe A (Fintype.card Y) := by
  classical
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  refine ⟨fun x j => (A x (e.symm j)).toReal,
    fun y j => if e y = j then 1 else 0, fun x y => ?_⟩
  have hdot : dotProduct (fun j : Fin (Fintype.card Y) => (A x (e.symm j)).toReal)
      (fun j => if e y = j then (1 : ℝ) else 0) = (A x y).toReal := by
    simp [dotProduct, e.symm_apply_apply]
  rw [hdot]
  constructor <;> intro h <;> rw [h] <;> norm_num [PartialSign.toReal]

/-- For finite `X`, `partialSignRank A` is attained by an actual sign-representation. -/
theorem partialSignRank_spec {X Y : Type} [Fintype X] (A : PartialSignMatrix X Y) :
    HasPartialSignRankLe A (partialSignRank A) :=
  Nat.sInf_mem (s := { r : ℕ | HasPartialSignRankLe A r })
    ⟨Fintype.card X, hasPartialSignRankLe_card_left A⟩

/-- Characterization `partialSignRank A ≤ r ↔ HasPartialSignRankLe A r` for finite `X`. -/
theorem partialSignRank_le_iff {X Y : Type} [Fintype X] (A : PartialSignMatrix X Y) (r : ℕ) :
    partialSignRank A ≤ r ↔ HasPartialSignRankLe A r :=
  ⟨fun hle => hasPartialSignRankLe_mono hle (partialSignRank_spec A), fun hr => Nat.sInf_le hr⟩

/-- Submatrix monotonicity for `HasPartialSignRankLe`. -/
theorem hasPartialSignRankLe_submatrix {X Y X' Y' : Type} {A : PartialSignMatrix X Y} {r : ℕ}
    (f : X' → X) (g : Y' → Y) (h : HasPartialSignRankLe A r) :
    HasPartialSignRankLe (fun x' y' => A (f x') (g y')) r := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨fun x' => u (f x'), fun y' => v (g y'), fun x' y' => huv (f x') (g y')⟩

/-- Submatrix monotonicity for `partialSignRank`. -/
theorem partialSignRank_submatrix_le {X Y X' Y' : Type} [Fintype X] [Fintype X']
    (A : PartialSignMatrix X Y) (f : X' → X) (g : Y' → Y) :
    partialSignRank (fun x' y' => A (f x') (g y')) ≤ partialSignRank A :=
  (partialSignRank_le_iff _ _).mpr (hasPartialSignRankLe_submatrix f g (partialSignRank_spec A))

/-- Transpose invariance for `HasPartialSignRankLe`. -/
theorem hasPartialSignRankLe_transpose {X Y : Type} {A : PartialSignMatrix X Y} {r : ℕ} :
    HasPartialSignRankLe (transposePartial A) r ↔ HasPartialSignRankLe A r := by
  constructor <;> rintro ⟨u, v, huv⟩ <;> refine ⟨v, u, fun x y => ?_⟩
  · simpa [dotProduct_comm, transposePartial] using huv y x
  · simpa [dotProduct_comm, transposePartial] using huv y x

/-- Transpose invariance for `partialSignRank`. -/
theorem partialSignRank_transpose {X Y : Type} [Fintype X] [Fintype Y]
    (A : PartialSignMatrix X Y) :
    partialSignRank (transposePartial A) = partialSignRank A := by
  apply le_antisymm
  · exact (partialSignRank_le_iff _ _).mpr
      (hasPartialSignRankLe_transpose.mpr (partialSignRank_spec A))
  · exact (partialSignRank_le_iff _ _).mpr
      (hasPartialSignRankLe_transpose.mp (partialSignRank_spec (transposePartial A)))

/-- Exact equivalence between `HasPartialSignRankLe` and `RS10ForsterSignRankCore.HasSignRankLe`
on total sign matrices. -/
theorem hasPartialSignRankLe_ofTotal_iff {X Y : Type} {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (r : ℕ) :
    HasPartialSignRankLe (ofTotalSignMatrix M) r ↔ HasSignRankLe M r := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v, fun x y => ?_⟩
    rcases hM x y with h1 | hm1
    · have hp : ofTotalSignMatrix M x y = .pos := by simp [ofTotalSignMatrix, h1]
      have hpos := (huv x y).1 hp
      rw [h1, one_mul]; exact hpos
    · have hn : ofTotalSignMatrix M x y = .neg := by
        simp only [ofTotalSignMatrix, hm1]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hne]
      have hneg := (huv x y).2 hn
      rw [hm1]; linarith
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v, fun x y => ⟨fun hp => ?_, fun hn => ?_⟩⟩
    · have h1 : M x y = 1 := by
        rcases hM x y with h | h
        · exact h
        · exfalso
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [ofTotalSignMatrix, h, hne] at hp
      have hpos := huv x y
      rw [h1, one_mul] at hpos; exact hpos
    · have hm1 : M x y = -1 := by
        rcases hM x y with h | h
        · exfalso; simp [ofTotalSignMatrix, h] at hn
        · exact h
      have hpos := huv x y
      rw [hm1] at hpos; linarith

/-- Exact equality `partialSignRank (ofTotalSignMatrix M) = signRank M` for total sign matrices. -/
theorem partialSignRank_ofTotal_eq_signRank {X Y : Type} [Fintype X] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) :
    partialSignRank (ofTotalSignMatrix M) = signRank M := by
  apply le_antisymm
  · exact (partialSignRank_le_iff _ _).mpr
      ((hasPartialSignRankLe_ofTotal_iff hM _).mpr (signRank_spec hM))
  · exact (signRank_le_iff hM _).mpr
      ((hasPartialSignRankLe_ofTotal_iff hM _).mp (partialSignRank_spec _))

/-- Any total sign-matrix completion `M` of a partial sign matrix `A` has sign-rank at least
`partialSignRank A`. -/
theorem partialSignRank_le_completion {X Y : Type} [Fintype X] {A : PartialSignMatrix X Y}
    {M : Matrix X Y ℝ} (hcomp : IsCompletionOf M A) :
    partialSignRank A ≤ signRank M := by
  obtain ⟨u, v, huv⟩ := signRank_spec hcomp.1
  refine (partialSignRank_le_iff A (signRank M)).mpr ⟨u, v, fun x y => ⟨fun hp => ?_, fun hn => ?_⟩⟩
  · have h1 := (hcomp.2 x y).1 hp
    have hpos := huv x y
    rw [h1, one_mul] at hpos; exact hpos
  · have hm1 := (hcomp.2 x y).2 hn
    have hpos := huv x y
    rw [hm1] at hpos; linarith

/-! ## Section 2: Free `ℤ₂`-Simplicial Complexes, Sign Complex `S(A)`, & Nerve Duality -/

/-- A finite free `ℤ₂`-abstract simplicial complex on vertex type `V`: an involutive fixed-point-free
action `inv` together with a downward-closed, `inv`-invariant family of faces containing no
antipodal pair `{v, inv v}`. -/
structure Z2SimplicialComplex (V : Type) [DecidableEq V] where
  -- Fixed-point-free involution generating the `ℤ₂`-action on vertices.
  inv : V → V
  -- Involution law `inv (inv v) = v`.
  inv_involutive : ∀ v, inv (inv v) = v
  -- Freeness on vertices: no vertex is fixed by `inv`.
  inv_free : ∀ v, inv v ≠ v
  -- Abstract simplices (faces) of the complex.
  faces : Finset V → Prop
  -- Downward closure under subsets.
  faces_downward : ∀ {σ τ}, τ ⊆ σ → faces σ → faces τ
  -- `ℤ₂`-equivariance of faces.
  faces_equivariant : ∀ {σ}, faces σ → faces (σ.image inv)
  -- Freeness on faces: no face contains both `v` and `inv v`.
  faces_free : ∀ {σ}, faces σ → ∀ v ∈ σ, inv v ∉ σ

/-- A `ℤ₂`-equivariant simplicial map between free `ℤ₂`-simplicial complexes. -/
structure Z2SimplicialMap {V W : Type} [DecidableEq V] [DecidableEq W]
    (K : Z2SimplicialComplex V) (L : Z2SimplicialComplex W) where
  -- Underlying vertex map.
  toFun : V → W
  -- Equivariance with respect to the `ℤ₂`-involutions.
  map_inv : ∀ v, toFun (K.inv v) = L.inv (toFun v)
  -- Preservation of faces.
  map_faces : ∀ {σ}, K.faces σ → L.faces (σ.image toFun)

/-- A `ℤ₂`-equivariant simplicial isomorphism between free `ℤ₂`-simplicial complexes. -/
structure Z2SimplicialIso {V W : Type} [DecidableEq V] [DecidableEq W]
    (K : Z2SimplicialComplex V) (L : Z2SimplicialComplex W) where
  -- Underlying vertex bijection.
  equiv : V ≃ W
  -- Equivariance with respect to the `ℤ₂`-involutions.
  map_inv : ∀ v, equiv (K.inv v) = L.inv (equiv v)
  -- Exact preservation of faces in both directions.
  faces_iff : ∀ σ : Finset V, K.faces σ ↔ L.faces (σ.image equiv)

/-- Signed column vertex `Y × Bool` where `(y, true)` represents `y⁺` and `(y, false)` represents
`y⁻`. -/
abbrev SignedCol (Y : Type) := Y × Bool

/-- Free `ℤ₂`-involution on `SignedCol Y` exchanging `(y, true)` and `(y, false)`. -/
def signedColInv {Y : Type} (p : SignedCol Y) : SignedCol Y := (p.1, !p.2)

/-- Positive row simplex `σ_x⁺ = {y⁺ : A x y = +1} ∪ {y⁻ : A x y = -1}`. -/
def rowSimplexPos {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (x : X) : Finset (SignedCol Y) :=
  Finset.univ.filter fun p =>
    (p.2 = true ∧ A x p.1 = .pos) ∨ (p.2 = false ∧ A x p.1 = .neg)

/-- Negative (antipodal) row simplex `σ_x⁻ = {y⁻ : A x y = +1} ∪ {y⁺ : A x y = -1}`. -/
def rowSimplexNeg {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (x : X) : Finset (SignedCol Y) :=
  (rowSimplexPos A x).image signedColInv

/-- Membership characterization for `rowSimplexPos`. -/
theorem mem_rowSimplexPos {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (x : X) (p : SignedCol Y) :
    p ∈ rowSimplexPos A x ↔
      (p.2 = true ∧ A x p.1 = .pos) ∨ (p.2 = false ∧ A x p.1 = .neg) := by
  simp [rowSimplexPos]

/-- Membership characterization for `rowSimplexNeg`. -/
theorem mem_rowSimplexNeg {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (x : X) (p : SignedCol Y) :
    p ∈ rowSimplexNeg A x ↔
      (p.2 = false ∧ A x p.1 = .pos) ∨ (p.2 = true ∧ A x p.1 = .neg) := by
  rcases p with ⟨y, b⟩
  simp only [rowSimplexNeg, Finset.mem_image, mem_rowSimplexPos, signedColInv]
  constructor
  · rintro ⟨⟨y', b'⟩, h, hEq⟩
    cases hEq
    cases b' <;> simpa using h
  · intro h
    refine ⟨(y, !b), ?_, by cases b <;> rfl⟩
    cases b <;> simpa using h

/-- Image of `rowSimplexNeg` under `signedColInv` recovers `rowSimplexPos`. -/
theorem image_signedColInv_rowSimplexNeg {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (x : X) :
    (rowSimplexNeg A x).image signedColInv = rowSimplexPos A x := by
  ext ⟨y, b⟩
  simp only [Finset.mem_image, mem_rowSimplexNeg, mem_rowSimplexPos, signedColInv]
  constructor
  · rintro ⟨⟨y', b'⟩, h, hEq⟩
    cases hEq
    cases b' <;> simpa using h
  · intro h
    refine ⟨(y, !b), ?_, by cases b <;> rfl⟩
    cases b <;> simpa using h

/-- The **sign complex** `S(A)` of a partial sign matrix `A` (`arXiv:2604.01510`, Section 3.1):
simplices are all subsets of `σ_x⁺` or `σ_x⁻` for some row `x`. -/
def signComplex {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) : Z2SimplicialComplex (SignedCol Y) where
  inv := signedColInv
  inv_involutive := fun ⟨y, b⟩ => by simp [signedColInv]
  inv_free := fun ⟨y, b⟩ h => by cases b <;> simp [signedColInv] at h
  faces := fun σ => ∃ x : X, σ ⊆ rowSimplexPos A x ∨ σ ⊆ rowSimplexNeg A x
  faces_downward := fun hsub ⟨x, hx⟩ => ⟨x, hx.imp (fun h => hsub.trans h) (fun h => hsub.trans h)⟩
  faces_equivariant := fun ⟨x, hx⟩ => by
    refine ⟨x, ?_⟩
    rcases hx with h | h
    · exact Or.inr (Finset.image_subset_image h)
    · left
      rw [← image_signedColInv_rowSimplexNeg A x]
      exact Finset.image_subset_image h
  faces_free := fun ⟨x, hx⟩ p hp hinv => by
    rcases hx with h | h
    · have h1 := (mem_rowSimplexPos A x p).mp (h hp)
      have h2 := (mem_rowSimplexPos A x (signedColInv p)).mp (h hinv)
      cases hb : p.2 <;> simp_all [signedColInv]
    · have h1 := (mem_rowSimplexNeg A x p).mp (h hp)
      have h2 := (mem_rowSimplexNeg A x (signedColInv p)).mp (h hinv)
      cases hb : p.2 <;> simp_all [signedColInv]

/-- Partial sign matrix associated to a finite free `ℤ₂`-simplicial complex `K` with an orbit
orientation `posRep : V → Bool` satisfying `posRep (K.inv v) = !posRep v`: rows are all faces of `K`
and columns are the positive representatives `{v : V // posRep v = true}`. -/
def matrixOfComplex {V : Type} [DecidableEq V] (K : Z2SimplicialComplex V)
    (posRep : V → Bool) :
    PartialSignMatrix { σ : Finset V // K.faces σ } { v : V // posRep v = true } :=
  fun σ v =>
    if v.1 ∈ σ.1 then .pos
    else if K.inv v.1 ∈ σ.1 then .neg
    else .star

/-- **Universality of Sign Complexes (`arXiv:2604.01510`, Lemma 15):**
Every finite free `ℤ₂`-simplicial complex `K` equipped with an orbit orientation
`posRep : V → Bool` (`posRep (K.inv v) = !posRep v`) is `ℤ₂`-isomorphic to `signComplex` of
`matrixOfComplex K posRep`. -/
noncomputable def z2Complex_iso_signComplex {V : Type} [Fintype V] [DecidableEq V]
    (K : Z2SimplicialComplex V) (posRep : V → Bool)
    (hpos : ∀ v, posRep (K.inv v) = !posRep v) :
    Z2SimplicialIso K (signComplex (matrixOfComplex K posRep)) := by
  classical
  let PosV := { v : V // posRep v = true }
  let fwd : V → SignedCol PosV := fun v =>
    if hv : posRep v = true then (⟨v, hv⟩, true)
    else (⟨K.inv v, by rw [hpos v]; cases hp : posRep v <;> simp_all⟩, false)
  let bwd : SignedCol PosV → V := fun p => if p.2 then p.1.1 else K.inv p.1.1
  have hleft : Function.LeftInverse bwd fwd := by
    intro v
    dsimp only [fwd, bwd]
    by_cases hv : posRep v = true
    · simp [hv]
    · simp only [hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact K.inv_involutive v
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨⟨v, hv⟩, b⟩
    cases b
    · dsimp only [fwd, bwd]
      have hinv : posRep (K.inv v) ≠ true := by rw [hpos v, hv]; decide
      simp only [Bool.false_eq_true, ↓reduceIte, hinv, ↓reduceDIte]
      ext
      · exact K.inv_involutive v
      · rfl
    · simp [fwd, bwd, hv]
  let eqv : V ≃ SignedCol PosV := ⟨fwd, bwd, hleft, hright⟩
  refine
    { equiv := eqv
      map_inv := fun v => by
        change fwd (K.inv v) = signedColInv (fwd v)
        dsimp only [fwd, signedColInv]
        by_cases hv : posRep v = true
        · have hinv : posRep (K.inv v) ≠ true := by rw [hpos v, hv]; decide
          simp only [hv, hinv, ↓reduceDIte, Bool.not_true]
          ext
          · exact K.inv_involutive v
          · rfl
        · have hinv : posRep (K.inv v) = true := by
            rw [hpos v]; cases hp : posRep v <;> simp_all
          simp [hv, hinv]
      faces_iff := fun σ => by
        have hfwd_pos : ∀ (τ : Finset V) (hτ : K.faces τ) (v : V),
            fwd v ∈ rowSimplexPos (matrixOfComplex K posRep) ⟨τ, hτ⟩ ↔ v ∈ τ := by
          intro τ hτ v
          rw [mem_rowSimplexPos]
          dsimp only [fwd]
          by_cases hv : posRep v = true
          · simp only [hv, ↓reduceDIte, Bool.true_eq_false, false_and, or_false, true_and,
              matrixOfComplex]
            by_cases hmem : v ∈ τ
            · simp [hmem]
            · simp only [hmem, ↓reduceIte]
              by_cases hkm : K.inv v ∈ τ <;> simp [hkm]
          · simp only [hv, ↓reduceDIte, Bool.false_eq_true, false_and, true_and, false_or,
              matrixOfComplex]
            rw [K.inv_involutive v]
            by_cases hkm : K.inv v ∈ τ
            · have hnot : v ∉ τ := fun hvt => K.faces_free hτ (K.inv v) hkm
                (by rwa [K.inv_involutive v])
              simp [hkm, hnot]
            · simp only [hkm, ↓reduceIte]
              by_cases hmem : v ∈ τ <;> simp [hmem]
        have hfwd_neg : ∀ (τ : Finset V) (hτ : K.faces τ) (v : V),
            fwd v ∈ rowSimplexNeg (matrixOfComplex K posRep) ⟨τ, hτ⟩ ↔ K.inv v ∈ τ := by
          intro τ hτ v
          rw [mem_rowSimplexNeg]
          dsimp only [fwd]
          by_cases hv : posRep v = true
          · simp only [hv, ↓reduceDIte, Bool.true_eq_false, false_and, true_and, false_or,
              matrixOfComplex]
            by_cases hmem : v ∈ τ
            · have hnot : K.inv v ∉ τ := K.faces_free hτ v hmem
              simp [hmem, hnot]
            · simp only [hmem, ↓reduceIte]
              by_cases hkm : K.inv v ∈ τ <;> simp [hkm]
          · simp only [hv, ↓reduceDIte, true_and, Bool.false_eq_true, false_and, or_false,
              matrixOfComplex]
            by_cases hkm : K.inv v ∈ τ
            · simp [hkm]
            · simp only [hkm, ↓reduceIte]
              rw [K.inv_involutive v]
              by_cases hmem : v ∈ τ <;> simp [hmem]
        constructor
        · intro hσ
          refine ⟨⟨σ, hσ⟩, Or.inl ?_⟩
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨v, hvσ, rfl⟩
          exact (hfwd_pos σ hσ v).mpr hvσ
        · rintro ⟨⟨τ, hτ⟩, hsub | hsub⟩
          · refine K.faces_downward (fun v hv => ?_) hτ
            exact (hfwd_pos τ hτ v).mp (hsub (Finset.mem_image_of_mem eqv hv))
          · refine K.faces_downward (fun v hv => ?_) (K.faces_equivariant hτ)
            have hkv : K.inv v ∈ τ :=
              (hfwd_neg τ hτ v).mp (hsub (Finset.mem_image_of_mem eqv hv))
            exact Finset.mem_image.mpr ⟨K.inv v, hkv, K.inv_involutive v⟩ }

/-- Nerve of the row-simplex cover `{σ_x⁺, σ_x⁻}_{x ∈ X}` of `signComplex A`: a finite subset
`F ⊆ SignedCol X` is a simplex of the nerve iff the corresponding row simplices have a nonempty
common intersection in `SignedCol Y`. -/
def rowCoverNerve {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : PartialSignMatrix X Y) : Z2SimplicialComplex (SignedCol X) where
  inv := signedColInv
  inv_involutive := fun ⟨x, b⟩ => by simp [signedColInv]
  inv_free := fun ⟨x, b⟩ h => by cases b <;> simp [signedColInv] at h
  faces := fun F => ∃ p : SignedCol Y, ∀ q ∈ F,
    if q.2 then p ∈ rowSimplexPos A q.1 else p ∈ rowSimplexNeg A q.1
  faces_downward := fun hsub ⟨p, hp⟩ => ⟨p, fun q hq => hp q (hsub hq)⟩
  faces_equivariant := fun ⟨p, hp⟩ => by
    refine ⟨signedColInv p, fun q hq => ?_⟩
    rcases Finset.mem_image.mp hq with ⟨⟨x, b⟩, hmem, rfl⟩
    have hq0 := hp (x, b) hmem
    cases b
    · simp only [signedColInv, Bool.not_false, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at hq0
      rw [← image_signedColInv_rowSimplexNeg A x]
      exact Finset.mem_image_of_mem signedColInv hq0
    · simp only [signedColInv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at hq0
      exact Finset.mem_image_of_mem signedColInv hq0
  faces_free := fun ⟨p, hp⟩ q hq hinv => by
    have h1 := hp q hq
    have h2 := hp (signedColInv q) hinv
    cases hb : q.2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, mem_rowSimplexNeg] at h1
      simp only [signedColInv, hb, Bool.not_false, ↓reduceIte, mem_rowSimplexPos] at h2
      cases hp2 : p.2 <;> simp_all
    · simp only [hb, ↓reduceIte, mem_rowSimplexPos] at h1
      simp only [signedColInv, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        mem_rowSimplexNeg] at h2
      cases hp2 : p.2 <;> simp_all

/-- **Transpose-Nerve Duality (`arXiv:2604.01510`, Section 5.1 Claim 24):**
The nerve of the row-simplex cover `{σ_x⁺, σ_x⁻}` of `signComplex A` is `ℤ₂`-isomorphic (via the
identity map on `SignedCol X`) to `signComplex (transposePartial A)`. -/
def rowCoverNerve_iso_transpose_signComplex {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : PartialSignMatrix X Y) :
    Z2SimplicialIso (rowCoverNerve A) (signComplex (transposePartial A)) where
  equiv := Equiv.refl (SignedCol X)
  map_inv := fun _ => rfl
  faces_iff := fun F => by
    have himg : F.image (Equiv.refl (SignedCol X)) = F := by ext q; simp
    rw [himg]
    simp only [rowCoverNerve, signComplex]
    constructor
    · rintro ⟨⟨y, b⟩, hy⟩
      refine ⟨y, ?_⟩
      cases b
      · refine Or.inr fun ⟨x, q2⟩ hq => ?_
        have h1 := hy (x, q2) hq
        rw [mem_rowSimplexNeg]
        cases q2
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_rowSimplexNeg] at h1
          exact Or.inl ⟨rfl, by simpa [transposePartial] using h1⟩
        · simp only [↓reduceIte, mem_rowSimplexPos] at h1
          exact Or.inr ⟨rfl, by simpa [transposePartial] using h1⟩
      · refine Or.inl fun ⟨x, q2⟩ hq => ?_
        have h1 := hy (x, q2) hq
        rw [mem_rowSimplexPos]
        cases q2
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_rowSimplexNeg] at h1
          exact Or.inr ⟨rfl, by simpa [transposePartial] using h1⟩
        · simp only [↓reduceIte, mem_rowSimplexPos] at h1
          exact Or.inl ⟨rfl, by simpa [transposePartial] using h1⟩
    · rintro ⟨y, hsub | hsub⟩
      · refine ⟨(y, true), fun ⟨x, q2⟩ hq => ?_⟩
        have h1 := (mem_rowSimplexPos (transposePartial A) y (x, q2)).mp (hsub hq)
        cases q2
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_rowSimplexNeg]
          simp only [Bool.false_eq_true, false_and, true_and, false_or, transposePartial] at h1
          exact Or.inr ⟨trivial, h1⟩
        · simp only [↓reduceIte, mem_rowSimplexPos]
          simp only [true_and, Bool.true_eq_false, false_and, or_false, transposePartial] at h1
          exact Or.inl ⟨trivial, h1⟩
      · refine ⟨(y, false), fun ⟨x, q2⟩ hq => ?_⟩
        have h1 := (mem_rowSimplexNeg (transposePartial A) y (x, q2)).mp (hsub hq)
        cases q2
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_rowSimplexNeg]
          simp only [true_and, Bool.false_eq_true, false_and, or_false, transposePartial] at h1
          exact Or.inl ⟨trivial, h1⟩
        · simp only [↓reduceIte, mem_rowSimplexPos]
          simp only [Bool.true_eq_false, false_and, true_and, false_or, transposePartial] at h1
          exact Or.inr ⟨trivial, h1⟩

/-! ## Section 3: Exact Linear `ℤ₂`-Index Characterization of Sign-Rank -/

/-- A real weight vector `w : V → ℝ` is a convex combination supported on the finite set `σ`. -/
def IsConvexWeightsOn {V : Type} (σ : Finset V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ σ → w v = 0) ∧ (∑ v ∈ σ, w v = 1)

/-- Linear evaluation of a convex weight vector `w` on `SignedCol Y` under column vectors
`v : Y → Fin d → ℝ`, mapping `(y, true) ↦ v y` and `(y, false) ↦ -v y`. -/
def signComplexEval {Y : Type} [Fintype Y] {d : ℕ} (v : Y → Fin d → ℝ)
    (w : SignedCol Y → ℝ) : Fin d → ℝ :=
  fun i => ∑ p : SignedCol Y, w p * (if p.2 then v p.1 i else -v p.1 i)

/-- **Linear `ℤ₂`-Origin Avoidance (`arXiv:2604.01510`, Section 3.2):**
There exists a linear map `ℝ^Y → ℝ^d` (specified by column images `v : Y → Fin d → ℝ`) whose
restriction to the geometric realization `|S(A)|` never hits `0`. -/
def LinearZ2OriginAvoidance {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (d : ℕ) : Prop :=
  ∃ v : Y → Fin d → ℝ, ∀ σ : Finset (SignedCol Y),
    (signComplex A).faces σ → σ.Nonempty →
      ∀ w : SignedCol Y → ℝ, IsConvexWeightsOn σ w → signComplexEval v w ≠ 0

private theorem isCompact_convexWeightsOn {V : Type} [Fintype V] [DecidableEq V]
    (σ : Finset V) :
    IsCompact { w : V → ℝ | IsConvexWeightsOn σ w } := by
  let box : Set (V → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : { w : V → ℝ | IsConvexWeightsOn σ w } ⊆ box := by
    intro w ⟨hnn, hsupp, hsum⟩ v _
    refine ⟨hnn v, ?_⟩
    by_cases hv : v ∈ σ
    · have hle : w v ≤ ∑ u ∈ σ, w u :=
        Finset.single_le_sum (fun u _ => hnn u) hv
      linarith
    · rw [hsupp v hv]; exact zero_le_one
  have hclosed : IsClosed { w : V → ℝ | IsConvexWeightsOn σ w } := by
    have h1 : IsClosed { w : V → ℝ | ∀ v, 0 ≤ w v } := by
      rw [show { w : V → ℝ | ∀ v, 0 ≤ w v } = ⋂ v : V, { w : V → ℝ | 0 ≤ w v } by ext; simp]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed { w : V → ℝ | ∀ v, v ∉ σ → w v = 0 } := by
      rw [show { w : V → ℝ | ∀ v, v ∉ σ → w v = 0 } =
          ⋂ v : V, ⋂ (_ : v ∉ σ), { w : V → ℝ | w v = 0 } by ext; simp]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
    have h3 : IsClosed { w : V → ℝ | ∑ v ∈ σ, w v = 1 } :=
      isClosed_eq (continuous_finsetSum σ fun v _ => continuous_apply v) continuous_const
    have hset : { w : V → ℝ | IsConvexWeightsOn σ w } =
        ({ w : V → ℝ | ∀ v, 0 ≤ w v } ∩ { w : V → ℝ | ∀ v, v ∉ σ → w v = 0 }) ∩
          { w : V → ℝ | ∑ v ∈ σ, w v = 1 } := by
      ext w; simp [IsConvexWeightsOn, and_assoc]
    rw [hset]
    exact (h1.inter h2).inter h3
  exact hbox.of_isClosed_subset hclosed hsub

private theorem signComplexEval_linear_comb {Y : Type} [Fintype Y] {d : ℕ}
    (v : Y → Fin d → ℝ) (w₁ w₂ : SignedCol Y → ℝ) (a b : ℝ) :
    signComplexEval v (fun p => a * w₁ p + b * w₂ p) =
      fun i => a * signComplexEval v w₁ i + b * signComplexEval v w₂ i := by
  ext i
  simp only [signComplexEval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

private theorem signComplexEval_indicator {Y : Type} [Fintype Y] [DecidableEq Y] {d : ℕ}
    (v : Y → Fin d → ℝ) (p : SignedCol Y) :
    signComplexEval v (fun q => if q = p then 1 else 0) =
      fun i => if p.2 then v p.1 i else -v p.1 i := by
  ext i
  dsimp only [signComplexEval]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ p) h

private theorem continuous_signComplexEval_normSq {Y : Type} [Fintype Y] {d : ℕ}
    (v : Y → Fin d → ℝ) :
    Continuous (fun w : SignedCol Y → ℝ =>
      dotProduct (signComplexEval v w) (signComplexEval v w)) := by
  have hcomp : ∀ i : Fin d, Continuous (fun w : SignedCol Y → ℝ => signComplexEval v w i) :=
    fun i => continuous_finsetSum Finset.univ fun p _ =>
      (continuous_apply p).mul continuous_const
  exact continuous_finsetSum Finset.univ fun i _ => (hcomp i).mul (hcomp i)

/-- **Exact Linear `ℤ₂`-Index Characterization of Sign-Rank (`arXiv:2604.01510`, Lemma 1):**
A partial sign matrix `A` on finite columns `Y` has partial sign-rank `≤ d` if and only if there
exist column vectors `v : Y → Fin d → ℝ` avoiding the origin on every nonempty simplex of
`|S(A)|`. -/
theorem hasPartialSignRankLe_iff_linearZ2OriginAvoidance {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : PartialSignMatrix X Y) (d : ℕ) :
    HasPartialSignRankLe A d ↔ LinearZ2OriginAvoidance A d := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨v, fun σ ⟨x, hx⟩ _ w ⟨hnn, hsupp, hsum⟩ hzero => ?_⟩
    have hdot0 : dotProduct (u x) (signComplexEval v w) = 0 := by rw [hzero, dotProduct_zero]
    have hrewrite : dotProduct (u x) (signComplexEval v w) =
        ∑ p ∈ σ, w p * (if p.2 then dotProduct (u x) (v p.1) else -dotProduct (u x) (v p.1)) := by
      dsimp only [dotProduct, signComplexEval]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ σ) (fun p _ hp => by
        simp [hsupp p hp])]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases hp2 : p.2
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rcases hx with hsub | hsub
    · have hterm : ∀ p ∈ σ, 0 < (if p.2 then dotProduct (u x) (v p.1)
          else -dotProduct (u x) (v p.1)) := fun p hp => by
        have hmem := (mem_rowSimplexPos A x p).mp (hsub hp)
        rcases hmem with ⟨hb, hpos⟩ | ⟨hb, hneg⟩
        · rw [hb]; simp [(huv x p.1).1 hpos]
        · rw [hb]; simp [(huv x p.1).2 hneg]
      have hgt : 0 < ∑ p ∈ σ, w p *
          (if p.2 then dotProduct (u x) (v p.1) else -dotProduct (u x) (v p.1)) := by
        obtain ⟨p₀, hp₀, hw₀⟩ : ∃ p₀ ∈ σ, 0 < w p₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ p ∈ σ, w p = 0 :=
            Finset.sum_eq_zero fun p hp => le_antisymm (hall p hp) (hnn p)
          linarith
        exact Finset.sum_pos' (fun p hp => mul_nonneg (hnn p) (le_of_lt (hterm p hp)))
          ⟨p₀, hp₀, mul_pos hw₀ (hterm p₀ hp₀)⟩
      linarith
    · have hterm : ∀ p ∈ σ, (if p.2 then dotProduct (u x) (v p.1)
          else -dotProduct (u x) (v p.1)) < 0 := fun p hp => by
        have hmem := (mem_rowSimplexNeg A x p).mp (hsub hp)
        rcases hmem with ⟨hb, hpos⟩ | ⟨hb, hneg⟩
        · rw [hb]; simp [(huv x p.1).1 hpos]
        · rw [hb]; simp [(huv x p.1).2 hneg]
      have hlt : ∑ p ∈ σ, w p *
          (if p.2 then dotProduct (u x) (v p.1) else -dotProduct (u x) (v p.1)) < 0 := by
        obtain ⟨p₀, hp₀, hw₀⟩ : ∃ p₀ ∈ σ, 0 < w p₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ p ∈ σ, w p = 0 :=
            Finset.sum_eq_zero fun p hp => le_antisymm (hall p hp) (hnn p)
          linarith
        have hnegsum : 0 < ∑ p ∈ σ, -(w p *
            (if p.2 then dotProduct (u x) (v p.1) else -dotProduct (u x) (v p.1))) :=
          Finset.sum_pos' (fun p hp => by
              have := mul_nonpos_of_nonneg_of_nonpos (hnn p) (le_of_lt (hterm p hp)); linarith)
            ⟨p₀, hp₀, by have := mul_neg_of_pos_of_neg hw₀ (hterm p₀ hp₀); linarith⟩
        rw [Finset.sum_neg_distrib] at hnegsum
        linarith
      linarith
  · rintro ⟨v, hv⟩
    have hrow : ∀ x : X, ∃ u_x : Fin d → ℝ,
        ∀ y : Y, (A x y = .pos → 0 < dotProduct u_x (v y)) ∧
          (A x y = .neg → dotProduct u_x (v y) < 0) := by
      intro x
      by_cases hne : (rowSimplexPos A x).Nonempty
      · let S : Set (SignedCol Y → ℝ) := { w | IsConvexWeightsOn (rowSimplexPos A x) w }
        have hSne : S.Nonempty := by
          obtain ⟨p₀, hp₀⟩ := hne
          refine ⟨fun q => if q = p₀ then 1 else 0,
            fun q => by dsimp only; split_ifs <;> norm_num,
            fun q hq => by simp [show q ≠ p₀ from fun h => hq (h ▸ hp₀)],
            by simp [hp₀]⟩
        obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_convexWeightsOn (rowSimplexPos A x)).exists_isMinOn
          hSne (continuous_signComplexEval_normSq v).continuousOn
        let u_x : Fin d → ℝ := signComplexEval v w₀
        have hu_ne : u_x ≠ 0 := hv (rowSimplexPos A x) ⟨x, Or.inl (Finset.Subset.refl _)⟩
          hne w₀ hw₀
        have hu_pos : 0 < dotProduct u_x u_x := by
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u_x i₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hu_ne (funext hall)
          exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u_x i))
            ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
        have hsep : ∀ p ∈ rowSimplexPos A x,
            0 < dotProduct u_x (fun i => if p.2 then v p.1 i else -v p.1 i) := by
          intro p hp
          let z : Fin d → ℝ := fun i => if p.2 then v p.1 i else -v p.1 i
          have hge : dotProduct u_x u_x ≤ dotProduct u_x z := by
            by_contra hlt
            push Not at hlt
            let δ : ℝ := dotProduct u_x u_x - dotProduct u_x z
            have hδ : 0 < δ := by linarith
            let M : ℝ := dotProduct (fun i => z i - u_x i) (fun i => z i - u_x i)
            have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_self_nonneg _
            let t : ℝ := min (1 / 2) (δ / (M + 1))
            have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
            have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
            let ep : SignedCol Y → ℝ := fun q => if q = p then 1 else 0
            let wt : SignedCol Y → ℝ := fun q => (1 - t) * w₀ q + t * ep q
            have hwt_mem : wt ∈ S := by
              refine ⟨fun q => add_nonneg (mul_nonneg (by linarith) (hw₀.1 q))
                  (mul_nonneg (le_of_lt ht_pos) (by dsimp only [ep]; split_ifs <;> norm_num)),
                fun q hq => by
                  have hne' : q ≠ p := fun h => hq (h ▸ hp)
                  simp [wt, ep, hw₀.2.1 q hq, hne'], ?_⟩
              simp only [wt, ep, Finset.sum_add_distrib, ← Finset.mul_sum, hw₀.2.2]
              have hep : ∑ q ∈ rowSimplexPos A x, (if q = p then (1 : ℝ) else 0) = 1 := by simp [hp]
              rw [hep]; ring
            have hmin_t : dotProduct u_x u_x ≤
                dotProduct (signComplexEval v wt) (signComplexEval v wt) := hmin hwt_mem
            have heval_wt : signComplexEval v wt = fun i => u_x i + t * (z i - u_x i) := by
              rw [show wt = fun q => (1 - t) * w₀ q + t * ep q from rfl,
                signComplexEval_linear_comb, signComplexEval_indicator]
              ext i; dsimp only [u_x, z]; ring
            have hexp : dotProduct (signComplexEval v wt) (signComplexEval v wt) -
                dotProduct u_x u_x = t * (-2 * δ + t * M) := by
              rw [heval_wt]
              dsimp only [dotProduct, δ, M]
              rw [← Finset.sum_sub_distrib]
              have hsub : ∑ i : Fin d, u_x i * u_x i - ∑ i : Fin d, u_x i * z i =
                  ∑ i : Fin d, (u_x i * u_x i - u_x i * z i) := (Finset.sum_sub_distrib _ _).symm
              rw [hsub]
              have hrhs : t * (-2 * ∑ i : Fin d, (u_x i * u_x i - u_x i * z i) +
                  t * ∑ i : Fin d, (z i - u_x i) * (z i - u_x i)) =
                  ∑ i : Fin d, t * (-2 * (u_x i * u_x i - u_x i * z i) +
                    t * ((z i - u_x i) * (z i - u_x i))) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hrhs]
              refine Finset.sum_congr rfl fun i _ => by ring
            have htM : t * M < δ := by
              have ht2 : t ≤ δ / (M + 1) := min_le_right _ _
              calc t * M ≤ (δ / (M + 1)) * M := mul_le_mul_of_nonneg_right ht2 hM
                _ = δ * (M / (M + 1)) := by ring
                _ < δ * 1 := by
                    apply mul_lt_mul_of_pos_left _ hδ
                    rw [div_lt_one (by linarith)]; linarith
                _ = δ := mul_one δ
            have hneg_diff : t * (-2 * δ + t * M) < 0 :=
              mul_neg_of_pos_of_neg ht_pos (by linarith)
            linarith
          exact lt_of_lt_of_le hu_pos hge
        refine ⟨u_x, fun y => ⟨fun hp => ?_, fun hn => ?_⟩⟩
        · have hmem : (y, true) ∈ rowSimplexPos A x := (mem_rowSimplexPos A x (y, true)).mpr
            (Or.inl ⟨rfl, hp⟩)
          simpa using hsep (y, true) hmem
        · have hmem : (y, false) ∈ rowSimplexPos A x := (mem_rowSimplexPos A x (y, false)).mpr
            (Or.inr ⟨rfl, hn⟩)
          have hpos := hsep (y, false) hmem
          simp only [Bool.false_eq_true, ↓reduceIte] at hpos
          have hneg : dotProduct u_x (fun i => -v y i) = -dotProduct u_x (v y) := by simp [dotProduct]
          rw [hneg] at hpos; linarith
      · refine ⟨0, fun y => ⟨fun hp => ?_, fun hn => ?_⟩⟩
        · exfalso; exact hne ⟨(y, true), (mem_rowSimplexPos A x (y, true)).mpr (Or.inl ⟨rfl, hp⟩)⟩
        · exfalso; exact hne ⟨(y, false), (mem_rowSimplexPos A x (y, false)).mpr (Or.inr ⟨rfl, hn⟩)⟩
    choose u hu using hrow
    exact ⟨u, v, hu⟩

/-! ## Section 4: Combinatorial Grid Ky Fan / Tucker's Lemma & Continuous Borsuk–Ulam Theorem -/

/-- Grid point in the `m`-dimensional integer cube `{-N, ..., N}^m`, encoded in `Fin (2 * N + 1)`
by shifting each coordinate by `+N`. -/
abbrev CubePt (m N : ℕ) := Fin m → Fin (2 * N + 1)

/-- Antipodal reflection on `CubePt m N`, corresponding to `x ↦ -x` on `{-N, ..., N}^m`. -/
def negPt {m N : ℕ} (x : CubePt m N) : CubePt m N :=
  fun i => ⟨2 * N - (x i).val, by have := (x i).isLt; omega⟩

/-- `negPt` is an involution. -/
theorem negPt_involutive {m N : ℕ} (x : CubePt m N) : negPt (negPt x) = x := by
  funext i
  ext
  have := (x i).isLt
  dsimp only [negPt]
  omega

/-- `negPt` is injective. -/
theorem negPt_injective {m N : ℕ} : Function.Injective (@negPt m N) :=
  Function.LeftInverse.injective negPt_involutive

/-- Boundary predicate for `CubePt m N`: at least one coordinate lies at `0` (`-N`) or `2 * N`
(`+N`). -/
def OnCubeBdry {m N : ℕ} (x : CubePt m N) : Prop :=
  ∃ i : Fin m, (x i).val = 0 ∨ (x i).val = 2 * N

/-- Coordinatewise partial order on `CubePt m N`. -/
def coordLe {m N : ℕ} (x y : CubePt m N) : Prop :=
  ∀ i : Fin m, (x i).val ≤ (y i).val

/-- Sum of shifted coordinates of a grid point `x : CubePt m N`. -/
def coordSum {m N : ℕ} (x : CubePt m N) : ℕ :=
  ∑ i : Fin m, (x i).val

/-- A `Finset (CubePt m N)` is a Kuhn `k`-simplex on the cube boundary `∂ [-N, N]^m` if it has
size `k + 1`, lies inside a single boundary facet, is totally ordered coordinatewise, and has
`L∞`-diameter at most `1`. -/
def IsKuhnSimplex {m N : ℕ} (k : ℕ) (σ : Finset (CubePt m N)) : Prop :=
  σ.card = k + 1 ∧
  (∃ c : Fin m, (∀ x ∈ σ, (x c).val = 0) ∨ (∀ x ∈ σ, (x c).val = 2 * N)) ∧
  (∀ x ∈ σ, ∀ y ∈ σ, coordLe x y ∨ coordLe y x) ∧
  (∀ x ∈ σ, ∀ y ∈ σ, ∀ i : Fin m, (x i).val ≤ (y i).val + 1)

/-- Two points `x, y : CubePt m N` form a Kuhn boundary edge if `{x, y}` lies in a boundary facet,
is coordinatewise comparable, and has `L∞`-distance at most `1`. -/
def IsKuhnEdge {m N : ℕ} (x y : CubePt m N) : Prop :=
  (∃ c : Fin m, ((x c).val = 0 ∧ (y c).val = 0) ∨ ((x c).val = 2 * N ∧ (y c).val = 2 * N)) ∧
  (coordLe x y ∨ coordLe y x) ∧
  (∀ i : Fin m, (x i).val ≤ (y i).val + 1 ∧ (y i).val ≤ (x i).val + 1)

/-- Nonzero labels with pairwise distinct absolute values on a finite set `σ`. -/
def LabelAbsInjective {α : Type} (lam : α → ℤ) (σ : Finset α) : Prop :=
  (∀ x ∈ σ, lam x ≠ 0) ∧ ∀ x ∈ σ, ∀ y ∈ σ, (lam x).natAbs = (lam y).natAbs → x = y

/-- Rank of `x` in `σ` when sorted by strictly increasing `|lam ·|`. -/
def absRank {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α) (x : α) : ℕ :=
  (σ.filter fun y => (lam y).natAbs < (lam x).natAbs).card

/-- Positive alternating labeling (`+, -, +, ...`) on `σ` sorted by strictly increasing `|lam|`. -/
def IsPosAlt {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α) : Prop :=
  LabelAbsInjective lam σ ∧
    ∀ x ∈ σ, if absRank lam σ x % 2 = 0 then 0 < lam x else lam x < 0

/-- Negative alternating labeling (`-, +, -, ...`) on `σ` sorted by strictly increasing `|lam|`. -/
def IsNegAlt {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α) : Prop :=
  LabelAbsInjective lam σ ∧
    ∀ x ∈ σ, if absRank lam σ x % 2 = 0 then lam x < 0 else 0 < lam x

private def isFinPosAlt {m : ℕ} (s : Fin m → Bool) : Prop :=
  ∀ i : Fin m, s i = decide (i.val % 2 = 0)

private def isFinNegAlt {m : ℕ} (s : Fin m → Bool) : Prop :=
  ∀ i : Fin m, s i = decide (i.val % 2 = 1)

open Classical in
private theorem card_succAbove_posAlt_mod_two {k : ℕ} (s : Fin (k + 1) → Bool) :
    (Finset.univ.filter fun j : Fin (k + 1) =>
        isFinPosAlt (fun i : Fin k => s (j.succAbove i))).card % 2 =
      if isFinPosAlt s ∨ isFinNegAlt s then 1 else 0 := by
  let G : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun j : Fin (k + 1) => isFinPosAlt (fun i : Fin k => s (j.succAbove i))
  have hmem : ∀ j : Fin (k + 1), j ∈ G ↔
      (∀ i : Fin (k + 1), i.val < j.val → s i = decide (i.val % 2 = 0)) ∧
      (∀ i : Fin (k + 1), j.val < i.val → s i = decide ((i.val - 1) % 2 = 0)) := by
    intro j; dsimp only [G]; rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isFinPosAlt]; constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hcast : j.succAbove ⟨i.val, by have := j.isLt; omega⟩ = i := by
          ext; simp [Fin.succAbove, Fin.lt_def, hi]
        have := h ⟨i.val, by have := j.isLt; omega⟩
        rwa [hcast] at this
      · have hcast : j.succAbove ⟨i.val - 1, by have := i.isLt; omega⟩ = i := by
          ext
          have hi' := i.isLt
          have hnotlt : ¬ (⟨i.val - 1, by omega⟩ : Fin k).castSucc < j := by rw [Fin.lt_def]; simp; omega
          change (Fin.succAbove j ⟨i.val - 1, by omega⟩).val = i.val
          rw [Fin.succAbove_of_le_castSucc j _ (not_lt.mp hnotlt)]
          simp; omega
        have := h ⟨i.val - 1, by have := i.isLt; omega⟩
        rwa [hcast] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hlt : i.val < j.val
      · have heq : j.succAbove i = ⟨i.val, by have := i.isLt; omega⟩ := by
          ext; simp [Fin.succAbove, Fin.lt_def, hlt]
        rw [heq]; exact h1 ⟨i.val, by have := i.isLt; omega⟩ hlt
      · have heq : j.succAbove i = ⟨i.val + 1, by have := i.isLt; omega⟩ := by
          ext
          have hnotlt : ¬ i.castSucc < j := by rw [Fin.lt_def]; simp; omega
          simp [Fin.succAbove, hnotlt]
        rw [heq]
        have := h2 ⟨i.val + 1, by have := i.isLt; omega⟩ (by show j.val < i.val + 1; omega)
        simpa using this
  by_cases hpos : isFinPosAlt s
  · have hG : G = {Fin.last k} := by
      ext j; rw [hmem, Finset.mem_singleton]; constructor
      · rintro ⟨_, h2⟩
        by_contra hne
        have hlt : j.val < k := by
          have := j.isLt
          have : j.val ≠ k := fun h => hne (Fin.ext h)
          omega
        have hsucc := h2 ⟨j.val + 1, by omega⟩ (by show j.val < j.val + 1; omega)
        have horig := hpos ⟨j.val + 1, by omega⟩
        rw [horig] at hsucc
        have : (j.val + 1) % 2 = 0 ↔ j.val % 2 = 0 := by simpa using congrArg (· = true) hsucc
        omega
      · rintro rfl; exact ⟨fun i _ => hpos i, fun i hi => by have := i.isLt; simp [Fin.last] at hi; omega⟩
    have hcond : isFinPosAlt s ∨ isFinNegAlt s := Or.inl hpos
    change G.card % 2 = if isFinPosAlt s ∨ isFinNegAlt s then 1 else 0; simp [hG, hcond]
  · by_cases hneg : isFinNegAlt s
    · have hG : G = {0} := by
        ext j; rw [hmem, Finset.mem_singleton]; constructor
        · rintro ⟨h1, _⟩
          by_contra hne
          have hgt : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have h0 := h1 0 hgt
          have horig := hneg 0
          rw [horig] at h0; simp at h0
        · rintro rfl
          refine ⟨fun i hi => by simp at hi, fun i hi => ?_⟩
          have horig := hneg i
          rw [horig]
          have : (i.val % 2 = 1) ↔ ((i.val - 1) % 2 = 0) := by simp at hi; omega
          simp [this]
      have hcond : isFinPosAlt s ∨ isFinNegAlt s := Or.inr hneg
      change G.card % 2 = if isFinPosAlt s ∨ isFinNegAlt s then 1 else 0; simp [hG, hcond]
    · have hcond : ¬(isFinPosAlt s ∨ isFinNegAlt s) := by tauto
      simp only [hcond, ↓reduceIte]
      by_cases hne : G.Nonempty
      · obtain ⟨j, hj⟩ := hne
        obtain ⟨h1, h2⟩ := (hmem j).mp hj
        by_cases hj0 : s j = decide (j.val % 2 = 0)
        · have hjlt : j.val < k := by
            by_contra hge
            have hjk : j.val = k := by have := j.isLt; omega
            apply hpos; intro i
            by_cases hi : i.val < j.val
            · exact h1 i hi
            · have : i = j := Fin.ext (by have := i.isLt; omega); rwa [this]
          let j' : Fin (k + 1) := ⟨j.val + 1, by omega⟩
          have hG : G = {j, j'} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
            · intro hx
              obtain ⟨hx1, hx2⟩ := (hmem x).mp hx
              by_contra hneither
              push Not at hneither
              rcases hneither with ⟨hnej, hnej'⟩
              have hxv1 : x.val ≠ j.val := fun h => hnej (Fin.ext h)
              have hxv2 : x.val ≠ j.val + 1 := fun h => hnej' (Fin.ext h)
              by_cases hlt : x.val < j.val
              · have ha := hx2 j hlt
                rw [hj0] at ha
                have : (j.val % 2 = 0) ↔ ((j.val - 1) % 2 = 0) := by simpa using congrArg (· = true) ha
                omega
              · have hgt : j.val + 1 < x.val := by omega
                have ha := hx1 j' hgt
                have hb := h2 j' (by dsimp [j']; omega)
                rw [hb] at ha
                have : (j.val % 2 = 0) ↔ ((j.val + 1) % 2 = 0) := by simpa [j'] using congrArg (· = true) ha
                omega
            · rintro (rfl | rfl)
              · exact hj
              · rw [hmem]
                refine ⟨fun i hi => ?_, fun i hi => h2 i (by dsimp [j'] at hi; omega)⟩
                by_cases hij : i.val < j.val
                · exact h1 i hij
                · have : i = j := Fin.ext (by dsimp [j'] at hi; omega); rwa [this]
          have hjj' : j ≠ j' := fun h => by
            have := congrArg Fin.val h; dsimp [j'] at this; omega
          rw [show (Finset.univ.filter fun j : Fin (k + 1) =>
              isFinPosAlt (fun i : Fin k => s (j.succAbove i))) = G from rfl, hG,
            Finset.card_pair hjj']
        · have hjpos : 0 < j.val := by
            by_contra h0
            have hjz : j.val = 0 := by omega
            apply hneg; intro i
            by_cases hi : i.val = 0
            · have : i = j := Fin.ext (by omega)
              rw [this]
              cases hsj : s j <;> simp_all
            · have h2i := h2 i (by omega)
              rw [h2i]
              have : ((i.val - 1) % 2 = 0) ↔ (i.val % 2 = 1) := by omega
              simp [this]
          let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
          have hjneg : s j = decide ((j.val - 1) % 2 = 0) := by
            cases hsj : s j
            · rw [hsj] at hj0
              have hne : j.val % 2 = 0 := by by_contra h; exact hj0 (by simp [h])
              have hodd : ¬ ((j.val - 1) % 2 = 0) := by omega
              simp [hodd]
            · rw [hsj] at hj0
              have hne : ¬ (j.val % 2 = 0) := fun h => hj0 (by simp [h])
              have heven : (j.val - 1) % 2 = 0 := by omega
              simp [heven]
          have hG : G = {j', j} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
            · intro hx
              obtain ⟨hx1, hx2⟩ := (hmem x).mp hx
              by_contra hneither
              push Not at hneither
              rcases hneither with ⟨hnej', hnej⟩
              have hxv1 : x.val ≠ j.val - 1 := fun h => hnej' (Fin.ext h)
              have hxv2 : x.val ≠ j.val := fun h => hnej (Fin.ext h)
              by_cases hlt : x.val < j.val - 1
              · have ha := hx2 j' hlt
                have hb := h1 j' (by dsimp [j']; omega)
                rw [hb] at ha
                have : ((j.val - 1) % 2 = 0) ↔ ((j.val - 1 - 1) % 2 = 0) := by
                  simpa [j'] using congrArg (· = true) ha
                omega
              · have hgt : j.val < x.val := by omega
                have ha := hx1 j hgt
                rw [hjneg] at ha
                have : ((j.val - 1) % 2 = 0) ↔ (j.val % 2 = 0) := by simpa using congrArg (· = true) ha
                omega
            · rintro (rfl | rfl)
              · rw [hmem]
                refine ⟨fun i hi => h1 i (by dsimp [j'] at hi; omega), fun i hi => ?_⟩
                by_cases hij : j.val < i.val
                · exact h2 i hij
                · have : i = j := Fin.ext (by dsimp [j'] at hi; omega); rwa [this]
              · exact hj
          have hjj' : j' ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [j'] at this; omega
          rw [show (Finset.univ.filter fun j : Fin (k + 1) =>
              isFinPosAlt (fun i : Fin k => s (j.succAbove i))) = G from rfl, hG,
            Finset.card_pair hjj']
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [G, hne]

private theorem absRank_lt_card {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α)
    {x : α} (hx : x ∈ σ) : absRank lam σ x < σ.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨x, hx, by simp⟩

private theorem absRank_injOn {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α)
    (hinj : LabelAbsInjective lam σ) :
    Set.InjOn (absRank lam σ) (σ : Set α) := by
  intro x hx y hy hEq
  by_contra hne
  have hne_abs : (lam x).natAbs ≠ (lam y).natAbs := fun h => hne (hinj.2 x hx y hy h)
  rcases lt_or_gt_of_ne hne_abs with hlt | hgt
  · have hlt_card : absRank lam σ x < absRank lam σ y := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, by simp⟩
      · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
    omega
  · have hlt_card : absRank lam σ y < absRank lam σ x := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩, by simp⟩
      · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
    omega

private theorem absRank_erase {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α)
    (hinj : LabelAbsInjective lam σ) {x y : α} (hx : x ∈ σ) (hy : y ∈ σ) (hxy : y ≠ x) :
    absRank lam (σ.erase x) y =
      if absRank lam σ y < absRank lam σ x then absRank lam σ y else absRank lam σ y - 1 := by
  have hne_abs : (lam y).natAbs ≠ (lam x).natAbs := fun h => hxy (hinj.2 y hy x hx h)
  have hflt : (σ.erase x).filter (fun z => (lam z).natAbs < (lam y).natAbs) =
      (σ.filter (fun z => (lam z).natAbs < (lam y).natAbs)).erase x := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [absRank, hflt]
  have hiff : absRank lam σ y < absRank lam σ x ↔ (lam y).natAbs < (lam x).natAbs := by
    constructor
    · intro hlt
      by_contra hge
      have hgt : (lam x).natAbs < (lam y).natAbs := by omega
      have hle : absRank lam σ x ≤ absRank lam σ y := by
        refine Finset.card_le_card fun z hz => ?_
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
      omega
    · intro hlt
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩, by simp⟩
      · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
  split_ifs with hlt
  · have hlt' : (lam y).natAbs < (lam x).natAbs := hiff.mp hlt
    have hnot : x ∉ σ.filter (fun z => (lam z).natAbs < (lam y).natAbs) := by simp [not_lt.mpr (le_of_lt hlt')]
    rw [Finset.erase_eq_of_notMem hnot]; rfl
  · have hgt' : (lam x).natAbs < (lam y).natAbs := by
      have := mt hiff.mpr hlt; omega
    have hmem : x ∈ σ.filter (fun z => (lam z).natAbs < (lam y).natAbs) := Finset.mem_filter.mpr ⟨hx, hgt'⟩
    rw [Finset.card_erase_of_mem hmem]; rfl

open Classical in
private theorem card_posAlt_erased_mod_two {α : Type} [DecidableEq α] (lam : α → ℤ)
    (σ : Finset α) (hne : σ.Nonempty) (hnz : ∀ x ∈ σ, lam x ≠ 0)
    (hnocomp : ∀ x ∈ σ, ∀ y ∈ σ, lam x + lam y ≠ 0) :
    (σ.filter fun x => IsPosAlt lam (σ.erase x)).card % 2 =
      if IsPosAlt lam σ ∨ IsNegAlt lam σ then 1 else 0 := by
  by_cases hinj : LabelAbsInjective lam σ
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, σ.card = k + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
    let rFn : { x // x ∈ σ } → Fin (k + 1) := fun x => ⟨absRank lam σ x.1, hk ▸ absRank_lt_card lam σ x.2⟩
    have hr_inj : Function.Injective rFn := by
      intro x y h; apply Subtype.ext; exact absRank_injOn lam σ hinj x.2 y.2 (congrArg Fin.val h)
    have hr_bij : Function.Bijective rFn :=
      (Fintype.bijective_iff_injective_and_card rFn).mpr ⟨hr_inj, by simp [hk]⟩
    let e : { x // x ∈ σ } ≃ Fin (k + 1) := Equiv.ofBijective rFn hr_bij
    let s : Fin (k + 1) → Bool := fun i => decide (0 < lam (e.symm i).1)
    have hs_pos : IsPosAlt lam σ ↔ isFinPosAlt s := by
      constructor
      · intro h i
        have hi := h.2 (e.symm i).1 (e.symm i).2
        have hr : absRank lam σ (e.symm i).1 = i.val := by
          have := e.apply_symm_apply i
          exact congrArg Fin.val this
        rw [hr] at hi; dsimp only [s]
        split_ifs at hi with hpar
        · simp [hpar, hi]
        · have hnot : ¬ (0 < lam (e.symm i).1) := by linarith
          simp [hpar, hnot]
      · intro h
        refine ⟨hinj, fun x hx => ?_⟩
        let i : Fin (k + 1) := e ⟨x, hx⟩
        have hsym : (e.symm i).1 = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
        have hi := h i
        dsimp only [s] at hi; rw [hsym] at hi
        have hr : absRank lam σ x = i.val := rfl
        rw [hr]
        split_ifs with hpar
        · simp [hpar] at hi; exact hi
        · simp [hpar] at hi
          have hnx : lam x ≠ 0 := hnz x hx
          omega
    have hs_neg : IsNegAlt lam σ ↔ isFinNegAlt s := by
      constructor
      · intro h i
        have hi := h.2 (e.symm i).1 (e.symm i).2
        have hr : absRank lam σ (e.symm i).1 = i.val := by
          have := e.apply_symm_apply i
          exact congrArg Fin.val this
        rw [hr] at hi; dsimp only [s]
        split_ifs at hi with hpar
        · have hnot : ¬ (0 < lam (e.symm i).1) := by linarith
          have hpar1 : ¬ (i.val % 2 = 1) := by omega
          simp [hnot, hpar1]
        · have hpar1 : i.val % 2 = 1 := by omega
          simp [hi, hpar1]
      · intro h
        refine ⟨hinj, fun x hx => ?_⟩
        let i : Fin (k + 1) := e ⟨x, hx⟩
        have hsym : (e.symm i).1 = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
        have hi := h i
        dsimp only [s] at hi; rw [hsym] at hi
        have hr : absRank lam σ x = i.val := rfl
        rw [hr]
        split_ifs with hpar
        · have hpar1 : ¬ (i.val % 2 = 1) := by omega
          simp [hpar1] at hi
          have hnx : lam x ≠ 0 := hnz x hx
          omega
        · have hpar1 : i.val % 2 = 1 := by omega
          simp [hpar1] at hi; exact hi
    have herase_iff : ∀ (x : { a // a ∈ σ }),
        IsPosAlt lam (σ.erase x.1) ↔
          isFinPosAlt (fun i : Fin k => s ((e x).succAbove i)) := by
      intro x
      have hinj_er : LabelAbsInjective lam (σ.erase x.1) :=
        ⟨fun y hy => hinj.1 y (Finset.mem_of_mem_erase hy),
         fun y hy z hz => hinj.2 y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)⟩
      constructor
      · intro h i
        let j : Fin (k + 1) := (e x).succAbove i
        let y : { a // a ∈ σ } := e.symm j
        have hyx : y.1 ≠ x.1 := by
          intro heq
          have hjx : j = e x := by
            have : y = x := Subtype.ext heq
            calc j = e y := (e.apply_symm_apply j).symm
              _ = e x := congrArg e this
          exact Fin.succAbove_ne (e x) i hjx
        have hy_er : y.1 ∈ σ.erase x.1 := Finset.mem_erase.mpr ⟨hyx, y.2⟩
        have hrank_y : absRank lam σ y.1 = j.val := congrArg Fin.val (e.apply_symm_apply j)
        have hrank_er : absRank lam (σ.erase x.1) y.1 = i.val := by
          rw [absRank_erase lam σ hinj x.2 y.2 hyx, hrank_y]
          change (if j.val < (e x).val then j.val else j.val - 1) = i.val; dsimp only [j, Fin.succAbove]
          by_cases h1 : i.castSucc < e x
          · simp only [h1, ↓reduceIte, Fin.val_castSucc]
            have hlt : i.val < (e x).val := h1
            simp [hlt]
          · simp only [h1, ↓reduceIte, Fin.val_succ]
            have hge : (e x).val ≤ i.val := not_lt.mp h1
            have hnot : ¬ (i.val + 1 < (e x).val) := by omega
            simp [hnot]
        have hsign := h.2 y.1 hy_er
        rw [hrank_er] at hsign; change decide (0 < lam y.1) = decide (i.val % 2 = 0)
        split_ifs at hsign with hpar
        · simp [hpar, hsign]
        · have hnot : ¬ (0 < lam y.1) := by linarith
          simp [hpar, hnot]
      · intro h
        refine ⟨hinj_er, fun y hy => ?_⟩
        have hyx : y ≠ x.1 := (Finset.mem_erase.mp hy).1
        have hyσ : y ∈ σ := (Finset.mem_erase.mp hy).2
        let j : Fin (k + 1) := e ⟨y, hyσ⟩
        have hjne : j ≠ e x := fun heq => hyx (congrArg Subtype.val (e.injective heq))
        obtain ⟨i, hi⟩ : ∃ i : Fin k, (e x).succAbove i = j := Fin.exists_succAbove_eq hjne
        have hrank_er : absRank lam (σ.erase x.1) y = i.val := by
          rw [absRank_erase lam σ hinj x.2 hyσ hyx]
          have hry : absRank lam σ y = j.val := rfl
          rw [hry, ← hi]
          change (if ((e x).succAbove i).val < (e x).val then ((e x).succAbove i).val
            else ((e x).succAbove i).val - 1) = i.val
          dsimp only [Fin.succAbove]
          by_cases h1 : i.castSucc < e x
          · simp only [h1, ↓reduceIte, Fin.val_castSucc]
            have hlt : i.val < (e x).val := h1
            simp [hlt]
          · simp only [h1, ↓reduceIte, Fin.val_succ]
            have hge : (e x).val ≤ i.val := not_lt.mp h1
            have hnot : ¬ (i.val + 1 < (e x).val) := by omega
            simp [hnot]
        have hsi := h i
        dsimp only [s] at hsi; rw [hi] at hsi
        have hsym : (e.symm j).1 = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hyσ⟩)
        rw [hsym] at hsi; rw [hrank_er]
        split_ifs with hpar
        · simp [hpar] at hsi; exact hsi
        · simp [hpar] at hsi
          have hny : lam y ≠ 0 := hnz y hyσ
          omega
    have hcard_eq : (σ.filter fun x => IsPosAlt lam (σ.erase x)).card =
        (Finset.univ.filter fun j : Fin (k + 1) =>
          isFinPosAlt (fun i : Fin k => s (j.succAbove i))).card := by
      refine Finset.card_bij (fun x hx => e ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, (herase_iff ⟨x, hx.1⟩).mp hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq; exact congrArg Subtype.val (e.injective heq)
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨(e.symm j).1, Finset.mem_filter.mpr ⟨(e.symm j).2, ?_⟩, ?_⟩
        · rw [herase_iff (e.symm j), e.apply_symm_apply]; exact hj.2
        · simp [e.apply_symm_apply]
    rw [hcard_eq, card_succAbove_posAlt_mod_two s, hs_pos, hs_neg]
  · have hnot_alt : ¬(IsPosAlt lam σ ∨ IsNegAlt lam σ) := by
      rintro (h | h) <;> exact hinj h.1
    simp only [hnot_alt, ↓reduceIte]
    obtain ⟨a, ha, b, hb, hab, habs⟩ :
        ∃ a ∈ σ, ∃ b ∈ σ, a ≠ b ∧ (lam a).natAbs = (lam b).natAbs := by
      by_contra hall
      push Not at hall
      exact hinj ⟨hnz, fun x hx y hy h => by
        by_contra hne; exact hall x hx y hy hne h⟩
    have hlam_eq : lam a = lam b := by
      have hnc := hnocomp a ha b hb
      omega
    have hsub : (σ.filter fun x => IsPosAlt lam (σ.erase x)) ⊆ {a, b} := by
      intro x hx; rw [Finset.mem_filter] at hx
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha' : a ∈ σ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hnot.1, ha⟩
      have hb' : b ∈ σ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hnot.2, hb⟩
      exact hab (hx.2.1.2 a ha' b hb' habs)
    have hiff_ab : IsPosAlt lam (σ.erase a) ↔ IsPosAlt lam (σ.erase b) := by
      let sw : α → α := fun z => if z = a then b else if z = b then a else z
      have hsw_lam : ∀ z, lam (sw z) = lam z := fun z => by
        dsimp only [sw]; split_ifs with h1 h2
        · rw [h1, hlam_eq]
        · rw [h2, ← hlam_eq]
        · rfl
      have hsw_inv : ∀ z, sw (sw z) = z := fun z => by
        dsimp only [sw]
        by_cases h1 : z = a
        · subst h1; simp [hab.symm]
        · by_cases h2 : z = b
          · subst h2; simp
          · simp [h1, h2]
      have hsw_img : ∀ {S T : Finset α}, S.image sw = T → (IsPosAlt lam S → IsPosAlt lam T) := by
        intro S T himg hS
        have hsw_inj : Function.Injective sw := Function.LeftInverse.injective hsw_inv
        have hrank_sw : ∀ z ∈ S, absRank lam T (sw z) = absRank lam S z := fun z _ => by
          rw [← himg, absRank, absRank]
          refine Finset.card_bij (fun w _ => sw w) ?_ ?_ ?_
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            rcases Finset.mem_image.mp hw.1 with ⟨u, hu, rfl⟩
            rw [hsw_inv u]; rw [hsw_lam u, hsw_lam z] at hw; exact ⟨hu, hw.2⟩
          · intro w₁ _ w₂ _ heq; exact hsw_inj heq
          · intro u hu
            rw [Finset.mem_filter] at hu
            refine ⟨sw u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sw hu.1, ?_⟩, hsw_inv u⟩
            simpa [hsw_lam] using hu.2
        refine ⟨⟨fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩, fun y hy => ?_⟩
        · rw [← himg] at hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          rw [hsw_lam]; exact hS.1.1 z hz
        · rw [← himg] at hy₁ hy₂
          rcases Finset.mem_image.mp hy₁ with ⟨z₁, hz₁, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨z₂, hz₂, rfl⟩
          rw [hsw_lam, hsw_lam] at heq; rw [hS.1.2 z₁ hz₁ z₂ hz₂ heq]
        · rw [← himg] at hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          rw [hrank_sw z hz, hsw_lam]; exact hS.2 z hz
      have himg1 : (σ.erase a).image sw = σ.erase b := by
        ext z; simp only [Finset.mem_image, Finset.mem_erase]; constructor
        · rintro ⟨u, ⟨hua, huσ⟩, rfl⟩
          dsimp only [sw]
          by_cases hub : u = b
          · subst hub; simp only [hua, ↓reduceIte]; exact ⟨hab, ha⟩
          · simp only [hua, hub, ↓reduceIte]; exact ⟨hub, huσ⟩
        · rintro ⟨hzb, hzσ⟩
          refine ⟨sw z, ⟨?_, ?_⟩, hsw_inv z⟩
          · dsimp only [sw]; by_cases hza : z = a
            · subst hza; simp [hab.symm]
            · simp [hza, hzb]
          · dsimp only [sw]; by_cases hza : z = a
            · subst hza; simp [hb]
            · simp [hza, hzb, hzσ]
      have himg2 : (σ.erase b).image sw = σ.erase a := by
        ext z; simp only [Finset.mem_image, Finset.mem_erase]; constructor
        · rintro ⟨u, ⟨hub, huσ⟩, rfl⟩
          dsimp only [sw]
          by_cases hua : u = a
          · subst hua; simp only [↓reduceIte]; exact ⟨hab.symm, hb⟩
          · simp only [hua, hub, ↓reduceIte]; exact ⟨hua, huσ⟩
        · rintro ⟨hza, hzσ⟩
          refine ⟨sw z, ⟨?_, ?_⟩, hsw_inv z⟩
          · dsimp only [sw]; by_cases hzb : z = b
            · subst hzb; simp [hab, hza]
            · simp [hza, hzb]
          · dsimp only [sw]; by_cases hzb : z = b
            · subst hzb; simp [hza, ha]
            · simp [hza, hzb, hzσ]
      exact ⟨hsw_img himg1, hsw_img himg2⟩
    by_cases hpa : IsPosAlt lam (σ.erase a)
    · have hEq : (σ.filter fun x => IsPosAlt lam (σ.erase x)) = {a, b} := by
        apply Finset.Subset.antisymm hsub; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha, hpa⟩
        · exact Finset.mem_filter.mpr ⟨hb, hiff_ab.mp hpa⟩
      rw [hEq, Finset.card_pair hab]
    · have hEq : (σ.filter fun x => IsPosAlt lam (σ.erase x)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hmem := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; rw [Finset.mem_filter] at hx
        rcases hmem with rfl | rfl
        · exact hpa hx.2
        · exact hpa (hiff_ab.mpr hx.2)
      rw [hEq]; simp

private theorem coordLe_antisymm {m N : ℕ} {x y : CubePt m N}
    (h1 : coordLe x y) (h2 : coordLe y x) : x = y := by
  funext i; ext; exact le_antisymm (h1 i) (h2 i)

private theorem coordLe_trans {m N : ℕ} {x y z : CubePt m N}
    (h1 : coordLe x y) (h2 : coordLe y z) : coordLe x z :=
  fun i => le_trans (h1 i) (h2 i)

private theorem coordSum_lt_of_coordLe_ne {m N : ℕ} {x y : CubePt m N}
    (hle : coordLe x y) (hne : x ≠ y) : coordSum x < coordSum y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x i₀ ≠ y i₀ := by by_contra hall; push Not at hall; exact hne (funext hall)
  have hlt : (x i₀).val < (y i₀).val := lt_of_le_of_ne (hle i₀) (fun h => hi₀ (Fin.ext h))
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hlt⟩

private theorem coordSum_injOn_kuhn {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex k σ) : Set.InjOn coordSum (σ : Set (CubePt m N)) := by
  intro x hx y hy hEq
  by_contra hne
  rcases hσ.2.2.1 x hx y hy with hle | hle
  · have := coordSum_lt_of_coordLe_ne hle hne; omega
  · have := coordSum_lt_of_coordLe_ne hle (Ne.symm hne); omega

private theorem kuhn_exists_min_max {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex k σ) :
    ∃ xMin ∈ σ, ∃ xMax ∈ σ,
      (∀ x ∈ σ, coordLe xMin x) ∧ (∀ x ∈ σ, coordLe x xMax) := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by rw [hσ.1]; omega)
  obtain ⟨xMin, hxMin, hmin⟩ := Finset.exists_min_image σ coordSum hne
  obtain ⟨xMax, hxMax, hmax⟩ := Finset.exists_max_image σ coordSum hne
  refine ⟨xMin, hxMin, xMax, hxMax, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hσ.2.2.1 xMin hxMin x hx with h | h
    · exact h
    · by_cases heq : x = xMin
      · subst heq; intro i; exact le_refl _
      · exfalso; have := coordSum_lt_of_coordLe_ne h heq; have := hmin x hx; omega
  · rcases hσ.2.2.1 x hx xMax hxMax with h | h
    · exact h
    · by_cases heq : xMax = x
      · subst heq; intro i; exact le_refl _
      · exfalso; have := coordSum_lt_of_coordLe_ne h heq; have := hmax x hx; omega

private theorem coordSum_sub_eq_card_diff {m N : ℕ} {x y : CubePt m N}
    (hle : coordLe x y) (hstep : ∀ i : Fin m, (y i).val ≤ (x i).val + 1) :
    coordSum y = coordSum x + (Finset.univ.filter fun i : Fin m => x i ≠ y i).card := by
  dsimp only [coordSum]
  have hpt : ∀ i : Fin m, (y i).val = (x i).val + (if x i ≠ y i then 1 else 0) := fun i => by
    have h1 := hle i; have h2 := hstep i
    by_cases h : x i = y i
    · simp [h]
    · have hne : (x i).val ≠ (y i).val := fun hv => h (Fin.ext hv); simp [h]; omega
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

private theorem kuhn_coordSum_range_ge {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex k σ) {xMin xMax : CubePt m N}
    (hmin : ∀ x ∈ σ, coordLe xMin x) (hmax : ∀ x ∈ σ, coordLe x xMax) :
    coordSum xMin + k ≤ coordSum xMax := by
  have himg_sub : σ.image coordSum ⊆ Finset.Icc (coordSum xMin) (coordSum xMax) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc]; exact ⟨Finset.sum_le_sum fun i _ => hmin x hx i, Finset.sum_le_sum fun i _ => hmax x hx i⟩
  have hcard1 : (σ.image coordSum).card = k + 1 := by rw [Finset.card_image_of_injOn (coordSum_injOn_kuhn hσ), hσ.1]
  have hcard2 := Finset.card_le_card himg_sub
  rw [hcard1, Nat.card_Icc] at hcard2; omega

private theorem isKuhnSimplex_image_negPt {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex k σ) : IsKuhnSimplex k (σ.image negPt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective σ negPt_injective, hσ.1]
  · obtain ⟨c, hc0 | hc2⟩ := hσ.2.1
    · refine ⟨c, Or.inr fun y hy => ?_⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp [negPt, hc0 x hx]
    · refine ⟨c, Or.inl fun y hy => ?_⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp [negPt, hc2 x hx]
  · intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    rcases hσ.2.2.1 x₁ hx₁ x₂ hx₂ with h | h
    · exact Or.inr fun i => by dsimp [negPt]; have := h i; have := (x₁ i).isLt; have := (x₂ i).isLt; omega
    · exact Or.inl fun i => by dsimp [negPt]; have := h i; have := (x₁ i).isLt; have := (x₂ i).isLt; omega
  · intro y₁ hy₁ y₂ hy₂ i
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    dsimp [negPt]
    have := hσ.2.2.2 x₂ hx₂ x₁ hx₁ i
    have := (x₁ i).isLt; have := (x₂ i).isLt
    omega

private theorem isKuhnSimplex_erase {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex (k + 1) σ) {x : CubePt m N} (hx : x ∈ σ) :
    IsKuhnSimplex k (σ.erase x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hx, hσ.1]; omega
  · obtain ⟨c, hc | hc⟩ := hσ.2.1
    · exact ⟨c, Or.inl fun y hy => hc y (Finset.mem_of_mem_erase hy)⟩
    · exact ⟨c, Or.inr fun y hy => hc y (Finset.mem_of_mem_erase hy)⟩
  · exact fun y₁ hy₁ y₂ hy₂ => hσ.2.2.1 y₁ (Finset.mem_of_mem_erase hy₁) y₂ (Finset.mem_of_mem_erase hy₂)
  · exact fun y₁ hy₁ y₂ hy₂ => hσ.2.2.2 y₁ (Finset.mem_of_mem_erase hy₁) y₂ (Finset.mem_of_mem_erase hy₂)

private def InUpperHemi {d N : ℕ} (σ : Finset (CubePt (d + 2) N)) : Prop :=
  ∀ x ∈ σ, N ≤ (x (Fin.last (d + 1))).val

private def InLowerHemi {d N : ℕ} (σ : Finset (CubePt (d + 2) N)) : Prop :=
  ∀ x ∈ σ, (x (Fin.last (d + 1))).val ≤ N

private def OnEquatorFace {d N : ℕ} (σ : Finset (CubePt (d + 2) N)) : Prop :=
  ∀ x ∈ σ, (x (Fin.last (d + 1))).val = N

private theorem upper_lower_partition {d N : ℕ} (hN : 1 ≤ N)
    {σ : Finset (CubePt (d + 2) N)} (hσ : IsKuhnSimplex (d + 1) σ) :
    (InUpperHemi σ ∨ InLowerHemi σ) ∧ ¬(InUpperHemi σ ∧ InLowerHemi σ) := by
  constructor
  · by_contra hneither
    push Not at hneither
    obtain ⟨x, hx, hxl⟩ : ∃ x ∈ σ, (x (Fin.last (d + 1))).val < N := by
      by_contra hall; push Not at hall; exact hneither.1 hall
    obtain ⟨y, hy, hyu⟩ : ∃ y ∈ σ, N < (y (Fin.last (d + 1))).val := by
      by_contra hall; push Not at hall; exact hneither.2 hall
    have hstep := hσ.2.2.2 y hy x hx (Fin.last (d + 1))
    omega
  · rintro ⟨hu, hl⟩
    have heq : ∀ x ∈ σ, (x (Fin.last (d + 1))).val = N :=
      fun x hx => le_antisymm (hl x hx) (hu x hx)
    obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax⟩ := kuhn_exists_min_max hσ
    obtain ⟨c, hc⟩ := hσ.2.1
    have hc_ne : c ≠ Fin.last (d + 1) := by
      intro heqc; subst heqc
      have := heq xMin hxMin
      rcases hc with h0 | h2
      · have := h0 xMin hxMin; omega
      · have := h2 xMin hxMin; omega
    have hdiff_sub : (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i) ⊆
        (Finset.univ.erase c).erase (Fin.last (d + 1)) := by
      intro i hi; rw [Finset.mem_filter] at hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro heqi; subst heqi; exact hi.2 (Fin.ext (by rw [heq xMin hxMin, heq xMax hxMax]))
      · intro heqi; subst heqi
        rcases hc with h0 | h2
        · exact hi.2 (Fin.ext (by rw [h0 xMin hxMin, h0 xMax hxMax]))
        · exact hi.2 (Fin.ext (by rw [h2 xMin hxMin, h2 xMax hxMax]))
    have hcard_le : (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i).card ≤ d := by
      have h1 := Finset.card_le_card hdiff_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hsum_eq := coordSum_sub_eq_card_diff (hmin xMax hxMax) (hσ.2.2.2 xMax hxMax xMin hxMin)
    have hsum_ge := kuhn_coordSum_range_ge hσ hmin hmax
    omega

private theorem kuhn_coordSum_range_le {m N k : ℕ} {σ : Finset (CubePt m N)}
    (hσ : IsKuhnSimplex k σ) {xMin xMax : CubePt m N}
    (hxMin : xMin ∈ σ) (hxMax : xMax ∈ σ) (hle : coordLe xMin xMax) :
    coordSum xMax ≤ coordSum xMin + (m - 1) := by
  obtain ⟨c, hc⟩ := hσ.2.1
  have h1 := coordSum_sub_eq_card_diff hle (hσ.2.2.2 xMax hxMax xMin hxMin)
  have hsub : (Finset.univ.filter fun i : Fin m => xMin i ≠ xMax i) ⊆ Finset.univ.erase c := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    subst h
    have hne := (Finset.mem_filter.mp hi).2
    rcases hc with h0 | h2
    · exact hne (Fin.ext (by rw [h0 xMin hxMin, h0 xMax hxMax]))
    · exact hne (Fin.ext (by rw [h2 xMin hxMin, h2 xMax hxMax]))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard; omega

open Classical in
private theorem upper_ext_card_gap {d N : ℕ} (hN : 1 ≤ N)
    {τ : Finset (CubePt (d + 2) N)} (hτ : IsKuhnSimplex d τ) (hup : InUpperHemi τ)
    {xMin xMax : CubePt (d + 2) N} (hxMin : xMin ∈ τ) (hxMax : xMax ∈ τ)
    (hmin : ∀ x ∈ τ, coordLe xMin x) (hmax : ∀ x ∈ τ, coordLe x xMax)
    (hD_big : (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i).card = d + 1) :
    (Finset.univ.filter fun w : CubePt (d + 2) N =>
        w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)).card = 2 ∧
      ¬OnEquatorFace τ := by
  let E : Finset (CubePt (d + 2) N) := Finset.univ.filter fun w =>
    w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)
  let D : Finset (Fin (d + 2)) := Finset.univ.filter fun i => xMin i ≠ xMax i
  have hsum_eq : coordSum xMax = coordSum xMin + (d + 1) := by
    have := coordSum_sub_eq_card_diff (hmin xMax hxMax) (hτ.2.2.2 xMax hxMax xMin hxMin)
    omega
  obtain ⟨c₀, hc₀⟩ := hτ.2.1
  have hc₀_notD : c₀ ∉ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rcases hc₀ with h0 | h2
    · exact Fin.ext (by rw [h0 xMin hxMin, h0 xMax hxMax])
    · exact Fin.ext (by rw [h2 xMin hxMin, h2 xMax hxMax])
  have hnotEq : ¬OnEquatorFace τ := by
    intro heq
    have hlast_notD : Fin.last (d + 1) ∉ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact Fin.ext (by rw [heq xMin hxMin, heq xMax hxMax])
    have hc_ne : c₀ ≠ Fin.last (d + 1) := by
      intro h; subst h; have := heq xMin hxMin
      rcases hc₀ with h0 | h2
      · have := h0 xMin hxMin; omega
      · have := h2 xMin hxMin; omega
    have hsub : D ⊆ (Finset.univ.erase c₀).erase (Fin.last (d + 1)) := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hlast_notD (h ▸ hi),
        Finset.mem_erase.mpr ⟨fun h => hc₀_notD (h ▸ hi), Finset.mem_univ _⟩⟩
    have hD_card : D.card = d + 1 := hD_big
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  let I : Finset ℕ := Finset.Icc (coordSum xMin) (coordSum xMax)
  have himg_sub : τ.image coordSum ⊆ I := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.sum_le_sum fun i _ => hmin x hx i,
      Finset.sum_le_sum fun i _ => hmax x hx i⟩
  have hsdiff_card : (I \ τ.image coordSum).card = 1 := by
    rw [Finset.card_sdiff_of_subset himg_sub, Nat.card_Icc,
      Finset.card_image_of_injOn (coordSum_injOn_kuhn hτ), hτ.1]; omega
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hs_mem : s ∈ I ∧ s ∉ τ.image coordSum := Finset.mem_sdiff.mp (by rw [hs_eq]; simp)
  have hs_gt : coordSum xMin < s := by
    have h1 := (Finset.mem_Icc.mp hs_mem.1).1
    have hne : s ≠ coordSum xMin := fun h => hs_mem.2 (h ▸ Finset.mem_image_of_mem coordSum hxMin)
    omega
  have hs_lt : s < coordSum xMax := by
    have h2 := (Finset.mem_Icc.mp hs_mem.1).2
    have hne : s ≠ coordSum xMax := fun h => hs_mem.2 (h ▸ Finset.mem_image_of_mem coordSum hxMax)
    omega
  have hmem_other : ∀ r ∈ I, r ≠ s → r ∈ τ.image coordSum := fun r hr hne => by
    by_contra hnot
    have : r ∈ I \ τ.image coordSum := Finset.mem_sdiff.mpr ⟨hr, hnot⟩
    rw [hs_eq, Finset.mem_singleton] at this; exact hne this
  obtain ⟨xLo, hxLo, hsumLo⟩ := Finset.mem_image.mp
    (hmem_other (s - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
  obtain ⟨xHi, hxHi, hsumHi⟩ := Finset.mem_image.mp
    (hmem_other (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
  have hLoHi : coordLe xLo xHi := by
    rcases hτ.2.2.1 xLo hxLo xHi hxHi with h | h
    · exact h
    · exfalso; have hle : coordSum xHi ≤ coordSum xLo := Finset.sum_le_sum fun i _ => h i; omega
  let G : Finset (Fin (d + 2)) := Finset.univ.filter fun i => xLo i ≠ xHi i
  have hG_card : G.card = 2 := by
    have := coordSum_sub_eq_card_diff hLoHi (hτ.2.2.2 xHi hxHi xLo hxLo); dsimp only [G]; omega
  obtain ⟨a, b, hab, hGab⟩ := Finset.card_eq_two.mp hG_card
  have haG : xLo a ≠ xHi a := (Finset.mem_filter.mp (by rw [hGab]; simp : a ∈ G)).2
  have hbG : xLo b ≠ xHi b := (Finset.mem_filter.mp (by rw [hGab]; simp : b ∈ G)).2
  have hstep_G : ∀ p, (p = a ∨ p = b) → (xHi p).val = (xLo p).val + 1 := fun p hp => by
    have hne : xLo p ≠ xHi p := by rcases hp with rfl | rfl <;> assumption
    have h1 := hLoHi p; have h2 := hτ.2.2.2 xHi hxHi xLo hxLo p
    have hnv : (xLo p).val ≠ (xHi p).val := fun h => hne (Fin.ext h)
    omega
  let wA : CubePt (d + 2) N := fun i => if i = a then xHi a else xLo i
  let wB : CubePt (d + 2) N := fun i => if i = b then xHi b else xLo i
  have hwAB : wA ≠ wB := fun h => by
    have := congrFun h a; simp only [wA, wB, ↓reduceIte, hab] at this; exact haG this.symm
  have hw_ok : ∀ p, (p = a ∨ p = b) → (fun i => if i = p then xHi p else xLo i) ∈ E := by
    intro p hp
    let w : CubePt (d + 2) N := fun i => if i = p then xHi p else xLo i
    have hwLo : coordLe xLo w := fun i => by
      dsimp only [w]; split_ifs with h
      · subst h; exact hLoHi i
      · exact le_refl _
    have hwHi : coordLe w xHi := fun i => by
      dsimp only [w]; split_ifs with h
      · subst h; exact le_refl _
      · exact hLoHi i
    have hsum_w : coordSum w = s := by
      have hsp := hstep_G p hp
      have hdiff : coordSum w = coordSum xLo + 1 := by
        dsimp only [coordSum, w]
        have hr : ∀ i : Fin (d + 2),
            (if i = p then xHi p else xLo i).val = (xLo i).val + if i = p then 1 else 0 := fun i => by
          split_ifs with h
          · subst h; exact hsp
          · omega
        simp_rw [hr, Finset.sum_add_distrib]; simp
      omega
    have hw_not_mem : w ∉ τ := fun hmem => hs_mem.2 (hsum_w ▸ Finset.mem_image_of_mem coordSum hmem)
    have hcmp : ∀ x ∈ τ, coordLe x w ∨ coordLe w x := fun x hx => by
      by_cases hlt : coordSum x ≤ s - 1
      · left; refine coordLe_trans ?_ hwLo
        rcases hτ.2.2.1 x hx xLo hxLo with h | h
        · exact h
        · by_cases heq : xLo = x
          · subst heq; exact fun _ => le_refl _
          · exfalso; have := coordSum_lt_of_coordLe_ne h heq; omega
      · right; refine coordLe_trans hwHi ?_
        have hne : coordSum x ≠ s := fun h => hs_mem.2 (h ▸ Finset.mem_image_of_mem coordSum hx)
        rcases hτ.2.2.1 xHi hxHi x hx with h | h
        · exact h
        · by_cases heq : x = xHi
          · subst heq; exact fun _ => le_refl _
          · exfalso; have := coordSum_lt_of_coordLe_ne h heq; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_not_mem,
      ⟨by rw [Finset.card_insert_of_notMem hw_not_mem, hτ.1], ⟨c₀, ?_⟩, ?_, ?_⟩, ?_⟩
    · rcases hc₀ with h0 | h2
      · left; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · change (w c₀).val = 0
          have := hwLo c₀; have := hwHi c₀; have := h0 xLo hxLo; have := h0 xHi hxHi; omega
        · exact h0 x hx'
      · right; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · change (w c₀).val = 2 * N
          have := hwLo c₀; have := hwHi c₀; have := h2 xLo hxLo; have := h2 xHi hxHi; omega
        · exact h2 x hx'
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl fun _ => le_refl _
      · exact (hcmp y hy').symm
      · exact hcmp x hx'
      · exact hτ.2.2.1 x hx' y hy'
    · intro x hx y hy i
      have hx1 : (x i).val ≤ (xMax i).val := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact coordLe_trans hwHi (hmax xHi hxHi) i
        · exact hmax x hx' i
      have hy1 : (xMin i).val ≤ (y i).val := by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact coordLe_trans (hmin xLo hxLo) hwLo i
        · exact hmin y hy' i
      have := hτ.2.2.2 xMax hxMax xMin hxMin i; omega
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_trans (hup xLo hxLo) (hwLo (Fin.last (d + 1)))
      · exact hup x hx'
  have hE_eq : E = {wA, wB} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hw
      obtain ⟨_, hw_not, hkw, _⟩ := Finset.mem_filter.mp hw
      obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax⟩ := kuhn_exists_min_max hkw
      have hsum_w_bd : coordSum yMax ≤ coordSum yMin + (d + 1) :=
        kuhn_coordSum_range_le hkw hyMin hyMax (hymin yMax hyMax)
      have hle_min : coordSum yMin ≤ coordSum xMin :=
        Finset.sum_le_sum fun i _ => hymin xMin (Finset.mem_insert_of_mem hxMin) i
      have hge_max : coordSum xMax ≤ coordSum yMax :=
        Finset.sum_le_sum fun i _ => hymax xMax (Finset.mem_insert_of_mem hxMax) i
      have hsum_in : coordSum xMin ≤ coordSum w ∧ coordSum w ≤ coordSum xMax :=
        ⟨by have : coordSum yMin ≤ coordSum w :=
              Finset.sum_le_sum fun i _ => hymin w (Finset.mem_insert_self _ _) i; omega,
         by have : coordSum w ≤ coordSum yMax :=
              Finset.sum_le_sum fun i _ => hymax w (Finset.mem_insert_self _ _) i; omega⟩
      have hsum_ws : coordSum w = s := by
        by_contra hne
        rcases Finset.mem_image.mp (hmem_other (coordSum w) (Finset.mem_Icc.mpr hsum_in) hne)
          with ⟨z, hz, hzw⟩
        exact hw_not (coordSum_injOn_kuhn hkw (Finset.mem_insert_self w τ)
          (Finset.mem_insert_of_mem hz) hzw.symm ▸ hz)
      have hLow : coordLe xLo w := by
        rcases hkw.2.2.1 xLo (Finset.mem_insert_of_mem hxLo) w (Finset.mem_insert_self _ _) with h | h
        · exact h
        · exfalso; have hle : coordSum w ≤ coordSum xLo := Finset.sum_le_sum fun i _ => h i; omega
      have hwHi : coordLe w xHi := by
        rcases hkw.2.2.1 w (Finset.mem_insert_self _ _) xHi (Finset.mem_insert_of_mem hxHi) with h | h
        · exact h
        · exfalso; have hle : coordSum xHi ≤ coordSum w := Finset.sum_le_sum fun i _ => h i; omega
      have hdiff_card : (Finset.univ.filter fun i : Fin (d + 2) => xLo i ≠ w i).card = 1 := by
        have := coordSum_sub_eq_card_diff hLow
          (hkw.2.2.2 w (Finset.mem_insert_self _ _) xLo (Finset.mem_insert_of_mem hxLo)); omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hp_mem : xLo p ≠ w p :=
        (Finset.mem_filter.mp (by rw [hp_eq]; simp : p ∈ Finset.univ.filter fun i => xLo i ≠ w i)).2
      have hp_ab : p = a ∨ p = b := by
        have hpG : p ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hp_mem
          (Fin.ext (le_antisymm (hLow p) (by have := hwHi p; rwa [← heq] at this)))⟩
        rw [hGab] at hpG; simpa using hpG
      have hw_form : w = fun i => if i = p then xHi p else xLo i := by
        funext i; by_cases hip : i = p
        · subst hip; simp only [↓reduceIte]
          have := hLow i; have := hwHi i; have := hτ.2.2.2 xHi hxHi xLo hxLo i
          have hnv : (xLo i).val ≠ (w i).val := fun h => hp_mem (Fin.ext h)
          exact Fin.ext (by omega)
        · simp only [hip, ↓reduceIte]; by_contra hne
          have : i ∈ Finset.univ.filter (fun j : Fin (d + 2) => xLo j ≠ w j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
          rw [hp_eq, Finset.mem_singleton] at this; exact hip this
      rcases hp_ab with rfl | rfl
      · exact Or.inl hw_form
      · exact Or.inr hw_form
    · rintro (rfl | rfl)
      · exact hw_ok a (Or.inl rfl)
      · exact hw_ok b (Or.inr rfl)
  exact ⟨by rw [show (Finset.univ.filter fun w : CubePt (d + 2) N =>
      w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)) = E from rfl,
    hE_eq, Finset.card_pair hwAB], hnotEq⟩

open Classical in
private theorem upper_ext_card_const {d N : ℕ} (hN : 1 ≤ N)
    {τ : Finset (CubePt (d + 2) N)} (hτ : IsKuhnSimplex d τ) (hup : InUpperHemi τ)
    {xMin xMax : CubePt (d + 2) N} (hxMin : xMin ∈ τ) (hxMax : xMax ∈ τ)
    (hmin : ∀ x ∈ τ, coordLe xMin x) (hmax : ∀ x ∈ τ, coordLe x xMax)
    (hD_small : (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i).card = d) :
    (Finset.univ.filter fun w : CubePt (d + 2) N =>
        w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)).card =
      if OnEquatorFace τ then 1 else 2 := by
  let E : Finset (CubePt (d + 2) N) := Finset.univ.filter fun w =>
    w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)
  let D : Finset (Fin (d + 2)) := Finset.univ.filter fun i => xMin i ≠ xMax i
  let C : Finset (Fin (d + 2)) := Finset.univ.filter fun i => xMin i = xMax i
  have hsum_eq : coordSum xMax = coordSum xMin + d := by
    have := coordSum_sub_eq_card_diff (hmin xMax hxMax) (hτ.2.2.2 xMax hxMax xMin hxMin)
    omega
  have hC_card : C.card = 2 := by
    have hdisj : Disjoint D C := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : D ∪ C = Finset.univ := by
      ext i; simp only [D, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact ne_or_eq _ _
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hD_small] at hadd; omega
  obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hC_card
  have haC : a ∈ C := by rw [hCab]; simp
  have hbC : b ∈ C := by rw [hCab]; simp
  have haEq : xMin a = xMax a := (Finset.mem_filter.mp haC).2
  have hbEq : xMin b = xMax b := (Finset.mem_filter.mp hbC).2
  have hconst_val : ∀ i ∈ C, ∀ x ∈ τ, x i = xMin i := fun i hi x hx => by
    have heq : xMin i = xMax i := (Finset.mem_filter.mp hi).2
    have := hmin x hx i; have := hmax x hx i; exact Fin.ext (by rw [← heq] at *; omega)
  have hmem_all_sum : ∀ s ∈ Finset.Icc (coordSum xMin) (coordSum xMax), s ∈ τ.image coordSum := by
    have hsub : τ.image coordSum ⊆ Finset.Icc (coordSum xMin) (coordSum xMax) := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.sum_le_sum fun i _ => hmin x hx i,
        Finset.sum_le_sum fun i _ => hmax x hx i⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn (coordSum_injOn_kuhn hτ), hτ.1, Nat.card_Icc]; omega)
    intro s hs; rwa [heq]
  let isBdry (i : Fin (d + 2)) : Prop := (xMin i).val = 0 ∨ (xMin i).val = 2 * N
  let oth : Fin (d + 2) → Fin (d + 2) := fun i => if i = a then b else a
  have hoth_spec : ∀ i ∈ C, oth i ∈ C ∧ oth i ≠ i ∧ oth (oth i) = i := fun i hi => by
    rw [hCab] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨by simp [oth, hbC], by simp [oth, hab.symm], by simp [oth, hab.symm]⟩
    · exact ⟨by simp [oth, hab.symm, haC], by simp [oth, hab.symm, hab], by simp [oth, hab.symm]⟩
  have hoth_eq_of_ne : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → oth i = j := fun i hi j hj hij => by
    rw [hCab] at hi hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · simp [oth]
    · simp [oth, hab.symm]
    · exact absurd rfl hij
  have hplus_ok : ∀ (i : Fin (d + 2)) (hi : i ∈ C), isBdry (oth i) →
      (hlt : (xMin i).val < 2 * N) →
      (fun r => if r = i then ⟨(xMax i).val + 1, by
        have := hconst_val i hi xMax hxMax; omega⟩ else xMax r) ∈ E := by
    intro i hi hoth hlt
    have hxim : xMax i = xMin i := hconst_val i hi xMax hxMax
    let w : CubePt (d + 2) N := fun r => if r = i then ⟨(xMax i).val + 1, by omega⟩ else xMax r
    have hmaxw : coordLe xMax w := fun r => by
      dsimp only [w]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    have hwnot : w ∉ τ := fun hmem => by
      have h1 : coordSum w ≤ coordSum xMax := Finset.sum_le_sum fun r _ => hmax w hmem r
      have h2 : coordSum xMax < coordSum w := coordSum_lt_of_coordLe_ne hmaxw fun heq => by
        have := congrArg Fin.val (congrFun heq i); simp [w] at this
      omega
    obtain ⟨hothC, hoth_ne, _⟩ := hoth_spec i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnot,
      ⟨by rw [Finset.card_insert_of_notMem hwnot, hτ.1], ⟨oth i, ?_⟩, ?_, ?_⟩, ?_⟩
    · rcases hoth with h0 | h2
      · left; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp only [hoth_ne, ↓reduceIte]; rw [hconst_val _ hothC xMax hxMax, h0]
        · rw [hconst_val _ hothC x hx', h0]
      · right; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp only [hoth_ne, ↓reduceIte]; rw [hconst_val _ hothC xMax hxMax, h2]
        · rw [hconst_val _ hothC x hx', h2]
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl fun _ => le_refl _
      · exact Or.inr (coordLe_trans (hmax y hy') hmaxw)
      · exact Or.inl (coordLe_trans (hmax x hx') hmaxw)
      · exact hτ.2.2.1 x hx' y hy'
    · intro x hx y hy r
      have hx1 : (x r).val ≤ (w r).val := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_refl _
        · exact coordLe_trans (hmax x hx') hmaxw r
      have hy1 : (xMin r).val ≤ (y r).val := by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact coordLe_trans (hmin xMax hxMax) hmaxw r
        · exact hmin y hy' r
      have hwm : (w r).val ≤ (xMin r).val + 1 := by
        dsimp only [w]; split_ifs with h
        · subst h; simp [hxim]
        · exact hτ.2.2.2 xMax hxMax xMin hxMin r
      omega
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_trans (hup xMax hxMax) (hmaxw (Fin.last (d + 1)))
      · exact hup x hx'
  have hminus_ok : ∀ (i : Fin (d + 2)) (hi : i ∈ C), isBdry (oth i) →
      0 < (xMin i).val → (i = Fin.last (d + 1) → N < (xMin i).val) →
      (fun r => if r = i then ⟨(xMin i).val - 1, by
        have := (xMin i).isLt; omega⟩ else xMin r) ∈ E := by
    intro i hi hoth hpos hlast_gt
    have hxim : xMax i = xMin i := hconst_val i hi xMax hxMax
    let w : CubePt (d + 2) N := fun r =>
      if r = i then ⟨(xMin i).val - 1, by have := (xMin i).isLt; omega⟩ else xMin r
    have hwmin : coordLe w xMin := fun r => by
      dsimp only [w]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    have hwnot : w ∉ τ := fun hmem => by
      have h1 : coordSum xMin ≤ coordSum w := Finset.sum_le_sum fun r _ => hmin w hmem r
      have h2 : coordSum w < coordSum xMin := coordSum_lt_of_coordLe_ne hwmin fun heq => by
        have := congrArg Fin.val (congrFun heq i); simp [w] at this; omega
      omega
    obtain ⟨hothC, hoth_ne, _⟩ := hoth_spec i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnot,
      ⟨by rw [Finset.card_insert_of_notMem hwnot, hτ.1], ⟨oth i, ?_⟩, ?_, ?_⟩, ?_⟩
    · rcases hoth with h0 | h2
      · left; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp only [hoth_ne, ↓reduceIte]; exact h0
        · rw [hconst_val _ hothC x hx', h0]
      · right; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp only [hoth_ne, ↓reduceIte]; exact h2
        · rw [hconst_val _ hothC x hx', h2]
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl fun _ => le_refl _
      · exact Or.inl (coordLe_trans hwmin (hmin y hy'))
      · exact Or.inr (coordLe_trans hwmin (hmin x hx'))
      · exact hτ.2.2.1 x hx' y hy'
    · intro x hx y hy r
      have hx1 : (x r).val ≤ (xMax r).val := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact coordLe_trans hwmin (hmin xMax hxMax) r
        · exact hmax x hx' r
      have hy1 : (w r).val ≤ (y r).val := by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact le_refl _
        · exact coordLe_trans hwmin (hmin y hy') r
      have hmw : (xMax r).val ≤ (w r).val + 1 := by
        dsimp only [w]; split_ifs with h
        · subst h; simp [hxim]; omega
        · exact hτ.2.2.2 xMax hxMax xMin hxMin r
      omega
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · dsimp only [w]; by_cases hil : Fin.last (d + 1) = i
        · simp only [hil, ↓reduceIte]; have := hlast_gt hil.symm; omega
        · simp only [hil, ↓reduceIte]; exact hup xMin hxMin
      · exact hup x hx'
  have hE_mem : ∀ w ∈ E,
      ∃ (i : Fin (d + 2)) (hi : i ∈ C), isBdry (oth i) ∧
        ((∃ (hlt : (xMin i).val < 2 * N),
            w = fun r => if r = i then ⟨(xMax i).val + 1, by
              have := hconst_val i hi xMax hxMax; omega⟩ else xMax r) ∨
         (0 < (xMin i).val ∧ (i = Fin.last (d + 1) → N < (xMin i).val) ∧
            w = fun r => if r = i then ⟨(xMin i).val - 1, by
              have := (xMin i).isLt; omega⟩ else xMin r)) := by
    intro w hw
    obtain ⟨_, hwnot, hkw, hupw⟩ := Finset.mem_filter.mp hw
    have hsw_out : coordSum w < coordSum xMin ∨ coordSum xMax < coordSum w := by
      by_contra hin; push Not at hin
      rcases Finset.mem_image.mp (hmem_all_sum (coordSum w) (Finset.mem_Icc.mpr hin)) with ⟨z, hz, hzw⟩
      exact hwnot (coordSum_injOn_kuhn hkw (Finset.mem_insert_self w τ)
        (Finset.mem_insert_of_mem hz) hzw.symm ▸ hz)
    obtain ⟨c1, hc1⟩ := hkw.2.1
    have hc1C : c1 ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc1 with h0 | h2
      · exact Fin.ext (by rw [h0 xMin (Finset.mem_insert_of_mem hxMin),
          h0 xMax (Finset.mem_insert_of_mem hxMax)])
      · exact Fin.ext (by rw [h2 xMin (Finset.mem_insert_of_mem hxMin),
          h2 xMax (Finset.mem_insert_of_mem hxMax)])
    have hc1Bdry : isBdry c1 := by
      rcases hc1 with h0 | h2
      · exact Or.inl (h0 xMin (Finset.mem_insert_of_mem hxMin))
      · exact Or.inr (h2 xMin (Finset.mem_insert_of_mem hxMin))
    rcases hsw_out with hlt | hgt
    · have hwmin : coordLe w xMin := by
        rcases hkw.2.2.1 w (Finset.mem_insert_self _ _) xMin (Finset.mem_insert_of_mem hxMin) with h | h
        · exact h
        · exfalso; have hle : coordSum xMin ≤ coordSum w := Finset.sum_le_sum fun r _ => h r; omega
      have hstep_bd : coordSum xMax ≤ coordSum w + (d + 1) :=
        kuhn_coordSum_range_le hkw (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hxMax)
          (coordLe_trans hwmin (hmin xMax hxMax))
      have hdiff_card : (Finset.univ.filter fun r : Fin (d + 2) => w r ≠ xMin r).card = 1 := by
        have := coordSum_sub_eq_card_diff hwmin
          (hkw.2.2.2 xMin (Finset.mem_insert_of_mem hxMin) w (Finset.mem_insert_self _ _)); omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hi_ne : w i ≠ xMin i :=
        (Finset.mem_filter.mp (by rw [hi_eq]; simp : i ∈ Finset.univ.filter fun r => w r ≠ xMin r)).2
      have hi_step : (w i).val + 1 = (xMin i).val := by
        have := hwmin i
        have := hkw.2.2.2 xMin (Finset.mem_insert_of_mem hxMin) w (Finset.mem_insert_self _ _) i
        have hnv : (w i).val ≠ (xMin i).val := fun h => hi_ne (Fin.ext h); omega
      have hiC : i ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hmin xMax hxMax i
        have := hkw.2.2.2 xMax (Finset.mem_insert_of_mem hxMax) w (Finset.mem_insert_self _ _) i
        exact Fin.ext (by omega)
      have hic1 : i ≠ c1 := fun h => by
        subst h; rcases hc1 with h0 | h2
        · exact hi_ne (Fin.ext (by rw [h0 w (Finset.mem_insert_self _ _),
            h0 xMin (Finset.mem_insert_of_mem hxMin)]))
        · exact hi_ne (Fin.ext (by rw [h2 w (Finset.mem_insert_self _ _),
            h2 xMin (Finset.mem_insert_of_mem hxMin)]))
      refine ⟨i, hiC, (hoth_eq_of_ne i hiC c1 hc1C hic1) ▸ hc1Bdry, Or.inr ⟨by omega, fun hil => ?_, ?_⟩⟩
      · have hwup := hupw w (Finset.mem_insert_self _ _); rw [← hil] at hwup; omega
      · funext r; by_cases hri : r = i
        · subst hri; simp only [↓reduceIte]; exact Fin.ext (by simp; omega)
        · simp only [hri, ↓reduceIte]; by_contra hne
          have : r ∈ Finset.univ.filter (fun j : Fin (d + 2) => w j ≠ xMin j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hi_eq, Finset.mem_singleton] at this; exact hri this
    · have hmaxw : coordLe xMax w := by
        rcases hkw.2.2.1 xMax (Finset.mem_insert_of_mem hxMax) w (Finset.mem_insert_self _ _) with h | h
        · exact h
        · exfalso; have hle : coordSum w ≤ coordSum xMax := Finset.sum_le_sum fun r _ => h r; omega
      have hstep_bd : coordSum w ≤ coordSum xMin + (d + 1) :=
        kuhn_coordSum_range_le hkw (Finset.mem_insert_of_mem hxMin) (Finset.mem_insert_self _ _)
          (coordLe_trans (hmin xMax hxMax) hmaxw)
      have hdiff_card : (Finset.univ.filter fun r : Fin (d + 2) => xMax r ≠ w r).card = 1 := by
        have := coordSum_sub_eq_card_diff hmaxw
          (hkw.2.2.2 w (Finset.mem_insert_self _ _) xMax (Finset.mem_insert_of_mem hxMax)); omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hi_ne : xMax i ≠ w i :=
        (Finset.mem_filter.mp (by rw [hi_eq]; simp : i ∈ Finset.univ.filter fun r => xMax r ≠ w r)).2
      have hi_step : (w i).val = (xMax i).val + 1 := by
        have := hmaxw i
        have := hkw.2.2.2 w (Finset.mem_insert_self _ _) xMax (Finset.mem_insert_of_mem hxMax) i
        have hnv : (xMax i).val ≠ (w i).val := fun h => hi_ne (Fin.ext h); omega
      have hiC : i ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hmin xMax hxMax i
        have := hkw.2.2.2 w (Finset.mem_insert_self _ _) xMin (Finset.mem_insert_of_mem hxMin) i
        exact Fin.ext (by omega)
      have hxim : xMax i = xMin i := hconst_val i hiC xMax hxMax
      have hic1 : i ≠ c1 := fun h => by
        subst h; rcases hc1 with h0 | h2
        · exact hi_ne (Fin.ext (by rw [h0 w (Finset.mem_insert_self _ _),
            h0 xMax (Finset.mem_insert_of_mem hxMax)]))
        · exact hi_ne (Fin.ext (by rw [h2 w (Finset.mem_insert_self _ _),
            h2 xMax (Finset.mem_insert_of_mem hxMax)]))
      refine ⟨i, hiC, (hoth_eq_of_ne i hiC c1 hc1C hic1) ▸ hc1Bdry,
        Or.inl ⟨by have := (w i).isLt; omega, ?_⟩⟩
      funext r; by_cases hri : r = i
      · subst hri; simp only [↓reduceIte]; exact Fin.ext (by simp; omega)
      · simp only [hri, ↓reduceIte]; by_contra hne
        have : r ∈ Finset.univ.filter (fun j : Fin (d + 2) => xMax j ≠ w j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
        rw [hi_eq, Finset.mem_singleton] at this; exact hri this
  have hcount_pair : ∀ (p q : Fin (d + 2)), p ∈ C → q ∈ C → p ≠ q →
      isBdry q → (¬isBdry p) →
      E.card = if p = Fin.last (d + 1) ∧ (xMin p).val = N then 1 else 2 := by
    intro p q hpC hqC hpq hqB hpNB
    have hothp : oth p = q := hoth_eq_of_ne p hpC q hqC hpq
    have hothq : oth q = p := hoth_eq_of_ne q hqC p hpC hpq.symm
    have hp_range : 0 < (xMin p).val ∧ (xMin p).val < 2 * N := by
      have := (xMin p).isLt; dsimp only [isBdry] at hpNB; push Not at hpNB; omega
    have hpm : xMax p = xMin p := hconst_val p hpC xMax hxMax
    let wP : CubePt (d + 2) N := fun r => if r = p then ⟨(xMax p).val + 1, by omega⟩ else xMax r
    let wM : CubePt (d + 2) N := fun r => if r = p then ⟨(xMin p).val - 1, by omega⟩ else xMin r
    have hwP_in : wP ∈ E := hplus_ok p hpC (hothp ▸ hqB) hp_range.2
    have hsub_pm : ∀ w ∈ E, w = wP ∨ (w = wM ∧ (p = Fin.last (d + 1) → N < (xMin p).val)) := by
      intro w hw
      obtain ⟨i, hiC, hothB, hcase⟩ := hE_mem w hw
      have hip : i = p := by
        by_contra hne
        have hiq : i = q := by
          rw [hCab] at hiC hpC hqC; simp only [Finset.mem_insert, Finset.mem_singleton] at hiC hpC hqC
          rcases hiC with rfl | rfl <;> rcases hpC with rfl | rfl <;> rcases hqC with rfl | rfl <;>
            first | rfl | exact absurd rfl hpq | exact absurd rfl hne
        subst hiq; exact hpNB (hothq ▸ hothB)
      subst hip
      rcases hcase with ⟨_, hwEq⟩ | ⟨_, hlast, hwEq⟩
      · exact Or.inl hwEq
      · exact Or.inr ⟨hwEq, hlast⟩
    split_ifs with heqp
    · have hEeq : E = {wP} := by
        ext w; rw [Finset.mem_singleton]
        exact ⟨fun hw => (hsub_pm w hw).elim id fun ⟨_, hl⟩ => absurd (hl heqp.1) (by omega),
          fun h => h ▸ hwP_in⟩
      rw [hEeq, Finset.card_singleton]
    · have hlast_gt : p = Fin.last (d + 1) → N < (xMin p).val := fun hpl => by
        have := hup xMin hxMin; rw [← hpl] at this
        have hneN : (xMin p).val ≠ N := fun h => heqp ⟨hpl, h⟩; omega
      have hwM_in : wM ∈ E := hminus_ok p hpC (hothp ▸ hqB) hp_range.1 hlast_gt
      have hwPM : wP ≠ wM := fun h => by
        have := congrArg Fin.val (congrFun h p); simp [wP, wM, hpm] at this; omega
      have hEeq : E = {wP, wM} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hw => (hsub_pm w hw).imp id And.left,
          fun h => h.elim (fun h1 => h1 ▸ hwP_in) (fun h2 => h2 ▸ hwM_in)⟩
      rw [hEeq, Finset.card_pair hwPM]
  have hEq_iff : OnEquatorFace τ ↔
      (a = Fin.last (d + 1) ∧ (xMin a).val = N) ∨ (b = Fin.last (d + 1) ∧ (xMin b).val = N) := by
    constructor
    · intro heq
      have hlastC : Fin.last (d + 1) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.ext (by rw [heq xMin hxMin, heq xMax hxMax])
      rw [hCab] at hlastC; simp only [Finset.mem_insert, Finset.mem_singleton] at hlastC
      rcases hlastC with h | h
      · exact Or.inl ⟨h.symm, by rw [h.symm]; exact heq xMin hxMin⟩
      · exact Or.inr ⟨h.symm, by rw [h.symm]; exact heq xMin hxMin⟩
    · rintro (⟨haL, hN'⟩ | ⟨hbL, hN'⟩)
      · intro x hx; rw [← haL, hconst_val a haC x hx, hN']
      · intro x hx; rw [← hbL, hconst_val b hbC x hx, hN']
  have ha_or_b : isBdry a ∨ isBdry b := by
    obtain ⟨c₀, hc₀⟩ := hτ.2.1
    have hc0C : c₀ ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc₀ with h0 | h2
      · exact Fin.ext (by rw [h0 xMin hxMin, h0 xMax hxMax])
      · exact Fin.ext (by rw [h2 xMin hxMin, h2 xMax hxMax])
    rw [hCab] at hc0C; simp only [Finset.mem_insert, Finset.mem_singleton] at hc0C
    rcases hc0C with rfl | rfl
    · left; rcases hc₀ with h0 | h2 <;> [exact Or.inl (h0 xMin hxMin); exact Or.inr (h2 xMin hxMin)]
    · right; rcases hc₀ with h0 | h2 <;> [exact Or.inl (h0 xMin hxMin); exact Or.inr (h2 xMin hxMin)]
  by_cases haB : isBdry a
  · by_cases hbB : isBdry b
    · have hnotEq : ¬OnEquatorFace τ := by
        rw [hEq_iff]; rintro (⟨_, hN'⟩ | ⟨_, hN'⟩)
        · rcases haB with h | h <;> omega
        · rcases hbB with h | h <;> omega
      simp only [hnotEq, ↓reduceIte]
      have huniq_dir : ∀ (i : Fin (d + 2)) (hi : i ∈ C), isBdry i →
          ∃! w : CubePt (d + 2) N, w ∈ E ∧ w i ≠ xMin i := by
        intro i hi hiB
        have him : xMax i = xMin i := hconst_val i hi xMax hxMax
        have hothB : isBdry (oth i) := by
          have := (hoth_spec i hi).1; rw [hCab] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h <;> rwa [h]
        rcases hiB with h0 | h2
        · let w0 : CubePt (d + 2) N := fun r =>
            if r = i then ⟨(xMax i).val + 1, by omega⟩ else xMax r
          refine ⟨w0, ⟨hplus_ok i hi hothB (by omega), fun heq => by
            have := congrArg Fin.val heq; simp [w0, him, h0] at this⟩, fun w ⟨hwE, hwi⟩ => ?_⟩
          obtain ⟨j, _, _, hcase⟩ := hE_mem w hwE
          have hij : j = i := by
            by_contra hne; have hne' : i ≠ j := Ne.symm hne
            rcases hcase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · simp only [hne', ↓reduceIte] at hwi; exact hwi him
            · simp only [hne', ↓reduceIte] at hwi; exact hwi rfl
          subst hij
          rcases hcase with ⟨_, rfl⟩ | ⟨hpos, _, _⟩
          · rfl
          · omega
        · let w0 : CubePt (d + 2) N := fun r =>
            if r = i then ⟨(xMin i).val - 1, by omega⟩ else xMin r
          refine ⟨w0, ⟨hminus_ok i hi hothB (by omega) (fun _ => by omega), fun heq => by
            have := congrArg Fin.val heq; simp [w0, h2] at this; omega⟩, fun w ⟨hwE, hwi⟩ => ?_⟩
          obtain ⟨j, _, _, hcase⟩ := hE_mem w hwE
          have hij : j = i := by
            by_contra hne; have hne' : i ≠ j := Ne.symm hne
            rcases hcase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · simp only [hne', ↓reduceIte] at hwi; exact hwi him
            · simp only [hne', ↓reduceIte] at hwi; exact hwi rfl
          subst hij
          rcases hcase with ⟨hlt, _⟩ | ⟨_, _, rfl⟩
          · omega
          · rfl
      obtain ⟨wa, ⟨hwaE, hwa_ne⟩, hwa_u⟩ := huniq_dir a haC haB
      obtain ⟨wb, ⟨hwbE, hwb_ne⟩, hwb_u⟩ := huniq_dir b hbC hbB
      have hwa_b : wa b = xMin b := by
        obtain ⟨j, _, _, hcase⟩ := hE_mem wa hwaE
        have hja : j = a := by
          by_contra hne; have hne' : a ≠ j := Ne.symm hne
          rcases hcase with ⟨_, hEq⟩ | ⟨_, _, hEq⟩
          · have h0 := congrFun hEq a; simp only [hne', ↓reduceIte] at h0; exact hwa_ne (h0.trans haEq.symm)
          · have h0 := congrFun hEq a; simp only [hne', ↓reduceIte] at h0; exact hwa_ne h0
        subst hja
        rcases hcase with ⟨_, hEq⟩ | ⟨_, _, hEq⟩
        · have h0 := congrFun hEq b; simp only [hab.symm, ↓reduceIte] at h0; exact h0.trans hbEq.symm
        · have h0 := congrFun hEq b; simp only [hab.symm, ↓reduceIte] at h0; exact h0
      have hwab : wa ≠ wb := fun h => hwb_ne (h ▸ hwa_b)
      have hEeq : E = {wa, wb} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hw
          obtain ⟨j, hjC, _, hcase⟩ := hE_mem w hw
          rw [hCab] at hjC; simp only [Finset.mem_insert, Finset.mem_singleton] at hjC
          rcases hjC with rfl | rfl
          · left; refine hwa_u w ⟨hw, ?_⟩
            rcases hcase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · intro heq; have := congrArg Fin.val heq; simp [haEq] at this
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · right; refine hwb_u w ⟨hw, ?_⟩
            rcases hcase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · intro heq; have := congrArg Fin.val heq; simp [hbEq] at this
            · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · rintro (rfl | rfl) <;> [exact hwaE; exact hwbE]
      rw [show (Finset.univ.filter fun w : CubePt (d + 2) N =>
          w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)) = E from rfl,
        hEeq, Finset.card_pair hwab]
    · have hEq' : OnEquatorFace τ ↔ b = Fin.last (d + 1) ∧ (xMin b).val = N := by
        rw [hEq_iff]; exact ⟨fun h => h.elim (fun ⟨_, hN'⟩ => by rcases haB with h0 | h2 <;> omega) id, Or.inr⟩
      rw [show (Finset.univ.filter fun w : CubePt (d + 2) N =>
          w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)) = E from rfl,
        hcount_pair b a hbC haC hab.symm haB hbB]; simp [hEq']
  · have hbB : isBdry b := ha_or_b.resolve_left haB
    have hEq' : OnEquatorFace τ ↔ a = Fin.last (d + 1) ∧ (xMin a).val = N := by
      rw [hEq_iff]; exact ⟨fun h => h.elim id (fun ⟨_, hN'⟩ => by rcases hbB with h0 | h2 <;> omega), Or.inl⟩
    rw [show (Finset.univ.filter fun w : CubePt (d + 2) N =>
        w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)) = E from rfl,
      hcount_pair a b haC hbC hab hbB haB]; simp [hEq']

open Classical in
private theorem upper_ext_card {d N : ℕ} (hN : 1 ≤ N)
    {τ : Finset (CubePt (d + 2) N)} (hτ : IsKuhnSimplex d τ) (hup : InUpperHemi τ) :
    (Finset.univ.filter fun w : CubePt (d + 2) N =>
        w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)).card =
      if OnEquatorFace τ then 1 else 2 := by
  obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax⟩ := kuhn_exists_min_max hτ
  have hsum_eq := coordSum_sub_eq_card_diff (hmin xMax hxMax) (hτ.2.2.2 xMax hxMax xMin hxMin)
  have hsum_ge := kuhn_coordSum_range_ge hτ hmin hmax
  have hsum_le := kuhn_coordSum_range_le hτ hxMin hxMax (hmin xMax hxMax)
  have hD_cases : (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i).card = d + 1 ∨
      (Finset.univ.filter fun i : Fin (d + 2) => xMin i ≠ xMax i).card = d := by omega
  rcases hD_cases with hbig | hsmall
  · obtain ⟨hcard, hne⟩ := upper_ext_card_gap hN hτ hup hxMin hxMax hmin hmax hbig; simp [hcard, hne]
  · exact upper_ext_card_const hN hτ hup hxMin hxMax hmin hmax hsmall

private def embedEq {d N : ℕ} (x : CubePt (d + 1) N) : CubePt (d + 2) N :=
  Fin.snoc x ⟨N, by omega⟩

private theorem embedEq_injective {d N : ℕ} : Function.Injective (@embedEq d N) := by
  intro x y h; funext i
  have := congrFun h i.castSucc
  simpa [embedEq, Fin.snoc_castSucc] using this

private theorem embedEq_negPt {d N : ℕ} (x : CubePt (d + 1) N) :
    embedEq (negPt x) = negPt (embedEq x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · ext; simp [embedEq, negPt]; omega
  · ext; simp [embedEq, negPt, Fin.snoc_castSucc]

private theorem isPosAlt_image_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (lam : β → ℤ) (σ : Finset α) :
    IsPosAlt lam (σ.image f) ↔ IsPosAlt (fun x => lam (f x)) σ := by
  have hrank : ∀ x ∈ σ, absRank lam (σ.image f) (f x) = absRank (fun y => lam (f y)) σ x := by
    intro x _; dsimp only [absRank]
    refine (Finset.card_bij (fun y _ => f y) ?_ ?_ ?_).symm
    · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_image_of_mem f hy.1, hy.2⟩
    · intro y₁ _ y₂ _ heq; exact hf heq
    · intro z hz
      rw [Finset.mem_filter] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨y, hy, rfl⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hz.2⟩, rfl⟩
  constructor
  · intro h
    refine ⟨⟨fun x hx => h.1.1 (f x) (Finset.mem_image_of_mem f hx),
      fun x hx y hy heq => hf (h.1.2 (f x) (Finset.mem_image_of_mem f hx)
        (f y) (Finset.mem_image_of_mem f hy) heq)⟩, fun x hx => ?_⟩
    have := h.2 (f x) (Finset.mem_image_of_mem f hx)
    rwa [hrank x hx] at this
  · intro h
    refine ⟨⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩, fun z hz => ?_⟩
    · rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact h.1.1 x hx
    · rcases Finset.mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨x₂, hx₂, rfl⟩
      rw [h.1.2 x₁ hx₁ x₂ hx₂ heq]
    · rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; rw [hrank x hx]; exact h.2 x hx

private theorem isPosAlt_neg_iff {α : Type} [DecidableEq α] (lam : α → ℤ) (σ : Finset α) :
    IsPosAlt (fun x => -lam x) σ ↔ IsNegAlt lam σ := by
  have habs : ∀ x, (-lam x).natAbs = (lam x).natAbs := fun x => Int.natAbs_neg (lam x)
  have hrank : ∀ x, absRank (fun y => -lam y) σ x = absRank lam σ x := fun x => by
    simp only [absRank, habs]
  constructor
  · intro h
    refine ⟨⟨fun x hx => by have := h.1.1 x hx; dsimp only at this; omega,
      fun x hx y hy heq => h.1.2 x hx y hy (by dsimp only; rw [habs, habs]; exact heq)⟩,
      fun x hx => ?_⟩
    have := h.2 x hx
    dsimp only at this; rw [hrank] at this
    split_ifs at this ⊢ <;> omega
  · intro h
    refine ⟨⟨fun x hx => by have := h.1.1 x hx; dsimp only; omega,
      fun x hx y hy heq => h.1.2 x hx y hy (by dsimp only at heq; rw [habs, habs] at heq; exact heq)⟩,
      fun x hx => ?_⟩
    have := h.2 x hx
    dsimp only; rw [hrank]
    split_ifs at this ⊢ <;> omega

open Classical in
/-- **Combinatorial Grid Ky Fan Parity Theorem (`grid_ky_fan_parity`):**
For every dimension `d : ℕ`, grid resolution `N ≥ 1`, and antipodal complementary-edge-free
integer labeling `lam : CubePt (d + 1) N → ℤ` (nonzero on the cube boundary), the number of
positive alternating maximal Kuhn `d`-simplices on `∂ [-N, N]^{d + 1}` is odd (`≡ 1 mod 2`). -/
theorem grid_ky_fan_parity : ∀ (d : ℕ) {N : ℕ}, 1 ≤ N →
    ∀ (lam : CubePt (d + 1) N → ℤ),
      (∀ x, OnCubeBdry x → lam x ≠ 0) →
      (∀ x, OnCubeBdry x → lam (negPt x) = -lam x) →
      (∀ x y, IsKuhnEdge x y → lam x + lam y ≠ 0) →
      (Finset.univ.filter fun σ : Finset (CubePt (d + 1) N) =>
        IsKuhnSimplex d σ ∧ IsPosAlt lam σ).card % 2 = 1 := by
  intro d
  induction d with
  | zero =>
    intro N hN lam hnz hant _
    classical
    let p0 : CubePt 1 N := fun _ => ⟨0, by omega⟩
    let p1 : CubePt 1 N := fun _ => ⟨2 * N, by omega⟩
    have hp01 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val (congrFun h 0); dsimp [p0, p1] at this; omega
    have hneg0 : negPt p0 = p1 := by funext i; ext; simp [negPt, p0, p1]
    have hbd0 : OnCubeBdry p0 := ⟨0, Or.inl rfl⟩
    have hbd1 : OnCubeBdry p1 := ⟨0, Or.inr rfl⟩
    have hall : ∀ σ : Finset (CubePt 1 N), IsKuhnSimplex 0 σ ↔ σ = {p0} ∨ σ = {p1} := by
      intro σ; constructor
      · intro hσ
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hσ.1
        obtain ⟨c, hc0 | hc2⟩ := hσ.2.1
        · left; congr 1; funext i; rw [Fin.eq_zero i]; ext
          have := hc0 x (Finset.mem_singleton_self x)
          rwa [Fin.eq_zero c] at this
        · right; congr 1; funext i; rw [Fin.eq_zero i]; ext
          have := hc2 x (Finset.mem_singleton_self x)
          rwa [Fin.eq_zero c] at this
      · rintro (rfl | rfl)
        · refine ⟨Finset.card_singleton _, ⟨0, Or.inl fun x hx => ?_⟩,
            fun x hx y hy => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
              exact Or.inl fun _ => le_refl _,
            fun x hx y hy i => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; omega⟩
          rw [Finset.mem_singleton.mp hx]
        · refine ⟨Finset.card_singleton _, ⟨0, Or.inr fun x hx => ?_⟩,
            fun x hx y hy => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
              exact Or.inl fun _ => le_refl _,
            fun x hx y hy i => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; omega⟩
          rw [Finset.mem_singleton.mp hx]
    have hpa : ∀ p : CubePt 1 N, IsPosAlt lam {p} ↔ 0 < lam p := fun p => by
      constructor
      · intro h
        have hr : absRank lam {p} p = 0 := by simp [absRank]
        have := h.2 p (Finset.mem_singleton_self p)
        simpa [hr] using this
      · intro hpos
        refine ⟨⟨fun x hx => by rw [Finset.mem_singleton.mp hx]; omega,
          fun x hx y hy _ => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩,
          fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        have hr : absRank lam {p} p = 0 := by simp [absRank]
        simpa [hr] using hpos
    have hlam1 : lam p1 = -lam p0 := hneg0 ▸ hant p0 hbd0
    have hlam0_nz : lam p0 ≠ 0 := hnz p0 hbd0
    rcases lt_or_gt_of_ne hlam0_nz with hlt | hgt
    · have hfilt : (Finset.univ.filter fun σ : Finset (CubePt 1 N) =>
          IsKuhnSimplex 0 σ ∧ IsPosAlt lam σ) = {{p1}} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hall]; constructor
        · rintro ⟨rfl | rfl, h⟩
          · rw [hpa] at h; omega
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, (hpa p1).mpr (by omega)⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (Finset.univ.filter fun σ : Finset (CubePt 1 N) =>
          IsKuhnSimplex 0 σ ∧ IsPosAlt lam σ) = {{p0}} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hall]; constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · rw [hpa] at h; omega
        · rintro rfl; exact ⟨Or.inl rfl, (hpa p0).mpr hgt⟩
      rw [hfilt, Finset.card_singleton]
  | succ d ih =>
    intro N hN lam hnz hant hnoedge
    classical
    let allMax : Finset (Finset (CubePt (d + 2) N)) := Finset.univ.filter fun σ => IsKuhnSimplex (d + 1) σ
    let upperMax : Finset (Finset (CubePt (d + 2) N)) := allMax.filter InUpperHemi
    let lowerMax : Finset (Finset (CubePt (d + 2) N)) := allMax.filter InLowerHemi
    let upperFaces : Finset (Finset (CubePt (d + 2) N)) :=
      Finset.univ.filter fun τ => IsKuhnSimplex d τ ∧ InUpperHemi τ ∧ IsPosAlt lam τ
    -- Step 1: Double-count pairs `(σ, τ)` with `σ ∈ upperMax`, `τ ∈ upperFaces`, `τ ⊆ σ`.
    let pairs : Finset (Finset (CubePt (d + 2) N) × Finset (CubePt (d + 2) N)) :=
      (upperMax ×ˢ upperFaces).filter fun p => p.2 ⊆ p.1
    have hcount_left : pairs.card =
        ∑ σ ∈ upperMax, (upperFaces.filter fun τ => τ ⊆ σ).card := by
      have hpairs_eq : pairs = upperMax.biUnion (fun σ =>
          (upperFaces.filter fun τ => τ ⊆ σ).map
            ⟨fun τ => (σ, τ), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨σ, τ⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨σ, h1, τ, ⟨h2, h3⟩, rfl⟩
        · rintro ⟨σ', h1, τ', ⟨h2, h3⟩, hEq⟩
          cases hEq; exact ⟨⟨h1, h2⟩, h3⟩
      rw [hpairs_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun σ _ => Finset.card_map _
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    have hcount_right : pairs.card =
        ∑ τ ∈ upperFaces, (upperMax.filter fun σ => τ ⊆ σ).card := by
      have hpairs_eq : pairs = upperFaces.biUnion (fun τ =>
          (upperMax.filter fun σ => τ ⊆ σ).map
            ⟨fun σ => (σ, τ), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext ⟨σ, τ⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨τ, h2, σ, ⟨h1, h3⟩, rfl⟩
        · rintro ⟨τ', h2, σ', ⟨h1, h3⟩, hEq⟩
          cases hEq; exact ⟨⟨h1, h2⟩, h3⟩
      rw [hpairs_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun τ _ => Finset.card_map _
      · intro τ₁ _ τ₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    -- Step 2: Evaluate RHS mod 2 via `upper_ext_card` -> equator count.
    have hright_term : ∀ τ ∈ upperFaces,
        (upperMax.filter fun σ => τ ⊆ σ).card = if OnEquatorFace τ then 1 else 2 := by
      intro τ hτ
      have hτ' := Finset.mem_filter.mp hτ
      have hbij : (upperMax.filter fun σ => τ ⊆ σ).card =
          (Finset.univ.filter fun w : CubePt (d + 2) N =>
            w ∉ τ ∧ IsKuhnSimplex (d + 1) (insert w τ) ∧ InUpperHemi (insert w τ)).card := by
        refine (Finset.card_bij (fun w _ => insert w τ) ?_ ?_ ?_).symm
        · intro w hw
          obtain ⟨_, hwnot, hkw, hupw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw⟩, hupw⟩, Finset.subset_insert w τ⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw1not := (Finset.mem_filter.mp hw₁).2.1
          have hmem : w₁ ∈ insert w₂ τ := heq ▸ Finset.mem_insert_self w₁ τ
          rcases Finset.mem_insert.mp hmem with rfl | h
          · rfl
          · exact absurd h hw1not
        · intro σ hσ
          obtain ⟨hσup, hsub⟩ := Finset.mem_filter.mp hσ
          obtain ⟨hσmax, hupσ⟩ := Finset.mem_filter.mp hσup
          have hkσ := (Finset.mem_filter.mp hσmax).2
          have hsdiff : (σ \ τ).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hkσ.1, hτ'.2.1.1]; omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff
          have hw_mem : w ∈ σ ∧ w ∉ τ := Finset.mem_sdiff.mp (by rw [hw_eq]; simp)
          have hσ_ins : insert w τ = σ := by
            ext x; constructor
            · intro hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hw_mem.1
              · exact hsub hx'
            · intro hx
              by_cases hxt : x ∈ τ
              · exact Finset.mem_insert_of_mem hxt
              · have : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
                rw [hw_eq, Finset.mem_singleton] at this; subst this; exact Finset.mem_insert_self _ _
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem.2, hσ_ins.symm ▸ hkσ,
            hσ_ins.symm ▸ hupσ⟩, hσ_ins⟩
      rw [hbij, upper_ext_card hN hτ'.2.1 hτ'.2.2.1]
    have hright_mod : pairs.card % 2 = (upperFaces.filter OnEquatorFace).card % 2 := by
      rw [hcount_right, Finset.sum_congr rfl hright_term]
      have hsplit : (∑ τ ∈ upperFaces, if OnEquatorFace τ then 1 else 2) =
          (upperFaces.filter OnEquatorFace).card +
            2 * (upperFaces.filter fun τ => ¬OnEquatorFace τ).card := by
        rw [← Finset.sum_filter_add_sum_filter_not upperFaces OnEquatorFace]
        have h1 : (∑ τ ∈ upperFaces.filter OnEquatorFace, if OnEquatorFace τ then 1 else 2) =
            (upperFaces.filter OnEquatorFace).card := by
          calc (∑ τ ∈ upperFaces.filter OnEquatorFace, if OnEquatorFace τ then 1 else 2)
              = ∑ _τ ∈ upperFaces.filter OnEquatorFace, 1 :=
                  Finset.sum_congr rfl fun τ hτ => by simp [(Finset.mem_filter.mp hτ).2]
            _ = (upperFaces.filter OnEquatorFace).card := by simp
        have h2 : (∑ τ ∈ upperFaces.filter (fun τ => ¬OnEquatorFace τ),
              if OnEquatorFace τ then 1 else 2) =
            2 * (upperFaces.filter fun τ => ¬OnEquatorFace τ).card := by
          calc (∑ τ ∈ upperFaces.filter (fun τ => ¬OnEquatorFace τ),
                if OnEquatorFace τ then 1 else 2)
              = ∑ _τ ∈ upperFaces.filter (fun τ => ¬OnEquatorFace τ), 2 :=
                  Finset.sum_congr rfl fun τ hτ => by simp [(Finset.mem_filter.mp hτ).2]
            _ = 2 * (upperFaces.filter fun τ => ¬OnEquatorFace τ).card := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h1, h2]
      rw [hsplit]; omega
    -- Step 3: Evaluate LHS mod 2 via `card_posAlt_erased_mod_two`.
    have hleft_term_mod : ∀ σ ∈ upperMax,
        (upperFaces.filter fun τ => τ ⊆ σ).card % 2 =
          if IsPosAlt lam σ ∨ IsNegAlt lam σ then 1 else 0 := by
      intro σ hσ
      have hσup := Finset.mem_filter.mp hσ
      have hkσ := (Finset.mem_filter.mp hσup.1).2
      have hbij : (upperFaces.filter fun τ => τ ⊆ σ).card =
          (σ.filter fun x => IsPosAlt lam (σ.erase x)).card := by
        refine (Finset.card_bij (fun x _ => σ.erase x) ?_ ?_ ?_).symm
        · intro x hx
          obtain ⟨hxσ, hxpa⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            isKuhnSimplex_erase hkσ hxσ,
            fun y hy => hσup.2 y (Finset.mem_of_mem_erase hy), hxpa⟩, Finset.erase_subset x σ⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).1
          by_contra hne
          have : x₁ ∈ σ.erase x₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
          rw [← heq] at this; exact (Finset.mem_erase.mp this).1 rfl
        · intro τ hτ
          obtain ⟨hτuf, hsub⟩ := Finset.mem_filter.mp hτ
          obtain ⟨_, hkτ, _, hpaτ⟩ := Finset.mem_filter.mp hτuf
          have hsdiff : (σ \ τ).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hkσ.1, hkτ.1]; omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff
          have hx_mem : x ∈ σ ∧ x ∉ τ := Finset.mem_sdiff.mp (by rw [hx_eq]; simp)
          have hτ_er : σ.erase x = τ := by
            ext y; constructor
            · intro hy
              obtain ⟨hyx, hyσ⟩ := Finset.mem_erase.mp hy
              by_contra hyt
              have : y ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hyσ, hyt⟩
              rw [hx_eq, Finset.mem_singleton] at this; exact hyx this
            · intro hy; exact Finset.mem_erase.mpr ⟨fun h => hx_mem.2 (h ▸ hy), hsub hy⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨hx_mem.1, hτ_er.symm ▸ hpaτ⟩, hτ_er⟩
      rw [hbij]
      have hne : σ.Nonempty := Finset.card_pos.mp (by rw [hkσ.1]; omega)
      have hnz_σ : ∀ x ∈ σ, lam x ≠ 0 := fun x hx => by
        obtain ⟨c, hc0 | hc2⟩ := hkσ.2.1
        · exact hnz x ⟨c, Or.inl (hc0 x hx)⟩
        · exact hnz x ⟨c, Or.inr (hc2 x hx)⟩
      have hnc_σ : ∀ x ∈ σ, ∀ y ∈ σ, lam x + lam y ≠ 0 := fun x hx y hy => by
        refine hnoedge x y ⟨?_, hkσ.2.2.1 x hx y hy,
          fun i => ⟨hkσ.2.2.2 x hx y hy i, hkσ.2.2.2 y hy x hx i⟩⟩
        obtain ⟨c, hc0 | hc2⟩ := hkσ.2.1
        · exact ⟨c, Or.inl ⟨hc0 x hx, hc0 y hy⟩⟩
        · exact ⟨c, Or.inr ⟨hc2 x hx, hc2 y hy⟩⟩
      exact card_posAlt_erased_mod_two lam σ hne hnz_σ hnc_σ
    have hsum_mod2 : ∀ {β : Type} (S : Finset β) (f g : β → ℕ),
        (∀ b ∈ S, f b % 2 = g b % 2) → (∑ b ∈ S, f b) % 2 = (∑ b ∈ S, g b) % 2 := by
      intro β S f g hfg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := hfg a (Finset.mem_insert_self a s)
        have h2 := ihs fun b hb => hfg b (Finset.mem_insert_of_mem hb)
        omega
    have hleft_mod : pairs.card % 2 =
        ((upperMax.filter (IsPosAlt lam)).card + (upperMax.filter (IsNegAlt lam)).card) % 2 := by
      rw [hcount_left]
      have h1 := hsum_mod2 upperMax
        (fun σ => (upperFaces.filter fun τ => τ ⊆ σ).card)
        (fun σ => if IsPosAlt lam σ ∨ IsNegAlt lam σ then 1 else 0)
        (fun σ hσ => by rw [hleft_term_mod σ hσ]; split_ifs <;> rfl)
      rw [h1]
      have hdisj : Disjoint (upperMax.filter (IsPosAlt lam)) (upperMax.filter (IsNegAlt lam)) := by
        rw [Finset.disjoint_left]; intro σ hp hn
        obtain ⟨hσ, hpos⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hneg⟩ := Finset.mem_filter.mp hn
        have hkσ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hkσ.1]; omega)
        have h1 := hpos.2 x hx; have h2 := hneg.2 x hx
        split_ifs at h1 h2 <;> omega
      have hunion : (upperMax.filter fun σ => IsPosAlt lam σ ∨ IsNegAlt lam σ) =
          upperMax.filter (IsPosAlt lam) ∪ upperMax.filter (IsNegAlt lam) := by
        ext σ; simp [and_or_left]
      rw [Finset.sum_boole, Nat.cast_id, hunion, Finset.card_union_of_disjoint hdisj]
    -- Step 4: Antipodal bijection `upperMax ≃ lowerMax` swaps `IsNegAlt ↔ IsPosAlt`.
    have hlow_eq : (lowerMax.filter (IsPosAlt lam)).card = (upperMax.filter (IsNegAlt lam)).card := by
      refine (Finset.card_bij (fun σ _ => σ.image negPt) ?_ ?_ ?_).symm
      · intro σ hσ
        obtain ⟨hσu, hneg⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hσm, hupσ⟩ := Finset.mem_filter.mp hσu
        have hkσ := (Finset.mem_filter.mp hσm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isKuhnSimplex_image_negPt hkσ⟩,
            fun y hy => ?_⟩, ?_⟩
        · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          dsimp [negPt]; have := hupσ x hx; have := (x (Fin.last (d + 1))).isLt; omega
        · rw [isPosAlt_image_inj negPt_injective]
          have hneg_eq : IsPosAlt (fun x => -lam x) σ := (isPosAlt_neg_iff lam σ).mpr hneg
          have hagree : ∀ x ∈ σ, lam (negPt x) = -lam x := fun x hx => by
            obtain ⟨c, hc0 | hc2⟩ := hkσ.2.1
            · exact hant x ⟨c, Or.inl (hc0 x hx)⟩
            · exact hant x ⟨c, Or.inr (hc2 x hx)⟩
          have hrank_eq : ∀ x ∈ σ, absRank (fun y => lam (negPt y)) σ x =
              absRank (fun y => -lam y) σ x := fun x hx => by
            dsimp only [absRank]; congr 1; ext y; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hy; rw [hagree y hy, hagree x hx]
          refine ⟨⟨fun x hx => by dsimp only; rw [hagree x hx]; exact hneg_eq.1.1 x hx,
            fun x hx y hy heq => hneg_eq.1.2 x hx y hy (by
              dsimp only at heq ⊢; rwa [← hagree x hx, ← hagree y hy])⟩,
            fun x hx => ?_⟩
          dsimp only; rw [hrank_eq x hx, hagree x hx]; exact hneg_eq.2 x hx
      · intro σ₁ _ σ₂ _ heq
        ext x
        have hiff : negPt x ∈ σ₁.image negPt ↔ negPt x ∈ σ₂.image negPt := by rw [heq]
        simpa [Finset.mem_image, negPt_injective.eq_iff] using hiff
      · intro τ hτ
        obtain ⟨hτl, hpos⟩ := Finset.mem_filter.mp hτ
        obtain ⟨hτm, hlowτ⟩ := Finset.mem_filter.mp hτl
        have hkτ := (Finset.mem_filter.mp hτm).2
        let σ := τ.image negPt
        have hσ_img : σ.image negPt = τ := by ext x; simp [σ, Finset.mem_image, negPt_involutive]
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isKuhnSimplex_image_negPt hkτ⟩,
            fun y hy => ?_⟩, ?_⟩, hσ_img⟩
        · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          dsimp [negPt]; have := hlowτ x hx; have := (x (Fin.last (d + 1))).isLt; omega
        · rw [← isPosAlt_neg_iff]
          have hpos' : IsPosAlt (fun x => lam (negPt x)) σ := by
            rw [← isPosAlt_image_inj negPt_injective, hσ_img]; exact hpos
          have hagree : ∀ x ∈ σ, -lam x = lam (negPt x) := fun x hx => by
            obtain ⟨c, hc0 | hc2⟩ := (isKuhnSimplex_image_negPt hkτ).2.1
            · exact (hant x ⟨c, Or.inl (hc0 x hx)⟩).symm
            · exact (hant x ⟨c, Or.inr (hc2 x hx)⟩).symm
          have hrank_eq : ∀ x ∈ σ, absRank (fun y => -lam y) σ x =
              absRank (fun y => lam (negPt y)) σ x := fun x hx => by
            dsimp only [absRank]; congr 1; ext y; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hy; rw [hagree y hy, hagree x hx]
          refine ⟨⟨fun x hx => by dsimp only; rw [hagree x hx]; exact hpos'.1.1 x hx,
            fun x hx y hy heq => hpos'.1.2 x hx y hy (by
              dsimp only at heq ⊢; rwa [← hagree x hx, ← hagree y hy])⟩,
            fun x hx => ?_⟩
          dsimp only; rw [hrank_eq x hx, hagree x hx]; exact hpos'.2 x hx
    -- Step 5: Equator bijection with `d`-dimensional cube boundary + IH.
    let lamEq : CubePt (d + 1) N → ℤ := fun x => lam (embedEq x)
    have hEq_card : (upperFaces.filter OnEquatorFace).card =
        (Finset.univ.filter fun σ : Finset (CubePt (d + 1) N) =>
          IsKuhnSimplex d σ ∧ IsPosAlt lamEq σ).card := by
      refine (Finset.card_bij (fun σ _ => σ.image embedEq) ?_ ?_ ?_).symm
      · intro σ hσ
        obtain ⟨_, hkσ, hpaσ⟩ := Finset.mem_filter.mp hσ
        have hku : IsKuhnSimplex d (σ.image embedEq) := by
          refine ⟨by rw [Finset.card_image_of_injective _ embedEq_injective, hkσ.1], ?_, ?_, ?_⟩
          · obtain ⟨c, hc0 | hc2⟩ := hkσ.2.1
            · refine ⟨c.castSucc, Or.inl fun y hy => ?_⟩
              rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
              simpa [embedEq, Fin.snoc_castSucc] using hc0 x hx
            · refine ⟨c.castSucc, Or.inr fun y hy => ?_⟩
              rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
              simpa [embedEq, Fin.snoc_castSucc] using hc2 x hx
          · intro y₁ hy₁ y₂ hy₂
            rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
            rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
            rcases hkσ.2.2.1 x₁ hx₁ x₂ hx₂ with h | h
            · exact Or.inl fun i => Fin.lastCases (by simp [embedEq])
                (fun j => by simpa [embedEq, Fin.snoc_castSucc] using h j) i
            · exact Or.inr fun i => Fin.lastCases (by simp [embedEq])
                (fun j => by simpa [embedEq, Fin.snoc_castSucc] using h j) i
          · intro y₁ hy₁ y₂ hy₂ i
            rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
            rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
            refine Fin.lastCases (by simp [embedEq]) (fun j => ?_) i
            simpa [embedEq, Fin.snoc_castSucc] using hkσ.2.2.2 x₁ hx₁ x₂ hx₂ j
        have heqF : OnEquatorFace (σ.image embedEq) := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          simp [embedEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku,
          fun y hy => le_of_eq (heqF y hy).symm,
          (isPosAlt_image_inj embedEq_injective lam σ).mpr hpaσ⟩, heqF⟩
      · intro σ₁ _ σ₂ _ heq
        ext x
        have hiff : embedEq x ∈ σ₁.image embedEq ↔ embedEq x ∈ σ₂.image embedEq := by rw [heq]
        simpa [Finset.mem_image, embedEq_injective.eq_iff] using hiff
      · intro τ hτ
        obtain ⟨hτuf, heqτ⟩ := Finset.mem_filter.mp hτ
        obtain ⟨_, hkτ, _, hpaτ⟩ := Finset.mem_filter.mp hτuf
        let proj : CubePt (d + 2) N → CubePt (d + 1) N := fun y i => y i.castSucc
        let σ := τ.image proj
        have hre : ∀ y ∈ τ, embedEq (proj y) = y := fun y hy => by
          funext i
          refine Fin.lastCases ?_ (fun j => by simp [embedEq, proj, Fin.snoc_castSucc]) i
          ext; simp [embedEq, heqτ y hy]
        have hσ_img : σ.image embedEq = τ := by
          ext y; simp only [σ, Finset.mem_image]; constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hre z hz]
          · intro hy; exact ⟨proj y, ⟨y, hy, rfl⟩, hre y hy⟩
        have hσk : IsKuhnSimplex d σ := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · have h1 := Finset.card_image_of_injective σ embedEq_injective; rw [hσ_img, hkτ.1] at h1; exact h1.symm
          · obtain ⟨c, hc⟩ := hkτ.2.1
            have hcne : c ≠ Fin.last (d + 1) := by
              intro h; subst h
              obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hkτ.1]; omega)
              have := heqτ y hy
              rcases hc with h0 | h2
              · have := h0 y hy; omega
              · have := h2 y hy; omega
            let c' : Fin (d + 1) := ⟨c.val, by have := c.isLt; have : c.val ≠ d + 1 := fun h => hcne (Fin.ext h); omega⟩
            refine ⟨c', ?_⟩
            rcases hc with h0 | h2
            · left; intro x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact h0 y hy
            · right; intro x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact h2 y hy
          · intro x₁ hx₁ x₂ hx₂
            rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
            rcases hkτ.2.2.1 y₁ hy₁ y₂ hy₂ with h | h
            · exact Or.inl fun j => h j.castSucc
            · exact Or.inr fun j => h j.castSucc
          · intro x₁ hx₁ x₂ hx₂ j
            rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
            exact hkτ.2.2.2 y₁ hy₁ y₂ hy₂ j.castSucc
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσk,
          (isPosAlt_image_inj embedEq_injective lam σ).mp (hσ_img.symm ▸ hpaτ)⟩, hσ_img⟩
    have hIH : (Finset.univ.filter fun σ : Finset (CubePt (d + 1) N) =>
        IsKuhnSimplex d σ ∧ IsPosAlt lamEq σ).card % 2 = 1 := by
      refine ih hN lamEq (fun x hx => ?_) (fun x hx => ?_) (fun x y hxy => ?_)
      · obtain ⟨i, hi⟩ := hx; exact hnz (embedEq x) ⟨i.castSucc, by simpa [embedEq, Fin.snoc_castSucc] using hi⟩
      · obtain ⟨i, hi⟩ := hx
        have hbd : OnCubeBdry (embedEq x) := ⟨i.castSucc, by simpa [embedEq, Fin.snoc_castSucc] using hi⟩
        dsimp only [lamEq]; rw [embedEq_negPt]; exact hant (embedEq x) hbd
      · refine hnoedge (embedEq x) (embedEq y) ⟨?_, ?_, ?_⟩
        · obtain ⟨c, hc⟩ := hxy.1; exact ⟨c.castSucc, by simpa [embedEq, Fin.snoc_castSucc] using hc⟩
        · rcases hxy.2.1 with h | h
          · exact Or.inl fun i => Fin.lastCases (by simp [embedEq])
              (fun j => by simpa [embedEq, Fin.snoc_castSucc] using h j) i
          · exact Or.inr fun i => Fin.lastCases (by simp [embedEq])
              (fun j => by simpa [embedEq, Fin.snoc_castSucc] using h j) i
        · intro i
          refine Fin.lastCases (by simp [embedEq]) (fun j => ?_) i
          simpa [embedEq, Fin.snoc_castSucc] using hxy.2.2 j
    -- Step 6: Combine hemispheres via `upper_lower_partition`.
    have hall_part : (Finset.univ.filter fun σ : Finset (CubePt (d + 2) N) =>
          IsKuhnSimplex (d + 1) σ ∧ IsPosAlt lam σ).card =
        (upperMax.filter (IsPosAlt lam)).card + (lowerMax.filter (IsPosAlt lam)).card := by
      have hdisj : Disjoint (upperMax.filter (IsPosAlt lam)) (lowerMax.filter (IsPosAlt lam)) := by
        rw [Finset.disjoint_left]; intro σ hu hl
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1
        exact (upper_lower_partition hN (Finset.mem_filter.mp h1.1).2).2 ⟨h1.2, h2.2⟩
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        upperMax, lowerMax, allMax]
      constructor
      · rintro ⟨hk, hpa⟩
        rcases (upper_lower_partition hN hk).1 with hu | hl
        · exact Or.inl ⟨⟨hk, hu⟩, hpa⟩
        · exact Or.inr ⟨⟨hk, hl⟩, hpa⟩
      · rintro (⟨⟨hk, _⟩, hpa⟩ | ⟨⟨hk, _⟩, hpa⟩) <;> exact ⟨hk, hpa⟩
    rw [hall_part, hlow_eq, ← hleft_mod, hright_mod, hEq_card]; exact hIH

/-- **Combinatorial Grid Tucker's Lemma (`grid_tucker_lemma`):**
Any antipodal labeling `lam : CubePt (d + 1) N → ℤ` (`N ≥ 1`) taking nonzero values in
`{-m, ..., -1, 1, ..., m}` on `∂ [-N, N]^{d + 1}` with `m ≤ d` must possess a complementary Kuhn
edge `{x, y}` satisfying `lam x + lam y = 0`. -/
theorem grid_tucker_lemma {d N m : ℕ} (hN : 1 ≤ N) (hmd : m ≤ d)
    (lam : CubePt (d + 1) N → ℤ)
    (hnz : ∀ x, OnCubeBdry x → lam x ≠ 0)
    (hbd : ∀ x, OnCubeBdry x → (lam x).natAbs ≤ m)
    (hant : ∀ x, OnCubeBdry x → lam (negPt x) = -lam x) :
    ∃ x y : CubePt (d + 1) N, IsKuhnEdge x y ∧ lam x + lam y = 0 := by
  by_contra hno
  push Not at hno
  have hodd := grid_ky_fan_parity d hN lam hnz hant hno
  classical
  have hpos : 0 < (Finset.univ.filter fun σ : Finset (CubePt (d + 1) N) =>
      IsKuhnSimplex d σ ∧ IsPosAlt lam σ).card := by omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  obtain ⟨_, hkσ, hpaσ⟩ := Finset.mem_filter.mp hσ
  have himg_sub : σ.image (fun x => (lam x).natAbs) ⊆ Finset.Icc 1 m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    obtain ⟨c, hc0 | hc2⟩ := hkσ.2.1
    · refine Finset.mem_Icc.mpr ⟨?_, hbd x ⟨c, Or.inl (hc0 x hx)⟩⟩
      have := hnz x ⟨c, Or.inl (hc0 x hx)⟩; omega
    · refine Finset.mem_Icc.mpr ⟨?_, hbd x ⟨c, Or.inr (hc2 x hx)⟩⟩
      have := hnz x ⟨c, Or.inr (hc2 x hx)⟩; omega
  have hcard1 : (σ.image (fun x => (lam x).natAbs)).card = d + 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h => hpaσ.1.2 x hx y hy h), hkσ.1]
  have hcard2 := Finset.card_le_card himg_sub
  rw [hcard1, Nat.card_Icc] at hcard2
  omega

/-- The unit `L∞`-sphere `∂ [-1, 1]^m ⊂ ℝ^m`. -/
def CubeBdry (m : ℕ) : Set (Fin m → ℝ) :=
  { x : Fin m → ℝ | (∀ i : Fin m, |x i| ≤ 1) ∧ ∃ i : Fin m, |x i| = 1 }

/-- The Euclidean unit sphere `S^{m - 1} = {x ∈ ℝ^m | ⟨x, x⟩ = 1}`. -/
def UnitSphere (m : ℕ) : Set (Fin m → ℝ) :=
  { x : Fin m → ℝ | dotProduct x x = 1 }

/-- `CubeBdry m` is compact in `Fin m → ℝ`. -/
theorem isCompact_cubeBdry (m : ℕ) : IsCompact (CubeBdry m) := by
  let box : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : CubeBdry m ⊆ box := fun x hx i _ => abs_le.mp (hx.1 i)
  have hclosed : IsClosed (CubeBdry m) := by
    have h1 : IsClosed { x : Fin m → ℝ | ∀ i : Fin m, |x i| ≤ 1 } := by
      rw [show { x : Fin m → ℝ | ∀ i : Fin m, |x i| ≤ 1 } =
          ⋂ i : Fin m, { x : Fin m → ℝ | |x i| ≤ 1 } by ext; simp]
      exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
    have h2 : IsClosed { x : Fin m → ℝ | ∃ i : Fin m, |x i| = 1 } := by
      rw [show { x : Fin m → ℝ | ∃ i : Fin m, |x i| = 1 } =
          ⋃ i : Fin m, { x : Fin m → ℝ | |x i| = 1 } by ext; simp]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_abs.comp (continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- Real coordinates of a grid point `x : CubePt m N` scaled to `[-1, 1]^m`. -/
noncomputable def cubePtToReal {m N : ℕ} (x : CubePt m N) : Fin m → ℝ :=
  fun i => ((x i).val : ℝ) / (N : ℝ) - 1

/-- **Continuous Borsuk–Ulam Theorem on the Cube Boundary (`borsuk_ulam_cube_boundary`):**
Every continuous antipodal map `f : (Fin (d + 1) → ℝ) → (Fin d → ℝ)` on `CubeBdry (d + 1)`
vanishes at some point `x ∈ CubeBdry (d + 1)`. -/
theorem borsuk_ulam_cube_boundary {d : ℕ} {f : (Fin (d + 1) → ℝ) → (Fin d → ℝ)}
    (hcont : ContinuousOn f (CubeBdry (d + 1)))
    (hant : ∀ x ∈ CubeBdry (d + 1), f (-x) = -f x) :
    ∃ x ∈ CubeBdry (d + 1), f x = 0 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ => 1, ⟨fun _ => by norm_num, ⟨0, by norm_num⟩⟩, ?_⟩
    funext i; exact Fin.elim0 i
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    by_contra hno
    push Not at hno
    let supNorm : (Fin d → ℝ) → ℝ := fun y =>
      (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j => |y j|)
    have hsup_cont : Continuous supNorm :=
      Continuous.finset_sup'_apply _ fun j _ => continuous_abs.comp (continuous_apply j)
    have hne_bdry : (CubeBdry (d + 1)).Nonempty := ⟨fun _ => 1, fun _ => by norm_num, ⟨0, by norm_num⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_cubeBdry (d + 1)).exists_isMinOn hne_bdry
      (hsup_cont.comp_continuousOn hcont)
    let δ : ℝ := supNorm (f x₀)
    have hδ_pos : 0 < δ := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, f x₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hno x₀ hx₀ (funext hall)
      exact lt_of_lt_of_le (abs_pos.mpr hj₀)
        (Finset.le_sup' (fun j => |f x₀ j|) (Finset.mem_univ j₀))
    have hδ_le : ∀ x ∈ CubeBdry (d + 1), δ ≤ supNorm (f x) := fun x hx => hmin hx
    have huc := (isCompact_cubeBdry (d + 1)).uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / η)
    let N' : ℕ := max 1 N
    have hN'_pos : 1 ≤ N' := le_max_left 1 N
    have hN'_rpos : (0 : ℝ) < (N' : ℝ) := by positivity
    have hinv_lt : (1 : ℝ) / (N' : ℝ) < η := by
      have h1 : 1 / η < (N' : ℝ) := lt_of_lt_of_le hN_gt (Nat.cast_le.mpr (le_max_right 1 N))
      rw [div_lt_iff₀ hN'_rpos]
      rw [div_lt_iff₀ hη_pos] at h1
      linarith
    have hpt_bdry : ∀ x : CubePt (d + 1) N', OnCubeBdry x →
        cubePtToReal x ∈ CubeBdry (d + 1) := by
      intro x ⟨i₀, hi₀⟩
      refine ⟨fun i => ?_, ⟨i₀, ?_⟩⟩
      · dsimp only [cubePtToReal]
        have hle : ((x i).val : ℝ) ≤ 2 * (N' : ℝ) := by
          have := (x i).isLt; exact_mod_cast (show (x i).val ≤ 2 * N' by omega)
        rw [abs_le]
        constructor
        · have : 0 ≤ ((x i).val : ℝ) / (N' : ℝ) := by positivity
          linarith
        · have : ((x i).val : ℝ) / (N' : ℝ) ≤ 2 := (div_le_iff₀ hN'_rpos).mpr (by linarith); linarith
      · dsimp only [cubePtToReal]
        rcases hi₀ with h0 | h2
        · rw [h0]; simp
        · rw [h2]; push_cast; rw [mul_div_cancel_right₀ _ (ne_of_gt hN'_rpos)]; norm_num
    have hpt_neg : ∀ x : CubePt (d + 1) N',
        cubePtToReal (negPt x) = -cubePtToReal x := by
      intro x; funext i
      dsimp only [cubePtToReal, negPt, Pi.neg_apply]
      have hle : (x i).val ≤ 2 * N' := by have := (x i).isLt; omega
      rw [Nat.cast_sub hle]; push_cast
      field_simp [ne_of_gt hN'_rpos]; ring
    classical
    let maxIdx : (Fin d → ℝ) → Fin d := fun y =>
      let S := (Finset.univ : Finset (Fin d)).filter (fun j => |y j| = supNorm y)
      if hS : S.Nonempty then S.min' hS else ⟨0, hd_pos⟩
    have hmaxIdx_spec : ∀ y : Fin d → ℝ, |y (maxIdx y)| = supNorm y := by
      intro y
      have hne : ((Finset.univ : Finset (Fin d)).filter (fun j => |y j| = supNorm y)).Nonempty := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
          (fun j : Fin d => |y j|)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
      dsimp only [maxIdx]
      simp only [hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmaxIdx_neg : ∀ y : Fin d → ℝ, maxIdx (-y) = maxIdx y := by
      intro y
      have hsup_eq : supNorm (-y) = supNorm y := by dsimp only [supNorm]; congr 1; funext j; simp
      have hS_eq : (Finset.univ : Finset (Fin d)).filter (fun j => |(-y) j| = supNorm (-y)) =
          (Finset.univ : Finset (Fin d)).filter (fun j => |y j| = supNorm y) := by
        ext j; simp [hsup_eq]
      dsimp only [maxIdx]; simp_rw [hS_eq]
    let lam : CubePt (d + 1) N' → ℤ := fun x =>
      let y := f (cubePtToReal x)
      let j := maxIdx y
      if 0 ≤ y j then ((j.val + 1 : ℕ) : ℤ) else -((j.val + 1 : ℕ) : ℤ)
    have hlam_nz : ∀ x, OnCubeBdry x → lam x ≠ 0 := by intro x _; dsimp only [lam]; split_ifs <;> omega
    have hlam_bd : ∀ x, OnCubeBdry x → (lam x).natAbs ≤ d := by
      intro x _; dsimp only [lam]
      split_ifs
      · have := (maxIdx (f (cubePtToReal x))).isLt; omega
      · have := (maxIdx (f (cubePtToReal x))).isLt; omega
    have hlam_ant : ∀ x, OnCubeBdry x → lam (negPt x) = -lam x := by
      intro x hx
      dsimp only [lam]
      rw [hpt_neg x, hant _ (hpt_bdry x hx), hmaxIdx_neg]
      have hne0 : f (cubePtToReal x) (maxIdx (f (cubePtToReal x))) ≠ 0 := by
        intro h0
        have := hmaxIdx_spec (f (cubePtToReal x))
        rw [h0, abs_zero] at this
        have := hδ_le _ (hpt_bdry x hx)
        linarith
      change (if 0 ≤ -f (cubePtToReal x) (maxIdx (f (cubePtToReal x))) then _ else _) =
        -(if 0 ≤ f (cubePtToReal x) (maxIdx (f (cubePtToReal x))) then _ else _)
      by_cases hpos : 0 ≤ f (cubePtToReal x) (maxIdx (f (cubePtToReal x)))
      · have hneg : ¬ (0 ≤ -f (cubePtToReal x) (maxIdx (f (cubePtToReal x)))) := by
          have : 0 < f (cubePtToReal x) (maxIdx (f (cubePtToReal x))) := lt_of_le_of_ne hpos (Ne.symm hne0)
          linarith
        simp [hpos, hneg]
      · have hneg : 0 ≤ -f (cubePtToReal x) (maxIdx (f (cubePtToReal x))) := by linarith
        simp [hpos, hneg]
    obtain ⟨x, y, hedge, hcomp⟩ := grid_tucker_lemma hN'_pos (le_refl d) lam hlam_nz hlam_bd hlam_ant
    have hx_bd : OnCubeBdry x := by
      obtain ⟨c, ⟨h0, _⟩ | ⟨h2, _⟩⟩ := hedge.1
      · exact ⟨c, Or.inl h0⟩
      · exact ⟨c, Or.inr h2⟩
    have hy_bd : OnCubeBdry y := by
      obtain ⟨c, ⟨_, h0⟩ | ⟨_, h2⟩⟩ := hedge.1
      · exact ⟨c, Or.inl h0⟩
      · exact ⟨c, Or.inr h2⟩
    have hdist_xy : dist (cubePtToReal x) (cubePtToReal y) < η := by
      rw [dist_pi_lt_iff hη_pos]
      intro i
      rw [Real.dist_eq]
      dsimp only [cubePtToReal]
      have hdiff : ((x i).val : ℝ) / (N' : ℝ) - 1 - (((y i).val : ℝ) / (N' : ℝ) - 1) =
          (((x i).val : ℝ) - ((y i).val : ℝ)) / (N' : ℝ) := by ring
      rw [hdiff, abs_div, abs_of_pos hN'_rpos]
      have h1 : |((x i).val : ℝ) - ((y i).val : ℝ)| ≤ 1 := by
        have ha := (hedge.2.2 i).1; have hb := (hedge.2.2 i).2
        have ha' : ((x i).val : ℝ) ≤ ((y i).val : ℝ) + 1 := by exact_mod_cast ha
        have hb' : ((y i).val : ℝ) ≤ ((x i).val : ℝ) + 1 := by exact_mod_cast hb
        rw [abs_le]
        constructor <;> linarith
      exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hN'_rpos).mpr h1) hinv_lt
    have hdist_f : dist (f (cubePtToReal x)) (f (cubePtToReal y)) < δ :=
      hη _ (hpt_bdry x hx_bd) _ (hpt_bdry y hy_bd) hdist_xy
    let jx := maxIdx (f (cubePtToReal x))
    let jy := maxIdx (f (cubePtToReal y))
    have hj_eq : jx = jy := by
      dsimp only [lam] at hcomp
      change (if 0 ≤ f (cubePtToReal x) jx then ((jx.val + 1 : ℕ) : ℤ) else -((jx.val + 1 : ℕ) : ℤ)) +
        (if 0 ≤ f (cubePtToReal y) jy then ((jy.val + 1 : ℕ) : ℤ) else -((jy.val + 1 : ℕ) : ℤ)) = 0 at hcomp
      split_ifs at hcomp <;> exact Fin.ext (by omega)
    have hval_x : δ ≤ |f (cubePtToReal x) jx| := by rw [hmaxIdx_spec]; exact hδ_le _ (hpt_bdry x hx_bd)
    have hval_y : δ ≤ |f (cubePtToReal y) jx| := by rw [hj_eq, hmaxIdx_spec]; exact hδ_le _ (hpt_bdry y hy_bd)
    have hdist_j : |f (cubePtToReal x) jx - f (cubePtToReal y) jx| < δ := by
      have := (dist_pi_lt_iff hδ_pos).mp hdist_f jx
      rwa [Real.dist_eq] at this
    dsimp only [lam] at hcomp
    change (if 0 ≤ f (cubePtToReal x) jx then ((jx.val + 1 : ℕ) : ℤ) else -((jx.val + 1 : ℕ) : ℤ)) +
      (if 0 ≤ f (cubePtToReal y) jy then ((jy.val + 1 : ℕ) : ℤ) else -((jy.val + 1 : ℕ) : ℤ)) = 0 at hcomp
    rw [← hj_eq] at hcomp
    by_cases hsx : 0 ≤ f (cubePtToReal x) jx <;> by_cases hsy : 0 ≤ f (cubePtToReal y) jx
    · simp only [hsx, hsy, ↓reduceIte] at hcomp; omega
    · rw [abs_of_nonneg hsx] at hval_x
      rw [abs_of_neg (lt_of_not_ge hsy)] at hval_y
      have := le_abs_self (f (cubePtToReal x) jx - f (cubePtToReal y) jx)
      linarith
    · rw [abs_of_neg (lt_of_not_ge hsx)] at hval_x
      rw [abs_of_nonneg hsy] at hval_y
      have := neg_le_abs (f (cubePtToReal x) jx - f (cubePtToReal y) jx)
      linarith
    · simp only [hsx, hsy, ↓reduceIte] at hcomp; omega

/-- **Continuous Borsuk–Ulam Theorem on the Euclidean Sphere (`borsuk_ulam_sphere`):**
Every continuous antipodal map `f : (Fin (d + 1) → ℝ) → (Fin d → ℝ)` on `UnitSphere (d + 1)`
vanishes at some point `x ∈ UnitSphere (d + 1)`. -/
theorem borsuk_ulam_sphere {d : ℕ} {f : (Fin (d + 1) → ℝ) → (Fin d → ℝ)}
    (hcont : ContinuousOn f (UnitSphere (d + 1)))
    (hant : ∀ x ∈ UnitSphere (d + 1), f (-x) = -f x) :
    ∃ x ∈ UnitSphere (d + 1), f x = 0 := by
  let proj : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i => x i / Real.sqrt (dotProduct x x)
  have hnorm_pos : ∀ x ∈ CubeBdry (d + 1), 0 < dotProduct x x := by
    intro x ⟨_, i₀, hi₀⟩
    have hsq : x i₀ * x i₀ = 1 := by rw [← sq, ← sq_abs, hi₀]; norm_num
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i)) ⟨i₀, Finset.mem_univ _, by linarith⟩
  have hproj_mem : ∀ x ∈ CubeBdry (d + 1), proj x ∈ UnitSphere (d + 1) := by
    intro x hx
    have hpos := hnorm_pos x hx
    have hsq : Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct x x) = dotProduct x x :=
      Real.mul_self_sqrt (le_of_lt hpos)
    change ∑ i : Fin (d + 1), proj x i * proj x i = 1
    have hpt : ∀ i : Fin (d + 1),
        proj x i * proj x i = (x i * x i) / (dotProduct x x) := fun i => by
      dsimp only [proj]
      rw [div_mul_div_comm, hsq]
    simp_rw [hpt, ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  have hproj_cont : ContinuousOn proj (CubeBdry (d + 1)) := by
    rw [continuousOn_pi]
    intro i
    refine (continuous_apply i).continuousOn.div ?_ (fun x hx => ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos x hx)))
    exact (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).mul (continuous_apply j))).continuousOn
  have hproj_ant : ∀ x ∈ CubeBdry (d + 1), proj (-x) = -proj x := by
    intro x _
    funext i
    have hdot : dotProduct (-x) (-x) = dotProduct x x := by simp [dotProduct]
    simp [proj, hdot, neg_div]
  obtain ⟨x, hx, hfx⟩ := borsuk_ulam_cube_boundary
    (hcont.comp hproj_cont hproj_mem)
    (fun y hy => by rw [Function.comp_apply, hproj_ant y hy, hant _ (hproj_mem y hy)]; rfl)
  exact ⟨proj x, hproj_mem x hx, hfx⟩

/-! ## Section 5: `ℤ₂`-Coindex, Vietoris–Rips `VR(Q_n, k)`, `GHD^n_k` Bounds, & VC Collapse -/

/-- Topological `ℤ₂`-coindex lower bound `coind_{ℤ₂}(K) ≥ d`: there exists a continuous antipodal
map from `CubeBdry (d + 1)` into the geometric realization `|K|` (represented by convex weight
vectors supported on nonempty faces of `K`). -/
def HasZ2CoindexGe {V : Type} [DecidableEq V] (K : Z2SimplicialComplex V) (d : ℕ) : Prop :=
  ∃ w : (Fin (d + 1) → ℝ) → (V → ℝ),
    ContinuousOn w (CubeBdry (d + 1)) ∧
    (∀ x ∈ CubeBdry (d + 1), ∀ v : V, w (-x) (K.inv v) = w x v) ∧
    (∀ x ∈ CubeBdry (d + 1), ∃ σ : Finset V, K.faces σ ∧ σ.Nonempty ∧ IsConvexWeightsOn σ (w x))

/-- **Topological Sign-Rank Lower Bound (`arXiv:2604.01510`, Corollary 2):**
For any partial sign matrix `A` on finite `X, Y`, `HasZ2CoindexGe (signComplex A) d` implies
`d + 1 ≤ partialSignRank A`. -/
theorem partialSignRank_ge_of_z2Coindex {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {A : PartialSignMatrix X Y} {d : ℕ} (hco : HasZ2CoindexGe (signComplex A) d) :
    d + 1 ≤ partialSignRank A := by
  by_contra hlt
  have hle : partialSignRank A ≤ d := by omega
  obtain ⟨v, hv⟩ := (hasPartialSignRankLe_iff_linearZ2OriginAvoidance A d).mp
    ((partialSignRank_le_iff A d).mp hle)
  obtain ⟨w, hw_cont, hw_ant, hw_supp⟩ := hco
  let f : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun x => signComplexEval v (w x)
  have hf_cont : ContinuousOn f (CubeBdry (d + 1)) := by
    rw [continuousOn_pi]
    intro i
    refine continuousOn_finsetSum Finset.univ fun p _ => ?_
    exact ((continuous_apply p).comp_continuousOn hw_cont).mul continuousOn_const
  have hf_ant : ∀ x ∈ CubeBdry (d + 1), f (-x) = -f x := by
    intro x hx
    funext i
    dsimp only [f, signComplexEval, Pi.neg_apply]
    have hinv_inv : ∀ p : SignedCol Y, signedColInv (signedColInv p) = p := fun ⟨y, b⟩ => by
      simp [signedColInv]
    have hbij : ∑ p : SignedCol Y, w (-x) p * (if p.2 then v p.1 i else -v p.1 i) =
        ∑ p : SignedCol Y, w (-x) (signedColInv p) *
          (if (signedColInv p).2 then v (signedColInv p).1 i else -v (signedColInv p).1 i) :=
      (Equiv.sum_comp ⟨signedColInv, signedColInv, hinv_inv, hinv_inv⟩ _).symm
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨y, b⟩ _ => ?_
    have ha := hw_ant x hx (y, b)
    change w (-x) (signedColInv (y, b)) = w x (y, b) at ha
    rw [ha]
    cases b <;> simp [signedColInv]
  obtain ⟨x, hx, hfx0⟩ := borsuk_ulam_cube_boundary hf_cont hf_ant
  obtain ⟨σ, hσf, hσne, hσw⟩ := hw_supp x hx
  exact hv σ hσf hσne (w x) hσw hfx0

/-- Bitwise complement on `{0, 1}^n`. -/
def bitNot {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i => !x i

/-- Hamming distance `d_H(x, y)` on `{0, 1}^n`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- `bitNot` is an involution. -/
theorem bitNot_involutive {n : ℕ} (x : Fin n → Bool) : bitNot (bitNot x) = x := by
  funext i; simp [bitNot]

/-- Symmetry of Hamming distance. -/
theorem hammingDist_comm {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = hammingDist y x := by
  dsimp only [hammingDist]; congr 1; ext i; simp [ne_comm]

/-- Hamming distance to the bitwise complement equals `n - d_H(x, y)`. -/
theorem hammingDist_bitNot_right {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x (bitNot y) = n - hammingDist x y := by
  dsimp only [hammingDist, bitNot]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i ≠ !y i)
      (Finset.univ.filter fun i : Fin n => x i ≠ y i) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; cases hx : x i <;> cases hy : y i <;> simp_all
  have hunion : (Finset.univ.filter fun i : Fin n => x i ≠ !y i) ∪
      (Finset.univ.filter fun i : Fin n => x i ≠ y i) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases hx : x i <;> cases hy : y i <;> decide
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
  exact Nat.eq_sub_of_add_eq hadd.symm

/-- Bitwise complement preserves Hamming distance. -/
theorem hammingDist_bitNot_both {n : ℕ} (x y : Fin n → Bool) :
    hammingDist (bitNot x) (bitNot y) = hammingDist x y := by
  dsimp only [hammingDist, bitNot]; congr 1; ext i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  dsimp only [hammingDist]
  calc (Finset.univ.filter fun i : Fin n => x i ≠ z i).card
      ≤ ((Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
          (Finset.univ.filter fun i : Fin n => y i ≠ z i)).card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hxy : x i = y i
        · exact Or.inr ⟨Finset.mem_univ _, hxy ▸ hi.2⟩
        · exact Or.inl ⟨Finset.mem_univ _, hxy⟩
    _ ≤ _ := Finset.card_union_le _ _

/-- **Gap Hamming Distance (`GHD^n_k`, `arXiv:2604.01510` Section 4):**
Partial sign matrix on `{0, 1}^n × {0, 1}^n` outputting `+1` when `d_H(x, y) ≤ k`, `-1` when
`d_H(x, y) ≥ n - k`, and `*` otherwise (well-defined for `2 * k < n`). -/
def GHD (n k : ℕ) : PartialSignMatrix (Fin n → Bool) (Fin n → Bool) :=
  fun x y => if hammingDist x y ≤ k then .pos else if n - k ≤ hammingDist x y then .neg else .star

/-- **Vietoris–Rips Complex of the Hypercube `VR(Q_n, k)` (`arXiv:2604.01510`, Def. 19):**
Free `ℤ₂`-simplicial complex on `{0, 1}^n` (`2 * k < n`) whose simplices are subsets of Hamming
diameter at most `k`, with antipodal involution `bitNot`. -/
def vrHypercube (n k : ℕ) (hkn : 2 * k < n) : Z2SimplicialComplex (Fin n → Bool) where
  inv := bitNot
  inv_involutive := bitNot_involutive
  inv_free := fun x h => by
    have h0 : 0 < n := by omega
    have := congrFun h ⟨0, h0⟩
    cases hx : x ⟨0, h0⟩ <;> simp [bitNot, hx] at this
  faces := fun σ => ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ k
  faces_downward := fun hsub hσ x hx y hy => hσ x (hsub hx) y (hsub hy)
  faces_equivariant := fun hσ x hx y hy => by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [hammingDist_bitNot_both]; exact hσ a ha b hb
  faces_free := fun hσ x hx hinv => by
    have h1 := hσ x hx (bitNot x) hinv
    have h2 : hammingDist x (bitNot x) = n := by rw [hammingDist_bitNot_right]; simp [hammingDist]
    omega

/-- **Gap Hamming Upper Bound (`arXiv:2604.01510`, Fact 16):**
For `2 * k < n`, `partialSignRank (GHD n k) ≤ 2 * k + 1` via the first `2 * k + 1` coordinates. -/
theorem ghd_partialSignRank_le {n k : ℕ} (hkn : 2 * k < n) :
    partialSignRank (GHD n k) ≤ 2 * k + 1 := by
  refine (partialSignRank_le_iff (GHD n k) (2 * k + 1)).mpr ?_
  let u : (Fin n → Bool) → Fin (2 * k + 1) → ℝ := fun x i => sgn (x ⟨i.val, by omega⟩)
  refine ⟨u, u, fun x y => ?_⟩
  let D : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter fun i : Fin (2 * k + 1) => x ⟨i.val, by omega⟩ ≠ y ⟨i.val, by omega⟩
  have hdot : dotProduct (u x) (u y) = ((2 * k + 1 : ℕ) : ℝ) - 2 * (D.card : ℝ) := by
    dsimp only [dotProduct, u]
    have hpt : ∀ i : Fin (2 * k + 1),
        sgn (x ⟨i.val, by omega⟩) * sgn (y ⟨i.val, by omega⟩) =
          1 - 2 * (if x ⟨i.val, by omega⟩ ≠ y ⟨i.val, by omega⟩ then (1 : ℝ) else 0) := fun i => by
      cases x ⟨i.val, by omega⟩ <;> cases y ⟨i.val, by omega⟩ <;> norm_num [sgn]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [D]
  have hD_le : D.card ≤ hammingDist x y := by
    let f : Fin (2 * k + 1) ↪ Fin n := Fin.castLEEmb (by omega)
    have hsub : D.map f ⊆ Finset.univ.filter fun j : Fin n => x j ≠ y j := by
      intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    simpa [Finset.card_map, hammingDist] using Finset.card_le_card hsub
  have hA_le : (2 * k + 1) - D.card ≤ n - hammingDist x y := by
    let A : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter fun i : Fin (2 * k + 1) => x ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩
    have hDA : D.card + A.card = 2 * k + 1 := by
      have hd : Disjoint D A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hu : D ∪ A = Finset.univ := by ext i; simp [D, A, ne_or_eq]
      have := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
    let f : Fin (2 * k + 1) ↪ Fin n := Fin.castLEEmb (by omega)
    have hsub : A.map f ⊆ Finset.univ.filter fun j : Fin n => x j = y j := by
      intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hcomp : (Finset.univ.filter fun j : Fin n => x j = y j).card = n - hammingDist x y := by
      have hd : Disjoint (Finset.univ.filter fun j : Fin n => x j ≠ y j)
          (Finset.univ.filter fun j : Fin n => x j = y j) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hu : (Finset.univ.filter fun j : Fin n => x j ≠ y j) ∪
          (Finset.univ.filter fun j : Fin n => x j = y j) = Finset.univ := by
        ext j; simp [ne_or_eq]
      have := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at this
      dsimp only [hammingDist]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_map, hcomp] at this; omega
  constructor
  · intro hp
    have hle : hammingDist x y ≤ k := by
      dsimp only [GHD] at hp
      split_ifs at hp with h1
      exact h1
    have hDr : (D.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hD_le hle)
    rw [hdot]; push_cast; linarith
  · intro hn
    have hge : n - k ≤ hammingDist x y := by
      dsimp only [GHD] at hn
      split_ifs at hn with h1 h2
      exact h2
    have hDr : ((k + 1 : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (show k + 1 ≤ D.card by omega)
    rw [hdot]; push_cast at hDr ⊢; linarith

/-- **Vietoris–Rips to `GHD` Coindex Reduction (`arXiv:2604.01510`, Lemma 20):**
For `2 * k < n`, `HasZ2CoindexGe (vrHypercube n k hkn) d` implies
`HasZ2CoindexGe (signComplex (GHD n k)) d` and hence `d + 1 ≤ partialSignRank (GHD n k)`. -/
theorem vrHypercube_coindex_le_ghd {n k d : ℕ} (hkn : 2 * k < n)
    (hco : HasZ2CoindexGe (vrHypercube n k hkn) d) :
    HasZ2CoindexGe (signComplex (GHD n k)) d ∧ d + 1 ≤ partialSignRank (GHD n k) := by
  obtain ⟨w, hw_cont, hw_ant, hw_supp⟩ := hco
  let w' : (Fin (d + 1) → ℝ) → (SignedCol (Fin n → Bool) → ℝ) := fun x p =>
    if p.2 then (1 / 2 : ℝ) * w x p.1 else (1 / 2 : ℝ) * w x (bitNot p.1)
  have hco' : HasZ2CoindexGe (signComplex (GHD n k)) d := by
    refine ⟨w', ?_, ?_, ?_⟩
    · rw [continuousOn_pi]; intro ⟨y, b⟩
      cases b <;> exact continuousOn_const.mul ((continuous_apply _).comp_continuousOn hw_cont)
    · intro x hx ⟨y, b⟩
      cases b
      · simp only [w', signComplex, signedColInv, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have h := hw_ant x hx (bitNot y)
        change w (-x) (bitNot (bitNot y)) = w x (bitNot y) at h
        rw [bitNot_involutive] at h; rw [h]
      · simp only [w', signComplex, signedColInv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have h := hw_ant x hx y
        change w (-x) (bitNot y) = w x y at h
        rw [h]
    · intro x hx
      obtain ⟨σ, hσ_vr, ⟨x₀, hx₀⟩, hnn, hsupp, hsum⟩ := hw_supp x hx
      refine ⟨rowSimplexPos (GHD n k) x₀, ⟨x₀, Or.inl (Finset.Subset.refl _)⟩,
        ⟨(x₀, true), (mem_rowSimplexPos _ _ _).mpr (Or.inl ⟨rfl, by simp [GHD, hammingDist]⟩)⟩,
        fun ⟨y, b⟩ => by cases b <;> exact mul_nonneg (by norm_num) (hnn _),
        fun ⟨y, b⟩ hnot => ?_, ?_⟩
      · cases b
        · simp only [w', Bool.false_eq_true, ↓reduceIte]
          have hnot_σ : bitNot y ∉ σ := fun hmem => by
            apply hnot; rw [mem_rowSimplexPos]; refine Or.inr ⟨rfl, ?_⟩
            have hd : hammingDist x₀ (bitNot y) ≤ k := hσ_vr x₀ hx₀ (bitNot y) hmem
            have hd2 : n ≤ hammingDist x₀ y + k := by
              have := hammingDist_bitNot_right x₀ y; omega
            have hd_not : ¬ hammingDist x₀ y ≤ k := by omega
            simp [GHD, hd_not, hd2]
          rw [hsupp _ hnot_σ, mul_zero]
        · simp only [w', ↓reduceIte]
          have hnot_σ : y ∉ σ := fun hmem => by
            apply hnot; rw [mem_rowSimplexPos]; refine Or.inl ⟨rfl, ?_⟩
            simp [GHD, hσ_vr x₀ hx₀ y hmem]
          rw [hsupp _ hnot_σ, mul_zero]
      · let embPos : (Fin n → Bool) ↪ SignedCol (Fin n → Bool) :=
          ⟨fun y => (y, true), fun _ _ h => (Prod.mk.inj h).1⟩
        let embNeg : (Fin n → Bool) ↪ SignedCol (Fin n → Bool) :=
          ⟨fun y => (bitNot y, false), fun a b h => by
            have := congrArg bitNot (Prod.mk.inj h).1
            simpa [bitNot_involutive] using this⟩
        have hembPos : ∀ y, embPos y = (y, true) := fun _ => rfl
        have hembNeg : ∀ y, embNeg y = (bitNot y, false) := fun _ => rfl
        have hpos_sub : σ.map embPos ⊆ rowSimplexPos (GHD n k) x₀ := by
          intro p hp; rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
          rw [hembPos, mem_rowSimplexPos]
          exact Or.inl ⟨rfl, by simp [GHD, hσ_vr x₀ hx₀ y hy]⟩
        have hneg_sub : σ.map embNeg ⊆ rowSimplexPos (GHD n k) x₀ := by
          intro p hp; rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
          rw [hembNeg, mem_rowSimplexPos]; refine Or.inr ⟨rfl, ?_⟩
          have hd : hammingDist x₀ y ≤ k := hσ_vr x₀ hx₀ y hy
          have hd2 : n ≤ hammingDist x₀ (bitNot y) + k := by rw [hammingDist_bitNot_right]; omega
          have hd_not : ¬ hammingDist x₀ (bitNot y) ≤ k := by omega
          simp [GHD, hd_not, hd2]
        let Spos := σ.map embPos
        let Sneg := σ.map embNeg
        have hdisj : Disjoint Spos Sneg := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hp2 with ⟨_, _, hEq⟩
          cases hEq
        rw [← Finset.sum_subset (Finset.union_subset hpos_sub hneg_sub) (fun ⟨y, b⟩ _ hnot => by
          cases b
          · dsimp only [w']; simp only [Bool.false_eq_true, ↓reduceIte]
            have hny : bitNot y ∉ σ := fun hy => hnot (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨bitNot y, hy, by rw [hembNeg, bitNot_involutive]⟩))
            rw [hsupp _ hny, mul_zero]
          · dsimp only [w']; simp only [↓reduceIte]
            have hy : y ∉ σ := fun hy => hnot (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
            rw [hsupp _ hy, mul_zero])]
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        have h1 : (∑ y ∈ σ, w' x (embPos y)) = 1 / 2 := by
          simp_rw [hembPos]
          simp only [w', ↓reduceIte, ← Finset.mul_sum, hsum, mul_one]
        have h2 : (∑ y ∈ σ, w' x (embNeg y)) = 1 / 2 := by
          simp_rw [hembNeg]
          simp only [w', Bool.false_eq_true, ↓reduceIte, bitNot_involutive, ← Finset.mul_sum,
            hsum, mul_one]
        linarith
  exact ⟨hco', partialSignRank_ge_of_z2Coindex hco'⟩

/-- **Unconditional Moment-Curve Lower Bound (`arXiv:2604.01510`, Theorem 17):**
For every `k, n` with `2 * k < n`, `HasZ2CoindexGe (vrHypercube n k hkn) k`, yielding the
unconditional two-sided bound `k + 1 ≤ partialSignRank (GHD n k) ≤ 2 * k + 1`. -/
theorem ghd_partialSignRank_two_sided {n k : ℕ} (hkn : 2 * k < n) :
    HasZ2CoindexGe (vrHypercube n k hkn) k ∧
      k + 1 ≤ partialSignRank (GHD n k) ∧ partialSignRank (GHD n k) ≤ 2 * k + 1 := by
  classical
  let evalMom : (Fin (k + 1) → ℝ) → Fin n → ℝ := fun x j =>
    ∑ r : Fin (k + 1), x r * ((j.val : ℝ) ^ r.val)
  let sets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (n - k)
  have hsets_ne : sets.Nonempty := by
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := n - k)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩
  have hS_ne : ∀ S ∈ sets, S.Nonempty := fun S hS =>
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
  let eps : (Fin (k + 1) → ℝ) → ℝ := fun x =>
    sets.sup' hsets_ne fun S =>
      if hS : S.Nonempty then S.inf' hS (fun j => |evalMom x j|) else 0
  have heps_cont : Continuous eps := by
    refine Continuous.finset_sup'_apply hsets_ne fun S hS => ?_
    have hSne := hS_ne S hS
    have heq : (fun x => if h : S.Nonempty then S.inf' h (fun j => |evalMom x j|) else 0) =
        fun x => S.inf' hSne (fun j => |evalMom x j|) := by funext x; simp [hSne]
    rw [heq]
    refine Continuous.finset_inf'_apply hSne fun j _ => continuous_abs.comp ?_
    exact continuous_finsetSum Finset.univ fun r _ => (continuous_apply r).mul continuous_const
  have heps_pos : ∀ x ∈ CubeBdry (k + 1), 0 < eps x := by
    intro x ⟨_, r₀, hr₀⟩
    let P : Polynomial ℝ := ∑ r : Fin (k + 1), Polynomial.C (x r) * Polynomial.X ^ r.val
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff : P.coeff r₀.val = x r₀ := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; have : r₀.val ≠ r.val := fun hv => hne (Fin.ext hv.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      rw [h0, Polynomial.coeff_zero] at hcoeff
      rw [← hcoeff, abs_zero] at hr₀; norm_num at hr₀
    have hP_deg : P.natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun r : Fin (k + 1) =>
        (Polynomial.C (x r) * Polynomial.X ^ r.val).natDegree) ≤ k
      rw [Finset.sup_le_iff]; intro r _
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (x r) r.val) (by omega)
    have hP_eval : ∀ j : Fin n, P.eval (j.val : ℝ) = evalMom x j := fun j => by
      simp [P, evalMom, Polynomial.eval_finsetSum]
    let Z : Finset (Fin n) := Finset.univ.filter fun j => evalMom x j = 0
    have hZ_le : Z.card ≤ k := by
      have hinj : Set.InjOn (fun j : Fin n => (j.val : ℝ)) (Z : Set (Fin n)) :=
        fun j₁ _ j₂ _ h => Fin.ext (Nat.cast_injective h)
      have hsub : Z.image (fun j : Fin n => (j.val : ℝ)) ⊆ P.roots.toFinset := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
        exact (Finset.mem_filter.mp hj).2
      calc Z.card = (Z.image (fun j : Fin n => (j.val : ℝ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ k := hP_deg
    let NZ : Finset (Fin n) := Finset.univ.filter fun j => evalMom x j ≠ 0
    have hNZ_ge : n - k ≤ NZ.card := by
      have hd : Disjoint Z NZ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hu : Z ∪ NZ = Finset.univ := by ext j; simp [Z, NZ, em]
      have := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨S, hSNZ, hSc⟩ := Finset.exists_subset_card_eq hNZ_ge
    have hS_mem : S ∈ sets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩
    have hSne : S.Nonempty := hS_ne S hS_mem
    have hinf_pos : 0 < S.inf' hSne (fun j => |evalMom x j|) := by
      rw [Finset.lt_inf'_iff]; intro j hj
      exact abs_pos.mpr (Finset.mem_filter.mp (hSNZ hj)).2
    have hle := Finset.le_sup' (f := fun T : Finset (Fin n) =>
      if hT : T.Nonempty then T.inf' hT (fun j => |evalMom x j|) else 0) hS_mem
    simp only [hSne, ↓reduceDIte] at hle
    exact lt_of_lt_of_le hinf_pos hle
  have heps_even : ∀ x, eps (-x) = eps x := fun x => by
    have hev : ∀ j, |evalMom (-x) j| = |evalMom x j| := fun j => by
      have : evalMom (-x) j = -evalMom x j := by simp [evalMom, Finset.sum_neg_distrib]
      rw [this, abs_neg]
    dsimp only [eps]; congr 1; funext S; split_ifs
    · simp_rw [hev]
    · rfl
  let phi : (Fin (k + 1) → ℝ) → Fin n → ℝ := fun x j =>
    max (-1 : ℝ) (min (1 : ℝ) (evalMom x j / eps x))
  let w : (Fin (k + 1) → ℝ) → (Fin n → Bool) → ℝ := fun x y =>
    ∏ j : Fin n, (1 + sgn (y j) * phi x j) / 2
  have hco : HasZ2CoindexGe (vrHypercube n k hkn) k := by
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [continuousOn_pi]; intro y
      refine continuousOn_finsetProd Finset.univ fun j _ => ?_
      have hdiv : ContinuousOn (fun x => evalMom x j / eps x) (CubeBdry (k + 1)) :=
        (continuous_finsetSum Finset.univ fun r _ => (continuous_apply r).mul continuous_const
          ).continuousOn.div heps_cont.continuousOn (fun x hx => ne_of_gt (heps_pos x hx))
      have hphi : ContinuousOn (fun x => phi x j) (CubeBdry (k + 1)) :=
        continuousOn_const.sup (continuousOn_const.inf hdiv)
      exact (continuousOn_const.add (continuousOn_const.mul hphi)).div_const 2
    · intro x _ y
      dsimp only [w, vrHypercube, bitNot]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hmom : evalMom (-x) j = -evalMom x j := by simp [evalMom, Finset.sum_neg_distrib]
      have hphi_neg : phi (-x) j = -phi x j := by
        dsimp only [phi]; rw [hmom, heps_even, neg_div]
        set t := evalMom x j / eps x
        rw [max_def, min_def, max_def, min_def]; split_ifs <;> linarith
      have hsgn : sgn (!y j) = -sgn (y j) := by cases y j <;> simp [sgn]
      rw [hphi_neg, hsgn]; ring
    · intro x hx
      obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' hsets_ne
        (fun T : Finset (Fin n) => if hT : T.Nonempty then T.inf' hT (fun j => |evalMom x j|) else 0)
      have hSne := hS_ne S hS_mem
      have hS_ge : ∀ j ∈ S, eps x ≤ |evalMom x j| := fun j hj => by
        have h1 : eps x = S.inf' hSne (fun i => |evalMom x i|) := by dsimp only [eps]; rw [hS_eq]; simp [hSne]
        rw [h1]; exact Finset.inf'_le _ hj
      let σ : Finset (Fin n → Bool) := Finset.univ.filter fun y =>
        ∀ j ∈ S, y j = decide (evalMom x j < 0)
      have hσ_ne : σ.Nonempty := ⟨fun j => decide (evalMom x j < 0),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
      have hσ_vr : (vrHypercube n k hkn).faces σ := by
        intro y₁ hy₁ y₂ hy₂
        have hsub : (Finset.univ.filter fun j : Fin n => y₁ j ≠ y₂ j) ⊆ Finset.univ \ S := by
          intro j hj; rw [Finset.mem_filter] at hj
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS => hj.2 ?_⟩
          rw [(Finset.mem_filter.mp hy₁).2 j hjS, (Finset.mem_filter.mp hy₂).2 j hjS]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hS_mem).2] at hcard
        dsimp only [hammingDist]; omega
      have hphi_bd : ∀ j : Fin n, -1 ≤ phi x j ∧ phi x j ≤ 1 := fun j =>
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hnn : ∀ y, 0 ≤ w x y := fun y => Finset.prod_nonneg fun j _ => by
        have := hphi_bd j; cases y j <;> simp [sgn] <;> linarith
      have hsupp : ∀ y, y ∉ σ → w x y = 0 := by
        intro y hnot
        have : ∃ j ∈ S, y j ≠ decide (evalMom x j < 0) := by
          by_contra hall; push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨j, hjS, hjne⟩ := this
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have he := heps_pos x hx
        have hge := hS_ge j hjS
        by_cases hneg : evalMom x j < 0
        · have hyf : y j = false := by
            cases hy : y j <;> simp_all
          have hdiv : evalMom x j / eps x ≤ -1 := by rw [div_le_iff₀ he]; rw [abs_of_neg hneg] at hge; linarith
          have hph : phi x j = -1 := by dsimp only [phi]; rw [min_eq_right (by linarith), max_eq_left hdiv]
          simp [hyf, sgn, hph]
        · have hyt : y j = true := by
            cases hy : y j <;> simp_all
          have hdiv : 1 ≤ evalMom x j / eps x := by
            rw [one_le_div he]; rw [abs_of_nonneg (not_lt.mp hneg)] at hge; linarith
          have hph : phi x j = 1 := by dsimp only [phi]; rw [min_eq_left hdiv, max_eq_right (by norm_num)]
          simp [hyt, sgn, hph]
      have hsum : ∑ y ∈ σ, w x y = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ σ) (fun y _ hnot => hsupp y hnot)]
        dsimp only [w]
        rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => (1 + sgn b * phi x j) / 2)]
        refine Finset.prod_eq_one fun j _ => ?_
        simp [sgn]; ring
      exact ⟨σ, hσ_vr, hσ_ne, hnn, hsupp, hsum⟩
  exact ⟨hco, (vrHypercube_coindex_le_ghd hkn hco).2, ghd_partialSignRank_le hkn⟩

/-- The `t`-face-supported `ℤ₂`-free subcomplex `VR^t(Q_n, k) ⊆ VR(Q_n, k)`
(`arXiv:2604.01510`, Section 4.3): simplices of Hamming diameter `≤ k` lying in some `t`-face
`F_{I, a}` of the `n`-cube. -/
def vrSubcomplex (n k t : ℕ) (hkn : 2 * k < n) : Z2SimplicialComplex (Fin n → Bool) where
  inv := bitNot
  inv_involutive := bitNot_involutive
  inv_free := (vrHypercube n k hkn).inv_free
  faces := fun σ => (vrHypercube n k hkn).faces σ ∧
    ∃ I : Finset (Fin n), I.card ≤ t ∧ ∃ a : Fin n → Bool, ∀ x ∈ σ, ∀ j : Fin n, j ∉ I → x j = a j
  faces_downward := fun hsub ⟨h1, I, hI, a, ha⟩ =>
    ⟨(vrHypercube n k hkn).faces_downward hsub h1, I, hI, a, fun x hx => ha x (hsub hx)⟩
  faces_equivariant := fun ⟨h1, I, hI, a, ha⟩ =>
    ⟨(vrHypercube n k hkn).faces_equivariant h1, I, hI, bitNot a, fun x hx j hj => by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      simp [bitNot, ha y hy j hj]⟩
  faces_free := fun ⟨h1, _⟩ => (vrHypercube n k hkn).faces_free h1

/-- Any `ℤ₂`-coindex witness for `vrSubcomplex n k t` transfers to `vrHypercube n k` and hence
gives `t + 1 ≤ partialSignRank (GHD n k)`. -/
theorem vrSubcomplex_coindex_le_ghd {n k t d : ℕ} (hkn : 2 * k < n)
    (hco : HasZ2CoindexGe (vrSubcomplex n k t hkn) d) :
    d + 1 ≤ partialSignRank (GHD n k) := by
  obtain ⟨w, hc, ha, hs⟩ := hco
  exact (vrHypercube_coindex_le_ghd hkn ⟨w, hc, ha, fun x hx =>
    let ⟨σ, hσ, hne, hw⟩ := hs x hx; ⟨σ, hσ.1, hne, hw⟩⟩).2

end PNP.Z2TopologicalSignRankCore
