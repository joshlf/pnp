/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Sign-Rank, Forster's Radial Isotropic Position, Paturi–Simon Equivalence, & RS10 Theorem 2.1

This module develops the sign-rank and spectral-balancing foundation for the formalization of
Alexander A. Razborov and Alexander A. Sherstov, *"The Sign-Rank of `AC⁰`"*,
*SIAM Journal on Computing* 39(5):1833–1855, 2010 (`doi:10.1137/080744037`; preliminary version
in *FOCS* 2008, `doi:10.1109/focs.2008.19`), unconditionally in Lean 4 using only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sign-Rank Basics (`Section 1`):**
   - Defines sign matrices `IsSignMatrix M` (`∀ x y, M x y = 1 ∨ M x y = -1`), Boolean sign
     matrices `sgnMatrix F`, and exact minimum sign-rank `signRank M : ℕ`.
   - Proves characterization `signRank_le_iff`, trivial upper bounds
     `signRank_le_min_card` (`≤ min |X| |Y|`), strict positivity `signRank_pos`, monotonicity under
     submatrices (`signRank_submatrix_le`), transpose invariance (`signRank_transpose`), and
     row/column sign-flip invariance (`signRank_rowColSignFlip`).

2. **Unbounded-Weight `THR ∘ Rect_s` & Paturi–Simon Equivalence (`Section 2`):**
   - Formalizes arbitrary-real-weight linear thresholds of `s` combinatorial rectangles
     `ThrOfRects X Y s` and proves `thrOfRects_signRank_le` (`signRank ≤ s + 1`).
   - Proves both directions of the Paturi–Simon (1986) characterization of unbounded-error
     private-coin communication complexity `UPP^{cc}`:
     - `paturi_simon_signRank_le_two_pow_upp`: `PrivComputesPP P F → signRank (sgnMatrix F) ≤ 2 ^ P.cost`.
     - `paturi_simon_upp_of_signRank`: any sign-rank-`r` realization (`1 ≤ r`) yields a finite
       private-coin `UPP^{cc}` protocol of cost at most `Nat.clog 2 r + 2` (so `2 ^ P.cost ≤ 8 * r`).

3. **Forster's Radial Isotropic Position Theorem & Vandermonde Perturbation (`Section 3`):**
   - Defines general position `InGeneralPosition u` for finite vector families `u : X → Fin r → ℝ`.
   - Proves Forster's Radial Isotropic Position Theorem (Forster 2002 / Barthe 1998)
     unconditionally (`forster_radial_isotropic_position`): for any `0 < r`, finite `X` with
     `r ≤ Fintype.card X`, and `u` in general position, there exists an invertible matrix
     `A : Matrix (Fin r) (Fin r) ℝ` (`A.det ≠ 0`) whose normalized images
     `û x = (A *ᵥ u x) / ‖A *ᵥ u x‖` satisfy the exact isotropic frame identity
     `∑ x, û x i * û x j = (|X| / r) * δ_{ij}`.
   - Proves `vandermonde_general_position_perturbation`: any strict sign-representation `(u, v)`
     with `r ≤ |X|` can be perturbed by an infinitesimal Vandermonde curve into general position
     while preserving every strict sign inequality `0 < M x y * ⟨u' x, v y⟩`.

4. **Forster's Spectral Lower Bound & Razborov–Sherstov Theorem 2.1 (`Section 4`):**
   - Proves Razborov–Sherstov's generalized smooth-dual lower bound (`rs10_theorem_2_1_signRank_lb`)
     for ANY sign matrix `M`, ANY real matrix `Ψ` (requiring no global sign agreement on the
     exception set `E`), ANY `γ > 0`, and `E ⊇ {(x, y) | M x y * Ψ x y < γ}`:
     `γ * |X| * |Y| / signRank M ≤ ‖Ψ‖_op * √(|X| * |Y|) + ∑_{(x,y) ∈ E} (γ + |Ψ x y|)`.
   - Derives the two-branch lower bound, the smooth-everywhere special case (`E = ∅`), Forster's
     original spectral lower bound `forster_spectral_signRank_lb` (`√(|X| |Y|) ≤ r * ‖M‖_op`), and
     the exponential Walsh–Hadamard inner-product lower bound `hadamard_ip_signRank_lb`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.RS10ForsterSignRankCore

open scoped BigOperators Matrix
open Filter Topology
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe
  paturi_simon_signRank_le_two_pow_pp)

/-! ## Section 1: Sign Matrices, Exact `signRank`, & Structural Properties -/

/-- A real matrix `M : Matrix X Y ℝ` is a sign matrix if every entry is `+1` or `-1`. -/
def IsSignMatrix {X Y : Type} (M : Matrix X Y ℝ) : Prop :=
  ∀ x y, M x y = 1 ∨ M x y = -1

/-- The `{+1, -1}` sign matrix associated with a Boolean function `F : X → Y → Bool`. -/
def sgnMatrix {X Y : Type} (F : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => sgn (F x y)

/-- Every Boolean function induces a sign matrix under `sgnMatrix`. -/
theorem isSignMatrix_sgnMatrix {X Y : Type} (F : X → Y → Bool) :
    IsSignMatrix (sgnMatrix F) := fun x y => by
  dsimp only [sgnMatrix, sgn]
  cases F x y <;> simp

/-- Every entry of a sign matrix squares to `1`. -/
theorem IsSignMatrix.sq_eq_one {X Y : Type} {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (x : X)
    (y : Y) : M x y ^ 2 = 1 := by
  rcases hM x y with h | h <;> simp [h]

/-- Every entry of a sign matrix has absolute value `1`. -/
theorem IsSignMatrix.abs_eq_one {X Y : Type} {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (x : X)
    (y : Y) : |M x y| = 1 := by
  rcases hM x y with h | h <;> simp [h]

/-- Monotonicity of `HasSignRankLe` in the dimension `r`. -/
theorem hasSignRankLe_mono {X Y : Type} {M : Matrix X Y ℝ} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : HasSignRankLe M r₁) : HasSignRankLe M r₂ := by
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

/-- Every finite sign matrix admits a trivial sign-representation of dimension `|X|`. -/
theorem hasSignRankLe_card_left {X Y : Type} [Fintype X] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : HasSignRankLe M (Fintype.card X) := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun x i => if e x = i then 1 else 0, fun y i => M (e.symm i) y, fun x y => ?_⟩
  have hdot : dotProduct (fun i : Fin (Fintype.card X) => if e x = i then (1 : ℝ) else 0)
      (fun i => M (e.symm i) y) = M x y := by
    simp [dotProduct, e.symm_apply_apply]
  rw [hdot, show M x y * M x y = M x y ^ 2 by ring, hM.sq_eq_one]
  exact zero_lt_one

/-- Every finite sign matrix admits a trivial sign-representation of dimension `|Y|`. -/
theorem hasSignRankLe_card_right {X Y : Type} [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : HasSignRankLe M (Fintype.card Y) := by
  classical
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  refine ⟨fun x j => M x (e.symm j), fun y j => if e y = j then 1 else 0, fun x y => ?_⟩
  have hdot : dotProduct (fun j : Fin (Fintype.card Y) => M x (e.symm j))
      (fun j => if e y = j then (1 : ℝ) else 0) = M x y := by
    simp [dotProduct, e.symm_apply_apply]
  rw [hdot, show M x y * M x y = M x y ^ 2 by ring, hM.sq_eq_one]
  exact zero_lt_one

/-- Every finite sign matrix has sign-rank at most `min |X| |Y|`. -/
theorem hasSignRankLe_min_card {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : HasSignRankLe M (min (Fintype.card X) (Fintype.card Y)) := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with h | h
  · rw [min_eq_left h]; exact hasSignRankLe_card_left hM
  · rw [min_eq_right h]; exact hasSignRankLe_card_right hM

/-- The exact sign-rank `rank_±(M)` of a real matrix `M`: the least natural number `r` such that
`HasSignRankLe M r` (defined via `sInf` on `ℕ`). -/
noncomputable def signRank {X Y : Type} (M : Matrix X Y ℝ) : ℕ :=
  sInf { r : ℕ | HasSignRankLe M r }

/-- For any finite sign matrix `M`, `signRank M` is attained by an actual sign-representation. -/
theorem signRank_spec {X Y : Type} [Fintype X] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    HasSignRankLe M (signRank M) :=
  Nat.sInf_mem (s := { r : ℕ | HasSignRankLe M r }) ⟨Fintype.card X, hasSignRankLe_card_left hM⟩

/-- Characterization `signRank M ≤ r ↔ HasSignRankLe M r` for finite sign matrices `M`. -/
theorem signRank_le_iff {X Y : Type} [Fintype X] {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (r : ℕ) : signRank M ≤ r ↔ HasSignRankLe M r :=
  ⟨fun hle => hasSignRankLe_mono hle (signRank_spec hM), fun hr => Nat.sInf_le hr⟩

/-- Trivial dimension upper bound `signRank M ≤ min |X| |Y|`. -/
theorem signRank_le_min_card {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : signRank M ≤ min (Fintype.card X) (Fintype.card Y) :=
  (signRank_le_iff hM _).mpr (hasSignRankLe_min_card hM)

/-- Every nonempty finite sign matrix has strictly positive sign-rank `0 < signRank M`. -/
theorem signRank_pos {X Y : Type} [Fintype X] [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : 0 < signRank M := by
  have hsp : HasSignRankLe M (signRank M) := signRank_spec hM
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨y0⟩ := ‹Nonempty Y›
  by_contra h0
  have hr0 : signRank M = 0 := Nat.eq_zero_of_not_pos h0
  rw [hr0] at hsp
  obtain ⟨u, v, huv⟩ := hsp
  have hlt := huv x0 y0
  simp [dotProduct] at hlt

/-- Submatrix monotonicity for `HasSignRankLe`. -/
theorem hasSignRankLe_submatrix {X Y X' Y' : Type} {M : Matrix X Y ℝ} {r : ℕ}
    (f : X' → X) (g : Y' → Y) (h : HasSignRankLe M r) :
    HasSignRankLe (M.submatrix f g) r := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨fun x' => u (f x'), fun y' => v (g y'), fun x' y' => huv (f x') (g y')⟩

/-- Submatrix monotonicity for `signRank`: any submatrix has sign-rank at most that of `M`. -/
theorem signRank_submatrix_le {X Y X' Y' : Type} [Fintype X] [Fintype X']
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (f : X' → X) (g : Y' → Y) :
    signRank (M.submatrix f g) ≤ signRank M := by
  have hsub : IsSignMatrix (M.submatrix f g) := fun x' y' => hM (f x') (g y')
  exact (signRank_le_iff hsub _).mpr (hasSignRankLe_submatrix f g (signRank_spec hM))

/-- Transpose invariance of `HasSignRankLe`. -/
theorem hasSignRankLe_transpose {X Y : Type} {M : Matrix X Y ℝ} {r : ℕ} :
    HasSignRankLe Mᵀ r ↔ HasSignRankLe M r := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨v, u, fun x y => by simpa [Matrix.transpose_apply, dotProduct_comm] using huv y x⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨v, u, fun y x => by simpa [Matrix.transpose_apply, dotProduct_comm] using huv x y⟩

/-- Transpose invariance of `signRank`. -/
theorem signRank_transpose {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : signRank Mᵀ = signRank M := by
  have hMt : IsSignMatrix Mᵀ := fun y x => hM x y
  apply le_antisymm
  · exact (signRank_le_iff hMt _).mpr (hasSignRankLe_transpose.mpr (signRank_spec hM))
  · exact (signRank_le_iff hM _).mpr (hasSignRankLe_transpose.mp (signRank_spec hMt))

/-- Row/column sign-flip invariance of `signRank`. -/
theorem signRank_rowColSignFlip {X Y : Type} [Fintype X] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (a : X → ℝ) (b : Y → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ y, b y = 1 ∨ b y = -1) :
    signRank (Matrix.of fun x y => a x * b y * M x y) = signRank M := by
  let M' : Matrix X Y ℝ := Matrix.of fun x y => a x * b y * M x y
  have hM' : IsSignMatrix M' := fun x y => by
    dsimp only [M', Matrix.of_apply]
    rcases ha x with h1 | h1 <;> rcases hb y with h2 | h2 <;> rcases hM x y with h3 | h3 <;>
      simp [h1, h2, h3]
  have hasq : ∀ x, a x ^ 2 = 1 := fun x => by rcases ha x with h | h <;> simp [h]
  have hbsq : ∀ y, b y ^ 2 = 1 := fun y => by rcases hb y with h | h <;> simp [h]
  have hiff : ∀ r, HasSignRankLe M' r ↔ HasSignRankLe M r := fun r => by
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨fun x => a x • u x, fun y => b y • v y, fun x y => ?_⟩
      have h1 := huv x y
      dsimp only [M', Matrix.of_apply] at h1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have heq : M x y * (a x * (b y * dotProduct (u x) (v y))) =
          a x * b y * M x y * dotProduct (u x) (v y) := by ring
      rwa [heq]
    · rintro ⟨u, v, huv⟩
      refine ⟨fun x => a x • u x, fun y => b y • v y, fun x y => ?_⟩
      have h1 := huv x y
      dsimp only [M', Matrix.of_apply]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have heq : a x * b y * M x y * (a x * (b y * dotProduct (u x) (v y))) =
          (a x ^ 2) * (b y ^ 2) * (M x y * dotProduct (u x) (v y)) := by ring
      rw [heq, hasq x, hbsq y, one_mul, one_mul]
      exact h1
  apply le_antisymm
  · exact (signRank_le_iff hM' _).mpr ((hiff _).mpr (signRank_spec hM))
  · exact (signRank_le_iff hM _).mpr ((hiff _).mp (signRank_spec hM'))

/-! ## Section 2: Unbounded-Weight `THR ∘ Rect_s` & Paturi–Simon Equivalence (`UPP^{cc}`) -/

/-- An unbounded-real-weight linear threshold of `s` combinatorial rectangles on `X × Y`:
`eval x y = true` iff `θ ≤ ∑_{i < s} w_i · [A_i(x) ∧ B_i(y)]`. -/
structure ThrOfRects (X Y : Type) (s : ℕ) where
  -- Left indicator of each combinatorial rectangle.
  A : Fin s → X → Bool
  -- Right indicator of each combinatorial rectangle.
  B : Fin s → Y → Bool
  -- Arbitrary real weights of the top threshold gate.
  w : Fin s → ℝ
  -- Real threshold of the top gate.
  θ : ℝ

/-- The real linear form evaluated by a `ThrOfRects` circuit on `(x, y)`. -/
def ThrOfRects.linForm {X Y : Type} {s : ℕ} (C : ThrOfRects X Y s) (x : X) (y : Y) : ℝ :=
  ∑ i : Fin s, C.w i * (if C.A i x && C.B i y then (1 : ℝ) else 0)

/-- Boolean output of a `ThrOfRects` circuit on `(x, y)`. -/
noncomputable def ThrOfRects.eval {X Y : Type} {s : ℕ} (C : ThrOfRects X Y s) (x : X) (y : Y) :
    Bool := by
  classical
  exact decide (C.θ ≤ C.linForm x y)

/-- A `ThrOfRects` circuit computes `F : X → Y → Bool` when its output agrees with `F` everywhere. -/
def ThrOfRects.Computes {X Y : Type} {s : ℕ} (C : ThrOfRects X Y s) (F : X → Y → Bool) : Prop :=
  ∀ x y, C.eval x y = F x y

/-- **Unbounded-Weight `THR ∘ Rect_s` Sign-Rank Upper Bound (`thrOfRects_signRank_le`):**
Any Boolean function `F : X → Y → Bool` on finite `X × Y` computed by a real-weighted threshold of
`s` combinatorial rectangles satisfies `signRank (sgnMatrix F) ≤ s + 1`. -/
theorem thrOfRects_signRank_le {X Y : Type} [Fintype X] [Fintype Y] {s : ℕ}
    (C : ThrOfRects X Y s) (F : X → Y → Bool) (hC : C.Computes F) :
    signRank (sgnMatrix F) ≤ s + 1 := by
  classical
  let below : Finset (X × Y) := Finset.univ.filter fun p => C.linForm p.1 p.2 < C.θ
  let δ : ℝ :=
    if hne : below.Nonempty then
      (below.inf' hne fun p => C.θ - C.linForm p.1 p.2) / 2
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · refine half_pos ?_
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hlt : C.linForm p.1 p.2 < C.θ := (Finset.mem_filter.mp hp).2
      linarith
    · exact zero_lt_one
  have hδ_lt : ∀ p : X × Y, C.linForm p.1 p.2 < C.θ → δ < C.θ - C.linForm p.1 p.2 := by
    intro p hp
    have hmem : p ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hne : below.Nonempty := ⟨p, hmem⟩
    have hle : below.inf' hne (fun q => C.θ - C.linForm q.1 q.2) ≤ C.θ - C.linForm p.1 p.2 :=
      Finset.inf'_le _ hmem
    have hpos : 0 < below.inf' hne (fun q => C.θ - C.linForm q.1 q.2) := by
      rw [Finset.lt_inf'_iff]
      intro q hq
      have hq' : C.linForm q.1 q.2 < C.θ := (Finset.mem_filter.mp hq).2
      linarith
    dsimp only [δ]
    simp only [hne, ↓reduceDIte]
    linarith
  let θ' : ℝ := C.θ - δ
  have hstrict : ∀ x y, 0 < sgn (F x y) * (θ' - C.linForm x y) := by
    intro x y
    have hev : C.eval x y = F x y := hC x y
    dsimp only [ThrOfRects.eval] at hev
    by_cases hge : C.θ ≤ C.linForm x y
    · have hFt : F x y = true := by rw [← hev]; simp [hge]
      rw [hFt, sgn, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      dsimp only [θ']
      linarith
    · have hlt : C.linForm x y < C.θ := lt_of_not_ge hge
      have hFf : F x y = false := by rw [← hev]; simp [hge]
      rw [hFf, sgn, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), one_mul]
      dsimp only [θ']
      linarith [hδ_lt (x, y) hlt]
  refine (signRank_le_iff (isSignMatrix_sgnMatrix F) (s + 1)).mpr ?_
  let u : X → Fin (s + 1) → ℝ := fun x k =>
    if hk : k.val < s then -(C.w ⟨k.val, hk⟩ * (if C.A ⟨k.val, hk⟩ x then (1 : ℝ) else 0))
    else θ'
  let v : Y → Fin (s + 1) → ℝ := fun y k =>
    if hk : k.val < s then (if C.B ⟨k.val, hk⟩ y then (1 : ℝ) else 0) else 1
  refine ⟨u, v, fun x y => ?_⟩
  have hdot : dotProduct (u x) (v y) = θ' - C.linForm x y := by
    dsimp only [dotProduct]
    rw [Fin.sum_univ_castSucc]
    have hlast : u x (Fin.last s) * v y (Fin.last s) = θ' := by
      simp [u, v]
    have hfront : (∑ i : Fin s, u x i.castSucc * v y i.castSucc) = -C.linForm x y := by
      dsimp only [ThrOfRects.linForm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, v, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
      by_cases hA : C.A i x = true <;> by_cases hB : C.B i y = true <;> simp [hA, hB]
    rw [hlast, hfront]
    ring
  rw [hdot]
  exact hstrict x y

/-- **Paturi–Simon Lower Bound Direction (`paturi_simon_signRank_le_two_pow_upp`):**
Any private-coin `UPP^{cc}` (`PP^{cc}`) protocol of cost `c` computing `F` satisfies
`signRank (sgnMatrix F) ≤ 2 ^ c`. -/
theorem paturi_simon_signRank_le_two_pow_upp {X Y : Type} [Fintype X] (F : X → Y → Bool)
    (P : PrivRandProtocol X Y Bool) (hP : PrivComputesPP P F) :
    signRank (sgnMatrix F) ≤ 2 ^ P.cost :=
  (signRank_le_iff (isSignMatrix_sgnMatrix F) (2 ^ P.cost)).mpr
    (paturi_simon_signRank_le_two_pow_pp F P hP)

/-- Helper protocol in which Alice transmits the low `b` bits of `msg x : ℕ` (least-significant bit
first) and then continues with `cont (msg x % 2 ^ b)`. -/
private def aliceSendBits {X Y α : Type} :
    (b : ℕ) → (X → ℕ) → (ℕ → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | b + 1, msg, cont =>
      .alice (fun x => decide (msg x % 2 = 1))
        (aliceSendBits b (fun x => msg x / 2) (fun m => cont (2 * m)))
        (aliceSendBits b (fun x => msg x / 2) (fun m => cont (2 * m + 1)))

private theorem aliceSendBits_eval {X Y α : Type} :
    ∀ (b : ℕ) (msg : X → ℕ) (cont : ℕ → DetCommProtocol X Y α) (x : X) (y : Y),
      (aliceSendBits b msg cont).eval x y = (cont (msg x % 2 ^ b)).eval x y
  | 0, _, _, _, _ => by simp [aliceSendBits, Nat.mod_one]
  | b + 1, msg, cont, x, y => by
      dsimp only [aliceSendBits, DetCommProtocol.eval]
      have hmod_div : msg x % 2 ^ (b + 1) = 2 * ((msg x / 2) % 2 ^ b) + msg x % 2 := by
        have h1 : msg x = 2 * (msg x / 2) + msg x % 2 := (Nat.div_add_mod (msg x) 2).symm
        have h2 : msg x / 2 = 2 ^ b * ((msg x / 2) / 2 ^ b) + (msg x / 2) % 2 ^ b :=
          (Nat.div_add_mod (msg x / 2) (2 ^ b)).symm
        have h3 : msg x = 2 ^ (b + 1) * ((msg x / 2) / 2 ^ b) +
            (2 * ((msg x / 2) % 2 ^ b) + msg x % 2) := by
          rw [pow_succ']; linarith
        have hlt : 2 * ((msg x / 2) % 2 ^ b) + msg x % 2 < 2 ^ (b + 1) := by
          have hm1 : (msg x / 2) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
          have hm2 : msg x % 2 < 2 := Nat.mod_lt _ (by norm_num)
          rw [pow_succ']; omega
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      by_cases hodd : msg x % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        rw [aliceSendBits_eval b, hmod_div, hodd]
      · have hev : msg x % 2 = 0 := by omega
        simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_eval b, hmod_div, hev, Nat.add_zero]

private theorem aliceSendBits_ccCost_le {X Y α : Type} :
    ∀ (b : ℕ) (msg : X → ℕ) (cont : ℕ → DetCommProtocol X Y α) (k : ℕ),
      (∀ m, (cont m).ccCost ≤ k) → (aliceSendBits b msg cont).ccCost ≤ b + k
  | 0, _, cont, k, hk => by simpa [aliceSendBits] using hk 0
  | b + 1, msg, cont, k, hk => by
      dsimp only [aliceSendBits, DetCommProtocol.ccCost]
      have hl := aliceSendBits_ccCost_le b (fun x => msg x / 2) (fun m => cont (2 * m)) k
        (fun m => hk (2 * m))
      have hr := aliceSendBits_ccCost_le b (fun x => msg x / 2) (fun m => cont (2 * m + 1)) k
        (fun m => hk (2 * m + 1))
      omega

/-- Cumulative-bucket sampler by recursion on `k ≤ r`: finds the unique index `i` whose
interval `[prefix(i), prefix(i) + c i)` contains `s`. -/
private def bucketFind {r : ℕ} (hr : 0 < r) (c : Fin r → ℕ) : ℕ → ℕ → Fin r
  | 0, _ => ⟨0, hr⟩
  | k + 1, s =>
      if hk : k < r then
        if s < c ⟨k, hk⟩ then ⟨k, hk⟩ else bucketFind hr c k (s - c ⟨k, hk⟩)
      else bucketFind hr c k s

private theorem bucketFind_count {r : ℕ} (hr : 0 < r) (c : Fin r → ℕ) :
    ∀ (m : ℕ), m ≤ r → ∀ (i : Fin r), i.val < m →
      ((Finset.range (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), c j)).filter
        fun s => bucketFind hr c m s = i).card = c i := by
  intro m
  induction m with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
      intro hkr i hik
      have hk : k < r := Nat.lt_of_succ_le hkr
      let S_k := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), c j
      have hsum_succ :
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k + 1), c j) =
            c ⟨k, hk⟩ + S_k := by
        have hfilt : (Finset.univ.filter fun j : Fin r => j.val < k + 1) =
            insert (⟨k, hk⟩ : Fin r) (Finset.univ.filter fun j : Fin r => j.val < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert]
        simp
      rw [hsum_succ]
      by_cases heq : i.val = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hi_eq
        have hfilt_eq :
            ((Finset.range (c ⟨k, hk⟩ + S_k)).filter
              fun s => bucketFind hr c (k + 1) s = ⟨k, hk⟩) = Finset.range (c ⟨k, hk⟩) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, hbf⟩
            dsimp only [bucketFind] at hbf
            simp only [hk, ↓reduceDIte] at hbf
            by_contra hge
            simp only [hge, ↓reduceIte] at hbf
            have hlt_prev : ∀ (m' : ℕ) (t : ℕ), 0 < m' → (bucketFind hr c m' t).val < m' := by
              intro m'
              induction m' with
              | zero => intro _ h0; exact absurd h0 (lt_irrefl 0)
              | succ p ihp =>
                  intro t _
                  dsimp only [bucketFind]
                  split_ifs with hp1 hp2
                  · exact Nat.lt_succ_self p
                  · cases p with
                    | zero => simp [bucketFind]
                    | succ q => exact Nat.lt_succ_of_lt (ihp _ (Nat.succ_pos q))
                  · cases p with
                    | zero => simp [bucketFind]
                    | succ q => exact Nat.lt_succ_of_lt (ihp _ (Nat.succ_pos q))
            cases k with
            | zero =>
                -- Wait: if k = 0, then S_0 = 0 so s < c 0 anyway!
                dsimp only [S_k] at *
                have hS0 : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < 0), c j) = 0 := by
                  simp
                omega
            | succ p =>
                have hlt := hlt_prev (p + 1) (s - c ⟨p + 1, hk⟩) (Nat.succ_pos p)
                rw [hbf] at hlt
                exact lt_irrefl _ hlt
          · intro hs
            refine ⟨by omega, ?_⟩
            dsimp only [bucketFind]
            simp only [hk, ↓reduceDIte, hs, ↓reduceIte]
        rw [hfilt_eq, Finset.card_range]
      · have hi_lt : i.val < k := by omega
        have hbij :
            ((Finset.range (c ⟨k, hk⟩ + S_k)).filter
              fun s => bucketFind hr c (k + 1) s = i).card =
            ((Finset.range S_k).filter fun t => bucketFind hr c k t = i).card := by
          refine Finset.card_bij (fun s _ => s - c ⟨k, hk⟩) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
            obtain ⟨hs_lt, hbf⟩ := hs
            dsimp only [bucketFind] at hbf
            simp only [hk, ↓reduceDIte] at hbf
            have hge : ¬ s < c ⟨k, hk⟩ := fun hlt => by
              simp only [hlt, ↓reduceIte] at hbf
              exact heq (congrArg Fin.val hbf.symm)
            simp only [hge, ↓reduceIte] at hbf
            exact ⟨by omega, hbf⟩
          · intro s₁ hs₁ s₂ hs₂ heq'
            simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
            have hge1 : ¬ s₁ < c ⟨k, hk⟩ := fun hlt => by
              have hbf := hs₁.2; dsimp only [bucketFind] at hbf
              simp only [hk, ↓reduceDIte, hlt, ↓reduceIte] at hbf; exact heq (congrArg Fin.val hbf.symm)
            have hge2 : ¬ s₂ < c ⟨k, hk⟩ := fun hlt => by
              have hbf := hs₂.2; dsimp only [bucketFind] at hbf
              simp only [hk, ↓reduceDIte, hlt, ↓reduceIte] at hbf; exact heq (congrArg Fin.val hbf.symm)
            omega
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            refine ⟨t + c ⟨k, hk⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ?_⟩), by omega⟩
            dsimp only [bucketFind]
            have hng : ¬ t + c ⟨k, hk⟩ < c ⟨k, hk⟩ := by omega
            simp only [hk, ↓reduceDIte, hng, ↓reduceIte, Nat.add_sub_cancel]
            exact ht.2
        rw [hbij]
        exact ih (Nat.le_of_lt hk) i hi_lt

/-- **Paturi–Simon Upper Bound Direction (`paturi_simon_upp_of_signRank`):**
If `F : X → Y → Bool` on finite nonempty `X, Y` has sign-rank at most `r` (`1 ≤ r`), then there
exists a finite private-coin `UPP^{cc}` protocol `P : PrivRandProtocol X Y Bool` computing `F`
with communication cost `P.cost ≤ Nat.clog 2 r + 2` (and hence `2 ^ P.cost ≤ 8 * r`). -/
theorem paturi_simon_upp_of_signRank {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (F : X → Y → Bool) {r : ℕ} (hr : 1 ≤ r) (hsr : HasSignRankLe (sgnMatrix F) r) :
    ∃ P : PrivRandProtocol X Y Bool,
      PrivComputesPP P F ∧ P.cost ≤ Nat.clog 2 r + 2 ∧ 2 ^ P.cost ≤ 8 * r := by
  classical
  obtain ⟨u, v, huv⟩ := hsr
  have hr_pos : 0 < r := hr
  -- Normalize `u x` to ℓ₁-norm `1` and `v y` to ℓ∞-norm `≤ 1/2`.
  have hu_l1_pos : ∀ x : X, 0 < ∑ i : Fin r, |u x i| := by
    intro x
    obtain ⟨y0⟩ := ‹Nonempty Y›
    have hne : u x ≠ 0 := fun h0 => by
      have h := huv x y0; rw [h0, zero_dotProduct, mul_zero] at h; exact lt_irrefl 0 h
    obtain ⟨i0, hi0⟩ : ∃ i : Fin r, u x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact lt_of_lt_of_le (abs_pos.mpr hi0)
      (Finset.single_le_sum (fun i _ => abs_nonneg (u x i)) (Finset.mem_univ i0))
  have hv_l1_pos : ∀ y : Y, 0 < ∑ i : Fin r, |v y i| := by
    intro y
    obtain ⟨x0⟩ := ‹Nonempty X›
    have hne : v y ≠ 0 := fun h0 => by
      have h := huv x0 y; rw [h0, dotProduct_zero, mul_zero] at h; exact lt_irrefl 0 h
    obtain ⟨i0, hi0⟩ : ∃ i : Fin r, v y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact lt_of_lt_of_le (abs_pos.mpr hi0)
      (Finset.single_le_sum (fun i _ => abs_nonneg (v y i)) (Finset.mem_univ i0))
  let u' : X → Fin r → ℝ := fun x i => u x i / (∑ j : Fin r, |u x j|)
  let v' : Y → Fin r → ℝ := fun y i => v y i / (2 * ∑ j : Fin r, |v y j|)
  have hu'_l1 : ∀ x : X, (∑ i : Fin r, |u' x i|) = 1 := fun x => by
    have hp := hu_l1_pos x
    have hterm : ∀ i : Fin r, |u' x i| = |u x i| / (∑ j : Fin r, |u x j|) := fun i => by
      dsimp only [u']; rw [abs_div, abs_of_pos hp]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self (ne_of_gt hp)
  have hv'_le : ∀ y i, |v' y i| ≤ 1 / 2 := fun y i => by
    have hp := hv_l1_pos y
    dsimp only [v']
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ∑ j : Fin r, |v y j|)]
    have hle : |v y i| ≤ ∑ j : Fin r, |v y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v y j)) (Finset.mem_univ i)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have huv' : ∀ x y, 0 < sgn (F x y) * dotProduct (u' x) (v' y) := fun x y => by
    have hdot : dotProduct (u' x) (v' y) =
        dotProduct (u x) (v y) / ((∑ j : Fin r, |u x j|) * (2 * ∑ j : Fin r, |v y j|)) := by
      dsimp only [dotProduct, u', v']
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdot, ← mul_div_assoc]
    exact div_pos (huv x y) (mul_pos (hu_l1_pos x) (mul_pos (by norm_num) (hv_l1_pos y)))
  -- Minimum margin over finite `X × Y`.
  have hXY_ne : (Finset.univ : Finset (X × Y)).Nonempty :=
    ⟨(Classical.arbitrary X, Classical.arbitrary Y), Finset.mem_univ _⟩
  let m0 : ℝ := Finset.univ.inf' hXY_ne fun p => sgn (F p.1 p.2) * dotProduct (u' p.1) (v' p.2)
  have hm0_pos : 0 < m0 := (Finset.lt_inf'_iff hXY_ne).mpr fun p _ => huv' p.1 p.2
  have hm0_le : ∀ x y, m0 ≤ sgn (F x y) * dotProduct (u' x) (v' y) := fun x y =>
    Finset.inf'_le (f := fun p : X × Y => sgn (F p.1 p.2) * dotProduct (u' p.1) (v' p.2))
      (Finset.mem_univ (x, y))
  -- Choose integer precision `D` so rounding error `(2 * r + 2) / D < m0`.
  obtain ⟨D0, hD0⟩ := exists_nat_gt ((2 * (r : ℝ) + 2) / m0)
  let D : ℕ := max (D0 + 1) 1
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_big : (2 * (r : ℝ) + 2) / (D : ℝ) < m0 := by
    have h1 : (2 * (r : ℝ) + 2) / m0 < (D : ℝ) :=
      lt_of_lt_of_le hD0 (by exact_mod_cast le_trans (Nat.le_succ D0) (le_max_left _ _))
    rw [div_lt_iff₀ hD_rpos]
    rw [div_lt_iff₀ hm0_pos] at h1
    linarith
  -- Integer bucket counts `c x i` summing to `D` for each `x`.
  let c0 : X → Fin r → ℕ := fun x i => Nat.floor ((D : ℝ) * |u' x i|)
  have hc0_sum_le : ∀ x : X, (∑ i : Fin r, c0 x i) ≤ D := fun x => by
    have hle : ((∑ i : Fin r, c0 x i : ℕ) : ℝ) ≤ (D : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ i : Fin r, (c0 x i : ℝ)
          ≤ ∑ i : Fin r, (D : ℝ) * |u' x i| :=
            Finset.sum_le_sum fun i _ => Nat.floor_le (by positivity)
        _ = (D : ℝ) * ∑ i : Fin r, |u' x i| := (Finset.mul_sum _ _ _).symm
        _ = (D : ℝ) := by rw [hu'_l1 x, mul_one]
    exact_mod_cast hle
  let c : X → Fin r → ℕ := fun x i =>
    if i.val = 0 then c0 x i + (D - ∑ j : Fin r, c0 x j) else c0 x i
  have hc_sum : ∀ x : X, (∑ i : Fin r, c x i) = D := fun x => by
    have hsplit : (∑ i : Fin r, c x i) =
        (∑ i : Fin r, c0 x i) + (D - ∑ j : Fin r, c0 x j) := by
      let z0 : Fin r := ⟨0, hr_pos⟩
      have hsub : ∀ i : Fin r, c x i = c0 x i + if i = z0 then (D - ∑ j : Fin r, c0 x j) else 0 :=
        fun i => by
          dsimp only [c, z0]
          by_cases h0 : i.val = 0
          · have hi : i = ⟨0, hr_pos⟩ := Fin.ext h0
            simp [hi]
          · have hi : i ≠ ⟨0, hr_pos⟩ := fun h => h0 (congrArg Fin.val h)
            simp [h0, hi]
      simp_rw [hsub]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit]
    exact Nat.add_sub_of_le (hc0_sum_le x)
  have hc_err : ∀ x : X, (∑ i : Fin r, |(c x i : ℝ) / (D : ℝ) - (|u' x i|)|) ≤
      2 * (r : ℝ) / (D : ℝ) := by
    intro x
    have hrem_le : ((D - ∑ j : Fin r, c0 x j : ℕ) : ℝ) ≤ (r : ℝ) := by
      rw [Nat.cast_sub (hc0_sum_le x), Nat.cast_sum]
      have hgt : (D : ℝ) - (r : ℝ) < ∑ j : Fin r, (c0 x j : ℝ) := by
        have h1 : ∀ j : Fin r, (D : ℝ) * |u' x j| - 1 < (c0 x j : ℝ) := fun j => by
          have := Nat.lt_floor_add_one ((D : ℝ) * |u' x j|)
          dsimp only [c0]; linarith
        have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin r)))
          ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ (fun j _ => h1 j)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu'_l1 x, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
        exact hsum
      linarith
    have hterm : ∀ i : Fin r, |(c x i : ℝ) - (D : ℝ) * (|u' x i|)| ≤
        1 + if i.val = 0 then (r : ℝ) else 0 := fun i => by
      have hfl_le : (c0 x i : ℝ) ≤ (D : ℝ) * |u' x i| := Nat.floor_le (by positivity)
      have hfl_gt : (D : ℝ) * |u' x i| - 1 < (c0 x i : ℝ) := by
        have := Nat.lt_floor_add_one ((D : ℝ) * |u' x i|); dsimp only [c0]; linarith
      dsimp only [c]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Nat.cast_add]
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (D - ∑ j : Fin r, c0 x j)]
      · simp only [h0, ↓reduceIte, add_zero]
        rw [abs_le]
        constructor <;> linarith
    calc
      ∑ i : Fin r, |(c x i : ℝ) / (D : ℝ) - (|u' x i|)|
        = (∑ i : Fin r, |(c x i : ℝ) - (D : ℝ) * (|u' x i|)|) / (D : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (c x i : ℝ) / (D : ℝ) - |u' x i| =
              ((c x i : ℝ) - (D : ℝ) * |u' x i|) / (D : ℝ) by field_simp [ne_of_gt hD_rpos],
              abs_div, abs_of_pos hD_rpos]
      _ ≤ (∑ i : Fin r, (1 + if i.val = 0 then (r : ℝ) else 0)) / (D : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) (le_of_lt hD_rpos)
      _ = (2 * (r : ℝ)) / (D : ℝ) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            have h0sum : (∑ i : Fin r, if i.val = 0 then (r : ℝ) else 0) = (r : ℝ) := by
              have hrw : ∀ i : Fin r, (if i.val = 0 then (r : ℝ) else 0) =
                  if i = ⟨0, hr_pos⟩ then (r : ℝ) else 0 := fun i => by
                by_cases h0 : i.val = 0
                · have hi : i = ⟨0, hr_pos⟩ := Fin.ext h0
                  simp [hi]
                · have hne : i ≠ ⟨0, hr_pos⟩ := fun h => h0 (congrArg Fin.val h)
                  simp [h0, hne]
              simp_rw [hrw]
              rw [Finset.sum_ite_eq']
              simp
            rw [h0sum]; ring
  -- Integer Bob thresholds `b y i ∈ [0, D]` approximating `D * (1 + v' y i) / 2`.
  let b : Y → Fin r → ℕ := fun y i => Nat.floor ((D : ℝ) * ((1 + v' y i) / 2))
  have hb_le_D : ∀ y i, b y i ≤ D := fun y i => by
    have hle : (b y i : ℝ) ≤ (D : ℝ) := by
      have hv1 := (abs_le.mp (hv'_le y i)).2
      calc (b y i : ℝ) ≤ (D : ℝ) * ((1 + v' y i) / 2) :=
            Nat.floor_le (mul_nonneg (le_of_lt hD_rpos) (by linarith [(abs_le.mp (hv'_le y i)).1]))
        _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hD_rpos)
        _ = (D : ℝ) := mul_one _
    exact_mod_cast hle
  have hb_err : ∀ y i, |2 * (b y i : ℝ) / (D : ℝ) - 1 - v' y i| ≤ 2 / (D : ℝ) := fun y i => by
    have hv_lo := (abs_le.mp (hv'_le y i)).1
    have hfl_le : (b y i : ℝ) ≤ (D : ℝ) * ((1 + v' y i) / 2) :=
      Nat.floor_le (mul_nonneg (le_of_lt hD_rpos) (by linarith))
    have hfl_gt : (D : ℝ) * ((1 + v' y i) / 2) - 1 < (b y i : ℝ) := by
      have := Nat.lt_floor_add_one ((D : ℝ) * ((1 + v' y i) / 2)); dsimp only [b]; linarith
    rw [show 2 * (b y i : ℝ) / (D : ℝ) - 1 - v' y i =
      (2 * (b y i : ℝ) - (D : ℝ) * (1 + v' y i)) / (D : ℝ) by field_simp [ne_of_gt hD_rpos]; ring,
      abs_div, abs_of_pos hD_rpos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_rpos)
    rw [abs_le]
    constructor <;> linarith
  -- Construct the finite private-coin protocol on `SeedA = Fin D`, `SeedB = Fin D`.
  let kBits : ℕ := Nat.clog 2 r
  have hr_le_pow : r ≤ 2 ^ kBits := Nat.le_pow_clog (by norm_num : 1 < 2) r
  let aliceIdx : X × Fin D → Fin r := fun xa => bucketFind hr_pos (c xa.1) r xa.2.val
  let aliceSign : X × Fin D → Bool := fun xa => decide (u' xa.1 (aliceIdx xa) < 0)
  let aliceMsg : X × Fin D → ℕ := fun xa => 2 * (aliceIdx xa).val + if aliceSign xa then 1 else 0
  have haliceMsg_lt : ∀ xa, aliceMsg xa < 2 ^ (kBits + 1) := fun xa => by
    dsimp only [aliceMsg]
    have hi : (aliceIdx xa).val < r := (aliceIdx xa).isLt
    have hpow : 2 ^ (kBits + 1) = 2 * 2 ^ kBits := by rw [pow_succ']
    split_ifs <;> omega
  let bobOut : ℕ → Y × Fin D → Bool := fun m yb =>
    let idx := m / 2
    let neg := m % 2 = 1
    if hidx : idx < r then
      let hit := decide (yb.2.val < b yb.1 ⟨idx, hidx⟩)
      if neg then hit else !hit
    else false
  let runProto : DetCommProtocol (X × Fin D) (Y × Fin D) Bool :=
    aliceSendBits (kBits + 1) aliceMsg (fun m => .bob (bobOut m) (.leaf false) (.leaf true))
  let P : PrivRandProtocol X Y Bool :=
    { SeedA := Fin D
      SeedB := Fin D
      seedAFintype := inferInstance
      seedANonempty := ⟨⟨0, hD_pos⟩⟩
      seedBFintype := inferInstance
      seedBNonempty := ⟨⟨0, hD_pos⟩⟩
      run := runProto }
  have hP_cost : P.cost ≤ kBits + 2 := by
    dsimp only [PrivRandProtocol.cost, P, runProto]
    have h1 := aliceSendBits_ccCost_le (kBits + 1) aliceMsg
      (fun m => .bob (bobOut m) (.leaf false) (.leaf true)) 1
      (fun m => by simp [DetCommProtocol.ccCost])
    omega
  have hP_pow : 2 ^ P.cost ≤ 8 * r := by
    have hpow_clog : 2 ^ kBits ≤ 2 * r := by
      by_cases hr1 : r = 1
      · subst hr1; simp [kBits]
      · have hgt : 1 < r := by omega
        have hk_pos : 0 < kBits := Nat.clog_pos (by norm_num) hgt
        have hlt : 2 ^ (kBits - 1) < r := Nat.pow_pred_clog_lt_self (by norm_num) hgt
        have h2 : 2 ^ kBits = 2 * 2 ^ (kBits - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
        omega
    calc 2 ^ P.cost ≤ 2 ^ (kBits + 2) := Nat.pow_le_pow_right (by norm_num) hP_cost
      _ = 4 * 2 ^ kBits := by rw [pow_add]; ring
      _ ≤ 4 * (2 * r) := Nat.mul_le_mul_left 4 hpow_clog
      _ = 8 * r := by ring
  refine ⟨P, ?_, hP_cost, hP_pow⟩
  -- Verify `PrivComputesPP P F`.
  intro x y
  have heval : ∀ (sa sb : Fin D),
      P.run.eval (x, sa) (y, sb) =
        if aliceSign (x, sa) then decide (sb.val < b y (aliceIdx (x, sa)))
        else !decide (sb.val < b y (aliceIdx (x, sa))) := by
    intro sa sb
    dsimp only [P, runProto]
    rw [aliceSendBits_eval, Nat.mod_eq_of_lt (haliceMsg_lt (x, sa))]
    dsimp only [DetCommProtocol.eval, bobOut]
    have hdiv : aliceMsg (x, sa) / 2 = (aliceIdx (x, sa)).val := by
      dsimp only [aliceMsg]; split_ifs <;> omega
    have hmod : (aliceMsg (x, sa) % 2 = 1) ↔ aliceSign (x, sa) = true := by
      dsimp only [aliceMsg]; cases aliceSign (x, sa) <;> simp
    rw [hdiv]
    simp only [(aliceIdx (x, sa)).isLt, ↓reduceDIte]
    cases hs : aliceSign (x, sa)
    · have hmod' : ¬ (aliceMsg (x, sa) % 2 = 1) := by rw [hmod, hs]; decide
      cases decide (sb.val < b y (aliceIdx (x, sa))) <;> simp [hmod']
    · have hmod' : aliceMsg (x, sa) % 2 = 1 := hmod.mpr hs
      cases decide (sb.val < b y (aliceIdx (x, sa))) <;> simp [hmod']
  -- Convert `2 * ∑ [eval = F x y] > D^2` to `0 < sgn (F x y) * ∑_{sa, sb} sgn (eval)`.
  have hconv : ∀ o : Bool,
      (if o = F x y then (1 : ℝ) else 0) = (1 + sgn (F x y) * sgn o) / 2 := by
    intro o; cases o <;> cases F x y <;> norm_num [sgn]
  have hsum_sgn_sb : ∀ (sa : Fin D),
      (∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb))) =
        (if u' x (aliceIdx (x, sa)) < 0 then (-1 : ℝ) else 1) *
          (2 * (b y (aliceIdx (x, sa)) : ℝ) - (D : ℝ)) := by
    intro sa
    let i := aliceIdx (x, sa)
    have hb_cnt : (∑ sb : Fin D, if sb.val < b y i then (1 : ℝ) else 0) = (b y i : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun sb : Fin D => sb.val < b y i).card = b y i := by
        conv_rhs => rw [← Finset.card_range (b y i)]
        refine Finset.card_bij (fun sb _ => sb.val) ?_ ?_ ?_
        · intro sb hsb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hsb).2
        · intro s₁ _ s₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < b y i := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hk' (hb_le_D y i)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      exact_mod_cast hcard
    have hsb_term : ∀ sb : Fin D,
        sgn (P.run.eval (x, sa) (y, sb)) =
          (if u' x i < 0 then (-1 : ℝ) else 1) *
            (2 * (if sb.val < b y i then (1 : ℝ) else 0) - 1) := by
      intro sb
      rw [heval sa sb]
      dsimp only [aliceSign, i]
      by_cases hneg : u' x (aliceIdx (x, sa)) < 0
      · simp only [hneg, decide_true, ↓reduceIte]
        by_cases hlt : sb.val < b y (aliceIdx (x, sa))
        · simp only [hlt, decide_true, ↓reduceIte, sgn]; norm_num
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, sgn]; norm_num
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : sb.val < b y (aliceIdx (x, sa))
        · simp only [hlt, decide_true, ↓reduceIte, sgn]; norm_num
        · simp only [hlt, decide_false, ↓reduceIte, sgn]; norm_num
    simp_rw [hsb_term, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hb_cnt,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  -- Group `sa : Fin D` by `aliceIdx (x, sa) = i` using `bucketFind_count`.
  have hbucket_fin : ∀ i : Fin r,
      (Finset.univ.filter fun sa : Fin D => aliceIdx (x, sa) = i).card = c x i := by
    intro i
    have hsum_all : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r), c x j) = D := by
      have hfil : (Finset.univ.filter fun j : Fin r => j.val < r) = Finset.univ := by
        ext j; simp
      rw [hfil, hc_sum x]
    have hbc := bucketFind_count hr_pos (c x) r le_rfl i i.isLt
    rw [hsum_all] at hbc
    rw [← hbc]
    refine Finset.card_bij (fun sa _ => sa.val) ?_ ?_ ?_
    · intro sa hsa
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sa.isLt, (Finset.mem_filter.mp hsa).2⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      exact ⟨⟨k, Finset.mem_range.mp hk'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.2⟩, rfl⟩
  have hdouble_sum :
      (∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb))) / ((D : ℝ) * (D : ℝ)) =
        ∑ i : Fin r, ((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
          (2 * (b y i : ℝ) / (D : ℝ) - 1) := by
    simp_rw [hsum_sgn_sb]
    let g : Fin r → ℝ := fun i =>
      (if u' x i < 0 then (-1 : ℝ) else 1) * (2 * (b y i : ℝ) - (D : ℝ))
    have hfib : (∑ sa : Fin D, g (aliceIdx (x, sa))) = ∑ i : Fin r, (c x i : ℝ) * g i := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin D)))
        (t := (Finset.univ : Finset (Fin r))) (g := fun sa => aliceIdx (x, sa))
        (f := fun sa => g (aliceIdx (x, sa))) (fun _ _ => Finset.mem_univ _)
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        ∑ sa ∈ Finset.univ.filter (fun sa : Fin D => aliceIdx (x, sa) = i), g (aliceIdx (x, sa))
          = ∑ _sa ∈ Finset.univ.filter (fun sa : Fin D => aliceIdx (x, sa) = i), g i :=
            Finset.sum_congr rfl fun sa hsa => by rw [(Finset.mem_filter.mp hsa).2]
        _ = (c x i : ℝ) * g i := by rw [Finset.sum_const, nsmul_eq_mul, hbucket_fin i]
    change (∑ sa : Fin D, g (aliceIdx (x, sa))) / ((D : ℝ) * (D : ℝ)) = _
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    field_simp [ne_of_gt hD_rpos]
  -- Bound the distance between the rounded double sum and `dotProduct (u' x) (v' y)`.
  have happrox :
      |(∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb))) / ((D : ℝ) * (D : ℝ)) -
        dotProduct (u' x) (v' y)| ≤ (2 * (r : ℝ) + 2) / (D : ℝ) := by
    rw [hdouble_sum]
    dsimp only [dotProduct]
    rw [← Finset.sum_sub_distrib]
    have hsplit_i : ∀ i : Fin r,
        ((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
            (2 * (b y i : ℝ) / (D : ℝ) - 1) - u' x i * v' y i =
          ((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
            (2 * (b y i : ℝ) / (D : ℝ) - 1 - v' y i) +
          ((c x i : ℝ) / (D : ℝ) - |u' x i|) * (if u' x i < 0 then (-1 : ℝ) else 1) * v' y i := by
      intro i
      have hu_eq : |u' x i| * (if u' x i < 0 then (-1 : ℝ) else 1) = u' x i := by
        split_ifs with hneg
        · rw [abs_of_neg hneg]; ring
        · rw [abs_of_nonneg (not_lt.mp hneg)]; ring
      calc
        ((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
            (2 * (b y i : ℝ) / (D : ℝ) - 1) - u' x i * v' y i
          = ((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
              (2 * (b y i : ℝ) / (D : ℝ) - 1) -
            (|u' x i| * (if u' x i < 0 then (-1 : ℝ) else 1)) * v' y i := by rw [hu_eq]
        _ = _ := by ring
    simp_rw [hsplit_i]
    have htri : |∑ i : Fin r,
          (((c x i : ℝ) / (D : ℝ)) * (if u' x i < 0 then (-1 : ℝ) else 1) *
              (2 * (b y i : ℝ) / (D : ℝ) - 1 - v' y i) +
            ((c x i : ℝ) / (D : ℝ) - |u' x i|) * (if u' x i < 0 then (-1 : ℝ) else 1) * v' y i)| ≤
        ∑ i : Fin r,
          (((c x i : ℝ) / (D : ℝ)) * (2 / (D : ℝ)) +
            |(c x i : ℝ) / (D : ℝ) - (|u' x i|)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have habs_s : |if u' x i < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> simp
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, habs_s, mul_one, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hb_err y i) (by positivity)
      · rw [abs_mul, abs_mul, habs_s, mul_one]
        calc
          |(c x i : ℝ) / (D : ℝ) - (|u' x i|)| * |v' y i|
            ≤ |(c x i : ℝ) / (D : ℝ) - (|u' x i|)| * 1 :=
              mul_le_mul_of_nonneg_left ((hv'_le y i).trans (by norm_num)) (abs_nonneg _)
          _ = |(c x i : ℝ) / (D : ℝ) - (|u' x i|)| := mul_one _
    refine htri.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have hcsum_r : (∑ i : Fin r, (c x i : ℝ)) / (D : ℝ) = 1 := by
      rw [← Nat.cast_sum, hc_sum x, div_self (ne_of_gt hD_rpos)]
    rw [hcsum_r, one_mul]
    have := hc_err x
    linarith [show (2 * (r : ℝ) + 2) / (D : ℝ) = 2 / (D : ℝ) + 2 * (r : ℝ) / (D : ℝ) by ring]
  -- Conclude strict majority agreement `D^2 < 2 * ∑ [eval = F x y]`.
  have hsgn_pos : 0 < sgn (F x y) *
      ((∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb))) / ((D : ℝ) * (D : ℝ))) := by
    have hdiff : |sgn (F x y) *
          ((∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb))) / ((D : ℝ) * (D : ℝ))) -
        sgn (F x y) * dotProduct (u' x) (v' y)| ≤ (2 * (r : ℝ) + 2) / (D : ℝ) := by
      have habs_s : |sgn (F x y)| = 1 := (isSignMatrix_sgnMatrix F).abs_eq_one x y
      rw [← mul_sub, abs_mul, habs_s, one_mul]
      exact happrox
    have hlo := (abs_le.mp hdiff).1
    linarith [hm0_le x y, hD_big]
  have hsgn_sum_pos : 0 < sgn (F x y) *
      ∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb)) := by
    rw [← mul_div_assoc] at hsgn_pos
    exact (div_pos_iff_of_pos_right (mul_pos hD_rpos hD_rpos)).mp hsgn_pos
  have hcard_eq : ((Fintype.card P.SeedA * Fintype.card P.SeedB : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) := by
    dsimp only [P]; simp
  rw [hcard_eq]
  have hrhs : 2 * ∑ sa : P.SeedA, ∑ sb : P.SeedB,
        (if P.run.eval (x, sa) (y, sb) = F x y then (1 : ℝ) else 0) =
      (D : ℝ) * (D : ℝ) +
        sgn (F x y) * ∑ sa : Fin D, ∑ sb : Fin D, sgn (P.run.eval (x, sa) (y, sb)) := by
    simp_rw [hconv]
    dsimp only [P]
    calc
      2 * ∑ sa : Fin D, ∑ sb : Fin D, (1 + sgn (F x y) * sgn (runProto.eval (x, sa) (y, sb))) / 2
        = ∑ sa : Fin D, ∑ sb : Fin D, (1 + sgn (F x y) * sgn (runProto.eval (x, sa) (y, sb))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sa _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sb _ => by ring
      _ = (D : ℝ) * (D : ℝ) +
            sgn (F x y) * ∑ sa : Fin D, ∑ sb : Fin D, sgn (runProto.eval (x, sa) (y, sb)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hrhs]
  linarith

/-- **Paturi–Simon (1986) Exact Equivalence (`paturi_simon_exact_equivalence`):**
For every Boolean function `F : X → Y → Bool` on finite nonempty `X, Y`, private-coin `UPP^{cc}`
complexity and `log₂ (signRank (sgnMatrix F))` coincide up to an additive constant `2`. -/
theorem paturi_simon_exact_equivalence {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (F : X → Y → Bool) :
    (∀ P : PrivRandProtocol X Y Bool, PrivComputesPP P F →
      signRank (sgnMatrix F) ≤ 2 ^ P.cost) ∧
    (∃ P : PrivRandProtocol X Y Bool, PrivComputesPP P F ∧
      P.cost ≤ Nat.clog 2 (signRank (sgnMatrix F)) + 2 ∧
      2 ^ P.cost ≤ 8 * signRank (sgnMatrix F)) := by
  have hM := isSignMatrix_sgnMatrix F
  refine ⟨fun P hP => paturi_simon_signRank_le_two_pow_upp F P hP, ?_⟩
  exact paturi_simon_upp_of_signRank F (signRank_pos hM) (signRank_spec hM)

/-! ## Section 3: Forster's Radial Isotropic Position Theorem & Vandermonde Perturbation -/

/-- A finite family `u : X → Fin r → ℝ` is in **general position** if every subset of size at most
`r` is linearly independent over `ℝ`. -/
def InGeneralPosition {X : Type} {r : ℕ} (u : X → Fin r → ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ r → LinearIndependent ℝ (fun x : S => u x.1)

/-- In general position (`r > 0`), every vector `u x` is nonzero. -/
theorem InGeneralPosition.ne_zero {X : Type} {r : ℕ} (hr : 0 < r) {u : X → Fin r → ℝ}
    (hgp : InGeneralPosition u) (x : X) : u x ≠ 0 := by
  have hli := hgp {x} (by simpa using Nat.succ_le_of_lt hr)
  exact hli.ne_zero ⟨x, Finset.mem_singleton_self x⟩

/-- In general position, at most `dim W` vectors from `u` can lie in any proper subspace `W` of
dimension `< r`. -/
theorem InGeneralPosition.card_mem_submodule_le {X : Type} [Fintype X] {r : ℕ}
    {u : X → Fin r → ℝ} (hgp : InGeneralPosition u) (W : Submodule ℝ (Fin r → ℝ))
    [DecidablePred fun x : X => u x ∈ W] (hW : Module.finrank ℝ W < r) :
    (Finset.univ.filter fun x : X => u x ∈ W).card ≤ Module.finrank ℝ W := by
  classical
  let S : Finset X := Finset.univ.filter fun x : X => u x ∈ W
  by_contra hgt
  have hge : Module.finrank ℝ W + 1 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge hgt)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTle : T.card ≤ r := by omega
  have hli : LinearIndependent ℝ (fun x : T => u x.1) := hgp T hTle
  have hmem : ∀ x : T, u x.1 ∈ W := fun x => (Finset.mem_filter.mp (hTS x.2)).2
  let f : T → W := fun x => ⟨u x.1, hmem x⟩
  have hliW : LinearIndependent ℝ f := by
    refine hli.of_comp W.subtype
  have hcard_le : Fintype.card T ≤ Module.finrank ℝ W := hliW.fintype_card_le_finrank
  rw [Fintype.card_coe, hTcard] at hcard_le
  omega

/-- Squared Frobenius norm of a square real matrix `A : Matrix (Fin r) (Fin r) ℝ`. -/
private def frobNormSq (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, A i j ^ 2

/-- The Frobenius unit sphere `{A | ‖A‖_F² = 1}` in `Matrix (Fin r) (Fin r) ℝ`. -/
private def frobSphere (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  { A | frobNormSq r A = 1 }

private theorem frobNormSq_eq_zero_iff {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    frobNormSq r A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (A a b))).mp h0 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (A i b))).mp h1 j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h2
  · rintro rfl; simp [frobNormSq]

private theorem isCompact_frobSphere (r : ℕ) : IsCompact (frobSphere r) := by
  have hcont : Continuous (frobNormSq r) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2
  have hclosed : IsClosed (frobSphere r) := isClosed_eq hcont continuous_const
  have hsub : frobSphere r ⊆
      Set.pi Set.univ fun _ : Fin r => Set.pi Set.univ fun _ : Fin r => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have hsq : A i j ^ 2 ≤ 1 := by
      have h1 : A i j ^ 2 ≤ ∑ b : Fin r, A i b ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg (A i b)) (Finset.mem_univ j)
      have h2 : (∑ b : Fin r, A i b ^ 2) ≤ frobNormSq r A :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (A a b))
          (Finset.mem_univ i)
      exact h1.trans (h2.trans (le_of_eq hA))
    exact abs_le.mp (by nlinarith [sq_abs (A i j), abs_nonneg (A i j)])
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hclosed hsub

-- Forster's scale-invariant variational functional `|det A|^{2 |X|} / (∏_x ‖A u_x‖²)^r`.
private noncomputable def forsterRatio {X : Type} [Fintype X] (r : ℕ) (u : X → Fin r → ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  |A.det| ^ (2 * Fintype.card X) / (∏ x : X, dotProduct (A *ᵥ u x) (A *ᵥ u x)) ^ r

private theorem dotProduct_self_eq_zero {r : ℕ} {w : Fin r → ℝ} :
    dotProduct w w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    ext i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j))).mp h0 i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h1
  · rintro rfl; simp [dotProduct]

private theorem normalize_dotProduct_eq_one {r : ℕ} {w : Fin r → ℝ} (hw : w ≠ 0) :
    dotProduct ((Real.sqrt (dotProduct w w))⁻¹ • w) ((Real.sqrt (dotProduct w w))⁻¹ • w) = 1 := by
  have hpos : 0 < dotProduct w w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun h0 => hw (dotProduct_self_eq_zero.mp h0.symm))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsq : Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct w w) = dotProduct w w :=
    Real.mul_self_sqrt (le_of_lt hpos)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
  linarith

private theorem abs_dotProduct_le_one {r : ℕ} {a b : Fin r → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) : |dotProduct a b| ≤ 1 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
    (fun i => |a i|) (fun i => |b i|)
  have ha' : (∑ i : Fin r, |a i| ^ 2) = 1 := by
    simpa [dotProduct, sq, sq_abs] using ha
  have hb' : (∑ i : Fin r, |b i| ^ 2) = 1 := by
    simpa [dotProduct, sq, sq_abs] using hb
  rw [ha', hb', Real.sqrt_one, mul_one] at hcs
  calc |dotProduct a b|
      ≤ ∑ i : Fin r, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, |a i| * |b i| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ 1 := hcs

private theorem exists_descending_perm {r : ℕ} (f : Fin r → ℝ) :
    ∃ σ : Equiv.Perm (Fin r), Antitone (f ∘ σ) := by
  let g : Fin r → ℝᵒᵈ := fun i => OrderDual.toDual (f i)
  refine ⟨Tuple.sort g, fun i j hij => ?_⟩
  exact Tuple.monotone_sort g hij

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgs : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgs hfs (le_trans hfa hga)

/-- Helper: product of `r` factors `(λ_k / λ_{k-1})^{S_k}` telescopes to `∏_i λ_i^{e_i}` when
`S_k = ∑_{i ≥ k} e_i` and `S_0 = 0`, and is bounded by `λ_{r-1} / λ_0` when every `S_k ≥ 1` (`k ≥ 1`)
and `0 < λ_{r-1} ≤ ... ≤ λ_0`. -/
private theorem abel_prod_bound {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → ℝ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_anti : Antitone lam)
    (m : Fin r → ℕ) (Xcard : ℕ) (hsum_m : (∑ i : Fin r, m i) = Xcard)
    (htail : ∀ k : Fin r, 0 < k.val →
      r * (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) + 1 ≤
        (r - k.val) * Xcard) :
    (∏ i : Fin r, lam i) ^ Xcard / (∏ i : Fin r, lam i ^ m i) ^ r ≤
      lam ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ / lam ⟨0, hr⟩ := by
  -- Prove by induction on the telescoping step `k` via exact integer powers `zpow`.
  let S : ℕ → ℤ := fun k =>
    ((r - k : ℕ) : ℤ) * (Xcard : ℤ) - (r : ℤ) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i.val), m i : ℕ) : ℤ)
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    have hfil : (Finset.univ.filter fun i : Fin r => 0 ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [Nat.sub_zero, hfil, hsum_m]; ring
  have hSr : S r = 0 := by
    dsimp only [S]
    have hfil : (Finset.univ.filter fun i : Fin r => r ≤ i.val) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact not_le.mpr i.isLt
    rw [Nat.sub_self, hfil, Finset.sum_empty]; simp
  have hS_step : ∀ k : Fin r, S k.val - S (k.val + 1) = (Xcard : ℤ) - (r : ℤ) * (m k : ℤ) := by
    intro k
    dsimp only [S]
    have hsub : r - k.val = (r - (k.val + 1)) + 1 := by omega
    have hfil : (Finset.univ.filter fun i : Fin r => k.val ≤ i.val) =
        insert k (Finset.univ.filter fun i : Fin r => k.val + 1 ≤ i.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsub, hfil, Finset.sum_insert (by simp)]
    push_cast; ring
  have hS_pos : ∀ k : Fin r, 0 < k.val → (1 : ℤ) ≤ S k.val := fun k hk => by
    dsimp only [S]
    have h := htail k hk
    have hz : ((r * (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) + 1 : ℕ) : ℤ) ≤
        (((r - k.val) * Xcard : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul] at hz
    linarith
  -- Rewrite LHS as `∏ i : Fin r, (lam i) ^ ((Xcard : ℤ) - r * m i)`.
  have hlhs_zpow :
      (∏ i : Fin r, lam i) ^ Xcard / (∏ i : Fin r, lam i ^ m i) ^ r =
        ∏ i : Fin r, (lam i) ^ ((Xcard : ℤ) - (r : ℤ) * (m i : ℤ)) := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, zpow_sub₀ (ne_of_gt (hlam_pos i)), zpow_natCast, mul_comm (m i) r]
    rw [show (r : ℤ) * (m i : ℤ) = ((r * m i : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [hlhs_zpow]
  -- Telescope: `∏_{i < r} lam_i^{S i - S (i+1)} = ∏_{k = 1..r-1} (lam_k / lam_{k-1})^{S k}`.
  have htelesc : ∀ t : ℕ, (ht : t ≤ r) →
      (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t),
          (lam i) ^ (S i.val - S (i.val + 1))) =
        if h0 : 0 < t then
          (lam ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.zero_lt_one) ht⟩) ^ (-S t) *
            ∏ k ∈ Finset.univ.filter (fun k : Fin r => 0 < k.val ∧ k.val < t),
              (lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) ^ S k.val
        else 1 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ p ih =>
        intro hp
        have hp_lt : p < r := Nat.lt_of_succ_le hp
        let kp : Fin r := ⟨p, hp_lt⟩
        have hfil_ins : (Finset.univ.filter fun i : Fin r => i.val < p + 1) =
            insert kp (Finset.univ.filter fun i : Fin r => i.val < p) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kp]; omega
        rw [hfil_ins, Finset.prod_insert (by simp [kp]), ih (Nat.le_of_lt hp_lt)]
        simp only [Nat.succ_pos p, ↓reduceDIte]
        by_cases hp0 : p = 0
        · subst hp0
          have h00 : ¬ (0 : ℕ) < 0 := lt_irrefl 0
          simp only [h00, ↓reduceDIte, mul_one]
          have hfil_e : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < 1) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hfil_e, Finset.prod_empty, mul_one, hS0, zero_sub]
        · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
          simp only [hp_pos, ↓reduceDIte]
          have hfil_k : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < p + 1) =
              insert kp (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < p) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, kp]; omega
          rw [hfil_k, Finset.prod_insert (by simp [kp])]
          have hne_kp : lam kp ≠ 0 := ne_of_gt (hlam_pos kp)
          have hne_prev : lam ⟨p - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp_lt⟩ ≠ 0 :=
            ne_of_gt (hlam_pos _)
          rw [div_zpow, zpow_sub₀ hne_kp, zpow_neg, zpow_neg]
          have hprev_eq : (⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp_pos Nat.zero_lt_one)
              (Nat.le_of_lt hp_lt)⟩ : Fin r) =
              ⟨kp.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) kp.isLt⟩ := rfl
          have hlast_eq : (⟨p + 1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos p)
              Nat.zero_lt_one) hp⟩ : Fin r) = kp := by ext; simp [kp]
          rw [hprev_eq, hlast_eq]
          have hkp_val : kp.val = p := rfl
          field_simp [zpow_ne_zero _ hne_kp, zpow_ne_zero _ hne_prev]
          simp only [hkp_val]
          ring
  have hall : (∏ i : Fin r, (lam i) ^ ((Xcard : ℤ) - (r : ℤ) * (m i : ℤ))) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin r => 0 < k.val),
        (lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) ^ S k.val := by
    have h1 := htelesc r le_rfl
    have hfil1 : (Finset.univ.filter fun i : Fin r => i.val < r) = Finset.univ := by
      ext i; simp
    have hfil2 : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < r) =
        Finset.univ.filter fun k : Fin r => 0 < k.val := by
      ext k; simp
    have hr0 : 0 < r := hr
    rw [hfil1, hfil2] at h1
    simp only [hr0, ↓reduceDIte, hSr, neg_zero, zpow_zero, one_mul] at h1
    rw [← h1]
    exact Finset.prod_congr rfl fun i _ => by rw [hS_step i]
  rw [hall]
  -- Each ratio `lam k / lam (k-1)` is in `(0, 1]` and `S k ≥ 1`, so `ratio ^ S k ≤ ratio`.
  have hle_ratio :
      (∏ k ∈ Finset.univ.filter (fun k : Fin r => 0 < k.val),
        (lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) ^ S k.val) ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin r => 0 < k.val),
        (lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := by
    refine real_prod_le_prod _ _ _ (fun k _ => zpow_nonneg (div_nonneg (le_of_lt (hlam_pos _))
      (le_of_lt (hlam_pos _))) _) (fun k hk => ?_)
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    have hrat_pos : 0 < lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ :=
      div_pos (hlam_pos _) (hlam_pos _)
    have hrat_le1 : lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ≤ 1 := by
      rw [div_le_one (hlam_pos _)]
      exact hlam_anti (show (⟨k.val - 1, _⟩ : Fin r) ≤ k from Nat.sub_le k.val 1)
    have hS1 : (1 : ℤ) ≤ S k.val := hS_pos k hk_pos
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by linarith : (0 : ℤ) ≤ S k.val - 1)
    have hSn : S k.val = ((n + 1 : ℕ) : ℤ) := by push_cast; linarith
    rw [hSn, zpow_natCast]
    calc
      (lam k / lam ⟨k.val - 1, _⟩) ^ (n + 1)
        ≤ (lam k / lam ⟨k.val - 1, _⟩) ^ 1 :=
          pow_le_pow_of_le_one (le_of_lt hrat_pos) hrat_le1 (Nat.succ_le_succ (Nat.zero_le n))
      _ = lam k / lam ⟨k.val - 1, _⟩ := pow_one _
  -- The telescoping product of `lam k / lam (k-1)` equals `lam (r-1) / lam 0`.
  have htel_rat : ∀ t : ℕ, (ht0 : 1 ≤ t) → (ht : t ≤ r) →
      (∏ k ∈ Finset.univ.filter (fun k : Fin r => 0 < k.val ∧ k.val < t),
        (lam k / lam ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)) =
        lam ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht0 Nat.zero_lt_one) ht⟩ / lam ⟨0, hr⟩ := by
    intro t ht0
    induction t with
    | zero => exact absurd ht0 (by omega)
    | succ p ih =>
        intro hp
        by_cases hp0 : p = 0
        · subst hp0
          have hfil : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < 1) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hfil, Finset.prod_empty, div_self (ne_of_gt (hlam_pos _))]
        · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
          have hp_lt : p < r := Nat.lt_of_succ_le hp
          let kp : Fin r := ⟨p, hp_lt⟩
          have hfil : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < p + 1) =
              insert kp (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < p) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, kp]; omega
          rw [hfil, Finset.prod_insert (by simp [kp]), ih hp1 (Nat.le_of_lt hp_lt)]
          have hne : lam ⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp1 Nat.zero_lt_one)
              (Nat.le_of_lt hp_lt)⟩ ≠ 0 := ne_of_gt (hlam_pos _)
          have hprev : (⟨kp.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) kp.isLt⟩ : Fin r) =
              ⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hp1 Nat.zero_lt_one)
                (Nat.le_of_lt hp_lt)⟩ := rfl
          have hlast : (⟨p + 1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos p)
              Nat.zero_lt_one) hp⟩ : Fin r) = kp := by ext; simp [kp]
          rw [hprev, hlast]
          field_simp [hne, ne_of_gt (hlam_pos ⟨0, hr⟩)]
  have htel_r := htel_rat r hr le_rfl
  have hfil_r : (Finset.univ.filter fun k : Fin r => 0 < k.val ∧ k.val < r) =
      Finset.univ.filter fun k : Fin r => 0 < k.val := by
    ext k; simp
  rw [hfil_r] at htel_r
  exact hle_ratio.trans_eq htel_r

private theorem hasDerivAt_finset_prod_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf1 : ∀ i ∈ s, f i x = 1) (hd : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
      have h1 := hd a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      have hp1 : (∏ i ∈ s, f i x) = 1 :=
        Finset.prod_eq_one fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
      have ha1 : f a x = 1 := hf1 a (Finset.mem_insert_self a s)
      have hm := h1.mul h2
      simp only [ha1, hp1, mul_one, one_mul] at hm
      convert hm using 1
      · ext t; exact Finset.prod_insert ha
      · exact Finset.sum_insert ha

private theorem dotProduct_mulVec_self {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (v : Y → ℝ) :
    dotProduct (M *ᵥ v) (M *ᵥ v) = dotProduct v ((Mᵀ * M) *ᵥ v) := by
  calc dotProduct (M *ᵥ v) (M *ᵥ v)
      = dotProduct ((M *ᵥ v) ᵥ* M) v := Matrix.dotProduct_mulVec (M *ᵥ v) M v
    _ = dotProduct (Mᵀ *ᵥ (M *ᵥ v)) v := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct ((Mᵀ * M) *ᵥ v) v := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v ((Mᵀ * M) *ᵥ v) := dotProduct_comm _ _

/-- Boundary decay of `forsterRatio r u` as `det A_n → 0` on the Frobenius unit sphere when `u` is
in general position and `r < Fintype.card X`. -/
private theorem forster_decay_general_position {X : Type} [Fintype X] {r : ℕ}
    (hr : 0 < r) (hXr : r < Fintype.card X) {u : X → Fin r → ℝ} (hgp : InGeneralPosition u)
    (As : ℕ → Matrix (Fin r) (Fin r) ℝ) (Astar : Matrix (Fin r) (Fin r) ℝ)
    (hAs_frob : ∀ n, As n ∈ frobSphere r) (_hAs_u : ∀ n x, As n *ᵥ u x ≠ 0)
    (hAstar_det : Astar.det = 0) (hlim : Tendsto As atTop (nhds Astar)) :
    Tendsto (fun n => forsterRatio r u (As n)) atTop (nhds 0) := by
  classical
  have hu_ne : ∀ x : X, u x ≠ 0 := hgp.ne_zero hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Extract a subsequence along which `forsterRatio r u (As (φ n)) ≥ ε`.
  have hsub_ex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ forsterRatio r u (As n) := fun k => by
    obtain ⟨n, hn, hge⟩ := hnot k
    have hnn : 0 ≤ forsterRatio r u (As n) := by
      dsimp only [forsterRatio]
      exact div_nonneg (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg (Finset.prod_nonneg fun x _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hge
    exact ⟨n, hn, hge⟩
  have hseq_mono : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ε ≤ forsterRatio r u (As (ψ k)) := by
    let build : ℕ → ℕ := Nat.rec (hsub_ex 0).choose (fun _ prev => (hsub_ex (prev + 1)).choose)
    refine ⟨build, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · have h := (hsub_ex (build k + 1)).choose_spec.1
      change build k < (hsub_ex (build k + 1)).choose
      omega
    · cases k with
      | zero => exact (hsub_ex 0).choose_spec.2
      | succ k => exact (hsub_ex (build k + 1)).choose_spec.2
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := hseq_mono
  let B : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k => As (ψ k)
  have hB_lim : Tendsto B atTop (nhds Astar) := hlim.comp hψ_mono.tendsto_atTop
  have hB_det_ne : ∀ k, (B k).det ≠ 0 := fun k h0 => by
    have hr0 : forsterRatio r u (B k) = 0 := by
      dsimp only [forsterRatio]
      have hXpos : 0 < 2 * Fintype.card X := by omega
      rw [h0, abs_zero, zero_pow (Nat.ne_of_gt hXpos), zero_div]
    linarith [hψ_ge k]
  -- Spectral decomposition of `G k = (B k)ᵀ * B k`.
  let G : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k => (B k)ᵀ * B k
  have hG_herm : ∀ k, (G k).IsHermitian := fun k => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  choose σ hσ_anti using fun k => exists_descending_perm (hG_herm k).eigenvalues
  let lam : ℕ → Fin r → ℝ := fun k i => (hG_herm k).eigenvalues (σ k i)
  let V : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k =>
    Matrix.of fun a i => ((hG_herm k).eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) a (σ k i)
  have hV_orth : ∀ k, (V k)ᵀ * V k = 1 := fun k => by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (hG_herm k).eigenvectorUnitary.prop
    ext i j
    have h1 := congrFun (congrFun hu (σ k i)) (σ k j)
    simpa [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_apply] using h1
  have hV_orth' : ∀ k, V k * (V k)ᵀ = 1 := fun k => by
    have hu := Matrix.mem_unitaryGroup_iff.mp (hG_herm k).eigenvectorUnitary.prop
    ext a b
    have h1 := congrFun (congrFun hu a) b
    have hsum : (∑ i : Fin r, V k a i * V k b i) =
        ∑ j : Fin r, ((hG_herm k).eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) a j *
          ((hG_herm k).eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) b j :=
      Fintype.sum_equiv (σ k) _ _ (fun _ => rfl)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hsum] using h1
  have hG_spec : ∀ k, G k = V k * Matrix.diagonal (lam k) * (V k)ᵀ := fun k => by
    have hsp := (hG_herm k).spectral_theorem
    have hsp' : G k =
        ((hG_herm k).eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) *
          Matrix.diagonal (hG_herm k).eigenvalues *
          ((hG_herm k).eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def]
        using hsp
    rw [hsp']
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, lam]
    refine (Fintype.sum_equiv (σ k) _ _ fun i => ?_).symm
    simp only [Matrix.diagonal_apply]
    simp [Finset.sum_ite_eq']
  -- Eigenvalues are strictly positive, sum to `1`, and satisfy `∏ lam = |det B|^2`.
  have hlam_pos : ∀ k i, 0 < lam k i := fun k i => by
    let col : Fin r → ℝ := fun a => V k a i
    have hcol_norm : dotProduct col col = 1 := by
      have h1 := congrFun (congrFun (hV_orth k) i) i
      simpa [dotProduct, col, Matrix.mul_apply, Matrix.transpose_apply] using h1
    have hcol_ne : col ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hcol_norm; norm_num at hcol_norm
    have hBcol_ne : B k *ᵥ col ≠ 0 := fun h0 =>
      hcol_ne (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hB_det_ne k))) (by simpa using h0))
    have hquad_pos : 0 < dotProduct (B k *ᵥ col) (B k *ᵥ col) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h0 => hBcol_ne (dotProduct_self_eq_zero.mp h0.symm))
    have hquad_eq : dotProduct (B k *ᵥ col) (B k *ᵥ col) = lam k i := by
      have h1 : dotProduct (B k *ᵥ col) (B k *ᵥ col) = dotProduct col (G k *ᵥ col) :=
        dotProduct_mulVec_self (B k) col
      rw [h1, hG_spec k]
      have hVtcol : (V k)ᵀ *ᵥ col = Pi.single i 1 := by
        ext j
        have hij := congrFun (congrFun (hV_orth k) j) i
        simpa [Matrix.mulVec, dotProduct, col, Matrix.mul_apply, Matrix.transpose_apply,
          Pi.single_apply, Matrix.one_apply, eq_comm] using hij
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVtcol,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hVtcol]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  have hlam_sum : ∀ k, (∑ i : Fin r, lam k i) = 1 := fun k => by
    have htr1 : (G k).trace = frobNormSq r (B k) := by
      dsimp only [G, Matrix.trace, Matrix.diag, frobNormSq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Finset.sum_comm]
    have htr2 : (G k).trace = ∑ i : Fin r, lam k i := by
      rw [hG_spec k, Matrix.trace_mul_cycle, hV_orth k, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← htr2, htr1]
    exact hAs_frob (ψ k)
  have hlam_prod : ∀ k, (∏ i : Fin r, lam k i) = |((B k).det)| ^ 2 := fun k => by
    have hdet1 : (G k).det = |((B k).det)| ^ 2 := by
      dsimp only [G]
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq, sq_abs]
    have hdet2 : (G k).det = ∏ i : Fin r, lam k i := by
      rw [hG_spec k, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hVtV : (V k).det * (V k)ᵀ.det = 1 := by
        rw [← Matrix.det_mul, hV_orth' k, Matrix.det_one]
      calc (V k).det * (∏ i : Fin r, lam k i) * (V k)ᵀ.det
          = ((V k).det * (V k)ᵀ.det) * ∏ i : Fin r, lam k i := by ring
        _ = ∏ i : Fin r, lam k i := by rw [hVtV, one_mul]
    rw [← hdet2, hdet1]
  have hnorm_expand : ∀ k (x : X),
      dotProduct (B k *ᵥ u x) (B k *ᵥ u x) =
        ∑ i : Fin r, lam k i * dotProduct (fun a => V k a i) (u x) ^ 2 := fun k x => by
    have h1 : dotProduct (B k *ᵥ u x) (B k *ᵥ u x) = dotProduct (u x) (G k *ᵥ u x) :=
      dotProduct_mulVec_self (B k) (u x)
    rw [h1, hG_spec k, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change ∑ i : Fin r, ((V k)ᵀ *ᵥ u x) i * (Matrix.diagonal (lam k) *ᵥ ((V k)ᵀ *ᵥ u x)) i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    have hvi : ((V k)ᵀ *ᵥ u x) i = dotProduct (fun a => V k a i) (u x) := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hvi]
    ring
  -- Compactness of orthogonal matrices `V k`: every entry is in `[-1, 1]`.
  have hV_in_box : ∀ k, V k ∈
      Set.pi Set.univ fun _ : Fin r => Set.pi Set.univ fun _ : Fin r => Set.Icc (-1 : ℝ) 1 := by
    intro k a _ i _
    have hnorm : (∑ b : Fin r, V k b i ^ 2) = 1 := by
      have h1 := congrFun (congrFun (hV_orth k) i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
    have hsq : V k a i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun b _ => sq_nonneg (V k b i)) (Finset.mem_univ a)).trans
        (le_of_eq hnorm)
    exact abs_le.mp (by nlinarith [sq_abs (V k a i), abs_nonneg (V k a i)])
  have : FirstCountableTopology (Matrix (Fin r) (Fin r) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin r → Fin r → ℝ))
  obtain ⟨Vstar0, _, τ, hτ_mono, hV_lim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hV_in_box
  let Vstar : Matrix (Fin r) (Fin r) ℝ := Vstar0
  have hVstar_orth : Vstarᵀ * Vstar = 1 := by
    have hlim_mul : Tendsto (fun n => (V (τ n))ᵀ * V (τ n)) atTop (nhds (Vstarᵀ * Vstar)) := by
      have hcont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ => Mᵀ * M) :=
        continuous_pi fun i => continuous_pi fun j => by
          have : (fun M : Matrix (Fin r) (Fin r) ℝ => (Mᵀ * M) i j) =
              fun M => ∑ a : Fin r, M a i * M a j := by
            ext M; simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [this]
          exact continuous_finsetSum Finset.univ fun a _ =>
            (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M a i from
              (continuous_apply i).comp (continuous_apply a)).mul
            (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M a j from
              (continuous_apply j).comp (continuous_apply a))
      exact (hcont.tendsto Vstar).comp hV_lim
    have hconst : Tendsto (fun n => (V (τ n))ᵀ * V (τ n)) atTop (nhds 1) := by
      simp [hV_orth]
    exact tendsto_nhds_unique hlim_mul hconst
  have hVstar_orth' : Vstar * Vstarᵀ = 1 := by
    have hlim_mul : Tendsto (fun n => V (τ n) * (V (τ n))ᵀ) atTop (nhds (Vstar * Vstarᵀ)) := by
      have hcont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ => M * Mᵀ) :=
        continuous_pi fun a => continuous_pi fun b => by
          have : (fun M : Matrix (Fin r) (Fin r) ℝ => (M * Mᵀ) a b) =
              fun M => ∑ i : Fin r, M a i * M b i := by
            ext M; simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M a i from
              (continuous_apply i).comp (continuous_apply a)).mul
            (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M b i from
              (continuous_apply i).comp (continuous_apply b))
      exact (hcont.tendsto Vstar).comp hV_lim
    have hconst : Tendsto (fun n => V (τ n) * (V (τ n))ᵀ) atTop (nhds 1) := by
      simp [hV_orth']
    exact tendsto_nhds_unique hlim_mul hconst
  -- For each `x : X`, let `j x : Fin r` be the least index with `⟨Vstar_col (j x), u x⟩ ≠ 0`.
  have hex_j : ∀ x : X, ∃ i : Fin r, dotProduct (fun a => Vstar a i) (u x) ≠ 0 := by
    intro x
    by_contra hall
    push Not at hall
    have hVt : Vstarᵀ *ᵥ u x = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hall i
    have hu0 : u x = 0 := by
      calc u x = (Vstar * Vstarᵀ) *ᵥ u x := by rw [hVstar_orth', Matrix.one_mulVec]
        _ = Vstar *ᵥ (Vstarᵀ *ᵥ u x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hVt, Matrix.mulVec_zero]
    exact hu_ne x hu0
  let jx : X → Fin r := fun x =>
    (Finset.univ.filter fun i : Fin r => dotProduct (fun a => Vstar a i) (u x) ≠ 0).min'
      (let ⟨i, hi⟩ := hex_j x; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hjx_ne : ∀ x : X, dotProduct (fun a => Vstar a (jx x)) (u x) ≠ 0 := fun x =>
    (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter fun i : Fin r => dotProduct (fun a => Vstar a i) (u x) ≠ 0) _)).2
  have hjx_zero_lt : ∀ x : X, ∀ i : Fin r, i.val < (jx x).val →
      dotProduct (fun a => Vstar a i) (u x) = 0 := fun x i hi => by
    by_contra hne
    have hle : jx x ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_le_of_gt hi hle
  -- General position bounds `|{x : k ≤ jx x}| ≤ r - k` for every `k > 0`!
  let m : Fin r → ℕ := fun i => (Finset.univ.filter fun x : X => jx x = i).card
  have hsum_m : (∑ i : Fin r, m i) = Fintype.card X := by
    dsimp only [m]
    rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hij (h1.symm.trans h2))]
    have hu : (Finset.univ.biUnion fun i : Fin r => Finset.univ.filter fun x : X => jx x = i) =
        Finset.univ := by
      ext x; simp
    rw [hu, Finset.card_univ]
  have htail : ∀ k : Fin r, 0 < k.val →
      r * (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) + 1 ≤
        (r - k.val) * Fintype.card X := by
    intro k hk_pos
    -- The subspace `W_k := {w | ∀ i < k, ⟨Vstar_col i, w⟩ = 0}` has dimension `r - k`.
    let colsLt : Set (Fin r → ℝ) := (fun i : {i : Fin r // i.val < k.val} => fun a => Vstar a i.1) '' Set.univ
    let spanGe : Submodule ℝ (Fin r → ℝ) :=
      Submodule.span ℝ (Set.range fun i : {i : Fin r // k.val ≤ i.val} => fun a => Vstar a i.1)
    have hspan_dim : Module.finrank ℝ spanGe ≤ r - k.val := by
      have h1 : Module.finrank ℝ spanGe ≤ Fintype.card {i : Fin r // k.val ≤ i.val} := by
        have hle := finrank_span_le_card (R := ℝ) (M := Fin r → ℝ)
          (Set.range fun i : {i : Fin r // k.val ≤ i.val} => fun a => Vstar a i.1)
        refine hle.trans ?_
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      have hcard : Fintype.card {i : Fin r // k.val ≤ i.val} = r - k.val := by
        rw [Fintype.card_subtype]
        have hbij : (Finset.univ.filter fun i : Fin r => k.val ≤ i.val).card = r - k.val := by
          rw [← Finset.card_range (r - k.val)]
          refine Finset.card_bij (fun i _ => i.val - k.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by omega)
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            have hklt : k.val < r := k.isLt
            exact ⟨⟨k.val + t, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩
        exact hbij
      omega
    have hmem_span : ∀ x : X, k.val ≤ (jx x).val → u x ∈ spanGe := by
      intro x hx
      have hdecomp : u x = ∑ i : Fin r,
          dotProduct (fun a => Vstar a i) (u x) • (fun a => Vstar a i) := by
        have h1 : u x = Vstar *ᵥ (Vstarᵀ *ᵥ u x) := by
          rw [Matrix.mulVec_mulVec, hVstar_orth', Matrix.one_mulVec]
        ext a
        conv_lhs => rw [h1]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hik : k.val ≤ i.val
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩)
      · have h0 : dotProduct (fun a => Vstar a i) (u x) = 0 :=
          hjx_zero_lt x i (by omega)
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    have hcard_le : (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) ≤
        r - k.val := by
      have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) =
          (Finset.univ.filter fun x : X => k.val ≤ (jx x).val).card := by
        dsimp only [m]
        rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
          hij (h1.symm.trans h2))]
        congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hik, hxi⟩ => hxi ▸ hik, fun hx => ⟨jx x, hx, rfl⟩⟩
      rw [hsum_eq]
      have hsub : (Finset.univ.filter fun x : X => k.val ≤ (jx x).val) ⊆
          (Finset.univ.filter fun x : X => u x ∈ spanGe) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_span x (Finset.mem_filter.mp hx).2⟩
      have hWlt : Module.finrank ℝ spanGe < r := by omega
      exact ((Finset.card_le_card hsub).trans (hgp.card_mem_submodule_le spanGe hWlt)).trans
        hspan_dim
    have hmul1 : r * (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val), m i) ≤
        r * (r - k.val) := Nat.mul_le_mul_left r hcard_le
    have hrk_pos : 1 ≤ r - k.val := by omega
    have hXge : r + 1 ≤ Fintype.card X := hXr
    have hmul2 : (r - k.val) * (r + 1) ≤ (r - k.val) * Fintype.card X :=
      Nat.mul_le_mul_left (r - k.val) hXge
    nlinarith
  -- Uniform lower bound on `⟨V (τ n)_col (jx x), u x⟩²` for large `n`.
  have hX_ne : (Finset.univ : Finset X).Nonempty := by
    have hcard_pos : 0 < Fintype.card X := lt_trans hr hXr
    exact Fintype.card_pos_iff.mp hcard_pos |>.elim fun x0 => ⟨x0, Finset.mem_univ x0⟩
  let c0 : ℝ := (Finset.univ.inf' hX_ne fun x => dotProduct (fun a => Vstar a (jx x)) (u x) ^ 2) / 2
  have hc0_pos : 0 < c0 := half_pos ((Finset.lt_inf'_iff hX_ne).mpr fun x _ =>
    sq_pos_of_ne_zero (hjx_ne x))
  have hev_dot : ∀ x : X, ∀ᶠ n in atTop,
      c0 ≤ dotProduct (fun a => V (τ n) a (jx x)) (u x) ^ 2 := fun x => by
    have hcont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ =>
        dotProduct (fun a => M a (jx x)) (u x) ^ 2) :=
      (continuous_finsetSum _ fun a _ =>
        ((continuous_apply (jx x)).comp (continuous_apply a)).mul continuous_const).pow 2
    have hlim_x : Tendsto (fun n => dotProduct (fun a => V (τ n) a (jx x)) (u x) ^ 2) atTop
        (nhds (dotProduct (fun a => Vstar a (jx x)) (u x) ^ 2)) :=
      (hcont.tendsto Vstar).comp hV_lim
    have hlt : c0 < dotProduct (fun a => Vstar a (jx x)) (u x) ^ 2 := by
      have hle : 2 * c0 ≤ dotProduct (fun a => Vstar a (jx x)) (u x) ^ 2 := by
        dsimp only [c0]
        rw [mul_div_cancel₀ _ (by norm_num)]
        exact Finset.inf'_le _ (Finset.mem_univ x)
      linarith
    exact (hlim_x.eventually (Ioi_mem_nhds hlt)).mono fun _ h => le_of_lt h
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hev_dot)
  -- Show `lam (τ n) (r - 1) → 0` because `∏ lam = |det B|^2 → |det Astar|^2 = 0`.
  let rLast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  have hdet_lim0 : Tendsto (fun n => |((B (τ n)).det)| ^ 2) atTop (nhds 0) := by
    have h1 : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ => |M.det| ^ 2) :=
      (continuous_abs.comp (continuous_id (X := Matrix (Fin r) (Fin r) ℝ)).matrix_det).pow 2
    have h2 := (h1.tendsto Astar).comp (hB_lim.comp hτ_mono.tendsto_atTop)
    have h3 : |Astar.det| ^ 2 = 0 := by simp [hAstar_det]
    rw [h3] at h2
    exact h2
  have hlam_last_lim0 : Tendsto (fun n => lam (τ n) rLast) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hdet_lim0) (δ ^ r) (pow_pos hδ r)
    refine ⟨N1, fun n hn => ?_⟩
    have h1 := hN1 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← hlam_prod (τ n)] at h1
    have hpow_le : lam (τ n) rLast ^ r ≤ ∏ i : Fin r, lam (τ n) i := by
      calc lam (τ n) rLast ^ r
          = ∏ _i : Fin r, lam (τ n) rLast := by simp
        _ ≤ ∏ i : Fin r, lam (τ n) i :=
            real_prod_le_prod Finset.univ _ _ (fun _ _ => le_of_lt (hlam_pos _ _))
              (fun i _ => hσ_anti (τ n) (show i ≤ rLast from Nat.le_sub_one_of_lt i.isLt))
    have hlt_pow : lam (τ n) rLast ^ r < δ ^ r := lt_of_le_of_lt hpow_le h1
    have hlt : lam (τ n) rLast < δ := by
      by_contra hge
      exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hδ) (le_of_not_gt hge) r) hlt_pow
    rw [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos _ _)]
    exact hlt
  -- Combine `abel_prod_bound` with `lam 0 ≥ 1/r` and `lam rLast → 0` for contradiction!
  let C : ℝ := (r : ℝ) / c0 ^ (r * Fintype.card X)
  have hC_pos : 0 < C := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    (hlam_last_lim0.eventually (Iio_mem_nhds (div_pos hε hC_pos)))
  let n := max N0 N1
  have hn0 : N0 ≤ n := le_max_left _ _
  have hn1 : N1 ≤ n := le_max_right _ _
  have hlam0_ge : (1 : ℝ) / (r : ℝ) ≤ lam (τ n) ⟨0, hr⟩ := by
    have hsum1 : (1 : ℝ) = ∑ i : Fin r, lam (τ n) i := (hlam_sum (τ n)).symm
    have hle : (∑ i : Fin r, lam (τ n) i) ≤ (r : ℝ) * lam (τ n) ⟨0, hr⟩ := by
      calc ∑ i : Fin r, lam (τ n) i
          ≤ ∑ _i : Fin r, lam (τ n) ⟨0, hr⟩ :=
            Finset.sum_le_sum fun i _ => hσ_anti (τ n) (Nat.zero_le i.val)
        _ = (r : ℝ) * lam (τ n) ⟨0, hr⟩ := by simp
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr)]
    linarith
  have hden_ge : c0 ^ (r * Fintype.card X) * (∏ i : Fin r, lam (τ n) i ^ m i) ^ r ≤
      (∏ x : X, dotProduct (B (τ n) *ᵥ u x) (B (τ n) *ᵥ u x)) ^ r := by
    have hpt : ∀ x : X, c0 * lam (τ n) (jx x) ≤
        dotProduct (B (τ n) *ᵥ u x) (B (τ n) *ᵥ u x) := fun x => by
      rw [hnorm_expand (τ n) x]
      have h1 : lam (τ n) (jx x) * dotProduct (fun a => V (τ n) a (jx x)) (u x) ^ 2 ≤
          ∑ i : Fin r, lam (τ n) i * dotProduct (fun a => V (τ n) a i) (u x) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin r =>
            lam (τ n) i * dotProduct (fun a => V (τ n) a i) (u x) ^ 2)
          (fun i _ => mul_nonneg (le_of_lt (hlam_pos _ _)) (sq_nonneg _))
          (Finset.mem_univ (jx x))
      have h2 : c0 * lam (τ n) (jx x) ≤
          lam (τ n) (jx x) * dotProduct (fun a => V (τ n) a (jx x)) (u x) ^ 2 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hN0 n hn0 x) (le_of_lt (hlam_pos _ _))
      exact h2.trans h1
    have hprod_x : c0 ^ Fintype.card X * (∏ i : Fin r, lam (τ n) i ^ m i) ≤
        ∏ x : X, dotProduct (B (τ n) *ᵥ u x) (B (τ n) *ᵥ u x) := by
      have hfib : (∏ x : X, lam (τ n) (jx x)) = ∏ i : Fin r, lam (τ n) i ^ m i := by
        have h1 := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset X))
          (t := (Finset.univ : Finset (Fin r))) (g := jx) (f := fun x => lam (τ n) (jx x))
          (fun _ _ => Finset.mem_univ _)
        rw [← h1]
        refine Finset.prod_congr rfl fun i _ => ?_
        calc
          ∏ x ∈ Finset.univ.filter (fun x : X => jx x = i), lam (τ n) (jx x)
            = ∏ _x ∈ Finset.univ.filter (fun x : X => jx x = i), lam (τ n) i :=
              Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
          _ = lam (τ n) i ^ m i := by rw [Finset.prod_const]
      rw [← hfib]
      calc c0 ^ Fintype.card X * ∏ x : X, lam (τ n) (jx x)
          = ∏ x : X, (c0 * lam (τ n) (jx x)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ x : X, dotProduct (B (τ n) *ᵥ u x) (B (τ n) *ᵥ u x) :=
            real_prod_le_prod Finset.univ _ _
              (fun x _ => mul_nonneg (le_of_lt hc0_pos) (le_of_lt (hlam_pos _ _)))
              (fun x _ => hpt x)
    have hpow := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (le_of_lt hc0_pos) _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hlam_pos _ _)) _)) hprod_x r
    rw [mul_pow, ← pow_mul, mul_comm (Fintype.card X) r] at hpow
    exact hpow
  have hratio_ub : forsterRatio r u (B (τ n)) ≤ C * lam (τ n) rLast := by
    have hnum_eq : |((B (τ n)).det)| ^ (2 * Fintype.card X) =
        (∏ i : Fin r, lam (τ n) i) ^ Fintype.card X := by
      rw [pow_mul, hlam_prod (τ n)]
    have habel := abel_prod_bound hr (lam (τ n)) (hlam_pos (τ n)) (hσ_anti (τ n)) m
      (Fintype.card X) hsum_m htail
    have hdiv_le : lam (τ n) rLast / lam (τ n) ⟨0, hr⟩ ≤ (r : ℝ) * lam (τ n) rLast := by
      rw [div_le_iff₀ (hlam_pos _ _)]
      have h1 := mul_le_mul_of_nonneg_right hlam0_ge (le_of_lt (hlam_pos (τ n) rLast))
      have h2 : (1 : ℝ) / (r : ℝ) * lam (τ n) rLast ≤ lam (τ n) ⟨0, hr⟩ * lam (τ n) rLast := h1
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)] at h3
      linarith
    dsimp only [forsterRatio, C]
    rw [hnum_eq]
    have hden_pos : 0 < c0 ^ (r * Fintype.card X) * (∏ i : Fin r, lam (τ n) i ^ m i) ^ r := by
      refine mul_pos (pow_pos hc0_pos _) (pow_pos (Finset.prod_pos fun i _ =>
        pow_pos (hlam_pos _ _) _) _)
    calc
      (∏ i : Fin r, lam (τ n) i) ^ Fintype.card X /
          (∏ x : X, dotProduct (B (τ n) *ᵥ u x) (B (τ n) *ᵥ u x)) ^ r
        ≤ (∏ i : Fin r, lam (τ n) i) ^ Fintype.card X /
            (c0 ^ (r * Fintype.card X) * (∏ i : Fin r, lam (τ n) i ^ m i) ^ r) :=
          div_le_div_of_nonneg_left (pow_nonneg (Finset.prod_nonneg fun _ _ =>
            le_of_lt (hlam_pos _ _)) _) hden_pos hden_ge
      _ = (c0 ^ (r * Fintype.card X))⁻¹ *
            ((∏ i : Fin r, lam (τ n) i) ^ Fintype.card X /
              (∏ i : Fin r, lam (τ n) i ^ m i) ^ r) := by ring
      _ ≤ (c0 ^ (r * Fintype.card X))⁻¹ * (lam (τ n) rLast / lam (τ n) ⟨0, hr⟩) :=
          mul_le_mul_of_nonneg_left habel (inv_nonneg.mpr (pow_nonneg (le_of_lt hc0_pos) _))
      _ ≤ (c0 ^ (r * Fintype.card X))⁻¹ * ((r : ℝ) * lam (τ n) rLast) :=
          mul_le_mul_of_nonneg_left hdiv_le (inv_nonneg.mpr (pow_nonneg (le_of_lt hc0_pos) _))
      _ = (r : ℝ) / c0 ^ (r * Fintype.card X) * lam (τ n) rLast := by ring
  have hlt_eps : C * lam (τ n) rLast < ε := by
    have h1 : lam (τ n) rLast < ε / C := hN1 n hn1
    rwa [lt_div_iff₀' hC_pos] at h1
  linarith [hψ_ge (τ n), hratio_ub, hlt_eps]

/-- **Forster's Radial Isotropic Position Theorem (Forster 2002 / Barthe 1998):**
For every `0 < r`, finite type `X` with `r ≤ Fintype.card X`, and vector family
`u : X → Fin r → ℝ` in general position (`InGeneralPosition u`), there exists an invertible matrix
`A : Matrix (Fin r) (Fin r) ℝ` (`A.det ≠ 0`) such that the normalized vectors
`û x := (Real.sqrt (dotProduct (A *ᵥ u x) (A *ᵥ u x)))⁻¹ • (A *ᵥ u x)` satisfy:
1. `∀ x, A *ᵥ u x ≠ 0` and `dotProduct (û x) (û x) = 1`,
2. Exact quadratic isotropic frame identity:
   `∀ w : Fin r → ℝ, ∑ x : X, dotProduct w (û x) ^ 2 = ((Fintype.card X : ℝ) / r) * dotProduct w w`,
3. Exact matrix isotropic identity:
   `∀ i j : Fin r, (∑ x : X, û x i * û x j) = ((Fintype.card X : ℝ) / r) * (if i = j then 1 else 0)`. -/
theorem forster_radial_isotropic_position {X : Type} [Fintype X] {r : ℕ}
    (hr : 0 < r) (hXr : r ≤ Fintype.card X) {u : X → Fin r → ℝ} (hgp : InGeneralPosition u) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ,
      A.det ≠ 0 ∧
      let uHat : X → Fin r → ℝ := fun x =>
        (Real.sqrt (dotProduct (A *ᵥ u x) (A *ᵥ u x)))⁻¹ • (A *ᵥ u x)
      (∀ x : X, A *ᵥ u x ≠ 0) ∧
      (∀ x : X, dotProduct (uHat x) (uHat x) = 1) ∧
      (∀ w : Fin r → ℝ,
        (∑ x : X, dotProduct w (uHat x) ^ 2) =
          ((Fintype.card X : ℝ) / (r : ℝ)) * dotProduct w w) ∧
      (∀ i j : Fin r,
        (∑ x : X, uHat x i * uHat x j) =
          ((Fintype.card X : ℝ) / (r : ℝ)) * (if i = j then 1 else 0)) := by
  classical
  have hu_ne : ∀ x : X, u x ≠ 0 := hgp.ne_zero hr
  -- Helper deriving entrywise isotropic identity from the quadratic-form identity via polarization.
  have polarize : ∀ (uHat : X → Fin r → ℝ),
      (∀ w : Fin r → ℝ, (∑ x : X, dotProduct w (uHat x) ^ 2) =
        ((Fintype.card X : ℝ) / (r : ℝ)) * dotProduct w w) →
      ∀ i j : Fin r, (∑ x : X, uHat x i * uHat x j) =
        ((Fintype.card X : ℝ) / (r : ℝ)) * (if i = j then 1 else 0) := by
    intro uHat hiso i j
    by_cases hij : i = j
    · subst hij
      have h1 := hiso (Pi.single i 1)
      have hdot_u : ∀ x : X, dotProduct (Pi.single i (1 : ℝ)) (uHat x) = uHat x i := fun x => by
        simp [dotProduct, Pi.single_apply]
      have hdot_e : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      simp_rw [hdot_u, sq] at h1
      rw [hdot_e, mul_one] at h1
      simpa using h1
    · have h1 := hiso (Pi.single i 1 + Pi.single j 1)
      have h2 := hiso (Pi.single i 1)
      have h3 := hiso (Pi.single j 1)
      have hdot_i : ∀ x : X, dotProduct (Pi.single i (1 : ℝ)) (uHat x) = uHat x i := fun x => by
        simp [dotProduct, Pi.single_apply]
      have hdot_j : ∀ x : X, dotProduct (Pi.single j (1 : ℝ)) (uHat x) = uHat x j := fun x => by
        simp [dotProduct, Pi.single_apply]
      have hdot_ij : ∀ x : X,
          dotProduct ((Pi.single i (1 : ℝ) : Fin r → ℝ) + (Pi.single j (1 : ℝ) : Fin r → ℝ))
            (uHat x) = uHat x i + uHat x j :=
        fun x => by rw [add_dotProduct, hdot_i, hdot_j]
      have he_i : dotProduct (Pi.single i (1 : ℝ) : Fin r → ℝ)
          (Pi.single i (1 : ℝ) : Fin r → ℝ) = 1 := by
        simp [dotProduct, Pi.single_apply]
      have he_j : dotProduct (Pi.single j (1 : ℝ) : Fin r → ℝ)
          (Pi.single j (1 : ℝ) : Fin r → ℝ) = 1 := by
        simp [dotProduct, Pi.single_apply]
      have he_ij : dotProduct
          ((Pi.single i (1 : ℝ) : Fin r → ℝ) + (Pi.single j (1 : ℝ) : Fin r → ℝ))
          ((Pi.single i (1 : ℝ) : Fin r → ℝ) + (Pi.single j (1 : ℝ) : Fin r → ℝ)) = 2 := by
        have hcross : dotProduct (Pi.single i (1 : ℝ) : Fin r → ℝ)
            (Pi.single j (1 : ℝ) : Fin r → ℝ) = 0 := by
          simp [dotProduct, Pi.single_apply, Ne.symm hij]
        have hcross' : dotProduct (Pi.single j (1 : ℝ) : Fin r → ℝ)
            (Pi.single i (1 : ℝ) : Fin r → ℝ) = 0 := by
          rw [dotProduct_comm]; exact hcross
        rw [add_dotProduct, dotProduct_add, dotProduct_add, he_i, he_j, hcross, hcross']
        norm_num
      simp_rw [hdot_ij] at h1
      simp_rw [hdot_i] at h2
      simp_rw [hdot_j] at h3
      rw [he_ij] at h1; rw [he_i] at h2; rw [he_j] at h3
      have hexp : (∑ x : X, (uHat x i + uHat x j) ^ 2) =
          (∑ x : X, uHat x i ^ 2) + (∑ x : X, uHat x j ^ 2) +
            2 * (∑ x : X, uHat x i * uHat x j) := by
        have hpt : ∀ x : X, (uHat x i + uHat x j) ^ 2 =
            uHat x i ^ 2 + uHat x j ^ 2 + 2 * (uHat x i * uHat x j) := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, h2, h3] at h1
      simp only [hij, ↓reduceIte, mul_zero]
      linarith
  -- Split `|X| = r` (exact basis inversion) vs `r < |X|` (variational maximizer on `frobSphere`).
  rcases eq_or_lt_of_le hXr with heq | hlt
  · -- Case `|X| = r`: `u` is a basis of `ℝ^r`, so take `A = U⁻¹`.
    let e : Fin r ≃ X := (Fintype.equivFinOfCardEq heq.symm).symm
    let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b => u (e b) a
    have hli : LinearIndependent ℝ (fun b : Fin r => u (e b)) := by
      have hli0 := hgp Finset.univ (by rw [Finset.card_univ, ← heq])
      exact hli0.comp (fun b : Fin r => (⟨e b, Finset.mem_univ _⟩ : (Finset.univ : Finset X)))
        (fun b₁ b₂ h => e.injective (congrArg Subtype.val h))
    have hU_det : U.det ≠ 0 := by
      have hU_rows : LinearIndependent ℝ (fun b : Fin r => Uᵀ b) := by
        have heq_f : (fun b : Fin r => Uᵀ b) = (fun b : Fin r => u (e b)) := by
          ext b a; rfl
        rw [heq_f]; exact hli
      rw [← Matrix.det_transpose]
      have hu : IsUnit Uᵀ := Matrix.linearIndependent_rows_iff_isUnit.mp hU_rows
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    let A : Matrix (Fin r) (Fin r) ℝ := U⁻¹
    have hAU : A * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_det)
    have hA_det : A.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hAU
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hAu : ∀ x : X, A *ᵥ u x = Pi.single (e.symm x) 1 := by
      intro x
      ext i
      have h1 := congrFun (congrFun hAU i) (e.symm x)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Matrix.one_apply, Pi.single_apply,
        e.apply_symm_apply, eq_comm] using h1
    have hAu_ne : ∀ x : X, A *ᵥ u x ≠ 0 := fun x h0 => by
      have := congrFun h0 (e.symm x)
      rw [hAu x] at this; simp at this
    have huHat_eq : ∀ x : X,
        (Real.sqrt (dotProduct (A *ᵥ u x) (A *ᵥ u x)))⁻¹ • (A *ᵥ u x) = Pi.single (e.symm x) 1 := by
      intro x
      rw [hAu x]
      have hdot1 : dotProduct (Pi.single (e.symm x) (1 : ℝ)) (Pi.single (e.symm x) (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot1, Real.sqrt_one, inv_one, one_smul]
    have hiso : ∀ w : Fin r → ℝ,
        (∑ x : X, dotProduct w
            ((Real.sqrt (dotProduct (A *ᵥ u x) (A *ᵥ u x)))⁻¹ • (A *ᵥ u x)) ^ 2) =
          ((Fintype.card X : ℝ) / (r : ℝ)) * dotProduct w w := by
      intro w
      simp_rw [huHat_eq]
      rw [← heq, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)), one_mul]
      have hrew : (∑ x : X, dotProduct w (Pi.single (e.symm x) (1 : ℝ)) ^ 2) =
          ∑ i : Fin r, w i ^ 2 := by
        refine Fintype.sum_equiv e.symm _ _ fun x => ?_
        simp [dotProduct, Pi.single_apply]
      rw [hrew]
      simp [dotProduct, sq]
    exact ⟨A, hA_det, hAu_ne, fun x => by
      dsimp only; rw [huHat_eq x]; simp [dotProduct, Pi.single_apply], hiso, polarize _ hiso⟩
  · -- Case `r < |X|`: maximize `forsterRatio r u` over `S_unit := {A ∈ frobSphere r | ∀ x, A u_x ≠ 0}`.
    let ratio : Matrix (Fin r) (Fin r) ℝ → ℝ := forsterRatio r u
    let S_unit : Set (Matrix (Fin r) (Fin r) ℝ) :=
      { A | A ∈ frobSphere r ∧ ∀ x : X, A *ᵥ u x ≠ 0 }
    let A₀ : Matrix (Fin r) (Fin r) ℝ := (Real.sqrt r)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hA₀_frob : A₀ ∈ frobSphere r := by
      change frobNormSq r A₀ = 1
      dsimp only [frobNormSq, A₀]
      have hsq : ∀ i j : Fin r, ((Real.sqrt r)⁻¹ * (1 : Matrix (Fin r) (Fin r) ℝ) i j) ^ 2 =
          if i = j then ((r : ℝ))⁻¹ else 0 := fun i j => by
        by_cases hij : i = j
        · subst hij
          simp [Real.sq_sqrt (Nat.cast_nonneg r)]
        · simp [hij]
      simp only [Matrix.smul_apply, smul_eq_mul, hsq, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr))
    have hA₀_u : ∀ x : X, A₀ *ᵥ u x ≠ 0 := fun x h0 => by
      dsimp only [A₀] at h0
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      rcases smul_eq_zero.mp h0 with hs | hu0
      · exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))) hs
      · exact hu_ne x hu0
    have hA₀_mem : A₀ ∈ S_unit := ⟨hA₀_frob, hA₀_u⟩
    have hA₀_pos : 0 < ratio A₀ := by
      dsimp only [ratio, forsterRatio]
      have hdet : A₀.det ≠ 0 := by
        dsimp only [A₀]
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_ne_zero r (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))))
      exact div_pos (pow_pos (abs_pos.mpr hdet) _)
        (pow_pos (Finset.prod_pos fun x _ =>
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun h0 => hA₀_u x (dotProduct_self_eq_zero.mp h0.symm))) _)
    have hratio_cont : ∀ A : Matrix (Fin r) (Fin r) ℝ, A.det ≠ 0 →
        ContinuousAt ratio A := fun A hdet => by
      dsimp only [ratio, forsterRatio]
      have hAu : ∀ x : X, A *ᵥ u x ≠ 0 := fun x h0 =>
        hu_ne x (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr hdet)) (by simpa using h0))
      have hden_ne : (∏ x : X, dotProduct (A *ᵥ u x) (A *ᵥ u x)) ^ r ≠ 0 :=
        pow_ne_zero r (Finset.prod_ne_zero_iff.mpr fun x _ h0 =>
          hAu x (dotProduct_self_eq_zero.mp h0))
      have hnum : ContinuousAt (fun M : Matrix (Fin r) (Fin r) ℝ =>
          |M.det| ^ (2 * Fintype.card X)) A :=
        ((continuous_abs.comp continuous_id.matrix_det).pow _).continuousAt
      have hden : ContinuousAt (fun M : Matrix (Fin r) (Fin r) ℝ =>
          (∏ x : X, dotProduct (M *ᵥ u x) (M *ᵥ u x)) ^ r) A := by
        have hmul_c : ∀ x : X, Continuous (fun M : Matrix (Fin r) (Fin r) ℝ =>
            dotProduct (M *ᵥ u x) (M *ᵥ u x)) := fun x => by
          have : (fun M : Matrix (Fin r) (Fin r) ℝ => dotProduct (M *ᵥ u x) (M *ᵥ u x)) =
              fun M => ∑ i : Fin r, (∑ j : Fin r, M i j * u x j) * (∑ j : Fin r, M i j * u x j) := by
            ext M; simp [dotProduct, Matrix.mulVec]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            (continuous_finsetSum Finset.univ fun j _ =>
              (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M i j from
                (continuous_apply j).comp (continuous_apply i)).mul continuous_const).mul
            (continuous_finsetSum Finset.univ fun j _ =>
              (show Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M i j from
                (continuous_apply j).comp (continuous_apply i)).mul continuous_const)
        exact ((continuous_finsetProd Finset.univ fun x _ => hmul_c x).pow r).continuousAt
      exact hnum.div hden hden_ne
    -- Boundedness of `ratio` on `S_unit`.
    have : FirstCountableTopology (Matrix (Fin r) (Fin r) ℝ) :=
      inferInstanceAs (FirstCountableTopology (Fin r → Fin r → ℝ))
    have hBdd_unit : BddAbove (ratio '' S_unit) := by
      by_contra hnot
      have hex : ∀ n : ℕ, ∃ A ∈ S_unit, (n + 1 : ℝ) < ratio A := fun n => by
        by_contra hle; push Not at hle
        exact hnot ⟨(n + 1 : ℝ), fun y ⟨A, hA, hy⟩ => hy ▸ hle A hA⟩
      choose As hAs_mem hAs_gt using hex
      obtain ⟨Astar, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_frobSphere r).tendsto_subseq (fun n => (hAs_mem n).1)
      by_cases hdet0 : Astar.det = 0
      · have hlim0 := forster_decay_general_position hr hlt hgp (fun k => As (φ k)) Astar
          (fun k => (hAs_mem (φ k)).1) (fun k x => (hAs_mem (φ k)).2 x) hdet0 hφ_lim
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds zero_lt_one))
        have h1 := hN N le_rfl
        have h2 := hAs_gt (φ N)
        have h3 : (1 : ℝ) ≤ (φ N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (φ N)
        linarith
      · have hlim_val : Tendsto (fun k => ratio (As (φ k))) atTop (nhds (ratio Astar)) :=
          (hratio_cont Astar hdet0).tendsto.comp hφ_lim
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (hlim_val.eventually (Iio_mem_nhds (lt_add_one (ratio Astar))))
        obtain ⟨M, hM⟩ := exists_nat_gt (ratio Astar + 1)
        let k := max N M
        have h1 := hN k (le_max_left _ _)
        have h2 := hAs_gt (φ k)
        have h3 : (M : ℝ) ≤ (φ k : ℝ) := by
          exact_mod_cast le_trans (le_max_right N M) (hφ_mono.id_le k)
        linarith
    -- Attainment of global maximum `Astar ∈ S_unit` with `Astar.det ≠ 0`.
    let Mstar : ℝ := sSup (ratio '' S_unit)
    have hMstar_pos : 0 < Mstar := lt_of_lt_of_le hA₀_pos (le_csSup hBdd_unit ⟨A₀, hA₀_mem, rfl⟩)
    have hseq : ∀ n : ℕ, ∃ A ∈ S_unit, Mstar - 1 / ((n : ℝ) + 1) < ratio A := fun n => by
      obtain ⟨y, ⟨A, hA, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (s := ratio '' S_unit)
        ⟨ratio A₀, A₀, hA₀_mem, rfl⟩
        (sub_lt_self Mstar (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨A, hA, hgt⟩
    choose Aseq hAseq_mem hAseq_gt using hseq
    obtain ⟨Astar, hAstar_frob, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_frobSphere r).tendsto_subseq (fun n => (hAseq_mem n).1)
    have hlim_lo : Tendsto (fun n => Mstar - 1 / ((φ n : ℝ) + 1)) atTop (nhds Mstar) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have hAstar_det : Astar.det ≠ 0 := by
      intro hdet0
      have hlim0 := forster_decay_general_position hr hlt hgp (fun n => Aseq (φ n)) Astar
        (fun n => (hAseq_mem (φ n)).1) (fun n x => (hAseq_mem (φ n)).2 x) hdet0 hφ_lim
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim0.eventually
        (Iio_mem_nhds (by linarith [hMstar_pos] : (0 : ℝ) < Mstar / 3)))
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim_lo.eventually
        (Ioi_mem_nhds (by linarith [hMstar_pos] : 2 * Mstar / 3 < Mstar)))
      linarith [hN1 (max N1 N2) (le_max_left _ _), hN2 (max N1 N2) (le_max_right _ _),
        hAseq_gt (φ (max N1 N2))]
    have hAstar_u : ∀ x : X, Astar *ᵥ u x ≠ 0 := fun x h0 =>
      hu_ne x (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hAstar_det)) (by simpa using h0))
    have hAstar_val : ratio Astar = Mstar := by
      have hle : ratio Astar ≤ Mstar := le_csSup hBdd_unit ⟨Astar, ⟨hAstar_frob, hAstar_u⟩, rfl⟩
      have hlim_r : Tendsto (fun n => ratio (Aseq (φ n))) atTop (nhds (ratio Astar)) :=
        (hratio_cont Astar hAstar_det).tendsto.comp hφ_lim
      refine le_antisymm hle (le_of_not_gt fun hgap => ?_)
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim_r.eventually
        (Iio_mem_nhds (by linarith : ratio Astar < (ratio Astar + Mstar) / 2)))
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim_lo.eventually
        (Ioi_mem_nhds (by linarith : (ratio Astar + Mstar) / 2 < Mstar)))
      linarith [hN1 (max N1 N2) (le_max_left _ _), hN2 (max N1 N2) (le_max_right _ _),
        hAseq_gt (φ (max N1 N2))]
    -- Scale invariance gives global optimality over all `A` with `∀ x, A *ᵥ u x ≠ 0`.
    have hglobal_max : ∀ A : Matrix (Fin r) (Fin r) ℝ, (∀ x : X, A *ᵥ u x ≠ 0) →
        ratio A ≤ ratio Astar := by
      intro A hAu
      have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (lt_trans hr hlt)
      obtain ⟨x0⟩ := hX_ne
      have hnsq_pos : 0 < frobNormSq r A := by
        have hA0 : A ≠ 0 := fun hz => hAu x0 (by rw [hz, Matrix.zero_mulVec])
        by_contra hle
        exact hA0 ((frobNormSq_eq_zero_iff A).mp (le_antisymm (not_lt.mp hle)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      let sc : ℝ := Real.sqrt (frobNormSq r A)
      have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hnsq_pos
      let A1 : Matrix (Fin r) (Fin r) ℝ := sc⁻¹ • A
      have hA1_frob : A1 ∈ frobSphere r := by
        change frobNormSq r A1 = 1
        dsimp only [frobNormSq, A1]
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
        rw [Real.sq_sqrt (le_of_lt hnsq_pos)]
        exact inv_mul_cancel₀ (ne_of_gt hnsq_pos)
      have hA1_u : ∀ x : X, A1 *ᵥ u x ≠ 0 := fun x h0 => by
        dsimp only [A1] at h0
        rw [Matrix.smul_mulVec] at h0
        rcases smul_eq_zero.mp h0 with hi | hax
        · exact inv_ne_zero (ne_of_gt hsc_pos) hi
        · exact hAu x hax
      have hscale : ratio A1 = ratio A := by
        have hnum : |A1.det| ^ (2 * Fintype.card X) =
            (sc⁻¹) ^ (2 * r * Fintype.card X) * |A.det| ^ (2 * Fintype.card X) := by
          dsimp only [A1]
          rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
            abs_of_pos (inv_pos.mpr hsc_pos), mul_pow, ← pow_mul,
            show r * (2 * Fintype.card X) = 2 * r * Fintype.card X by ring]
        have hden : (∏ x : X, dotProduct (A1 *ᵥ u x) (A1 *ᵥ u x)) ^ r =
            (sc⁻¹) ^ (2 * r * Fintype.card X) *
              (∏ x : X, dotProduct (A *ᵥ u x) (A *ᵥ u x)) ^ r := by
          have hrw : ∀ x : X, dotProduct (A1 *ᵥ u x) (A1 *ᵥ u x) =
              (sc⁻¹) ^ 2 * dotProduct (A *ᵥ u x) (A *ᵥ u x) := fun x => by
            dsimp only [A1]
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct]
            simp only [smul_eq_mul]; ring
          simp_rw [hrw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
            ← pow_mul]
          congr 2; ring
        dsimp only [ratio, forsterRatio]
        rw [hnum, hden]
        field_simp [pow_ne_zero _ (inv_ne_zero (ne_of_gt hsc_pos))]
      rw [← hscale, hAstar_val]
      exact le_csSup hBdd_unit ⟨A1, ⟨hA1_frob, hA1_u⟩, rfl⟩
    -- Stationarity under rank-1 perturbations `Mt = 1 + t w wᵀ` gives exact isotropy.
    let uHat : X → Fin r → ℝ := fun x =>
      (Real.sqrt (dotProduct (Astar *ᵥ u x) (Astar *ᵥ u x)))⁻¹ • (Astar *ᵥ u x)
    have huHat_norm : ∀ x : X, dotProduct (uHat x) (uHat x) = 1 := fun x =>
      normalize_dotProduct_eq_one (hAstar_u x)
    have hiso_unit : ∀ w : Fin r → ℝ, dotProduct w w = 1 →
        (∑ x : X, dotProduct w (uHat x) ^ 2) = (Fintype.card X : ℝ) / (r : ℝ) := by
      intro w hw1
      let α : X → ℝ := fun x => dotProduct w (uHat x) ^ 2
      let g : ℝ → ℝ := fun t =>
        (1 + t) ^ (2 * Fintype.card X) / (∏ x : X, (1 + (2 * t + t ^ 2) * α x)) ^ r
      have hg_local : IsLocalMax g 0 := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht => ?_
        have ht_pos : 0 < 1 + t := by linarith [ht.1]
        let Mt : Matrix (Fin r) (Fin r) ℝ :=
          1 + Matrix.replicateCol Unit (t • w) * Matrix.replicateRow Unit w
        have hMt_det : Mt.det = 1 + t := by
          dsimp only [Mt]
          rw [Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hw1,
            mul_one]
        have hMtA_u : ∀ x : X, (Mt * Astar) *ᵥ u x ≠ 0 := fun x h0 => hAstar_u x <| by
          rw [← Matrix.mulVec_mulVec] at h0
          exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (by rw [hMt_det]; exact ne_of_gt ht_pos))) (by simpa using h0)
        have hMt_norm : ∀ x : X,
            dotProduct ((Mt * Astar) *ᵥ u x) ((Mt * Astar) *ᵥ u x) =
              dotProduct (Astar *ᵥ u x) (Astar *ᵥ u x) * (1 + (2 * t + t ^ 2) * α x) := fun x => by
          let vx : Fin r → ℝ := Astar *ᵥ u x
          have hvx_pos : 0 < dotProduct vx vx :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
              (fun h0 => hAstar_u x (dotProduct_self_eq_zero.mp h0.symm))
          have hMv : Mt *ᵥ vx = vx + (t * dotProduct w vx) • w := by
            dsimp only [Mt]
            rw [Matrix.add_mulVec, Matrix.one_mulVec]
            congr 1; ext i
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply,
              Matrix.replicateRow_apply, Fintype.sum_unique, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hdot_exp : dotProduct (vx + (t * dotProduct w vx) • w)
              (vx + (t * dotProduct w vx) • w) =
              dotProduct vx vx + (2 * t + t ^ 2) * dotProduct w vx ^ 2 := by
            simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hw1, dotProduct_comm vx w]
            ring
          have hα_rel : dotProduct w vx ^ 2 = dotProduct vx vx * α x := by
            have hu_eq : uHat x = (Real.sqrt (dotProduct vx vx))⁻¹ • vx := rfl
            dsimp only [α]
            rw [hu_eq, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow,
              Real.sq_sqrt (le_of_lt hvx_pos)]
            field_simp [ne_of_gt hvx_pos]
          rw [← Matrix.mulVec_mulVec]
          change dotProduct (Mt *ᵥ vx) (Mt *ᵥ vx) = _
          rw [hMv, hdot_exp, hα_rel]; ring
        have hratio_eq : ratio (Mt * Astar) = ratio Astar * g t := by
          have hnum : |(Mt * Astar).det| ^ (2 * Fintype.card X) =
              (1 + t) ^ (2 * Fintype.card X) * |Astar.det| ^ (2 * Fintype.card X) := by
            rw [Matrix.det_mul, hMt_det, abs_mul, abs_of_pos ht_pos, mul_pow]
          have hden : (∏ x : X, dotProduct ((Mt * Astar) *ᵥ u x) ((Mt * Astar) *ᵥ u x)) ^ r =
              (∏ x : X, dotProduct (Astar *ᵥ u x) (Astar *ᵥ u x)) ^ r *
                (∏ x : X, (1 + (2 * t + t ^ 2) * α x)) ^ r := by
            simp_rw [hMt_norm, Finset.prod_mul_distrib, mul_pow]
          dsimp only [ratio, forsterRatio, g]
          rw [hnum, hden]; ring
        have hle := hglobal_max (Mt * Astar) hMtA_u
        have hgt1 : ratio Astar * g t ≤ ratio Astar * 1 := by simpa [hratio_eq] using hle
        simpa [g] using le_of_mul_le_mul_left hgt1 (hAstar_val ▸ hMstar_pos)
      have hderiv_num : HasDerivAt (fun t : ℝ => (1 + t) ^ (2 * Fintype.card X))
          ((2 * Fintype.card X : ℕ) : ℝ) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).const_add 1).pow (2 * Fintype.card X) using 1
        · ext t; rfl
        · simp
      have hderiv_den : HasDerivAt (fun t : ℝ =>
          (∏ x : X, (1 + (2 * t + t ^ 2) * α x)) ^ r) ((r : ℝ) * ∑ x : X, 2 * α x) 0 := by
        have hfac : ∀ x ∈ (Finset.univ : Finset X),
            HasDerivAt (fun t : ℝ => 1 + (2 * t + t ^ 2) * α x) (2 * α x) 0 := fun x _ => by
          simpa using (((((hasDerivAt_id (0 : ℝ)).const_mul 2).add
            (hasDerivAt_pow 2 (0 : ℝ))).mul_const (α x))).const_add 1
        have hp := (hasDerivAt_finset_prod_one Finset.univ
          (fun x t => 1 + (2 * t + t ^ 2) * α x) (fun x => 2 * α x) 0
          (fun _ _ => by simp) hfac).pow r
        convert hp using 1
        simp [mul_comm]
      have hzero := hg_local.hasDerivAt_eq_zero (hderiv_num.div hderiv_den (by simp))
      have h1 : (1 + (0 : ℝ)) ^ (2 * Fintype.card X) = 1 := by simp
      have h2 : (∏ x : X, (1 + (2 * (0 : ℝ) + 0 ^ 2) * α x)) = 1 := by simp
      rw [h1, h2, one_pow, mul_one, one_mul, one_pow, div_one, ← Finset.mul_sum] at hzero
      push_cast at hzero
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr))]
      dsimp only [α] at hzero
      linarith
    have hiso_all : ∀ w : Fin r → ℝ,
        (∑ x : X, dotProduct w (uHat x) ^ 2) =
          ((Fintype.card X : ℝ) / (r : ℝ)) * dotProduct w w := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hww_pos : 0 < dotProduct w w :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (fun h0 => hw0 (dotProduct_self_eq_zero.mp h0.symm))
        let nrm := Real.sqrt (dotProduct w w)
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hww_pos
        let wn : Fin r → ℝ := nrm⁻¹ • w
        have hrw : (∑ x : X, dotProduct w (uHat x) ^ 2) =
            nrm ^ 2 * ∑ x : X, dotProduct wn (uHat x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hw_eq : w = nrm • wn := by
            dsimp only [wn]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnrm_pos), one_smul]
          conv_lhs => rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_pow]
        rw [hrw, hiso_unit wn (normalize_dotProduct_eq_one hw0),
          show nrm ^ 2 = dotProduct w w from Real.sq_sqrt (le_of_lt hww_pos)]
        ring
    exact ⟨Astar, hAstar_det, hAstar_u, huHat_norm, hiso_all, polarize uHat hiso_all⟩

/-- Helper: the top coefficient of `∏ a ∈ s, (C (c a) + X * C (d a))` equals `∏ a ∈ s, d a`. -/
private theorem prod_linear_poly_coeff_card {α : Type*} [DecidableEq α] (s : Finset α)
    (c d : α → ℝ) :
    (∏ a ∈ s, (Polynomial.C (c a) + Polynomial.X * Polynomial.C (d a))).natDegree ≤ s.card ∧
    (∏ a ∈ s, (Polynomial.C (c a) + Polynomial.X * Polynomial.C (d a))).coeff s.card =
      ∏ a ∈ s, d a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨hdeg, hcoeff⟩ := ih
      let p : Polynomial ℝ := Polynomial.C (c a) + Polynomial.X * Polynomial.C (d a)
      let q : Polynomial ℝ := ∏ b ∈ s, (Polynomial.C (c b) + Polynomial.X * Polynomial.C (d b))
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      have hp_deg : p.natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_mul_le).trans (by simp)
      have hp_c1 : p.coeff 1 = d a := by
        dsimp only [p]
        rw [Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : ℕ) ≠ 0)), zero_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      have hmul_deg : (p * q).natDegree ≤ s.card + 1 := by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + s.card := Nat.add_le_add hp_deg hdeg
          _ = s.card + 1 := by ring
      have hmul_coeff : (p * q).coeff (s.card + 1) = d a * ∏ b ∈ s, d b := by
        rw [Polynomial.coeff_mul]
        have honly : ∀ x ∈ Finset.antidiagonal (s.card + 1),
            p.coeff x.1 * q.coeff x.2 =
              if x = (1, s.card) then d a * ∏ b ∈ s, d b else 0 := by
          intro x hx
          have hsum : x.1 + x.2 = s.card + 1 := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x = (1, s.card)
          · subst hx1
            simp only [↓reduceIte, hp_c1]
            dsimp only [q]; rw [hcoeff]
          · simp only [hx1, ↓reduceIte]
            rcases lt_trichotomy x.1 1 with hlt | heq | hgt
            · have hx10 : x.1 = 0 := by omega
              have hx2gt : s.card < x.2 := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hx2gt), mul_zero]
            · exfalso; exact hx1 (Prod.ext heq (by omega))
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hgt), zero_mul]
        rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq']
        have hmem : (1, s.card) ∈ Finset.antidiagonal (s.card + 1) :=
          Finset.mem_antidiagonal.mpr (by omega)
        simp only [hmem, ↓reduceIte]
      exact ⟨hmul_deg, hmul_coeff⟩

/-- **Vandermonde General-Position Perturbation (`vandermonde_general_position_perturbation`):**
Given any strict sign-representation `u : X → Fin r → ℝ`, `v : Y → Fin r → ℝ` of `M : Matrix X Y ℝ`
on finite `X, Y` with `0 < r`, there exists a perturbed family `u' : X → Fin r → ℝ` in general
position (`InGeneralPosition u'`) that preserves every strict sign inequality
`0 < M x y * dotProduct (u' x) (v y)`. -/
theorem vandermonde_general_position_perturbation {X Y : Type} [Fintype X] [Fintype Y]
    {r : ℕ} (_hr : 0 < r) {M : Matrix X Y ℝ}
    (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ)
    (huv : ∀ x y, 0 < M x y * dotProduct (u x) (v y)) :
    ∃ u' : X → Fin r → ℝ,
      InGeneralPosition u' ∧ ∀ x y, 0 < M x y * dotProduct (u' x) (v y) := by
  classical
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let w : X → Fin r → ℝ := fun x i => ((eX x).val : ℝ) ^ i.val
  let uPert : ℝ → X → Fin r → ℝ := fun t x i => u x i + t * w x i
  -- Step 1: For every subset `S ⊆ X` with `S.card ≤ r`, the `|S| × |S|` top-left minor
  -- determinant polynomial `p_S(t)` is nonzero (top coefficient = Vandermonde determinant).
  let leSubsets : Finset (Finset X) := Finset.univ.filter fun S : Finset X => S.card ≤ r
  let detPoly : Finset X → Polynomial ℝ := fun S =>
    if hS : S.card ≤ r then
      let k := S.card
      let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
      Matrix.det (Matrix.of fun a b : Fin k =>
        Polynomial.C (u (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hS⟩) +
          Polynomial.X * Polynomial.C (w (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hS⟩))
    else 1
  have hdetPoly_ne : ∀ S ∈ leSubsets, detPoly S ≠ 0 := by
    intro S hS
    have hcard : S.card ≤ r := (Finset.mem_filter.mp hS).2
    dsimp only [detPoly]
    simp only [hcard, ↓reduceDIte]
    let k := S.card
    let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let P : Matrix (Fin k) (Fin k) (Polynomial ℝ) :=
      Matrix.of fun a b =>
        Polynomial.C (u (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hcard⟩) +
          Polynomial.X * Polynomial.C (w (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hcard⟩)
    have hcoeff_k : P.det.coeff k =
        (Matrix.vandermonde fun a : Fin k => ((eX (eS a).1).val : ℝ)).det := by
      rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, Units.smul_def, zsmul_eq_mul]
      congr 1
      have hpc := (prod_linear_poly_coeff_card (Finset.univ : Finset (Fin k))
        (fun a => u (eS a).1 ⟨(σ a).val, lt_of_lt_of_le (σ a).isLt hcard⟩)
        (fun a => w (eS a).1 ⟨(σ a).val, lt_of_lt_of_le (σ a).isLt hcard⟩)).2
      rw [Finset.card_univ, Fintype.card_fin] at hpc
      have hP_eq : (∏ a : Fin k, P (σ a) a) =
          ∏ a : Fin k, (Polynomial.C (u (eS (σ a)).1 ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩) +
            Polynomial.X * Polynomial.C (w (eS (σ a)).1 ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩)) := by
        rfl
      have hpc' := (prod_linear_poly_coeff_card (Finset.univ : Finset (Fin k))
        (fun a => u (eS (σ a)).1 ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩)
        (fun a => w (eS (σ a)).1 ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩)).2
      rw [Finset.card_univ, Fintype.card_fin] at hpc'
      rw [hP_eq, hpc']
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [w]
    have hvand_ne : (Matrix.vandermonde fun a : Fin k => ((eX (eS a).1).val : ℝ)).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hlt : i < j := Finset.mem_Ioi.mp hj
      have hne : i ≠ j := ne_of_lt hlt
      have hene : ((eX (eS j).1).val : ℝ) ≠ ((eX (eS i).1).val : ℝ) := fun h =>
        hne (eS.injective (Subtype.ext (eX.injective (Fin.ext (Nat.cast_injective h.symm)))))
      exact sub_ne_zero.mpr hene
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_k
    exact hvand_ne hcoeff_k.symm
  -- Collect all roots of `detPoly S` across all `S` with `|S| ≤ r` into one finite set `bad`.
  let bad : Finset ℝ := leSubsets.biUnion fun S => (detPoly S).roots.toFinset
  -- Step 2: Choose `δ > 0` so all `t ∈ (0, δ)` preserve `0 < M x y * ⟨uPert t x, v y⟩`.
  by_cases hXY : Nonempty (X × Y)
  · have hXY_ne : (Finset.univ : Finset (X × Y)).Nonempty :=
      let ⟨p⟩ := hXY; ⟨p, Finset.mem_univ p⟩
    let m0 : ℝ := Finset.univ.inf' hXY_ne fun p => M p.1 p.2 * dotProduct (u p.1) (v p.2)
    have hm0_pos : 0 < m0 := (Finset.lt_inf'_iff hXY_ne).mpr fun p _ => huv p.1 p.2
    let L : ℝ := Finset.univ.sup' hXY_ne (fun p => |M p.1 p.2 * dotProduct (w p.1) (v p.2)|) + 1
    have hL_pos : 0 < L := by
      have h0 : 0 ≤ Finset.univ.sup' hXY_ne (fun p => |M p.1 p.2 * dotProduct (w p.1) (v p.2)|) :=
        le_trans (abs_nonneg _)
          (Finset.le_sup' (f := fun p : X × Y => |M p.1 p.2 * dotProduct (w p.1) (v p.2)|)
            (Finset.mem_univ hXY.some))
      linarith
    -- Pick `t = (m0 / L) / (k + 2)` avoiding the finite set `bad`.
    let seq : ℕ → ℝ := fun k => (m0 / L) / ((k : ℝ) + 2)
    have hseq_inj : Function.Injective seq := fun k₁ k₂ h => by
      dsimp only [seq] at h
      have hne : m0 / L ≠ 0 := ne_of_gt (div_pos hm0_pos hL_pos)
      have h1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
      have heq : (m0 / L) * ((k₂ : ℝ) + 2) = (m0 / L) * ((k₁ : ℝ) + 2) := by
        have h' := h
        rw [div_eq_div_iff h1 h2] at h'
        exact h'
      have hk_eq : (k₂ : ℝ) + 2 = (k₁ : ℝ) + 2 := mul_left_cancel₀ hne heq
      have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_injective hcast
    have hex_k : ∃ k : ℕ, seq k ∉ bad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range (bad.card + 1)).image seq ⊆ bad := fun y hy => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact hall k
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range] at hcard
      omega
    obtain ⟨k0, hk0⟩ := hex_k
    let t : ℝ := seq k0
    have ht_pos : 0 < t := div_pos (div_pos hm0_pos hL_pos) (by positivity)
    have ht_lt : t < m0 / L := by
      dsimp only [t, seq]
      exact div_lt_self (div_pos hm0_pos hL_pos) (by linarith [Nat.cast_nonneg (α := ℝ) k0])
    refine ⟨uPert t, ?_, ?_⟩
    · -- General position for `uPert t`: for every `S` with `|S| ≤ r`, the `|S| × |S|` minor
      -- `MS` has nonzero determinant, so the rows `(uPert t x)_{x ∈ S}` are linearly independent.
      intro S hSle
      have hS_mem : S ∈ leSubsets := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSle⟩
      have ht_nroot : (detPoly S).eval t ≠ 0 := fun h0 => by
        have hmem : t ∈ (detPoly S).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hdetPoly_ne S hS_mem)).mpr h0)
        exact hk0 (Finset.mem_biUnion.mpr ⟨S, hS_mem, hmem⟩)
      dsimp only [detPoly] at ht_nroot
      simp only [hSle, ↓reduceDIte] at ht_nroot
      let k := S.card
      let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let MS : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun a b => uPert t (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩
      have hMS_det : MS.det ≠ 0 := by
        have hev : (Polynomial.evalRingHom t)
            (Matrix.det (Matrix.of fun a b : Fin k =>
              Polynomial.C (u (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩) +
                Polynomial.X * Polynomial.C (w (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩))) =
            MS.det := by
          rw [RingHom.map_det]
          congr 1; ext a b
          change Polynomial.eval t
            (Polynomial.C (u (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩) +
              Polynomial.X * Polynomial.C (w (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩)) =
            uPert t (eS a).1 ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩
          simp only [uPert, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
        rw [← hev]
        exact ht_nroot
      have hli0 : LinearIndependent ℝ (fun a : Fin k => fun b : Fin k => MS a b) :=
        Matrix.linearIndependent_rows_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMS_det))
      rw [linearIndependent_iff'] at hli0 ⊢
      intro s g hsum x hx
      have hsum0 : ∑ a ∈ s.map ⟨eS.symm, eS.symm.injective⟩,
          g (eS a) • (fun b : Fin k => MS a b) = 0 := by
        ext b
        have hb := congrFun hsum ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb ⊢
        rw [Finset.sum_map]
        simpa [MS] using hb
      have h0 := hli0 (s.map ⟨eS.symm, eS.symm.injective⟩) (fun a => g (eS a)) hsum0 (eS.symm x)
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      simpa using h0
    · intro x y
      have hdot : dotProduct (uPert t x) (v y) = dotProduct (u x) (v y) + t * dotProduct (w x) (v y) := by
        dsimp only [dotProduct, uPert]
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hdot, mul_add]
      have h1 : m0 ≤ M x y * dotProduct (u x) (v y) :=
        Finset.inf'_le (f := fun p : X × Y => M p.1 p.2 * dotProduct (u p.1) (v p.2))
          (Finset.mem_univ (x, y))
      have h2 : |M x y * dotProduct (w x) (v y)| ≤ L := by
        have hle := Finset.le_sup'
          (f := fun p : X × Y => |M p.1 p.2 * dotProduct (w p.1) (v p.2)|)
          (Finset.mem_univ (x, y))
        dsimp only [L]; linarith
      have h3 : -(t * L) ≤ M x y * (t * dotProduct (w x) (v y)) := by
        have habs : |M x y * (t * dotProduct (w x) (v y))| ≤ t * L := by
          rw [show M x y * (t * dotProduct (w x) (v y)) =
            t * (M x y * dotProduct (w x) (v y)) by ring, abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left h2 (le_of_lt ht_pos)
        exact (abs_le.mp habs).1
      have h4 : t * L < m0 := (lt_div_iff₀ hL_pos).mp ht_lt
      linarith
  · -- Empty `X × Y`: `w` itself is already in general position when `r ≤ |X|`, wait: if `X` is
    -- empty then `InGeneralPosition` is vacuous; if `Y` is empty, `M x y * ...` is vacuous!
    refine ⟨w, fun S hSle => ?_, fun x y => False.elim (hXY ⟨(x, y)⟩)⟩
    let k := S.card
    let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let M0 : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.vandermonde fun a : Fin k => ((eX (eS a).1).val : ℝ)
    have hM0_det : M0.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr fun h =>
        hne (eS.injective (Subtype.ext (eX.injective (Fin.ext (Nat.cast_injective h.symm)))))
    have hli0 : LinearIndependent ℝ (fun a : Fin k => fun b : Fin k => M0 a b) :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM0_det))
    rw [linearIndependent_iff'] at hli0 ⊢
    intro t g hsum x hx
    have hsum0 : ∑ a ∈ t.map ⟨eS.symm, eS.symm.injective⟩, g (eS a) • (fun b : Fin k => M0 a b) = 0 := by
      ext b
      have hb := congrFun hsum ⟨b.val, lt_of_lt_of_le b.isLt hSle⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb ⊢
      rw [Finset.sum_map]
      simpa [M0, Matrix.vandermonde, w] using hb
    have h0 := hli0 (t.map ⟨eS.symm, eS.symm.injective⟩) (fun a => g (eS a)) hsum0 (eS.symm x)
      (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa using h0

/-! ## Section 4: Razborov–Sherstov Theorem 2.1, Forster's Bound, & Walsh–Hadamard Contrast -/

/-- Operator norm bound `‖Ψ‖_op ≤ S_op` in bilinear Rayleigh-quotient form. -/
def HasOpNormLe {X Y : Type} [Fintype X] [Fintype Y] (Ψ : Matrix X Y ℝ) (S_op : ℝ) : Prop :=
  ∀ (u : X → ℝ) (v : Y → ℝ),
    |dotProduct u (Ψ *ᵥ v)| ≤ S_op * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)

/-- **Razborov–Sherstov Generalized Smooth-Dual Sign-Rank Lower Bound (RS10 Theorem 2.1):**
For ANY finite nonempty `X, Y`, ANY sign matrix `M : Matrix X Y ℝ`, ANY real matrix
`Ψ : Matrix X Y ℝ` with `HasOpNormLe Ψ S_op` (`0 ≤ S_op`), ANY threshold `γ > 0`, and ANY exception
set `E : Finset (X × Y)` containing all entries where `M x y * Ψ x y < γ` (requiring NO sign
agreement on `E`!):
1. `γ * |X| * |Y| / signRank M ≤ S_op * √(|X| * |Y|) + ∑_{(x, y) ∈ E} (γ + |Ψ x y|)`.
2. Consequently, either
   `γ * √(|X| * |Y|) ≤ 2 * signRank M * S_op` or
   `γ * |X| * |Y| ≤ 2 * signRank M * ∑_{(x, y) ∈ E} (γ + |Ψ x y|)`.
3. In the smooth-everywhere case `E = ∅`, `γ * √(|X| * |Y|) ≤ signRank M * S_op`. -/
theorem rs10_theorem_2_1_signRank_lb {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (Ψ : Matrix X Y ℝ) (E : Finset (X × Y))
    (γ S_op : ℝ) (hγ : 0 < γ) (hS_nn : 0 ≤ S_op)
    (hSmooth : ∀ p : X × Y, p ∉ E → γ ≤ M p.1 p.2 * Ψ p.1 p.2)
    (hOp : HasOpNormLe Ψ S_op) :
    (γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (signRank M : ℝ) ≤
      S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) +
        ∑ p ∈ E, (γ + |Ψ p.1 p.2|)) ∧
    ((γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        2 * (signRank M : ℝ) * S_op) ∨
      (γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        2 * (signRank M : ℝ) * ∑ p ∈ E, (γ + |Ψ p.1 p.2|))) ∧
    (E = ∅ → γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (signRank M : ℝ) * S_op) := by
  classical
  let r : ℕ := signRank M
  have hr_pos : 0 < r := signRank_pos hM
  have hr_le_X : r ≤ Fintype.card X := (signRank_le_min_card hM).trans (min_le_left _ _)
  obtain ⟨u0, v0, huv0⟩ := signRank_spec hM
  -- Perturb `u0` into general position via Vandermonde perturbation, then put into radial
  -- isotropic position via Forster's theorem (`forster_radial_isotropic_position`).
  obtain ⟨u1, hgp, huv1⟩ := vandermonde_general_position_perturbation hr_pos u0 v0 huv0
  obtain ⟨A, hA_det, hAu_ne, huHat_norm, hiso_q, _⟩ :=
    forster_radial_isotropic_position hr_pos hr_le_X hgp
  let AinvT : Matrix (Fin r) (Fin r) ℝ := (A⁻¹)ᵀ
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  have huv_inv : ∀ x y, dotProduct (A *ᵥ u1 x) (AinvT *ᵥ v0 y) = dotProduct (u1 x) (v0 y) := by
    intro x y
    calc dotProduct (A *ᵥ u1 x) (AinvT *ᵥ v0 y)
        = dotProduct (AinvTᵀ *ᵥ (A *ᵥ u1 x)) (v0 y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct ((A⁻¹ * A) *ᵥ u1 x) (v0 y) := by
          dsimp only [AinvT]; rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct (u1 x) (v0 y) := by rw [hAinv_mul, Matrix.one_mulVec]
  have hAv_ne : ∀ y : Y, AinvT *ᵥ v0 y ≠ 0 := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    intro y h0
    have h1 := huv_inv x0 y
    rw [h0, dotProduct_zero] at h1
    have hlt := huv1 x0 y
    rw [← h1, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  let uHat : X → Fin r → ℝ := fun x =>
    (Real.sqrt (dotProduct (A *ᵥ u1 x) (A *ᵥ u1 x)))⁻¹ • (A *ᵥ u1 x)
  let vHat : Y → Fin r → ℝ := fun y =>
    (Real.sqrt (dotProduct (AinvT *ᵥ v0 y) (AinvT *ᵥ v0 y)))⁻¹ • (AinvT *ᵥ v0 y)
  have hvHat_norm : ∀ y : Y, dotProduct (vHat y) (vHat y) = 1 := fun y =>
    normalize_dotProduct_eq_one (hAv_ne y)
  have hsign_hat : ∀ x y, 0 < M x y * dotProduct (uHat x) (vHat y) := by
    intro x y
    have hnx : 0 < dotProduct (A *ᵥ u1 x) (A *ᵥ u1 x) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h0 => hAu_ne x (dotProduct_self_eq_zero.mp h0.symm))
    have hny : 0 < dotProduct (AinvT *ᵥ v0 y) (AinvT *ᵥ v0 y) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h0 => hAv_ne y (dotProduct_self_eq_zero.mp h0.symm))
    dsimp only [uHat, vHat]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, huv_inv x y]
    have heq : M x y * ((Real.sqrt (dotProduct (A *ᵥ u1 x) (A *ᵥ u1 x)))⁻¹ *
        ((Real.sqrt (dotProduct (AinvT *ᵥ v0 y) (AinvT *ᵥ v0 y)))⁻¹ * dotProduct (u1 x) (v0 y))) =
        ((Real.sqrt (dotProduct (A *ᵥ u1 x) (A *ᵥ u1 x)))⁻¹ *
          (Real.sqrt (dotProduct (AinvT *ᵥ v0 y) (AinvT *ᵥ v0 y)))⁻¹) *
          (M x y * dotProduct (u1 x) (v0 y)) := by ring
    rw [heq]
    exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hnx))
      (inv_pos.mpr (Real.sqrt_pos.mpr hny))) (huv1 x y)
  -- Pointwise key inequality for EVERY `(x, y) ∈ X × Y`.
  have hpt : ∀ x y,
      γ * dotProduct (uHat x) (vHat y) ^ 2 - Ψ x y * dotProduct (uHat x) (vHat y) ≤
        if (x, y) ∈ E then γ + |Ψ x y| else 0 := by
    intro x y
    have hdot_le1 : |dotProduct (uHat x) (vHat y)| ≤ 1 :=
      abs_dotProduct_le_one (huHat_norm x) (hvHat_norm y)
    have hsq_le_abs : dotProduct (uHat x) (vHat y) ^ 2 ≤ |dotProduct (uHat x) (vHat y)| := by
      nlinarith [abs_nonneg (dotProduct (uHat x) (vHat y)), sq_abs (dotProduct (uHat x) (vHat y))]
    have hsq_le1 : dotProduct (uHat x) (vHat y) ^ 2 ≤ 1 := hsq_le_abs.trans hdot_le1
    by_cases hE : (x, y) ∈ E
    · simp only [hE, ↓reduceIte]
      have h1 : γ * dotProduct (uHat x) (vHat y) ^ 2 ≤ γ := by
        calc γ * dotProduct (uHat x) (vHat y) ^ 2 ≤ γ * 1 :=
              mul_le_mul_of_nonneg_left hsq_le1 (le_of_lt hγ)
          _ = γ := mul_one _
      have h2 : -(Ψ x y * dotProduct (uHat x) (vHat y)) ≤ |Ψ x y| := by
        calc -(Ψ x y * dotProduct (uHat x) (vHat y))
            ≤ |Ψ x y * dotProduct (uHat x) (vHat y)| := neg_le_abs _
          _ = |Ψ x y| * |dotProduct (uHat x) (vHat y)| := abs_mul _ _
          _ ≤ |Ψ x y| * 1 := mul_le_mul_of_nonneg_left hdot_le1 (abs_nonneg _)
          _ = |Ψ x y| := mul_one _
      linarith
    · simp only [hE, ↓reduceIte]
      have hsm := hSmooth (x, y) hE
      have hMdot_abs : M x y * dotProduct (uHat x) (vHat y) = |dotProduct (uHat x) (vHat y)| := by
        have hpos := hsign_hat x y
        rcases hM x y with h1 | h1
        · rw [h1, one_mul] at hpos ⊢; exact (abs_of_pos hpos).symm
        · rw [h1, neg_one_mul] at hpos ⊢; exact (abs_of_neg (by linarith)).symm
      have hprod_eq : Ψ x y * dotProduct (uHat x) (vHat y) =
          (M x y * Ψ x y) * |dotProduct (uHat x) (vHat y)| := by
        calc Ψ x y * dotProduct (uHat x) (vHat y)
            = (M x y ^ 2) * (Ψ x y * dotProduct (uHat x) (vHat y)) := by
              rw [hM.sq_eq_one, one_mul]
          _ = (M x y * Ψ x y) * (M x y * dotProduct (uHat x) (vHat y)) := by ring
          _ = (M x y * Ψ x y) * |dotProduct (uHat x) (vHat y)| := by rw [hMdot_abs]
      rw [hprod_eq]
      have hge : γ * dotProduct (uHat x) (vHat y) ^ 2 ≤
          (M x y * Ψ x y) * |dotProduct (uHat x) (vHat y)| :=
        (mul_le_mul_of_nonneg_left hsq_le_abs (le_of_lt hγ)).trans
          (mul_le_mul_of_nonneg_right hsm (abs_nonneg _))
      linarith
  -- Sum the pointwise inequality over all `(x, y) ∈ X × Y`.
  have hsum_sq : (∑ x : X, ∑ y : Y, dotProduct (uHat x) (vHat y) ^ 2) =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) := by
    rw [Finset.sum_comm]
    have hy : ∀ y : Y, (∑ x : X, dotProduct (uHat x) (vHat y) ^ 2) =
        (Fintype.card X : ℝ) / (r : ℝ) := fun y => by
      simp_rw [dotProduct_comm _ (vHat y)]
      rw [hiso_q (vHat y), hvHat_norm y, mul_one]
    simp_rw [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_E : (∑ x : X, ∑ y : Y, if (x, y) ∈ E then γ + |Ψ x y| else 0) =
      ∑ p ∈ E, (γ + |Ψ p.1 p.2|) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    congr 1; ext p; simp
  have hinner_ub : (∑ x : X, ∑ y : Y, Ψ x y * dotProduct (uHat x) (vHat y)) ≤
      S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hrew : (∑ x : X, ∑ y : Y, Ψ x y * dotProduct (uHat x) (vHat y)) =
        ∑ j : Fin r, dotProduct (fun x => uHat x j) (Ψ *ᵥ (fun y => vHat y j)) := by
      have hx : ∀ j : Fin r, dotProduct (fun x => uHat x j) (Ψ *ᵥ (fun y => vHat y j)) =
          ∑ x : X, ∑ y : Y, Ψ x y * (uHat x j * vHat y j) := fun j => by
        dsimp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hx]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [dotProduct]; rw [Finset.mul_sum]
    rw [hrew]
    have hu_sum : (∑ j : Fin r, dotProduct (fun x => uHat x j) (fun x => uHat x j)) =
        (Fintype.card X : ℝ) := by
      dsimp only [dotProduct]
      rw [Finset.sum_comm]
      simp_rw [show ∀ x : X, (∑ j : Fin r, uHat x j * uHat x j) = 1 from huHat_norm]
      simp
    have hv_sum : (∑ j : Fin r, dotProduct (fun y => vHat y j) (fun y => vHat y j)) =
        (Fintype.card Y : ℝ) := by
      dsimp only [dotProduct]
      rw [Finset.sum_comm]
      simp_rw [show ∀ y : Y, (∑ j : Fin r, vHat y j * vHat y j) = 1 from hvHat_norm]
      simp
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
      (fun j => Real.sqrt (dotProduct (fun x => uHat x j) (fun x => uHat x j)))
      (fun j => Real.sqrt (dotProduct (fun y => vHat y j) (fun y => vHat y j)))
    rw [show (∑ j : Fin r, Real.sqrt (dotProduct (fun x => uHat x j) (fun x => uHat x j)) ^ 2) =
          (Fintype.card X : ℝ) from by
        rw [← hu_sum]
        exact Finset.sum_congr rfl fun _ _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),
      show (∑ j : Fin r, Real.sqrt (dotProduct (fun y => vHat y j) (fun y => vHat y j)) ^ 2) =
          (Fintype.card Y : ℝ) from by
        rw [← hv_sum]
        exact Finset.sum_congr rfl fun _ _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)] at hcs
    calc
      ∑ j : Fin r, dotProduct (fun x => uHat x j) (Ψ *ᵥ (fun y => vHat y j))
        ≤ ∑ j : Fin r, |dotProduct (fun x => uHat x j) (Ψ *ᵥ (fun y => vHat y j))| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ j : Fin r, S_op * Real.sqrt (dotProduct (fun x => uHat x j) (fun x => uHat x j)) *
            Real.sqrt (dotProduct (fun y => vHat y j) (fun y => vHat y j)) :=
          Finset.sum_le_sum fun j _ => hOp _ _
      _ = S_op * ∑ j : Fin r,
            Real.sqrt (dotProduct (fun x => uHat x j) (fun x => uHat x j)) *
            Real.sqrt (dotProduct (fun y => vHat y j) (fun y => vHat y j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ S_op * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs hS_nn
      _ = S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hmain : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) ≤
      S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) +
        ∑ p ∈ E, (γ + |Ψ p.1 p.2|) := by
    have hsum_pt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
    rw [hsum_sq, hsum_E] at hsum_pt
    rw [mul_div_assoc]
    linarith
  have hXY_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr hXY_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hclear : ∀ C : ℝ, 0 < C →
      γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / C ≤
        S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) →
      γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ C * S_op := by
    intro C hC h1
    have h2 : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        C * S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      rw [div_le_iff₀ hC] at h1; linarith
    have h3 : (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        (C * S_op) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      calc (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
            Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
          = γ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := mul_assoc _ _ _
        _ = γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [Real.mul_self_sqrt (le_of_lt hXY_pos)]
        _ ≤ (C * S_op) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := h2
    exact le_of_mul_le_mul_right h3 hsqrt_pos
  refine ⟨hmain, ?_, ?_⟩
  · by_cases hE_big :
        γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
          2 * (r : ℝ) * ∑ p ∈ E, (γ + |Ψ p.1 p.2|)
    · exact Or.inr hE_big
    · left
      have hE_lt : (∑ p ∈ E, (γ + |Ψ p.1 p.2|)) <
          γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
        linarith [lt_of_not_ge hE_big]
      have hhalf : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) ≤
          S_op * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        have hsub : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (r : ℝ) -
            γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) =
            γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * (r : ℝ)) := by ring
        linarith
      exact hclear (2 * (r : ℝ)) (by positivity) hhalf
  · intro hE0
    rw [hE0, Finset.sum_empty, add_zero] at hmain
    exact hclear (r : ℝ) hr_rpos hmain

/-- **Forster's Spectral Sign-Rank Lower Bound (Forster 2002):**
For any finite nonempty sign matrix `M : Matrix X Y ℝ` with `HasOpNormLe M S_op` (`0 ≤ S_op`),
`√(|X| · |Y|) ≤ signRank M · S_op`. -/
theorem forster_spectral_signRank_lb {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {S_op : ℝ} (hS_nn : 0 ≤ S_op)
    (hOp : HasOpNormLe M S_op) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (signRank M : ℝ) * S_op := by
  have h := (rs10_theorem_2_1_signRank_lb hM M ∅ 1 S_op zero_lt_one hS_nn
    (fun p _ => by rw [show M p.1 p.2 * M p.1 p.2 = M p.1 p.2 ^ 2 by ring, hM.sq_eq_one]) hOp).2.2 rfl
  simpa using h

/-- The `n`-bit inner product mod 2 Boolean function `IP_n(x, y) = ⨁_i (x_i ∧ y_i)`. -/
def ipBool (n : ℕ) (x y : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i && y i)) false

/-- The `2^n × 2^n` Walsh–Hadamard sign matrix `H_n(x, y) = (-1)^{⟨x, y⟩}`. -/
def hadamardMatrix (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y => sgn (ipBool n x y)

private theorem sgn_ipBool_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    sgn (ipBool n x y) = ∏ i : Fin n, if x i && y i then (-1 : ℝ) else 1 := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      sgn (l.foldl (fun acc i => xor acc (x i && y i)) init) =
        sgn init * (l.map fun i => if x i && y i then (-1 : ℝ) else 1).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
        have hxor : sgn (xor init (x a && y a)) =
            sgn init * (if x a && y a then (-1 : ℝ) else 1) := by
          cases init <;> cases x a <;> cases y a <;> simp [sgn]
        rw [hxor]; ring
  dsimp only [ipBool]
  rw [hfold, show sgn false = 1 by rfl, one_mul]
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hfin]

/-- Exact orthogonality of `hadamardMatrix n`: `H_nᵀ * H_n = 2^n • 1`. -/
theorem hadamardMatrix_transpose_mul (n : ℕ) :
    (hadamardMatrix n)ᵀ * hadamardMatrix n = ((2 ^ n : ℕ) : ℝ) • 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hadamardMatrix, sgn_ipBool_eq_prod]
  have hterm : ∀ z : Fin n → Bool,
      (∏ i : Fin n, if z i && x i then (-1 : ℝ) else 1) *
        (∏ i : Fin n, if z i && y i then (-1 : ℝ) else 1) =
        ∏ i : Fin n, if z i && xor (x i) (y i) then (-1 : ℝ) else 1 := fun z => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases z i <;> cases x i <;> cases y i <;> norm_num
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if b && xor (x i) (y i) then (-1 : ℝ) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte, mul_zero]
    obtain ⟨i0, hi0⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    have hxor : xor (x i0) (y i0) = true := by
      cases hx : x i0 <;> cases hy : y i0 <;> simp_all
    simp [hxor]

/-- Operator norm bound `‖H_n‖_op ≤ √(2^n)` for the Walsh–Hadamard matrix. -/
theorem hadamardMatrix_opNorm_le (n : ℕ) :
    HasOpNormLe (hadamardMatrix n) (Real.sqrt ((2 ^ n : ℕ) : ℝ)) := by
  intro u v
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n → Bool))
    (fun x => |u x|) (fun x => |(hadamardMatrix n *ᵥ v) x|)
  have hHv_norm : dotProduct (hadamardMatrix n *ᵥ v) (hadamardMatrix n *ᵥ v) =
      ((2 ^ n : ℕ) : ℝ) * dotProduct v v := by
    calc dotProduct (hadamardMatrix n *ᵥ v) (hadamardMatrix n *ᵥ v)
        = dotProduct v (((hadamardMatrix n)ᵀ * hadamardMatrix n) *ᵥ v) :=
          dotProduct_mulVec_self (hadamardMatrix n) v
      _ = dotProduct v ((((2 ^ n : ℕ) : ℝ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)) *ᵥ v) := by
          rw [hadamardMatrix_transpose_mul]
      _ = ((2 ^ n : ℕ) : ℝ) * dotProduct v v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : |dotProduct u (hadamardMatrix n *ᵥ v)| ≤
      Real.sqrt (dotProduct u u) *
        Real.sqrt (dotProduct (hadamardMatrix n *ᵥ v) (hadamardMatrix n *ᵥ v)) := by
    calc |dotProduct u (hadamardMatrix n *ᵥ v)|
        ≤ ∑ x : Fin n → Bool, |u x * (hadamardMatrix n *ᵥ v) x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin n → Bool, |u x| * |(hadamardMatrix n *ᵥ v) x| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ Real.sqrt (∑ x : Fin n → Bool, |u x| ^ 2) *
            Real.sqrt (∑ x : Fin n → Bool, |(hadamardMatrix n *ᵥ v) x| ^ 2) := hcs
      _ = Real.sqrt (dotProduct u u) *
            Real.sqrt (dotProduct (hadamardMatrix n *ᵥ v) (hadamardMatrix n *ᵥ v)) := by
          simp [dotProduct, sq]
  rw [hHv_norm, Real.sqrt_mul (Nat.cast_nonneg _)] at h1
  linarith

/-- **Forster's Exponential Sign-Rank Lower Bound for Inner Product (`hadamard_ip_signRank_lb`):**
For every `n : ℕ`, `2 ^ (n / 2) ≤ signRank (hadamardMatrix n)` (sharply `√(2^n) ≤ signRank H_n`). -/
theorem hadamard_ip_signRank_lb (n : ℕ) :
    Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤ (signRank (hadamardMatrix n) : ℝ) ∧
    (2 ^ (n / 2) : ℕ) ≤ signRank (hadamardMatrix n) := by
  have hM : IsSignMatrix (hadamardMatrix n) := isSignMatrix_sgnMatrix (ipBool n)
  have hforst := forster_spectral_signRank_lb hM (Real.sqrt_nonneg _) (hadamardMatrix_opNorm_le n)
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by simp
  rw [hcard, Real.sqrt_mul_self (Nat.cast_nonneg _)] at hforst
  have hsqrt_pos : 0 < Real.sqrt ((2 ^ n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsr : Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤ (signRank (hadamardMatrix n) : ℝ) := by
    have hmul : Real.sqrt ((2 ^ n : ℕ) : ℝ) * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
        (signRank (hadamardMatrix n) : ℝ) * Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact le_of_mul_le_mul_right hmul hsqrt_pos
  refine ⟨hsr, ?_⟩
  have hle_real : ((2 ^ (n / 2) : ℕ) : ℝ) ≤ (signRank (hadamardMatrix n) : ℝ) := by
    have hsq_le : ((2 ^ (n / 2) : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hnat : (2 ^ (n / 2)) ^ 2 ≤ 2 ^ n := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    exact hsq_le.trans hsr
  exact_mod_cast hle_real

end PNP.RS10ForsterSignRankCore
