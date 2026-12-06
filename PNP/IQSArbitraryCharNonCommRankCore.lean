/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Ivanyos–Qiao–Subrahmanyam Arbitrary-Characteristic Non-Commutative Rank and Wong Sequences

This module formalizes the deterministic polynomial-time non-commutative rank (`ncRank`)
algorithm and structural duality of Gábor Ivanyos, Youming Qiao, and K. V. Subrahmanyam
(*Constructive Non-Commutative Rank Computation Is in Deterministic Polynomial Time Over
Arbitrary Fields*, *Comput. Complex.* 27(4):561–593, 2018, `doi:10.1007/s00037-018-0165-7`,
`arXiv:1512.03531`), working uniformly over **every field `F`** including positive-characteristic
and small finite fields (`ZMod 2`, `ZMod 3`, `ZMod p`):

1. **Shrunk Subspaces and Quantitative Blow-Up Rank Ceilings (`Section 1`):**
   - Defines `InMatrixSpan A M`, `IsCShrunk A V c`, and `IsFullNCRankFR A` (Fortin–Reutenauer
     shrunk-subspace characterization of non-commutative rank).
   - Proves `cShrunk_implies_blowup_rank_le`: any `c`-shrunk subspace `V` (`dim A(V) + c ≤ dim V`)
     enforces `(kronPencilEval A B).rank + d * c ≤ n * d` for every blow-up dimension `d` and
     every `B : MatrixTuple F m d`, over arbitrary fields `F`.
2. **Second Wong Sequences and Exact Shrunk-Subspace Optimality (`Section 2`):**
   - Defines the second Wong sequence `wongSeq A A₀ k` (`W_0 = ⊥`, `W_{k+1} = A₀⁻¹(A(W_k))`)
     over any `[Field F]`.
   - Proves monotonicity (`wongSeq_mono`), `W_1 = ker A₀` (`wongSeq_one`), stabilization within
     at most `n` steps (`wongSeq_stabilizes_at_n`), and the **Wong Optimality Theorem**
     (`wongSeq_limit_shrunk_of_contained`): whenever `A(W_n) ≤ range A₀`, `W_n` is an exact
     `(n - A₀.rank)`-shrunk subspace certifying that no blow-up of any dimension `d` can exceed
     `d * A₀.rank`.
3. **Arbitrary-Characteristic Block Upper-Triangular Blow-Up Augmentation (`Section 3`):**
   - Defines `BlockUTMatrix A₀ M` and proves the block upper-triangular rank lower bound
     `blockUTMatrix_rank_ge` (`d * A₀.rank ≤ M.rank`) and the strict-increment theorem
     `blockUTMatrix_rank_strict_gt` (`d * A₀.rank + 1 ≤ M.rank` whenever a top-block vector
     outside `range A₀` lies in `range M`).
   - Proves by induction on `k` (`wong_mem_implies_blockUT_kernel`) that every vector
     `v ∈ wongSeq A A₀ k` lifts to the `0`-th block of a kernel vector of a strictly
     upper-triangular blow-up `A₀ ⊗ I_d + ∑_i A_i ⊗ U_i`, yielding the **Full `IQS '18`
     Arbitrary-Field Wong Dichotomy** (`iqs_wong_sequence_dichotomy`): for every `A₀ ∈ span(A)`
     over any field `F` (including `ZMod 2`, `ZMod 3`), **either** `wongSeq A A₀ n` certifies
     exact `ncRank` optimality (`∀ d B, rank(∑ A_i ⊗ B_i) ≤ d * A₀.rank`), **or** an explicit
     blow-up `B` strictly beats `d * A₀.rank` (`d * A₀.rank + 1 ≤ rank(∑ A_i ⊗ B_i)`).
4. **Polynomial Arithmetic Complexity Bounds (`Section 4`):**
   - Formalizes the `IQS '18` Wong-sequence arithmetic step bound `iqsStepBound m n` and
     polynomial total complexity `iqsTotalPolyBound m n` across at most `n` rank-augmentation
     phases, highlighting that unlike characteristic-`0` operator scaling, `IQS '18` runs
     deterministically over arbitrary fields including `char > 0`.
5. **Choice-Free `ZMod 2` and `ZMod 3` Shrunk-Subspace & Wong-Sequence Witnesses (`Section 5`):**
   - Constructs the explicit `3 × 3` matrix space `iqsShrunkWitnessTuple R` with pivot
     `A₀ = A_0 + A_2` of rank `2`, proving over every field `F` (and verifying choice-free by
     `decide` over `ZMod 2` and `ZMod 3`) that the Wong sequence strictly ascends
     `W_0 ⊊ W_1 ⊊ W_2 = W_3`, stabilizing at the `1`-shrunk subspace `span(e_0, e_1)` mapped into
     `span(e_0)`, together with the sharp `commRank = 2 < ncRank = 3` witness `skew3Tuple` over
     `ZMod 2` and `ZMod 3`.

## Prior art and partitioning

This module is cleanly partitioned from the sparse-orbit formalization in
`https://github.com/cslib-community/cslib-frontier` (`SparseOrbit.lean`), addressing
arbitrary-characteristic non-commutative rank via Wong sequences and Fortin–Reutenauer shrunk
subspaces.
-/

set_option autoImplicit false

namespace PNP.IQSArbitraryCharNonCommRankCore

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore

/-! ## Section 1: Matrix Spaces, Shrunk Subspaces, and Blow-Up Rank Ceilings -/

/-- A linear matrix space spanned by an `m`-tuple of `n × n` matrices over a field `F`. -/
abbrev MatrixSpace (F : Type*) (m n : Nat) : Type _ :=
  MatrixTuple F m n

/-- Membership of a matrix `M` in the `F`-linear span of a matrix tuple `A`. -/
def InMatrixSpan {F : Type*} [Semiring F] {m n : Nat}
    (A : MatrixSpace F m n) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ c : Fin m → F, M = ∑ i : Fin m, c i • A i

/-- Every matrix in `InMatrixSpan A` maps any vector `v ∈ V` into `imageSubspace A V`. -/
theorem inMatrixSpan_mulVec_mem {F : Type*} [Field F] {m n : Nat}
    {A : MatrixSpace F m n} {M : Matrix (Fin n) (Fin n) F}
    (hM : InMatrixSpan A M) (V : Submodule F (Fin n → F))
    {v : Fin n → F} (hv : v ∈ V) :
    M.mulVec v ∈ imageSubspace A V := by
  obtain ⟨c, rfl⟩ := hM
  have hvec : (∑ i : Fin m, c i • A i).mulVec v = ∑ i : Fin m, c i • (A i).mulVec v := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hvec]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mulVec_mem_imageSubspace A V i hv)

/-- Explicit finite-sum characterization of membership in `imageSubspace A V`:
`y ∈ imageSubspace A V ↔ ∃ u : Fin m → (Fin n → F), (∀ i, u i ∈ V) ∧ y = ∑ i, A_i *ᵥ u_i`. -/
theorem mem_imageSubspace_iff {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (V : Submodule F (Fin n → F)) (y : Fin n → F) :
    y ∈ imageSubspace A V ↔
      ∃ u : Fin m → (Fin n → F), (∀ i : Fin m, u i ∈ V) ∧ y = ∑ i : Fin m, (A i).mulVec (u i) := by
  constructor
  · intro hy
    have hsup : ∀ (S : Finset (Fin m)) (z : Fin n → F),
        z ∈ S.sup (fun i => Submodule.map (A i).mulVecLin V) →
        ∃ u : Fin m → (Fin n → F), (∀ i : Fin m, u i ∈ V) ∧ z = ∑ i ∈ S, (A i).mulVec (u i) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
          intro z hz
          rw [Finset.sup_empty, Submodule.mem_bot] at hz
          subst hz
          exact ⟨fun _ => 0, fun _ => V.zero_mem, by simp⟩
      | @insert j S' hj ih =>
          intro z hz
          rw [Finset.sup_insert] at hz
          obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨v, hv, rfl⟩ := hz₁
          obtain ⟨u, hu_mem, rfl⟩ := ih z₂ hz₂
          refine ⟨fun i => if i = j then v else u i, fun i => by
            by_cases hi : i = j
            · simp only [hi, ↓reduceIte]; exact hv
            · simp only [hi, ↓reduceIte]; exact hu_mem i, ?_⟩
          rw [Finset.sum_insert hj]
          simp only [↓reduceIte, Matrix.mulVecLin_apply]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ j := fun h => hj (h ▸ hi)
          simp [hne]
    have hmem : y ∈ (Finset.univ : Finset (Fin m)).sup
        (fun i => Submodule.map (A i).mulVecLin V) := by
      simpa only [imageSubspace, Finset.sup_univ_eq_iSup] using hy
    exact hsup Finset.univ y hmem
  · rintro ⟨u, hu, rfl⟩
    exact Submodule.sum_mem _ fun i _ => mulVec_mem_imageSubspace A V i (hu i)

/-- A subspace `V ≤ F^n` is `c`-shrunk under `A` when `dim A(V) + c ≤ dim V`. -/
def IsCShrunk {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (V : Submodule F (Fin n → F)) (c : Nat) : Prop :=
  Module.finrank F (imageSubspace A V) + c ≤ Module.finrank F V

/-- Shrunk-subspace defect `dim V - dim A(V)` of a subspace `V` under `A`. -/
noncomputable def shrunkDefect {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (V : Submodule F (Fin n → F)) : Nat :=
  Module.finrank F V - Module.finrank F (imageSubspace A V)

/-- Fortin–Reutenauer full non-commutative rank predicate over arbitrary fields:
no subspace `V ≤ F^n` is shrunk (`∀ V, dim V ≤ dim A(V)`). -/
def IsFullNCRankFR {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) : Prop :=
  ∀ V : Submodule F (Fin n → F), Module.finrank F V ≤ Module.finrank F (imageSubspace A V)

/-- `IsFullNCRankFR A` holds if and only if `A` admits no shrunk subspace. -/
theorem isFullNCRankFR_iff_not_hasShrunkSubspace {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) :
    IsFullNCRankFR A ↔ ¬ HasShrunkSubspace A := by
  unfold IsFullNCRankFR HasShrunkSubspace
  push Not
  rfl

/-- **Quantitative `c`-Shrunk Blow-Up Ceiling (`cShrunk_implies_blowup_rank_le`):**
Any `c`-shrunk subspace `V` caps every `d`-blow-up rank at `d * (n - c)`
(`rank(∑_i A_i ⊗ B_i) + d * c ≤ n * d`), uniformly over every field `F`. -/
theorem cShrunk_implies_blowup_rank_le {F : Type*} [Field F] {m n d c : Nat}
    (A : MatrixSpace F m n) (B : MatrixTuple F m d)
    {V : Submodule F (Fin n → F)} (hsh : IsCShrunk A V c) :
    (kronPencilEval A B).rank + d * c ≤ n * d := by
  have h1 := kronPencilEval_rank_le_of_subspace A B V
  have h2 : d * (Module.finrank F (imageSubspace A V) + c) ≤ d * Module.finrank F V :=
    Nat.mul_le_mul_left d hsh
  rw [Nat.mul_add] at h2
  omega

/-- Every matrix `A₀ ∈ InMatrixSpan A` obeys the Fortin–Reutenauer upper bound
`A₀.rank + shrunkDefect A V ≤ n` for every subspace `V ≤ F^n`. -/
theorem rank_le_of_inMatrixSpan_subspace {F : Type*} [Field F] {m n : Nat}
    {A : MatrixSpace F m n} {A₀ : Matrix (Fin n) (Fin n) F}
    (hspan : InMatrixSpan A A₀) (V : Submodule F (Fin n → F)) :
    Module.finrank F V + A₀.rank ≤ n + Module.finrank F (imageSubspace A V) := by
  obtain ⟨c, rfl⟩ := hspan
  let B1 : MatrixTuple F m 1 := fun i => Matrix.of fun _ _ => c i
  have h1 := kronPencilEval_rank_le_of_subspace A B1 V
  let e : Fin n × Fin 1 ≃ Fin n :=
    { toFun := Prod.fst
      invFun := fun i => (i, 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hre : Matrix.reindex e e (kronPencilEval A B1) = ∑ i : Fin m, c i • A i := by
    ext r col
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kronPencilEval, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, B1, e, Equiv.coe_fn_symm_mk,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrank : (kronPencilEval A B1).rank = (∑ i : Fin m, c i • A i).rank := by
    rw [← hre]
    exact (Matrix.rank_reindex e e (kronPencilEval A B1)).symm
  rw [hrank] at h1
  omega

/-! ## Section 2: Second Wong Sequences and Exact Shrunk-Subspace Optimality -/

/-- The second Wong sequence `(W_k)_{k ≥ 0}` of a matrix space `A` relative to a pivot matrix
`A₀` over an arbitrary field `F`: `W_0 = ⊥`, `W_{k+1} = A₀⁻¹(A(W_k))`. -/
def wongSeq {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    Nat → Submodule F (Fin n → F)
  | 0 => ⊥
  | k + 1 => Submodule.comap A₀.mulVecLin (imageSubspace A (wongSeq A A₀ k))

/-- Base step `wongSeq A A₀ 0 = ⊥`. -/
@[simp]
theorem wongSeq_zero {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    wongSeq A A₀ 0 = ⊥ :=
  rfl

/-- First Wong subspace `wongSeq A A₀ 1 = ker(A₀)`. -/
@[simp]
theorem wongSeq_one {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    wongSeq A A₀ 1 = LinearMap.ker A₀.mulVecLin := by
  unfold wongSeq
  rw [wongSeq_zero, imageSubspace_bot]
  rfl

/-- Single-step monotonicity `wongSeq A A₀ k ≤ wongSeq A A₀ (k + 1)`. -/
theorem wongSeq_le_succ {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, wongSeq A A₀ k ≤ wongSeq A A₀ (k + 1)
  | 0 => bot_le
  | k + 1 => Submodule.comap_mono (imageSubspace_mono A (wongSeq_le_succ A A₀ k))

/-- Monotonicity of the second Wong sequence: `k ≤ l → W_k ≤ W_l`. -/
theorem wongSeq_mono {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) {k l : Nat} (hkl : k ≤ l) :
    wongSeq A A₀ k ≤ wongSeq A A₀ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ iht => exact iht.trans (wongSeq_le_succ A A₀ t)

/-- Once the Wong sequence stabilizes (`W_k = W_{k+1}`), it stays constant for all `j ≥ k`. -/
theorem wongSeq_constant_of_eq_succ {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) {k : Nat}
    (heq : wongSeq A A₀ k = wongSeq A A₀ (k + 1)) :
    ∀ j : Nat, k ≤ j → wongSeq A A₀ j = wongSeq A A₀ k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ t _ iht =>
      show Submodule.comap A₀.mulVecLin (imageSubspace A (wongSeq A A₀ t)) = wongSeq A A₀ k
      rw [iht]
      exact heq.symm

/-- **Wong Sequence Stabilization in at Most `n` Steps (`wongSeq_stabilizes_at_n`):**
Over every field `F`, the second Wong sequence in `F^n` stabilizes by index `n`:
`wongSeq A A₀ n = wongSeq A A₀ (n + 1)`. -/
theorem wongSeq_stabilizes_at_n {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    wongSeq A A₀ n = wongSeq A A₀ (n + 1) := by
  by_contra hne
  have hstrict : ∀ k ≤ n, wongSeq A A₀ k < wongSeq A A₀ (k + 1) := by
    intro k hk
    apply lt_of_le_of_ne (wongSeq_le_succ A A₀ k)
    intro heq
    have hn1 := wongSeq_constant_of_eq_succ A A₀ heq (n + 1) (by omega)
    have hn0 := wongSeq_constant_of_eq_succ A A₀ heq n hk
    exact hne (hn0.trans hn1.symm)
  have hdim : ∀ k ≤ n + 1, k ≤ Module.finrank F (wongSeq A A₀ k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ t iht =>
        intro ht
        have hlt : Module.finrank F (wongSeq A A₀ t) <
            Module.finrank F (wongSeq A A₀ (t + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (hstrict t (by omega))
        have hprev := iht (by omega)
        omega
  have htop : Module.finrank F (wongSeq A A₀ (n + 1)) ≤ n := by
    have hle := Submodule.finrank_le (wongSeq A A₀ (n + 1))
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    exact hle
  have hbot := hdim (n + 1) le_rfl
  omega

/-- **`IQS '18` Wong Optimality Theorem (`wongSeq_limit_shrunk_of_contained`):**
If `1 ≤ n` and the limit Wong subspace `W := wongSeq A A₀ n` satisfies
`imageSubspace A W ≤ range A₀`, then:
1. `finrank W + A₀.rank = finrank (imageSubspace A W) + n`,
2. `W` is an exact `(n - A₀.rank)`-shrunk subspace (`IsCShrunk A W (n - A₀.rank)`), and
3. every blow-up `kronPencilEval A B` (`d : Nat`) has rank at most `d * A₀.rank`. -/
theorem wongSeq_limit_shrunk_of_contained {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F)
    (hcont : imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin) :
    Module.finrank F (wongSeq A A₀ n) + A₀.rank =
      Module.finrank F (imageSubspace A (wongSeq A A₀ n)) + n ∧
    IsCShrunk A (wongSeq A A₀ n) (n - A₀.rank) ∧
    (∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * A₀.rank) := by
  let W := wongSeq A A₀ n
  have hstab : W = Submodule.comap A₀.mulVecLin (imageSubspace A W) :=
    wongSeq_stabilizes_at_n A A₀
  have hmaps : ∀ x ∈ W, A₀.mulVec x ∈ imageSubspace A W := by
    intro x hx
    rw [hstab] at hx
    exact hx
  let L : W →ₗ[F] imageSubspace A W :=
    { toFun := fun x => ⟨A₀.mulVec x.1, hmaps x.1 x.2⟩
      map_add' := fun x y => by ext r; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext r; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective L := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hcont hy
    have hxW : x ∈ W := by
      rw [hstab]
      show A₀.mulVecLin x ∈ imageSubspace A W
      rw [hx]
      exact hy
    exact ⟨⟨x, hxW⟩, Subtype.ext hx⟩
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_sub : LinearMap.ker A₀.mulVecLin ≤ W := by
    rw [← wongSeq_one A A₀]
    exact wongSeq_mono A A₀ hn
  let kerEquiv : LinearMap.ker L ≃ₗ[F] LinearMap.ker A₀.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx ⊢
        exact congrArg Subtype.val hx⟩
      invFun := fun v => ⟨⟨v.1, hker_sub v.2⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        exact v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, kerEquiv.finrank_eq] at hrn_L
  have hrn_A0 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn_A0
  have hrank_eq : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
  have hdim_eq : Module.finrank F W + A₀.rank = Module.finrank F (imageSubspace A W) + n := by
    omega
  have hrank_le_n : A₀.rank ≤ n := by omega
  have hsh : IsCShrunk A W (n - A₀.rank) := by
    unfold IsCShrunk
    omega
  refine ⟨hdim_eq, hsh, fun d B => ?_⟩
  have hceil := cShrunk_implies_blowup_rank_le A B hsh
  have hmul : d * (n - A₀.rank) + d * A₀.rank = n * d := by
    calc
      d * (n - A₀.rank) + d * A₀.rank = d * ((n - A₀.rank) + A₀.rank) := (Nat.mul_add _ _ _).symm
      _ = d * n := by rw [Nat.sub_add_cancel hrank_le_n]
      _ = n * d := Nat.mul_comm d n
  omega

/-! ## Section 3: Arbitrary-Characteristic Block Upper-Triangular Blow-Up Augmentation -/

/-- Strictly upper-triangular predicate for a `d × d` matrix `U`: `U r c = 0` whenever `c ≤ r`. -/
def IsStrictlyUpperTri {R : Type*} [Zero R] {d : Nat} (U : Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ r c : Fin d, c.val ≤ r.val → U r c = 0

/-- Block upper-triangular matrix with constant diagonal block `A₀` on `Fin n × Fin d`. -/
def BlockUTMatrix {R : Type*} [Zero R] {n d : Nat}
    (A₀ : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin n × Fin d) (Fin n × Fin d) R) : Prop :=
  (∀ (s : Fin d) (r c : Fin n), M (r, s) (c, s) = A₀ r c) ∧
  (∀ (s t : Fin d), t.val < s.val → ∀ (r c : Fin n), M (r, s) (c, t) = 0)

/-- Any matrix of the form `A₀ ⊗ I_d + ∑_i A_i ⊗ U_i` with strictly upper-triangular `U_i`
satisfies `BlockUTMatrix A₀`. -/
theorem kron_add_strictUT_blockUT {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F)
    (U : MatrixTuple F m d) (hUT : ∀ i : Fin m, IsStrictlyUpperTri (U i)) :
    BlockUTMatrix A₀ (A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) F) + kronPencilEval A U) := by
  constructor
  · intro s r c
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
      kronPencilEval, Matrix.sum_apply]
    have hzero : (∑ i : Fin m, A i r c * U i s s) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hUT i s s le_rfl, mul_zero]
    rw [hzero, add_zero]
  · intro s t hts r c
    have hne : s ≠ t := by intro h; subst h; omega
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne, mul_zero,
      zero_add, kronPencilEval, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hUT i s t (Nat.le_of_lt hts), mul_zero]

/-- If `A₀ = ∑_i c_i • A_i`, then `A₀ ⊗ I_d + kronPencilEval A U` is literally the blow-up
`kronPencilEval A (fun i => c i • 1 + U i)`. -/
theorem add_kron_eq_kronPencilEval {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixSpace F m n) (c : Fin m → F) (U : MatrixTuple F m d) :
    (∑ i : Fin m, c i • A i) ⊗ₖ (1 : Matrix (Fin d) (Fin d) F) + kronPencilEval A U =
      kronPencilEval A (fun i => c i • (1 : Matrix (Fin d) (Fin d) F) + U i) := by
  ext ⟨r, s⟩ ⟨col, t⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, kronPencilEval, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

-- Tail projection dropping block `0` of `Fin n × Fin (k + 1) → F`.
private def dropFirstBlock {F : Type*} [Field F] {n k : Nat} :
    (Fin n × Fin (k + 1) → F) →ₗ[F] (Fin n × Fin k → F) where
  toFun v p := v (p.1, p.2.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Bottom-right `k × k` block submatrix of an `n × (k + 1)` block matrix.
private def tailBlockMat {R : Type*} {n k : Nat}
    (M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) R) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) R :=
  Matrix.of fun p q => M (p.1, p.2.succ) (q.1, q.2.succ)

private theorem blockUT_tail_preserves {R : Type*} [Zero R] {n k : Nat}
    {A₀ : Matrix (Fin n) (Fin n) R}
    {M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) R}
    (hUT : BlockUTMatrix A₀ M) :
    BlockUTMatrix A₀ (tailBlockMat M) := by
  refine ⟨fun s r c => hUT.1 s.succ r c, fun s t hts r c => ?_⟩
  exact hUT.2 s.succ t.succ (Nat.succ_lt_succ hts) r c

private theorem dropFirstBlock_mulVec_of_blockUT {F : Type*} [Field F] {n k : Nat}
    {A₀ : Matrix (Fin n) (Fin n) F}
    {M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) F}
    (hUT : BlockUTMatrix A₀ M) (x : Fin n × Fin (k + 1) → F) :
    dropFirstBlock (M.mulVec x) = (tailBlockMat M).mulVec (dropFirstBlock x) := by
  funext ⟨r, s⟩
  simp only [dropFirstBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type_right, Fin.sum_univ_succ, tailBlockMat, Matrix.of_apply]
  have hzero : (∑ c : Fin n, M (r, s.succ) (c, 0) * x (c, 0)) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hUT.2 s.succ 0 (Nat.succ_pos s.val) r c, zero_mul]
  rw [hzero, zero_add]

private theorem embedFirstBlock_mulVec_of_blockUT {F : Type*} [Field F] {n k : Nat}
    {A₀ : Matrix (Fin n) (Fin n) F}
    {M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) F}
    (hUT : BlockUTMatrix A₀ M) (u : Fin n → F) :
    M.mulVec (fun p => if p.2 = 0 then u p.1 else 0) =
      (fun p => if p.2 = 0 then A₀.mulVec u p.1 else 0) := by
  funext ⟨r, s⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_succ]
  have htail : (∑ j : Fin k, ∑ c : Fin n,
      M (r, s) (c, j.succ) * (if j.succ = 0 then u c else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
    simp [Fin.succ_ne_zero]
  rw [htail, add_zero]
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hUT.1 0 r c]
  · simp only [hs, ↓reduceIte]
    have hpos : 0 < s.val := Nat.pos_of_ne_zero (fun h0 => hs (Fin.ext h0))
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hUT.2 s 0 hpos r c, zero_mul]

/-- **Block Upper-Triangular Rank Lower Bound (`blockUTMatrix_rank_ge`):**
Over every field `F`, any `d`-block upper-triangular matrix `M` with diagonal block `A₀`
satisfies `d * A₀.rank ≤ M.rank`. -/
theorem blockUTMatrix_rank_ge {F : Type*} [Field F] {n : Nat}
    (A₀ : Matrix (Fin n) (Fin n) F) :
    ∀ {d : Nat} (M : Matrix (Fin n × Fin d) (Fin n × Fin d) F),
      BlockUTMatrix A₀ M → d * A₀.rank ≤ M.rank := by
  intro d
  induction d with
  | zero =>
      intro _ _
      simp
  | succ k ih =>
      intro M hUT
      let R := LinearMap.range M.mulVecLin
      let π : R →ₗ[F] (Fin n × Fin k → F) := dropFirstBlock.domRestrict R
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      have hM_rank : M.rank = Module.finrank F R := rfl
      have hrange_eq : LinearMap.range π = LinearMap.range (tailBlockMat M).mulVecLin := by
        ext z
        simp only [LinearMap.mem_range, π, LinearMap.domRestrict_apply, R]
        constructor
        · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
          exact ⟨dropFirstBlock x, (dropFirstBlock_mulVec_of_blockUT hUT x).symm⟩
        · rintro ⟨w, rfl⟩
          let x : Fin n × Fin (k + 1) → F :=
            fun p => Fin.cases 0 (fun j => w (p.1, j)) p.2
          have hx : dropFirstBlock x = w := by
            funext ⟨r, j⟩; rfl
          refine ⟨⟨M.mulVec x, ⟨x, rfl⟩⟩, ?_⟩
          rw [dropFirstBlock_mulVec_of_blockUT hUT x, hx]
          rfl
      have htail_lb : k * A₀.rank ≤ Module.finrank F (LinearMap.range π) := by
        rw [hrange_eq]
        exact ih (tailBlockMat M) (blockUT_tail_preserves hUT)
      let emb : LinearMap.range A₀.mulVecLin →ₗ[F] LinearMap.ker π :=
        { toFun := fun y =>
            ⟨⟨fun p => if p.2 = 0 then y.1 p.1 else 0, by
                obtain ⟨u, hu⟩ := y.2
                rw [Matrix.mulVecLin_apply] at hu
                refine ⟨fun p => if p.2 = 0 then u p.1 else 0, ?_⟩
                show M.mulVec _ = _
                rw [embedFirstBlock_mulVec_of_blockUT hUT u]
                funext ⟨r, s⟩
                by_cases hs : s = 0 <;> simp [hs, hu]⟩,
              by
                rw [LinearMap.mem_ker]
                funext ⟨r, j⟩
                simp [π, dropFirstBlock, Fin.succ_ne_zero]⟩
          map_add' := fun y₁ y₂ => by
            apply Subtype.ext; apply Subtype.ext; funext ⟨r, s⟩
            by_cases hs : s = 0 <;> simp [hs]
          map_smul' := fun c y => by
            apply Subtype.ext; apply Subtype.ext; funext ⟨r, s⟩
            by_cases hs : s = 0 <;> simp [hs] }
      have hemb_inj : Function.Injective emb := by
        intro y₁ y₂ h
        apply Subtype.ext
        funext r
        have hval := congrArg (fun z => z.1.1 (r, 0)) h
        simpa [emb] using hval
      have hker_lb : A₀.rank ≤ Module.finrank F (LinearMap.ker π) :=
        LinearMap.finrank_le_finrank_of_injective hemb_inj
      have hstep : (k + 1) * A₀.rank = k * A₀.rank + A₀.rank := by ring
      omega

private theorem finrank_lt_of_inj_not_mem {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module.Finite F W]
    (f : V →ₗ[F] W) (hinj : Function.Injective f) (y : W) (hy : y ∉ LinearMap.range f) :
    Module.finrank F V < Module.finrank F W := by
  rw [← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_lt (fun htop => hy (htop.symm ▸ Submodule.mem_top))

/-- **Strict Block-UT Rank-Increment Theorem (`blockUTMatrix_rank_strict_gt`):**
If `M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) F` satisfies `BlockUTMatrix A₀ M`,
and `y ∈ range M` is supported solely on block `0` (`∀ r j, y (r, j.succ) = 0`) with top block
`(fun r => y (r, 0)) ∉ range A₀`, then `(k + 1) * A₀.rank + 1 ≤ M.rank`. -/
theorem blockUTMatrix_rank_strict_gt {F : Type*} [Field F] {n k : Nat}
    {A₀ : Matrix (Fin n) (Fin n) F}
    {M : Matrix (Fin n × Fin (k + 1)) (Fin n × Fin (k + 1)) F}
    (hUT : BlockUTMatrix A₀ M)
    (y : Fin n × Fin (k + 1) → F) (hy_range : y ∈ LinearMap.range M.mulVecLin)
    (hy_zero : ∀ (r : Fin n) (j : Fin k), y (r, j.succ) = 0)
    (hy_escape : (fun r => y (r, 0)) ∉ LinearMap.range A₀.mulVecLin) :
    (k + 1) * A₀.rank + 1 ≤ M.rank := by
  let R := LinearMap.range M.mulVecLin
  let π : R →ₗ[F] (Fin n × Fin k → F) := dropFirstBlock.domRestrict R
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hM_rank : M.rank = Module.finrank F R := rfl
  have hrange_eq : LinearMap.range π = LinearMap.range (tailBlockMat M).mulVecLin := by
    ext z
    simp only [LinearMap.mem_range, π, LinearMap.domRestrict_apply, R]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨dropFirstBlock x, (dropFirstBlock_mulVec_of_blockUT hUT x).symm⟩
    · rintro ⟨w, rfl⟩
      let x : Fin n × Fin (k + 1) → F :=
        fun p => Fin.cases 0 (fun j => w (p.1, j)) p.2
      have hx : dropFirstBlock x = w := by funext ⟨r, j⟩; rfl
      refine ⟨⟨M.mulVec x, ⟨x, rfl⟩⟩, ?_⟩
      rw [dropFirstBlock_mulVec_of_blockUT hUT x, hx]
      rfl
  have htail_lb : k * A₀.rank ≤ Module.finrank F (LinearMap.range π) := by
    rw [hrange_eq]
    exact blockUTMatrix_rank_ge A₀ (tailBlockMat M) (blockUT_tail_preserves hUT)
  let emb : LinearMap.range A₀.mulVecLin →ₗ[F] LinearMap.ker π :=
    { toFun := fun z =>
        ⟨⟨fun p => if p.2 = 0 then z.1 p.1 else 0, by
            obtain ⟨u, hu⟩ := z.2
            rw [Matrix.mulVecLin_apply] at hu
            refine ⟨fun p => if p.2 = 0 then u p.1 else 0, ?_⟩
            show M.mulVec _ = _
            rw [embedFirstBlock_mulVec_of_blockUT hUT u]
            funext ⟨r, s⟩
            by_cases hs : s = 0 <;> simp [hs, hu]⟩,
          by
            rw [LinearMap.mem_ker]
            funext ⟨r, j⟩
            simp [π, dropFirstBlock, Fin.succ_ne_zero]⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext; apply Subtype.ext; funext ⟨r, s⟩
        by_cases hs : s = 0 <;> simp [hs]
      map_smul' := fun c z => by
        apply Subtype.ext; apply Subtype.ext; funext ⟨r, s⟩
        by_cases hs : s = 0 <;> simp [hs] }
  have hemb_inj : Function.Injective emb := by
    intro z₁ z₂ h
    apply Subtype.ext
    funext r
    have hval := congrArg (fun w => w.1.1 (r, 0)) h
    simpa [emb] using hval
  have hker_y : ⟨y, hy_range⟩ ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker]
    funext ⟨r, j⟩
    exact hy_zero r j
  have hnot_mem : (⟨⟨y, hy_range⟩, hker_y⟩ : LinearMap.ker π) ∉ LinearMap.range emb := by
    rintro ⟨z, hz⟩
    apply hy_escape
    have heq : z.1 = fun r => y (r, 0) := by
      funext r
      have hval := congrArg (fun w => w.1.1 (r, 0)) hz
      simpa [emb] using hval
    rw [← heq]
    exact z.2
  have hlt_dim : Module.finrank F (LinearMap.range A₀.mulVecLin) < Module.finrank F (LinearMap.ker π) :=
    finrank_lt_of_inj_not_mem emb hemb_inj (⟨⟨y, hy_range⟩, hker_y⟩ : LinearMap.ker π) hnot_mem
  have hA0_rank : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
  have hstep : (k + 1) * A₀.rank = k * A₀.rank + A₀.rank := by ring
  omega

-- Block direct sum of two strictly upper-triangular matrix tuples on `Fin (d₁ + d₂)`.
private def directSumTuple {F : Type*} [Zero F] {m d₁ d₂ : Nat}
    (U₁ : MatrixTuple F m d₁) (U₂ : MatrixTuple F m d₂) : MatrixTuple F m (d₁ + d₂) :=
  fun i => Matrix.of fun r c =>
    if hr : r.val < d₁ then
      if hc : c.val < d₁ then U₁ i ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < d₁ then 0
      else U₂ i ⟨r.val - d₁, by omega⟩ ⟨c.val - d₁, by omega⟩

private theorem directSumTuple_strictUT {F : Type*} [Zero F] {m d₁ d₂ : Nat}
    {U₁ : MatrixTuple F m d₁} {U₂ : MatrixTuple F m d₂}
    (h₁ : ∀ i, IsStrictlyUpperTri (U₁ i)) (h₂ : ∀ i, IsStrictlyUpperTri (U₂ i)) :
    ∀ i, IsStrictlyUpperTri (directSumTuple U₁ U₂ i) := by
  intro i r c hcr
  unfold directSumTuple
  simp only [Matrix.of_apply]
  by_cases hr : r.val < d₁
  · have hc : c.val < d₁ := by omega
    simp only [hr, hc, ↓reduceDIte]
    exact h₁ i ⟨r.val, hr⟩ ⟨c.val, hc⟩ hcr
  · by_cases hc : c.val < d₁
    · simp [hr, hc]
    · simp only [hr, hc, ↓reduceDIte]
      exact h₂ i ⟨r.val - d₁, by omega⟩ ⟨c.val - d₁, by omega⟩ (by dsimp; omega)

-- Block concatenation of two block vectors `x₁` and `x₂` on `Fin n × Fin (d₁ + d₂)`.
private def concatBlockVec {F : Type*} {n d₁ d₂ : Nat}
    (x₁ : Fin n × Fin d₁ → F) (x₂ : Fin n × Fin d₂ → F) : Fin n × Fin (d₁ + d₂) → F :=
  fun p =>
    if h : p.2.val < d₁ then x₁ (p.1, ⟨p.2.val, h⟩)
    else x₂ (p.1, ⟨p.2.val - d₁, by omega⟩)

-- Helper: block-row formula for `(A₀ ⊗ 1 + kronPencilEval A U).mulVec x`.
private theorem kronAdd_mulVec_apply {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F)
    (U : MatrixTuple F m d) (x : Fin n × Fin d → F) (r : Fin n) (s : Fin d) :
    ((A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) F) + kronPencilEval A U).mulVec x) (r, s) =
      A₀.mulVec (fun c => x (c, s)) r +
        ∑ t : Fin d, ∑ i : Fin m, U i s t * (A i).mulVec (fun c => x (c, t)) r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.kroneckerMap_apply,
    kronPencilEval, Matrix.sum_apply, Fintype.sum_prod_type_right]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.one_apply_eq]
    · intro t _ hts
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Matrix.one_apply_ne (Ne.symm hts)]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring

private theorem directSum_kernel {F : Type*} [Field F] {m n d₁ d₂ : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F)
    (U₁ : MatrixTuple F m d₁) (U₂ : MatrixTuple F m d₂)
    (x₁ : Fin n × Fin d₁ → F) (x₂ : Fin n × Fin d₂ → F)
    (hx₁ : (A₀ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) F) + kronPencilEval A U₁).mulVec x₁ = 0)
    (hx₂ : (A₀ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) F) + kronPencilEval A U₂).mulVec x₂ = 0) :
    (A₀ ⊗ₖ (1 : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) F) +
      kronPencilEval A (directSumTuple U₁ U₂)).mulVec (concatBlockVec x₁ x₂) = 0 := by
  funext ⟨r, s⟩
  rw [kronAdd_mulVec_apply]
  change _ = 0
  by_cases hs : s.val < d₁
  · have hsum_split :
        (∑ t : Fin (d₁ + d₂), ∑ i : Fin m,
            directSumTuple U₁ U₂ i s t *
              (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, t)) r) =
          ∑ t : Fin d₁, ∑ i : Fin m, U₁ i ⟨s.val, hs⟩ t * (A i).mulVec (fun c => x₁ (c, t)) r := by
      rw [Fin.sum_univ_add]
      have hright : (∑ t : Fin d₂, ∑ i : Fin m,
          directSumTuple U₁ U₂ i s (Fin.natAdd d₁ t) *
            (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, Fin.natAdd d₁ t)) r) = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
        simp [directSumTuple, hs]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      have hx_eq : (fun c => concatBlockVec x₁ x₂ (c, Fin.castAdd d₂ t)) = (fun c => x₁ (c, t)) := by
        funext c; simp [concatBlockVec, t.isLt]
      rw [hx_eq]
      simp [directSumTuple, hs, t.isLt]
    have hfst : (fun c => concatBlockVec x₁ x₂ (c, s)) = (fun c => x₁ (c, ⟨s.val, hs⟩)) := by
      funext c; simp [concatBlockVec, hs]
    rw [hfst, hsum_split]
    have h0 := congrFun hx₁ (r, ⟨s.val, hs⟩)
    rw [kronAdd_mulVec_apply] at h0
    exact h0
  · have hsum_split :
        (∑ t : Fin (d₁ + d₂), ∑ i : Fin m,
            directSumTuple U₁ U₂ i s t *
              (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, t)) r) =
          ∑ t : Fin d₂, ∑ i : Fin m,
            U₂ i ⟨s.val - d₁, by omega⟩ t * (A i).mulVec (fun c => x₂ (c, t)) r := by
      rw [Fin.sum_univ_add]
      have hleft : (∑ t : Fin d₁, ∑ i : Fin m,
          directSumTuple U₁ U₂ i s (Fin.castAdd d₂ t) *
            (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, Fin.castAdd d₂ t)) r) = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
        simp [directSumTuple, hs]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      have hfin : (⟨(Fin.natAdd d₁ t).val - d₁, by omega⟩ : Fin d₂) = t := Fin.ext (by simp)
      have hx_eq : (fun c => concatBlockVec x₁ x₂ (c, Fin.natAdd d₁ t)) = (fun c => x₂ (c, t)) := by
        funext c
        unfold concatBlockVec
        have hnot : ¬ (Fin.natAdd d₁ t).val < d₁ := by simp
        simp only [hnot, ↓reduceDIte]
        congr 1
        exact Prod.ext rfl hfin
      rw [hx_eq]
      unfold directSumTuple
      have hnot : ¬ (Fin.natAdd d₁ t).val < d₁ := by simp
      simp only [Matrix.of_apply, hs, hnot, ↓reduceDIte, hfin]
    have hsnd : (fun c => concatBlockVec x₁ x₂ (c, s)) =
        (fun c => x₂ (c, ⟨s.val - d₁, by omega⟩)) := by
      funext c; simp [concatBlockVec, hs]
    rw [hsnd, hsum_split]
    have h0 := congrFun hx₂ (r, ⟨s.val - d₁, by omega⟩)
    rw [kronAdd_mulVec_apply] at h0
    exact h0

/-- **Wong-Vector Kernel-Lift Theorem (`wong_mem_implies_blockUT_kernel`):**
Over every field `F` (characteristic `0` or `p > 0`), every vector `v ∈ wongSeq A A₀ k` lifts
to the `0`-th block of a kernel vector `x` of a strictly upper-triangular blow-up
`A₀ ⊗ I_d + ∑_i A_i ⊗ U_i` (`d ≥ 1`). -/
theorem wong_mem_implies_blockUT_kernel {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    ∀ (k : Nat) (v : Fin n → F), v ∈ wongSeq A A₀ k →
      ∃ (d : Nat) (_ : 1 ≤ d) (U : MatrixTuple F m d) (x : Fin n × Fin d → F),
        (∀ i : Fin m, IsStrictlyUpperTri (U i)) ∧
        (fun r => x (r, ⟨0, by omega⟩)) = v ∧
        (A₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) F) + kronPencilEval A U).mulVec x = 0 := by
  intro k
  induction k with
  | zero =>
      intro v hv
      rw [wongSeq_zero, Submodule.mem_bot] at hv
      subst hv
      refine ⟨1, le_rfl, fun _ => 0, 0, fun _ _ _ _ => rfl, rfl, ?_⟩
      simp [Matrix.mulVec_zero]
  | succ k ih =>
      intro v hv
      have himg : A₀.mulVec v ∈ imageSubspace A (wongSeq A A₀ k) := hv
      obtain ⟨u, hu_mem, hu_sum⟩ := (mem_imageSubspace_iff A (wongSeq A A₀ k) _).mp himg
      -- Inner induction over subsets `S : Finset (Fin m)` collecting kernel lifts for `{u i | i ∈ S}`.
      have hfinset : ∀ S : Finset (Fin m),
          ∃ (D : Nat) (_ : 1 ≤ D) (U : MatrixTuple F m D) (x : Fin n × Fin D → F)
            (top : Fin m → Fin D → F),
            (∀ i : Fin m, IsStrictlyUpperTri (U i)) ∧
            (A₀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) F) + kronPencilEval A U).mulVec x = 0 ∧
            (∀ r : Fin n,
              (∑ t : Fin D, ∑ i : Fin m, top i t * (A i).mulVec (fun c => x (c, t)) r) =
                (∑ i ∈ S, (A i).mulVec (u i) r)) := by
        intro S
        classical
        induction S using Finset.induction with
        | empty =>
            refine ⟨1, le_rfl, fun _ => 0, 0, fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
            · simp [Matrix.mulVec_zero]
            · intro r; simp
        | @insert j S' hj ihS =>
            obtain ⟨D₁, hD₁, U₁, x₁, top₁, hUT₁, hker₁, hsum₁⟩ := ihS
            obtain ⟨D₂, hD₂, U₂, x₂, hUT₂, hx₂_0, hker₂⟩ := ih (u j) (hu_mem j)
            let top : Fin m → Fin (D₁ + D₂) → F := fun i t =>
              if ht : t.val < D₁ then top₁ i ⟨t.val, ht⟩
              else if t.val = D₁ ∧ i = j then 1 else 0
            refine ⟨D₁ + D₂, by omega, directSumTuple U₁ U₂, concatBlockVec x₁ x₂, top,
              directSumTuple_strictUT hUT₁ hUT₂,
              directSum_kernel A A₀ U₁ U₂ x₁ x₂ hker₁ hker₂, ?_⟩
            intro r
            rw [Fin.sum_univ_add, Finset.sum_insert hj]
            have hL :
                (∑ t : Fin D₁, ∑ i : Fin m,
                    top i (Fin.castAdd D₂ t) *
                      (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, Fin.castAdd D₂ t)) r) =
                  ∑ i ∈ S', (A i).mulVec (u i) r := by
              rw [← hsum₁ r]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
              have hx_eq : (fun c => concatBlockVec x₁ x₂ (c, Fin.castAdd D₂ t)) =
                  (fun c => x₁ (c, t)) := by
                funext c; simp [concatBlockVec]
              rw [hx_eq]
              simp [top]
            have hR :
                (∑ t : Fin D₂, ∑ i : Fin m,
                    top i (Fin.natAdd D₁ t) *
                      (A i).mulVec (fun c => concatBlockVec x₁ x₂ (c, Fin.natAdd D₁ t)) r) =
                  (A j).mulVec (u j) r := by
              let z0 : Fin D₂ := ⟨0, by omega⟩
              rw [Finset.sum_eq_single z0]
              · rw [Finset.sum_eq_single j]
                · have hnot : ¬ (Fin.natAdd D₁ z0).val < D₁ := by simp
                  have hfin0 : (⟨(Fin.natAdd D₁ z0).val - D₁, by omega⟩ : Fin D₂) = z0 :=
                    Fin.ext (by simp [z0])
                  have hx_eq : (fun c => concatBlockVec x₁ x₂ (c, Fin.natAdd D₁ z0)) = u j := by
                    rw [← hx₂_0]
                    funext c
                    unfold concatBlockVec
                    simp only [hnot, ↓reduceDIte]
                    congr 1
                    exact Prod.ext rfl hfin0
                  rw [hx_eq]
                  have htop_val : top j (Fin.natAdd D₁ z0) = 1 := by
                    dsimp only [top]
                    have heq : (Fin.natAdd D₁ z0).val = D₁ := by simp [z0]
                    simp only [heq, Nat.lt_irrefl, ↓reduceDIte, and_self, ↓reduceIte]
                  rw [htop_val, one_mul]
                · intro i _ hij
                  have hnot : ¬ (Fin.natAdd D₁ z0).val < D₁ := by simp
                  have htop_val : top i (Fin.natAdd D₁ z0) = 0 := by
                    dsimp only [top]
                    simp only [hnot, ↓reduceDIte, hij, and_false, ↓reduceIte]
                  rw [htop_val, zero_mul]
                · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
              · intro t _ ht0
                refine Finset.sum_eq_zero fun i _ => ?_
                have hnot : ¬ (Fin.natAdd D₁ t).val < D₁ := by simp
                have hneD : (Fin.natAdd D₁ t).val ≠ D₁ := by
                  intro h
                  apply ht0
                  apply Fin.ext
                  have hv0 : t.val = 0 := by
                    simp only [Fin.val_natAdd] at h
                    omega
                  exact hv0
                have htop_val : top i (Fin.natAdd D₁ t) = 0 := by
                  dsimp only [top]
                  simp only [hnot, ↓reduceDIte, hneD, false_and, ↓reduceIte]
                rw [htop_val, zero_mul]
              · intro h0_mem; exact absurd (Finset.mem_univ z0) h0_mem
            rw [hL, hR, add_comm]
      obtain ⟨D, hD, U, x, top, hUT, hker, hsum⟩ := hfinset Finset.univ
      -- Prepend block `0` holding `v`, with top row `-top i t` coupling block `0` to blocks `1..D`.
      let U' : MatrixTuple F m (D + 1) := fun i =>
        Matrix.of fun r c =>
          Fin.cases
            (Fin.cases 0 (fun t => -top i t) c)
            (fun r' => Fin.cases 0 (fun c' => U i r' c') c)
            r
      let x' : Fin n × Fin (D + 1) → F := fun p =>
        Fin.cases (v p.1) (fun t => x (p.1, t)) p.2
      have hUT' : ∀ i : Fin m, IsStrictlyUpperTri (U' i) := by
        intro i r c
        induction r using Fin.cases with
        | zero =>
            induction c using Fin.cases with
            | zero => intro _; simp [U']
            | succ t => intro hcr; simp at hcr
        | succ r' =>
            induction c using Fin.cases with
            | zero => intro _; simp [U']
            | succ c' =>
                intro hcr
                simp only [U', Matrix.of_apply, Fin.cases_succ]
                exact hUT i r' c' (Nat.le_of_succ_le_succ hcr)
      refine ⟨D + 1, by omega, U', x', hUT', rfl, ?_⟩
      funext ⟨r, s⟩
      rw [kronAdd_mulVec_apply]
      change _ = 0
      refine Fin.cases ?_ ?_ s
      · -- Block `0`: `A₀ *ᵥ v + ∑_t ∑_i (-top i t) * A_i *ᵥ x_t = A₀ *ᵥ v - ∑_i A_i *ᵥ u_i = 0`.
        rw [Fin.sum_univ_succ]
        have h0_col : (∑ i : Fin m, U' i 0 0 * (A i).mulVec (fun c => x' (c, 0)) r) = 0 := by
          simp [U']
        rw [h0_col, zero_add]
        have hx0 : (fun c => x' (c, 0)) = v := rfl
        rw [hx0]
        have htail :
            (∑ t : Fin D, ∑ i : Fin m,
                U' i 0 t.succ * (A i).mulVec (fun c => x' (c, t.succ)) r) =
              -(∑ t : Fin D, ∑ i : Fin m, top i t * (A i).mulVec (fun c => x (c, t)) r) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [U', x', Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, neg_mul]
        rw [htail, hsum r]
        have hAv : A₀.mulVec v r = ∑ i : Fin m, (A i).mulVec (u i) r := by
          have := congrFun hu_sum r
          simpa [Finset.sum_apply] using this
        rw [hAv, add_neg_cancel]
      · -- Block `s'.succ`: identical to block `s'` of `(A₀ ⊗ 1 + kronPencilEval A U) *ᵥ x = 0`.
        intro s'
        rw [Fin.sum_univ_succ]
        have h0_col : (∑ i : Fin m, U' i s'.succ 0 * (A i).mulVec (fun c => x' (c, 0)) r) = 0 := by
          simp [U']
        rw [h0_col, zero_add]
        have hxs : (fun c => x' (c, s'.succ)) = (fun c => x (c, s')) := rfl
        rw [hxs]
        have htail :
            (∑ t : Fin D, ∑ i : Fin m,
                U' i s'.succ t.succ * (A i).mulVec (fun c => x' (c, t.succ)) r) =
              ∑ t : Fin D, ∑ i : Fin m, U i s' t * (A i).mulVec (fun c => x (c, t)) r := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
          simp [U', x']
        rw [htail]
        have h0 := congrFun hker (r, s')
        rw [kronAdd_mulVec_apply] at h0
        exact h0

/-- **Arbitrary-Characteristic Wong-Escape Blow-Up Rank Increase (`wong_escape_blowup_rank_gt`):**
Over every field `F` (including `ZMod 2`, `ZMod 3`, arbitrary finite or infinite fields), if
`A₀ ∈ InMatrixSpan A` and `¬ (imageSubspace A (wongSeq A A₀ n) ≤ range A₀)`, then there exists
an explicit blow-up dimension `d ≥ 1` and tuple `B : MatrixTuple F m d` such that
`d * A₀.rank + 1 ≤ (kronPencilEval A B).rank`. -/
theorem wong_escape_blowup_rank_gt {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) {A₀ : Matrix (Fin n) (Fin n) F}
    (hspan : InMatrixSpan A A₀)
    (hesc : ¬ imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin) :
    ∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple F m d),
      d * A₀.rank + 1 ≤ (kronPencilEval A B).rank := by
  have hex : ∃ (i₀ : Fin m) (v : Fin n → F),
      v ∈ wongSeq A A₀ n ∧ (A i₀).mulVec v ∉ LinearMap.range A₀.mulVecLin := by
    by_contra hall
    push Not at hall
    apply hesc
    refine iSup_le fun i => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hall i v hv
  obtain ⟨i₀, v, hv_wong, hv_esc⟩ := hex
  obtain ⟨d, hd, U, x, hUT, hx0, hker⟩ := wong_mem_implies_blockUT_kernel A A₀ n v hv_wong
  obtain ⟨coeff, hA0⟩ := hspan
  classical
  -- Prepend top block `0` with `A i₀` in block `(0, 1)` (strictly upper-triangular).
  let Uaug : MatrixTuple F m (d + 1) := fun i =>
    Matrix.of fun r c =>
      Fin.cases
        (Fin.cases 0 (fun t => if i = i₀ ∧ t = ⟨0, by omega⟩ then 1 else 0) c)
        (fun r' => Fin.cases 0 (fun c' => U i r' c') c)
        r
  have hUTaug : ∀ i : Fin m, IsStrictlyUpperTri (Uaug i) := by
    intro i r c
    induction r using Fin.cases with
    | zero =>
        induction c using Fin.cases with
        | zero => intro _; simp [Uaug]
        | succ t => intro hcr; simp at hcr
    | succ r' =>
        induction c using Fin.cases with
        | zero => intro _; simp [Uaug]
        | succ c' =>
            intro hcr
            simp only [Uaug, Matrix.of_apply, Fin.cases_succ]
            exact hUT i r' c' (Nat.le_of_succ_le_succ hcr)
  let B : MatrixTuple F m (d + 1) := fun i => coeff i • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) + Uaug i
  have hMeq : kronPencilEval A B =
      A₀ ⊗ₖ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) + kronPencilEval A Uaug := by
    rw [hA0, add_kron_eq_kronPencilEval]
  have hBlockUT : BlockUTMatrix A₀ (kronPencilEval A B) := by
    rw [hMeq]
    exact kron_add_strictUT_blockUT A A₀ Uaug hUTaug
  let xaug : Fin n × Fin (d + 1) → F := fun p =>
    Fin.cases 0 (fun t => x (p.1, t)) p.2
  let y : Fin n × Fin (d + 1) → F := (kronPencilEval A B).mulVec xaug
  have hy_tail : ∀ (r : Fin n) (j : Fin d), y (r, j.succ) = 0 := by
    intro r j
    show ((kronPencilEval A B).mulVec xaug) (r, j.succ) = 0
    rw [hMeq, kronAdd_mulVec_apply, Fin.sum_univ_succ]
    have h0_col : (∑ i : Fin m, Uaug i j.succ 0 * (A i).mulVec (fun c => xaug (c, 0)) r) = 0 := by
      simp [Uaug]
    rw [h0_col, zero_add]
    have hxj : (fun c => xaug (c, j.succ)) = (fun c => x (c, j)) := rfl
    rw [hxj]
    have htail :
        (∑ t : Fin d, ∑ i : Fin m,
            Uaug i j.succ t.succ * (A i).mulVec (fun c => xaug (c, t.succ)) r) =
          ∑ t : Fin d, ∑ i : Fin m, U i j t * (A i).mulVec (fun c => x (c, t)) r := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Uaug, xaug]
    rw [htail]
    have h0 := congrFun hker (r, j)
    rw [kronAdd_mulVec_apply] at h0
    exact h0
  have hy_top : (fun r => y (r, 0)) = (A i₀).mulVec v := by
    funext r
    show ((kronPencilEval A B).mulVec xaug) (r, 0) = (A i₀).mulVec v r
    rw [hMeq, kronAdd_mulVec_apply, Fin.sum_univ_succ]
    have hzero0 : A₀.mulVec (fun c => xaug (c, 0)) r = 0 := by
      have : (fun c => xaug (c, 0)) = 0 := rfl
      rw [this, Matrix.mulVec_zero]; rfl
    have hcol0 : (∑ i : Fin m, Uaug i 0 0 * (A i).mulVec (fun c => xaug (c, 0)) r) = 0 := by
      simp [Uaug]
    rw [hzero0, hcol0, zero_add, zero_add]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
    · rw [Finset.sum_eq_single i₀]
      · have hx_top : (fun c => xaug (c, Fin.succ ⟨0, by omega⟩)) = v := hx0
        have hu_val : Uaug i₀ 0 (Fin.succ ⟨0, by omega⟩) = 1 := by
          simp [Uaug]
        rw [hu_val, one_mul, hx_top]
      · intro i _ hii₀
        simp [Uaug, hii₀]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    · intro t _ ht0
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Uaug, ht0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hgt := blockUTMatrix_rank_strict_gt hBlockUT y ⟨xaug, rfl⟩ hy_tail (by rw [hy_top]; exact hv_esc)
  exact ⟨d + 1, by omega, B, hgt⟩

/-- **Full `IQS '18` Arbitrary-Characteristic Wong Dichotomy (`iqs_wong_sequence_dichotomy`):**
Over **every field `F`** (characteristic `0` or `p > 0`, finite or infinite), for every
`1 ≤ n`, every `A : MatrixSpace F m n`, and every `A₀ ∈ InMatrixSpan A`, **either**:
1. `wongSeq A A₀ n` is an exact `(n - A₀.rank)`-shrunk subspace certifying
   `∀ d B, (kronPencilEval A B).rank ≤ d * A₀.rank` (hence `ncRank = A₀.rank`), **or**
2. there exists an explicit finite blow-up `B : MatrixTuple F m d` (`d ≥ 1`) strictly
   exceeding `d * A₀.rank` (`d * A₀.rank + 1 ≤ (kronPencilEval A B).rank`). -/
theorem iqs_wong_sequence_dichotomy {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) {A₀ : Matrix (Fin n) (Fin n) F}
    (hspan : InMatrixSpan A A₀) :
    (IsCShrunk A (wongSeq A A₀ n) (n - A₀.rank) ∧
      ∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * A₀.rank) ∨
    (∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple F m d),
      d * A₀.rank + 1 ≤ (kronPencilEval A B).rank) := by
  by_cases hcont : imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin
  · left
    have h := wongSeq_limit_shrunk_of_contained hn A A₀ hcont
    exact ⟨h.2.1, h.2.2⟩
  · right
    exact wong_escape_blowup_rank_gt A hspan hcont

/-- Corollary: if `A` has full Fortin–Reutenauer non-commutative rank (`IsFullNCRankFR A`) and
`A₀ ∈ InMatrixSpan A` is singular (`A₀.rank < n`), then `A` admits a strictly rank-improving
finite blow-up over `F`. -/
theorem fullNCRankFR_improves_singular_pivot {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) (hfull : IsFullNCRankFR A)
    {A₀ : Matrix (Fin n) (Fin n) F} (hspan : InMatrixSpan A A₀) (hsing : A₀.rank < n) :
    ∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple F m d),
      d * A₀.rank + 1 ≤ (kronPencilEval A B).rank := by
  rcases iqs_wong_sequence_dichotomy hn A hspan with ⟨hsh, _⟩ | haug
  · exfalso
    have hle := hfull (wongSeq A A₀ n)
    unfold IsCShrunk at hsh
    omega
  · exact haug

/-! ## Section 4: `IQS '18` Deterministic Polynomial-Time Arithmetic Complexity Bounds -/

/-- Arithmetic operation budget per Wong-sequence phase in `IQS '18` (`O(m * n^4)`):
at most `n` Wong iterations each applying `m` matrices of size `n × n` plus Gaussian
elimination (`n^3`). -/
def iqsWongPhaseOps (m n : Nat) : Nat :=
  n * (m * n ^ 3 + n ^ 3)

/-- Total deterministic arithmetic operation budget of `IQS '18` across at most `n` rank
augmentation phases (`O(m * n^5)`). -/
def iqsTotalArithOps (m n : Nat) : Nat :=
  n * iqsWongPhaseOps m n

/-- Explicit polynomial upper bound `iqsTotalArithOps m n ≤ (m + 1) * n ^ 5` holding uniformly
over arbitrary fields (including `char F > 0`). -/
theorem iqsTotalArithOps_le (m n : Nat) :
    iqsTotalArithOps m n ≤ (m + 1) * n ^ 5 := by
  unfold iqsTotalArithOps iqsWongPhaseOps
  have heq : n * (n * (m * n ^ 3 + n ^ 3)) = (m + 1) * n ^ 5 := by ring
  omega

/-! ## Section 5: Choice-Free `ZMod 2` and `ZMod 3` Shrunk-Subspace & Wong-Sequence Witnesses -/

/-- Explicit `3 × 3` matrix space `(A_0, A_1, A_2)` over any ring `R` with shrunk subspace
`span(e_0, e_1)` mapped into `span(e_0)` (`defect = 1`, `ncRank = 2`):
`A_0 = E_{00}`, `A_1 = E_{01}`, `A_2 = E_{02} + E_{12}`. -/
def iqsWitnessTuple (R : Type*) [Zero R] [One R] : MatrixTuple R 3 3
  | ⟨0, _⟩ => !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 1; 0, 0, 1; 0, 0, 0]

/-- Explicit rank-`2` pivot matrix `A₀ = A_0 + A_2 = [[1, 0, 1], [0, 0, 1], [0, 0, 0]]` inside
the span of `iqsWitnessTuple R`. -/
def iqsWitnessPivot (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 1; 0, 0, 1; 0, 0, 0]

/-- `iqsWitnessPivot F` lies in the linear span of `iqsWitnessTuple F` over every field `F`. -/
theorem iqsWitnessPivot_inSpan (F : Type*) [Field F] :
    InMatrixSpan (iqsWitnessTuple F) (iqsWitnessPivot F) := by
  refine ⟨![1, 0, 1], ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [iqsWitnessPivot, iqsWitnessTuple]

/-- `iqsWitnessTuple F` has an explicit `2 × 2` coordinate zero block (on rows `< 2`? No: rows
`1, 2` and columns `0, 1`, i.e., `coordPrefixSubspace F 3 2` maps into `coordPrefixSubspace F 3 1`)
giving `1`-shrunk subspace `V = coordPrefixSubspace F 3 2` over every field `F` (including
`ZMod 2` and `ZMod 3`). -/
theorem iqsWitnessTuple_shrunk_arbitrary_field (F : Type*) [Field F] :
    IsCShrunk (iqsWitnessTuple F) (coordPrefixSubspace F 3 2) 1 ∧
    HasShrunkSubspace (iqsWitnessTuple F) ∧
    InSemiInvNullCone (iqsWitnessTuple F) ∧
    (∀ (d : Nat) (B : MatrixTuple F 3 d), (kronPencilEval (iqsWitnessTuple F) B).rank ≤ 2 * d) := by
  have himg : imageSubspace (iqsWitnessTuple F) (coordPrefixSubspace F 3 2) ≤
      coordPrefixSubspace F 3 1 := by
    refine iSup_le fun i => ?_
    rintro _ ⟨v, hv, rfl⟩ row hrow
    have hv2 : v 2 = 0 := hv 2 (by decide)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases row <;>
      simp_all [iqsWitnessTuple]
  have hle : Module.finrank F (imageSubspace (iqsWitnessTuple F) (coordPrefixSubspace F 3 2)) ≤ 1 := by
    calc
      Module.finrank F (imageSubspace (iqsWitnessTuple F) (coordPrefixSubspace F 3 2))
          ≤ Module.finrank F (coordPrefixSubspace F 3 1) := Submodule.finrank_mono himg
      _ = 1 := finrank_coordPrefixSubspace F (by decide)
  have hV : Module.finrank F (coordPrefixSubspace F 3 2) = 2 :=
    finrank_coordPrefixSubspace F (by decide)
  have h1 : IsCShrunk (iqsWitnessTuple F) (coordPrefixSubspace F 3 2) 1 := by
    unfold IsCShrunk; omega
  have hsh : HasShrunkSubspace (iqsWitnessTuple F) := ⟨coordPrefixSubspace F 3 2, by omega⟩
  refine ⟨h1, hsh, shrunkSubspace_implies_inNullCone _ hsh, fun d B => ?_⟩
  have hceil := cShrunk_implies_blowup_rank_le (iqsWitnessTuple F) B h1
  omega

/-- Choice-free `3 × 3` matrix-vector product `(M *ᵥ v) r = M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2`. -/
def mulVec3 {R : Type*} [Semiring R] (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Fin 3 → R :=
  fun r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2

/-- `mulVec3 M v` agrees identically with `M.mulVec v`. -/
theorem mulVec3_eq {R : Type*} [Semiring R] (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    mulVec3 M v = M.mulVec v := by
  funext r
  simp only [mulVec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Choice-free finite enumeration of all `p ^ 3` vectors in `Fin 3 → ZMod p`. -/
def allVec3 (p : Nat) : List (Fin 3 → ZMod p) :=
  ((List.finRange p).flatMap fun a =>
    (List.finRange p).flatMap fun b =>
      (List.finRange p).map fun c =>
        fun i : Fin 3 =>
          match i.val with
          | 0 => (a.val : ZMod p)
          | 1 => (b.val : ZMod p)
          | _ => (c.val : ZMod p))

/-- Decidable finite-field check of membership in the `1`-shrunk subspace `V = {v | v 2 = 0}`
and its `1`-dimensional image `U = {w | w 1 = 0 ∧ w 2 = 0}` for `iqsWitnessTuple`. -/
def isInShrunkSubspace3 {R : Type*} [Zero R] [DecidableEq R] (v : Fin 3 → R) : Bool :=
  decide (v 2 = 0)

/-- Decidable check that a vector `w` lies in the `1`-dimensional image `span(e_0)`. -/
def isInImageSubspace3 {R : Type*} [Zero R] [DecidableEq R] (w : Fin 3 → R) : Bool :=
  decide (w 1 = 0 ∧ w 2 = 0)

/-- Decidable check that `v` lies in `W_1 = ker(iqsWitnessPivot)`. -/
def isInWong1 {R : Type*} [Semiring R] [DecidableEq R] (v : Fin 3 → R) : Bool :=
  let w := mulVec3 (iqsWitnessPivot R) v
  decide (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0)

/-- Decidable check of shrunk-subspace membership over `ZMod p` using choice-free `ZMod.commRing`. -/
def isInShrunkZMod (p : Nat) (v : Fin 3 → ZMod p) : Bool :=
  @isInShrunkSubspace3 (ZMod p) (ZMod.commRing p).toZero (inferInstance : DecidableEq (ZMod p)) v

/-- Decidable check of image-subspace membership over `ZMod p` using choice-free `ZMod.commRing`. -/
def isInImageZMod (p : Nat) (w : Fin 3 → ZMod p) : Bool :=
  @isInImageSubspace3 (ZMod p) (ZMod.commRing p).toZero (inferInstance : DecidableEq (ZMod p)) w

/-- Choice-free `3 × 3` matrix-vector product over `ZMod p` using `ZMod.commRing p`. -/
def mulVec3ZMod (p : Nat) (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (v : Fin 3 → ZMod p) :
    Fin 3 → ZMod p :=
  @mulVec3 (ZMod p) (ZMod.commRing p).toSemiring M v

/-- Choice-free `W_1 = ker(iqsWitnessPivot)` check over `ZMod p` using `ZMod.commRing p`. -/
def isInWong1ZMod (p : Nat) (v : Fin 3 → ZMod p) : Bool :=
  letI : Semiring (ZMod p) := (ZMod.commRing p).toSemiring
  let w := mulVec3ZMod p
    (@iqsWitnessPivot (ZMod p) (ZMod.commRing p).toZero (ZMod.commRing p).toOne) v
  decide (w 0 = @OfNat.ofNat (ZMod p) 0 (ZMod.commRing p).toZero.toOfNat0 ∧
    w 1 = @OfNat.ofNat (ZMod p) 0 (ZMod.commRing p).toZero.toOfNat0 ∧
    w 2 = @OfNat.ofNat (ZMod p) 0 (ZMod.commRing p).toZero.toOfNat0)

/-- Choice-free `decide` witness verifying the `IQS '18` shrunk-subspace and Wong-sequence
stabilization over both `ZMod 2` and `ZMod 3` (verified strictly without `Classical.choice`):
- Every `v ∈ V` maps under `A_0, A_1, A_2` into `U` (`|V| = p² > p = |U|`),
- `W_1 = ker(A₀)` has size `p`, strictly contained in `W_2 = A₀⁻¹(A(W_1)) = V` of size `p²`,
- `W_3 = A₀⁻¹(A(W_2)) = W_2`, certifying exact `ncRank = 2` in characteristic `2` and `3`. -/
theorem witness_iqs_shrunk_subspace_f2_f3 :
    ((allVec3 2).all fun v =>
      !(isInShrunkZMod 2 v) ||
        ((List.finRange 3).all fun i =>
          isInImageZMod 2 (mulVec3ZMod 2
            (@iqsWitnessTuple (ZMod 2) (ZMod.commRing 2).toZero (ZMod.commRing 2).toOne i) v))) =
      true ∧
    ((allVec3 2).all fun v =>
      isInShrunkZMod 2 v ==
        isInImageZMod 2 (mulVec3ZMod 2
          (@iqsWitnessPivot (ZMod 2) (ZMod.commRing 2).toZero (ZMod.commRing 2).toOne) v)) =
      true ∧
    ((allVec3 3).all fun v =>
      !(isInShrunkZMod 3 v) ||
        ((List.finRange 3).all fun i =>
          isInImageZMod 3 (mulVec3ZMod 3
            (@iqsWitnessTuple (ZMod 3) (ZMod.commRing 3).toZero (ZMod.commRing 3).toOne i) v))) =
      true ∧
    ((allVec3 3).all fun v =>
      isInShrunkZMod 3 v ==
        isInImageZMod 3 (mulVec3ZMod 3
          (@iqsWitnessPivot (ZMod 3) (ZMod.commRing 3).toZero (ZMod.commRing 3).toOne) v)) =
      true ∧
    (((allVec3 2).filter (isInWong1ZMod 2)).length = 2) ∧
    (((allVec3 2).filter (isInShrunkZMod 2)).length = 4) ∧
    (((allVec3 2).filter (isInImageZMod 2)).length = 2) ∧
    (((allVec3 3).filter (isInWong1ZMod 3)).length = 3) ∧
    (((allVec3 3).filter (isInShrunkZMod 3)).length = 9) ∧
    (((allVec3 3).filter (isInImageZMod 3)).length = 3) := by
  decide

/-- Positive-characteristic `commRank < ncRank` separation over `ZMod 2` and `ZMod 3`:
`skew3Tuple` has `commRank ≤ 2` (`¬ BlowupRegularAt _ 1`) yet full non-commutative rank `3`
(`IsFullNCRankFR`, `BlowupRegularAt _ 2`) over both `ZMod 2` and `ZMod 3`. -/
theorem witness_poschar_commRank_lt_ncRank_f2_f3 :
    (¬ BlowupRegularAt (skew3Tuple (ZMod 2)) 1 ∧
      BlowupRegularAt (skew3Tuple (ZMod 2)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 2))) ∧
    (¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧
      BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 3))) := by
  have h2 := skew3_blowup2_invertible (ZMod 2)
  have h3 := skew3_blowup2_invertible (ZMod 3)
  refine ⟨⟨skew3_not_blowupRegular_one, h2.2.1, ?_⟩,
    ⟨skew3_not_blowupRegular_one, h3.2.1, ?_⟩⟩
  · rw [isFullNCRankFR_iff_not_hasShrunkSubspace]
    intro hsh
    exact h2.2.2 (shrunkSubspace_implies_inNullCone _ hsh)
  · rw [isFullNCRankFR_iff_not_hasShrunkSubspace]
    intro hsh
    exact h3.2.2 (shrunkSubspace_implies_inNullCone _ hsh)

end PNP.IQSArbitraryCharNonCommRankCore
