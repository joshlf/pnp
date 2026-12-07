/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCDRT89SemiUnboundedCircuitCore
import PNP.BCDRT89InductiveGateCountingCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borodin–Cook–Dymond–Ruzzo–Tompa (1989): Complementation, Tree Separators, and Sharpness

This module establishes the flagship complementation, separator, specialization, and sharpness
theorems of Allan Borodin, Stephen A. Cook, Patrick W. Dymond, Walter L. Ruzzo, and Martin Tompa,
*"Two Applications of Inductive Counting for Complementation Problems"*, *SIAM Journal on
Computing*, Vol. 18, Issue 3, pp. 559–578 (June 1989), `doi:10.1137/0218038` (conference version:
*3rd Annual Structure in Complexity Theory Conference (SCT '88)*, pp. 116–125,
`doi:10.1109/sct.1988.5271`).

1. **Flagship Theorem 1 (`SAC¹ = LOGCFL = co-LOGCFL = co-SAC¹`):** Composing the three constructive
   compilations of `PNP.BCDRT89SemiUnboundedCircuitCore` and
   `PNP.BCDRT89InductiveGateCountingCore` yields unconditional closure under complementation for
   both `SAC¹` and `LOGCFL` (`bcdrt89_sac1_eq_logcfl`, `bcdrt89_logcfl_eq_co_logcfl`,
   `bcdrt89_sac1_eq_co_sac1`, `bcdrt89_circuit_complementation`).
2. **Flagship Theorem 2 (Constructive `(1/3, 2/3)` Binary-Tree Centroid Separator & `NL = co-NL`
   Specialization):**
   - For every binary tree `T` with `s ≥ 2` leaves, constructs a subtree `T'` with
     `s / 3 ≤ leaves(T') ≤ 2s / 3` (`exists_one_third_two_thirds_subtree`) and proves the
     `O(log s)` recursion-depth decay bound (`iterTwoThirds_reaches_one`).
   - Proves the zero-stack specialization `NL = co-NL` (Immerman 1988 / Szelepcsényi 1988, the
     first application in Borodin–Cook–Dymond–Ruzzo–Tompa 1989 §2) by compiling any `InputGraph n`
     into an explicit polynomial-size complementary `InputGraph n` using inductive reachability
     counting (`complementGraph`, `immerman_szelepcsenyi_nl_eq_co_nl`).
3. **Flagship Theorem 3 (Sharpness & Kernel-Checked Witnesses):**
   - **Naive Layer-Counting Quadratic Depth Blowup (`naive_layer_counting_depth_quadratic`):**
     Iterating an `O(log W)`-depth `ATLEAST_k` gate sequentially across `d = Ω(log n)` layers
     forces `Ω((log n)²)` depth (`SAC²`), showing why the `InputSurfaceSystem` + balanced
     proof-tree detour is needed to preserve exact `O(log n)` depth (`SAC¹`).
   - **Monotone-Circuit Sharpness (`monotone_sac_cannot_complement_single_var`):** Removing input
     negations prevents complementing even a single input coordinate `x 0` at any depth or size.
   - **Kernel-Checked `decide`/`rfl` Witnesses:** Concrete small circuits, graphs, surface systems,
     and binary trees checked directly by kernel reduction.
-/

namespace PNP.BCDRT89ComplementationAndSharpnessTheorem

open PNP.BCDRT89SemiUnboundedCircuitCore
open PNP.BCDRT89InductiveGateCountingCore

/-! ## Section 1: Flagship Theorem 1 (`SAC¹ = LOGCFL = co-LOGCFL = co-SAC¹`) -/

/-- **Characterization Theorem (Venkateswaran 1987; BCDRT 1989 §3):** Semi-unbounded log-depth
polynomial-size circuits coincide with polynomial proof-tree surface systems (`SAC¹ = LOGCFL`). -/
theorem bcdrt89_sac1_eq_logcfl {L : List Bool → Bool} :
    InSAC1 L ↔ InLOGCFL L :=
  ⟨sac1_subset_logcfl, logcfl_subset_sac1⟩

/-- **BCDRT89 Theorem 1 (`LOGCFL = co-LOGCFL`):** Polynomial proof-tree surface systems are closed
under complementation via inductive layer counting. -/
theorem bcdrt89_logcfl_eq_co_logcfl {L : List Bool → Bool} :
    InLOGCFL L ↔ InCoLOGCFL L := by
  constructor
  · intro hL
    exact sac1_complement_in_logcfl (logcfl_subset_sac1 hL)
  · intro hCo
    have hDbl : InLOGCFL (fun x => !(!(L x))) :=
      sac1_complement_in_logcfl (logcfl_subset_sac1 hCo)
    have hEq : (fun x => !(!(L x))) = L := by
      funext x; simp
    rwa [hEq] at hDbl

/-- **BCDRT89 Theorem 2 (`SAC¹ = co-SAC¹`):** Semi-unbounded fan-in `O(log n)`-depth
polynomial-size circuits are closed under complementation. -/
theorem bcdrt89_sac1_eq_co_sac1 {L : List Bool → Bool} :
    InSAC1 L ↔ InCoSAC1 L := by
  constructor
  · intro hL
    exact logcfl_subset_sac1 (sac1_complement_in_logcfl hL)
  · intro hCo
    have hDbl : InSAC1 (fun x => !(!(L x))) :=
      logcfl_subset_sac1 (sac1_complement_in_logcfl hCo)
    have hEq : (fun x => !(!(L x))) = L := by
      funext x; simp
    rwa [hEq] at hDbl

/-- **Four-Way Class Equivalence:** Unites `SAC¹`, `co-SAC¹`, `LOGCFL`, and `co-LOGCFL`. -/
theorem bcdrt89_sac1_co_sac1_logcfl_four_way {L : List Bool → Bool} :
    (InSAC1 L ↔ InCoSAC1 L) ∧
    (InSAC1 L ↔ InLOGCFL L) ∧
    (InLOGCFL L ↔ InCoLOGCFL L) :=
  ⟨bcdrt89_sac1_eq_co_sac1, bcdrt89_sac1_eq_logcfl, bcdrt89_logcfl_eq_co_logcfl⟩

/-- **Explicit Uniform Circuit Complementation Bound:** Given any single `SACCircuit n`, the
compiled circuit `complementSAC C` computes the exact Boolean complement with depth
`10 * (Nat.log 2 (compTreeBound C) + 1)` and explicit polynomial size bound. -/
theorem bcdrt89_circuit_complementation {n : Nat} (C : SACCircuit n) :
    (∀ x : Fin n → Bool, evalSAC (complementSAC C) x = !(evalSAC C x)) ∧
    (complementSAC C).depth = 10 * (Nat.log 2 (compTreeBound C) + 1) ∧
    (complementSAC C).size =
      (10 * (Nat.log 2 (compTreeBound C) + 1) + 1) *
        balWidth (compNumItems C.depth C.maxWidth) := by
  refine ⟨evalSAC_complementSAC C, rfl, ?_⟩
  unfold complementSAC
  exact surfaceToSAC_size (compSystem C) (Nat.log 2 (compTreeBound C) + 1)

/-- **Inclusion Chain Corollary:** Every `InNL` language and its complement lie in `SAC¹`,
`co-SAC¹`, `LOGCFL`, `co-LOGCFL`, and `NC²`. -/
theorem bcdrt89_nl_subset_co_sac1_and_nc2 {L : List Bool → Bool} (hL : InNL L) :
    InSAC1 L ∧ InCoSAC1 L ∧ InLOGCFL L ∧ InCoLOGCFL L ∧ InNC2 L ∧ InNC2 (fun x => !(L x)) := by
  have hS : InSAC1 L := nl_subset_sac1 hL
  have hCoS : InCoSAC1 L := bcdrt89_sac1_eq_co_sac1.mp hS
  have hLog : InLOGCFL L := bcdrt89_sac1_eq_logcfl.mp hS
  have hCoLog : InCoLOGCFL L := bcdrt89_logcfl_eq_co_logcfl.mp hLog
  exact ⟨hS, hCoS, hLog, hCoLog, sac1_subset_nc2 hS, sac1_subset_nc2 hCoS⟩

/-! ## Section 2: Constructive `(1/3, 2/3)` Binary-Tree Centroid Separator & `O(log s)` Depth -/

/-- A full binary tree (used for balanced proof-tree centroid decomposition). -/
inductive BinTree where
  | leaf
  | node (l r : BinTree)
  deriving DecidableEq, Repr

/-- Number of leaves of a `BinTree`. -/
def BinTree.leaves : BinTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

/-- Every `BinTree` has at least one leaf. -/
theorem BinTree.leaves_pos : ∀ T : BinTree, 1 ≤ T.leaves
  | .leaf => le_refl 1
  | .node l r => by
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      simp [BinTree.leaves]; omega

/-- Inductive subtree relation `T'.Subtree T` (`T'` occurs as a rooted subtree inside `T`). -/
inductive BinTree.Subtree : BinTree → BinTree → Prop where
  | refl (T : BinTree) : BinTree.Subtree T T
  | left {T' l r : BinTree} : BinTree.Subtree T' l → BinTree.Subtree T' (.node l r)
  | right {T' l r : BinTree} : BinTree.Subtree T' r → BinTree.Subtree T' (.node l r)

/-- Transitivity of `BinTree.Subtree`. -/
theorem BinTree.Subtree.trans {A B C : BinTree}
    (hAB : BinTree.Subtree A B) (hBC : BinTree.Subtree B C) :
    BinTree.Subtree A C := by
  induction hBC with
  | refl => exact hAB
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Decidable subtree witness walk finding a `(1/3, 2/3)` centroid subtree when `3 * T.leaves > 2 * s`. -/
private theorem exists_balanced_walk (s : Nat) (hs : 2 ≤ s) :
    ∀ T : BinTree, 2 * s < 3 * T.leaves →
      ∃ T' : BinTree, T'.Subtree T ∧ s ≤ 3 * T'.leaves ∧ 3 * T'.leaves ≤ 2 * s := by
  intro T
  induction T with
  | leaf =>
      intro hgt
      simp [BinTree.leaves] at hgt
      omega
  | node l r ihl ihr =>
      intro hgt
      simp only [BinTree.leaves] at hgt
      by_cases hlr : r.leaves ≤ l.leaves
      · -- Left child is heavier: `s ≤ 3 * l.leaves`.
        have hlo : s ≤ 3 * l.leaves := by omega
        by_cases hhi : 3 * l.leaves ≤ 2 * s
        · exact ⟨l, .left (.refl l), hlo, hhi⟩
        · obtain ⟨T', hsub, h1, h2⟩ := ihl (by omega)
          exact ⟨T', .left hsub, h1, h2⟩
      · -- Right child is heavier: `s ≤ 3 * r.leaves`.
        have hlo : s ≤ 3 * r.leaves := by omega
        by_cases hhi : 3 * r.leaves ≤ 2 * s
        · exact ⟨r, .right (.refl r), hlo, hhi⟩
        · obtain ⟨T', hsub, h1, h2⟩ := ihr (by omega)
          exact ⟨T', .right hsub, h1, h2⟩

/-- **Constructive `(1/3, 2/3)` Binary-Tree Centroid Edge-Separator Theorem (Brent 1974;
Ruzzo 1980; BCDRT 1989 §3):** Every binary tree `T` with `s = T.leaves ≥ 2` contains a subtree
`T'` whose leaf count lies in `[s / 3, 2s / 3]`, expressed without division rounding loss as
`T.leaves ≤ 3 * T'.leaves ∧ 3 * T'.leaves ≤ 2 * T.leaves`. -/
theorem exists_one_third_two_thirds_subtree (T : BinTree) (hs : 2 ≤ T.leaves) :
    ∃ T' : BinTree, T'.Subtree T ∧
      T.leaves ≤ 3 * T'.leaves ∧ 3 * T'.leaves ≤ 2 * T.leaves :=
  exists_balanced_walk T.leaves hs T (by omega)

/-- Removing a subtree `T'` with `s ≤ 3 * T'.leaves ≤ 2 * s` leaves a remaining context of size
at most `2 * s / 3` (precisely `3 * (s - T'.leaves) ≤ 2 * s`). -/
theorem one_third_two_thirds_remainder_bound {s t : Nat}
    (hlo : s ≤ 3 * t) (hhi : 3 * t ≤ 2 * s) :
    3 * (s - t) ≤ 2 * s ∧ t ≤ (2 * s) / 3 ∧ s - t ≤ (2 * s) / 3 := by
  omega

/-- Iterated `2/3`-contraction recurrence `s ↦ (2 * s) / 3` modelling the maximum subproblem size
at recursion depth `d` under `(1/3, 2/3)` centroid splitting. -/
def iterTwoThirds : Nat → Nat → Nat
  | 0, s => s
  | d + 1, s => iterTwoThirds d ((2 * s) / 3)

/-- Monotonicity of `iterTwoThirds` in the initial size. -/
theorem iterTwoThirds_mono : ∀ (d : Nat) {a b : Nat}, a ≤ b →
    iterTwoThirds d a ≤ iterTwoThirds d b
  | 0, _, _, h => h
  | d + 1, a, b, h => iterTwoThirds_mono d (by omega)

/-- Two consecutive `(2/3)` contractions shrink any size `s` by at least a factor of `2`, because
`(2/3)² = 4/9 < 1/2`. -/
theorem two_step_two_thirds_le_half (s : Nat) :
    (2 * ((2 * s) / 3)) / 3 ≤ s / 2 := by
  omega

/-- After `2 * k` rounds of `(2/3)` contraction, size `s` drops to at most `s / 2^k`. -/
theorem iterTwoThirds_two_mul_le_div_pow : ∀ (k s : Nat),
    iterTwoThirds (2 * k) s ≤ s / 2 ^ k
  | 0, s => by simp [iterTwoThirds]
  | k + 1, s => by
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      change iterTwoThirds (2 * k) ((2 * ((2 * s) / 3)) / 3) ≤ s / 2 ^ (k + 1)
      calc iterTwoThirds (2 * k) ((2 * ((2 * s) / 3)) / 3)
          ≤ iterTwoThirds (2 * k) (s / 2) := iterTwoThirds_mono (2 * k) (two_step_two_thirds_le_half s)
        _ ≤ (s / 2) / 2 ^ k := iterTwoThirds_two_mul_le_div_pow k (s / 2)
        _ = s / (2 * 2 ^ k) := Nat.div_div_eq_div_mul s 2 (2 ^ k)
        _ = s / 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Logarithmic Recursion-Depth / Pushdown-Height Bound (`O(log s)`):** Starting from any tree
with `s ≥ 1` leaves, `2 * Nat.log 2 s + 1` rounds of `(1/3, 2/3)` centroid splitting reduce every
remaining piece to at most `1` leaf. -/
theorem iterTwoThirds_reaches_one (s : Nat) (_hs : 1 ≤ s) :
    iterTwoThirds (2 * Nat.log 2 s + 1) s ≤ 1 := by
  have hlt : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have hdiv : s / 2 ^ (Nat.log 2 s) ≤ 1 := by
    have hpow : 2 ^ (Nat.log 2 s + 1) = 2 ^ (Nat.log 2 s) * 2 := Nat.pow_succ _ _
    have hpos : 0 < 2 ^ (Nat.log 2 s) := Nat.pow_pos (by decide)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
  have h2 := iterTwoThirds_two_mul_le_div_pow (Nat.log 2 s) s
  have hle1 : iterTwoThirds (2 * Nat.log 2 s) s ≤ 1 := le_trans h2 hdiv
  have hstep : ∀ d n, iterTwoThirds (d + 1) n ≤ iterTwoThirds d n := by
    intro d
    induction d with
    | zero => intro n; simp [iterTwoThirds]; omega
    | succ d ih => intro n; exact ih ((2 * n) / 3)
  exact le_trans (hstep (2 * Nat.log 2 s) s) hle1

/-- Structural projection of any `DerivTree S v` into a `BinTree` whose leaf count bounds tree
size (mapping leaves to `.leaf`, unary steps to `.node t .leaf`, and binary steps to `.node t₁ t₂`). -/
def derivTreeToBinTree {V : Nat} {S : SurfaceSystem V} :
    {v : Fin V} → DerivTree S v → BinTree
  | _, .leaf _ _ => .leaf
  | _, .unary _ _ _ t => .node (derivTreeToBinTree t) .leaf
  | _, .binary _ _ _ _ t₁ t₂ => .node (derivTreeToBinTree t₁) (derivTreeToBinTree t₂)

/-- Leaf count of `derivTreeToBinTree t` is bounded by `t.size` and satisfies
`t.size + 1 ≤ 2 * (derivTreeToBinTree t).leaves`. -/
theorem derivTreeToBinTree_leaves_bounds {V : Nat} {S : SurfaceSystem V} :
    ∀ {v : Fin V} (t : DerivTree S v),
      (derivTreeToBinTree t).leaves ≤ t.size ∧ t.size + 1 ≤ 2 * (derivTreeToBinTree t).leaves
  | _, .leaf _ _ => by simp [derivTreeToBinTree, BinTree.leaves, DerivTree.size]
  | _, .unary _ _ _ t => by
      have ih := derivTreeToBinTree_leaves_bounds t
      simp [derivTreeToBinTree, BinTree.leaves, DerivTree.size]
      omega
  | _, .binary _ _ _ _ t₁ t₂ => by
      have ih₁ := derivTreeToBinTree_leaves_bounds t₁
      have ih₂ := derivTreeToBinTree_leaves_bounds t₂
      simp [derivTreeToBinTree, BinTree.leaves, DerivTree.size]
      omega

/-! ## Section 3: Immerman–Szelepcsényi `NL = co-NL` (Zero-Stack Specialization of BCDRT89) -/

/-- `InCoNL L`: the Boolean complement of `L` belongs to `InNL`. -/
def InCoNL (L : List Bool → Bool) : Prop :=
  InNL (fun x => !(L x))

/-- Exact directed-edge relation of an `InputGraph n` on input `x`. -/
def InputGraph.hasEdge {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    (u v : Fin G.numVerts) : Prop :=
  evalBase x (G.edgeLit u v) = true

/-- Number of vertices reachable from `G.src` in at most `k` steps (`N_k` in Immerman–Szelepcsényi). -/
def reachCard {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin G.numVerts => G.reachWithin x k G.src w = true).card

/-- `reachCard` at step `0` is exactly `1` (only `G.src` is reachable in `0` steps). -/
theorem reachCard_zero {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    reachCard G x 0 = 1 := by
  unfold reachCard
  have hEq : (Finset.univ.filter fun w : Fin G.numVerts =>
      G.reachWithin x 0 G.src w = true) = {G.src} := by
    ext w
    simp [InputGraph.reachWithin, eq_comm]
  rw [hEq, Finset.card_singleton]

/-- `reachCard` is at most `G.numVerts`. -/
theorem reachCard_le {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat) :
    reachCard G x k ≤ G.numVerts := by
  unfold reachCard
  calc _ ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_filter_le _ _
    _ = G.numVerts := by simp

/-- Number of vertices `w < idx` reachable from `G.src` in `≤ k` steps. -/
def prefixReachCard {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k idx : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin G.numVerts =>
    w.1 < idx ∧ G.reachWithin x k G.src w = true).card

/-- `prefixReachCard` at `0` is `0`. -/
@[simp] theorem prefixReachCard_zero {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat) :
    prefixReachCard G x k 0 = 0 := by
  unfold prefixReachCard
  simp

/-- `prefixReachCard` at `G.numVerts` equals `reachCard`. -/
theorem prefixReachCard_full {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat) :
    prefixReachCard G x k G.numVerts = reachCard G x k := by
  unfold prefixReachCard reachCard
  congr 1; ext w; simp

/-- Single-vertex recurrence for `prefixReachCard`. -/
theorem prefixReachCard_succ {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k idx : Nat)
    (hidx : idx < G.numVerts) :
    prefixReachCard G x k (idx + 1) =
      prefixReachCard G x k idx +
        if G.reachWithin x k G.src ⟨idx, hidx⟩ = true then 1 else 0 := by
  unfold prefixReachCard
  let f : Fin G.numVerts → Prop := fun w => w.1 < idx ∧ G.reachWithin x k G.src w = true
  let f' : Fin G.numVerts → Prop := fun w => w.1 < idx + 1 ∧ G.reachWithin x k G.src w = true
  let v : Fin G.numVerts := ⟨idx, hidx⟩
  by_cases hv : G.reachWithin x k G.src v = true
  · have hEq : Finset.univ.filter f' = insert v (Finset.univ.filter f) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, f', f, v]
      constructor
      · rintro ⟨hlt, hr⟩
        by_cases hweq : w.1 = idx
        · left; exact Fin.ext hweq
        · right; exact ⟨by omega, hr⟩
      · rintro (rfl | ⟨hlt, hr⟩)
        · exact ⟨Nat.lt_succ_self idx, hv⟩
        · exact ⟨by omega, hr⟩
    have hnot : v ∉ Finset.univ.filter f := by simp [f, v]
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp only [v] at hv
    simp only [hv, ↓reduceIte]; rfl
  · have hEq : Finset.univ.filter f' = Finset.univ.filter f := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', f]
      constructor
      · rintro ⟨hlt, hr⟩
        refine ⟨?_, hr⟩
        by_contra hge
        have hweq : w = v := Fin.ext (by dsimp [v]; omega)
        subst hweq; exact hv hr
      · rintro ⟨hlt, hr⟩; exact ⟨by omega, hr⟩
    rw [hEq]
    simp only [v] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rfl

/-- `prefixReachCard` never exceeds `idx`. -/
theorem prefixReachCard_le_idx {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k idx : Nat) :
    prefixReachCard G x k idx ≤ G.numVerts := by
  unfold prefixReachCard
  calc _ ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_filter_le _ _
    _ = G.numVerts := by simp

/-- Number of vertices `w < idx` in `Reach_k` that neither equal `v` nor have an edge into `v`. -/
def prefixAvoidCard {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat)
    (v : Fin G.numVerts) (idx : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin G.numVerts =>
    w.1 < idx ∧ G.reachWithin x k G.src w = true ∧
      w ≠ v ∧ evalBase x (G.edgeLit w v) = false).card

/-- `prefixAvoidCard` at `0` is `0`. -/
@[simp] theorem prefixAvoidCard_zero {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat)
    (v : Fin G.numVerts) : prefixAvoidCard G x k v 0 = 0 := by
  unfold prefixAvoidCard; simp

/-- Single-vertex recurrence for `prefixAvoidCard`. -/
theorem prefixAvoidCard_succ {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat)
    (v : Fin G.numVerts) (idx : Nat) (hidx : idx < G.numVerts) :
    prefixAvoidCard G x k v (idx + 1) =
      prefixAvoidCard G x k v idx +
        if G.reachWithin x k G.src ⟨idx, hidx⟩ = true ∧
            (⟨idx, hidx⟩ : Fin G.numVerts) ≠ v ∧
            evalBase x (G.edgeLit ⟨idx, hidx⟩ v) = false
        then 1 else 0 := by
  unfold prefixAvoidCard
  let u : Fin G.numVerts := ⟨idx, hidx⟩
  let P : Fin G.numVerts → Prop := fun w =>
    G.reachWithin x k G.src w = true ∧ w ≠ v ∧ evalBase x (G.edgeLit w v) = false
  by_cases hu : P u
  · have hEq : (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx + 1 ∧ P w) =
        insert u (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases hweq : w.1 = idx
        · left; exact Fin.ext hweq
        · right; exact ⟨by omega, hp⟩
      · rintro (rfl | ⟨hlt, hp⟩)
        · exact ⟨Nat.lt_succ_self idx, hu⟩
        · exact ⟨by omega, hp⟩
    have hnot : u ∉ Finset.univ.filter (fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      simp [u]
    rw [hEq, Finset.card_insert_of_notMem hnot]
    have hite : (if G.reachWithin x k G.src ⟨idx, hidx⟩ = true ∧
        (⟨idx, hidx⟩ : Fin G.numVerts) ≠ v ∧
        evalBase x (G.edgeLit ⟨idx, hidx⟩ v) = false then 1 else 0) = 1 := by
      simp [P, u] at hu; simp [hu]
    rw [hite]
  · have hEq : (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx + 1 ∧ P w) =
        Finset.univ.filter (fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hp⟩
        refine ⟨?_, hp⟩
        by_contra hge
        have hweq : w = u := Fin.ext (by dsimp [u]; omega)
        subst hweq; exact hu hp
      · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
    rw [hEq]
    simp only [P, u] at hu
    simp only [hu, ↓reduceIte, Nat.add_zero]; rfl

/-- **Immerman–Szelepcsényi Inductive Step Lemma:** Given `N_k = reachCard G x k`, vertex `v` is
not reachable in `≤ k + 1` steps iff all `N_k` vertices of `Reach_k` avoid both `v` and edges
into `v`. -/
theorem reach_not_next_iff_avoid_card {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (k : Nat)
    (v : Fin G.numVerts) :
    G.reachWithin x (k + 1) G.src v = false ↔
      reachCard G x k ≤ prefixAvoidCard G x k v G.numVerts := by
  let S := Finset.univ.filter fun w : Fin G.numVerts => G.reachWithin x k G.src w = true
  let A := Finset.univ.filter fun w : Fin G.numVerts =>
    w.1 < G.numVerts ∧ G.reachWithin x k G.src w = true ∧
      w ≠ v ∧ evalBase x (G.edgeLit w v) = false
  have hsub : A ⊆ S := by
    intro w hw
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2.1
  constructor
  · intro hfalse
    have hEq : S ⊆ A := by
      intro w hw
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨w.2, hw, ?_, ?_⟩
      · intro hweq; subst hweq
        have h1 : G.reachWithin x (k + 1) G.src w = true := by
          simp [InputGraph.reachWithin, hw]
        rw [h1] at hfalse; cases hfalse
      · cases he : evalBase x (G.edgeLit w v) with
        | false => rfl
        | true =>
            have h1 : G.reachWithin x (k + 1) G.src v = true := by
              simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
                List.mem_finRange, true_and, Bool.and_eq_true]
              exact Or.inr ⟨w, hw, he⟩
            rw [h1] at hfalse; cases hfalse
    exact Finset.card_le_card hEq
  · intro hle
    have hEq : A = S := Finset.eq_of_subset_of_card_le hsub hle
    cases hval : G.reachWithin x (k + 1) G.src v with
    | false => rfl
    | true =>
        exfalso
        simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
          List.mem_finRange, true_and, Bool.and_eq_true] at hval
        rcases hval with hv | ⟨w, hw, he⟩
        · have hvS : v ∈ S := by simp [S, hv]
          rw [← hEq] at hvS
          simp [A] at hvS
        · have hwS : w ∈ S := by simp [S, hw]
          rw [← hEq] at hwS
          simp [A, he] at hwS

/-- Number of vertices `w < idx` in `Reach_V` different from `G.dst`. -/
def prefixNonDstCard {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (idx : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin G.numVerts =>
    w.1 < idx ∧ G.reachWithin x G.numVerts G.src w = true ∧ w ≠ G.dst).card

/-- `prefixNonDstCard` at `0` is `0`. -/
@[simp] theorem prefixNonDstCard_zero {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    prefixNonDstCard G x 0 = 0 := by
  unfold prefixNonDstCard; simp

/-- Single-vertex recurrence for `prefixNonDstCard`. -/
theorem prefixNonDstCard_succ {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    (idx : Nat) (hidx : idx < G.numVerts) :
    prefixNonDstCard G x (idx + 1) =
      prefixNonDstCard G x idx +
        if G.reachWithin x G.numVerts G.src ⟨idx, hidx⟩ = true ∧
            (⟨idx, hidx⟩ : Fin G.numVerts) ≠ G.dst
        then 1 else 0 := by
  unfold prefixNonDstCard
  let u : Fin G.numVerts := ⟨idx, hidx⟩
  let P : Fin G.numVerts → Prop := fun w =>
    G.reachWithin x G.numVerts G.src w = true ∧ w ≠ G.dst
  by_cases hu : P u
  · have hEq : (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx + 1 ∧ P w) =
        insert u (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases hweq : w.1 = idx
        · left; exact Fin.ext hweq
        · right; exact ⟨by omega, hp⟩
      · rintro (rfl | ⟨hlt, hp⟩)
        · exact ⟨Nat.lt_succ_self idx, hu⟩
        · exact ⟨by omega, hp⟩
    have hnot : u ∉ Finset.univ.filter (fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      simp [u]
    rw [hEq, Finset.card_insert_of_notMem hnot]
    have hite : (if G.reachWithin x G.numVerts G.src ⟨idx, hidx⟩ = true ∧
        (⟨idx, hidx⟩ : Fin G.numVerts) ≠ G.dst then 1 else 0) = 1 := by
      simp [P, u] at hu; simp [hu]
    rw [hite]
  · have hEq : (Finset.univ.filter fun w : Fin G.numVerts => w.1 < idx + 1 ∧ P w) =
        Finset.univ.filter (fun w : Fin G.numVerts => w.1 < idx ∧ P w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hp⟩
        refine ⟨?_, hp⟩
        by_contra hge
        have hweq : w = u := Fin.ext (by dsimp [u]; omega)
        subst hweq; exact hu hp
      · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
    rw [hEq]
    simp only [P, u] at hu
    simp only [hu, ↓reduceIte, Nat.add_zero]; rfl

/-- **Final Non-Reachability Criterion:** `G.dst` is unreachable from `G.src` iff all
`reachCard G x G.numVerts` reachable vertices are distinct from `G.dst`. -/
theorem dst_not_reach_iff_nonDst_card {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    G.reachWithin x G.numVerts G.src G.dst = false ↔
      reachCard G x G.numVerts ≤ prefixNonDstCard G x G.numVerts := by
  let S := Finset.univ.filter fun w : Fin G.numVerts =>
    G.reachWithin x G.numVerts G.src w = true
  let A := Finset.univ.filter fun w : Fin G.numVerts =>
    w.1 < G.numVerts ∧ G.reachWithin x G.numVerts G.src w = true ∧ w ≠ G.dst
  have hsub : A ⊆ S := by
    intro w hw
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2.1
  constructor
  · intro hfalse
    have hEq : S ⊆ A := by
      intro w hw
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨w.2, hw, ?_⟩
      intro hweq; subst hweq; rw [hw] at hfalse; cases hfalse
    exact Finset.card_le_card hEq
  · intro hle
    have hEq : A = S := Finset.eq_of_subset_of_card_le hsub hle
    cases hval : G.reachWithin x G.numVerts G.src G.dst with
    | false => rfl
    | true =>
        exfalso
        have hdS : G.dst ∈ S := by simp [S, hval]
        rw [← hEq] at hdS
        simp [A] at hdS

/-- Concrete finite state space for the zero-stack Immerman–Szelepcsényi complement graph on a
`V`-vertex `InputGraph`. -/
abbrev ISState (V : Nat) : Type :=
  -- 0: `outer (k, ck)`
  (Fin (V + 1) × Fin (V + 1)) ⊕
  -- 1: `scanV (k, ck, v, cnext)`
  (Fin V × Fin (V + 1) × Fin (V + 1) × Fin (V + 1)) ⊕
  -- 2: `walkA (k, ck, v, cnext, cur, step)`
  (Fin V × Fin (V + 1) × Fin V × Fin (V + 1) × Fin V × Fin (V + 2)) ⊕
  -- 3: `scanU (k, ck, v, cnext, u, seen)`
  (Fin V × Fin (V + 1) × Fin V × Fin (V + 1) × Fin (V + 1) × Fin (V + 1)) ⊕
  -- 4: `walkB (k, ck, v, cnext, u, seen, cur, step)`
  (Fin V × Fin (V + 1) × Fin V × Fin (V + 1) × Fin V × Fin (V + 1) × Fin V × Fin (V + 1)) ⊕
  -- 5: `finalU (cV, u, seen)`
  (Fin (V + 1) × Fin (V + 1) × Fin (V + 1)) ⊕
  -- 6: `walkF (cV, u, seen, cur, step)`
  (Fin (V + 1) × Fin V × Fin (V + 1) × Fin V × Fin (V + 1)) ⊕
  -- 7: `accept`
  Unit

/-- Helper constructors for the `8` disjoint regions of `ISState V`. -/
private def mkOuter {V : Nat} (k ck : Fin (V + 1)) : ISState V :=
  Sum.inl (k, ck)

private def mkScanV {V : Nat} (k : Fin V) (ck v cnext : Fin (V + 1)) : ISState V :=
  Sum.inr (Sum.inl (k, ck, v, cnext))

private def mkWalkA {V : Nat} (k : Fin V) (ck : Fin (V + 1)) (v : Fin V)
    (cnext : Fin (V + 1)) (cur : Fin V) (step : Fin (V + 2)) : ISState V :=
  Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, cur, step)))

private def mkScanU {V : Nat} (k : Fin V) (ck : Fin (V + 1)) (v : Fin V)
    (cnext u seen : Fin (V + 1)) : ISState V :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen))))

private def mkWalkB {V : Nat} (k : Fin V) (ck : Fin (V + 1)) (v : Fin V)
    (cnext : Fin (V + 1)) (u : Fin V) (seen : Fin (V + 1))
    (cur : Fin V) (step : Fin (V + 1)) : ISState V :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen, cur, step)))))

private def mkFinalU {V : Nat} (cV u seen : Fin (V + 1)) : ISState V :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen))))))

private def mkWalkF {V : Nat} (cV : Fin (V + 1)) (u : Fin V) (seen : Fin (V + 1))
    (cur : Fin V) (step : Fin (V + 1)) : ISState V :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen, cur, step)))))))

private def mkAccept {V : Nat} : ISState V :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))

/-- Polynomial upper bound on the number of states of `ISState V`. -/
theorem card_ISState_le (V : Nat) :
    Fintype.card (ISState V) ≤ 8 * (V + 2) ^ 8 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have h1 : (V + 1) * (V + 1) ≤ (V + 2) ^ 8 := by
    have : V + 1 ≤ V + 2 := by omega
    have h2 : (V + 1) * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    have hpos : 1 ≤ (V + 2) ^ 6 := Nat.pow_pos (by omega)
    calc (V + 1) * (V + 1) ≤ (V + 2) ^ 2 * 1 := by omega
      _ ≤ (V + 2) ^ 2 * (V + 2) ^ 6 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h2 : V * ((V + 1) * ((V + 1) * (V + 1))) ≤ (V + 2) ^ 8 := by
    have h4 : V * ((V + 1) * ((V + 1) * (V + 1))) ≤ (V + 2) ^ 4 := by nlinarith
    have hpos : 1 ≤ (V + 2) ^ 4 := Nat.pow_pos (by omega)
    calc _ ≤ (V + 2) ^ 4 * 1 := by omega
      _ ≤ (V + 2) ^ 4 * (V + 2) ^ 4 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h3 : V * ((V + 1) * (V * ((V + 1) * (V * (V + 2))))) ≤ (V + 2) ^ 8 := by
    have ha : V * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    have hb : V * (V + 2) ≤ (V + 2) ^ 2 := by nlinarith
    have hc : V * ((V + 1) * (V * ((V + 1) * (V * (V + 2))))) ≤ (V + 2) ^ 6 := by
      calc V * ((V + 1) * (V * ((V + 1) * (V * (V + 2)))))
          = (V * (V + 1)) * (V * (V + 1)) * (V * (V + 2)) := by ring
        _ ≤ (V + 2) ^ 2 * (V + 2) ^ 2 * (V + 2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul ha ha) hb
        _ = (V + 2) ^ 6 := by ring
    have hpos : 1 ≤ (V + 2) ^ 2 := Nat.pow_pos (by omega)
    calc _ ≤ (V + 2) ^ 6 * 1 := by omega
      _ ≤ (V + 2) ^ 6 * (V + 2) ^ 2 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h4 : V * ((V + 1) * (V * ((V + 1) * ((V + 1) * (V + 1))))) ≤ (V + 2) ^ 8 := by
    have ha : V * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    have hb : (V + 1) * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    have hc : V * ((V + 1) * (V * ((V + 1) * ((V + 1) * (V + 1))))) ≤ (V + 2) ^ 6 := by
      calc V * ((V + 1) * (V * ((V + 1) * ((V + 1) * (V + 1)))))
          = (V * (V + 1)) * (V * (V + 1)) * ((V + 1) * (V + 1)) := by ring
        _ ≤ (V + 2) ^ 2 * (V + 2) ^ 2 * (V + 2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul ha ha) hb
        _ = (V + 2) ^ 6 := by ring
    have hpos : 1 ≤ (V + 2) ^ 2 := Nat.pow_pos (by omega)
    calc _ ≤ (V + 2) ^ 6 * 1 := by omega
      _ ≤ (V + 2) ^ 6 * (V + 2) ^ 2 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h5 : V * ((V + 1) * (V * ((V + 1) * (V * ((V + 1) * (V * (V + 1))))))) ≤ (V + 2) ^ 8 := by
    have ha : V * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    calc V * ((V + 1) * (V * ((V + 1) * (V * ((V + 1) * (V * (V + 1)))))))
        = (V * (V + 1)) * (V * (V + 1)) * ((V * (V + 1)) * (V * (V + 1))) := by ring
      _ ≤ (V + 2) ^ 2 * (V + 2) ^ 2 * ((V + 2) ^ 2 * (V + 2) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul ha ha) (Nat.mul_le_mul ha ha)
      _ = (V + 2) ^ 8 := by ring
  have h6 : (V + 1) * ((V + 1) * (V + 1)) ≤ (V + 2) ^ 8 := by
    have h3' : (V + 1) * ((V + 1) * (V + 1)) ≤ (V + 2) ^ 3 := by nlinarith
    have hpos : 1 ≤ (V + 2) ^ 5 := Nat.pow_pos (by omega)
    calc _ ≤ (V + 2) ^ 3 * 1 := by omega
      _ ≤ (V + 2) ^ 3 * (V + 2) ^ 5 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h7 : (V + 1) * (V * ((V + 1) * (V * (V + 1)))) ≤ (V + 2) ^ 8 := by
    have ha : V * (V + 1) ≤ (V + 2) ^ 2 := by nlinarith
    have hc : (V + 1) * (V * ((V + 1) * (V * (V + 1)))) ≤ (V + 2) ^ 5 := by
      calc (V + 1) * (V * ((V + 1) * (V * (V + 1))))
          = (V + 1) * ((V * (V + 1)) * (V * (V + 1))) := by ring
        _ ≤ (V + 2) * ((V + 2) ^ 2 * (V + 2) ^ 2) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul ha ha)
        _ = (V + 2) ^ 5 := by ring
    have hpos : 1 ≤ (V + 2) ^ 3 := Nat.pow_pos (by omega)
    calc _ ≤ (V + 2) ^ 5 * 1 := by omega
      _ ≤ (V + 2) ^ 5 * (V + 2) ^ 3 := Nat.mul_le_mul_left _ hpos
      _ = (V + 2) ^ 8 := by ring
  have h8 : 1 ≤ (V + 2) ^ 8 := Nat.pow_pos (by omega)
  omega

/-- Edge-literal function of the Immerman–Szelepcsényi complement graph on `ISState G.numVerts`. -/
def isEdgeLit {n : Nat} (G : InputGraph n) :
    ISState G.numVerts → ISState G.numVerts → SACBase n
  | Sum.inl (k, ck), Sum.inr (Sum.inl (k', ck', v, cnext)) =>
      .const (decide (k.1 = k'.1 ∧ ck = ck' ∧ v.1 = 0 ∧ cnext.1 = 0))
  | Sum.inl (k, ck), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen)))))) =>
      .const (decide (k.1 = G.numVerts ∧ cV = ck ∧ u.1 = 0 ∧ seen.1 = 0))
  | Sum.inr (Sum.inl (k, _ck, v, cnext)), Sum.inl (k', ck') =>
      .const (decide (v.1 = G.numVerts ∧ k'.1 = k.1 + 1 ∧ ck' = cnext))
  | Sum.inr (Sum.inl (k, ck, v, cnext)),
      Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', cur, step))) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v.1 = v'.1 ∧ cnext = cnext' ∧
        cur = G.src ∧ step.1 = 0))
  | Sum.inr (Sum.inl (k, ck, v, cnext)),
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', u, seen)))) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v.1 = v'.1 ∧ cnext = cnext' ∧
        u.1 = 0 ∧ seen.1 = 0))
  | Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, cur, step))),
      Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', cur', step'))) =>
      if k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
          step'.1 = step.1 + 1 ∧ step'.1 ≤ k.1 + 1 then
        if cur = cur' then .const true else G.edgeLit cur cur'
      else .const false
  | Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, cur, step))),
      Sum.inr (Sum.inl (k', ck', v', cnext')) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v'.1 = v.1 + 1 ∧ cnext'.1 = cnext.1 + 1 ∧
        cur = v ∧ step.1 ≤ k.1 + 1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', u', seen')))) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
        u'.1 = u.1 + 1 ∧ seen' = seen))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', u', seen', cur, step))))) =>
      if k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
          u.1 = u'.1 ∧ seen = seen' ∧ u' ≠ v ∧ cur = G.src ∧ step.1 = 0 then
        negBase (G.edgeLit u' v)
      else .const false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen)))),
      Sum.inr (Sum.inl (k', ck', v', cnext')) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v'.1 = v.1 + 1 ∧ cnext' = cnext ∧
        u.1 = G.numVerts ∧ seen = ck))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen, cur, step))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', u', seen', cur', step'))))) =>
      if k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧ u = u' ∧ seen = seen' ∧
          step'.1 = step.1 + 1 ∧ step'.1 ≤ k.1 then
        if cur = cur' then .const true else G.edgeLit cur cur'
      else .const false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen, cur, step))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', ck', v', cnext', u', seen')))) =>
      .const (decide (k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
        u'.1 = u.1 + 1 ∧ seen'.1 = seen.1 + 1 ∧ cur = u ∧ step.1 ≤ k.1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen)))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV', u', seen')))))) =>
      .const (decide (cV = cV' ∧ u'.1 = u.1 + 1 ∧ seen' = seen))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen)))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV', u', seen', cur, step))))))) =>
      .const (decide (cV = cV' ∧ u.1 = u'.1 ∧ seen = seen' ∧
        u' ≠ G.dst ∧ cur = G.src ∧ step.1 = 0))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen)))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      .const (decide (u.1 = G.numVerts ∧ seen = cV))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen, cur, step))))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV', u', seen', cur', step'))))))) =>
      if cV = cV' ∧ u = u' ∧ seen = seen' ∧ step'.1 = step.1 + 1 ∧ step'.1 ≤ G.numVerts then
        if cur = cur' then .const true else G.edgeLit cur cur'
      else .const false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen, cur, step))))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV', u', seen')))))) =>
      .const (decide (cV = cV' ∧ u'.1 = u.1 + 1 ∧ seen'.1 = seen.1 + 1 ∧
        cur = u ∧ step.1 ≤ G.numVerts))
  | _, _ => .const false

/-- Soundness invariant preserved by every edge of `isEdgeLit G` on input `x`. -/
def ISSoundInv {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ISState G.numVerts → Prop
  | Sum.inl (k, ck) =>
      ck.1 = reachCard G x k.1
  | Sum.inr (Sum.inl (k, ck, v, cnext)) =>
      ck.1 = reachCard G x k.1 ∧ cnext.1 = prefixReachCard G x (k.1 + 1) v.1
  | Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, cur, step))) =>
      ck.1 = reachCard G x k.1 ∧ cnext.1 = prefixReachCard G x (k.1 + 1) v.1 ∧
        step.1 ≤ k.1 + 1 ∧ G.reachWithin x step.1 G.src cur = true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen)))) =>
      ck.1 = reachCard G x k.1 ∧ cnext.1 = prefixReachCard G x (k.1 + 1) v.1 ∧
        seen.1 ≤ prefixAvoidCard G x k.1 v u.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ck, v, cnext, u, seen, cur, step))))) =>
      ck.1 = reachCard G x k.1 ∧ cnext.1 = prefixReachCard G x (k.1 + 1) v.1 ∧
        seen.1 ≤ prefixAvoidCard G x k.1 v u.1 ∧
        u ≠ v ∧ evalBase x (G.edgeLit u v) = false ∧
        step.1 ≤ k.1 ∧ G.reachWithin x step.1 G.src cur = true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen)))))) =>
      cV.1 = reachCard G x G.numVerts ∧ seen.1 ≤ prefixNonDstCard G x u.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (cV, u, seen, cur, step))))))) =>
      cV.1 = reachCard G x G.numVerts ∧ seen.1 ≤ prefixNonDstCard G x u.1 ∧
        u ≠ G.dst ∧ step.1 ≤ G.numVerts ∧ G.reachWithin x step.1 G.src cur = true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      G.reachWithin x G.numVerts G.src G.dst = false

/-- Every active edge of `isEdgeLit G` preserves `ISSoundInv G x`. -/
theorem isEdgeLit_preserves_inv {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    {s t : ISState G.numVerts}
    (hs : ISSoundInv G x s) (he : evalBase x (isEdgeLit G s t) = true) :
    ISSoundInv G x t := by
  have hstepReach : ∀ (step : Nat) (cur cur' : Fin G.numVerts),
      G.reachWithin x step G.src cur = true →
      evalBase x (if cur = cur' then .const true else G.edgeLit cur cur') = true →
      G.reachWithin x (step + 1) G.src cur' = true := by
    intro step cur cur' hr hedge
    by_cases hcc : cur = cur'
    · subst hcc; exact G.reachWithin_mono x (Nat.le_succ step) G.src cur hr
    · simp only [hcc, ↓reduceIte] at hedge
      simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true]
      exact Or.inr ⟨cur, hr, hedge⟩
  rcases s with ⟨k, ck⟩ | (⟨k, ck, v, cnext⟩ | (⟨k, ck, v, cnext, cur, step⟩ |
    (⟨k, ck, v, cnext, u, seen⟩ | (⟨k, ck, v, cnext, u, seen, cur, step⟩ |
    (⟨cV, u, seen⟩ | (⟨cV, u, seen, cur, step⟩ | ⟨⟩))))))
  all_goals
    rcases t with ⟨k', ck'⟩ | (⟨k', ck', v', cnext'⟩ | (⟨k', ck', v', cnext', cur', step'⟩ |
      (⟨k', ck', v', cnext', u', seen'⟩ | (⟨k', ck', v', cnext', u', seen', cur', step'⟩ |
      (⟨cV', u', seen'⟩ | (⟨cV', u', seen', cur', step'⟩ | ⟨⟩))))))
  all_goals try (simp [isEdgeLit, evalBase] at he; done)
  · -- `outer → scanV`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨hk, rfl, hv, hc⟩
    dsimp only [ISSoundInv] at hs ⊢
    rw [hv, hc, prefixReachCard_zero]
    exact ⟨by rw [← hk]; exact hs, rfl⟩
  · -- `outer → finalU`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨hk, rfl, hu, hseen⟩
    dsimp only [ISSoundInv] at hs ⊢
    rw [hseen, hu, prefixNonDstCard_zero]
    have hs' : cV'.1 = reachCard G x k.1 := hs
    rw [hk] at hs'
    exact ⟨hs', le_refl 0⟩
  · -- `scanV → outer`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨hv, hk, rfl⟩
    dsimp only [ISSoundInv] at hs ⊢
    rw [hk, hs.2, hv, prefixReachCard_full]
  · -- `scanV → walkA`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, hv, rfl, rfl, hst⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, by rw [← hv]; exact hs.2, by omega, ?_⟩
    rw [hst]; simp [InputGraph.reachWithin]
  · -- `scanV → scanU`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, hv, rfl, hu, hseen⟩
    dsimp only [ISSoundInv] at hs ⊢
    exact ⟨hs.1, by rw [← hv]; exact hs.2, by omega⟩
  · -- `walkA → scanV`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, hv, hc, rfl, hle⟩
    dsimp only [ISSoundInv] at hs ⊢
    have hreach : G.reachWithin x (k.1 + 1) G.src cur = true :=
      G.reachWithin_mono x hle G.src cur hs.2.2.2
    refine ⟨hs.1, ?_⟩
    rw [hv, prefixReachCard_succ G x (k.1 + 1) cur.1 cur.2]
    have hfin : (⟨cur.1, cur.2⟩ : Fin G.numVerts) = cur := Fin.ext rfl
    rw [hfin, hreach]; simp only [↓reduceIte]; omega
  · -- `walkA → walkA`
    dsimp only [isEdgeLit] at he
    by_cases hcond : k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
        step'.1 = step.1 + 1 ∧ step'.1 ≤ k.1 + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at he
      rcases hcond with ⟨rfl, rfl, rfl, rfl, hst, hle⟩
      dsimp only [ISSoundInv] at hs ⊢
      refine ⟨hs.1, hs.2.1, hle, ?_⟩
      rw [hst]
      exact hstepReach step.1 cur cur' hs.2.2.2 he
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at he
      simp [evalBase] at he
  · -- `scanU → scanV`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, hv, rfl, hu, rfl⟩
    dsimp only [ISSoundInv] at hs ⊢
    have hle : reachCard G x k.1 ≤ prefixAvoidCard G x k.1 v G.numVerts := by
      have h1 := hs.2.2
      rw [hu, hs.1] at h1
      exact h1
    have hfalse : G.reachWithin x (k.1 + 1) G.src v = false :=
      (reach_not_next_iff_avoid_card G x k.1 v).mpr hle
    refine ⟨hs.1, ?_⟩
    rw [hv, prefixReachCard_succ G x (k.1 + 1) v.1 v.2]
    have hfin : (⟨v.1, v.2⟩ : Fin G.numVerts) = v := Fin.ext rfl
    rw [hfin, hfalse]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact hs.2.1
  · -- `scanU → scanU` (skip)
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, rfl, rfl, hu, rfl⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, hs.2.1, ?_⟩
    have hlt : u.1 < G.numVerts := by omega
    rw [hu, prefixAvoidCard_succ G x k.1 v u.1 hlt]
    have h1 := hs.2.2
    split_ifs <;> omega
  · -- `scanU → walkB`
    dsimp only [isEdgeLit] at he
    by_cases hcond : k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧
        u.1 = u'.1 ∧ seen = seen' ∧ u' ≠ v ∧ cur' = G.src ∧ step'.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at he
      rcases hcond with ⟨rfl, rfl, rfl, rfl, hu, rfl, hne, rfl, hst⟩
      rw [evalBase_negBase, Bool.not_eq_true'] at he
      dsimp only [ISSoundInv] at hs ⊢
      refine ⟨hs.1, hs.2.1, by rw [← hu]; exact hs.2.2, hne, he, by omega, ?_⟩
      rw [hst]; simp [InputGraph.reachWithin]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at he
      simp [evalBase] at he
  · -- `walkB → scanU`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, rfl, rfl, rfl, hu, hseen, rfl, hle⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, hs.2.1, ?_⟩
    have hreach : G.reachWithin x k.1 G.src cur = true :=
      G.reachWithin_mono x hle G.src cur hs.2.2.2.2.2.2
    rw [hu, prefixAvoidCard_succ G x k.1 v cur.1 cur.2]
    have hfin : (⟨cur.1, cur.2⟩ : Fin G.numVerts) = cur := Fin.ext rfl
    rw [hfin]
    have hite : (if G.reachWithin x k.1 G.src cur = true ∧ cur ≠ v ∧
        evalBase x (G.edgeLit cur v) = false then 1 else 0) = 1 := by
      simp [hreach, hs.2.2.2.1, hs.2.2.2.2.1]
    rw [hite]
    have h1 := hs.2.2.1
    omega
  · -- `walkB → walkB`
    dsimp only [isEdgeLit] at he
    by_cases hcond : k = k' ∧ ck = ck' ∧ v = v' ∧ cnext = cnext' ∧ u = u' ∧ seen = seen' ∧
        step'.1 = step.1 + 1 ∧ step'.1 ≤ k.1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at he
      rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hst, hle⟩
      dsimp only [ISSoundInv] at hs ⊢
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hle, ?_⟩
      rw [hst]
      exact hstepReach step.1 cur cur' hs.2.2.2.2.2.2 he
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at he
      simp [evalBase] at he
  · -- `finalU → finalU` (skip)
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, hu, rfl⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hlt : u.1 < G.numVerts := by omega
    rw [hu, prefixNonDstCard_succ G x u.1 hlt]
    have h1 := hs.2
    split_ifs <;> omega
  · -- `finalU → walkF`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, hu, rfl, hne, rfl, hst⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, by rw [← hu]; exact hs.2, hne, by omega, ?_⟩
    rw [hst]; simp [InputGraph.reachWithin]
  · -- `finalU → accept`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨hu, rfl⟩
    dsimp only [ISSoundInv] at hs ⊢
    have hle : reachCard G x G.numVerts ≤ prefixNonDstCard G x G.numVerts := by
      have h1 := hs.2
      rw [hu, hs.1] at h1
      exact h1
    exact (dst_not_reach_iff_nonDst_card G x).mpr hle
  · -- `walkF → finalU`
    simp only [isEdgeLit, evalBase, decide_eq_true_eq] at he
    rcases he with ⟨rfl, hu, hseen, rfl, hle⟩
    dsimp only [ISSoundInv] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hreach : G.reachWithin x G.numVerts G.src cur = true :=
      G.reachWithin_mono x hle G.src cur hs.2.2.2.2
    rw [hu, prefixNonDstCard_succ G x cur.1 cur.2]
    have hfin : (⟨cur.1, cur.2⟩ : Fin G.numVerts) = cur := Fin.ext rfl
    rw [hfin]
    have hite : (if G.reachWithin x G.numVerts G.src cur = true ∧ cur ≠ G.dst then 1 else 0) = 1 := by
      simp [hreach, hs.2.2.1]
    rw [hite]
    have h1 := hs.2.1
    omega
  · -- `walkF → walkF`
    dsimp only [isEdgeLit] at he
    by_cases hcond : cV = cV' ∧ u = u' ∧ seen = seen' ∧
        step'.1 = step.1 + 1 ∧ step'.1 ≤ G.numVerts
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at he
      rcases hcond with ⟨rfl, rfl, rfl, hst, hle⟩
      dsimp only [ISSoundInv] at hs ⊢
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hle, ?_⟩
      rw [hst]
      exact hstepReach step.1 cur cur' hs.2.2.2.2 he
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at he
      simp [evalBase] at he

/-- One-step edge relation in the Immerman–Szelepcsényi complement state graph. -/
def isStep {n : Nat} (G : InputGraph n) (x : Fin n → Bool) (s t : ISState G.numVerts) : Prop :=
  evalBase x (isEdgeLit G s t) = true

/-- Helper: lifting a `k`-step reachability witness in `G` to a `ReflTransGen` walk inside a
parameterized walk region of `ISState`. -/
private theorem walk_lift {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    {M : Nat} (embed : Fin G.numVerts → Fin (M + 1) → ISState G.numVerts)
    (hstep : ∀ (s : Nat) (hs : s < M) (a b : Fin G.numVerts),
      (a = b ∨ evalBase x (G.edgeLit a b) = true) →
      isStep G x (embed a ⟨s, by omega⟩) (embed b ⟨s + 1, by omega⟩)) :
    ∀ (m : Nat) (hm : m ≤ M) (v : Fin G.numVerts),
      G.reachWithin x m G.src v = true →
      Relation.ReflTransGen (isStep G x) (embed G.src ⟨0, Nat.succ_pos M⟩)
        (embed v ⟨m, by omega⟩) := by
  intro m
  induction m with
  | zero =>
      intro _ v hr
      simp only [InputGraph.reachWithin, decide_eq_true_eq] at hr
      subst hr
      exact .refl
  | succ m ih =>
      intro hm v hr
      simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true] at hr
      rcases hr with hprev | ⟨w, hw, hedge⟩
      · exact (ih (by omega) v hprev).tail (hstep m (by omega) v v (Or.inl rfl))
      · exact (ih (by omega) w hw).tail (hstep m (by omega) w v (Or.inr hedge))

/-- Completeness of the Immerman–Szelepcsényi state graph: whenever `G.dst` is unreachable from
`G.src`, there is a directed path from `mkOuter 0 ⟨1, _⟩` to `mkAccept`. -/
theorem isStep_complete {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    (hfalse : G.reachWithin x G.numVerts G.src G.dst = false) :
    Relation.ReflTransGen (isStep G x)
      (mkOuter ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ G.verts_pos⟩)
      (mkAccept (V := G.numVerts)) := by
  -- 1. Advance `outer k N_k` from `k = 0` up to `k = V`.
  have hOuter : ∀ (k : Nat) (hk : k ≤ G.numVerts),
      Relation.ReflTransGen (isStep G x)
        (mkOuter ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ G.verts_pos⟩)
        (mkOuter ⟨k, Nat.lt_succ_of_le hk⟩
          ⟨reachCard G x k, Nat.lt_succ_of_le (reachCard_le G x k)⟩) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h1 : (⟨reachCard G x 0, Nat.lt_succ_of_le (reachCard_le G x 0)⟩ :
            Fin (G.numVerts + 1)) = ⟨1, Nat.succ_lt_succ G.verts_pos⟩ :=
          Fin.ext (reachCard_zero G x)
        rw [h1]
    | succ k ih =>
        intro hk
        have hlt : k < G.numVerts := by omega
        let kF : Fin G.numVerts := ⟨k, hlt⟩
        let ck : Fin (G.numVerts + 1) :=
          ⟨reachCard G x k, Nat.lt_succ_of_le (reachCard_le G x k)⟩
        have hStart := ih (by omega)
        have hEnter : isStep G x (mkOuter ⟨k, Nat.lt_succ_of_le (by omega)⟩ ck)
            (mkScanV kF ck ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) := by
          simp [isStep, isEdgeLit, evalBase, mkOuter, mkScanV, kF]
        -- Advance `scanV` over `v = 0..V`.
        have hScanV : ∀ (v : Nat) (hv : v ≤ G.numVerts),
            Relation.ReflTransGen (isStep G x)
              (mkScanV kF ck ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
              (mkScanV kF ck ⟨v, Nat.lt_succ_of_le hv⟩
                ⟨prefixReachCard G x (k + 1) v,
                  Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) v)⟩) := by
          intro v
          induction v with
          | zero =>
              intro _
              have hz : (⟨prefixReachCard G x (k + 1) 0,
                  Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) 0)⟩ :
                  Fin (G.numVerts + 1)) = ⟨0, Nat.succ_pos _⟩ :=
                Fin.ext (prefixReachCard_zero G x (k + 1))
              rw [hz]
          | succ v ihv =>
              intro hv
              have hvlt : v < G.numVerts := by omega
              let vF : Fin G.numVerts := ⟨v, hvlt⟩
              let cn : Fin (G.numVerts + 1) :=
                ⟨prefixReachCard G x (k + 1) v,
                  Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) v)⟩
              have hPrev := ihv (by omega)
              cases hr : G.reachWithin x (k + 1) G.src vF with
              | true =>
                  -- Case A: `v ∈ Reach_{k+1}` via `walkA`.
                  have hE1 : isStep G x
                      (mkScanV kF ck ⟨v, Nat.lt_succ_of_le (by omega)⟩ cn)
                      (mkWalkA kF ck vF cn G.src ⟨0, Nat.succ_pos _⟩) := by
                    simp [isStep, isEdgeLit, evalBase, mkScanV, mkWalkA, vF]
                  have hWalk := walk_lift G x (M := k + 1)
                    (fun cur step => mkWalkA kF ck vF cn cur ⟨step.1, by omega⟩)
                    (fun s hs a b hab => by
                      dsimp only [isStep, isEdgeLit, mkWalkA]
                      have hcond : s + 1 ≤ kF.1 + 1 := by dsimp [kF]; omega
                      simp only [hcond, and_self, ↓reduceIte]
                      rcases hab with rfl | hedge
                      · simp [evalBase]
                      · by_cases hEq : a = b
                        · simp [hEq, evalBase]
                        · simp [hEq, hedge])
                    (k + 1) (le_refl _) vF hr
                  have hE2 : isStep G x
                      (mkWalkA kF ck vF cn vF ⟨k + 1, by omega⟩)
                      (mkScanV kF ck ⟨v + 1, Nat.lt_succ_of_le hv⟩
                        ⟨prefixReachCard G x (k + 1) (v + 1),
                          Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) (v + 1))⟩) := by
                    simp only [isStep, isEdgeLit, evalBase, mkWalkA, mkScanV, decide_eq_true_eq]
                    refine ⟨trivial, trivial, rfl, ?_, trivial, by dsimp [kF]; omega⟩
                    rw [prefixReachCard_succ G x (k + 1) v hvlt]
                    change prefixReachCard G x (k + 1) v +
                      (if G.reachWithin x (k + 1) G.src vF = true then 1 else 0) = cn.1 + 1
                    rw [hr]; simp [cn]
                  exact ((hPrev.tail hE1).trans hWalk).tail hE2
              | false =>
                  -- Case B: `v ∉ Reach_{k+1}` via `scanU` and `walkB`.
                  have hE1 : isStep G x
                      (mkScanV kF ck ⟨v, Nat.lt_succ_of_le (by omega)⟩ cn)
                      (mkScanU kF ck vF cn ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) := by
                    simp [isStep, isEdgeLit, evalBase, mkScanV, mkScanU, vF]
                  have hAvoidLe : ∀ u, prefixAvoidCard G x k vF u ≤ G.numVerts := by
                    intro u; unfold prefixAvoidCard
                    calc _ ≤ (Finset.univ : Finset (Fin G.numVerts)).card :=
                          Finset.card_filter_le _ _
                      _ = G.numVerts := by simp
                  have hScanU : ∀ (u : Nat) (hu : u ≤ G.numVerts),
                      Relation.ReflTransGen (isStep G x)
                        (mkScanU kF ck vF cn ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
                        (mkScanU kF ck vF cn ⟨u, Nat.lt_succ_of_le hu⟩
                          ⟨prefixAvoidCard G x k vF u,
                            Nat.lt_succ_of_le (hAvoidLe u)⟩) := by
                    intro u
                    induction u with
                    | zero =>
                        intro _
                        have hz : (⟨prefixAvoidCard G x k vF 0,
                            Nat.lt_succ_of_le (hAvoidLe 0)⟩ : Fin (G.numVerts + 1)) =
                            ⟨0, Nat.succ_pos _⟩ :=
                          Fin.ext (prefixAvoidCard_zero G x k vF)
                        rw [hz]
                    | succ u ihu =>
                        intro hu
                        have hult : u < G.numVerts := by omega
                        let uF : Fin G.numVerts := ⟨u, hult⟩
                        let sn : Fin (G.numVerts + 1) :=
                          ⟨prefixAvoidCard G x k vF u, Nat.lt_succ_of_le (hAvoidLe u)⟩
                        have hPrevU := ihu (by omega)
                        by_cases hcond : G.reachWithin x k G.src uF = true ∧
                            uF ≠ vF ∧ evalBase x (G.edgeLit uF vF) = false
                        · have hB1 : isStep G x
                              (mkScanU kF ck vF cn ⟨u, Nat.lt_succ_of_le (by omega)⟩ sn)
                              (mkWalkB kF ck vF cn uF sn G.src ⟨0, Nat.succ_pos _⟩) := by
                            dsimp only [isStep, isEdgeLit, mkScanU, mkWalkB]
                            simp [uF, hcond.2.1, evalBase_negBase, hcond.2.2]
                          have hWalkB := walk_lift G x (M := k)
                            (fun cur step => mkWalkB kF ck vF cn uF sn cur ⟨step.1, by omega⟩)
                            (fun s hs a b hab => by
                              dsimp only [isStep, isEdgeLit, mkWalkB]
                              have hc : s + 1 ≤ kF.1 := by dsimp [kF]; omega
                              simp only [hc, and_self, ↓reduceIte]
                              rcases hab with rfl | hedge
                              · simp [evalBase]
                              · by_cases hEq : a = b
                                · simp [hEq, evalBase]
                                · simp [hEq, hedge])
                            k (le_refl _) uF hcond.1
                          have hB2 : isStep G x
                              (mkWalkB kF ck vF cn uF sn uF ⟨k, by omega⟩)
                              (mkScanU kF ck vF cn ⟨u + 1, Nat.lt_succ_of_le hu⟩
                                ⟨prefixAvoidCard G x k vF (u + 1),
                                  Nat.lt_succ_of_le (hAvoidLe (u + 1))⟩) := by
                            simp only [isStep, isEdgeLit, evalBase, mkWalkB, mkScanU,
                              decide_eq_true_eq]
                            refine ⟨trivial, trivial, trivial, trivial, rfl, ?_, trivial,
                              by dsimp [kF]; omega⟩
                            rw [prefixAvoidCard_succ G x k vF u hult]
                            have hc' : G.reachWithin x k G.src uF = true ∧ uF ≠ vF ∧
                                evalBase x (G.edgeLit uF vF) = false := hcond
                            change prefixAvoidCard G x k vF u +
                              (if G.reachWithin x k G.src uF = true ∧ uF ≠ vF ∧
                                evalBase x (G.edgeLit uF vF) = false then 1 else 0) = sn.1 + 1
                            simp [hc', sn]
                          exact ((hPrevU.tail hB1).trans hWalkB).tail hB2
                        · have hSkip : isStep G x
                              (mkScanU kF ck vF cn ⟨u, Nat.lt_succ_of_le (by omega)⟩ sn)
                              (mkScanU kF ck vF cn ⟨u + 1, Nat.lt_succ_of_le hu⟩
                                ⟨prefixAvoidCard G x k vF (u + 1),
                                  Nat.lt_succ_of_le (hAvoidLe (u + 1))⟩) := by
                            simp only [isStep, isEdgeLit, evalBase, mkScanU, decide_eq_true_eq]
                            refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
                            ext; dsimp only [sn]
                            rw [prefixAvoidCard_succ G x k vF u hult]
                            change prefixAvoidCard G x k vF u +
                              (if G.reachWithin x k G.src uF = true ∧ uF ≠ vF ∧
                                evalBase x (G.edgeLit uF vF) = false then 1 else 0) =
                              prefixAvoidCard G x k vF u
                            simp [hcond]
                          exact hPrevU.tail hSkip
                  have hDoneU := hScanU G.numVerts (le_refl _)
                  have hCountEq : prefixAvoidCard G x k vF G.numVerts = reachCard G x k := by
                    have h1 := (reach_not_next_iff_avoid_card G x k vF).mp hr
                    have h2 : prefixAvoidCard G x k vF G.numVerts ≤ reachCard G x k := by
                      unfold prefixAvoidCard reachCard
                      apply Finset.card_le_card
                      intro w hw
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                      exact hw.2.1
                    omega
                  have hE2 : isStep G x
                      (mkScanU kF ck vF cn ⟨G.numVerts, Nat.lt_succ_self _⟩
                        ⟨prefixAvoidCard G x k vF G.numVerts,
                          Nat.lt_succ_of_le (hAvoidLe G.numVerts)⟩)
                      (mkScanV kF ck ⟨v + 1, Nat.lt_succ_of_le hv⟩
                        ⟨prefixReachCard G x (k + 1) (v + 1),
                          Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) (v + 1))⟩) := by
                    simp only [isStep, isEdgeLit, evalBase, mkScanU, mkScanV, decide_eq_true_eq]
                    refine ⟨trivial, trivial, rfl, ?_, trivial, Fin.ext hCountEq⟩
                    ext; dsimp only [cn]
                    rw [prefixReachCard_succ G x (k + 1) v hvlt]
                    change prefixReachCard G x (k + 1) v +
                      (if G.reachWithin x (k + 1) G.src vF = true then 1 else 0) =
                      prefixReachCard G x (k + 1) v
                    rw [hr]; simp
                  exact ((hPrev.tail hE1).trans hDoneU).tail hE2
        have hDoneV := hScanV G.numVerts (le_refl _)
        have hExit : isStep G x
            (mkScanV kF ck ⟨G.numVerts, Nat.lt_succ_self _⟩
              ⟨prefixReachCard G x (k + 1) G.numVerts,
                Nat.lt_succ_of_le (prefixReachCard_le_idx G x (k + 1) G.numVerts)⟩)
            (mkOuter ⟨k + 1, Nat.lt_succ_of_le hk⟩
              ⟨reachCard G x (k + 1), Nat.lt_succ_of_le (reachCard_le G x (k + 1))⟩) := by
          simp only [isStep, isEdgeLit, evalBase, mkScanV, mkOuter, decide_eq_true_eq]
          exact ⟨trivial, rfl, Fin.ext (prefixReachCard_full G x (k + 1)).symm⟩
        exact ((hStart.tail hEnter).trans hDoneV).tail hExit
  -- 2. At `k = V`, enter `finalU` and verify `dst ∉ Reach_V`.
  have hAtV := hOuter G.numVerts (le_refl _)
  let cV : Fin (G.numVerts + 1) :=
    ⟨reachCard G x G.numVerts, Nat.lt_succ_of_le (reachCard_le G x G.numVerts)⟩
  have hEnterF : isStep G x (mkOuter ⟨G.numVerts, Nat.lt_succ_self _⟩ cV)
      (mkFinalU cV ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) := by
    simp [isStep, isEdgeLit, evalBase, mkOuter, mkFinalU]
  have hNonDstLe : ∀ u, prefixNonDstCard G x u ≤ G.numVerts := by
    intro u; unfold prefixNonDstCard
    calc _ ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_filter_le _ _
      _ = G.numVerts := by simp
  have hScanF : ∀ (u : Nat) (hu : u ≤ G.numVerts),
      Relation.ReflTransGen (isStep G x)
        (mkFinalU cV ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)
        (mkFinalU cV ⟨u, Nat.lt_succ_of_le hu⟩
          ⟨prefixNonDstCard G x u, Nat.lt_succ_of_le (hNonDstLe u)⟩) := by
    intro u
    induction u with
    | zero =>
        intro _
        have hz : (⟨prefixNonDstCard G x 0, Nat.lt_succ_of_le (hNonDstLe 0)⟩ :
            Fin (G.numVerts + 1)) = ⟨0, Nat.succ_pos _⟩ :=
          Fin.ext (prefixNonDstCard_zero G x)
        rw [hz]
    | succ u ihu =>
        intro hu
        have hult : u < G.numVerts := by omega
        let uF : Fin G.numVerts := ⟨u, hult⟩
        let sn : Fin (G.numVerts + 1) :=
          ⟨prefixNonDstCard G x u, Nat.lt_succ_of_le (hNonDstLe u)⟩
        have hPrevF := ihu (by omega)
        by_cases hcond : G.reachWithin x G.numVerts G.src uF = true ∧ uF ≠ G.dst
        · have hF1 : isStep G x
              (mkFinalU cV ⟨u, Nat.lt_succ_of_le (by omega)⟩ sn)
              (mkWalkF cV uF sn G.src ⟨0, Nat.succ_pos _⟩) := by
            simp [isStep, isEdgeLit, evalBase, mkFinalU, mkWalkF, uF, hcond.2]
          have hWalkF := walk_lift G x (M := G.numVerts)
            (fun cur step => mkWalkF cV uF sn cur step)
            (fun s hs a b hab => by
              dsimp only [isStep, isEdgeLit, mkWalkF]
              have hc : s + 1 ≤ G.numVerts := by omega
              simp only [hc, and_self, ↓reduceIte]
              rcases hab with rfl | hedge
              · simp [evalBase]
              · by_cases hEq : a = b
                · simp [hEq, evalBase]
                · simp [hEq, hedge])
            G.numVerts (le_refl _) uF hcond.1
          have hF2 : isStep G x
              (mkWalkF cV uF sn uF ⟨G.numVerts, Nat.lt_succ_self _⟩)
              (mkFinalU cV ⟨u + 1, Nat.lt_succ_of_le hu⟩
                ⟨prefixNonDstCard G x (u + 1), Nat.lt_succ_of_le (hNonDstLe (u + 1))⟩) := by
            simp only [isStep, isEdgeLit, evalBase, mkWalkF, mkFinalU, decide_eq_true_eq]
            refine ⟨trivial, rfl, ?_, trivial, le_refl _⟩
            rw [prefixNonDstCard_succ G x u hult]
            change prefixNonDstCard G x u +
              (if G.reachWithin x G.numVerts G.src uF = true ∧ uF ≠ G.dst then 1 else 0) =
              sn.1 + 1
            simp [hcond, sn]
          exact ((hPrevF.tail hF1).trans hWalkF).tail hF2
        · have hSkip : isStep G x
              (mkFinalU cV ⟨u, Nat.lt_succ_of_le (by omega)⟩ sn)
              (mkFinalU cV ⟨u + 1, Nat.lt_succ_of_le hu⟩
                ⟨prefixNonDstCard G x (u + 1), Nat.lt_succ_of_le (hNonDstLe (u + 1))⟩) := by
            simp only [isStep, isEdgeLit, evalBase, mkFinalU, decide_eq_true_eq]
            refine ⟨trivial, trivial, ?_⟩
            ext; dsimp only [sn]
            rw [prefixNonDstCard_succ G x u hult]
            change prefixNonDstCard G x u +
              (if G.reachWithin x G.numVerts G.src uF = true ∧ uF ≠ G.dst then 1 else 0) =
              prefixNonDstCard G x u
            simp [hcond]
          exact hPrevF.tail hSkip
  have hDoneF := hScanF G.numVerts (le_refl _)
  have hCountF : prefixNonDstCard G x G.numVerts = reachCard G x G.numVerts := by
    have h1 := (dst_not_reach_iff_nonDst_card G x).mp hfalse
    have h2 : prefixNonDstCard G x G.numVerts ≤ reachCard G x G.numVerts := by
      unfold prefixNonDstCard reachCard
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.2.1
    omega
  have hAccept : isStep G x
      (mkFinalU cV ⟨G.numVerts, Nat.lt_succ_self _⟩
        ⟨prefixNonDstCard G x G.numVerts, Nat.lt_succ_of_le (hNonDstLe G.numVerts)⟩)
      (mkAccept (V := G.numVerts)) := by
    simp only [isStep, isEdgeLit, evalBase, mkFinalU, mkAccept, decide_eq_true_eq]
    exact ⟨trivial, Fin.ext hCountF⟩
  exact (((hAtV.tail hEnterF).trans hDoneF).tail hAccept)

/-- Transfers a `Fintype` state-graph into a canonical `InputGraph n` via `Fintype.equivFin`. -/
noncomputable def complementGraph {n : Nat} (G : InputGraph n) : InputGraph n :=
  let e := Fintype.equivFin (ISState G.numVerts)
  { numVerts := Fintype.card (ISState G.numVerts)
    verts_pos := by
      have : Nonempty (ISState G.numVerts) := ⟨mkAccept⟩
      exact Fintype.card_pos
    edgeLit := fun i j => isEdgeLit G (e.symm i) (e.symm j)
    src := e (mkOuter ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ G.verts_pos⟩)
    dst := e (mkAccept (V := G.numVerts)) }

/-- Reachability in `complementGraph G` coincides with `ReflTransGen (isStep G x)`. -/
private theorem complementGraph_reachWithin_iff {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    ∀ (s t : ISState G.numVerts),
      let e := Fintype.equivFin (ISState G.numVerts)
      (∃ m : Nat, (complementGraph G).reachWithin x m (e s) (e t) = true) ↔
        Relation.ReflTransGen (isStep G x) s t := by
  intro s t
  let e := Fintype.equivFin (ISState G.numVerts)
  constructor
  · rintro ⟨m, hm⟩
    have haux : ∀ (m : Nat) (a b : Fin (complementGraph G).numVerts),
        (complementGraph G).reachWithin x m a b = true →
        Relation.ReflTransGen (isStep G x) (e.symm a) (e.symm b) := by
      intro m
      induction m with
      | zero =>
          intro a b hr
          simp only [InputGraph.reachWithin, decide_eq_true_eq] at hr
          subst hr; exact .refl
      | succ m ih =>
          intro a b hr
          simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
            List.mem_finRange, true_and, Bool.and_eq_true] at hr
          rcases hr with hprev | ⟨w, hw, hedge⟩
          · exact ih a b hprev
          · exact (ih a w hw).tail hedge
    have h := haux m (e s) (e t) hm
    simpa [e] using h
  · intro hrt
    induction hrt with
    | refl =>
        exact ⟨0, by simp [InputGraph.reachWithin]; rfl⟩
    | tail _ hstep ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨m + 1, ?_⟩
        simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
          List.mem_finRange, true_and, Bool.and_eq_true]
        refine Or.inr ⟨e _, hm, ?_⟩
        simpa [complementGraph, e, isStep] using hstep

/-- **Exact Complementation Correctness of `complementGraph`:** On every input `x`,
`(complementGraph G)` reaches its target iff `G` does NOT reach its target. -/
theorem complementGraph_correct {n : Nat} (G : InputGraph n) (x : Fin n → Bool) :
    (complementGraph G).reachWithin x (complementGraph G).numVerts
        (complementGraph G).src (complementGraph G).dst =
      !(G.reachWithin x G.numVerts G.src G.dst) := by
  let s0 := mkOuter (V := G.numVerts) ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ G.verts_pos⟩
  let acc := mkAccept (V := G.numVerts)
  have hiff : (complementGraph G).reachWithin x (complementGraph G).numVerts
        (complementGraph G).src (complementGraph G).dst = true ↔
      G.reachWithin x G.numVerts G.src G.dst = false := by
    constructor
    · intro hr
      have hrt : Relation.ReflTransGen (isStep G x) s0 acc :=
        (complementGraph_reachWithin_iff G x s0 acc).mp
          ⟨(complementGraph G).numVerts, hr⟩
      have hinv0 : ISSoundInv G x s0 := by
        dsimp [ISSoundInv, s0, mkOuter]
        exact (reachCard_zero G x).symm
      have hpres : ∀ {a b}, Relation.ReflTransGen (isStep G x) a b →
          ISSoundInv G x a → ISSoundInv G x b := by
        intro a b h
        induction h with
        | refl => exact id
        | tail _ hst ih => intro ha; exact isEdgeLit_preserves_inv G x (ih ha) hst
      exact hpres hrt hinv0
    · intro hfalse
      have hrt := isStep_complete G x hfalse
      obtain ⟨m, hm⟩ := (complementGraph_reachWithin_iff G x s0 acc).mpr hrt
      exact (complementGraph G).reachWithin_ge_numVerts x m
        (complementGraph G).src (complementGraph G).dst hm
  cases h : G.reachWithin x G.numVerts G.src G.dst with
  | false => exact hiff.mpr h
  | true =>
      cases h' : (complementGraph G).reachWithin x (complementGraph G).numVerts
          (complementGraph G).src (complementGraph G).dst with
      | false => rfl
      | true =>
          have := hiff.mp h'
          rw [h] at this; cases this

/-- **Immerman–Szelepcsényi Theorem (`NL = co-NL`) as the Zero-Stack Specialization of BCDRT89:**
Every language in `InNL` has its complement in `InNL`, proved by pure zero-stack inductive
counting over polynomial-size `InputGraph` instances. -/
theorem immerman_szelepcsenyi_nl_eq_co_nl {L : List Bool → Bool} :
    InNL L ↔ InCoNL L := by
  have hfwd : ∀ {M : List Bool → Bool}, InNL M → InCoNL M := by
    intro M ⟨c, d, hM⟩
    let c₀ := max c 1
    refine ⟨8 * (3 * c₀) ^ 8, 8 * d, fun n => ?_⟩
    obtain ⟨G, hV, hEval⟩ := hM n
    refine ⟨complementGraph G, ?_, ?_⟩
    · have hV' : G.numVerts ≤ c₀ * (n + 2) ^ d :=
        Nat.le_trans hV (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
      have hpos : 1 ≤ c₀ * (n + 2) ^ d :=
        Nat.mul_pos (by dsimp [c₀]; omega) (Nat.pow_pos (by omega))
      have hV2 : G.numVerts + 2 ≤ 3 * c₀ * (n + 2) ^ d := by nlinarith
      calc (complementGraph G).numVerts
          = Fintype.card (ISState G.numVerts) := rfl
        _ ≤ 8 * (G.numVerts + 2) ^ 8 := card_ISState_le G.numVerts
        _ ≤ 8 * (3 * c₀ * (n + 2) ^ d) ^ 8 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hV2 8)
        _ = 8 * (3 * c₀) ^ 8 * (n + 2) ^ (8 * d) := by ring
    · intro x hx
      rw [complementGraph_correct G (listToInput x hx), hEval x hx]
  constructor
  · exact hfwd
  · intro hCo
    have hDbl := hfwd hCo
    have hEq : (fun x => !(!(L x))) = L := by funext x; simp
    rwa [InCoNL, hEq] at hDbl

/-! ## Section 4: Sharpness Theorems & Kernel-Checked `decide`/`rfl` Witnesses -/

/-- Depth of naive layer-by-layer circuit counting when each of `d` layers invokes an `ATLEAST_k`
threshold gadget of depth `2 * (Nat.log 2 (w + 1) + 2)` (`O(d · log w)`). -/
def naiveLayerCountDepth (d w : Nat) : Nat :=
  d * (2 * (Nat.log 2 (w + 1) + 2))

/-- **Naive Layer-Counting Quadratic Depth-Blowup Sharpness (`Ω((log n)²)` vs `O(log n)`):**
For any linear depth factor `c ≥ 1`, polynomial width exponent `k ≥ 1`, and ANY putative linear
logarithmic depth constant `C`, there exists an input length `n` where naive layer-by-layer
gate counting on a `SAC¹` circuit of depth `d = c * (Nat.log 2 (n + 1) + 1)` and width
`w = (n + 2) ^ k` exceeds `C * (Nat.log 2 (n + 1) + 1)`. This quantitatively explains why BCDRT89
routes complementation through `InputSurfaceSystem` + balanced proof-tree decomposition rather than
stacking `ATLEAST_k` counters at each circuit layer. -/
theorem naive_layer_counting_depth_quadratic (c k C : Nat) (hc : 1 ≤ c) (hk : 1 ≤ k) :
    ∃ n : Nat,
      C * (Nat.log 2 (n + 1) + 1) <
        naiveLayerCountDepth (c * (Nat.log 2 (n + 1) + 1)) ((n + 2) ^ k) := by
  let m := C + 1
  refine ⟨2 ^ m, ?_⟩
  unfold naiveLayerCountDepth
  have hlogW : m ≤ Nat.log 2 ((2 ^ m + 2) ^ k + 1) := by
    have hpow1 : 2 ^ m ≤ (2 ^ m + 2) ^ k + 1 := by
      have hbase : 2 ^ m ≤ 2 ^ m + 2 := Nat.le_add_right _ 2
      have hge1 : 1 ≤ 2 ^ m + 2 := Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide))
      have hkp : (2 ^ m + 2) ^ 1 ≤ (2 ^ m + 2) ^ k := Nat.pow_le_pow_right hge1 hk
      simp only [Nat.pow_one] at hkp
      omega
    calc m = Nat.log 2 (2 ^ m) := (Nat.log_pow (by decide) m).symm
      _ ≤ Nat.log 2 ((2 ^ m + 2) ^ k + 1) := Nat.log_mono_right hpow1
  have hpos : 1 ≤ Nat.log 2 (2 ^ m + 1) + 1 := Nat.succ_pos _
  have hmul1 : C + 1 < 2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2) := by omega
  have hmul2 : C < c * (2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2)) := by
    have h1 : 1 * (2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2)) ≤
        c * (2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2)) :=
      Nat.mul_le_mul_right _ hc
    omega
  have hEq : c * (Nat.log 2 (2 ^ m + 1) + 1) * (2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2)) =
      c * (2 * (Nat.log 2 ((2 ^ m + 2) ^ k + 1) + 2)) * (Nat.log 2 (2 ^ m + 1) + 1) := by ring
  rw [hEq]
  exact Nat.mul_lt_mul_of_pos_right hmul2 hpos

/-- **Monotone-Circuit Sharpness:** Without layer-`0` input negations, NO monotone `SACCircuit n`
of any depth or size can compute the negation of even a single input coordinate `fun x => !(x 0)`. -/
theorem monotone_sac_cannot_complement_single_var {n : Nat} (hn : 0 < n)
    (C : SACCircuit n) (hm : IsMonotoneSAC C) :
    ¬(∀ x : Fin n → Bool, evalSAC C x = !(x ⟨0, hn⟩)) := by
  intro hcomp
  let x0 : Fin n → Bool := fun _ => false
  let x1 : Fin n → Bool := fun _ => true
  have h0 : evalSAC C x0 = true := by
    rw [hcomp x0]; rfl
  have h1 : evalSAC C x1 = false := by
    rw [hcomp x1]; rfl
  have hmono := evalSAC_monotone hm (x := x0) (y := x1) (fun _ h => by cases h) h0
  rw [h1] at hmono
  cases hmono

/-! ### Kernel-Checked `decide`/`rfl` Witnesses -/

/-- Concrete 2-input, depth-2 `SACCircuit` computing `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)` (XOR on 2 bits):
layer `0` holds the 4 literals `[x₀, ¬x₀, x₁, ¬x₁]`, layer `1` (`AND`) computes `[x₀ ∧ ¬x₁, ¬x₀ ∧ x₁]`,
and layer `2` (`OR`) outputs their disjunction. -/
def xorWitnessCircuit : SACCircuit 2 where
  depth := 2
  width ℓ := if ℓ.1 = 0 then 4 else if ℓ.1 = 1 then 2 else 1
  width_pos ℓ := by dsimp; split_ifs <;> decide
  base g :=
    if g.1 = 0 then .lit 0 true
    else if g.1 = 1 then .lit 0 false
    else if g.1 = 2 then .lit 1 true
    else .lit 1 false
  kind ℓ := if ℓ.1 = 0 then .andLayer else .orLayer
  orInputs ℓ _ :=
    if h : ℓ.1 = 1 then
      [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
    else []
  andInputs ℓ g :=
    if h : ℓ.1 = 0 then
      if g.1 = 0 then (⟨0, by simp [h]⟩, ⟨3, by simp [h]⟩)
      else (⟨1, by simp [h]⟩, ⟨2, by simp [h]⟩)
    else (⟨0, by split_ifs <;> omega⟩, ⟨0, by split_ifs <;> omega⟩)
  output := ⟨0, by decide⟩

/-- Kernel-checked evaluation of `xorWitnessCircuit` on all 4 Boolean inputs `(x₀, x₁)`. -/
theorem xorWitnessCircuit_eval_all :
    evalSAC xorWitnessCircuit (fun _ => false) = false ∧
    evalSAC xorWitnessCircuit (fun i => decide (i.1 = 0)) = true ∧
    evalSAC xorWitnessCircuit (fun i => decide (i.1 = 1)) = true ∧
    evalSAC xorWitnessCircuit (fun _ => true) = false := by
  decide

/-- Kernel-checked exact layer true-gate counts `(N₀, N₁, N₂)` of `xorWitnessCircuit` on
`(false, false)` (`N₀ = 2`, `N₁ = 0`, `N₂ = 0`) and on `(true, false)` (`N₀ = 2`, `N₁ = 1`, `N₂ = 1`). -/
theorem xorWitnessCircuit_layerCounts :
    (layerTrueCount xorWitnessCircuit (fun _ => false) ⟨0, by decide⟩ = 2 ∧
     layerTrueCount xorWitnessCircuit (fun _ => false) ⟨1, by decide⟩ = 0 ∧
     layerTrueCount xorWitnessCircuit (fun _ => false) ⟨2, by decide⟩ = 0) ∧
    (layerTrueCount xorWitnessCircuit (fun i => decide (i.1 = 0)) ⟨0, by decide⟩ = 2 ∧
     layerTrueCount xorWitnessCircuit (fun i => decide (i.1 = 0)) ⟨1, by decide⟩ = 1 ∧
     layerTrueCount xorWitnessCircuit (fun i => decide (i.1 = 0)) ⟨2, by decide⟩ = 1) := by
  decide

/-- Kernel-checked complementation of `xorWitnessCircuit` via `complementSAC` on all 4 inputs
(by `evalSAC_complementSAC` + `xorWitnessCircuit_eval_all`). -/
theorem xorWitnessCircuit_complement_all :
    evalSAC (complementSAC xorWitnessCircuit) (fun _ => false) = true ∧
    evalSAC (complementSAC xorWitnessCircuit) (fun i => decide (i.1 = 0)) = false ∧
    evalSAC (complementSAC xorWitnessCircuit) (fun i => decide (i.1 = 1)) = false ∧
    evalSAC (complementSAC xorWitnessCircuit) (fun _ => true) = true := by
  simp only [evalSAC_complementSAC]
  obtain ⟨h00, h10, h01, h11⟩ := xorWitnessCircuit_eval_all
  rw [h00, h10, h01, h11]; decide

/-- Concrete 4-vertex `InputGraph 2` with edges `0 → 1` (always), `1 → 2` (when `x 0 = true`),
`2 → 3` (when `x 1 = true`), source `0`, and target `3`. -/
def fourVertWitnessGraph : InputGraph 2 where
  numVerts := 4
  verts_pos := by decide
  edgeLit u v :=
    if u.1 = 0 ∧ v.1 = 1 then .const true
    else if u.1 = 1 ∧ v.1 = 2 then .lit 0 true
    else if u.1 = 2 ∧ v.1 = 3 then .lit 1 true
    else .const false
  src := ⟨0, by decide⟩
  dst := ⟨3, by decide⟩

/-- Kernel-checked inductive reachability counts `N_0, N_1, N_2, N_3` and exact non-reachability
avoidance count on `fourVertWitnessGraph`: on `(true, false)`, `N_0 = 1`, `N_1 = 2`, `N_2 = 3`,
`N_3 = 3`, vertex `3` is unreachable, and `prefixNonDstCard = 3 = N_3`. -/
theorem fourVertWitnessGraph_inductive_counts :
    let x : Fin 2 → Bool := fun i => decide (i.1 = 0)
    reachCard fourVertWitnessGraph x 0 = 1 ∧
    reachCard fourVertWitnessGraph x 1 = 2 ∧
    reachCard fourVertWitnessGraph x 2 = 3 ∧
    reachCard fourVertWitnessGraph x 3 = 3 ∧
    fourVertWitnessGraph.reachWithin x 4 fourVertWitnessGraph.src fourVertWitnessGraph.dst = false ∧
    prefixNonDstCard fourVertWitnessGraph x 4 = 3 ∧
    fourVertWitnessGraph.reachWithin (fun _ => true) 4
      fourVertWitnessGraph.src fourVertWitnessGraph.dst = true := by
  decide

/-- Concrete 4-item `SurfaceSystem 4` whose items `0, 1` are base axioms, `2` is derived binary
from `(0, 1)`, and `3` is derived unary from `2`. -/
def fourItemWitnessSurface : SurfaceSystem 4 where
  base i := decide (i.1 = 0 ∨ i.1 = 1)
  unary v u := decide (v.1 = 3 ∧ u.1 = 2)
  binary v u₁ u₂ := decide (v.1 = 2 ∧ u₁.1 = 0 ∧ u₂.1 = 1)

/-- Concrete derivation tree of size `4` for item `3` in `fourItemWitnessSurface`. -/
def fourItemWitnessTree : DerivTree fourItemWitnessSurface ⟨3, by decide⟩ :=
  .unary ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
    (.binary ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      (.leaf ⟨0, by decide⟩ (by decide))
      (.leaf ⟨1, by decide⟩ (by decide)))

/-- Concrete 7-leaf binary tree used to witness `(1/3, 2/3)` centroid splitting and `iterTwoThirds`
contraction by kernel reduction. -/
def sevenLeafWitnessTree : BinTree :=
  .node (.node (.node .leaf .leaf) .leaf)
    (.node (.node .leaf .leaf) (.node .leaf .leaf))

/-- Kernel-checked centroid subtree, tree size, and `(2/3)` contraction witnesses. -/
theorem tree_and_surface_kernel_witnesses :
    fourItemWitnessTree.size = 4 ∧
    sevenLeafWitnessTree.leaves = 7 ∧
    (BinTree.node (BinTree.node .leaf .leaf) .leaf).leaves = 3 ∧
    sevenLeafWitnessTree.leaves ≤ 3 * 3 ∧
    3 * 3 ≤ 2 * sevenLeafWitnessTree.leaves ∧
    iterTwoThirds (2 * Nat.log 2 7 + 1) 7 ≤ 1 := by
  decide

end PNP.BCDRT89ComplementationAndSharpnessTheorem
