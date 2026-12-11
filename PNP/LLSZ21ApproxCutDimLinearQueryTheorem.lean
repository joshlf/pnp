/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21NearMinCutPhaseTransitionCore
import PNP.LLSZ21DirectUnionAndSeparationCore
import PNP.ConicalJuntaAndNonnegRankCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# LLSZ '21 Module 3: `ℓ₁`-Approximate Cut Dimension, Homogeneous Farkas Lower Bound, & `K₄^{⊕k}`

This module formalizes Sections 2.3, 4, and 7 of Troy Lee, Tongyang Li, Miklos Santha, and Shengyu
Zhang, *On the Cut Dimension of a Graph*, 36th Computational Complexity Conference (CCC 2021),
LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35 (`https://doi.org/10.4230/LIPIcs.CCC.2021.15`;
arXiv:2011.05085, `https://doi.org/10.48550/arXiv.2011.05085`):

1. **Clocked `Type 0` Linear-Query, Cut-Query, `ARGMINCUT_n`, & Symmetric SFM Models (`Section 1`):**
   - Defines `ClockedLinQueryTree`, `ClockedCutQueryTree`, and `SymSubmodEvalTree` at universe `0`,
     with adaptive query traces (`traceQueries`), indistinguishability (`eval_eq_of_traceQueries_agree`),
     compilation of cut queries and symmetric submodular function minimization (`IsSymSubmod`,
     `cutWeight_isSymSubmod`) into linear queries, and the `d + 1` reduction from `ARGMINCUT_n`
     to `MINCUT_n`.
2. **One-Sided Row-by-Row `ℓ₁`-Approximate Rank & Cut Dimension (`Section 2`, `Definitions 11–12`):**
   - Defines `IsOneSidedCutApprox` and `approxCutDim` directly via `Nat.find` on subspace `finrank`.
3. **Linear-Query Lower Bound via Homogeneous Farkas (`Section 3`, `Theorem 13`, `Lemma 14`, `Corollary 15`):**
   - Proves `Theorem 13` (`approxCutDim G ≤ d` for any `d`-query linear decision tree computing
     `minCutWeight`) directly via `ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` in
     homogenized `(y, t)` coordinates (guarding the `t = 0` unbounded-primal case cleanly).
   - Proves `Lemma 14` (`cutDim G ≤ approxCutDim G`) and `Corollary 15` (`cutDim G ≤ d`).
4. **Strict Diagonal Dominance, Perturbed Block Full Rank, & `K₄^{⊕k}` (`Section 4`):**
   (`Fact 38`, `Claim 39`, `Lemma 40`, `Theorem 3`):
   - Proves `Fact 38` (strict diagonal dominance), `Lemma 40` (full column rank `2k` of
     `B + A₁ - A₂` under the partner property and row-sum bound `∑(A₁ + A₂/2) ≤ 1`), an explicit
     `k = 1` negative control showing necessity of the partner property, explicit `4×4` block
     elimination witnesses for `K₄` (`det = 2`), `Claim 39` (`approxCutDim K₄ = 6`), and
     **`Theorem 3`**: for `G_k = K₄^{⊕k}` on `n = 3k + 1` vertices (`k ≥ 1`), `minCutWeight = 3`,
     `cutDim = 4k`, `approxCutDim = 6k = 2n - 2 > 2n - 3`, and every adaptive linear-query,
     cut-query, or symmetric SFM evaluation algorithm requires at least `2n - 2` queries.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21ApproxCutDimLinearQueryTheorem

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21NearMinCutPhaseTransitionCore
open PNP.LLSZ21DirectUnionAndSeparationCore
open PNP.ConicalJuntaAndNonnegRankCore

/-! ## Section 1: Clocked `Type 0` Linear-Query, Cut-Query, `ARGMINCUT_n`, & Symmetric SFM Models -/

/-- Inner product of two edge-slot vectors `q, w : EdgeSlot n → F`. -/
def slotDot {n : ℕ} {F : Type} [AddCommMonoid F] [Mul F] (q w : EdgeSlot n → F) : F :=
  ∑ e : EdgeSlot n, q e * w e

/-- `slotDot` is additive in the left argument. -/
theorem slotDot_add_left {n : ℕ} {F : Type} [Semiring F] (q₁ q₂ w : EdgeSlot n → F) :
    slotDot (q₁ + q₂) w = slotDot q₁ w + slotDot q₂ w := by
  simp only [slotDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `slotDot` pulls out scalar multiplication on the left. -/
theorem slotDot_smul_left {n : ℕ} {F : Type} [CommSemiring F] (c : F) (q w : EdgeSlot n → F) :
    slotDot (c • q) w = c * slotDot q w := by
  simp only [slotDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `slotDot` pulls out scalar multiplication on the right. -/
theorem slotDot_smul_right {n : ℕ} {F : Type} [CommSemiring F] (c : F) (q w : EdgeSlot n → F) :
    slotDot q (c • w) = c * slotDot q w := by
  simp only [slotDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- `slotDot` negates on the left. -/
theorem slotDot_neg_left {n : ℕ} {F : Type} [Ring F] (q w : EdgeSlot n → F) :
    slotDot (-q) w = -slotDot q w := by
  simp only [slotDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- `slotDot` vanishes when the left argument is `0`. -/
@[simp] theorem slotDot_zero_left {n : ℕ} {F : Type} [Semiring F] (w : EdgeSlot n → F) :
    slotDot (0 : EdgeSlot n → F) w = 0 := by
  simp [slotDot]

/-- Exact linear-query representation of cut weight: `cutWeight G X = slotDot (cutSlotVec X) G.w`. -/
theorem cutWeight_eq_slotDot_cutSlotVec {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (X : Finset (Fin n)) :
    cutWeight G X = slotDot (cutSlotVec (F := F) X) G.w := by
  unfold cutWeight slotDot cutSlotVec
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : edgeCrosses X e <;> simp [h]

/-- Clocked `Type 0` adaptive linear-query decision tree of depth `d` on edge-weight vectors
`w : EdgeSlot n → F`, producing an output of type `α : Type`. -/
inductive ClockedLinQueryTree (n : ℕ) (F α : Type) : ℕ → Type where
  | leaf (out : α) : ClockedLinQueryTree n F α 0
  | branch {d : ℕ} (q : EdgeSlot n → F) (next : F → ClockedLinQueryTree n F α d) :
      ClockedLinQueryTree n F α (d + 1)

/-- Evaluate a `ClockedLinQueryTree` on an edge-weight vector `w : EdgeSlot n → F`. -/
def ClockedLinQueryTree.eval {n : ℕ} {F α : Type} [AddCommMonoid F] [Mul F] :
    {d : ℕ} → ClockedLinQueryTree n F α d → (EdgeSlot n → F) → α
  | 0, .leaf out, _ => out
  | _ + 1, .branch q next, w => (next (slotDot q w)).eval w

/-- List of linear queries executed by a `ClockedLinQueryTree` along input `w`. -/
def ClockedLinQueryTree.traceQueries {n : ℕ} {F α : Type} [AddCommMonoid F] [Mul F] :
    {d : ℕ} → ClockedLinQueryTree n F α d → (EdgeSlot n → F) → List (EdgeSlot n → F)
  | 0, .leaf _, _ => []
  | _ + 1, .branch q next, w => q :: (next (slotDot q w)).traceQueries w

/-- The query trace of a depth-`d` `ClockedLinQueryTree` has exact length `d`. -/
theorem ClockedLinQueryTree.traceQueries_length {n : ℕ} {F α : Type} [AddCommMonoid F] [Mul F]
    {d : ℕ} (T : ClockedLinQueryTree n F α d) (w : EdgeSlot n → F) :
    (T.traceQueries w).length = d := by
  induction T with
  | leaf _ => rfl
  | branch q next ih => simp [traceQueries, ih]

/-- **Adaptive Indistinguishability:** if two weight vectors `w, w'` agree on every linear query
asked along `T`'s execution on `w`, then `T` returns the identical output on `w'` and `w`. -/
theorem ClockedLinQueryTree.eval_eq_of_traceQueries_agree {n : ℕ} {F α : Type} [AddCommMonoid F]
    [Mul F] {d : ℕ} (T : ClockedLinQueryTree n F α d) {w w' : EdgeSlot n → F}
    (hagree : ∀ q ∈ T.traceQueries w, slotDot q w' = slotDot q w) :
    T.eval w' = T.eval w := by
  induction T with
  | leaf _ => rfl
  | branch q next ih =>
      have hq : slotDot q w' = slotDot q w := hagree q List.mem_cons_self
      simp only [eval, hq]
      exact ih (slotDot q w) (fun q' hq' => hagree q' (List.mem_cons_of_mem q hq'))

/-- A `ClockedLinQueryTree` computes `MINCUT_n` over `F` iff `T.eval G.w = minCutWeight G hn` for
every weighted graph `G : WeightedGraph n F`. -/
def SolvesMinCutValue (n : ℕ) (hn : 2 ≤ n) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : ClockedLinQueryTree n F F d) : Prop :=
  ∀ G : WeightedGraph n F, T.eval G.w = minCutWeight G hn

/-- A `ClockedLinQueryTree` computes `ARGMINCUT_n` over `F` iff `T.eval G.w` is a minimum cut shore
of every weighted graph `G : WeightedGraph n F`. -/
def SolvesArgMinCut (n : ℕ) (hn : 2 ≤ n) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : ClockedLinQueryTree n F (Finset (Fin n)) d) : Prop :=
  ∀ G : WeightedGraph n F, IsMinCut G hn (T.eval G.w)

/-- Compile any depth-`d` `ARGMINCUT_n` linear-query tree into a depth-`(d + 1)` `MINCUT_n` tree
by appending one cut query `cutSlotVec S` at each leaf `S`. -/
def argMinCutToMinCutTree {n : ℕ} {F : Type} [Field F] :
    {d : ℕ} → ClockedLinQueryTree n F (Finset (Fin n)) d → ClockedLinQueryTree n F F (d + 1)
  | 0, .leaf S => .branch (cutSlotVec (F := F) S) (fun val => .leaf val)
  | _ + 1, .branch q next => .branch q (fun val => argMinCutToMinCutTree (next val))

/-- Evaluation of `argMinCutToMinCutTree` equals the cut weight of the returned shore. -/
theorem argMinCutToMinCutTree_eval {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : ClockedLinQueryTree n F (Finset (Fin n)) d)
    (G : WeightedGraph n F) :
    (argMinCutToMinCutTree T).eval G.w = cutWeight G (T.eval G.w) := by
  induction T with
  | leaf S =>
      simp only [argMinCutToMinCutTree, ClockedLinQueryTree.eval, cutWeight_eq_slotDot_cutSlotVec]
  | branch q next ih =>
      exact ih (slotDot q G.w)

/-- **`ARGMINCUT_n` to `MINCUT_n` (`d + 1`) Reduction:** every `d`-query `ARGMINCUT_n` tree yields
a `(d + 1)`-query `MINCUT_n` tree. -/
theorem solvesMinCutValue_of_solvesArgMinCut {n : ℕ} (hn : 2 ≤ n) {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    {T : ClockedLinQueryTree n F (Finset (Fin n)) d} (hT : SolvesArgMinCut n hn F T) :
    SolvesMinCutValue n hn F (argMinCutToMinCutTree T) := by
  intro G
  rw [argMinCutToMinCutTree_eval, (hT G).2]

/-- Clocked `Type 0` adaptive cut-query decision tree of depth `d` on `n`-vertex weighted graphs. -/
inductive ClockedCutQueryTree (n : ℕ) (F α : Type) : ℕ → Type where
  | leaf (out : α) : ClockedCutQueryTree n F α 0
  | branch {d : ℕ} (S : Finset (Fin n)) (next : F → ClockedCutQueryTree n F α d) :
      ClockedCutQueryTree n F α (d + 1)

/-- Evaluate a `ClockedCutQueryTree` on a weighted graph `G : WeightedGraph n F`. -/
def ClockedCutQueryTree.eval {n : ℕ} {F α : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    {d : ℕ} → ClockedCutQueryTree n F α d → WeightedGraph n F → α
  | 0, .leaf out, _ => out
  | _ + 1, .branch S next, G => (next (cutWeight G S)).eval G

/-- Depth-preserving compilation of a `ClockedCutQueryTree` into a `ClockedLinQueryTree`. -/
def ClockedCutQueryTree.toLinQueryTree {n : ℕ} {F α : Type} [Field F] :
    {d : ℕ} → ClockedCutQueryTree n F α d → ClockedLinQueryTree n F α d
  | 0, .leaf out => .leaf out
  | _ + 1, .branch S next => .branch (cutSlotVec (F := F) S) (fun v => (next v).toLinQueryTree)

/-- `ClockedCutQueryTree.toLinQueryTree` preserves output on every weighted graph `G`. -/
theorem ClockedCutQueryTree.toLinQueryTree_eval {n : ℕ} {F α : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : ClockedCutQueryTree n F α d) (G : WeightedGraph n F) :
    T.toLinQueryTree.eval G.w = T.eval G := by
  induction T with
  | leaf _ => rfl
  | branch S next ih =>
      simp only [toLinQueryTree, ClockedLinQueryTree.eval, eval, ← cutWeight_eq_slotDot_cutSlotVec]
      exact ih (cutWeight G S)

/-- A set function `f : Finset (Fin n) → F` is symmetric submodular (normalized with `f ∅ = 0`)
iff `f ∅ = 0`, `f(V \ S) = f(S)`, and `f(A ∩ B) + f(A ∪ B) ≤ f(A) + f(B)` for all `A, B`. -/
def IsSymSubmod {n : ℕ} {F : Type} [AddCommMonoid F] [LE F] (f : Finset (Fin n) → F) : Prop :=
  f ∅ = 0 ∧
    (∀ S : Finset (Fin n), f (Finset.univ \ S) = f S) ∧
    (∀ A B : Finset (Fin n), f (A ∩ B) + f (A ∪ B) ≤ f A + f B)

/-- Every weighted graph cut function `cutWeight G` is symmetric submodular. -/
theorem cutWeight_isSymSubmod {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) :
    IsSymSubmod (cutWeight G) := by
  refine ⟨by simp [cutWeight, edgeCrosses], fun S => cutWeight_sdiff_univ G S, fun A B => ?_⟩
  unfold cutWeight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hnn := G.w_nonneg e
  by_cases h1A : e.val.1 ∈ A <;> by_cases h1B : e.val.1 ∈ B <;>
    by_cases h2A : e.val.2 ∈ A <;> by_cases h2B : e.val.2 ∈ B <;>
    simp [edgeCrosses, h1A, h1B, h2A, h2B] <;> linarith

/-- Clocked `Type 0` adaptive evaluation-query tree for symmetric submodular function minimization
(`SFM`) on ground set `Fin n`. -/
inductive SymSubmodEvalTree (n : ℕ) (F α : Type) : ℕ → Type where
  | leaf (out : α) : SymSubmodEvalTree n F α 0
  | branch {d : ℕ} (S : Finset (Fin n)) (next : F → SymSubmodEvalTree n F α d) :
      SymSubmodEvalTree n F α (d + 1)

/-- Evaluate a `SymSubmodEvalTree` on any set function `f : Finset (Fin n) → F`. -/
def SymSubmodEvalTree.eval {n : ℕ} {F α : Type} :
    {d : ℕ} → SymSubmodEvalTree n F α d → (Finset (Fin n) → F) → α
  | 0, .leaf out, _ => out
  | _ + 1, .branch S next, f => (next (f S)).eval f

/-- Depth-preserving compilation of a `SymSubmodEvalTree` into a `ClockedCutQueryTree`. -/
def SymSubmodEvalTree.toCutQueryTree {n : ℕ} {F α : Type} :
    {d : ℕ} → SymSubmodEvalTree n F α d → ClockedCutQueryTree n F α d
  | 0, .leaf out => .leaf out
  | _ + 1, .branch S next => .branch S (fun v => (next v).toCutQueryTree)

/-- `SymSubmodEvalTree.toCutQueryTree` preserves evaluation on `cutWeight G`. -/
theorem SymSubmodEvalTree.toCutQueryTree_eval {n : ℕ} {F α : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : SymSubmodEvalTree n F α d) (G : WeightedGraph n F) :
    T.toCutQueryTree.eval G = T.eval (cutWeight G) := by
  induction T with
  | leaf _ => rfl
  | branch S next ih => exact ih (cutWeight G S)

/-- A `SymSubmodEvalTree` solves symmetric SFM on `Fin n` (`n ≥ 2`) iff for every symmetric
submodular `f`, `T.eval f` equals the minimum of `f` over all nontrivial subsets `∅ ⊂ S ⊂ V`. -/
def SolvesSymSFM (n : ℕ) (hn : 2 ≤ n) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : SymSubmodEvalTree n F F d) : Prop :=
  ∀ f : Finset (Fin n) → F, IsSymSubmod f →
    T.eval f = ((nontrivialCuts n).image f).min' ((nontrivialCuts_nonempty hn).image f)

/-- Every depth-`d` symmetric SFM evaluation tree compiles to a depth-`d` `MINCUT_n` linear-query tree. -/
theorem solvesMinCutValue_of_solvesSymSFM {n : ℕ} (hn : 2 ≤ n) {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ} {T : SymSubmodEvalTree n F F d}
    (hT : SolvesSymSFM n hn F T) :
    SolvesMinCutValue n hn F T.toCutQueryTree.toLinQueryTree := by
  intro G
  rw [ClockedCutQueryTree.toLinQueryTree_eval, SymSubmodEvalTree.toCutQueryTree_eval]
  unfold minCutWeight
  exact hT (cutWeight G) (cutWeight_isSymSubmod G)

/-! ## Section 2: One-Sided `ℓ₁`-Approximate Rank & Cut Dimension (`Definitions 11–12`) -/

/-- Weighted `ℓ₁` distance `∑_e |w(e) * (u(e) - v(e))|` between edge-slot vectors `u, v`. -/
def weightedL1Dist {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (w u v : EdgeSlot n → F) : F :=
  ∑ e : EdgeSlot n, |w e * (u e - v e)|

/-- **One-Sided Row-by-Row `ℓ₁`-Approximation of the Cut Matrix (`Definitions 11–12`):**
a family of row vectors `Mtilde : Finset (Fin n) → EdgeSlot n → F` is a valid one-sided
`ℓ₁`-approximation to the cut matrix of `G` iff for every nontrivial shore `X`:
1. `∀ e, Mtilde X e ≤ cutSlotVec X e` (entrywise one-sidedness `M̃ ≤ M`);
2. `weightedL1Dist G.w (cutSlotVec X) (Mtilde X) ≤ cutWeight G X - minCutWeight G hn`. -/
def IsOneSidedCutApprox {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) (Mtilde : Finset (Fin n) → EdgeSlot n → F) : Prop :=
  ∀ X : Finset (Fin n), IsNontrivialCut n X →
    (∀ e : EdgeSlot n, Mtilde X e ≤ cutSlotVec (F := F) X e) ∧
    weightedL1Dist G.w (cutSlotVec (F := F) X) (Mtilde X) ≤ cutWeight G X - minCutWeight G hn

/-- Row span of a cut-matrix approximation `Mtilde` over all nontrivial shores `X`. -/
def approxCutSpan {n : ℕ} {F : Type} [Field F] (Mtilde : Finset (Fin n) → EdgeSlot n → F) :
    Submodule F (EdgeSlot n → F) :=
  Submodule.span F (Mtilde '' (nontrivialCuts n : Set (Finset (Fin n))))

/-- The exact support-projected cut matrix `cutEdgeVec G` is always a valid one-sided
`ℓ₁`-approximation of `G` with rank at most `(supportEdges G).card`. -/
theorem cutEdgeVec_isOneSidedCutApprox {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    IsOneSidedCutApprox G hn (cutEdgeVec G) ∧
      Module.finrank F (approxCutSpan (cutEdgeVec G)) ≤ (supportEdges G).card := by
  constructor
  · intro X hX
    constructor
    · intro e
      unfold cutEdgeVec cutSlotVec
      by_cases hcr : edgeCrosses X e
      · by_cases hw : 0 < G.w e <;> simp [hcr, hw]
      · simp [hcr]
    · have hzero : weightedL1Dist G.w (cutSlotVec (F := F) X) (cutEdgeVec G X) = 0 := by
        unfold weightedL1Dist
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hw : 0 < G.w e
        · have heq : cutEdgeVec G X e = cutSlotVec (F := F) X e := by
            unfold cutEdgeVec cutSlotVec; simp [hw]
          simp [heq]
        · have hw0 : G.w e = 0 := le_antisymm (not_lt.mp hw) (G.w_nonneg e)
          simp [hw0]
      rw [hzero, sub_nonneg]
      exact minCutWeight_le G hn hX
  · let supSpan : Submodule F (EdgeSlot n → F) :=
      Submodule.span F ((supportEdges G).image
        (fun e => Pi.single (M := fun _ : EdgeSlot n => F) e (1 : F)) : Set (EdgeSlot n → F))
    have hle : approxCutSpan (cutEdgeVec G) ≤ supSpan := by
      rw [approxCutSpan, Submodule.span_le]
      rintro v ⟨X, _, rfl⟩
      have hdecomp : cutEdgeVec G X =
          ∑ e ∈ supportEdges G,
            (cutEdgeVec G X e) • Pi.single (M := fun _ : EdgeSlot n => F) e (1 : F) := by
        funext e₀
        rw [Finset.sum_apply]
        by_cases he₀ : e₀ ∈ supportEdges G
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact False.elim (h he₀)
        · rw [Finset.sum_eq_zero]
          · simp [cutEdgeVec, (mem_supportEdges G e₀).not.mp he₀]
          · intro e he; simp [Pi.single_eq_of_ne (fun h : e₀ = e => he₀ (h ▸ he))]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun e he =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    calc Module.finrank F (approxCutSpan (cutEdgeVec G))
        ≤ Module.finrank F supSpan := Submodule.finrank_mono hle
      _ ≤ ((supportEdges G).image
            (fun e => Pi.single (M := fun _ : EdgeSlot n => F) e (1 : F))).card := by
          simpa using finrank_span_le_card (R := F)
            ((supportEdges G).image
              (fun e => Pi.single (M := fun _ : EdgeSlot n => F) e (1 : F)) :
              Set (EdgeSlot n → F))
      _ ≤ (supportEdges G).card := Finset.card_image_le

/-- Existence of a finite rank achieving `IsOneSidedCutApprox`. -/
theorem exists_approxCutDim_rank {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    ∃ r : ℕ, ∃ Mtilde : Finset (Fin n) → EdgeSlot n → F,
      IsOneSidedCutApprox G hn Mtilde ∧ Module.finrank F (approxCutSpan Mtilde) ≤ r :=
  ⟨(supportEdges G).card, cutEdgeVec G, cutEdgeVec_isOneSidedCutApprox G hn⟩

/-- **One-Sided `ℓ₁`-Approximate Cut Dimension (`Definition 12`):**
`approxCutDim G hn` (`cdim₁(G)`) is the minimum rank of a one-sided `ℓ₁`-approximation to the
cut matrix of `G`. -/
noncomputable def approxCutDim {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) : ℕ := by
  classical
  exact Nat.find (exists_approxCutDim_rank G hn)

/-- Upper bound: any valid one-sided `ℓ₁`-approximation `Mtilde` certifies
`approxCutDim G hn ≤ finrank (approxCutSpan Mtilde)`. -/
theorem approxCutDim_le {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {Mtilde : Finset (Fin n) → EdgeSlot n → F} (hM : IsOneSidedCutApprox G hn Mtilde) :
    approxCutDim G hn ≤ Module.finrank F (approxCutSpan Mtilde) := by
  classical
  exact Nat.find_min' (exists_approxCutDim_rank G hn) ⟨Mtilde, hM, le_rfl⟩

/-- Attainment: there exists a valid one-sided `ℓ₁`-approximation `Mtilde` of rank at most
`approxCutDim G hn`. -/
theorem exists_approxCutDim_witness {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    ∃ Mtilde : Finset (Fin n) → EdgeSlot n → F,
      IsOneSidedCutApprox G hn Mtilde ∧ Module.finrank F (approxCutSpan Mtilde) ≤ approxCutDim G hn := by
  classical
  exact Nat.find_spec (exists_approxCutDim_rank G hn)

/-- Support upper bound: `approxCutDim G hn ≤ (supportEdges G).card`. -/
theorem approxCutDim_le_supportEdges_card {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    approxCutDim G hn ≤ (supportEdges G).card :=
  (approxCutDim_le G hn (cutEdgeVec_isOneSidedCutApprox G hn).1).trans
    (cutEdgeVec_isOneSidedCutApprox G hn).2

/-! ## Section 3: Homogeneous Farkas Linear-Query Lower Bound (`Theorem 13`, `Lemma 14`, `Corollary 15`) -/

/-- Support-projection linear map `v ↦ (fun e => if 0 < G.w e then v e else 0)`. -/
def supportProj {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : (EdgeSlot n → F) →ₗ[F] (EdgeSlot n → F) where
  toFun v e := if 0 < G.w e then v e else 0
  map_add' u v := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext e; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- **Lemma 14 (`lemma14_cutDim_le_approxCutDim`):** For every weighted graph `G` (`n ≥ 2`),
`cutDim G hn ≤ approxCutDim G hn`. -/
theorem lemma14_cutDim_le_approxCutDim {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    cutDim G hn ≤ approxCutDim G hn := by
  obtain ⟨Mtilde, hM, hrank⟩ := exists_approxCutDim_witness G hn
  have hmc_eq : ∀ X : Finset (Fin n), IsMinCut G hn X →
      supportProj G (Mtilde X) = cutEdgeVec G X := by
    intro X hX
    obtain ⟨hle, hdist⟩ := hM X hX.1
    rw [hX.2, sub_self] at hdist
    have hsum0 : weightedL1Dist G.w (cutSlotVec (F := F) X) (Mtilde X) = 0 :=
      le_antisymm hdist (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => abs_nonneg _)).mp hsum0
    funext e
    dsimp only [supportProj, LinearMap.coe_mk, AddHom.coe_mk, cutEdgeVec]
    by_cases hw : 0 < G.w e
    · simp only [hw, ↓reduceIte, true_and]
      have ht := abs_eq_zero.mp (hterm0 e (Finset.mem_univ e))
      have hdiff : cutSlotVec (F := F) X e - Mtilde X e = 0 :=
        (mul_eq_zero.mp ht).resolve_left (ne_of_gt hw)
      have heq : Mtilde X e = cutSlotVec (F := F) X e := by linarith
      rw [heq]; unfold cutSlotVec; rfl
    · simp [hw]
  have hsub : minCutSpan G hn ≤ (approxCutSpan Mtilde).map (supportProj G) := by
    rw [minCutSpan, Submodule.span_le]
    intro v hv
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
    have hXmc := (Finset.mem_filter.mp hX).2
    refine ⟨Mtilde X, Submodule.subset_span ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXmc.1⟩, rfl⟩,
      hmc_eq X hXmc⟩
  calc cutDim G hn
      ≤ Module.finrank F ((approxCutSpan Mtilde).map (supportProj G)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank F (approxCutSpan Mtilde) := Submodule.finrank_map_le _ _
    _ ≤ approxCutDim G hn := hrank

/-- **Homogeneous Farkas Row-Approximation Step (`farkas_row_approx_of_trace`):**
given any `d`-query linear decision tree `T` solving `MINCUT_n` on `WeightedGraph n F`, any graph
`G`, and any nontrivial shore `X`, there exists `sTilde` in the span of `T.traceQueries G.w` such
that `sTilde ≤ cutSlotVec X` entrywise and
`weightedL1Dist G.w (cutSlotVec X) sTilde ≤ cutWeight G X - minCutWeight G hn`. -/
theorem farkas_row_approx_of_trace {n d : ℕ} (hn : 2 ≤ n) {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {T : ClockedLinQueryTree n F F d} (hT : SolvesMinCutValue n hn F T)
    (G : WeightedGraph n F) {X : Finset (Fin n)} (hX : IsNontrivialCut n X) :
    ∃ sTilde : EdgeSlot n → F,
      sTilde ∈ Submodule.span F ((T.traceQueries G.w).toFinset : Set (EdgeSlot n → F)) ∧
      (∀ e : EdgeSlot n, sTilde e ≤ cutSlotVec (F := F) X e) ∧
      weightedL1Dist G.w (cutSlotVec (F := F) X) sTilde ≤ cutWeight G X - minCutWeight G hn := by
  classical
  let m : ℕ := Fintype.card (EdgeSlot n)
  let eqv : EdgeSlot n ≃ Fin m := Fintype.equivFin (EdgeSlot n)
  let Q : List (EdgeSlot n → F) := T.traceQueries G.w
  let cStar : F := minCutWeight G hn
  let s : EdgeSlot n → F := cutSlotVec (F := F) X
  -- Homogeneous cone generators `W : List (Fin (m + 1) → F)` on `ψ = (y, t)`:
  let negCoord : Fin m → (Fin (m + 1) → F) := fun j =>
    Fin.snoc (fun i => if i = j then (-1 : F) else 0) 0
  let negLast : Fin (m + 1) → F := Fin.snoc (fun _ => (0 : F)) (-1 : F)
  let posQ : (EdgeSlot n → F) → (Fin (m + 1) → F) := fun q =>
    Fin.snoc (fun j => q (eqv.symm j)) (-slotDot q G.w)
  let negQ : (EdgeSlot n → F) → (Fin (m + 1) → F) := fun q =>
    Fin.snoc (fun j => -q (eqv.symm j)) (slotDot q G.w)
  let W : List (Fin (m + 1) → F) :=
    (List.finRange m).map negCoord ++ [negLast] ++ Q.map posQ ++ Q.map negQ
  let b : Fin (m + 1) → F := Fin.snoc (fun j => -s (eqv.symm j)) cStar
  -- Helper: `vecDot` on `Fin.snoc u a` splits as `(∑ j : Fin m, u j * ψ j.castSucc) + a * ψ (Fin.last m)`.
  have hdot_snoc : ∀ (u : Fin m → F) (a : F) (ψ : Fin (m + 1) → F),
      vecDot (Fin.snoc u a) ψ = (∑ j : Fin m, u j * ψ j.castSucc) + a * ψ (Fin.last m) := by
    intro u a ψ
    unfold vecDot
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  -- Helper: reindexing `slotDot` through `eqv`.
  have hslot_eqv : ∀ (u v : EdgeSlot n → F),
      (∑ j : Fin m, u (eqv.symm j) * v (eqv.symm j)) = slotDot u v := by
    intro u v
    unfold slotDot
    exact Equiv.sum_comp eqv.symm (fun e => u e * v e)
  -- Step 1: No separating `ψ : Fin (m + 1) → F` exists (`∀ w ∈ W, vecDot w ψ ≤ 0` and `0 < vecDot b ψ`).
  have hno_sep : ¬ ∃ ψ : Fin (m + 1) → F, (∀ w ∈ W, vecDot w ψ ≤ 0) ∧ 0 < vecDot b ψ := by
    rintro ⟨ψ, hW, hpos⟩
    let y : EdgeSlot n → F := fun e => ψ (eqv e).castSucc
    let t : F := ψ (Fin.last m)
    have hy_nn : ∀ e : EdgeSlot n, 0 ≤ y e := by
      intro e
      have hmem : negCoord (eqv e) ∈ W := by
        simp only [W, List.mem_append, List.mem_map]
        left; left; left; exact ⟨eqv e, List.mem_finRange _, rfl⟩
      have hle := hW _ hmem
      dsimp only [negCoord] at hle
      rw [hdot_snoc] at hle
      have hsum : (∑ j : Fin m, (if j = eqv e then (-1 : F) else 0) * ψ j.castSucc) = -y e := by
        rw [Finset.sum_eq_single (eqv e)]
        · simp [y]
        · intro j _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum, zero_mul, add_zero] at hle
      linarith
    have ht_nn : 0 ≤ t := by
      have hmem : negLast ∈ W := by simp [W]
      have hle := hW _ hmem
      dsimp only [negLast] at hle
      rw [hdot_snoc] at hle
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_one_mul] at hle
      linarith
    have hq_eq : ∀ q ∈ Q, slotDot q y = t * slotDot q G.w := by
      intro q hq
      have hmemP : posQ q ∈ W := by
        simp only [W, List.mem_append, List.mem_map]; left; right; exact ⟨q, hq, rfl⟩
      have hmemN : negQ q ∈ W := by
        simp only [W, List.mem_append, List.mem_map]; right; exact ⟨q, hq, rfl⟩
      have hleP := hW _ hmemP
      have hleN := hW _ hmemN
      dsimp only [posQ, negQ] at hleP hleN
      rw [hdot_snoc] at hleP hleN
      have hsumP : (∑ j : Fin m, q (eqv.symm j) * ψ j.castSucc) = slotDot q y := by
        have : ∀ j : Fin m, ψ j.castSucc = y (eqv.symm j) := fun j => by simp [y]
        simp_rw [this]; exact hslot_eqv q y
      have hsumN : (∑ j : Fin m, -q (eqv.symm j) * ψ j.castSucc) = -slotDot q y := by
        have : ∀ j : Fin m, -q (eqv.symm j) * ψ j.castSucc = -(q (eqv.symm j) * ψ j.castSucc) :=
          fun j => by ring
        simp_rw [this, Finset.sum_neg_distrib, hsumP]
      rw [hsumP] at hleP
      rw [hsumN] at hleN
      have h1 : slotDot q y ≤ t * slotDot q G.w := by dsimp only [t] at *; linarith
      have h2 : t * slotDot q G.w ≤ slotDot q y := by dsimp only [t] at *; linarith
      linarith
    have hstrict : slotDot s y < t * cStar := by
      dsimp only [b] at hpos
      rw [hdot_snoc] at hpos
      have hsumS : (∑ j : Fin m, -s (eqv.symm j) * ψ j.castSucc) = -slotDot s y := by
        have : ∀ j : Fin m, -s (eqv.symm j) * ψ j.castSucc = -(s (eqv.symm j) * y (eqv.symm j)) :=
          fun j => by simp [y]
        simp_rw [this, Finset.sum_neg_distrib, hslot_eqv]
      rw [hsumS] at hpos
      dsimp only [t] at *; linarith
    -- Guard `t = 0` (eliminates unbounded primal rays) vs `0 < t` (rescale to a contradicting graph `G'`).
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul] at hstrict
      have hnn : 0 ≤ slotDot s y := by
        unfold slotDot
        refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (hy_nn e)
        dsimp only [s, cutSlotVec]; split_ifs <;> norm_num
      linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      let G' : WeightedGraph n F :=
        { w := t⁻¹ • y
          w_nonneg := fun e => mul_nonneg (inv_nonneg.mpr ht_nn) (hy_nn e) }
      have hagree : ∀ q ∈ T.traceQueries G.w, slotDot q G'.w = slotDot q G.w := by
        intro q hq
        dsimp only [G']
        rw [slotDot_smul_right, hq_eq q hq, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
      have heval_eq : T.eval G'.w = cStar :=
        (ClockedLinQueryTree.eval_eq_of_traceQueries_agree T hagree).trans (hT G)
      have hmc' : minCutWeight G' hn = cStar := (hT G').symm.trans heval_eq
      have hcut' : cutWeight G' X < cStar := by
        rw [cutWeight_eq_slotDot_cutSlotVec]
        change slotDot s (t⁻¹ • y) < cStar
        rw [slotDot_smul_right]
        have hmul := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr ht_pos)
        rwa [← mul_assoc, inv_mul_cancel₀ ht0, one_mul] at hmul
      have hle' := minCutWeight_le G' hn hX
      linarith
  -- Step 2: Apply `farkas_cone_dichotomy W b` to get `InCone F W b`.
  have hb_cone : InCone F W b := (farkas_cone_dichotomy W b).mpr hno_sep
  -- Step 3: Unpack `InCone F W b` by structural induction into `(u, r, z)`.
  have hunpack : ∀ v : Fin (m + 1) → F, InCone F W v →
      ∃ (u r : EdgeSlot n → F) (z : F),
        u ∈ Submodule.span F (Q.toFinset : Set (EdgeSlot n → F)) ∧
        (∀ e : EdgeSlot n, 0 ≤ r e) ∧ 0 ≤ z ∧
        (∀ j : Fin m, v j.castSucc = u (eqv.symm j) - r (eqv.symm j)) ∧
        v (Fin.last m) = -slotDot u G.w - z := by
    intro v hv
    induction hv with
    | zero =>
        exact ⟨0, 0, 0, Submodule.zero_mem _, fun _ => le_rfl, le_rfl,
          fun _ => by simp, by simp⟩
    | add _ _ ihx ihy =>
        obtain ⟨ux, rx, zx, hux, hrx, hzx, hx1, hx2⟩ := ihx
        obtain ⟨uy, ry, zy, huy, hry, hzy, hy1, hy2⟩ := ihy
        refine ⟨ux + uy, rx + ry, zx + zy, Submodule.add_mem _ hux huy,
          fun e => add_nonneg (hrx e) (hry e), add_nonneg hzx hzy, ?_, ?_⟩
        · intro j; simp only [Pi.add_apply, hx1 j, hy1 j]; ring
        · simp only [Pi.add_apply, hx2, hy2, slotDot_add_left]; ring
    | @smul_mem c w hc hw =>
        simp only [W, List.mem_append, List.mem_map, List.mem_singleton] at hw
        rcases hw with ((⟨j₀, _, rfl⟩ | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · refine ⟨0, Pi.single (M := fun _ : EdgeSlot n => F) (eqv.symm j₀) c, 0,
            Submodule.zero_mem _, fun e => by
              by_cases he : e = eqv.symm j₀ <;> simp [he, hc],
            le_rfl, ?_, ?_⟩
          · intro j
            dsimp only [negCoord]
            simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Pi.zero_apply, zero_sub]
            by_cases hj : j = j₀
            · subst hj; simp
            · simp [hj]
          · simp [negCoord]
        · refine ⟨0, 0, c, Submodule.zero_mem _, fun _ => le_rfl, hc, ?_, ?_⟩
          · intro j; simp [negLast]
          · simp [negLast]
        · refine ⟨c • q, 0, 0,
            Submodule.smul_mem _ c (Submodule.subset_span (List.mem_toFinset.mpr hq)),
            fun _ => le_rfl, le_rfl, ?_, ?_⟩
          · intro j; simp [posQ]
          · simp [posQ, slotDot_smul_left]
        · refine ⟨(-c) • q, 0, 0,
            Submodule.smul_mem _ (-c) (Submodule.subset_span (List.mem_toFinset.mpr hq)),
            fun _ => le_rfl, le_rfl, ?_, ?_⟩
          · intro j; simp [negQ]
          · simp only [negQ, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, slotDot_smul_left]; ring
  obtain ⟨u, r, z, hu_span, hr_nn, hz_nn, hb1, hb2⟩ := hunpack b hb_cone
  refine ⟨-u, Submodule.neg_mem _ hu_span, ?_, ?_⟩
  · intro e
    have hj := hb1 (eqv e)
    dsimp only [b] at hj
    simp only [Fin.snoc_castSucc, Equiv.symm_apply_apply] at hj
    have hr := hr_nn e
    simp only [Pi.neg_apply]
    linarith
  · have hlast : cStar = slotDot (-u) G.w - z := by
      dsimp only [b] at hb2
      rw [Fin.snoc_last] at hb2
      rw [slotDot_neg_left]; exact hb2
    have hdist_eq : weightedL1Dist G.w s (-u) = cutWeight G X - slotDot (-u) G.w := by
      rw [cutWeight_eq_slotDot_cutSlotVec]
      unfold weightedL1Dist slotDot
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hj := hb1 (eqv e)
      dsimp only [b] at hj
      simp only [Fin.snoc_castSucc, Equiv.symm_apply_apply] at hj
      have hdiff_nn : 0 ≤ s e - (-u) e := by simp only [Pi.neg_apply]; linarith [hr_nn e]
      rw [abs_of_nonneg (mul_nonneg (G.w_nonneg e) hdiff_nn)]
      simp only [Pi.neg_apply, s]; ring
    rw [hdist_eq]; linarith

/-- **Theorem 13 (`theorem13_linQuery_ge_approxCutDim`):** Every deterministic adaptive linear-query
algorithm solving `MINCUT_n` on `WeightedGraph n F` in depth `d` satisfies
`approxCutDim G hn ≤ d` for every weighted graph `G : WeightedGraph n F`. -/
theorem theorem13_linQuery_ge_approxCutDim {n d : ℕ} (hn : 2 ≤ n) {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {T : ClockedLinQueryTree n F F d}
    (hT : SolvesMinCutValue n hn F T) (G : WeightedGraph n F) :
    approxCutDim G hn ≤ d := by
  classical
  let Q := T.traceQueries G.w
  let Qspan : Submodule F (EdgeSlot n → F) := Submodule.span F (Q.toFinset : Set (EdgeSlot n → F))
  have hex : ∀ X : Finset (Fin n),
      ∃ v : EdgeSlot n → F,
        IsNontrivialCut n X →
          v ∈ Qspan ∧ (∀ e : EdgeSlot n, v e ≤ cutSlotVec (F := F) X e) ∧
          weightedL1Dist G.w (cutSlotVec (F := F) X) v ≤ cutWeight G X - minCutWeight G hn := by
    intro X
    by_cases hX : IsNontrivialCut n X
    · obtain ⟨v, hv1, hv2, hv3⟩ := farkas_row_approx_of_trace hn hT G hX
      exact ⟨v, fun _ => ⟨hv1, hv2, hv3⟩⟩
    · exact ⟨0, fun h => absurd h hX⟩
  choose Mtilde hMtilde using hex
  have hvalid : IsOneSidedCutApprox G hn Mtilde := fun X hX =>
    ⟨(hMtilde X hX).2.1, (hMtilde X hX).2.2⟩
  have hsub : approxCutSpan Mtilde ≤ Qspan := by
    rw [approxCutSpan, Submodule.span_le]
    rintro v ⟨X, hX, rfl⟩
    exact (hMtilde X (Finset.mem_filter.mp hX).2).1
  calc approxCutDim G hn
      ≤ Module.finrank F (approxCutSpan Mtilde) := approxCutDim_le G hn hvalid
    _ ≤ Module.finrank F Qspan := Submodule.finrank_mono hsub
    _ ≤ Q.toFinset.card := by
        simpa using finrank_span_le_card (R := F) (Q.toFinset : Set (EdgeSlot n → F))
    _ ≤ Q.length := List.toFinset_card_le Q
    _ = d := ClockedLinQueryTree.traceQueries_length T G.w

/-- **Corollary 15 (`corollary15_linQuery_ge_cutDim`):** Every depth-`d` adaptive linear-query
algorithm solving `MINCUT_n` satisfies `cutDim G hn ≤ d` for every weighted graph `G`. -/
theorem corollary15_linQuery_ge_cutDim {n d : ℕ} (hn : 2 ≤ n) {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {T : ClockedLinQueryTree n F F d}
    (hT : SolvesMinCutValue n hn F T) (G : WeightedGraph n F) :
    cutDim G hn ≤ d :=
  (lemma14_cutDim_le_approxCutDim G hn).trans (theorem13_linQuery_ge_approxCutDim hn hT G)

/-! ## Section 4: `Fact 38`, `Lemma 40`, `Claim 39`, `K₄^{⊕k}`, & `Theorem 3` -/

/-- **Fact 38 (Strict Diagonal Dominance, `fact38_strict_diag_dom_row_lt_max`):**
if a row `a : Fin c → F` satisfies `∑ j, a j * u j = 0` with `u ≠ 0` and
`∑ j ∈ univ.erase i, |a j| < |a i|`, then `|u i| < max_j |u j|`. -/
theorem fact38_strict_diag_dom_row_lt_max {c : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hc : 0 < c) (a u : Fin c → F) (i : Fin c)
    (hzero : (∑ j : Fin c, a j * u j) = 0)
    (hdom : (∑ j ∈ Finset.univ.erase i, |a j|) < |a i|)
    (hne : ∃ j : Fin c, u j ≠ 0) :
    |u i| < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩) (fun j => |u j|) := by
  let M : F := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩) (fun j => |u j|)
  have hle_M : ∀ j : Fin c, |u j| ≤ M := fun j => Finset.le_sup' (fun k => |u k|) (Finset.mem_univ j)
  have hM_pos : 0 < M := by
    obtain ⟨j, hj⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hle_M j)
  by_contra hnot
  push Not at hnot
  have hui_pos : 0 < |u i| := lt_of_lt_of_le hM_pos hnot
  have hsplit : a i * u i = -(∑ j ∈ Finset.univ.erase i, a j * u j) := by
    have := Finset.add_sum_erase Finset.univ (fun j => a j * u j) (Finset.mem_univ i)
    linarith
  have hbound : |a i| * |u i| ≤ (∑ j ∈ Finset.univ.erase i, |a j|) * |u i| := by
    calc |a i| * |u i| = |a i * u i| := (abs_mul _ _).symm
      _ = |-(∑ j ∈ Finset.univ.erase i, a j * u j)| := by rw [hsplit]
      _ = |∑ j ∈ Finset.univ.erase i, a j * u j| := abs_neg _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |a j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |a j| * |u j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |a j| * |u i| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((hle_M j).trans hnot) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |a j|) * |u i| := (Finset.sum_mul _ _ _).symm
  have hstrict := mul_lt_mul_of_pos_right hdom hui_pos
  linarith

/-- Block matrix `B^{(k)} : Fin (3 * k) → Fin (2 * k) → F` of `Lemma 40`:
top `2k` rows equal `2 I_{2k}`, bottom `k` rows equal `-2 I_k ⊗ [1, 1]`. -/
def lemma40Block (k : ℕ) (F : Type) [Field F] (r : Fin (3 * k)) (j : Fin (2 * k)) : F :=
  if r.val < 2 * k then
    if r.val = j.val then 2 else 0
  else
    let p := r.val - 2 * k
    if j.val = 2 * p ∨ j.val = 2 * p + 1 then -2 else 0

/-- **Lemma 40 (`lemma40_perturbed_block_full_col_rank`):**
for `k ≥ 1`, let `A₁, A₂ : Fin (3 * k) → Fin (2 * k) → F` be entrywise nonnegative matrices
satisfying:
1. the **partner property**: `A₂ r (2p) = A₂ r (2p + 1)` for every row `r` and block `p : Fin k`;
2. the **row-sum bound**: `∑ j, (A₁ r j + 2⁻¹ * A₂ r j) ≤ 1` for every row `r`.
Then `B^{(k)} + A₁ - A₂` has trivial kernel (hence full column rank `2k`). -/
theorem lemma40_perturbed_block_full_col_rank {k : ℕ} (hk : 1 ≤ k) {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] (A₁ A₂ : Fin (3 * k) → Fin (2 * k) → F)
    (hA1_nn : ∀ r j, 0 ≤ A₁ r j) (hA2_nn : ∀ r j, 0 ≤ A₂ r j)
    (hpartner : ∀ (r : Fin (3 * k)) (p : Fin k),
      A₂ r ⟨2 * p.val, by omega⟩ = A₂ r ⟨2 * p.val + 1, by omega⟩)
    (hrow : ∀ r : Fin (3 * k), ∑ j : Fin (2 * k), (A₁ r j + (2 : F)⁻¹ * A₂ r j) ≤ 1)
    (u : Fin (2 * k) → F)
    (hker : ∀ r : Fin (3 * k), ∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * u j = 0) :
    u = 0 := by
  by_contra hu_ne
  have hex_nz : ∃ j : Fin (2 * k), u j ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  have hne_univ : (Finset.univ : Finset (Fin (2 * k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|) hne_univ
  let M : F := |u i₀|
  have hM_pos : 0 < M := by
    obtain ⟨j, hj⟩ := hex_nz
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₀_max j (Finset.mem_univ j))
  -- Normalize sign so `v i₀ = M > 0`, `∀ j, |v j| ≤ M`, and `v` still lies in the kernel.
  let v : Fin (2 * k) → F := if 0 ≤ u i₀ then u else fun j => -u j
  have hv_i0 : v i₀ = M := by
    dsimp only [v, M]
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    · exact (abs_of_neg (lt_of_not_ge h)).symm
  have hv_abs : ∀ j : Fin (2 * k), |v j| ≤ M := by
    intro j; dsimp only [v]
    split_ifs
    · exact hi₀_max j (Finset.mem_univ j)
    · rw [abs_neg]; exact hi₀_max j (Finset.mem_univ j)
  have hv_le : ∀ j : Fin (2 * k), v j ≤ M := fun j => (le_abs_self (v j)).trans (hv_abs j)
  have hv_ge : ∀ j : Fin (2 * k), -M ≤ v j := fun j => neg_le_of_abs_le (hv_abs j)
  have hv_ker : ∀ r : Fin (3 * k),
      ∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * v j = 0 := by
    intro r; dsimp only [v]
    split_ifs
    · exact hker r
    · have : (∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * -u j) =
          -(∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * u j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hker r, neg_zero]
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have hrow2 : ∀ r : Fin (3 * k),
      2 * (∑ j : Fin (2 * k), A₁ r j) + (∑ j : Fin (2 * k), A₂ r j) ≤ 2 := by
    intro r
    have hr := hrow r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hr
    have hmul := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : F) ≤ 2)
    have hsimp : 2 * ((∑ j : Fin (2 * k), A₁ r j) + (2 : F)⁻¹ * (∑ j : Fin (2 * k), A₂ r j)) =
        2 * (∑ j : Fin (2 * k), A₁ r j) + (∑ j : Fin (2 * k), A₂ r j) := by
      field_simp [h2ne]
    linarith
  -- Step 1: Analyze Type-I row `r₀ = i₀` (`< 2k`).
  let r₀ : Fin (3 * k) := ⟨i₀.val, by omega⟩
  have hr0_eq : 2 * M + (∑ j : Fin (2 * k), A₁ r₀ j * v j) = ∑ j : Fin (2 * k), A₂ r₀ j * v j := by
    have hk0 := hv_ker r₀
    have hsplit : (∑ j : Fin (2 * k), (lemma40Block k F r₀ j + A₁ r₀ j - A₂ r₀ j) * v j) =
        (∑ j : Fin (2 * k), lemma40Block k F r₀ j * v j) +
        (∑ j : Fin (2 * k), A₁ r₀ j * v j) - (∑ j : Fin (2 * k), A₂ r₀ j * v j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hB0 : (∑ j : Fin (2 * k), lemma40Block k F r₀ j * v j) = 2 * M := by
      rw [Finset.sum_eq_single i₀]
      · simp [lemma40Block, r₀, i₀.isLt, hv_i0]
      · intro j _ hne
        have hval : r₀.val ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [lemma40Block, r₀, i₀.isLt, hval]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    linarith
  have hA1_lb : -((∑ j : Fin (2 * k), A₁ r₀ j) * M) ≤ ∑ j : Fin (2 * k), A₁ r₀ j * v j := by
    calc -((∑ j : Fin (2 * k), A₁ r₀ j) * M)
        = ∑ j : Fin (2 * k), A₁ r₀ j * (-M) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ∑ j : Fin (2 * k), A₁ r₀ j * v j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_ge j) (hA1_nn r₀ j)
  have hA2_ub : (∑ j : Fin (2 * k), A₂ r₀ j * v j) ≤ (∑ j : Fin (2 * k), A₂ r₀ j) * M := by
    calc (∑ j : Fin (2 * k), A₂ r₀ j * v j)
        ≤ ∑ j : Fin (2 * k), A₂ r₀ j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_le j) (hA2_nn r₀ j)
      _ = (∑ j : Fin (2 * k), A₂ r₀ j) * M := (Finset.sum_mul _ _ _).symm
  have hsum_ge2 : 2 ≤ (∑ j : Fin (2 * k), A₁ r₀ j) + (∑ j : Fin (2 * k), A₂ r₀ j) := by
    have hmul_le : 2 * M ≤ ((∑ j : Fin (2 * k), A₁ r₀ j) + (∑ j : Fin (2 * k), A₂ r₀ j)) * M := by
      linarith
    nlinarith
  have hA1_sum_nn : 0 ≤ ∑ j : Fin (2 * k), A₁ r₀ j := Finset.sum_nonneg fun j _ => hA1_nn r₀ j
  have hA1_sum0 : (∑ j : Fin (2 * k), A₁ r₀ j) = 0 := by linarith [hrow2 r₀]
  have hA2_sum2 : (∑ j : Fin (2 * k), A₂ r₀ j) = 2 := by linarith [hrow2 r₀]
  have hA1_zero : ∀ j : Fin (2 * k), A₁ r₀ j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hA1_nn r₀ j')).mp hA1_sum0 j (Finset.mem_univ j)
  have hA2_tight : ∀ j : Fin (2 * k), 0 < A₂ r₀ j → v j = M := by
    have hdiff0 : (∑ j : Fin (2 * k), A₂ r₀ j * (M - v j)) = 0 := by
      have h1 : (∑ j : Fin (2 * k), A₁ r₀ j * v j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hA1_zero j, zero_mul]
      have h2 : (∑ j : Fin (2 * k), A₂ r₀ j * (M - v j)) =
          (∑ j : Fin (2 * k), A₂ r₀ j) * M - (∑ j : Fin (2 * k), A₂ r₀ j * v j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h2, hA2_sum2]; linarith
    intro j hj
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
      mul_nonneg (hA2_nn r₀ j') (sub_nonneg.mpr (hv_le j')))).mp hdiff0 j (Finset.mem_univ j)
    have hsub0 : M - v j = 0 := (mul_eq_zero.mp ht).resolve_left (ne_of_gt hj)
    linarith
  -- Pick `j₁` with `0 < A₂ r₀ j₁`, find its block `p`, and conclude `v (2p) = v (2p + 1) = M`.
  have hex_j1 : ∃ j₁ : Fin (2 * k), 0 < A₂ r₀ j₁ := by
    by_contra hall; push Not at hall
    have hle0 : (∑ j : Fin (2 * k), A₂ r₀ j) ≤ 0 := Finset.sum_nonpos fun j _ => hall j
    linarith
  obtain ⟨j₁, hj₁⟩ := hex_j1
  let p : Fin k := ⟨j₁.val / 2, by have := j₁.isLt; omega⟩
  let jE : Fin (2 * k) := ⟨2 * p.val, by omega⟩
  let jO : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
  have hpartner_p : A₂ r₀ jE = A₂ r₀ jO := hpartner r₀ p
  have hj1_case : j₁ = jE ∨ j₁ = jO := by
    simp only [jE, jO, p, Fin.ext_iff]; omega
  have hjE_pos : 0 < A₂ r₀ jE := by
    rcases hj1_case with h | h
    · rwa [← h]
    · rw [hpartner_p, ← h]; exact hj₁
  have hjO_pos : 0 < A₂ r₀ jO := by rwa [← hpartner_p]
  have hvE : v jE = M := hA2_tight jE hjE_pos
  have hvO : v jO = M := hA2_tight jO hjO_pos
  -- Step 2: Contradict Type-II row `r₁ = 2k + p`.
  let r₁ : Fin (3 * k) := ⟨2 * k + p.val, by omega⟩
  have hB1 : (∑ j : Fin (2 * k), lemma40Block k F r₁ j * v j) = -4 * M := by
    have hdisj : jE ≠ jO := by intro h; have := congrArg Fin.val h; dsimp [jE, jO] at this; omega
    have hsub : ({jE, jO} : Finset (Fin (2 * k))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hdisj]
      have h1 : lemma40Block k F r₁ jE = -2 := by
        unfold lemma40Block; dsimp only [r₁, jE]
        have hnot : ¬(2 * k + p.val < 2 * k) := by omega
        simp only [hnot, ↓reduceIte]
        have heq : 2 * p.val = 2 * (2 * k + p.val - 2 * k) := by omega
        simp [heq]
      have h2 : lemma40Block k F r₁ jO = -2 := by
        unfold lemma40Block; dsimp only [r₁, jO]
        have hnot : ¬(2 * k + p.val < 2 * k) := by omega
        simp only [hnot, ↓reduceIte]
        have heq : 2 * p.val + 1 = 2 * (2 * k + p.val - 2 * k) + 1 := by omega
        simp [heq]
      rw [h1, h2, hvE, hvO]; ring
    · intro j _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hneE : j.val ≠ 2 * p.val := fun h => hnot.1 (Fin.ext h)
      have hneO : j.val ≠ 2 * p.val + 1 := fun h => hnot.2 (Fin.ext h)
      unfold lemma40Block; dsimp only [r₁]
      have hnot_lt : ¬(2 * k + p.val < 2 * k) := by omega
      have hsub_eq : 2 * k + p.val - 2 * k = p.val := by omega
      simp [hnot_lt, hsub_eq, hneE, hneO]
  have hk1 := hv_ker r₁
  have hsplit1 : (∑ j : Fin (2 * k), (lemma40Block k F r₁ j + A₁ r₁ j - A₂ r₁ j) * v j) =
      (∑ j : Fin (2 * k), lemma40Block k F r₁ j * v j) +
      (∑ j : Fin (2 * k), A₁ r₁ j * v j) - (∑ j : Fin (2 * k), A₂ r₁ j * v j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hA1_ub1 : (∑ j : Fin (2 * k), A₁ r₁ j * v j) ≤ (∑ j : Fin (2 * k), A₁ r₁ j) * M := by
    calc (∑ j : Fin (2 * k), A₁ r₁ j * v j)
        ≤ ∑ j : Fin (2 * k), A₁ r₁ j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_le j) (hA1_nn r₁ j)
      _ = (∑ j : Fin (2 * k), A₁ r₁ j) * M := (Finset.sum_mul _ _ _).symm
  have hA2_lb1 : -((∑ j : Fin (2 * k), A₂ r₁ j) * M) ≤ ∑ j : Fin (2 * k), A₂ r₁ j * v j := by
    calc -((∑ j : Fin (2 * k), A₂ r₁ j) * M)
        = ∑ j : Fin (2 * k), A₂ r₁ j * (-M) := by rw [← Finset.sum_mul]; ring
      _ ≤ ∑ j : Fin (2 * k), A₂ r₁ j * v j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_ge j) (hA2_nn r₁ j)
  have hsum_le2 : (∑ j : Fin (2 * k), A₁ r₁ j) + (∑ j : Fin (2 * k), A₂ r₁ j) ≤ 2 := by
    have hnn1 : 0 ≤ ∑ j : Fin (2 * k), A₁ r₁ j := Finset.sum_nonneg fun j _ => hA1_nn r₁ j
    linarith [hrow2 r₁]
  have hcontra : 4 * M ≤ 2 * M := by
    have h1 : 4 * M ≤ ((∑ j : Fin (2 * k), A₁ r₁ j) + (∑ j : Fin (2 * k), A₂ r₁ j)) * M := by
      linarith
    have h2 : ((∑ j : Fin (2 * k), A₁ r₁ j) + (∑ j : Fin (2 * k), A₂ r₁ j)) * M ≤ 2 * M :=
      mul_le_mul_of_nonneg_right hsum_le2 (le_of_lt hM_pos)
    linarith
  linarith

/-- **Negative Control for `Lemma 40` (`lemma40_partner_property_necessary`):**
without the partner property `A₂ r (2p) = A₂ r (2p + 1)`, at `k = 1` there exist nonnegative
`A₁, A₂` satisfying `∑_j (A₁ r j + 2⁻¹ A₂ r j) ≤ 1` for every row `r` such that
`B^{(1)} + A₁ - A₂` has a nonzero kernel vector `u = ![1, -1]` (rank drops from `2` to `1`). -/
theorem lemma40_partner_property_necessary (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ (A₁ A₂ : Fin 3 → Fin 2 → F) (u : Fin 2 → F),
      (∀ r j, 0 ≤ A₁ r j ∧ 0 ≤ A₂ r j) ∧
      (∀ r, ∑ j : Fin 2, (A₁ r j + (2 : F)⁻¹ * A₂ r j) ≤ 1) ∧
      u ≠ 0 ∧
      (∀ r : Fin 3, ∑ j : Fin 2, (lemma40Block 1 F r j + A₁ r j - A₂ r j) * u j = 0) := by
  let A₁ : Fin 3 → Fin 2 → F := fun _ _ => 0
  let A₂ : Fin 3 → Fin 2 → F := fun r j => if r.val = j.val then 2 else 0
  let u : Fin 2 → F := ![1, -1]
  refine ⟨A₁, A₂, u, fun r j => ⟨le_rfl, by dsimp [A₂]; split_ifs <;> norm_num⟩, ?_, ?_, ?_⟩
  · intro r
    rw [Fin.sum_univ_two]
    fin_cases r <;> dsimp only [A₁, A₂] <;> norm_num
  · intro h0
    have := congrFun h0 0
    simp [u] at this
  · intro r
    fin_cases r <;> simp [lemma40Block, A₁, A₂, u, Fin.sum_univ_two]

/-- **Explicit `K₄` Block-Elimination Identity (`k4_mincut_block_elimination_identity`):**
for the `4` minimum cuts `∆({a}), ∆({b}), ∆({c}), ∆({a,b,c})` of `K₄` on edges ordered
`0:(a,b), 1:(a,c), 2:(a,v), 3:(b,c), 4:(b,v), 5:(c,v)`:
1. The leading `4×4` submatrix `X₀` has determinant `2` (explicit right-inverse `X₀⁻¹` with
   `X₀ * X₀⁻¹ = I₄`);
2. Any vector `v : Fin 6 → F` orthogonal to the `4` mincut rows satisfies
   `v 0 = v 5`, `v 1 = v 4`, `v 2 = -(v 4 + v 5)`, `v 3 = -(v 4 + v 5)`, and substituting into the
   negated weight-`4` cut rows `∆({a,b}), ∆({a,c}), ∆({b,c})` yields the exact `3×2` block
   `lemma40Block 1 F` applied to `(v 5, v 4)`. -/
theorem k4_mincut_block_elimination_identity (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    let X₀ : Fin 4 → Fin 4 → F :=
      ![![1, 1, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0]]
    let X₀_inv : Fin 4 → Fin 4 → F :=
      ![![(2 : F)⁻¹, (2 : F)⁻¹, -(2 : F)⁻¹, -(2 : F)⁻¹],
        ![(2 : F)⁻¹, -(2 : F)⁻¹, (2 : F)⁻¹, -(2 : F)⁻¹],
        ![0, 0, 0, 1],
        ![-(2 : F)⁻¹, (2 : F)⁻¹, (2 : F)⁻¹, (2 : F)⁻¹]]
    (∀ i j : Fin 4, (∑ t : Fin 4, X₀ i t * X₀_inv t j) = if i = j then 1 else 0) ∧
    (∀ v : Fin 6 → F,
      v 0 + v 1 + v 2 = 0 →
      v 0 + v 3 + v 4 = 0 →
      v 1 + v 3 + v 5 = 0 →
      v 2 + v 4 + v 5 = 0 →
      v 0 = v 5 ∧ v 1 = v 4 ∧ v 2 = -(v 4 + v 5) ∧ v 3 = -(v 4 + v 5) ∧
      -(v 1 + v 2 + v 3 + v 4) = 2 * v 5 ∧
      -(v 0 + v 2 + v 3 + v 5) = 2 * v 4 ∧
      -(v 0 + v 1 + v 4 + v 5) = -2 * v 5 - 2 * v 4) := by
  intro X₀ X₀_inv
  have h2ne : (2 : F) ≠ 0 := by norm_num
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, X₀_inv, Fin.sum_univ_four] <;> field_simp [h2ne] <;> ring
  · intro v h0 h1 h2 h3
    have hv0 : v 0 = v 5 := by linarith
    have hv1 : v 1 = v 4 := by linarith
    have hv2 : v 2 = -(v 4 + v 5) := by linarith
    have hv3 : v 3 = -(v 4 + v 5) := by linarith
    refine ⟨hv0, hv1, hv2, hv3, ?_, ?_, ?_⟩ <;> linarith

/-- Direct-union family `K₄^{⊕k}` on `3k + 1` vertices (`k ≥ 1`), fusing `k` unit-weight copies
of `K₄` at the shared vertex `0`: an edge has weight `1` iff its lower endpoint is `0` or both
endpoints lie in the same triple `{3p + 1, 3p + 2, 3p + 3}`. -/
def k4DirectUnionGraph (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : ℕ) (_hk : 1 ≤ k) : WeightedGraph (3 * k + 1) F where
  w e := if e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3 then 1 else 0
  w_nonneg _ := by split_ifs <;> norm_num

/-- Exact closed-form weight formula for `k4DirectUnionGraph F k hk`. -/
theorem k4DirectUnionGraph_weight {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : ℕ) (hk : 1 ≤ k) (e : EdgeSlot (3 * k + 1)) :
    (k4DirectUnionGraph F k hk).w e =
      if e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3 then 1 else 0 :=
  rfl

/-- Cast invariance of `minCutWeight` and `cutDim` across equal vertex counts. -/
private theorem minCutWeight_cutDim_of_cast {n m : ℕ} (hnm : n = m) (hn : 2 ≤ n) {F : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G₁ : WeightedGraph n F) (G₂ : WeightedGraph m F)
    (hw : ∀ e : EdgeSlot n, G₁.w e = G₂.w (hnm ▸ e)) :
    minCutWeight G₁ hn = minCutWeight G₂ (hnm ▸ hn) ∧ cutDim G₁ hn = cutDim G₂ (hnm ▸ hn) := by
  subst hnm
  have hG : G₁ = G₂ := by
    cases G₁ with
    | mk w1 wn1 =>
        cases G₂ with
        | mk w2 wn2 =>
            have : w1 = w2 := funext hw
            subst this; rfl
  subst hG
  exact ⟨rfl, rfl⟩

/-- Exact minimum cut weight and cut dimension of `K₄`: `minCutWeight K₄ = 3`, `cutDim K₄ = 4`. -/
theorem completeK4_minCut_and_cutDim (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    minCutWeight (completeSimpleGraph 4 F) (by omega) = 3 ∧
      cutDim (completeSimpleGraph 4 F) (by omega) = 4 := by
  have hmc : minCutWeight (completeSimpleGraph 4 F) (by omega) = 3 := by
    simpa using minCutWeight_completeSimpleGraph (F := F) (n := 4) (by omega)
  have hcomp := (completeSimpleGraph_props 4 F).2
  have hstar_mc : ∀ v : Fin 4, IsMinCut (completeSimpleGraph 4 F) (by omega) {v} := by
    intro v
    refine ⟨isNontrivialCut_singleton (by omega) v, ?_⟩
    rw [cutWeight_completeSimpleGraph, hmc]
    have hc : (Finset.univ \ ({v} : Finset (Fin 4))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    rw [Finset.card_singleton, hc]; norm_num
  -- Every mincut of `K₄` is a singleton or its complement (`|X| * (4 - |X|) = 3 → |X| ∈ {1, 3}`).
  have hspan_le : minCutSpan (completeSimpleGraph 4 F) (by omega) ≤
      Submodule.span F (Set.range fun v : Fin 4 => cutEdgeVec (completeSimpleGraph 4 F) {v}) := by
    rw [minCutSpan, Submodule.span_le]
    intro v hv
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
    have hXmc := (Finset.mem_filter.mp hX).2
    have hprod : (X.card : F) * ((Finset.univ \ X).card : F) = 3 := by
      rw [← cutWeight_completeSimpleGraph, hXmc.2, hmc]
    have hcomp_card : (Finset.univ \ X).card = 4 - X.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hXle : X.card ≤ 4 := by simpa using Finset.card_le_univ X
    have hnat : X.card * (4 - X.card) = 3 := by
      rw [hcomp_card] at hprod
      have hq : ((X.card * (4 - X.card) : ℕ) : F) = ((3 : ℕ) : F) := by push_cast; exact hprod
      exact Nat.cast_injective hq
    have h13 : X.card = 1 ∨ X.card = 3 := by
      interval_cases h : X.card <;> omega
    rcases h13 with h1 | h3
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      exact Submodule.subset_span ⟨u, rfl⟩
    · have hc1 : (Finset.univ \ X).card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      rw [← cutEdgeVec_sdiff_univ, hu]
      exact Submodule.subset_span ⟨u, rfl⟩
  have hspan_ge : Submodule.span F
      (Set.range fun v : Fin 4 => cutEdgeVec (completeSimpleGraph 4 F) {v}) ≤
      minCutSpan (completeSimpleGraph 4 F) (by omega) := by
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstar_mc v⟩, rfl⟩)
  have hli : LinearIndependent F (fun v : Fin 4 => cutEdgeVec (completeSimpleGraph 4 F) {v}) := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have h01 := congrFun hsum ⟨(0, 1), by decide⟩
    have h02 := congrFun hsum ⟨(0, 2), by decide⟩
    have h03 := congrFun hsum ⟨(0, 3), by decide⟩
    have h12 := congrFun hsum ⟨(1, 2), by decide⟩
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      cutEdgeVec_eq_cutSlotVec_of_complete hcomp, cutSlotVec, edgeCrosses, Finset.mem_singleton,
      Fin.ext_iff] at h01 h02 h03 h12
    norm_num at h01 h02 h03 h12
    have ha0 : α 0 = 0 := by linarith
    have ha1 : α 1 = 0 := by linarith
    have ha2 : α 2 = 0 := by linarith
    have ha3 : α 3 = 0 := by linarith
    intro v; fin_cases v
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  have hdim : cutDim (completeSimpleGraph 4 F) (by omega) = 4 := by
    unfold cutDim
    rw [le_antisymm hspan_le hspan_ge, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hmc, hdim⟩

/-- Exact equality `k4DirectUnionGraph F 1 le_rfl = completeSimpleGraph 4 F`. -/
theorem k4DirectUnionGraph_one_eq (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    k4DirectUnionGraph F 1 le_rfl = completeSimpleGraph 4 F := by
  have hfun : ∀ e : EdgeSlot 4, (k4DirectUnionGraph F 1 le_rfl).w e = (completeSimpleGraph 4 F).w e := by
    intro e
    dsimp only [k4DirectUnionGraph, completeSimpleGraph]
    have h1 := e.property; have h2 := e.val.2.isLt
    have hcond : e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3 := by omega
    simp only [hcond, ↓reduceIte]
  cases h1 : k4DirectUnionGraph F 1 le_rfl with
  | mk w1 wn1 =>
      cases h2 : completeSimpleGraph 4 F with
      | mk w2 wn2 =>
          have hw : w1 = w2 := funext fun e => by have := hfun e; rwa [h1, h2] at this
          subst hw; rfl

/-- Exact minimum cut weight and cut dimension of `K₄^{⊕k}` (`Claim 7`):
`minCutWeight (k4DirectUnionGraph F k hk) = 3` and `cutDim (k4DirectUnionGraph F k hk) = 4 * k`. -/
theorem k4DirectUnionGraph_minCut_and_cutDim {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ (k : ℕ) (hk : 1 ≤ k),
      minCutWeight (k4DirectUnionGraph F k hk) (by omega) = 3 ∧
      cutDim (k4DirectUnionGraph F k hk) (by omega) = 4 * k
  | 0, h => absurd h (by omega)
  | 1, _ => by
      rw [k4DirectUnionGraph_one_eq F]
      exact completeK4_minCut_and_cutDim F
  | k + 2, _ => by
      have ih := k4DirectUnionGraph_minCut_and_cutDim (F := F) (k + 1) (by omega)
      have hk4 := completeK4_minCut_and_cutDim F
      have h7 := claim7_directUnion_cutDim (n₀ := 3 * (k + 1)) (n₁ := 3) (by omega) (by omega)
        (k4DirectUnionGraph F (k + 1) (by omega)) (completeSimpleGraph 4 F)
      have hnm : 3 * (k + 1) + 3 + 1 = 3 * (k + 2) + 1 := by omega
      have hcast := minCutWeight_cutDim_of_cast (F := F) hnm (by omega)
        (directUnion (k4DirectUnionGraph F (k + 1) (by omega)) (completeSimpleGraph 4 F))
        (k4DirectUnionGraph F (k + 2) (by omega)) (fun e => by
          dsimp only [directUnion, k4DirectUnionGraph, completeSimpleGraph]
          have hlt1 : e.val.1.val < e.val.2.val := e.property
          have hlt2 := e.val.2.isLt
          split_ifs <;> first | rfl | omega)
      have hmc : minCutWeight (k4DirectUnionGraph F (k + 2) (by omega)) (by omega) = 3 := by
        rw [← hcast.1, h7.1, ih.1, hk4.1, min_self]
      have hdim : cutDim (k4DirectUnionGraph F (k + 2) (by omega)) (by omega) = 4 * (k + 2) := by
        rw [← hcast.2, h7.2.1 (ih.1.trans hk4.1.symm), ih.2, hk4.2]
        omega
      exact ⟨hmc, hdim⟩

/-- Canonical `6k` edges of `k4DirectUnionGraph F k hk`, ordered in each block `p : Fin k` as
`0:(a,b), 1:(a,c), 2:(a,0), 3:(b,c), 4:(b,0), 5:(c,0)` where `a = 3p+1, b = 3p+2, c = 3p+3`. -/
def k4BlockEdge (k : ℕ) (p : Fin k) (idx : Fin 6) : EdgeSlot (3 * k + 1) :=
  let a : Fin (3 * k + 1) := ⟨3 * p.val + 1, by omega⟩
  let b : Fin (3 * k + 1) := ⟨3 * p.val + 2, by omega⟩
  let c : Fin (3 * k + 1) := ⟨3 * p.val + 3, by omega⟩
  let z : Fin (3 * k + 1) := ⟨0, by omega⟩
  match idx with
  | ⟨0, _⟩ => ⟨(a, b), by show 3 * p.val + 1 < 3 * p.val + 2; omega⟩
  | ⟨1, _⟩ => ⟨(a, c), by show 3 * p.val + 1 < 3 * p.val + 3; omega⟩
  | ⟨2, _⟩ => ⟨(z, a), by show 0 < 3 * p.val + 1; omega⟩
  | ⟨3, _⟩ => ⟨(b, c), by show 3 * p.val + 2 < 3 * p.val + 3; omega⟩
  | ⟨4, _⟩ => ⟨(z, b), by show 0 < 3 * p.val + 2; omega⟩
  | ⟨5, _⟩ => ⟨(z, c), by show 0 < 3 * p.val + 3; omega⟩

/-- Every canonical block edge `k4BlockEdge k p idx` has weight `1` in `k4DirectUnionGraph F k hk`. -/
private theorem k4DirectUnionGraph_weight_blockEdge {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k : ℕ) (hk : 1 ≤ k) (p : Fin k) (idx : Fin 6) :
    (k4DirectUnionGraph F k hk).w (k4BlockEdge k p idx) = 1 := by
  rw [k4DirectUnionGraph_weight k hk]
  have hcond : (k4BlockEdge k p idx).val.1.val = 0 ∨
      ((k4BlockEdge k p idx).val.1.val - 1) / 3 = ((k4BlockEdge k p idx).val.2.val - 1) / 3 := by
    fin_cases idx <;> dsimp only [k4BlockEdge]
    · right; omega
    · right; omega
    · left; rfl
    · right; omega
    · left; rfl
    · left; rfl
  simp only [hcond, ↓reduceIte]

/-- The `6k` block edges of `k4DirectUnionGraph F k hk` are pairwise distinct and exhaust
`supportEdges (k4DirectUnionGraph F k hk)`. -/
theorem k4BlockEdge_bij {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (fun pi : Fin k × Fin 6 => k4BlockEdge k pi.1 pi.2) ∧
    supportEdges (k4DirectUnionGraph F k hk) =
      Finset.univ.image (fun pi : Fin k × Fin 6 => k4BlockEdge k pi.1 pi.2) := by
  have hinj : Function.Injective (fun pi : Fin k × Fin 6 => k4BlockEdge k pi.1 pi.2) := by
    rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ heq
    have h1 := congrArg (fun e : EdgeSlot (3 * k + 1) => e.val.1.val) heq
    have h2 := congrArg (fun e : EdgeSlot (3 * k + 1) => e.val.2.val) heq
    dsimp only at h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [k4BlockEdge] at h1 h2 <;>
      first | (exfalso; omega) | exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  refine ⟨hinj, ?_⟩
  ext e
  simp only [mem_supportEdges, k4DirectUnionGraph_weight k hk e, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists]
  have hpos : (0 < if e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3 then
      (1 : F) else 0) ↔ (e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3) := by
    by_cases h : e.val.1.val = 0 ∨ (e.val.1.val - 1) / 3 = (e.val.2.val - 1) / 3
    · simp only [h, ↓reduceIte, iff_true]; norm_num
    · simp only [h, ↓reduceIte, iff_false]; norm_num
  rw [hpos]
  constructor
  · intro h
    let p : Fin k := ⟨(e.val.2.val - 1) / 3, by have := e.property; have := e.val.2.isLt; omega⟩
    have h2ge : 1 ≤ e.val.2.val := by have := e.property; omega
    have hr2 : (e.val.2.val - 1) % 3 = 0 ∨ (e.val.2.val - 1) % 3 = 1 ∨ (e.val.2.val - 1) % 3 = 2 := by
      omega
    by_cases h10 : e.val.1.val = 0
    · rcases hr2 with hr | hr | hr
      · refine ⟨p, ⟨2, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
      · refine ⟨p, ⟨4, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
      · refine ⟨p, ⟨5, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
    · have hblk : (e.val.1.val - 1) / 3 = p.val := by rcases h with h | h; exact absurd h h10; exact h
      have h1lt2 := e.property
      have hr1 : (e.val.1.val - 1) % 3 = 0 ∨ (e.val.1.val - 1) % 3 = 1 ∨ (e.val.1.val - 1) % 3 = 2 := by
        omega
      rcases hr1 with r1 | r1 | r1 <;> rcases hr2 with r2 | r2 | r2
      · exfalso; omega
      · refine ⟨p, ⟨0, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
      · refine ⟨p, ⟨1, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
      · exfalso; omega
      · exfalso; omega
      · refine ⟨p, ⟨3, by omega⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [k4BlockEdge, p] <;> omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
  · rintro ⟨p, i, rfl⟩
    fin_cases i <;> dsimp [k4BlockEdge] <;> omega

/-- Exact support cardinality of `k4DirectUnionGraph F k hk` is `6 * k`. -/
theorem k4DirectUnionGraph_support_card {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k : ℕ) (hk : 1 ≤ k) :
    (supportEdges (k4DirectUnionGraph F k hk)).card = 6 * k := by
  obtain ⟨hinj, heq⟩ := k4BlockEdge_bij (F := F) k hk
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Canonical `7` cuts inside block `p : Fin k` of `K₄^{⊕k}`:
- `0..3` are the `4` weight-`3` mincuts `{a}, {b}, {c}, {a, b, c}`;
- `4..6` are the `3` weight-`4` cuts `{a, b}, {a, c}, {b, c}`. -/
def k4BlockCut (k : ℕ) (p : Fin k) (t : Fin 7) : Finset (Fin (3 * k + 1)) :=
  let a : Fin (3 * k + 1) := ⟨3 * p.val + 1, by omega⟩
  let b : Fin (3 * k + 1) := ⟨3 * p.val + 2, by omega⟩
  let c : Fin (3 * k + 1) := ⟨3 * p.val + 3, by omega⟩
  match t with
  | ⟨0, _⟩ => {a}
  | ⟨1, _⟩ => {b}
  | ⟨2, _⟩ => {c}
  | ⟨3, _⟩ => {a, b, c}
  | ⟨4, _⟩ => {a, b}
  | ⟨5, _⟩ => {a, c}
  | ⟨6, _⟩ => {b, c}

/-- Exact incidence and weight of each `k4BlockCut k p t` in `k4DirectUnionGraph F k hk`. -/
theorem k4BlockCut_props {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : ℕ) (hk : 1 ≤ k) (p : Fin k) (t : Fin 7) :
    IsNontrivialCut (3 * k + 1) (k4BlockCut k p t) ∧
    (∀ (q : Fin k) (idx : Fin 6), q ≠ p →
      ¬edgeCrosses (k4BlockCut k p t) (k4BlockEdge k q idx)) ∧
    cutWeight (k4DirectUnionGraph F k hk) (k4BlockCut k p t) = if t.val < 4 then 3 else 4 := by
  let G := k4DirectUnionGraph F k hk
  have hnt : IsNontrivialCut (3 * k + 1) (k4BlockCut k p t) := by
    constructor
    · fin_cases t <;> simp [k4BlockCut]
    · intro heq
      have hm : (⟨0, by omega⟩ : Fin (3 * k + 1)) ∈ k4BlockCut k p t := by
        rw [heq]; exact Finset.mem_univ _
      fin_cases t <;> simp [k4BlockCut, Fin.ext_iff] at hm
  have hoff : ∀ (q : Fin k) (idx : Fin 6), q ≠ p →
      ¬edgeCrosses (k4BlockCut k p t) (k4BlockEdge k q idx) := by
    intro q idx hqp
    have hqne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
    have hnotin : ∀ v : Fin (3 * k + 1),
        (v.val = 0 ∨ (1 ≤ v.val ∧ (v.val - 1) / 3 = q.val)) → v ∉ k4BlockCut k p t := by
      intro v hv hm
      fin_cases t <;> simp [k4BlockCut, Fin.ext_iff] at hm <;> rcases hv with h0 | ⟨_, hq⟩ <;> omega
    have h1 : (k4BlockEdge k q idx).val.1 ∉ k4BlockCut k p t := by
      apply hnotin; fin_cases idx <;> dsimp [k4BlockEdge] <;> omega
    have h2 : (k4BlockEdge k q idx).val.2 ∉ k4BlockCut k p t := by
      apply hnotin; fin_cases idx <;> dsimp [k4BlockEdge] <;> omega
    simp [edgeCrosses, h1, h2]
  have hwt : cutWeight G (k4BlockCut k p t) = if t.val < 4 then 3 else 4 := by
    obtain ⟨hinj, hsup⟩ := k4BlockEdge_bij (F := F) k hk
    unfold cutWeight
    rw [← Finset.sum_subset (Finset.subset_univ (supportEdges G))]
    · rw [hsup, Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · have hw1 : ∀ idx : Fin 6, G.w (k4BlockEdge k p idx) = 1 :=
          k4DirectUnionGraph_weight_blockEdge k hk p
        simp_rw [hw1]
        have hcr_dec : ∀ idx : Fin 6,
            (if edgeCrosses (k4BlockCut k p t) (k4BlockEdge k p idx) then (1 : F) else 0) =
              match t.val, idx.val with
              | 0, 0 | 0, 1 | 0, 2 => 1
              | 1, 0 | 1, 3 | 1, 4 => 1
              | 2, 1 | 2, 3 | 2, 5 => 1
              | 3, 2 | 3, 4 | 3, 5 => 1
              | 4, 1 | 4, 2 | 4, 3 | 4, 4 => 1
              | 5, 0 | 5, 2 | 5, 3 | 5, 5 => 1
              | 6, 0 | 6, 1 | 6, 4 | 6, 5 => 1
              | _, _ => 0 := by
          intro idx
          fin_cases t <;> fin_cases idx <;>
            simp [k4BlockCut, k4BlockEdge, edgeCrosses, Fin.ext_iff]
        simp_rw [hcr_dec]
        fin_cases t <;> simp [Fin.sum_univ_six] <;> norm_num
      · intro q _ hqp
        exact Finset.sum_eq_zero fun idx _ => by simp [hoff q idx hqp]
      · intro h; exact False.elim (h (Finset.mem_univ p))
    · intro e _ hnot
      have hw0 : G.w e = 0 := le_antisymm (not_lt.mp ((mem_supportEdges G e).not.mp hnot)) (G.w_nonneg e)
      simp [hw0]
  exact ⟨hnt, hoff, hwt⟩

/-- Explicit block sums of `cutSlotVec (k4BlockCut k p t)` against any vector `f : Fin 6 → F`. -/
private theorem k4BlockCut_sum {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : ℕ) (p : Fin k) (f : Fin 6 → F) :
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 0) (k4BlockEdge k p idx) * f idx =
      f 0 + f 1 + f 2) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 1) (k4BlockEdge k p idx) * f idx =
      f 0 + f 3 + f 4) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 2) (k4BlockEdge k p idx) * f idx =
      f 1 + f 3 + f 5) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 3) (k4BlockEdge k p idx) * f idx =
      f 2 + f 4 + f 5) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 4) (k4BlockEdge k p idx) * f idx =
      f 1 + f 2 + f 3 + f 4) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 5) (k4BlockEdge k p idx) * f idx =
      f 0 + f 2 + f 3 + f 5) ∧
    (∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p 6) (k4BlockEdge k p idx) * f idx =
      f 0 + f 1 + f 4 + f 5) := by
  have hcr : ∀ (t : Fin 7) (idx : Fin 6),
      cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k p idx) =
        if edgeCrosses (k4BlockCut k p t) (k4BlockEdge k p idx) then 1 else 0 :=
    fun _ _ => rfl
  have hcr_val : ∀ (t : Fin 7) (idx : Fin 6),
      edgeCrosses (k4BlockCut k p t) (k4BlockEdge k p idx) ↔
        ((t = 0 ∧ (idx = 0 ∨ idx = 1 ∨ idx = 2)) ∨
         (t = 1 ∧ (idx = 0 ∨ idx = 3 ∨ idx = 4)) ∨
         (t = 2 ∧ (idx = 1 ∨ idx = 3 ∨ idx = 5)) ∨
         (t = 3 ∧ (idx = 2 ∨ idx = 4 ∨ idx = 5)) ∨
         (t = 4 ∧ (idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4)) ∨
         (t = 5 ∧ (idx = 0 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5)) ∨
         (t = 6 ∧ (idx = 0 ∨ idx = 1 ∨ idx = 4 ∨ idx = 5))) := by
    intro t idx
    fin_cases t <;> fin_cases idx <;>
      simp [k4BlockCut, k4BlockEdge, edgeCrosses, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Fin.sum_univ_six]; simp only [hcr, hcr_val]; norm_num; try ring)

/-- **Main Lower Bound on `approxCutDim (K₄^{⊕k})` (`theorem3_k4DirectUnion_approxCutDim`):**
for every `k ≥ 1` and every linearly ordered field `F`,
`approxCutDim (k4DirectUnionGraph F k hk) = 6 * k = 2 * (3 * k + 1) - 2`. -/
theorem theorem3_k4DirectUnion_approxCutDim {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k : ℕ) (hk : 1 ≤ k) :
    approxCutDim (k4DirectUnionGraph F k hk) (by omega) = 6 * k := by
  let G := k4DirectUnionGraph F k hk
  have hn : 2 ≤ 3 * k + 1 := by omega
  have hle : approxCutDim G hn ≤ 6 * k :=
    (approxCutDim_le_supportEdges_card G hn).trans (le_of_eq (k4DirectUnionGraph_support_card k hk))
  -- Lower bound `6 * k ≤ approxCutDim G hn`: show every valid `Mtilde` restricts on the `6k` edges
  -- of `G` and `7k` block cuts to a `(7k × 6k)` matrix with trivial kernel (by `Lemma 40`).
  have hge : 6 * k ≤ approxCutDim G hn := by
    obtain ⟨Mtilde, hM, hrank⟩ := exists_approxCutDim_witness G hn
    have hmc3 : minCutWeight G hn = 3 := (k4DirectUnionGraph_minCut_and_cutDim k hk).1
    -- Define linear map `Φ : (EdgeSlot (3k+1) → F) →ₗ[F] (Fin k × Fin 6 → F)` evaluating at `k4BlockEdge`.
    let Φ : (EdgeSlot (3 * k + 1) → F) →ₗ[F] (Fin k × Fin 6 → F) :=
      { toFun := fun f pi => f (k4BlockEdge k pi.1 pi.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Let `W = (approxCutSpan Mtilde).map Φ`. Show `6 * k ≤ finrank W` via a basis `b` of `W`.
    let W : Submodule F (Fin k × Fin 6 → F) := (approxCutSpan Mtilde).map Φ
    have hW_ge : 6 * k ≤ Module.finrank F W := by
      by_contra hlt
      push Not at hlt
      let b : Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W
      let T_eval : (Fin k × Fin 6 → F) →ₗ[F] (Fin (Module.finrank F W) → F) :=
        { toFun := fun v i => ∑ pi : Fin k × Fin 6, (b i).val pi * v pi
          map_add' := fun u v => by
            funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring }
      have hrk := LinearMap.finrank_range_add_finrank_ker T_eval
      have hdom : Module.finrank F (Fin k × Fin 6 → F) = 6 * k := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one, mul_comm]
      have hcod : Module.finrank F (Fin (Module.finrank F W) → F) = Module.finrank F W :=
        Module.finrank_fin_fun F
      have hr_le : Module.finrank F (LinearMap.range T_eval) ≤ Module.finrank F W :=
        (Submodule.finrank_le (LinearMap.range T_eval)).trans (le_of_eq hcod)
      have hker_pos : 0 < Module.finrank F (LinearMap.ker T_eval) := by omega
      obtain ⟨⟨v, hv_ker⟩, hv_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
      have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
      have hv_orth_W : ∀ w : W, ∑ pi : Fin k × Fin 6, w.val pi * v pi = 0 := by
        intro w
        have hw_repr : w = ∑ i : Fin (Module.finrank F W), (b.repr w i) • b i :=
          (b.sum_repr w).symm
        have hval : ∀ pi : Fin k × Fin 6,
            w.val pi = ∑ i : Fin (Module.finrank F W), (b.repr w i) * (b i).val pi := by
          intro pi
          conv_lhs => rw [hw_repr]
          simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
            Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        simp_rw [hval, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hbi : (∑ pi : Fin k × Fin 6, (b i).val pi * v pi) = 0 :=
          congrFun (LinearMap.mem_ker.mp hv_ker) i
        calc (∑ pi : Fin k × Fin 6, b.repr w i * (b i).val pi * v pi)
            = b.repr w i * (∑ pi : Fin k × Fin 6, (b i).val pi * v pi) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hbi, mul_zero]
      have hv_orth : ∀ (p : Fin k) (t : Fin 7),
          ∑ q : Fin k, ∑ idx : Fin 6, Mtilde (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx) = 0 := by
        intro p t
        have hnt := (k4BlockCut_props (F := F) k hk p t).1
        have hw_mem : Φ (Mtilde (k4BlockCut k p t)) ∈ W :=
          ⟨Mtilde (k4BlockCut k p t), Submodule.subset_span
            ⟨k4BlockCut k p t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩, rfl⟩, rfl⟩
        have h0 := hv_orth_W ⟨Φ (Mtilde (k4BlockCut k p t)), hw_mem⟩
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rwa [Fintype.sum_prod_type] at h0
      -- Helper: weight of every `k4BlockEdge` is `1`.
      have hGw1 : ∀ (q : Fin k) (idx : Fin 6), G.w (k4BlockEdge k q idx) = 1 := fun q idx =>
        k4DirectUnionGraph_weight_blockEdge k hk q idx
      -- Step A: On the `4k` weight-`3` mincuts (`t < 4`), `Mtilde = cutSlotVec` on all `6k` block edges,
      -- giving the block-elimination relations inside every block `p : Fin k`.
      have hv_elim : ∀ p : Fin k,
          v (p, 0) = v (p, 5) ∧ v (p, 1) = v (p, 4) ∧
          v (p, 2) = -(v (p, 4) + v (p, 5)) ∧ v (p, 3) = -(v (p, 4) + v (p, 5)) := by
        intro p
        have hmc_eq : ∀ (t : Fin 7), t.val < 4 →
            ∀ (q : Fin k) (idx : Fin 6),
              Mtilde (k4BlockCut k p t) (k4BlockEdge k q idx) =
                cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k q idx) := by
          intro t ht4 q idx
          obtain ⟨hnt, _, hwt⟩ := k4BlockCut_props (F := F) k hk p t
          obtain ⟨hle, hdist⟩ := hM (k4BlockCut k p t) hnt
          simp only [ht4, ↓reduceIte] at hwt
          rw [hwt, hmc3, sub_self] at hdist
          have hsum0 : weightedL1Dist G.w (cutSlotVec (F := F) (k4BlockCut k p t))
              (Mtilde (k4BlockCut k p t)) = 0 :=
            le_antisymm hdist (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0
            (k4BlockEdge k q idx) (Finset.mem_univ _)
          rw [hGw1 q idx, one_mul, abs_eq_zero] at hterm
          linarith
        have heq_t : ∀ (t : Fin 7), t.val < 4 →
            ∑ idx : Fin 6, cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k p idx) * v (p, idx) = 0 := by
          intro t ht4
          have ho := hv_orth p t
          have hsub : ∀ q : Fin k, q ≠ p →
              ∑ idx : Fin 6, Mtilde (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx) = 0 := by
            intro q hqp
            refine Finset.sum_eq_zero fun idx _ => ?_
            rw [hmc_eq t ht4 q idx]
            have hnc := (k4BlockCut_props (F := F) k hk p t).2.1 q idx hqp
            simp [cutSlotVec, hnc]
          rw [Finset.sum_eq_single p (fun q _ hqp => hsub q hqp)
            (fun h => False.elim (h (Finset.mem_univ p)))] at ho
          simpa only [hmc_eq t ht4 p] using ho
        have hbs := k4BlockCut_sum k p (fun idx => v (p, idx))
        have h0 : v (p, 0) + v (p, 1) + v (p, 2) = 0 := hbs.1.symm.trans (heq_t 0 (by decide))
        have h1 : v (p, 0) + v (p, 3) + v (p, 4) = 0 := hbs.2.1.symm.trans (heq_t 1 (by decide))
        have h2 : v (p, 1) + v (p, 3) + v (p, 5) = 0 := hbs.2.2.1.symm.trans (heq_t 2 (by decide))
        have h3 : v (p, 2) + v (p, 4) + v (p, 5) = 0 := hbs.2.2.2.1.symm.trans (heq_t 3 (by decide))
        have helim := (k4_mincut_block_elimination_identity F).2 (fun idx => v (p, idx)) h0 h1 h2 h3
        exact ⟨helim.1, helim.2.1, helim.2.2.1, helim.2.2.2.1⟩
      -- Step B: Reduce the `3k` weight-`4` rows to `lemma40_perturbed_block_full_col_rank` on
      -- `u : Fin (2 * k) → F` where `u(2q) = v(q, 5)` and `u(2q+1) = v(q, 4)`.
      let u : Fin (2 * k) → F := fun j =>
        let q : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
        if j.val % 2 = 0 then v (q, 5) else v (q, 4)
      let rowBlock : Fin (3 * k) → Fin k := fun r =>
        if h : r.val < 2 * k then ⟨r.val / 2, by omega⟩ else ⟨r.val - 2 * k, by have := r.isLt; omega⟩
      let rowCutIdx : Fin (3 * k) → Fin 7 := fun r =>
        if r.val < 2 * k then
          if r.val % 2 = 0 then ⟨4, by omega⟩ else ⟨5, by omega⟩
        else ⟨6, by omega⟩
      let Aerr : Fin (3 * k) → Fin k → Fin 6 → F := fun r q idx =>
        cutSlotVec (F := F) (k4BlockCut k (rowBlock r) (rowCutIdx r)) (k4BlockEdge k q idx) -
          Mtilde (k4BlockCut k (rowBlock r) (rowCutIdx r)) (k4BlockEdge k q idx)
      have hAerr_nn : ∀ r q idx, 0 ≤ Aerr r q idx := fun r q idx =>
        sub_nonneg.mpr ((hM _ (k4BlockCut_props (F := F) k hk (rowBlock r) (rowCutIdx r)).1).1 _)
      have hAerr_sum : ∀ r : Fin (3 * k), ∑ q : Fin k, ∑ idx : Fin 6, Aerr r q idx ≤ 1 := by
        intro r
        obtain ⟨hnt, _, hwt⟩ := k4BlockCut_props (F := F) k hk (rowBlock r) (rowCutIdx r)
        have hge4 : ¬((rowCutIdx r).val < 4) := by
          dsimp only [rowCutIdx]; split_ifs <;> dsimp <;> omega
        simp only [hge4, ↓reduceIte] at hwt
        have hdist := (hM _ hnt).2
        rw [hwt, hmc3] at hdist
        obtain ⟨hinj, hsup⟩ := k4BlockEdge_bij (F := F) k hk
        have hle_dist : (∑ q : Fin k, ∑ idx : Fin 6, Aerr r q idx) ≤
            weightedL1Dist G.w (cutSlotVec (F := F) (k4BlockCut k (rowBlock r) (rowCutIdx r)))
              (Mtilde (k4BlockCut k (rowBlock r) (rowCutIdx r))) := by
          have hprod : (∑ q : Fin k, ∑ idx : Fin 6, Aerr r q idx) =
              ∑ pi : Fin k × Fin 6, Aerr r pi.1 pi.2 :=
            (Fintype.sum_prod_type (fun pi : Fin k × Fin 6 => Aerr r pi.1 pi.2)).symm
          rw [hprod]
          let term : EdgeSlot (3 * k + 1) → F := fun e =>
            |G.w e * (cutSlotVec (F := F) (k4BlockCut k (rowBlock r) (rowCutIdx r)) e -
              Mtilde (k4BlockCut k (rowBlock r) (rowCutIdx r)) e)|
          have hterm_eq : ∀ pi : Fin k × Fin 6,
              Aerr r pi.1 pi.2 = term (k4BlockEdge k pi.1 pi.2) := fun pi => by
            dsimp only [term]
            rw [hGw1 pi.1 pi.2, one_mul, abs_of_nonneg (hAerr_nn r pi.1 pi.2)]
          simp_rw [hterm_eq]
          rw [← Finset.sum_image (f := term) (fun a _ b _ h => hinj h), ← hsup]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
        linarith
      let A₁ : Fin (3 * k) → Fin (2 * k) → F := fun r j =>
        let q : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
        if j.val % 2 = 0 then Aerr r q 0 + Aerr r q 5 else Aerr r q 1 + Aerr r q 4
      let A₂ : Fin (3 * k) → Fin (2 * k) → F := fun r j =>
        let q : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
        Aerr r q 2 + Aerr r q 3
      -- Helper: split any sum over `Fin (2 * k)` into pairs `(2q, 2q + 1)` over `q : Fin k`.
      have hsum_pairs : ∀ f : Fin (2 * k) → F,
          (∑ j : Fin (2 * k), f j) =
            ∑ q : Fin k, (f ⟨2 * q.val, by omega⟩ + f ⟨2 * q.val + 1, by omega⟩) := by
        intro f
        let e2 : Fin k × Fin 2 ≃ Fin (2 * k) :=
          { toFun := fun qb => ⟨2 * qb.1.val + qb.2.val, by have := qb.1.isLt; have := qb.2.isLt; omega⟩
            invFun := fun j => (⟨j.val / 2, by have := j.isLt; omega⟩, ⟨j.val % 2, by omega⟩)
            left_inv := fun ⟨q, b⟩ => by
              apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have := b.isLt <;> omega
            right_inv := fun j => by apply Fin.ext; dsimp; omega }
        rw [← Equiv.sum_comp e2 f, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fin.sum_univ_two]
        rfl
      have h2ne : (2 : F) ≠ 0 := by norm_num
      have hA1_nn : ∀ r j, 0 ≤ A₁ r j := fun r j => by
        dsimp only [A₁]; split_ifs <;> exact add_nonneg (hAerr_nn _ _ _) (hAerr_nn _ _ _)
      have hA2_nn : ∀ r j, 0 ≤ A₂ r j := fun r j =>
        add_nonneg (hAerr_nn _ _ _) (hAerr_nn _ _ _)
      have hpartner : ∀ (r : Fin (3 * k)) (p : Fin k),
          A₂ r ⟨2 * p.val, by omega⟩ = A₂ r ⟨2 * p.val + 1, by omega⟩ := by
        intro r p
        dsimp only [A₂]
        have h1 : (⟨2 * p.val / 2, by omega⟩ : Fin k) = p := Fin.ext (by dsimp; omega)
        have h2 : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin k) = p := Fin.ext (by dsimp; omega)
        rw [h1, h2]
      have hrow : ∀ r : Fin (3 * k), ∑ j : Fin (2 * k), (A₁ r j + (2 : F)⁻¹ * A₂ r j) ≤ 1 := by
        intro r
        rw [hsum_pairs]
        have hpair_eq : ∀ q : Fin k,
            (A₁ r ⟨2 * q.val, by omega⟩ + (2 : F)⁻¹ * A₂ r ⟨2 * q.val, by omega⟩) +
            (A₁ r ⟨2 * q.val + 1, by omega⟩ + (2 : F)⁻¹ * A₂ r ⟨2 * q.val + 1, by omega⟩) =
              ∑ idx : Fin 6, Aerr r q idx := by
          intro q
          have hqE : (⟨2 * q.val / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
          have hqO : (⟨(2 * q.val + 1) / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
          have hmE : (2 * q.val) % 2 = 0 := by omega
          have hmO : ¬((2 * q.val + 1) % 2 = 0) := by omega
          dsimp only [A₁, A₂]
          simp only [hmE, hmO, ↓reduceIte, hqE, hqO, Fin.sum_univ_six]
          field_simp [h2ne]; ring
        simp_rw [hpair_eq]
        exact hAerr_sum r
      have hu_ker : ∀ r : Fin (3 * k),
          ∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * u j = 0 := by
        intro r
        let p := rowBlock r
        let t := rowCutIdx r
        have horth := hv_orth p t
        -- Split `∑_q ∑_idx Mtilde * v = ∑_q ∑_idx cutSlotVec * v - ∑_q ∑_idx Aerr * v = 0`.
        have hM_split : ∀ q idx,
            Mtilde (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx) =
              cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx) -
                Aerr r q idx * v (q, idx) := fun q idx => by
          dsimp only [Aerr, p, t]; ring
        have hcut_sum : (∑ q : Fin k, ∑ idx : Fin 6,
            cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx)) =
            -(∑ j : Fin (2 * k), lemma40Block k F r j * u j) := by
          rw [Finset.sum_eq_single p]
          · have hBu : (∑ j : Fin (2 * k), lemma40Block k F r j * u j) =
                if r.val < 2 * k then
                  if r.val % 2 = 0 then 2 * v (p, 5) else 2 * v (p, 4)
                else -2 * v (p, 5) - 2 * v (p, 4) := by
              rw [hsum_pairs]
              rw [Finset.sum_eq_single p]
              · have huE : u ⟨2 * p.val, by omega⟩ = v (p, 5) := by
                  dsimp only [u]; simp only [show (2 * p.val) % 2 = 0 by omega, ↓reduceIte]
                  congr 1; apply Prod.ext; exact Fin.ext (by dsimp; omega); rfl
                have huO : u ⟨2 * p.val + 1, by omega⟩ = v (p, 4) := by
                  dsimp only [u]; simp only [show ¬((2 * p.val + 1) % 2 = 0) by omega, ↓reduceIte]
                  congr 1; apply Prod.ext; exact Fin.ext (by dsimp; omega); rfl
                rw [huE, huO]
                unfold lemma40Block
                by_cases hlt : r.val < 2 * k
                · simp only [hlt, ↓reduceIte]
                  by_cases hev : r.val % 2 = 0
                  · have h1 : r.val = 2 * p.val := by
                      dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]; omega
                    have h2 : r.val ≠ 2 * p.val + 1 := by omega
                    simp [h1]
                  · have h1 : r.val ≠ 2 * p.val := by
                      dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]; omega
                    have h2 : r.val = 2 * p.val + 1 := by
                      dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]; omega
                    simp [h2]
                · simp only [hlt, ↓reduceIte]
                  have hp_eq : r.val - 2 * k = p.val := by
                    dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]
                  simp only [hp_eq, true_or, or_true, ↓reduceIte]; ring
              · intro q _ hqp
                have hqne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
                unfold lemma40Block
                by_cases hlt : r.val < 2 * k
                · have hp_eq : p.val = r.val / 2 := by
                    dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]
                  have h1 : r.val ≠ 2 * q.val := by omega
                  have h2 : r.val ≠ 2 * q.val + 1 := by omega
                  simp [hlt, h1, h2]
                · have hp_eq : p.val = r.val - 2 * k := by
                    dsimp only [p, rowBlock]; simp only [hlt, ↓reduceDIte]
                  have h1 : ¬(2 * q.val = 2 * (r.val - 2 * k) ∨ 2 * q.val = 2 * (r.val - 2 * k) + 1) := by
                    omega
                  have h2 : ¬(2 * q.val + 1 = 2 * (r.val - 2 * k) ∨
                      2 * q.val + 1 = 2 * (r.val - 2 * k) + 1) := by omega
                  simp only [hlt, ↓reduceIte, h1, h2, zero_mul, add_zero]
              · intro h; exact False.elim (h (Finset.mem_univ p))
            rw [hBu]
            obtain ⟨hv0, hv1, hv2, hv3⟩ := hv_elim p
            have hbs := k4BlockCut_sum k p (fun idx => v (p, idx))
            dsimp only [t, rowCutIdx]
            by_cases hlt : r.val < 2 * k
            · simp only [hlt, ↓reduceIte]
              by_cases hev : r.val % 2 = 0
              · simp only [hev, ↓reduceIte]
                have h4 : (⟨4, by omega⟩ : Fin 7) = 4 := rfl
                rw [h4, hbs.2.2.2.2.1]; linarith
              · simp only [hev, ↓reduceIte]
                have h5 : (⟨5, by omega⟩ : Fin 7) = 5 := rfl
                rw [h5, hbs.2.2.2.2.2.1]; linarith
            · simp only [hlt, ↓reduceIte]
              have h6 : (⟨6, by omega⟩ : Fin 7) = 6 := rfl
              rw [h6, hbs.2.2.2.2.2.2]; linarith
          · intro q _ hqp
            refine Finset.sum_eq_zero fun idx _ => ?_
            have hnc := (k4BlockCut_props (F := F) k hk p t).2.1 q idx hqp
            simp [cutSlotVec, hnc]
          · intro h; exact False.elim (h (Finset.mem_univ p))
        have herr_sum : (∑ q : Fin k, ∑ idx : Fin 6, Aerr r q idx * v (q, idx)) =
            ∑ j : Fin (2 * k), (A₁ r j - A₂ r j) * u j := by
          rw [hsum_pairs]
          refine Finset.sum_congr rfl fun q _ => ?_
          obtain ⟨hv0, hv1, hv2, hv3⟩ := hv_elim q
          have hqE : (⟨2 * q.val / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
          have hqO : (⟨(2 * q.val + 1) / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
          have hmE : (2 * q.val) % 2 = 0 := by omega
          have hmO : ¬((2 * q.val + 1) % 2 = 0) := by omega
          dsimp only [A₁, A₂, u]
          simp only [hmE, hmO, ↓reduceIte, hqE, hqO, Fin.sum_univ_six]
          rw [hv0, hv1, hv2, hv3]; ring
        have hcomb : (∑ j : Fin (2 * k), (lemma40Block k F r j + A₁ r j - A₂ r j) * u j) =
            (∑ j : Fin (2 * k), lemma40Block k F r j * u j) +
            (∑ j : Fin (2 * k), (A₁ r j - A₂ r j) * u j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        have hrew : (∑ q : Fin k, ∑ idx : Fin 6,
            Mtilde (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx)) =
            (∑ q : Fin k, ∑ idx : Fin 6,
              cutSlotVec (F := F) (k4BlockCut k p t) (k4BlockEdge k q idx) * v (q, idx)) -
            (∑ q : Fin k, ∑ idx : Fin 6, Aerr r q idx * v (q, idx)) := by
          simp_rw [hM_split, Finset.sum_sub_distrib]
        rw [hcomb, ← herr_sum]
        rw [hrew, hcut_sum] at horth
        linarith
      -- Apply `Lemma 40` -> `u = 0` -> `v = 0`, contradicting `hv_ne`!
      have hu0 : u = 0 := lemma40_perturbed_block_full_col_rank hk A₁ A₂ hA1_nn hA2_nn hpartner hrow u hu_ker
      apply hv_ne
      funext ⟨q, idx⟩
      have hv5 : v (q, 5) = 0 := by
        have h := congrFun hu0 ⟨2 * q.val, by omega⟩
        dsimp only [u, Pi.zero_apply] at h
        simp only [show (2 * q.val) % 2 = 0 by omega, ↓reduceIte] at h
        have hqE : (⟨2 * q.val / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        rwa [hqE] at h
      have hv4 : v (q, 4) = 0 := by
        have h := congrFun hu0 ⟨2 * q.val + 1, by omega⟩
        dsimp only [u, Pi.zero_apply] at h
        simp only [show ¬((2 * q.val + 1) % 2 = 0) by omega, ↓reduceIte] at h
        have hqO : (⟨(2 * q.val + 1) / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        rwa [hqO] at h
      obtain ⟨hv0, hv1, hv2, hv3⟩ := hv_elim q
      fin_cases idx
      · change v (q, 0) = 0; rw [hv0, hv5]
      · change v (q, 1) = 0; rw [hv1, hv4]
      · change v (q, 2) = 0; rw [hv2, hv4, hv5]; ring
      · change v (q, 3) = 0; rw [hv3, hv4, hv5]; ring
      · exact hv4
      · exact hv5
    calc 6 * k
        ≤ Module.finrank F W := hW_ge
      _ ≤ Module.finrank F (approxCutSpan Mtilde) := Submodule.finrank_map_le Φ (approxCutSpan Mtilde)
      _ ≤ approxCutDim G hn := hrank
  exact le_antisymm hle hge

/-- **Claim 39 (`claim39_k4_approxCutDim_eq_six`):** `approxCutDim (completeSimpleGraph 4 F) = 6`. -/
theorem claim39_k4_approxCutDim_eq_six (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    approxCutDim (completeSimpleGraph 4 F) (by omega) = 6 := by
  rw [← k4DirectUnionGraph_one_eq F]
  exact theorem3_k4DirectUnion_approxCutDim (F := F) 1 le_rfl

/-- **Theorem 3 (`theorem3_linear_cut_sfm_query_lower_bound`):**
For every `k ≥ 1`, let `n = 3 * k + 1` (`n ≥ 4`) and `G = k4DirectUnionGraph F k hk`. Then:
1. `minCutWeight G = 3`, `cutDim G = 4 * k`, and `approxCutDim G = 6 * k = 2 * n - 2 > 2 * n - 3`
   (strictly exceeding `Theorem 1`'s `2n - 3` exact cut dimension ceiling);
2. Every depth-`d` adaptive linear-query decision tree solving `MINCUT_n` satisfies `2 * n - 2 ≤ d`;
3. Every depth-`d` adaptive cut-query decision tree solving `MINCUT_n` satisfies `2 * n - 2 ≤ d`;
4. Every depth-`d` adaptive symmetric SFM evaluation tree on `Fin n` satisfies `2 * n - 2 ≤ d`. -/
theorem theorem3_linear_cut_sfm_query_lower_bound {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k : ℕ) (hk : 1 ≤ k) :
    let n := 3 * k + 1
    let G := k4DirectUnionGraph F k hk
    minCutWeight G (by omega) = 3 ∧
      cutDim G (by omega) = 4 * k ∧
      approxCutDim G (by omega) = 2 * n - 2 ∧
      2 * n - 3 < approxCutDim G (by omega) ∧
      (∀ (d : ℕ) (T : ClockedLinQueryTree n F F d), SolvesMinCutValue n (by omega) F T →
        2 * n - 2 ≤ d) ∧
      (∀ (d : ℕ) (T : ClockedCutQueryTree n F F d),
        (∀ H : WeightedGraph n F, T.eval H = minCutWeight H (by omega)) → 2 * n - 2 ≤ d) ∧
      (∀ (d : ℕ) (T : SymSubmodEvalTree n F F d), SolvesSymSFM n (by omega) F T →
        2 * n - 2 ≤ d) := by
  intro n G
  have hn : 2 ≤ n := by omega
  have hmc_dim := k4DirectUnionGraph_minCut_and_cutDim (F := F) k hk
  have happ : approxCutDim G hn = 2 * n - 2 := by
    rw [theorem3_k4DirectUnion_approxCutDim (F := F) k hk]; omega
  refine ⟨hmc_dim.1, hmc_dim.2, happ, by omega, ?_, ?_, ?_⟩
  · intro d T hT
    rw [← happ]
    exact theorem13_linQuery_ge_approxCutDim hn hT G
  · intro d T hT
    have hlin : SolvesMinCutValue n hn F T.toLinQueryTree := fun H => by
      rw [ClockedCutQueryTree.toLinQueryTree_eval]; exact hT H
    rw [← happ]
    exact theorem13_linQuery_ge_approxCutDim hn hlin G
  · intro d T hT
    rw [← happ]
    exact theorem13_linQuery_ge_approxCutDim hn (solvesMinCutValue_of_solvesSymSFM hn hT) G

end PNP.LLSZ21ApproxCutDimLinearQueryTheorem
