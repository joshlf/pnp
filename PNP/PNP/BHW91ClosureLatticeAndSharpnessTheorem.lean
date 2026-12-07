/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BHW91ParityReductionAndTheta2Core

/-!
# Relativization, Closure Lattice, Sharpness, and Kernel-Checked Witnesses for BHW (1991)

This module establishes the third layer of the formalization of
Richard Beigel, Lane A. Hemachandra, and Gerd Wechsung,
*"Probabilistic polynomial time is closed under parity reductions"*,
*Information Processing Letters* **37**(2):91–94 (January 1991),
`doi:10.1016/0020-0190(91)90140-d`:

1. **Relativization Compatibility (`bhw91_relativized_closure_and_theta2`):**
   Every theorem from `BHW91GapPAndParityClosureCore` and `BHW91ParityReductionAndTheta2Core`
   holds uniformly for an arbitrary oracle predicate `O : Val → Bool`, yielding
   `PP^O` closure under `≤_{⊕}^{p,O}`, `≤_{ptt}^{p,O}`, `≤_m^{p,O}`, complement, and
   symmetric difference, together with `P_{||}^{NP^O} = P^{NP^O[O(log n)]} ⊆ PP^O` and
   `∀ k, BH_k^O ⊆ PP^O`. Every pure class also embeds cleanly into its relativized
   counterpart for any oracle `O`. (By contrast, Beigel 1994 constructs an oracle `A`
   relative to which `P^{NP^A} ⊄ PP^A` once `ω(log n)` adaptive queries are allowed.)
2. **Complete Closure Lattice (`bhw91_closure_lattice`):**
   Unites the concrete inclusion lattice
   `P ⊆ NP = BH_1`, `coNP ⊆ BH_2`, `∀ k, BH_k ⊆ P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP`,
   all closure properties of `PP`, and the preorder laws for `≤_{⊕}^p`.
3. **Three Structural Sharpness Theorems:**
   - **Zero-Gap Destruction (`zero_gap_collapses_parity_product`):** A single zero gap forces
     `-∏ h_i = 0`, collapsing odd vs even parity of the remaining queries.
   - **Off-By-One Monotonicity & Parity Break (`dropping_uk1_breaks_monotonicity_and_parity`):**
     Dropping `U_{k+1}` from the even-indexed queries `Z_{2k}` breaks both monotonicity and
     parity on a concrete `m = 3` non-monotone truth table.
   - **`O(log n)` vs Linear Adaptive-Query Tree Blowup (`adaptive_tree_leaf_blowup_sharpness`):**
     A full binary query tree of depth `q` has `2^q` leaves: polynomial in `n` whenever
     `q(n) = O(log n)`, and strictly superpolynomial for `q(n) = n`.
4. **Kernel-Checked Finite Witnesses (`decide`):**
   Exhaustive `decide` verification of the parity-product sign law on all `2^3 = 8` and
   `2^4 = 16` Boolean vectors (both unit `±1` and non-unit odd gaps), and exhaustive `decide`
   verification of monotonicity and exact parity of the `2m + 1 = 7` interleaved `Z_j` queries
   across all `8` answer vectors for a non-monotone `m = 3` truth table.
-/

namespace PNP.BHW91ClosureLatticeAndSharpnessTheorem

open PNP.BHW91GapPAndParityClosureCore
open PNP.BHW91ParityReductionAndTheta2Core

/-! ## Section 1: Pure-to-Relativized Embeddings and Full Relativization Theorem -/

/-- Every pure `P` language lies in `P^O` for any oracle `O`. -/
theorem inP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InP L) :
    InPRel false O L := by
  obtain ⟨M, hM⟩ := hL
  refine ⟨M.embedPure O, fun x => ?_⟩
  simpa [PolyClocked.evalBool, PolyClocked.embedPure_eval] using hM x

/-- Every pure `NP` language lies in `NP^O` for any oracle `O`. -/
theorem inNP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InNP L) :
    InNPRel false O L := by
  obtain ⟨V, hV⟩ := hL
  refine ⟨⟨V.ver.embedPure O, V.cr, V.dr⟩, fun x => ?_⟩
  simpa [NPVerifier.witLen, PolyClocked.evalBool, PolyClocked.embedPure_eval] using hV x

/-- Every pure `coNP` language lies in `coNP^O` for any oracle `O`. -/
theorem inCoNP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InCoNP L) :
    InCoNPRel false O L :=
  inNP_to_rel O hL

/-- Every pure `PP` language lies in `PP^O` for any oracle `O`. -/
theorem inPP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InPP L) :
    InPPRel false O L := by
  obtain ⟨M, hM⟩ := hL
  refine ⟨⟨M.ver.embedPure O, M.cr, M.dr⟩, fun x => ?_⟩
  simpa [PPMachine.witLen, PPMachine.accCount, PolyClocked.evalBool,
    PolyClocked.embedPure_eval] using hM x

/-- Every pure `P_{||}^{NP}` language lies in `P_{||}^{NP^O}` for any oracle `O`. -/
theorem inPParNP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InPParNP L) :
    InPParNPRel false O L := by
  obtain ⟨A, hA, M, hM⟩ := hL
  refine ⟨A, inNP_to_rel O hA, ⟨M.queries.embedPure O, M.post.embedPure O⟩, fun x => ?_⟩
  simpa [ParallelQueryMachine.eval, PolyClocked.evalBool, PolyClocked.embedPure_eval] using hM x

/-- Every pure `P^{NP[O(log n)]}` language lies in `P^{NP^O[O(log n)]}` for any oracle `O`. -/
theorem inPLogNP_to_rel (O : Val → Bool) {L : Val → Bool} (hL : InPLogNP L) :
    InPLogNPRel false O L :=
  inPParNPRel_subset_inPLogNPRel (inPParNP_to_rel O (inPLogNPRel_subset_inPParNPRel hL))

/-- Every pure `BH_k` language lies in `BH_k^O` for any oracle `O`. -/
theorem inBH_to_rel (O : Val → Bool) : ∀ (k : ℕ) {L : Val → Bool},
    InBH k L → InBHRel false O k L
  | 0, _, h => h
  | k + 1, _, ⟨A, B, hA, hB, hEq⟩ =>
    ⟨A, B, inNP_to_rel O hA, inBH_to_rel O k hB, hEq⟩

/-- **Flagship Theorem 3A (Full Relativization of BHW 1991):**
For every oracle `O : Val → Bool`, `PP^O` is closed under polynomial-time parity reductions
`≤_{⊕}^{p,O}`, parity-truth-table reductions `≤_{ptt}^{p,O}`, many-one reductions `≤_m^{p,O}`,
complement, and symmetric difference; furthermore `P_{||}^{NP^O} = P^{NP^O[O(log n)]} ⊆ PP^O`
and `∀ k, BH_k^O ⊆ PP^O`.

Note on scope: this theorem confirms that the entire BHW (1991) proof technique relativizes.
Because Beigel (1994) constructed an oracle separating `P^{NP}` from `PP` when `ω(log n)`
adaptive queries are permitted, the `O(log n)` adaptive-query boundary in this relativized
inclusion is tight for relativizing proofs. -/
theorem bhw91_relativized_closure_and_theta2 (O : Val → Bool) :
    (∀ L A, ParityReducesRel false O L A → InPPRel false O A → InPPRel false O L) ∧
    (∀ L A, ParityTTReducesRel false O L A → InPPRel false O A → InPPRel false O L) ∧
    (∀ L A, PolyReducesRel false O L A → InPPRel false O A → InPPRel false O L) ∧
    (∀ A, InPPRel false O A → InPPRel false O (fun x => !A x)) ∧
    (∀ A B, InPPRel false O A → InPPRel false O B → InPPRel false O (fun x => xor (A x) (B x))) ∧
    (∀ L, InPParNPRel false O L ↔ InPLogNPRel false O L) ∧
    (∀ L, InPParNPRel false O L → InPPRel false O L) ∧
    (∀ L, InPLogNPRel false O L → InPPRel false O L) ∧
    (∀ k L, InBHRel false O k L → InPPRel false O L) :=
  ⟨fun _ _ hRed hA => bhw91_rel_pp_closed_under_parity_red hRed hA,
   fun _ _ hRed hA => inPPRel_of_parityTTReducesRel hRed hA,
   fun _ _ hRed hA => inPPRel_of_polyReducesRel hRed hA,
   fun _ hA => inPPRel_compl hA,
   fun _ _ hA hB => inPPRel_symmDiff hA hB,
   inPParNPRel_iff_inPLogNPRel,
   fun _ h => inPParNPRel_subset_inPPRel h,
   fun _ h => inPLogNPRel_subset_inPPRel h,
   fun k _ h => inBHRel_subset_inPPRel k h⟩

/-! ## Section 2: Complete Closure Lattice and Preorder Laws -/

/-- The constant-`true` language lies in `P` (and hence in `NP`). -/
theorem inPRel_const_true {po : Bool} {O : Val → Bool} :
    InPRel po O (fun _ => true) :=
  ⟨PolyClocked.const (.bit true), fun _ => by simp [PolyClocked.evalBool]⟩

/-- The constant-`false` language lies in `P`. -/
theorem inPRel_const_false {po : Bool} {O : Val → Bool} :
    InPRel po O (fun _ => false) :=
  ⟨PolyClocked.const (.bit false), fun _ => by simp [PolyClocked.evalBool]⟩

/-- `BH_1 = NP` (first level of the Boolean Hierarchy). -/
theorem inBHRel_one_iff_inNPRel {po : Bool} {O : Val → Bool} (L : Val → Bool) :
    InBHRel po O 1 L ↔ InNPRel po O L := by
  constructor
  · rintro ⟨A, B, hA, hB, hEq⟩
    have hLA : L = A := by
      funext x
      rw [hEq x, hB x]
      simp
    rw [hLA]; exact hA
  · intro hL
    refine ⟨L, fun _ => false, hL, fun _ => rfl, fun x => ?_⟩
    simp

/-- `coNP ⊆ BH_2` (second level `DP = NP - NP` contains `coNP`). -/
theorem inCoNPRel_subset_inBHRel_two {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InCoNPRel po O L) : InBHRel po O 2 L := by
  refine ⟨fun _ => true, fun x => !L x, inPRel_subset_inNPRel inPRel_const_true,
    (inBHRel_one_iff_inNPRel _).mpr hL, fun x => ?_⟩
  cases h : L x <;> simp [h]

/-- `coNP ⊆ P_{||}^{NP}`. -/
theorem inCoNPRel_subset_inPParNPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InCoNPRel po O L) : InPParNPRel po O L :=
  inBHRel_subset_inPParNPRel 2 (inCoNPRel_subset_inBHRel_two hL)

/-- Unrelativized reflexivity of `≤_{⊕}^p`. -/
theorem parityReduces_refl (L : Val → Bool) : ParityReduces L L :=
  parityReducesRel_refl L

/-- Unrelativized transitivity of `≤_{⊕}^p`. -/
theorem parityReduces_trans {L A B : Val → Bool}
    (h₁ : ParityReduces L A) (h₂ : ParityReduces A B) : ParityReduces L B :=
  parityReducesRel_trans h₁ h₂

/-- **Flagship Theorem 3B (Complete BHW 1991 Closure Lattice):**
Unites the concrete inclusion chain `P ⊆ NP = BH_1`, `coNP ⊆ BH_2`,
`∀ k, BH_k ⊆ P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP`, the preorder laws for `≤_{⊕}^p`,
and all closure properties of `PP` under `≤_{⊕}^p`, `≤_{ptt}^p`, `≤_m^p`, complement,
and symmetric difference. -/
theorem bhw91_closure_lattice :
    (∀ L, InP L → InNP L) ∧
    (∀ L, InBH 1 L ↔ InNP L) ∧
    (∀ L, InCoNP L → InBH 2 L) ∧
    (∀ k L, InBH k L → InPParNP L) ∧
    (∀ L, InPParNP L ↔ InPLogNP L) ∧
    (∀ L, InPParNP L → InPP L) ∧
    (∀ L, InPLogNP L → InPP L) ∧
    (∀ k L, InBH k L → InPP L) ∧
    (∀ L A, ParityReduces L A → InPP A → InPP L) ∧
    (∀ L A, ParityTTReduces L A → InPP A → InPP L) ∧
    (∀ L A, PolyReduces L A → InPP A → InPP L) ∧
    (∀ A, InPP A → InPP (fun x => !A x)) ∧
    (∀ A B, InPP A → InPP B → InPP (fun x => xor (A x) (B x))) ∧
    (∀ L, ParityReduces L L) ∧
    (∀ L A B, ParityReduces L A → ParityReduces A B → ParityReduces L B) :=
  ⟨fun _ h => inP_subset_inNP h,
   inBHRel_one_iff_inNPRel,
   fun _ h => inCoNPRel_subset_inBHRel_two h,
   fun k _ h => inBHRel_subset_inPParNPRel k h,
   inPParNP_iff_inPLogNP,
   fun _ h => inPParNPRel_subset_inPPRel h,
   fun _ h => inPLogNPRel_subset_inPPRel h,
   fun k _ h => inBHRel_subset_inPPRel k h,
   fun _ _ hRed hA => bhw91_pp_closed_under_parity_red hRed hA,
   fun _ _ hRed hA => inPP_of_parityTTReduces hRed hA,
   fun _ _ hRed hA => inPP_of_polyReduces hRed hA,
   fun _ hA => inPP_compl hA,
   fun _ _ hA hB => inPP_symmDiff hA hB,
   parityReduces_refl,
   fun _ _ _ h₁ h₂ => parityReduces_trans h₁ h₂⟩

/-! ## Section 3: Three Structural Sharpness Theorems -/

/-- **Sharpness Theorem 1 (Zero-Gap Destruction):**
Without zero-free gap normalization (`∀ y, h(y) ≠ 0`), a single zero-gap query forces the
negated gap product `-hs.prod` to equal `0`, collapsing odd vs even negative-gap parity.
Concretely, `[0, -1]` (1 negative = odd) and `[0, -1, -1]` (2 negatives = even) both yield
`-hs.prod = 0`. -/
theorem zero_gap_collapses_parity_product :
    (∀ hs : List ℤ, (0 : ℤ) ∈ hs → -hs.prod = 0) ∧
    (∃ hsOdd hsEven : List ℤ,
      Odd (hsOdd.countP (fun z => decide (z < 0))) ∧
      ¬Odd (hsEven.countP (fun z => decide (z < 0))) ∧
      -hsOdd.prod = 0 ∧ -hsEven.prod = 0) := by
  constructor
  · intro hs hmem
    induction hs with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · simp
      · have htl0 : tl.prod = 0 := by linarith [ih htl]
        simp [List.prod_cons, htl0]
  · refine ⟨[0, -1], [0, -1, -1], ?_, ?_, by decide, by decide⟩
    · decide
    · decide

/-- Concrete non-monotone 3-bit truth table `E(a₀, a₁, a₂) := a₀ ⊕ (a₁ ∧ ¬a₂)`. -/
def exampleNonMonotoneE (a : Bool × Bool × Bool) : Bool :=
  xor a.1 (a.2.1 && !a.2.2)

/-- Hamming weight of a 3-bit Boolean vector. -/
def count3 (a : Bool × Bool × Bool) : ℕ :=
  (if a.1 then 1 else 0) + (if a.2.1 then 1 else 0) + (if a.2.2 then 1 else 0)

/-- Subset relation `s ≤ a` (bitwise implication) on 3-bit Boolean vectors. -/
def sub3 (s a : Bool × Bool × Bool) : Bool :=
  (!s.1 || a.1) && (!s.2.1 || a.2.1) && (!s.2.2 || a.2.2)

/-- All 8 Boolean triples in `{false, true}^3`. -/
def allTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- Threshold predicate `U_k(a)` on 3-bit vectors: `k ≤ count3 a`. -/
def uPred3 (a : Bool × Bool × Bool) (k : ℕ) : Bool :=
  decide (k ≤ count3 a)

/-- Census-witness predicate `V_k(a)` on 3-bit vectors for `exampleNonMonotoneE`:
exists a sub-vector `s ≤ a` of Hamming weight `k` with `E(s) = true`. -/
def vPred3 (a : Bool × Bool × Bool) (k : ℕ) : Bool :=
  allTriples.any (fun s => sub3 s a && decide (count3 s = k) && exampleNonMonotoneE s)

/-- Exact BHW interleaved query `Z_j(a)` (`j ∈ {0, ..., 6}`) for `exampleNonMonotoneE`:
`Z_{2k+1} = U_{k+1}` and `Z_{2k} = U_{k+1} ∨ V_k`. -/
def bhwZ3 (a : Bool × Bool × Bool) (j : ℕ) : Bool :=
  if j % 2 = 1 then uPred3 a (j / 2 + 1)
  else uPred3 a (j / 2 + 1) || vPred3 a (j / 2)

/-- Broken interleaved query obtained by omitting the `U_{k+1}` disjunct at even indices `j = 2k`
(`brokenZ3 a (2k) = V_k(a)` instead of `U_{k+1}(a) ∨ V_k(a)`). -/
def brokenZ3 (a : Bool × Bool × Bool) (j : ℕ) : Bool :=
  if j % 2 = 1 then uPred3 a (j / 2 + 1)
  else vPred3 a (j / 2)

/-- **Sharpness Theorem 2 (Dropping `U_{k+1}` Breaks Both Monotonicity and Parity):**
On the concrete non-monotone 3-bit truth table `exampleNonMonotoneE(a₀, a₁, a₂) = a₀ ⊕ (a₁ ∧ ¬a₂)`
at answer vector `a* = (false, true, true)` (where `c* = 2` and `E(a*) = false`):
- `brokenZ3 a* 0 = false` while `brokenZ3 a* 1 = true` (monotonicity fails);
- the count of `true` entries among `brokenZ3 a* 0, ..., brokenZ3 a* 6` is `3` (odd),
  whereas `exampleNonMonotoneE a* = false` (parity reduction fails). -/
theorem dropping_uk1_breaks_monotonicity_and_parity :
    let aStar : Bool × Bool × Bool := (false, true, true)
    exampleNonMonotoneE aStar = false ∧
    brokenZ3 aStar 0 = false ∧
    brokenZ3 aStar 1 = true ∧
    (List.range 7).countP (brokenZ3 aStar) = 3 ∧
    Odd ((List.range 7).countP (brokenZ3 aStar)) := by
  decide

/-- Concrete binary adaptive query decision tree. -/
inductive DecisionTree : Type
  -- Terminal decision leaf.
  | leaf : DecisionTree
  -- Adaptive query branching on `false` (left) and `true` (right) oracle answers.
  | branch : DecisionTree → DecisionTree → DecisionTree
  deriving Repr, DecidableEq

/-- Number of leaves of a binary adaptive `DecisionTree`. -/
def DecisionTree.leaves : DecisionTree → ℕ
  | .leaf => 1
  | .branch l r => l.leaves + r.leaves

/-- Complete binary adaptive decision tree of depth `q`. -/
def DecisionTree.fullTree : ℕ → DecisionTree
  | 0 => .leaf
  | q + 1 => .branch (fullTree q) (fullTree q)

/-- A full binary adaptive tree of depth `q` has exactly `2 ^ q` leaves. -/
@[simp] theorem DecisionTree.fullTree_leaves (q : ℕ) : (DecisionTree.fullTree q).leaves = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ r ih =>
    simp only [fullTree, leaves, ih, Nat.pow_succ]
    omega

/-- **Sharpness Theorem 3 (`O(log n)` vs Linear Adaptive-Query Tree Blowup):**
1. A full adaptive binary query tree of depth `q` has exactly `2 ^ q` leaves.
2. At logarithmic depth `q(n) = c * Nat.clog 2 (n + 2) + d`, the leaf count is bounded by a
   fixed polynomial `C * (n + 1) ^ D` for all `n`.
3. At linear depth `q(n) = n`, the leaf count `2 ^ n` outgrows EVERY polynomial `C * (n + 1) ^ D`. -/
theorem adaptive_tree_leaf_blowup_sharpness :
    (∀ q : ℕ, (DecisionTree.fullTree q).leaves = 2 ^ q) ∧
    (∀ c d : ℕ, ∃ C D : ℕ, ∀ n : ℕ,
      (DecisionTree.fullTree (c * Nat.clog 2 (n + 2) + d)).leaves ≤ C * (n + 1) ^ D) ∧
    (∀ C D : ℕ, ∃ n : ℕ, C * (n + 1) ^ D < (DecisionTree.fullTree n).leaves) := by
  refine ⟨DecisionTree.fullTree_leaves, ?_, ?_⟩
  · intro c d
    refine ⟨2 ^ d * 4 ^ c, c, fun n => ?_⟩
    rw [DecisionTree.fullTree_leaves, Nat.pow_add, Nat.mul_comm c, Nat.pow_mul]
    have hcl : 2 ^ Nat.clog 2 (n + 2) ≤ 4 * (n + 1) := by
      have h1 := pow2_clog_le (n := n + 2) (by omega)
      omega
    have hpow : (2 ^ Nat.clog 2 (n + 2)) ^ c ≤ (4 * (n + 1)) ^ c :=
      Nat.pow_le_pow_left hcl c
    calc (2 ^ Nat.clog 2 (n + 2)) ^ c * 2 ^ d
        ≤ (4 * (n + 1)) ^ c * 2 ^ d := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ d * 4 ^ c * (n + 1) ^ c := by rw [Nat.mul_pow]; ring
  · intro C D
    obtain ⟨n, hn⟩ := exists_pow_lt_two_pow C D
    exact ⟨n, by rw [DecisionTree.fullTree_leaves]; exact hn⟩

/-! ## Section 4: Exhaustive Kernel-Checked `decide` Witnesses -/

/-- All `2^3 = 8` Boolean words of length `3`. -/
def allWords3 : List (List Bool) :=
  allTriples.map (fun t => [t.1, t.2.1, t.2.2])

/-- All `2^4 = 16` Boolean words of length `4`. -/
def allWords4 : List (List Bool) :=
  allWords3.map (false :: ·) ++ allWords3.map (true :: ·)

/-- **Kernel-Checked Witness 1 (`m = 3` Parity-Product Sign Table):**
Across all `2^3 = 8` Boolean vectors `v ∈ {0, 1}^3`, both unit (`-1`/`+1`) and non-unit odd
(`-3`/`+5`) zero-free gap assignments satisfy `(-∏ h_i > 0) ↔ Odd (v.count true)`. -/
theorem parity_product_sign_table_m3 :
    allWords3.length = 8 ∧
    allWords3.all (fun v =>
      let prodUnit : ℤ := -(v.map (fun b => if b then (-1 : ℤ) else 1)).prod
      let prodOdd : ℤ := -(v.map (fun b => if b then (-3 : ℤ) else 5)).prod
      let oddCnt : Bool := decide (v.count true % 2 = 1)
      (decide (prodUnit > 0) == oddCnt) && (decide (prodOdd > 0) == oddCnt)) = true := by
  decide

/-- **Kernel-Checked Witness 2 (`m = 4` Parity-Product Sign Table):**
Across all `2^4 = 16` Boolean vectors `v ∈ {0, 1}^4`, both unit (`-1`/`+1`) and non-unit odd
(`-3`/`+5`) zero-free gap assignments satisfy `(-∏ h_i > 0) ↔ Odd (v.count true)`. -/
theorem parity_product_sign_table_m4 :
    allWords4.length = 16 ∧
    allWords4.all (fun v =>
      let prodUnit : ℤ := -(v.map (fun b => if b then (-1 : ℤ) else 1)).prod
      let prodOdd : ℤ := -(v.map (fun b => if b then (-3 : ℤ) else 5)).prod
      let oddCnt : Bool := decide (v.count true % 2 = 1)
      (decide (prodUnit > 0) == oddCnt) && (decide (prodOdd > 0) == oddCnt)) = true := by
  decide

/-- **Kernel-Checked Witness 3 (`m = 3` Non-Monotone Truth Table `Z₀..Z₆` Interleaving):**
Across ALL `8` answer vectors `a* ∈ {0, 1}^3` for the non-monotone truth table
`exampleNonMonotoneE(a₀, a₁, a₂) = a₀ ⊕ (a₁ ∧ ¬a₂)`:
1. `bhwZ3 a* 0 ≥ bhwZ3 a* 1 ≥ ... ≥ bhwZ3 a* 6` (strictly monotone decreasing), and
2. `((List.range 7).countP (bhwZ3 a*)) % 2 = 1 ↔ exampleNonMonotoneE a* = true`! -/
theorem bhw_interleaved_m3_all_eight_vectors :
    allTriples.length = 8 ∧
    allTriples.all (fun a =>
      let monotone : Bool :=
        (List.range 6).all (fun j => !bhwZ3 a (j + 1) || bhwZ3 a j)
      let parityOk : Bool :=
        decide ((List.range 7).countP (bhwZ3 a) % 2 = 1) == exampleNonMonotoneE a
      monotone && parityOk) = true := by
  decide

end PNP.BHW91ClosureLatticeAndSharpnessTheorem
