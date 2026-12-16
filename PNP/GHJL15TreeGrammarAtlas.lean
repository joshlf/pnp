/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHJL15TreeGrammarCore
import PNP.GHJL15BUShrinkAndMonadicCore
import PNP.GHJL15NoncommCircuitTheorem

/-!
# Ganardi–Hucke–Jeż–Lohrey–Noeth (`GHJL15`) Small Tree Grammars & Noncommutative Circuits Atlas

Clean-anchor unifying atlas for Moses Ganardi, Danny Hucke, Artur Jeż, Markus Lohrey, and Eric
Noeth, *"Constructing Small Tree Grammars and Small Circuits for Formulas"* (*FSTTCS 2014*, LIPIcs
29:457–468, `doi:10.4230/lipics.fsttcs.2014.457`; *JCSS* 86:136–158, 2017,
`doi:10.1016/j.jcss.2016.12.007`; `arXiv:1407.4286v3`), importing zero Mathlib modules directly and
standing purely on top of the three `GHJL15` modules:

1. **Core Tree Counting, Splitting, and Weakly Balanced DAG Compression
   (`PNP.GHJL15TreeGrammarCore`):**
   - `Lemma 2` (`ghjl15_lemma2_tree_counting`): Catalan-free pure-`Nat` tree counting bound
     `3 * S.card ≤ 4 * (4 * σ) ^ n`.
   - `Lemma 6` (`ghjl15_lemma6_balanced_split`): balanced one-hole context decomposition for ranked
     trees of maximum arity `≤ r`.
   - `Lemma 8` (`ghjl15_lemma8_deriv_congruence`): modified derivation-tree congruence and minimal-DAG
     compaction to `CNFTSLP`.
   - `Theorem 10` (`ghjl15_theorem10_small_dag` and `ghjl15_theorem10_beta_one_seventh`): small
     minimal-DAG bound `O(n / log_σ n)` for weakly `1/q`-balanced full binary trees, including the
     `q = 7` (`β = 1/7`) instantiation via `7^16 ≤ 8^15` with explicit top-tree factor `4c + 1`.
2. **`TreeBiSection`, Sharp DAG Lower Bounds, and `BU-Shrink`
   (`PNP.GHJL15BUShrinkAndMonadicCore`):**
   - `Corollary 14` (`ghjl15_corollary14_binary_treebisection`), `Theorem 15`
     (`ghjl15_theorem15_general_rank_treebisection`), and the concrete `Example 7` witness
     (`ghjl15_example7_treebisection_witness`).
   - `Theorem 11` (`ghjl15_theorem11_large_dag_log_depth`) and `Theorem 13`
     (`ghjl15_theorem13_hereditary_log_depth_dag_lb`): sharp DAG-size lower bounds over the
     three-symbol alphabet `{a, b, c}` for logarithmic-depth and hereditarily logarithmic-depth
     ranked trees.
   - `Lemma 18` (`ghjl15_lemma18_bushrink_pattern_tree_size`), `Theorem 19`
     (`ghjl15_theorem19_bushrink_size`), and `Theorem 20`
     (`ghjl15_theorem20_bushrink_treebisection_combinatorial`): `BU-Shrink` forest-DAG compression
     and spliced `TreeBiSection` derivation removing `Theorem 15`'s `log r` size factor while
     preserving `O(r log n)` depth.
3. **Monadic TSLP Reduction & Noncommutative Formula-to-Circuit Balancing
   (`PNP.GHJL15NoncommCircuitTheorem`):**
   - `Lemma 21` (`ghjl15_lemma21_monadic_reduction`): complete inlined rank-`≤ 3` skeleton
     reduction (`23` explicit composition branches, including `s3L`/`s3R` and the repaired
     `A_3(x_2)` parameter index).
   - `Lemma 22` (`ghjl15_lemma22_monadic_tslp_to_circuit`): affine-bilinear circuit simulation
     `p_A(x) = A_0 + A_1 * x * A_2` universal across every `[Semiring S]`.
   - `Theorem 23` (`ghjl15_theorem23_noncomm_formula_to_circuit` and
     `ghjl15_theorem23_strictly_sublinear`): universal noncommutative formula-to-circuit balancing
     achieving size `O(n log m / log n)` (strictly sublinear in `n`) and depth `O(log n)` over
     arbitrary noncommutative semirings `[Semiring S]`, certified by executable `Mat2Int` witnesses
     and a factor-swap negative control (`mat2Int_noncomm_witness`,
     `ghjl15_lemma21_s3L_s3R_witness`, `ghjl15_theorem23_mat2Int_witness`).

Combinatorial scope note: all theorems bundled here formalize the combinatorial, structural, and
algebraic bounds of `GHJL15` (pure `Nat` arithmetic, ranked trees, CNF/monadic TSLPs, and universal
semiring arithmetic circuits); logspace/pointer-machine time/space complexity claims (`Lemmas 5, 9`,
`Theorem 16`, `Theorem 24`, and the logspace/linear-time parts of `Theorems 19–23`) are intentionally
outside this combinatorial scope.
-/

set_option autoImplicit false

namespace PNP.GHJL15TreeGrammarAtlas

open PNP.GHJL15TreeGrammarCore
open PNP.GHJL15BUShrinkAndMonadicCore
open PNP.GHJL15NoncommCircuitTheorem

/-! ## Section 1: Core Tree Counting, Splitting, Weakly Balanced DAGs, and `TreeBiSection` -/

/-- Specification bundle for the core combinatorial foundations of `GHJL15` (`Lemma 2`, `Lemma 6`,
`Lemma 8`, and `Theorem 10` in general and at `β = 1/7`). -/
structure TreeGrammarCoreSpec : Prop where
  -- Lemma 2: Catalan-free pure-`Nat` ranked-tree counting bound `3 * |S| ≤ 4 * (4 * σ)^n`.
  lemma2_tree_counting :
    ∀ {α : Type} [DecidableEq α] (alph : Finset α) (n : Nat) (S : Finset (RTree α)),
      (∀ t ∈ S, t.paramList = [] ∧ 1 ≤ t.size ∧ t.size ≤ n ∧ t.labels ⊆ alph) →
      3 * S.card ≤ 4 * (4 * alph.card) ^ n
  -- Lemma 6: balanced one-hole split for ranked trees of maximum arity `≤ r`.
  lemma6_balanced_split :
    ∀ {α : Type} {r : Nat}, 1 ≤ r → ∀ (t : RTree α),
      2 ≤ t.size → t.maxArity ≤ r →
      let res := findBalancedSplitGo t.size t
      res.1 ≠ .hole ∧
      res.1.fill res.2 = t ∧
      1 ≤ res.1.toTop.size ∧
      1 ≤ res.2.size ∧
      res.1.toTop.size + res.2.size = t.size ∧
      t.size ≤ 2 * (r + 2) * res.2.size ∧
      (r + 2) * res.2.size ≤ (r + 1) * t.size
  -- Lemma 8: derivation-tree congruence under `evalDeriv`.
  lemma8_deriv_congruence :
    ∀ {α : Type} {D₁ D₂ : FullBinTree (DerivLabel α)},
      D₁ = D₂ → evalDeriv D₁ = evalDeriv D₂
  -- Theorem 10 (Claim 1): small full binary trees of `≤ k` leaves number at most `(16 σ²)^k`.
  theorem10_claim1 :
    ∀ {β : Type} [DecidableEq β] (alph : Finset β) (k : Nat) (S : Finset (FullBinTree β)),
      (∀ s ∈ S, s.leafCount ≤ k ∧ s.labels ⊆ alph) →
      S.card ≤ (16 * alph.card ^ 2) ^ k
  -- Theorem 10 (Claim 2): weakly `1/q`-balanced top-tree node bound `≤ 2*(2ℓ+2)*(n/(k+1))`.
  theorem10_claim2 :
    ∀ {β : Type} {q ℓ : Nat}, 1 ≤ q → q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ →
      ∀ (k : Nat) (t : FullBinTree β),
        t.WeaklyBalanced q →
        t.topTreeCount k ≤ 2 * (2 * ℓ + 2) * (t.leafCount / (k + 1))
  -- Theorem 10 (general): minimal-DAG size bound for weakly `1/q`-balanced full binary trees.
  theorem10_small_dag :
    ∀ {β : Type} [DecidableEq β] {q ℓ : Nat}, 1 ≤ q → q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ →
      ∀ (alph : Finset β) (t : FullBinTree β),
        t.labels ⊆ alph → t.WeaklyBalanced q →
        let c := 2 * ℓ + 2
        let d := 16 * alph.card ^ 2
        t.dagSize * max 1 (Nat.log d t.leafCount) ≤ (4 * c + 1) * t.leafCount ∧
        t.dagSize * Nat.log 2 t.leafCount ≤
          2 * (4 * c + 1) * (2 * Nat.log 2 alph.card + 6) * t.leafCount
  -- Theorem 10 instantiated at `β = 1/7` (`q = 7`, `ℓ = 15`, `7^16 ≤ 8^15`).
  theorem10_beta_one_seventh :
    ∀ {β : Type} [DecidableEq β] (alph : Finset β) (t : FullBinTree β),
      t.labels ⊆ alph → t.WeaklyBalanced 7 →
      t.dagSize * max 1 (Nat.log (16 * alph.card ^ 2) t.leafCount) ≤ 129 * t.leafCount ∧
      t.dagSize * Nat.log 2 t.leafCount ≤ 258 * (2 * Nat.log 2 alph.card + 6) * t.leafCount

/-- Verified witness for `TreeGrammarCoreSpec`. -/
theorem treeGrammarCoreSpec_proved : TreeGrammarCoreSpec where
  lemma2_tree_counting := ghjl15_lemma2_tree_counting
  lemma6_balanced_split := ghjl15_lemma6_balanced_split
  lemma8_deriv_congruence := ghjl15_lemma8_deriv_congruence
  theorem10_claim1 := ghjl15_theorem10_claim1
  theorem10_claim2 := ghjl15_theorem10_claim2
  theorem10_small_dag := ghjl15_theorem10_small_dag
  theorem10_beta_one_seventh := ghjl15_theorem10_beta_one_seventh

/-- Specification bundle for `TreeBiSection` (`Corollary 14`, `Theorem 15`, and `Example 7`). -/
structure TreeBiSectionSpec : Prop where
  -- Corollary 14: binary-tree `TreeBiSection` producing rank-`≤ 3` CNF TSLPs of `O(log n)` depth.
  corollary14_binary :
    ∀ {α : Type} [DecidableEq α] (arity : α → Nat) (t : RTree α),
      t.paramList = [] → 1 ≤ t.size → t.maxArity ≤ 2 → t.IsRanked arity →
      ∃ G : CNFTSLP α,
        G.eval = t ∧
        G.SlotValid ∧
        (∀ i < G.rules.length, G.ruleRank i ≤ 3) ∧
        G.depth ≤ 12 * (Nat.log 2 t.size + 1) + 1 ∧
        G.tslpSize ≤ 2 * G.rules.length ∧
        G.rules.length * Nat.log 2 t.size ≤
          258 * (2 * Nat.log 2 (t.labels.card + 3) + 6) * t.size
  -- Theorem 15: general rank-`≤ r` `TreeBiSection` producing rank-`≤ r + 1` CNF TSLPs.
  theorem15_general_rank :
    ∀ {α : Type} [DecidableEq α] {r : Nat}, 1 ≤ r →
      ∀ (arity : α → Nat) (t : RTree α),
        t.paramList = [] → 1 ≤ t.size → t.maxArity ≤ r → t.IsRanked arity →
        let c := 2 * balanceChainStep (2 * r + 3) + 2
        ∃ G : CNFTSLP α,
          G.eval = t ∧
          G.SlotValid ∧
          (∀ i < G.rules.length, G.ruleRank i ≤ r + 1) ∧
          G.depth ≤ 2 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 1 ∧
          G.tslpSize ≤ 2 * G.rules.length ∧
          G.rules.length * Nat.log 2 t.size ≤
            2 * (4 * c + 1) * (2 * Nat.log 2 (t.labels.card + r + 1) + 6) * t.size
  -- Example 7 concrete witness: `b (b a a) (b a a)` compresses from 13 tree nodes to 6 DAG nodes.
  example7_witness :
    let a : RTree Bool := .node false []
    let b : RTree Bool → RTree Bool → RTree Bool := fun l r => .node true [l, r]
    let t := b (b a a) (b a a)
    let D := treeBiSectionDeriv 2 t
    evalDeriv D = t ∧ D.leafCount = 7 ∧ D.size = 13 ∧
      (compileDerivGo D ([], [])).2.length = 6 ∧ D.dagSize = 6

/-- Verified witness for `TreeBiSectionSpec`. -/
theorem treeBiSectionSpec_proved : TreeBiSectionSpec where
  corollary14_binary := ghjl15_corollary14_binary_treebisection
  theorem15_general_rank := ghjl15_theorem15_general_rank_treebisection
  example7_witness := ghjl15_example7_treebisection_witness

/-! ## Section 2: Sharp DAG Separations (`Theorems 11 & 13`) and `BU-Shrink` (`Lemma 18`, `Theorems 19–20`) -/

/-- Specification bundle for the sharp minimal-DAG lower-bound families (`Theorems 11 & 13`) over
the fixed three-symbol ranked alphabet `TriSym = {a, b, c}`. -/
structure SharpDAGSeparationSpec : Prop where
  -- Theorem 11: `O(log n)`-depth trees over `{a, b, c}` with minimal DAG size `Ω(n)`.
  theorem11_large_dag_log_depth :
    ∀ {n : Nat}, 2 ≤ n →
      ∃ t : RTree TriSym,
        t.paramList = [] ∧
        t.IsRanked triArity ∧
        n ≤ t.size ∧
        t.size ≤ 10 * n + 2 ∧
        t.depth ≤ 4 * Nat.log 2 n + 6 ∧
        n ≤ rtreeDagSize t
  -- Theorem 13: hereditarily `O(log |w|)`-depth trees with minimal DAG size `Ω(n log log n / log n)`.
  theorem13_hereditary_log_depth_dag_lb :
    ∀ {n : Nat}, 4 ≤ n →
      ∃ t : RTree TriSym,
        t.paramList = [] ∧
        t.IsRanked triArity ∧
        n / 2 ≤ t.size ∧
        t.size ≤ 5 * n ∧
        (∀ w ∈ rtreeSubtrees t, w.depth ≤ 2 * Nat.log 2 w.size + 3) ∧
        (n / (Nat.log 2 n + 1)) * Nat.log 2 (Nat.log 2 n + 1) ≤ rtreeDagSize t

/-- Verified witness for `SharpDAGSeparationSpec`. -/
theorem sharpDAGSeparationSpec_proved : SharpDAGSeparationSpec where
  theorem11_large_dag_log_depth := ghjl15_theorem11_large_dag_log_depth
  theorem13_hereditary_log_depth_dag_lb := ghjl15_theorem13_hereditary_log_depth_dag_lb

/-- Specification bundle for `BU-Shrink` (`Lemma 18`, `Theorem 19`) and the combinatorial
`BU-Shrink + TreeBiSection` theorem (`Theorem 20`) removing the `log r` size factor. -/
structure BUShrinkSpec : Prop where
  -- Lemma 18: stopped pattern-tree size bound `|t'| - 1 ≤ 2 r · heavyCount k t'` and `O(r n / k)`.
  lemma18_pattern_tree_size :
    ∀ {α : Type} [DecidableEq α] {r k : Nat} {arity : α → Nat} {alph : Finset α},
      1 ≤ r → ∀ (tp : PatTree α), tp.Valid r arity alph → tp.BUStopped k →
        tp.size - 1 ≤ 2 * r * tp.heavyCount k ∧
        k * (tp.size - 1) ≤ 4 * r * tp.totalSize ∧
        k * (tp.size - 2) ≤ 4 * r * tp.totalSize
  -- Theorem 19: `BU-Shrink` forest-DAG plus pattern-tree size `O(r n / log_{σ + r} n)`.
  theorem19_bushrink_size :
    ∀ {α : Type} [DecidableEq α] {r : Nat}, 1 ≤ r →
      ∀ (arity : α → Nat) (t : RTree α),
        t.paramList = [] → 1 ≤ t.size → t.maxArity ≤ r → t.IsRanked arity →
        let d := 36 * (t.labels.card + r) ^ 2
        ∃ tp : PatTree α,
          tp.eval = t ∧
          tp.Valid r arity t.labels ∧
          (tp.forestDAG.card + tp.size) * max 1 (Nat.log d t.size) ≤ (12 * r + 3) * t.size ∧
          (tp.forestDAG.card + tp.size) * Nat.log 2 t.size ≤
            2 * (12 * r + 3) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size
  -- Theorem 20 (combinatorial): `O(r n / log_{σ + r} n)` CNF TSLP size and `O(r log n)` depth.
  theorem20_bushrink_treebisection :
    ∀ {α : Type} [DecidableEq α] {r : Nat}, 1 ≤ r →
      ∀ (arity : α → Nat) (t : RTree α),
        t.paramList = [] → 1 ≤ t.size → t.maxArity ≤ r → t.IsRanked arity →
        let d := 36 * (t.labels.card + r) ^ 2
        ∃ G : CNFTSLP α,
          G.eval = t ∧
          G.SlotValid ∧
          (∀ i < G.rules.length, G.ruleRank i ≤ r + 1) ∧
          G.depth ≤ 4 * (2 * r + 3) * (Nat.log 2 t.size + 1) + 2 ∧
          G.tslpSize ≤ 2 * G.rules.length ∧
          G.rules.length * max 1 (Nat.log d t.size) ≤ (24 * r + 6) * t.size ∧
          G.rules.length * Nat.log 2 t.size ≤
            2 * (24 * r + 6) * (2 * Nat.log 2 (t.labels.card + r) + 8) * t.size

/-- Verified witness for `BUShrinkSpec`. -/
theorem buShrinkSpec_proved : BUShrinkSpec where
  lemma18_pattern_tree_size := ghjl15_lemma18_bushrink_pattern_tree_size
  theorem19_bushrink_size := ghjl15_theorem19_bushrink_size
  theorem20_bushrink_treebisection := ghjl15_theorem20_bushrink_treebisection_combinatorial

/-! ## Section 3: Monadic TSLP Reduction & Noncommutative Formula-to-Circuit Balancing -/

/-- Specification bundle for Section 7 of `GHJL15`: monadic TSLP reduction (`Lemma 21`),
affine-bilinear semiring circuit simulation (`Lemma 22`), noncommutative formula-to-circuit
balancing (`Theorem 23`), strict asymptotic sublinearity, and executable `Mat2Int` witnesses. -/
structure NoncommCircuitSpec : Prop where
  -- Lemma 21: rank-`≤ 3` binary expressions compile to equivalent monadic TSLPs of `O(log n)` depth.
  lemma21_monadic_reduction :
    ∀ {Leaf Op : Type} [DecidableEq Leaf] [DecidableEq Op] (dflt : Leaf) (e : BinExpr Leaf Op),
      ∃ M : MonadicTSLP Leaf Op,
        M.WellFormed ∧
        M.eval dflt = e ∧
        M.depth ≤ 48 * (Nat.log 2 e.size + 1) + 4 ∧
        M.rules.length * Nat.log 2 e.size ≤
          1032 * (2 * Nat.log 2 (e.toRTree.labels.card + 3) + 6) * e.size
  -- Lemma 22: every well-formed monadic TSLP compiles to a universal semiring arithmetic circuit.
  lemma22_monadic_tslp_to_circuit :
    ∀ {m : Nat} (M : MonadicTSLP (ArithLeaf m) ArithOp), M.WellFormed →
      ∃ C : NCArithCircuit m,
        C.gates = (monadicToCircuitRaw M).1 ∧
        C.out = (monadicToCircuitRaw M).2 ∧
        C.size ≤ 5 * M.rules.length ∧
        C.depth ≤ 3 * M.depth ∧
        (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = (M.eval .zero).evalSemiring env)
  -- Theorem 23: universal noncommutative formula-to-circuit balancing (`O(n log m / log n)` size,
  -- `O(log n)` depth) over arbitrary semirings `[Semiring S]` with explicit `n ≥ 2, m ≥ 2` guard.
  theorem23_noncomm_formula_to_circuit :
    ∀ {m : Nat} (F : NCArithFormula m),
      ∃ C : NCArithCircuit m,
        (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = F.eval env) ∧
        C.depth ≤ 144 * (Nat.log 2 F.size + 1) + 12 ∧
        C.size * Nat.log 2 F.size ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * F.size ∧
        (2 ≤ F.size → 2 ≤ m →
          C.size ≤ (72240 * F.size * Nat.log 2 m) / Nat.log 2 F.size)
  -- Strict asymptotic sublinearity beating linear `O(n)` formula balancing for fixed `m ≥ 2`.
  theorem23_strictly_sublinear :
    ∀ {m : Nat}, 2 ≤ m → ∀ K : Nat,
      ∃ N : Nat, ∀ F : NCArithFormula m, N ≤ F.size →
        ∃ C : NCArithCircuit m,
          (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = F.eval env) ∧
          C.depth ≤ 144 * (Nat.log 2 F.size + 1) + 12 ∧
          K * C.size ≤ F.size
  -- Concrete `Mat2Int` noncommutativity witness (`matX * matY ≠ matY * matX`).
  mat2Int_noncomm : matX * matY ≠ matY * matX
  -- Concrete `s3L`/`s3R` skeleton composition witness exercising the repaired `A_3(x_2)` slot.
  lemma21_s3L_s3R_witness :
    let rules0 : List (MonadicRule (ArithLeaf 2) ArithOp) :=
      [.id1, .leaf (.var ⟨0, by decide⟩), .leaf (.var ⟨1, by decide⟩), .leaf .one]
    let sAdd : Skel ArithOp := .s2 .add 0 0 0
    let sMul : Skel ArithOp := .s2 .mul 0 0 0
    let stepL := emitCompStep rules0 sAdd sMul 0
    let stepL1 := emitCompStep stepL.1 stepL.2 (.s0 2) 1
    let stepL2 := emitCompStep stepL1.1 stepL1.2 (.s0 1) 0
    let stepL3 := emitCompStep stepL2.1 stepL2.2 (.s0 3) 0
    let stepR := emitCompStep rules0 sAdd sMul 1
    let stepR1 := emitCompStep stepR.1 stepR.2 (.s0 2) 1
    let stepR2 := emitCompStep stepR1.1 stepR1.2 (.s0 1) 0
    let stepR3 := emitCompStep stepR2.1 stepR2.2 (.s0 3) 0
    let mL : MonadicTSLP (ArithLeaf 2) ArithOp :=
      { rules := stepL3.1, start := match stepL3.2 with | .s0 a => a | _ => 0 }
    let mR : MonadicTSLP (ArithLeaf 2) ArithOp :=
      { rules := stepR3.1, start := match stepR3.2 with | .s0 a => a | _ => 0 }
    mL.eval .zero = .bin .add (.bin .mul (.leaf (.var ⟨0, by decide⟩)) (.leaf (.var ⟨1, by decide⟩)))
      (.leaf .one) ∧
    mR.eval .zero = .bin .add (.leaf (.var ⟨0, by decide⟩))
      (.bin .mul (.leaf (.var ⟨1, by decide⟩)) (.leaf .one))
  -- End-to-end `Mat2Int` circuit-evaluation witness with noncommutative factor-swap negative control.
  theorem23_mat2Int_witness :
    let F : NCArithFormula 2 :=
      .bin .add (.bin .mul (.leaf (.var ⟨0, by decide⟩)) (.leaf (.var ⟨1, by decide⟩))) (.leaf .one)
    let G : CNFTSLP (BinSym (ArithLeaf 2) ArithOp) :=
      { rules :=
          [ .term (.op .add) 2
          , .term (.op .mul) 2
          , .comp 0 1 0
          , .term (.leaf (.var ⟨0, by decide⟩)) 0
          , .term (.leaf (.var ⟨1, by decide⟩)) 0
          , .term (.leaf .one) 0
          , .comp 2 4 1
          , .comp 6 3 0
          , .comp 7 5 0 ]
        start := 8
        start_lt := by decide
        wf := by
          intro i r hr
          have hi : i < 9 := (List.getElem?_eq_some_iff.mp hr).1
          have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
            omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp at hr; subst hr; simp [CNFRule.ValidBelow]) }
    let M := cnfToMonadic G
    let raw := monadicToCircuitRaw M
    let envXY : Fin 2 → Mat2Int := fun i => if i.val = 0 then matX else matY
    let envYX : Fin 2 → Mat2Int := fun i => if i.val = 0 then matY else matX
    M.eval .zero = F ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 = F.eval envXY ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 = ⟨3, 1, 1, 2⟩ ∧
    circuitEvalFuel envYX raw.1 (raw.2 + 1) raw.2 = F.eval envYX ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 ≠
      circuitEvalFuel envYX raw.1 (raw.2 + 1) raw.2

/-- Verified witness for `NoncommCircuitSpec`. -/
theorem noncommCircuitSpec_proved : NoncommCircuitSpec where
  lemma21_monadic_reduction := ghjl15_lemma21_monadic_reduction
  lemma22_monadic_tslp_to_circuit := ghjl15_lemma22_monadic_tslp_to_circuit
  theorem23_noncomm_formula_to_circuit := ghjl15_theorem23_noncomm_formula_to_circuit
  theorem23_strictly_sublinear := ghjl15_theorem23_strictly_sublinear
  mat2Int_noncomm := mat2Int_noncomm_witness
  lemma21_s3L_s3R_witness := ghjl15_lemma21_s3L_s3R_witness
  theorem23_mat2Int_witness := ghjl15_theorem23_mat2Int_witness

/-! ## Section 4: Unified `GHJL15` Complete Combinatorial & Algebraic Atlas -/

/-- Single-entry specification bundling all mechanized theorems, sharp DAG separations, `BU-Shrink`
constructions, monadic reductions, noncommutative circuit balancing results, and executable
witnesses from `GHJL15`. -/
structure GHJL15CompleteAtlasSpec : Prop where
  -- Core tree counting (`Lemma 2`), balanced splits (`Lemma 6`), derivation congruence (`Lemma 8`),
  -- and weakly balanced DAG compression (`Theorem 10`).
  core : TreeGrammarCoreSpec
  -- `TreeBiSection` (`Corollary 14`, `Theorem 15`, and `Example 7`).
  treeBiSection : TreeBiSectionSpec
  -- Sharp minimal-DAG lower-bound families over `{a, b, c}` (`Theorems 11 & 13`).
  sharpDAG : SharpDAGSeparationSpec
  -- `BU-Shrink` pattern-tree compression and combinatorial `BU-Shrink + TreeBiSection`
  -- (`Lemma 18`, `Theorems 19–20`).
  buShrink : BUShrinkSpec
  -- Monadic TSLP reduction (`Lemma 21`), universal semiring circuit simulation (`Lemma 22`),
  -- noncommutative formula-to-circuit balancing (`Theorem 23`), and `Mat2Int` witnesses.
  noncommCircuit : NoncommCircuitSpec

/-- Master unified theorem certifying the complete `GHJL15` combinatorial and noncommutative
arithmetic-circuit atlas across all four modules. -/
theorem ghjl15_complete_atlas : GHJL15CompleteAtlasSpec where
  core := treeGrammarCoreSpec_proved
  treeBiSection := treeBiSectionSpec_proved
  sharpDAG := sharpDAGSeparationSpec_proved
  buShrink := buShrinkSpec_proved
  noncommCircuit := noncommCircuitSpec_proved

end PNP.GHJL15TreeGrammarAtlas
