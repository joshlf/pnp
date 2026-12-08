/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticReadOnceNBPRectangleCore
import PNP.CEMPTernarySemantic1NBPLowerBound
import PNP.EMPFourInvertibleTreeEval1NBPLB
import PNP.TreeEvalCatalyticSpace
import PNP.WilliamsCompGraphToTreeEvalCore
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Atlas of Semantic `1-NBP` Lower Bounds, Binary Evasion, Catalytic `TreeEval` & Barriers

This module synthesizes the branching-program, `TreeEval`, catalytic-space, and barrier
formalizations across four components:

1. **CEMP '16 Alphabet Dichotomy (`Section 1`, `doi:10.4230/LIPIcs.ICALP.2016.36`):**
   Contrasts the polynomial `≤ (2 * m)^2 + 3`-vertex binary (`|D| = 2`) semantic `1-NBP`
   for middle Hamming weight (`cemp16_binary_bottleneck_evasion`, explicitly violating syntactic
   variable disjointness at `hwMid`) against the unconditional `2^{\Omega(n)}` exponential
   lower bound for ternary (`|D| = 3`) semantic `1-NBP` (`cemp16_ternary_semantic_1nbp_lb`).

2. **EMP '18 `4`-Invertible `TreeEval` Thresholds & Evasion (`Section 2`,
   `doi:10.4230/LIPIcs.CCC.2018.15`):**
   Pairs the mandatory height guard `2 ≤ h` (`empLemma15Guard`, failing `144 ≤ 512` at `h = 1`
   and holding `4608 > 512` at `h = 2`) with the constructive `2 * k + 2` upper bound at
   `h = 1` (`h1_semantic_1nbp_upper_bound`), the `3^h * k + 2` `1`-invertible `sumModTree`
   evasion witness (`sumMod_fourInvertible_evades_exp_lb`), the binary `T_4` `3`-pebble contrast,
   unconditional balanced tree-cut spines (`ternary_tree_balanced_cut_spine`), and the honest
   syntactic / `k`-ary cut lower bounds `(k / (n ^ 26 * Nat.log2 k)) ^ h` parameterized by
   `EMPNoLargeCutRectangle`.

3. **Catalytic `TreeEval` Plasticity & Williams Simulation Bridge (`Section 3`):**
   Connects `GateTree` directly to `TreeEvalTree 3 (Fin k) h` (`evalTree_toTreeEvalTree`) and
   contrasts irreversible `1-NBP` cut bottlenecks against Cook–Mertz `k + 1` catalytic register
   reversibility (`catalytic_beats_pebble_regs`, `catalytic_treeEval_block_simulation`) and
   Williams's computation-graph catalytic evaluation (`williams_catalytic_root_bit`,
   `williamsEval_eq`, `williamsAccepts_eq`).

4. **Peano-Free Complexity Barriers & Isolated `Peano`-Consistent Capstone (`Section 4`):**
   Unifies Relativization, Razborov–Rudich Natural Proofs, Aaronson–Wigderson Algebrization,
   Pich–Krajíček Bounded Arithmetic (`V⁰ ⊊ VTC⁰ ⊆ VNC¹`), and constructive choice-free
   circuit separations completely free of `[FFL.Entailment.Consistent Peano]`, isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
   closing capstone theorem `semantic_1nbp_barriers_capstone`.
-/

set_option autoImplicit false

namespace PNP.SemanticReadOnceBPAndEvasionAtlas

open PNP.SemanticReadOnce
open PNP.CEMPTernarySemantic1NBPLowerBound
open PNP.EMPFourInvertibleTreeEval1NBPLB
open PNP.TreeEvalCatalyticSpace
open PNP.WilliamsCompGraphToTreeEvalCore
open PNP.WilliamsBlockRespectingTMCore (MultiTapeTM Config)
open PNP.RangeAvoidanceAndNktAsymmetry (bitWidth)
open PNP.SATTimeSpaceTradeoff (SpaceBounded)
open PNP.AlgebrizationBarrier
open PNP.OracleComplexityClasses (InNPA InPA)
open PNP.OracleTapeMachine (evalCode)
open PNP.CircuitClosureOracle (bstar)
open PNP.SelfReduciblePSPACE (evalQBF)
open PNP.GrandBarrierSynthesis
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: CEMP '16 `|D| = 2` Evasion vs. `|D| = 3` Exponential Lower Bound -/

/-- **CEMP '16 Binary Evasion vs. Ternary Exponential Dichotomy (`cemp16_binary_vs_ternary_dichotomy`):**
1. Over `|D| = 2`, for every `1 ≤ m` (`n = 2 * m`), `hwPhaseSplitNBP n m` uses at most
   `n^2 + 3` vertices under strong semantic read-once (`IsSemanticReadOnceAllReachable`) while
   funneling at least `2^n / (n + 1)` accepting inputs through `hwMid n m` with size-`1` fixed-`S`
   rectangles and `VarsPre = VarsSuf = Finset.univ`.
2. Over `|D| = 3`, every weak semantic read-once branching program (`IsSemanticReadOnceAccept`)
   solving `hardTernaryFn n` has size at least `2 ^ (n / 1020000)` unconditionally (and at least
   `2 ^ (n / 2000)` for `n ≥ 1020000`). -/
theorem cemp16_binary_vs_ternary_dichotomy :
    (∀ {m : Nat}, 1 ≤ m →
      let n := 2 * m
      let P := hwPhaseSplitNBP n m
      let mid := hwMid n m
      P.numVertices ≤ n ^ 2 + 3 ∧
      IsSemanticReadOnceAllReachable P ∧
      Accepts P (fun x => decide (hammingWeight x = m)) ∧
      VarsPre P mid = Finset.univ ∧
      VarsSuf P mid = Finset.univ ∧
      2 ^ n ≤ (n + 1) * (Finset.univ.filter fun x : Fin n → Fin 2 => hammingWeight x = m).card ∧
      (∀ S : Finset (Fin n), S.card = m →
        (∀ a ∈ PrefixAccepts P mid S, a = fun _ => 1) ∧
        (∀ b ∈ SuffixAccepts P mid (Finset.univ \ S), b = fun _ => 0))) ∧
    (∀ (n : Nat) {P : SemanticNBP n 3},
      Accepts P (hardTernaryFn n) → IsSemanticReadOnceAccept P →
      2 ^ (n / 1020000) ≤ P.numVertices) ∧
    (∀ {n : Nat} {P : SemanticNBP n 3},
      1020000 ≤ n → Accepts P (hardTernaryFn n) → IsSemanticReadOnceAccept P →
      2 ^ (n / 2000) ≤ P.numVertices) := by
  refine ⟨fun {m} hm => ?_, fun n {_} ha hs => cemp16_ternary_semantic_1nbp_lb n ha hs,
    fun hn ha hs => cemp16_ternary_semantic_1nbp_lb_large hn ha hs⟩
  have h := cemp16_binary_bottleneck_evasion hm
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **Semantic vs. Syntactic Separation at `|D| = 2` (`cemp16_semantic_vs_syntactic_gap`):**
For every `1 ≤ m`, `hwPhaseSplitNBP (2 * m) m` is strongly semantic read-once
(`IsSemanticReadOnceAllReachable`) of size `≤ (2 * m)^2 + 3`, yet strictly fails
`IsSyntacticReadOnce` because `VarsPre` and `VarsSuf` both cover `Finset.univ` at `hwMid`. -/
theorem cemp16_semantic_vs_syntactic_gap {m : Nat} (hm : 1 ≤ m) :
    let P := hwPhaseSplitNBP (2 * m) m
    P.numVertices ≤ (2 * m) ^ 2 + 3 ∧
    IsSemanticReadOnceAllReachable P ∧
    ¬ IsSyntacticReadOnce P := by
  intro P
  have h := cemp16_binary_bottleneck_evasion hm
  refine ⟨h.1, h.2.1, fun hsyn => ?_⟩
  have hdisj := varsPre_disjoint_varsSuf hsyn (hwMid (2 * m) m)
  rw [h.2.2.2.1, h.2.2.2.2.1] at hdisj
  have hmem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ (Finset.univ : Finset (Fin (2 * m))) :=
    Finset.mem_univ _
  exact Finset.disjoint_left.mp hdisj hmem hmem

/-! ## Section 2: EMP '18 `4`-Invertible `TreeEval` Thresholds, Counterexamples & Bounds -/

/-- **EMP '18 Height Threshold & `h = 1` Upper-Bound Contrast (`emp18_height_threshold_contrast`):**
1. The EMP '18 Lemma 15 numerical guard `512 < 2^(4h) * (9h)` FAILS at `h = 1` (`144 ≤ 512`) and
   HOLDS for all `2 ≤ h` (`4608 > 512` at `h = 2`);
2. At `h = 1` (`3` leaves, `1` gate), EVERY gate `F : Fin k → Fin k → Fin k → Fin k` admits an
   explicit `2 * k + 2`-vertex syntactic/semantic `1-NBP`. -/
theorem emp18_height_threshold_contrast :
    ¬ empLemma15Guard 1 ∧
    (∀ {h : Nat}, 2 ≤ h → empLemma15Guard h) ∧
    (∀ {k : Nat} (F : Fin k → Fin k → Fin k → Fin k) (target : Fin k),
      let P := h1GateNBP F target
      P.numVertices = 2 * k + 2 ∧
      IsSyntacticReadOnce P ∧
      IsSemanticReadOnceAccept P ∧
      Accepts P (fun x : Fin 3 → Fin k => decide (F (x 0) (x 1) (x 2) = target))) :=
  ⟨empLemma15Guard_false_at_one, fun hh => empLemma15Guard_of_two_le hh,
    fun F target => h1_semantic_1nbp_upper_bound F target⟩

/-- **`4`-Invertibility Families, `sumMod` Evasion, Binary `T_4`, and Balanced Spines
(`emp18_four_invertible_necessary_vs_sufficient_evasion`):**
1. Explicit `2`-invertible prime-field quadratic gates `quadFieldGate` satisfy `IsFourInvertible`
   and yield `4`-bounded coordinate fibers (`fourInvertible_fiber_bound`);
2. Modular sum `sumModTree k hk h` is `1`-invertible (`IsFourInvertible`) at every internal gate yet
   still admits an explicit `3^h * k + 2`-vertex syntactic/semantic `1-NBP`
   (`sumMod_fourInvertible_evades_exp_lb`), proving `4`-invertibility alone does not suffice
   without `EMPNoLargeCutRectangle`;
3. Binary `T_4` (`TreeEvalTree 2 (Fin k) 3`) evaluates cleanly in `≤ 4` pebbles (`binary_t4_three_pebble_contrast`);
4. Every monotone `3^h`-leaf walk produces an unconditional `IsBalancedCut` spine
   (`ternary_tree_balanced_cut_spine`). -/
theorem emp18_four_invertible_necessary_vs_sufficient_evasion :
    (∀ (m : Nat), AlgebrizationBarrier.IsPrimeModulus (m + 1) →
      ∀ (α β γ : ZMod (m + 1)), IsFourInvertible (quadFieldGate m α β γ)) ∧
    (∀ {k : Nat} {F : Fin k → Fin k → Fin k → Fin k},
      IsFourInvertible F → ∀ a b y : Fin k,
      (Finset.univ.filter fun c : Fin k => F a b c = y).card ≤ 4) ∧
    (∀ (k h : Nat) (hk : 1 ≤ k) (target : Fin k),
      (sumModTree k hk h).IsFourInvertibleTree ∧
      ∃ P : SemanticNBP (3 ^ h) k,
        P.numVertices = 3 ^ h * k + 2 ∧ IsSyntacticReadOnce P ∧ IsSemanticReadOnceAccept P ∧
        Accepts P (fun x : Fin (3 ^ h) → Fin k =>
          decide (evalGateTree (sumModTree k hk h) (fun l => x (leafIdxEquiv h l)) = target))) ∧
    (∀ {k : Nat} (T : TreeEvalTree 2 (Fin k) 3),
      (pebbleRun T ⟨[], 0⟩).regs = [evalTree T] ∧ (pebbleRun T ⟨[], 0⟩).maxRegs ≤ 4) ∧
    (∀ (h : Nat), 1 ≤ h → ∀ (M : Nat) (S : Nat → Finset (LeafIdx h)),
      S 0 = ∅ → S M = Finset.univ →
      (∀ t < M, S t ⊆ S (t + 1) ∧ (S (t + 1) \ S t).card ≤ 1) →
      ∃ t ≤ M, IsBalancedCut (S t)) :=
  ⟨quadFieldGate_isFourInvertible, fun hF => fourInvertible_fiber_bound hF,
    sumMod_fourInvertible_evades_exp_lb, fun T => binary_t4_three_pebble_contrast T,
    ternary_tree_balanced_cut_spine⟩

/-- **EMP '18 `(k / (n^{26} * log_2 k))^h` TreeEval `1-NBP` Lower Bounds
(`emp18_treeEval_rectangle_lower_bounds`):**
Preserves `(n ^ 26 * Nat.log2 k) ^ h` inside the `^ h` exponent (`empTreeEvalLB_mul_denom_le`),
proves `1 ≤ R` whenever an accepting leaf input exists (`empNoLargeCutRectangle_pos_of_accepting`),
and packages both the syntactic `1-NBP` bound (`emp18_syntactic_1nbp_treeEval_lb`) and the
`k`-ary semantic `1-NBP` bound (`emp18_semantic_1nbp_k_ary_lb`) under `2 ≤ h` and
`EMPNoLargeCutRectangle`. -/
theorem emp18_treeEval_rectangle_lower_bounds :
    (∀ (k n h : Nat), empTreeEvalLB k n h * (n ^ 26 * Nat.log2 k) ^ h ≤ k ^ h) ∧
    (∀ {k h R : Nat}, 1 ≤ h → ∀ {T : GateTree k h} {target : Fin k},
      EMPNoLargeCutRectangle T target R →
      (∃ x : LeafIdx h → Fin k, evalGateTree T x = target) → 1 ≤ R) ∧
    (∀ {k n h R : Nat}, 2 ≤ h → ∀ (T : GateTree k h), T.IsFourInvertibleTree →
      ∀ (target : Fin k), EMPNoLargeCutRectangle T target R →
      (∃ x : LeafIdx h → Fin k, evalGateTree T x = target) →
      ∀ {P : SemanticNBP (3 ^ h) k},
      Accepts P (fun x => decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)) →
      IsSyntacticReadOnce P → (∀ x p, AcceptsPath P x p → p.length = 3 ^ h) →
      empTreeEvalLB k n h * R ≤
        (Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
          evalGateTree T (fun l => x (leafIdxEquiv h l)) = target).card →
      empLemma15Guard h ∧ empTreeEvalLB k n h ≤ P.numVertices) ∧
    (∀ {k n h R : Nat}, 2 ≤ h → ∀ (T : GateTree k h), T.IsFourInvertibleTree →
      ∀ (target : Fin k), EMPNoLargeCutRectangle T target R →
      (∃ x : LeafIdx h → Fin k, evalGateTree T x = target) →
      ∀ {P : SemanticNBP (3 ^ h) k},
      Accepts P (fun x => decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)) →
      IsSemanticReadOnceAccept P → (∀ x p, AcceptsPath P x p → p.length = 3 ^ h) →
      empTreeEvalLB k n h * R ≤
        (Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
          evalGateTree T (fun l => x (leafIdxEquiv h l)) = target).card →
      empLemma15Guard h ∧ empTreeEvalLB k n h / 2 ^ (3 ^ h) ≤ P.numVertices) :=
  ⟨empTreeEvalLB_mul_denom_le,
    fun {_ _ _} hh {_ _} hnb hex => empNoLargeCutRectangle_pos_of_accepting hh hnb hex,
    fun {_ _ _ _} hh T h4inv target hnb hex {_} hacc hsyn hall hmargin =>
      emp18_syntactic_1nbp_treeEval_lb hh T h4inv target hnb hex hacc hsyn hall hmargin,
    fun {_ _ _ _} hh T h4inv target hnb hex {_} hacc hsem hall hmargin =>
      emp18_semantic_1nbp_k_ary_lb hh T h4inv target hnb hex hacc hsem hall hmargin⟩

/-! ## Section 3: Catalytic `TreeEval` Plasticity & Williams Computation-Graph Bridge -/

/-- **Catalytic `TreeEval` Plasticity vs. Irreversible `1-NBP` Cut Bottlenecks
(`treeEval_catalytic_vs_semantic_readOnce_bridge`):**
Contrasts monotone/read-once `1-NBP` branching bounds against Cook–Mertz reversible catalytic
storage reuse:
1. Exact translation `evalTree_toTreeEvalTree` from ternary `GateTree k h` to `TreeEvalTree 3`;
2. `catalytic_beats_pebble_regs`: for ternary fan-in `k = 3` and every `2 ≤ d` (matching
   `empLemma15Guard d`)—or any `(2 ≤ k ∧ 3 ≤ d) ∨ (3 ≤ k ∧ 2 ≤ d)`—Cook–Mertz catalytic
   `TreeEval` uses strictly fewer registers (`k + 1`) than clean pebbling (`d * (k - 1) + 1`),
   and bit-level compression `catalytic_beats_pebble_bits` beats clean pebbling bits;
3. `catalytic_treeEval_block_simulation` and `williams_catalytic_root_bit` / `williamsEval_eq` /
   `williamsAccepts_eq` turn `TreeEval` into sublinear-space reversible simulation of
   `BinaryMachine.Program` and `MultiTapeTM` runs. -/
theorem treeEval_catalytic_vs_semantic_readOnce_bridge :
    (∀ {k h : Nat} (T : GateTree k h) (x : LeafIdx h → Fin k),
      evalTree (toTreeEvalTree T x) = evalGateTree T x) ∧
    (∀ (k d : Nat), (2 ≤ k ∧ 3 ≤ d) ∨ (3 ≤ k ∧ 2 ≤ d) →
      catPolyRegCount k < pebbleRegs k d) ∧
    (∀ (d : Nat), 2 ≤ d → catPolyRegCount 3 < pebbleRegs 3 d ∧ empLemma15Guard d) ∧
    (∀ (k d b p : Nat), catFrameBits (k * b) (k * b) + 1 ≤ (k - 1) * b →
      b + (k * b) * bitWidth (p - 1) < d + b →
      catBitDecompTotalBits k d b p < pebbleCleanBits k d b) ∧
    (∀ (p : BinaryMachine.Program) (S k d L q : Nat) (hk : 1 ≤ k)
      (cs : Fin (k ^ d + 1) → BinaryMachine.Config),
      (∀ j, (cs j).1 ≤ p.length) → (∀ j, SpaceBounded S (cs j)) →
      ∀ (hq : TreeEvalCatalyticSpace.IsPrimeModulus q)
        (hDq : k * blockSummaryBits p.length S < q),
      let b := blockSummaryBits p.length S
      let Lring := primeFieldLagrange q (k * b) hq hDq
      let Tbit := blockCheckBitTree p S k d L hk cs
      let prog := compileCatRoot Lring (bitTreeCoordToPolyTree Lring.toCatRing Tbit
        ⟨0, by dsimp only [b]; unfold blockSummaryBits; omega⟩)
      CatComputesAndRestores Lring.toCatRing prog
        (if (evalTree (blockCheckTree p S k d L hk cs)).valid
          then Lring.one else Lring.zero)) ∧
    (∀ {k : Nat} {Q Γ : Type} [Fintype Q] [Fintype Γ]
      (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : Nat} (hb : 0 < b),
      (∀ r, c₀.head r = 0) → ∀ {B : Nat}, 1 ≤ B →
      williamsEval M c₀ hb B = (M.run c₀ (B * b)).state) ∧
    (∀ {k : Nat} {Q Γ : Type} [Fintype Q] [Fintype Γ]
      (M : MultiTapeTM k Q Γ) (acc : Q → Bool) (x : List Γ) {b : Nat} (hb : 0 < b)
      {T : Nat}, 1 ≤ T → M.Halted (M.run (M.initConfig x) T) →
      williamsAccepts M acc x hb T = acc (M.run (M.initConfig x) T).state) :=
  ⟨fun T x => evalTree_toTreeEvalTree T x,
    catalytic_beats_pebble_regs,
    fun d hd => ⟨catalytic_beats_pebble_regs 3 d (Or.inr ⟨by decide, hd⟩),
      empLemma15Guard_of_two_le hd⟩,
    catalytic_beats_pebble_bits,
    fun p S k d L q hk cs hpc hsb hq hDq =>
      (catalytic_treeEval_block_simulation p S k d L q hk cs hpc hsb hq hDq).1,
    by intro _ _ _ _ _ M c₀ _ hb hc₀ _ hB; exact williamsEval_eq M c₀ hb hc₀ hB,
    by intro _ _ _ _ _ M acc x _ hb _ hT hhalt; exact williamsAccepts_eq M acc x hb hT hhalt⟩

/-! ## Section 4: Peano-Free Complexity Barriers & Isolated `Peano`-Consistent Capstone -/

/-- **Peano-Free Synthesis of All Four Complexity Barriers (`peano_free_complexity_barriers_synthesis`):**
Completely independent of `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, unites:
1. **Baker–Gill–Solovay Relativization:** `bstar` collapse, `sepOracle` separation, and uniform
   oracle-solver impossibility (`three_barriers_p_vs_np_synthesis.1`);
2. **Razborov–Rudich Natural Proofs:** PRF barrier vs. anti-largeness (`isFirstHardProp`) and
   non-extensional tableau compilation (`three_barriers_p_vs_np_synthesis.2`);
3. **Aaronson–Wigderson Algebrization:** Sumcheck, Shamir QBF, algebraic extension collapse and
   bidirectional separation (`three_barriers_p_vs_np_synthesis.3`);
4. **Pich–Krajíček Bounded Arithmetic:** `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing separations, unconditional
   `V⁰` circuit-LB unprovability, and `VTC⁰`/`VNC¹` collapse
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`);
5. **Constructive Choice-Free Separations:** Active-variable SAT equivalence and constructive
   Shannon `P/poly` lower bound (`unconditional_constructive_separations_choice_free`). -/
theorem peano_free_complexity_barriers_synthesis :
    ((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool, InNPA A L → InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {p : Nat}, AlgebrizationBarrier.IsPrimeModulus p →
        ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
          (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
            (honestSumcheckProver p (mleExt p A)) r = true) ∧
          (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
            ((allFieldPoints p n).filter fun r =>
              sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
      (∀ (p : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length),
        arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f)) ∧
      (∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    ((∀ {n : Nat} (f : FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨three_barriers_p_vs_np_synthesis.1,
   three_barriers_p_vs_np_synthesis.2.1,
   three_barriers_p_vs_np_synthesis.2.2,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   ⟨fun f => unconditional_constructive_separations_choice_free.1 f,
    unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Capstone (`semantic_1nbp_barriers_capstone`):**
The SOLE theorem in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
combines the CEMP '16 `|D| = 2` evasion vs. `|D| = 3` exponential dichotomy, EMP '18 `2 ≤ h`
thresholds and `(k / (n^{26} * log_2 k))^h` bounds, catalytic `TreeEval` plasticity, the
`Peano`-free four-barrier synthesis, and the `Peano`-consistent non-extensional counterexample &
four-barrier escape synthesis (`three_barriers_with_nonextensional_counterexample`,
`four_barrier_and_escape_route_synthesis`). -/
theorem semantic_1nbp_barriers_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {m : Nat}, 1 ≤ m →
      (hwPhaseSplitNBP (2 * m) m).numVertices ≤ (2 * m) ^ 2 + 3) ∧
    (∀ (n : Nat) {P : SemanticNBP n 3},
      Accepts P (hardTernaryFn n) → IsSemanticReadOnceAccept P →
      2 ^ (n / 1020000) ≤ P.numVertices) ∧
    (¬ empLemma15Guard 1 ∧ (∀ {h : Nat}, 2 ≤ h → empLemma15Guard h)) ∧
    (∀ (k n h : Nat), empTreeEvalLB k n h * (n ^ 26 * Nat.log2 k) ^ h ≤ k ^ h) ∧
    (∀ (d : Nat), 2 ≤ d → catPolyRegCount 3 < pebbleRegs 3 d ∧ empLemma15Guard d) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) :=
  ⟨fun hm => (cemp16_binary_vs_ternary_dichotomy.1 hm).1,
   cemp16_binary_vs_ternary_dichotomy.2.1,
   ⟨emp18_height_threshold_contrast.1, emp18_height_threshold_contrast.2.1⟩,
   emp18_treeEval_rectangle_lower_bounds.1,
   treeEval_catalytic_vs_semantic_readOnce_bridge.2.2.1,
   four_barrier_and_escape_route_synthesis.2.1.1,
   three_barriers_with_nonextensional_counterexample.2.2.2.1,
   three_barriers_with_nonextensional_counterexample.2.2.2.2⟩

end PNP.SemanticReadOnceBPAndEvasionAtlas
