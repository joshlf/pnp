/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJ09AutomataPolyBridgeCore
import PNP.AJ09HadamardNC2AndSearchCore
import PNP.AJ09MonotoneProp2Core
import PNP.AJ09MonomialIdealCore
import PNP.AJ09NFADichotomyCore
import PNP.CS63DyckAndCFGCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem

/-!
# Acyclic CNF Grammars, Monotone Hadamard Separations, Monomial Ideals, and NFA Dichotomies

This module completes the core formalization of V. Arvind and Pushkar S. Joglekar,
*Arithmetic Circuit Size, Identity Testing, and Finite Automata* (*FCT* 2009 / *ECCC* `TR09-026`,
2009), covering Sections 3–5:

1. **Acyclic CNF CFGs ↔ Monotone Circuits (`Section 1`, Definition 5, Proposition 2):**
   - Defines `IsAcyclicCNF` on `CS63DyckAndCFGCore.CNFGrammar`, constructs a topological rank
     via transitive-reachability cardinality, compiles any monotone `NCCircuit ℚ n` into an
     acyclic pre-CFG of size `O(s)` and a start-separated acyclic `CNFGrammar` with `≤ s`
     nonterminals generating `mon(C.evalOut)`, and compiles any acyclic `CNFGrammar` back into a
     monotone `NCCircuit ℚ n` of size `O(size(G))` whose coefficients count CNF derivation trees.
2. **Exponential Monotone Hadamard Separation (`Section 2`, Theorem 10):**
   - Formalizes `L₁ = {z w w^R}`, `L₂ = {w w^R z}` (`|z| = |w| = n`), explicit `O(n²)` monotone
     circuits `circL1` and `circL2`, `L₁ ∩ L₂ = {w w^R w}`, and the repaired `n + 1` / `2n + 1`
     cross-substitution lower bound `n^n / (2n + 1) ≤ C.size` (and `≤ G.binRules.length`),
     together with explicit `n = 4, k = 2` and `n = 4, k = 5` counterexamples explaining why
     literal single-nonterminal uniqueness fails.
3. **Monomial Ideals, Inline `[AC75]` Substring DFA, `Perm_n`, and `Cor 2`
   (`Section 3`, Definition 6, Theorem 13, Theorem 15, repaired Corollary 2):**
   - Defines `InMonomialIdeal` (proved equivalent to `TwoSidedIdeal.span`), constructs the
     inline `[AC75]` substring-matching DFA `idealSubstringDFA` with `≤ 1 + ∑ |m_i|` states,
     proves deterministic PIT over arbitrary fields (`razShpilkaZeroTest`) and monotone `ℚ≥0`
     all-ones evaluation (with a `ZMod 2` negative control), formalizes `Perm_n = F (mod I)`
     commutatively (`Theorem 15`), and proves the repaired `2^n ≤ B(P) · (1 + r · n)` lower
     bound (`Corollary 2`).
4. **NFA Quotienting vs. Intersection Dichotomy (`Section 4`, Theorems 16, 17, 19):**
   - Expresses `ncPerm_n` as an `O(n²)` formula modulo a `3n`-state (`O(n³)`) NFA (`Theorem 16`),
     proves `ncPerm_n = f (div A)` forces `2^n ≤ (n + 1) · B(f) · |Q_A|` over `ℚ` (`Theorem 17`),
     and gives deterministic poly-time and `NC²` identity tests for `P (div A) = 0` over `ℚ`
     via the NFA path-counting ABP `nfaCountHomogABP` (plus a `ZMod 2` `a_m = 2` negative control,
     `Theorem 19`).
-/

set_option autoImplicit false

namespace PNP.AJ09MonotoneCFGAndIdealCore

open scoped BigOperators
open Matrix
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.AJ09AutomataPolyBridgeCore
open PNP.AJ09HadamardNC2AndSearchCore

open PNP.AJ09MonotoneProp2Core
open PNP.AJ09MonomialIdealCore
open PNP.AJ09NFADichotomyCore

export PNP.AJ09MonotoneProp2Core (circEvalPointGateAux circEvalPoint evalNCPolyAlg_evalGate
  evalNCPolyAlg_evalOut monotone_ncCoeff_gate_nonneg monotone_ncCoeff_nonneg
  nonneg_evalNCPolyAlg_ones_eq_zero_iff monotone_evalPoint_ones_eq_zero_iff CNFDepEdge IsAcyclicCNF
  cnfRank cnfRank_lt_of_binRule cnfRank_lt_card RawGate RawGate.wf RawGate.mono RawCircWF RawCircMono
  rawCircWF_nil rawCircWF_cons rawCircMono_cons evalRawGate evalRawGate_cons_lt evalRawGate_suffix
  evalRawGate_cons_self_const evalRawGate_cons_self_var evalRawGate_cons_self_add
  evalRawGate_cons_self_mul rawToNCCircuit rawToNCCircuit_evalGate rawToNCCircuit_evalOut
  rawToNCCircuit_monotone circuitGateNullable circuitGateNullable_iff circuitToAcyclicPreCFG
  circuitToAcyclicPreCFG_size_le circuitToAcyclicPreCFG_topological circuitToAcyclicPreCFG_generates_iff
  circuitUnitReach circuitUnitReach_le circuitToAcyclicCNF circuitToAcyclicCNF_binRules_lt
  circuitToAcyclicCNF_wellFormed circuitToAcyclicCNF_nonempty_generates_iff
  prop2_monotone_circuit_to_acyclic_cfg cnfTreeCount cnfTotalTreeCount cnfTreeCount_pos_iff_generates
  addGateListAux addGateListAux_suffix addGateListAux_size addGateListAux_out_lt addGateListAux_wf
  addGateListAux_mono addGateListAux_eval addGateList addGateList_suffix addGateList_size
  addGateList_out_lt addGateList_wf addGateList_mono addGateList_eval initBaseRawCirc
  initBaseRawCirc_size initBaseRawCirc_wf initBaseRawCirc_mono initBaseRawCirc_suffix
  initBaseRawCirc_eval_zero initBaseRawCirc_eval_one initBaseRawCirc_eval_var cnfToMonotoneCircuit
  cnfToMonotoneCircuit_evalOut_ncCoeff prop2_acyclic_cnf_to_monotone_circuit)

export PNP.AJ09MonomialIdealCore (HasMonomialInfix InMonomialIdeal ModMonomialIdealEq
  modMonomialIdealEq_iff_sub_inMonomialIdeal inMonomialIdealTwoSided monomialGeneratorSet
  inMonomialIdeal_iff_mem_twoSidedIdeal hasPrefixBool hasPrefixBool_iff hasInfixBool
  hasInfixBool_iff hasInfixAny hasInfixAny_iff acPrefixTailRaw acPrefixTail acPrefixes
  acPrefixes_nodup acPrefixes_length_pos acPrefixes_length_le nil_mem_acPrefixes
  take_succ_mem_acPrefixes mem_acPrefixes_spec dropLast_mem_acPrefixes longestACPrefix
  longestACPrefix_mem longestACPrefix_suffix longestACPrefix_max listFinIdx listFinIdx_spec
  acStepWord acStepWord_mem idealSubstringDFA idealSubstringDFA_accepts_iff
  inMonomialIdeal_iff_polyModDFA_eq_zero modMonomialIdealEq_iff_polyModDFA_eq
  thm13_ncabp_ideal_zero_test_iff abpIdealZeroTestCounted thm13_ncabp_ideal_opCount_le
  thm13_formula_ideal_zero_test_iff thm13_monotone_rat_ideal_zero_test_iff
  thm13_zmod2_negative_control permRowProdFormula permRowProdFormula_size_le commPermIdealGens
  commPermIdealGens_length_le commPermIdeal thm15_comm_perm_mod_ideal gensDegLe
  hasMonomialInfix_gensDegLe_iff acPrefixes_gensDegLe_length_le cor2_monomial_ideal_perm_congr_lb
  cor2_monomial_ideal_perm_abp_lb cor2_unguarded_congr_counterexample)

export PNP.AJ09NFADichotomyCore (vCol vCol_matVarIdx nextRepeatCnt two_le_nextRepeatCnt_add
  permColRepeatNFA permColRepeatNFA_card_states permColRepeatNFA_accepts_iff
  permRowProdFormula_evalFormal_eq_sum_fn thm16_perm_eq_formula_mod_nfa nfaReachCount nfaAcceptCount
  nfaReachCount_pos_iff nfaAcceptCount_pos_iff nfaReachCount_append nfaCountHomogABP
  ncCoeff_nfaCountHomogABP nfaStepMat nfaCountABP nfaCountABP_totalSize evalWordCoeff_nfaCountABP
  ncCoeff_nfaCountABP thm17_perm_nfa_div_abp_lb thm17_zmod2_cancellation_counterexample
  nfaDivHadamardABP evalFormal_nfaDivHadamardABP_eq_zero_iff nfaDivZeroTest
  thm19_nfa_div_zero_test_iff nfaDivZeroTestCounted thm19_nfa_div_zero_test_opCount_le
  nfaDivZeroTestNC2Circ nfaDivZeroTestNC2Input thm19_nfa_div_zero_test_nc2_iff
  thm19_nfa_div_zero_test_nc2_depth_le thm19_nfa_div_zero_test_nc2_size_le
  thm19_zmod2_negative_control)


section MonotoneHadamardThm10

/-! ### Section 2: Exponential Monotone Hadamard Separation (`Theorem 10`) -/

/-- Canonical `3n`-letter witness word `w ++ w^R ++ w` for `w : Fin n → Fin n`. -/
def thm10Word (n : Nat) (w : Fin n → Fin n) : List (Fin n) :=
  List.ofFn w ++ (List.ofFn w).reverse ++ List.ofFn w

/-- Language `L₁ = {z w w^R | |z| = |w| = n}` over `Fin n`. -/
def langL1 (n : Nat) (x : List (Fin n)) : Prop :=
  ∃ z w : List (Fin n), z.length = n ∧ w.length = n ∧ x = z ++ w ++ w.reverse

/-- Language `L₂ = {w w^R z | |w| = |z| = n}` over `Fin n`. -/
def langL2 (n : Nat) (x : List (Fin n)) : Prop :=
  ∃ w z : List (Fin n), w.length = n ∧ z.length = n ∧ x = w ++ w.reverse ++ z

/-- Length of `thm10Word n w` is `3 * n`. -/
theorem thm10Word_length (n : Nat) (w : Fin n → Fin n) : (thm10Word n w).length = 3 * n := by
  simp only [thm10Word, List.length_append, List.length_reverse, List.length_ofFn]
  omega

/-- Injection `w ↦ thm10Word n w` on `Fin n → Fin n`. -/
theorem thm10Word_injective (n : Nat) : Function.Injective (thm10Word n) := by
  intro w₁ w₂ hEq
  have h1 := congrArg (List.take n) hEq
  simp only [thm10Word, List.append_assoc, List.take_left' (by simp : (List.ofFn w₁).length = n),
    List.take_left' (by simp : (List.ofFn w₂).length = n)] at h1
  exact List.ofFn_injective h1

/-- `L₁ ∩ L₂ = {w w^R w | |w| = n}`. -/
theorem mem_langL1_inter_langL2_iff {n : Nat} (x : List (Fin n)) :
    (langL1 n x ∧ langL2 n x) ↔ ∃ w : List (Fin n), w.length = n ∧ x = w ++ w.reverse ++ w := by
  constructor
  · rintro ⟨⟨z, u, hz, hu, rfl⟩, ⟨w, y, hw, hy, hEq⟩⟩
    have h1 := congrArg (List.take n) hEq
    have hz_w : z = w := by
      have hl : (z ++ u ++ u.reverse).take n = z := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hr : (w ++ w.reverse ++ y).take n = w := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      rw [hl, hr] at h1
      exact h1
    subst hz_w
    have h2 := congrArg (fun l => (l.drop n).take n) hEq
    have hu_wr : u = z.reverse := by
      have hl : ((z ++ u ++ u.reverse).drop n).take n = u := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by omega), List.nil_append,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hr : ((z ++ z.reverse ++ y).drop n).take n = z.reverse := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by omega), List.nil_append,
          List.take_append_of_le_length (by simp [hw]),
          List.take_of_length_le (by simp [hw])]
      rw [hl, hr] at h2
      exact h2
    have h3 := congrArg (List.drop (2 * n)) hEq
    have hur_y : u.reverse = y := by
      have hl : (z ++ u ++ u.reverse).drop (2 * n) = u.reverse := by
        rw [List.drop_append_of_le_length (by simp [hz, hu]; omega),
          List.drop_of_length_le (by simp [hz, hu]; omega), List.nil_append]
      have hr : (z ++ z.reverse ++ y).drop (2 * n) = y := by
        rw [List.drop_append_of_le_length (by simp [hw]; omega),
          List.drop_of_length_le (by simp [hw]; omega), List.nil_append]
      rw [hl, hr] at h3
      exact h3
    have hy_z : y = z := by
      rw [← hur_y, hu_wr, List.reverse_reverse]
    subst hy_z
    refine ⟨y, hw, ?_⟩
    simp [hu_wr, List.append_assoc]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, w.reverse, hw, by simp [hw], ?_⟩, ⟨w, w, hw, hw, rfl⟩⟩
    simp [List.append_assoc]

/-- Every `thm10Word n w` lies in `L₁ ∩ L₂`. -/
theorem thm10Word_mem_inter (n : Nat) (w : Fin n → Fin n) :
    langL1 n (thm10Word n w) ∧ langL2 n (thm10Word n w) :=
  (mem_langL1_inter_langL2_iff _).mpr ⟨List.ofFn w, by simp, rfl⟩

/-- Any word in `L₁ ∩ L₂` equals `thm10Word n u` for some `u : Fin n → Fin n`. -/
theorem eq_thm10Word_of_inter {n : Nat} {z : List (Fin n)} (hz : langL1 n z ∧ langL2 n z) :
    ∃ u : Fin n → Fin n, z = thm10Word n u := by
  rcases (mem_langL1_inter_langL2_iff z).mp hz with ⟨w, hw, rfl⟩
  refine ⟨fun i => w[i.val]'(by omega), ?_⟩
  have hof : List.ofFn (fun i : Fin n => w[i.val]'(by omega)) = w := by
    apply List.ext_getElem
    · simp [hw]
    · intro j hj₁ hj₂
      simp [List.getElem_ofFn]
  simp only [thm10Word, hof]

/-- First block (`[0, n)`) lookup in `thm10Word n w`. -/
theorem thm10Word_getElem_low {n : Nat} (w : Fin n → Fin n) {j : Nat} (hj : j < n) :
    (thm10Word n w)[j]'(by rw [thm10Word_length]; omega) = w ⟨j, hj⟩ := by
  simp only [thm10Word, List.append_assoc]
  rw [List.getElem_append_left (by simp [hj])]
  simp [List.getElem_ofFn]

/-- Middle block (`[n, 2n)`) lookup in `thm10Word n w`. -/
theorem thm10Word_getElem_mid {n : Nat} (w : Fin n → Fin n) {j : Nat}
    (hj₁ : n ≤ j) (hj₂ : j < 2 * n) :
    (thm10Word n w)[j]'(by rw [thm10Word_length]; omega) = w ⟨2 * n - 1 - j, by omega⟩ := by
  simp only [thm10Word, List.append_assoc]
  rw [List.getElem_append_right (by simp; omega)]
  have hj' : j - (List.ofFn w).length < (List.ofFn w).reverse.length := by simp; omega
  rw [List.getElem_append_left hj']
  rw [List.getElem_reverse]
  simp [List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp
  omega

/-- Third block (`[2n, 3n)`) lookup in `thm10Word n w`. -/
theorem thm10Word_getElem_high {n : Nat} (w : Fin n → Fin n) {j : Nat}
    (hj₁ : 2 * n ≤ j) (hj₂ : j < 3 * n) :
    (thm10Word n w)[j]'(by rw [thm10Word_length]; omega) = w ⟨j - 2 * n, by omega⟩ := by
  simp only [thm10Word]
  rw [List.getElem_append_right (by simp; omega)]
  simp [List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp
  omega

-- Push `k` sequential multiplications of `acc` by `stepGate`.
private def pushPowMul {n : Nat} (stepGate : Nat) :
    Nat → List (RawGate ℚ n) → Nat → List (RawGate ℚ n) × Nat
  | 0, R, acc => (R, acc)
  | k + 1, R, acc =>
      let idx := R.length
      pushPowMul stepGate k (.mul acc stepGate :: R) idx

private theorem pushPowMul_suffix {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (acc : Nat) :
    R <:+ (pushPowMul stepGate k R acc).1 := by
  induction k generalizing R acc with
  | zero => exact List.suffix_refl R
  | succ k ih =>
      exact List.IsSuffix.trans (List.suffix_cons _ _) (ih (.mul acc stepGate :: R) R.length)

private theorem pushPowMul_size {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (acc : Nat) :
    (pushPowMul stepGate k R acc).1.length = R.length + k := by
  induction k generalizing R acc with
  | zero => simp [pushPowMul]
  | succ k ih =>
      dsimp only [pushPowMul]
      rw [ih _ R.length]
      simp [Nat.add_assoc, Nat.add_comm]

private theorem pushPowMul_out_lt {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (acc : Nat) (hacc : acc < R.length) :
    (pushPowMul stepGate k R acc).2 < (pushPowMul stepGate k R acc).1.length := by
  induction k generalizing R acc with
  | zero => exact hacc
  | succ k ih =>
      dsimp only [pushPowMul]
      exact ih (.mul acc stepGate :: R) R.length (by simp)

private theorem pushPowMul_wf {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (hR : RawCircWF R) (hs : stepGate < R.length)
    (acc : Nat) (hacc : acc < R.length) :
    RawCircWF (pushPowMul stepGate k R acc).1 := by
  induction k generalizing R acc with
  | zero => exact hR
  | succ k ih =>
      dsimp only [pushPowMul]
      exact ih (.mul acc stepGate :: R) (rawCircWF_cons hR ⟨hacc, hs⟩)
        (Nat.lt_succ_of_lt hs) R.length (by simp)

private theorem pushPowMul_mono {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (hR : RawCircMono R) (acc : Nat) :
    RawCircMono (pushPowMul stepGate k R acc).1 := by
  induction k generalizing R acc with
  | zero => exact hR
  | succ k ih =>
      dsimp only [pushPowMul]
      exact ih (.mul acc stepGate :: R) (rawCircMono_cons hR trivial) R.length

private theorem pushPowMul_eval {n : Nat} (stepGate : Nat) (k : Nat)
    (R : List (RawGate ℚ n)) (hs : stepGate < R.length) (acc : Nat) (hacc : acc < R.length) :
    evalRawGate (pushPowMul stepGate k R acc).1 (pushPowMul stepGate k R acc).2 =
      evalRawGate R acc * (evalRawGate R stepGate) ^ k := by
  induction k generalizing R acc with
  | zero => simp [pushPowMul]
  | succ k ih =>
      dsimp only [pushPowMul]
      rw [ih (.mul acc stepGate :: R) (Nat.lt_succ_of_lt hs) R.length (by simp)]
      rw [evalRawGate_cons_self_mul R hacc hs, evalRawGate_cons_lt R _ _ hs]
      rw [mul_assoc, ← pow_succ']

-- `ncCoeff` distributes over `List.sum`.
private theorem ncCoeff_list_sum {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (l : List (Nisan91NonCommABPCore.NCPoly F n)) :
    ncCoeff w l.sum = (l.map (ncCoeff w)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

-- Sum of `ncVar` coefficients over a duplicate-free list of variables.
private theorem sum_nodup_ncVar {n : Nat} (w : List (Fin n)) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun i => ncCoeff w (ncVar ℚ i)).sum = if ∃ i ∈ l, w = [i] then 1 else 0 := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, ih hl.2, ncCoeff_ncVar]
      by_cases h1 : w = [a]
      · subst h1
        simp [hl.1]
      · have hnot_head : w ≠ [a] := h1
        by_cases h2 : ∃ i ∈ t, w = [i]
        · simp [hnot_head, h2]
        · simp [hnot_head, h2]

-- Formal coefficient of `((List.finRange n).map (ncVar ℚ)).sum`.
private theorem ncCoeff_sumAllVars {n : Nat} (w : List (Fin n)) :
    ncCoeff w (((List.finRange n).map (ncVar ℚ)).sum) = if w.length = 1 then 1 else 0 := by
  have hmap : (((List.finRange n).map (ncVar ℚ)).map (ncCoeff w)) =
      (List.finRange n).map (fun i => ncCoeff w (ncVar ℚ i)) := List.map_map
  rw [ncCoeff_list_sum, hmap, sum_nodup_ncVar w _ (List.nodup_finRange n)]
  cases w with
  | nil => simp
  | cons a t =>
      cases t with
      | nil => simp
      | cons b u => simp

-- Formal coefficient of `(∑ x_i)^k` is the length-`k` indicator.
private theorem ncCoeff_pow_sumAllVars {n : Nat} (k : Nat) (w : List (Fin n)) :
    ncCoeff w ((((List.finRange n).map (ncVar ℚ)).sum) ^ k) = if w.length = k then 1 else 0 := by
  induction k generalizing w with
  | zero =>
      rw [pow_zero]
      have h1 : (1 : Nisan91NonCommABPCore.NCPoly ℚ n) = ncConst 1 := rfl
      rw [h1, ncCoeff_ncConst]
      cases w <;> simp
  | succ k ih =>
      rw [pow_succ, ncCoeff_mul]
      by_cases hw : w.length = k + 1
      · have hpos : k < w.length + 1 := by omega
        let idx : Fin (w.length + 1) := ⟨k, hpos⟩
        rw [Finset.sum_eq_single idx]
        · simp only [idx, List.length_take, List.length_drop, ih, ncCoeff_sumAllVars]
          split_ifs with h1 h2 h3 <;> try omega
          norm_num
        · intro j _ hne
          simp only [ih, ncCoeff_sumAllVars]
          have hjk : j.val ≠ k := fun h => hne (Fin.ext h)
          have hjl := j.isLt
          have hl1 : (w.take j.val).length = j.val := List.length_take_of_le (by omega)
          have hl2 : (w.drop j.val).length = w.length - j.val := List.length_drop
          split_ifs with ha hb <;> try simp
          omega
        · intro hmem; exact absurd (Finset.mem_univ idx) hmem
      · simp only [hw, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j _
        simp only [ih, ncCoeff_sumAllVars]
        have hjl := j.isLt
        have hl1 : (w.take j.val).length = j.val := List.length_take_of_le (by omega)
        have hl2 : (w.drop j.val).length = w.length - j.val := List.length_drop
        split_ifs with ha hb <;> try simp
        omega

-- Coefficient of `ncVar i * f * ncVar i` matches matching outer endpoints.
private theorem ncCoeff_var_mul_var {F : Type*} [Semiring F] {n : Nat}
    (i : Fin n) (f : Nisan91NonCommABPCore.NCPoly F n) (y : List (Fin n)) :
    ncCoeff y (ncVar F i * f * ncVar F i) =
      match y with
      | [] => 0
      | a :: t =>
          if hne : t = [] then 0
          else if a = i ∧ t.getLast hne = i then ncCoeff t.dropLast f else 0 := by
  rw [ncCoeff_mul]
  cases y with
  | nil =>
      simp [ncCoeff_mul, ncCoeff_ncVar]
  | cons a t =>
      by_cases hne : t = []
      · subst hne
        simp [ncCoeff_mul, ncCoeff_ncVar]
      · have hlen_t : 0 < t.length := List.length_pos_of_ne_nil hne
        have hk_last : t.length < (a :: t).length + 1 := by simp
        let kLast : Fin ((a :: t).length + 1) := ⟨t.length, hk_last⟩
        rw [Finset.sum_eq_single kLast]
        · have hat : a :: t = (a :: t.dropLast) ++ [t.getLast hne] := by
            rw [List.cons_append]
            exact congrArg (a :: ·) (List.dropLast_append_getLast hne).symm
          have hat_len : (a :: t.dropLast).length = t.length := by simp; omega
          have hdrop : (a :: t).drop kLast.val = [t.getLast hne] := by
            simp only [kLast]
            rw [hat, ← hat_len, List.drop_left]
          have htake : (a :: t).take kLast.val = a :: t.dropLast := by
            simp only [kLast]
            rw [hat, ← hat_len, List.take_left]
          rw [hdrop, htake, ncCoeff_ncVar]
          rw [ncCoeff_mul]
          let k1 : Fin ((a :: t.dropLast).length + 1) := ⟨1, by simp⟩
          rw [Finset.sum_eq_single k1]
          · have h1 : (a :: t.dropLast).take k1.val = [a] := rfl
            have h2 : (a :: t.dropLast).drop k1.val = t.dropLast := rfl
            rw [h1, h2, ncCoeff_ncVar]
            by_cases ha : a = i <;> by_cases hb : t.getLast hne = i <;> simp [hne, ha, hb]
          · intro m _ hm
            rw [ncCoeff_ncVar]
            have hm1 : m.val ≠ 1 := fun h => hm (Fin.ext h)
            have hml := m.isLt
            simp only [List.length_cons] at hml
            split_ifs with htake1
            · exfalso
              have hl := congrArg List.length htake1
              simp only [List.length_take, List.length_cons, List.length_nil] at hl
              omega
            · simp
          · intro hm; exact absurd (Finset.mem_univ k1) hm
        · intro j _ hj
          rw [ncCoeff_ncVar]
          have hjt : j.val ≠ t.length := fun h => hj (Fin.ext h)
          have hjl := j.isLt
          split_ifs with hdrop1
          · exfalso
            have hl := congrArg List.length hdrop1
            simp only [List.length_drop, List.length_cons, List.length_nil] at hl
            omega
          · simp
        · intro hk; exact absurd (Finset.mem_univ kLast) hk

-- Sum of `ncVar i * f * ncVar i` over a duplicate-free list of variables.
private theorem sum_nodup_var_mul_var {n : Nat} (l : List (Fin n)) (hl : l.Nodup)
    (f : Nisan91NonCommABPCore.NCPoly ℚ n) (a : Fin n) (t : List (Fin n)) (hne : t ≠ []) :
    (l.map fun i => ncCoeff (a :: t) (ncVar ℚ i * f * ncVar ℚ i)).sum =
      if a ∈ l ∧ t.getLast hne = a then ncCoeff t.dropLast f else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, ih hl.2, ncCoeff_var_mul_var]
      by_cases hax : a = x
      · subst hax
        have hnot : a ∉ xs := hl.1
        by_cases hlast : t.getLast hne = a <;> simp [hne, hnot, hlast]
      · by_cases ha_mem : a ∈ xs <;> by_cases hlast : t.getLast hne = a <;>
          simp [hne, hax, ha_mem, hlast]

-- Formal polynomial `∑_{|w|=k} w w^R`.
private noncomputable def palPoly (n : Nat) : Nat → Nisan91NonCommABPCore.NCPoly ℚ n
  | 0 => ncConst 1
  | k + 1 => ((List.finRange n).map fun i => ncVar ℚ i * palPoly n k * ncVar ℚ i).sum

section
open Classical

-- Coefficients of `palPoly n k` are exact `0/1` indicators of `{w w^R | |w| = k}`.
private theorem ncCoeff_palPoly {n : Nat} (k : Nat) (y : List (Fin n)) :
    ncCoeff y (palPoly n k) =
      if ∃ w : List (Fin n), w.length = k ∧ y = w ++ w.reverse then 1 else 0 := by
  induction k generalizing y with
  | zero =>
      simp only [palPoly, ncCoeff_ncConst]
      cases y with
      | nil => simp
      | cons a t =>
          have hnot : ¬ ∃ w : List (Fin n), w.length = 0 ∧ a :: t = w ++ w.reverse := by
            rintro ⟨w, hw, hEq⟩
            simp [List.length_eq_zero_iff.mp hw] at hEq
          simp
  | succ k ih =>
      dsimp only [palPoly]
      rw [ncCoeff_list_sum]
      cases y with
      | nil =>
          have hmap : ((List.finRange n).map fun i => ncVar ℚ i * palPoly n k * ncVar ℚ i).map (ncCoeff []) =
              (List.finRange n).map fun i => ncCoeff [] (ncVar ℚ i * palPoly n k * ncVar ℚ i) :=
            List.map_map
          have h0 : ∀ x ∈ (List.finRange n).map fun i => ncCoeff [] (ncVar ℚ i * palPoly n k * ncVar ℚ i),
              x = 0 := by
            intro x hx
            simp only [List.mem_map] at hx
            rcases hx with ⟨i, _, rfl⟩
            simp [ncCoeff_var_mul_var]
          rw [hmap, List.sum_eq_zero h0]
          split_ifs with hex
          · exfalso; rcases hex with ⟨x, hx, hEq⟩
            have := congrArg List.length hEq
            simp [hx] at this
          · rfl
      | cons a t =>
          by_cases hne : t = []
          · subst hne
            have hmap : ((List.finRange n).map fun i => ncVar ℚ i * palPoly n k * ncVar ℚ i).map
                (ncCoeff [a]) =
                (List.finRange n).map fun i => ncCoeff [a] (ncVar ℚ i * palPoly n k * ncVar ℚ i) :=
              List.map_map
            have h0 : ∀ x ∈ (List.finRange n).map fun i =>
                ncCoeff [a] (ncVar ℚ i * palPoly n k * ncVar ℚ i), x = 0 := by
              intro x hx
              simp only [List.mem_map] at hx
              rcases hx with ⟨i, _, rfl⟩
              simp [ncCoeff_var_mul_var]
            rw [hmap, List.sum_eq_zero h0]
            split_ifs with hex
            · exfalso; rcases hex with ⟨x, hx, hEq⟩
              have := congrArg List.length hEq
              simp [hx] at this; omega
            · rfl
          · have hsum := sum_nodup_var_mul_var (List.finRange n) (List.nodup_finRange n)
              (palPoly n k) a t hne
            have hm : (List.map (fun x => ncCoeff (a :: t) x)
                ((List.finRange n).map fun i => ncVar ℚ i * palPoly n k * ncVar ℚ i)).sum =
                ((List.finRange n).map fun i =>
                  ncCoeff (a :: t) (ncVar ℚ i * palPoly n k * ncVar ℚ i)).sum := by
              rw [List.map_map]
              rfl
            rw [hm, hsum, ih t.dropLast]
            simp only [List.mem_finRange, true_and]
            by_cases hlast : t.getLast hne = a
            · simp only [hlast, ↓reduceIte]
              by_cases hex1 : ∃ w' : List (Fin n), w'.length = k ∧ t.dropLast = w' ++ w'.reverse
              · have hex2 : ∃ w : List (Fin n), w.length = k + 1 ∧ a :: t = w ++ w.reverse := by
                  rcases hex1 with ⟨w', hw', hdl⟩
                  refine ⟨a :: w', by simp [hw'], ?_⟩
                  have ht_eq : t = t.dropLast ++ [a] := by
                    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
                  rw [ht_eq, hdl]
                  simp [List.append_assoc]
                simp [hex1, hex2]
              · have hnot2 : ¬ ∃ w : List (Fin n), w.length = k + 1 ∧ a :: t = w ++ w.reverse := by
                  rintro ⟨w, hw, hEq⟩
                  cases w with
                  | nil => simp at hw
                  | cons b w' =>
                      simp only [List.reverse_cons, List.cons_append, List.cons.injEq] at hEq
                      rcases hEq with ⟨hba, ht'⟩
                      subst hba
                      apply hex1
                      refine ⟨w', by simp at hw; exact hw, ?_⟩
                      rw [ht']
                      rw [← List.append_assoc]
                      simp
                simp [hex1, hnot2]
            · have hnot2 : ¬ ∃ w : List (Fin n), w.length = k + 1 ∧ a :: t = w ++ w.reverse := by
                rintro ⟨w, hw, hEq⟩
                cases w with
                | nil => simp at hw
                | cons b w' =>
                    simp only [List.reverse_cons, List.cons_append, List.cons.injEq] at hEq
                    rcases hEq with ⟨hba, ht'⟩
                    subst hba
                    have hlast' : t.getLast hne = a := by
                      have ht_eq : t = w' ++ w'.reverse ++ [a] := by
                        simpa [List.append_assoc] using ht'
                      subst ht_eq
                      exact List.getLast_append_singleton _
                    exact hlast hlast'
              simp [hlast, hnot2]

end

-- Append `x_i * curGate * x_i` gates for `i ∈ l`.
private def pushPalTerms {n : Nat} (curGate : Nat) :
    List (Fin n) → List (RawGate ℚ n) → List Nat → List (RawGate ℚ n) × List Nat
  | [], R, acc => (R, acc)
  | i :: rest, R, acc =>
      let lIdx := R.length
      let R1 : List (RawGate ℚ n) := .mul (2 + i.val) curGate :: R
      let mIdx := R1.length
      let R2 : List (RawGate ℚ n) := .mul lIdx (2 + i.val) :: R1
      pushPalTerms curGate rest R2 (mIdx :: acc)

private theorem pushPalTerms_suffix {n : Nat} (curGate : Nat) (l : List (Fin n))
    (R : List (RawGate ℚ n)) (acc : List Nat) :
    R <:+ (pushPalTerms curGate l R acc).1 := by
  induction l generalizing R acc with
  | nil => exact List.suffix_refl R
  | cons i rest ih =>
      exact List.IsSuffix.trans (List.suffix_cons _ _)
        (List.IsSuffix.trans (List.suffix_cons _ _) (ih _ _))

private theorem pushPalTerms_size {n : Nat} (curGate : Nat) (l : List (Fin n))
    (R : List (RawGate ℚ n)) (acc : List Nat) :
    (pushPalTerms curGate l R acc).1.length = R.length + 2 * l.length := by
  induction l generalizing R acc with
  | nil => simp [pushPalTerms]
  | cons i rest ih =>
      dsimp only [pushPalTerms]
      rw [ih]
      simp only [List.length_cons]
      omega

private theorem pushPalTerms_mono {n : Nat} (curGate : Nat) (l : List (Fin n))
    (R : List (RawGate ℚ n)) (hR : RawCircMono R) (acc : List Nat) :
    RawCircMono (pushPalTerms curGate l R acc).1 := by
  induction l generalizing R acc with
  | nil => exact hR
  | cons i rest ih =>
      dsimp only [pushPalTerms]
      have h1 : RawCircMono (.mul (2 + i.val) curGate :: R) := rawCircMono_cons hR trivial
      have h2 : RawCircMono (.mul R.length (2 + i.val) :: .mul (2 + i.val) curGate :: R) :=
        rawCircMono_cons h1 trivial
      exact ih (.mul R.length (2 + i.val) :: .mul (2 + i.val) curGate :: R) h2 ((R.length + 1) :: acc)

private theorem pushPalTerms_mem_lt {n : Nat} (curGate : Nat) (l : List (Fin n))
    (R : List (RawGate ℚ n)) (acc : List Nat) (hacc : ∀ p ∈ acc, p < R.length) :
    ∀ p ∈ (pushPalTerms curGate l R acc).2, p < (pushPalTerms curGate l R acc).1.length := by
  induction l generalizing R acc with
  | nil => exact hacc
  | cons i rest ih =>
      dsimp only [pushPalTerms]
      apply ih
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · have := hacc p hp
        simp; omega

private theorem pushPalTerms_eval {n : Nat} (curGate : Nat) (l : List (Fin n))
    (R : List (RawGate ℚ n)) (h01 : initBaseRawCirc n <:+ R) (hcur : curGate < R.length)
    (acc : List Nat) (hacc : ∀ p ∈ acc, p < R.length) :
    ((pushPalTerms curGate l R acc).2.map (evalRawGate (pushPalTerms curGate l R acc).1)).sum =
      (acc.map (evalRawGate R)).sum +
        (l.map fun i => ncVar ℚ i * evalRawGate R curGate * ncVar ℚ i).sum := by
  induction l generalizing R acc with
  | nil => simp [pushPalTerms]
  | cons i rest ih =>
      dsimp only [pushPalTerms]
      have hn : 2 + n ≤ R.length := by
        have := h01.length_le
        rw [initBaseRawCirc_size] at this
        exact this
      have hi : 2 + i.val < R.length := lt_of_lt_of_le (by have := i.isLt; omega) hn
      let R1 : List (RawGate ℚ n) := .mul (2 + i.val) curGate :: R
      let R2 : List (RawGate ℚ n) := .mul R.length (2 + i.val) :: R1
      have h01' : initBaseRawCirc n <:+ R2 :=
        List.IsSuffix.trans h01 (List.IsSuffix.trans (List.suffix_cons _ _) (List.suffix_cons _ _))
      have hcur' : curGate < R2.length := by simp [R2, R1]; omega
      have hacc' : ∀ p ∈ (R1.length :: acc), p < R2.length := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [R2]
        · have := hacc p hp; simp [R2, R1]; omega
      rw [ih R2 h01' hcur' (R1.length :: acc) hacc']
      have heval_acc : (acc.map (evalRawGate R2)).sum = (acc.map (evalRawGate R)).sum := by
        congr 1
        apply List.map_congr_left
        intro p hp
        exact evalRawGate_suffix (List.IsSuffix.trans (List.suffix_cons _ _) (List.suffix_cons _ _))
          p (hacc p hp)
      have heval_cur : evalRawGate R2 curGate = evalRawGate R curGate :=
        evalRawGate_suffix (List.IsSuffix.trans (List.suffix_cons _ _) (List.suffix_cons _ _))
          curGate hcur
      have heval_m : evalRawGate R2 R1.length = ncVar ℚ i * evalRawGate R curGate * ncVar ℚ i := by
        dsimp only [R2]
        rw [evalRawGate_cons_self_mul R1 (by simp [R1]) (by simp [R1]; omega)]
        rw [evalRawGate_cons_self_mul R hi hcur]
        rw [evalRawGate_cons_lt R _ _ hi]
        have hvi : evalRawGate R (2 + i.val) = ncVar ℚ i := by
          rw [evalRawGate_suffix h01 _ (by rw [initBaseRawCirc_size]; have := i.isLt; omega)]
          exact initBaseRawCirc_eval_var i
        rw [hvi]
      have hrest : (rest.map fun j => ncVar ℚ j * evalRawGate R2 curGate * ncVar ℚ j) =
          (rest.map fun j => ncVar ℚ j * evalRawGate R curGate * ncVar ℚ j) := by
        apply List.map_congr_left
        intro j _
        rw [heval_cur]
      simp only [List.map_cons, List.sum_cons, heval_acc, heval_m, hrest]
      abel

-- One palindrome layer `∑ i, x_i * curGate * x_i`.
private def pushPalLayer (n : Nat) (R : List (RawGate ℚ n)) (curGate : Nat) :
    List (RawGate ℚ n) × Nat :=
  let tRes := pushPalTerms curGate (List.finRange n) R []
  addGateList tRes.1 0 tRes.2

private theorem pushPalLayer_suffix (n : Nat) (R : List (RawGate ℚ n)) (curGate : Nat) :
    R <:+ (pushPalLayer n R curGate).1 := by
  dsimp only [pushPalLayer]
  exact List.IsSuffix.trans (pushPalTerms_suffix curGate (List.finRange n) R [])
    (addGateList_suffix _ 0 _)

private theorem pushPalLayer_size (n : Nat) (R : List (RawGate ℚ n)) (curGate : Nat) :
    (pushPalLayer n R curGate).1.length ≤ R.length + 3 * n := by
  dsimp only [pushPalLayer]
  have h1 := addGateList_size (pushPalTerms curGate (List.finRange n) R []).1 0
    (pushPalTerms curGate (List.finRange n) R []).2
  have h2 := pushPalTerms_size curGate (List.finRange n) R []
  have hlen_terms : (pushPalTerms curGate (List.finRange n) R []).2.length = n := by
    have gen : ∀ (l : List (Fin n)) (R' : List (RawGate ℚ n)) (acc : List Nat),
        (pushPalTerms curGate l R' acc).2.length = acc.length + l.length := by
      intro l; induction l with
      | nil => intro R' acc; simp [pushPalTerms]
      | cons i rest ih =>
          intro R' acc; dsimp only [pushPalTerms]; rw [ih]; simp [Nat.add_comm]; omega
    simpa [List.length_finRange] using gen (List.finRange n) R []
  rw [h2, List.length_finRange, hlen_terms] at h1
  omega

private theorem pushPalLayer_mono (n : Nat) (R : List (RawGate ℚ n))
    (hR : RawCircMono R) (curGate : Nat) :
    RawCircMono (pushPalLayer n R curGate).1 := by
  dsimp only [pushPalLayer]
  exact addGateList_mono _ (pushPalTerms_mono curGate (List.finRange n) R hR []) 0 _

private theorem pushPalLayer_out_lt (n : Nat) (R : List (RawGate ℚ n))
    (hz : 0 < R.length) (curGate : Nat) :
    (pushPalLayer n R curGate).2 < (pushPalLayer n R curGate).1.length := by
  dsimp only [pushPalLayer]
  exact addGateList_out_lt _ 0 (lt_of_lt_of_le hz (pushPalTerms_suffix curGate (List.finRange n) R []).length_le)
    _ (pushPalTerms_mem_lt curGate (List.finRange n) R [] (fun _ h => by simp at h))

private theorem pushPalLayer_eval (n : Nat) (R : List (RawGate ℚ n))
    (h01 : initBaseRawCirc n <:+ R) (curGate : Nat) (hcur : curGate < R.length) :
    evalRawGate (pushPalLayer n R curGate).1 (pushPalLayer n R curGate).2 =
      ((List.finRange n).map fun i => ncVar ℚ i * evalRawGate R curGate * ncVar ℚ i).sum := by
  dsimp only [pushPalLayer]
  have hn : 2 + n ≤ R.length := by
    have := h01.length_le
    rw [initBaseRawCirc_size] at this
    exact this
  have hzero : evalRawGate (pushPalTerms curGate (List.finRange n) R []).1 0 = 0 := by
    rw [evalRawGate_suffix (pushPalTerms_suffix curGate (List.finRange n) R []) 0 (by omega)]
    rw [evalRawGate_suffix h01 0 (by rw [initBaseRawCirc_size]; omega)]
    exact initBaseRawCirc_eval_zero n
  rw [addGateList_eval _ 0 hzero _ (pushPalTerms_mem_lt curGate (List.finRange n) R [] (fun _ h => by simp at h))]
  rw [pushPalTerms_eval curGate (List.finRange n) R h01 hcur [] (fun _ h => by simp at h)]
  simp

-- Iterate `k` palindrome layers starting from gate `curGate`.
private def pushPalLayers (n : Nat) :
    Nat → List (RawGate ℚ n) → Nat → List (RawGate ℚ n) × Nat
  | 0, R, cur => (R, cur)
  | k + 1, R, cur =>
      let nxt := pushPalLayer n R cur
      pushPalLayers n k nxt.1 nxt.2

private theorem pushPalLayers_suffix (n k : Nat) (R : List (RawGate ℚ n)) (cur : Nat) :
    R <:+ (pushPalLayers n k R cur).1 := by
  induction k generalizing R cur with
  | zero => exact List.suffix_refl R
  | succ k ih =>
      dsimp only [pushPalLayers]
      exact List.IsSuffix.trans (pushPalLayer_suffix n R cur) (ih _ _)

private theorem pushPalLayers_size (n k : Nat) (R : List (RawGate ℚ n)) (cur : Nat) :
    (pushPalLayers n k R cur).1.length ≤ R.length + 3 * n * k := by
  induction k generalizing R cur with
  | zero => simp [pushPalLayers]
  | succ k ih =>
      dsimp only [pushPalLayers]
      have h1 := ih (pushPalLayer n R cur).1 (pushPalLayer n R cur).2
      have h2 := pushPalLayer_size n R cur
      have hmul : 3 * n * (k + 1) = 3 * n + 3 * n * k := by ring
      omega

private theorem pushPalLayers_mono (n k : Nat) (R : List (RawGate ℚ n))
    (hR : RawCircMono R) (cur : Nat) :
    RawCircMono (pushPalLayers n k R cur).1 := by
  induction k generalizing R cur with
  | zero => exact hR
  | succ k ih => exact ih _ (pushPalLayer_mono n R hR cur) _

private theorem pushPalLayers_out_lt (n k : Nat) (R : List (RawGate ℚ n))
    (hz : 0 < R.length) (cur : Nat) (hcur : cur < R.length) :
    (pushPalLayers n k R cur).2 < (pushPalLayers n k R cur).1.length := by
  induction k generalizing R cur with
  | zero => exact hcur
  | succ k ih =>
      dsimp only [pushPalLayers]
      exact ih _ (lt_of_lt_of_le hz (pushPalLayer_suffix n R cur).length_le) _
        (pushPalLayer_out_lt n R hz cur)

private theorem pushPalLayers_eval (n k : Nat) (R : List (RawGate ℚ n))
    (h01 : initBaseRawCirc n <:+ R) (cur : Nat) (hcur : cur < R.length)
    (heval_cur : evalRawGate R cur = ncConst 1) :
    evalRawGate (pushPalLayers n k R cur).1 (pushPalLayers n k R cur).2 = palPoly n k := by
  suffices gen : ∀ (m : Nat) (R' : List (RawGate ℚ n)) (c : Nat)
      (hc0 : initBaseRawCirc n <:+ R') (hc : c < R'.length),
      ∀ (base : Nat), evalRawGate R' c = palPoly n base →
        evalRawGate (pushPalLayers n m R' c).1 (pushPalLayers n m R' c).2 = palPoly n (base + m) by
    simpa using gen k R cur h01 hcur 0 heval_cur
  intro m
  induction m with
  | zero =>
      intro R' c _ _ base hbase
      simpa [pushPalLayers] using hbase
  | succ m ih =>
      intro R' c hc0 hc base hbase
      dsimp only [pushPalLayers]
      have hc0' : initBaseRawCirc n <:+ (pushPalLayer n R' c).1 :=
        List.IsSuffix.trans hc0 (pushPalLayer_suffix n R' c)
      have hnz : 0 < R'.length := lt_of_lt_of_le (by rw [initBaseRawCirc_size]; omega) hc0.length_le
      have hc' := pushPalLayer_out_lt n R' hnz c
      have hstep : evalRawGate (pushPalLayer n R' c).1 (pushPalLayer n R' c).2 = palPoly n (base + 1) := by
        rw [pushPalLayer_eval n R' hc0 c hc, hbase]
        rfl
      rw [ih _ _ hc0' hc' (base + 1) hstep]
      congr 1
      omega

-- Shared raw circuit prefix building both `(∑ x_i)^n` (index `zGate`) and `palPoly n n` (index `pGate`).
private def circL1L2RawBase (n : Nat) : List (RawGate ℚ n) × Nat × Nat :=
  let R0 := initBaseRawCirc n
  let S := addGateList R0 0 ((List.finRange n).map fun i => 2 + i.val)
  let Z := pushPowMul S.2 n S.1 1
  let P := pushPalLayers n n Z.1 1
  (P.1, Z.2, P.2)

private theorem circL1L2RawBase_spec (n : Nat) :
    let res := circL1L2RawBase n
    RawCircMono res.1 ∧
      res.1.length ≤ 3 * n * n + 4 * n + 2 ∧
      res.2.1 < res.1.length ∧
      res.2.2 < res.1.length ∧
      evalRawGate res.1 res.2.1 = (((List.finRange n).map (ncVar ℚ)).sum) ^ n ∧
      evalRawGate res.1 res.2.2 = palPoly n n := by
  dsimp only [circL1L2RawBase]
  let R0 := initBaseRawCirc n
  let S := addGateList R0 0 ((List.finRange n).map fun i => 2 + i.val)
  let Z := pushPowMul S.2 n S.1 1
  let P := pushPalLayers n n Z.1 1
  have hR0_size : R0.length = 2 + n := initBaseRawCirc_size n
  have hS_suf : R0 <:+ S.1 := addGateList_suffix R0 0 _
  have hZ_suf : S.1 <:+ Z.1 := pushPowMul_suffix S.2 n S.1 1
  have hP_suf : Z.1 <:+ P.1 := pushPalLayers_suffix n n Z.1 1
  have hS_hall : ∀ p ∈ ((List.finRange n).map fun i => 2 + i.val), p < R0.length := by
    intro p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨i, _, rfl⟩
    have := i.isLt
    omega
  have hS_out : S.2 < S.1.length := addGateList_out_lt R0 0 (by omega) _ hS_hall
  have hZ_out : Z.2 < Z.1.length := pushPowMul_out_lt S.2 n S.1 1 (by have := hS_suf.length_le; omega)
  have hP_nz : 0 < Z.1.length := by
    have := hZ_suf.length_le
    have := hS_suf.length_le
    omega
  have hP_out : P.2 < P.1.length := pushPalLayers_out_lt n n Z.1 hP_nz 1 (by
    have := hZ_suf.length_le; have := hS_suf.length_le; omega)
  have hR0_mono : RawCircMono R0 := initBaseRawCirc_mono n
  have hS_mono : RawCircMono S.1 := addGateList_mono R0 hR0_mono 0 _
  have hZ_mono : RawCircMono Z.1 := pushPowMul_mono S.2 n S.1 hS_mono 1
  have hP_mono : RawCircMono P.1 := pushPalLayers_mono n n Z.1 hZ_mono 1
  have hS_size : S.1.length ≤ 2 + 2 * n := by
    have hSz := addGateList_size R0 0 ((List.finRange n).map fun i => 2 + i.val)
    simp only [hR0_size, List.length_map, List.length_finRange] at hSz
    change (addGateList R0 0 ((List.finRange n).map fun i => 2 + i.val)).1.length ≤ 2 + 2 * n
    omega
  have hZ_size : Z.1.length ≤ 2 + 3 * n := by
    have hZs := pushPowMul_size S.2 n S.1 1
    change (pushPowMul S.2 n S.1 1).1.length ≤ 2 + 3 * n
    omega
  have hP_size : P.1.length ≤ 3 * n * n + 4 * n + 2 := by
    have hPs := pushPalLayers_size n n Z.1 1
    change (pushPalLayers n n Z.1 1).1.length ≤ 3 * n * n + 4 * n + 2
    omega
  have hS_eval : evalRawGate S.1 S.2 = ((List.finRange n).map (ncVar ℚ)).sum := by
    have hz : evalRawGate R0 0 = 0 := initBaseRawCirc_eval_zero n
    rw [addGateList_eval R0 0 hz _ hS_hall, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact initBaseRawCirc_eval_var i
  have hZ1_eval : evalRawGate S.1 1 = ncConst 1 := by
    rw [evalRawGate_suffix hS_suf 1 (by omega)]
    exact initBaseRawCirc_eval_one n
  have hZ_eval : evalRawGate Z.1 Z.2 = (((List.finRange n).map (ncVar ℚ)).sum) ^ n := by
    rw [pushPowMul_eval S.2 n S.1 hS_out 1 (by have := hS_suf.length_le; omega)]
    rw [hZ1_eval, hS_eval]
    have h1 : ncConst (1 : ℚ) = (1 : Nisan91NonCommABPCore.NCPoly ℚ n) := rfl
    rw [h1, one_mul]
  have hP_eval : evalRawGate P.1 P.2 = palPoly n n := by
    have hz_suf01 : R0 <:+ Z.1 := List.IsSuffix.trans hS_suf hZ_suf
    have h1_eval : evalRawGate Z.1 1 = ncConst 1 := by
      rw [evalRawGate_suffix hz_suf01 1 (by omega)]
      exact initBaseRawCirc_eval_one n
    exact pushPalLayers_eval n n Z.1 hz_suf01 1
      (by have := hz_suf01.length_le; omega) h1_eval
  refine ⟨hP_mono, hP_size, lt_of_lt_of_le hZ_out hP_suf.length_le, hP_out, ?_, hP_eval⟩
  rw [evalRawGate_suffix hP_suf Z.2 hZ_out, hZ_eval]

/-- Explicit `O(n²)` monotone circuit `circL1 n` computing `∑_{|z|=n, |w|=n} z w w^R`. -/
noncomputable def circL1 (n : Nat) : NCCircuit ℚ n :=
  let base := circL1L2RawBase n
  let R := RawGate.mul base.2.1 base.2.2 :: base.1
  rawToNCCircuit R base.1.length (by simp [R])

/-- Explicit `O(n²)` monotone circuit `circL2 n` computing `∑_{|w|=n, |z|=n} w w^R z`. -/
noncomputable def circL2 (n : Nat) : NCCircuit ℚ n :=
  let base := circL1L2RawBase n
  let R := RawGate.mul base.2.2 base.2.1 :: base.1
  rawToNCCircuit R base.1.length (by simp [R])

/-- Monotonicity of `circL1 n`. -/
theorem circL1_monotone (n : Nat) : IsMonotoneCircuit (circL1 n) :=
  rawToNCCircuit_monotone _ _ _ (rawCircMono_cons (circL1L2RawBase_spec n).1 trivial)

/-- Monotonicity of `circL2 n`. -/
theorem circL2_monotone (n : Nat) : IsMonotoneCircuit (circL2 n) :=
  rawToNCCircuit_monotone _ _ _ (rawCircMono_cons (circL1L2RawBase_spec n).1 trivial)

/-- Quadratic size upper bound for `circL1 n`. -/
theorem circL1_size_le (n : Nat) : (circL1 n).size ≤ 3 * n * n + 4 * n + 3 := by
  have hs := (circL1L2RawBase_spec n).2.1
  simpa [circL1, rawToNCCircuit] using Nat.succ_le_succ hs

/-- Quadratic size upper bound for `circL2 n`. -/
theorem circL2_size_le (n : Nat) : (circL2 n).size ≤ 3 * n * n + 4 * n + 3 := by
  have hs := (circL1L2RawBase_spec n).2.1
  simpa [circL2, rawToNCCircuit] using Nat.succ_le_succ hs

section
open Classical

/-- Exact `0/1` coefficient characterization for `(circL1 n).evalOut`. -/
theorem ncCoeff_circL1_evalOut (n : Nat) (x : List (Fin n)) :
    ncCoeff x (circL1 n).evalOut = if langL1 n x then 1 else 0 := by
  have hsp := circL1L2RawBase_spec n
  dsimp only [circL1]
  rw [rawToNCCircuit_evalOut]
  rw [evalRawGate_cons_self_mul _ hsp.2.2.1 hsp.2.2.2.1]
  rw [hsp.2.2.2.2.1, hsp.2.2.2.2.2, ncCoeff_mul]
  by_cases hx : langL1 n x
  · simp only [hx, ↓reduceIte]
    rcases hx with ⟨z, w, hz, hw, rfl⟩
    let idx : Fin ((z ++ w ++ w.reverse).length + 1) := ⟨n, by simp [hz, hw]⟩
    rw [Finset.sum_eq_single idx]
    · have htake : (z ++ w ++ w.reverse).take idx.val = z := by
        simp only [idx]
        rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : (z ++ w ++ w.reverse).drop idx.val = w ++ w.reverse := by
        simp only [idx]
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append]
      rw [htake, hdrop, ncCoeff_pow_sumAllVars, ncCoeff_palPoly]
      have hex : ∃ w' : List (Fin n), w'.length = n ∧ w ++ w.reverse = w' ++ w'.reverse := ⟨w, hw, rfl⟩
      simp only [hz, hex, ↓reduceIte]
      norm_num
    · intro j _ hj
      rw [ncCoeff_pow_sumAllVars, ncCoeff_palPoly]
      have hjn : j.val ≠ n := fun h => hj (Fin.ext h)
      have hjl := j.isLt
      simp only [List.length_append, List.length_reverse, hz, hw] at hjl
      have htl : ((z ++ w ++ w.reverse).take j.val).length ≠ n := by
        simp only [List.length_take, List.length_append, List.length_reverse, hz, hw]
        omega
      simp only [htl, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ idx) hmem
  · simp only [hx, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [ncCoeff_pow_sumAllVars, ncCoeff_palPoly]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases h2 with ⟨w, hw, hdrop⟩
      refine ⟨x.take j.val, w, h1, hw, ?_⟩
      rw [List.append_assoc, ← hdrop, List.take_append_drop]
    · norm_num
    · norm_num
    · norm_num

/-- Exact `0/1` coefficient characterization for `(circL2 n).evalOut`. -/
theorem ncCoeff_circL2_evalOut (n : Nat) (x : List (Fin n)) :
    ncCoeff x (circL2 n).evalOut = if langL2 n x then 1 else 0 := by
  have hsp := circL1L2RawBase_spec n
  dsimp only [circL2]
  rw [rawToNCCircuit_evalOut]
  rw [evalRawGate_cons_self_mul _ hsp.2.2.2.1 hsp.2.2.1]
  rw [hsp.2.2.2.2.1, hsp.2.2.2.2.2, ncCoeff_mul]
  by_cases hx : langL2 n x
  · simp only [hx, ↓reduceIte]
    rcases hx with ⟨w, z, hw, hz, rfl⟩
    let idx : Fin ((w ++ w.reverse ++ z).length + 1) := ⟨2 * n, by simp [hw, hz]; omega⟩
    rw [Finset.sum_eq_single idx]
    · have htake : (w ++ w.reverse ++ z).take idx.val = w ++ w.reverse := by
        simp only [idx]
        rw [List.take_append_of_le_length (by simp [hw]; omega),
          List.take_of_length_le (by simp [hw]; omega)]
      have hdrop : (w ++ w.reverse ++ z).drop idx.val = z := by
        simp only [idx]
        rw [List.drop_append_of_le_length (by simp [hw]; omega),
          List.drop_of_length_le (by simp [hw]; omega), List.nil_append]
      rw [htake, hdrop, ncCoeff_palPoly, ncCoeff_pow_sumAllVars]
      have hex : ∃ w' : List (Fin n), w'.length = n ∧ w ++ w.reverse = w' ++ w'.reverse := ⟨w, hw, rfl⟩
      simp only [hex, hz, ↓reduceIte]
      norm_num
    · intro j _ hj
      rw [ncCoeff_palPoly, ncCoeff_pow_sumAllVars]
      have hjn : j.val ≠ 2 * n := fun h => hj (Fin.ext h)
      have hjl := j.isLt
      simp only [List.length_append, List.length_reverse, hw, hz] at hjl
      have hne : ((w ++ w.reverse ++ z).drop j.val).length ≠ n := by
        simp only [List.length_drop, List.length_append, List.length_reverse, hw, hz]
        omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ idx) hmem
  · simp only [hx, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [ncCoeff_palPoly, ncCoeff_pow_sumAllVars]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases h1 with ⟨w, hw, htake⟩
      refine ⟨w, x.drop j.val, hw, h2, ?_⟩
      rw [← htake, List.take_append_drop]
    · norm_num
    · norm_num
    · norm_num

/-- Hadamard product of `circL1 n` and `circL2 n` has exact support `L₁ ∩ L₂ = {w w^R w}`. -/
theorem ncCoeff_ncHadamard_circL1_circL2 (n : Nat) (x : List (Fin n)) :
    ncCoeff x (ncHadamard (circL1 n).evalOut (circL2 n).evalOut) =
      if ∃ w : List (Fin n), w.length = n ∧ x = w ++ w.reverse ++ w then 1 else 0 := by
  rw [ncCoeff_ncHadamard, ncCoeff_circL1_evalOut, ncCoeff_circL2_evalOut]
  rw [← mem_langL1_inter_langL2_iff]
  by_cases h1 : langL1 n x <;> by_cases h2 : langL2 n x <;> simp [h1, h2]

end

/-- Any interval `[a, b)` in `[0, 3n)` of length `< 2n` omits an occurrence of every `w[i]`. -/
theorem outside_covers_all_of_lt_2n {n a b : Nat} (_ : b ≤ 3 * n) (hlt : b - a < 2 * n)
    (i : Fin n) :
    ∃ (j : Nat) (hj : j < 3 * n), (j < a ∨ b ≤ j) ∧
      ∀ w : Fin n → Fin n, (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj) = w i := by
  by_cases hai : i.val < a
  · refine ⟨i.val, by omega, Or.inl hai, fun w => ?_⟩
    exact thm10Word_getElem_low w i.isLt
  · have ha_le : a ≤ i.val := by omega
    refine ⟨2 * n + i.val, by omega, Or.inr (by omega), fun w => ?_⟩
    have := thm10Word_getElem_high w (j := 2 * n + i.val) (by omega) (by omega)
    simpa using this

/-- Any interval `[a, c)` in `[0, 3n)` of length `≥ 2n` contains `[n, 2n)`, covering all `w[i]`. -/
theorem inside_covers_all_of_ge_2n {n a c : Nat} (hc : c ≤ 3 * n) (hge : 2 * n ≤ c - a)
    (i : Fin n) :
    ∃ (j : Nat) (hj : j < 3 * n), (a ≤ j ∧ j < c) ∧
      ∀ w : Fin n → Fin n, (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj) = w i := by
  refine ⟨2 * n - 1 - i.val, by omega, ⟨by omega, by omega⟩, fun w => ?_⟩
  have hmid := thm10Word_getElem_mid w (j := 2 * n - 1 - i.val) (by omega) (by omega)
  convert hmid using 2
  apply Fin.ext
  simp
  omega

-- Shared cross-substitution injectivity kernel on `{w w^R w}` trees.
private theorem thm10_cross_subst_injective {n : Nat} {Node : Type} [Fintype Node]
    (f : (Fin n → Fin n) → Node × Fin (n + 1))
    (hspec : ∀ w w' : Fin n → Fin n, f w = f w' →
      ∃ b c : Nat,
        let a := (f w).2.val
        a ≤ b ∧ b ≤ c ∧ c ≤ 3 * n ∧ b - a < 2 * n ∧ c - b < 2 * n ∧ 2 * n ≤ c - a ∧
        (∃ (zL : List (Fin n)) (hzL : zL.length = 3 * n), (langL1 n zL ∧ langL2 n zL) ∧
          ∀ (j : Nat) (hj : j < 3 * n),
            zL[j]'(hzL ▸ hj) = if a ≤ j ∧ j < b then
              (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj)
            else (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj)) ∧
        (∃ (zR : List (Fin n)) (hzR : zR.length = 3 * n), (langL1 n zR ∧ langL2 n zR) ∧
          ∀ (j : Nat) (hj : j < 3 * n),
            zR[j]'(hzR ▸ hj) = if b ≤ j ∧ j < c then
              (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj)
            else (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj))) :
    n ^ n ≤ Fintype.card Node * (n + 1) := by
  have hinj : Function.Injective f := by
    intro w w' hfw
    rcases hspec w w' hfw with ⟨b, c, hab, hbc, hc3, hba2, hcb2, hca2,
      ⟨zL, hzL_len, hzL_mem, hzL_eq⟩, ⟨zR, hzR_len, hzR_mem, hzR_eq⟩⟩
    rcases eq_thm10Word_of_inter hzL_mem with ⟨uL, rfl⟩
    rcases eq_thm10Word_of_inter hzR_mem with ⟨uR, rfl⟩
    have huL : uL = w' := by
      funext i
      rcases outside_covers_all_of_lt_2n (by omega : b ≤ 3 * n) hba2 i with ⟨j, hj, hout, hval⟩
      have h1 := hzL_eq j hj
      have hnot : ¬ ((f w).2.val ≤ j ∧ j < b) := by omega
      simp only [hnot, ↓reduceIte, hval w'] at h1
      have h2 := hval uL
      exact h2.symm.trans h1
    have huR : uR = w' := by
      funext i
      rcases outside_covers_all_of_lt_2n hc3 hcb2 i with ⟨j, hj, hout, hval⟩
      have h1 := hzR_eq j hj
      have hnot : ¬ (b ≤ j ∧ j < c) := by omega
      simp only [hnot, ↓reduceIte, hval w'] at h1
      have h2 := hval uR
      exact h2.symm.trans h1
    funext i
    rcases inside_covers_all_of_ge_2n hc3 hca2 i with ⟨j, hj, hin, hval⟩
    by_cases hjb : j < b
    · have h1 := hzL_eq j hj
      have hhu : (thm10Word n uL)[j]'(hzL_len ▸ hj) =
          (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj) := by
        have hq : (thm10Word n uL)[j]? = (thm10Word n w')[j]? :=
          congrArg (·[j]?) (congrArg (thm10Word n) huL)
        have hlt1 : j < (thm10Word n uL).length := hzL_len ▸ hj
        have hlt2 : j < (thm10Word n w').length := by rw [thm10Word_length]; exact hj
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hq
        exact Option.some.inj hq
      have hL : (f w).2.val ≤ j ∧ j < b := ⟨hin.1, hjb⟩
      simp only [hL, hval w] at h1
      have h2 := hval w'
      exact (h1.symm.trans hhu).trans h2
    · have h1 := hzR_eq j hj
      have hhu : (thm10Word n uR)[j]'(hzR_len ▸ hj) =
          (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj) := by
        have hq : (thm10Word n uR)[j]? = (thm10Word n w')[j]? :=
          congrArg (·[j]?) (congrArg (thm10Word n) huR)
        have hlt1 : j < (thm10Word n uR).length := hzR_len ▸ hj
        have hlt2 : j < (thm10Word n w').length := by rw [thm10Word_length]; exact hj
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hq
        exact Option.some.inj hq
      have hR : b ≤ j ∧ j < c := ⟨by omega, hin.2⟩
      simp only [hR, hval w] at h1
      have h2 := hval w'
      exact (h1.symm.trans hhu).trans h2
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using hcard

-- Helper for `getElem` agreement across `Option` indexing.
private theorem getElem_eq_of_getElem?_eq {α : Type*} (l₁ l₂ : List α) (j : Nat)
    (h1 : j < l₁.length) (h2 : j < l₂.length) (hopt : l₁[j]? = l₂[j]?) :
    l₁[j]'h1 = l₂[j]'h2 := by
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hopt
  exact Option.some.inj hopt

-- Four-block `getElem?` lookup helpers.
private theorem getElem?_four_1 {α : Type*} (p m r s : List α) {j : Nat} (hj : j < p.length) :
    (p ++ m ++ r ++ s)[j]? = p[j]? := by
  simp only [List.append_assoc, List.getElem?_append_left hj]

private theorem getElem?_four_2 {α : Type*} (p m r s : List α) {j : Nat}
    (hj1 : p.length ≤ j) (hj2 : j < p.length + m.length) :
    (p ++ m ++ r ++ s)[j]? = m[j - p.length]? := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_right hj1, List.getElem?_append_left (by omega)]

private theorem getElem?_four_3 {α : Type*} (p m r s : List α) {j : Nat}
    (hj1 : p.length + m.length ≤ j) (hj2 : j < p.length + m.length + r.length) :
    (p ++ m ++ r ++ s)[j]? = r[j - (p.length + m.length)]? := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), Nat.sub_sub]

private theorem getElem?_four_4 {α : Type*} (p m r s : List α) {j : Nat}
    (hj1 : p.length + m.length + r.length ≤ j) :
    (p ++ m ++ r ++ s)[j]? = s[j - (p.length + m.length + r.length)]? := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega), Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]

-- Shared left-block cross-substitution verification on 4-piece decompositions.
private theorem four_block_swap_left {n : Nat}
    (p₁ m₁ r₁ s₁ p₂ m₂ r₂ s₂ : List (Fin n)) (w w' : Fin n → Fin n)
    (hp : p₁.length = p₂.length) (hm : m₁.length = m₂.length)
    (hw : p₁ ++ m₁ ++ r₁ ++ s₁ = thm10Word n w)
    (hw' : p₂ ++ m₂ ++ r₂ ++ s₂ = thm10Word n w')
    (j : Nat) (hj : j < 3 * n) :
    (p₂ ++ m₁ ++ r₂ ++ s₂)[j]'(by
      have hl' : (p₂ ++ m₂ ++ r₂ ++ s₂).length = 3 * n := by rw [hw', thm10Word_length]
      simp only [List.length_append] at hl' ⊢; omega) =
      if p₁.length ≤ j ∧ j < p₁.length + m₁.length then
        (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj)
      else (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj) := by
  by_cases hmid : p₁.length ≤ j ∧ j < p₁.length + m₁.length
  · simp only [hmid, and_self, ↓reduceIte]
    apply getElem_eq_of_getElem?_eq
    rw [← hw, getElem?_four_2 p₂ m₁ r₂ s₂ (by omega) (by omega),
      getElem?_four_2 p₁ m₁ r₁ s₁ hmid.1 hmid.2, hp]
  · simp only [hmid]
    rw [ite_false]
    apply getElem_eq_of_getElem?_eq
    rw [← hw']
    by_cases hpre : j < p₂.length
    · rw [getElem?_four_1 p₂ m₁ r₂ s₂ hpre, getElem?_four_1 p₂ m₂ r₂ s₂ hpre]
    · by_cases h3 : j < p₂.length + m₂.length + r₂.length
      · rw [getElem?_four_3 p₂ m₁ r₂ s₂ (by omega) (by omega),
          getElem?_four_3 p₂ m₂ r₂ s₂ (by omega) h3, hm]
      · rw [getElem?_four_4 p₂ m₁ r₂ s₂ (by omega),
          getElem?_four_4 p₂ m₂ r₂ s₂ (by omega), hm]

-- Shared right-block cross-substitution verification on 4-piece decompositions.
private theorem four_block_swap_right {n : Nat}
    (p₁ m₁ r₁ s₁ p₂ m₂ r₂ s₂ : List (Fin n)) (w w' : Fin n → Fin n)
    (hp : p₁.length = p₂.length) (hm : m₁.length = m₂.length) (hr : r₁.length = r₂.length)
    (hw : p₁ ++ m₁ ++ r₁ ++ s₁ = thm10Word n w)
    (hw' : p₂ ++ m₂ ++ r₂ ++ s₂ = thm10Word n w')
    (j : Nat) (hj : j < 3 * n) :
    (p₂ ++ m₂ ++ r₁ ++ s₂)[j]'(by
      have hl' : (p₂ ++ m₂ ++ r₂ ++ s₂).length = 3 * n := by rw [hw', thm10Word_length]
      simp only [List.length_append] at hl' ⊢; omega) =
      if p₁.length + m₁.length ≤ j ∧ j < p₁.length + m₁.length + r₁.length then
        (thm10Word n w)[j]'(by rw [thm10Word_length]; exact hj)
      else (thm10Word n w')[j]'(by rw [thm10Word_length]; exact hj) := by
  by_cases hmid : p₁.length + m₁.length ≤ j ∧ j < p₁.length + m₁.length + r₁.length
  · simp only [hmid, and_self, ↓reduceIte]
    apply getElem_eq_of_getElem?_eq
    rw [← hw, getElem?_four_3 p₂ m₂ r₁ s₂ (by omega) (by omega),
      getElem?_four_3 p₁ m₁ r₁ s₁ hmid.1 hmid.2, hp, hm]
  · simp only [hmid]
    rw [ite_false]
    apply getElem_eq_of_getElem?_eq
    rw [← hw']
    by_cases h1 : j < p₂.length
    · rw [getElem?_four_1 p₂ m₂ r₁ s₂ h1, getElem?_four_1 p₂ m₂ r₂ s₂ h1]
    · by_cases h2 : j < p₂.length + m₂.length
      · rw [getElem?_four_2 p₂ m₂ r₁ s₂ (by omega) h2,
          getElem?_four_2 p₂ m₂ r₂ s₂ (by omega) h2]
      · rw [getElem?_four_4 p₂ m₂ r₁ s₂ (by omega),
          getElem?_four_4 p₂ m₂ r₂ s₂ (by omega), hr]

-- Explicit CNF derivation tree in `G.nonemptyCFG`.
private inductive CNFTree {n : Nat} {N : Type} (G : CNFGrammar (Fin n) N) : N → Type
  | term {A : N} {a : Fin n} : (A, a) ∈ G.termRules → CNFTree G A
  | bin {A B C : N} : (A, B, C) ∈ G.binRules → CNFTree G B → CNFTree G C → CNFTree G A

private def CNFTree.yield {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N} :
    {A : N} → CNFTree G A → List (Fin n)
  | _, .term (a := a) _ => [a]
  | _, .bin _ tL tR => tL.yield ++ tR.yield

private theorem cnftree_to_generates {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    {G : CNFGrammar (Fin n) N} {A : N} (t : CNFTree G A) :
    Generates G.nonemptyCFG A t.yield := by
  induction t with
  | term h =>
      refine Generates.rule ?_ (gen_singleton_term_iff.mpr rfl)
      simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, h, rfl⟩
  | bin h _ _ ihL ihR =>
      refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr ⟨_, _, rfl, ihL, ihR⟩)
      simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, h, rfl⟩

private theorem generates_to_cnftree {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
    {G : CNFGrammar (Fin n) N} (hacyc : IsAcyclicCNF G) :
    ∀ (r : Nat) (A : N), cnfRank G A ≤ r → ∀ (w : List (Fin n)),
      Generates G.nonemptyCFG A w → ∃ t : CNFTree G A, t.yield = w := by
  intro r
  induction r with
  | zero =>
      intro A hr w hgen
      have h0 : cnfRank G A = 0 := Nat.eq_zero_of_le_zero hr
      obtain ⟨rhs, hrG, hrhs⟩ := generates_iff_exists_rule.mp hgen
      simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hrG
      rcases hrG with ⟨⟨A', B, C⟩, hmem, hEq⟩ | ⟨⟨A', a⟩, hmem, hEq⟩
      · have hlt := cnfRank_lt_of_binRule hacyc hmem
        have hAeq : A' = A := (Prod.mk.inj hEq).1
        rw [hAeq] at hlt
        omega
      · have hAeq : A' = A := (Prod.mk.inj hEq).1
        have hrhsEq : [Sum.inl a] = rhs := (Prod.mk.inj hEq).2
        subst hrhsEq
        rw [hAeq] at hmem
        exact ⟨CNFTree.term hmem, (gen_singleton_term_iff.mp hrhs).symm⟩
  | succ r ih =>
      intro A hr w hgen
      obtain ⟨rhs, hrG, hrhs⟩ := generates_iff_exists_rule.mp hgen
      simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hrG
      rcases hrG with ⟨⟨A', B, C⟩, hmem, hEq⟩ | ⟨⟨A', a⟩, hmem, hEq⟩
      · have hAeq : A' = A := (Prod.mk.inj hEq).1
        have hrhsEq : [Sum.inr B, Sum.inr C] = rhs := (Prod.mk.inj hEq).2
        subst hrhsEq
        rw [hAeq] at hmem
        rcases gen_pair_nonterm_iff.mp hrhs with ⟨w₁, w₂, rfl, hgB, hgC⟩
        have hlt := cnfRank_lt_of_binRule hacyc hmem
        rcases ih B (by omega) w₁ hgB with ⟨tL, htL⟩
        rcases ih C (by omega) w₂ hgC with ⟨tR, htR⟩
        exact ⟨CNFTree.bin hmem tL tR, by simp [CNFTree.yield, htL, htR]⟩
      · have hAeq : A' = A := (Prod.mk.inj hEq).1
        have hrhsEq : [Sum.inl a] = rhs := (Prod.mk.inj hEq).2
        subst hrhsEq
        rw [hAeq] at hmem
        exact ⟨CNFTree.term hmem, (gen_singleton_term_iff.mp hrhs).symm⟩

-- One-hole derivation context inside a CNF tree rooted at `G.start`.
private inductive CNFCtx {n : Nat} {N : Type} (G : CNFGrammar (Fin n) N) : N → Type
  | hole : CNFCtx G G.start
  | left {A B C : N} : (A, B, C) ∈ G.binRules → CNFTree G C → CNFCtx G A → CNFCtx G B
  | right {A B C : N} : (A, B, C) ∈ G.binRules → CNFTree G B → CNFCtx G A → CNFCtx G C

private def CNFCtx.pre {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N} :
    {A : N} → CNFCtx G A → List (Fin n)
  | _, .hole => []
  | _, .left _ _ ctx => ctx.pre
  | _, .right _ tL ctx => ctx.pre ++ tL.yield

private def CNFCtx.suf {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N} :
    {A : N} → CNFCtx G A → List (Fin n)
  | _, .hole => []
  | _, .left _ tR ctx => tR.yield ++ ctx.suf
  | _, .right _ _ ctx => ctx.suf

private def CNFCtx.plug {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N} :
    {A : N} → CNFCtx G A → CNFTree G A → CNFTree G G.start
  | _, .hole, t => t
  | _, .left hr tR ctx, t => ctx.plug (.bin hr t tR)
  | _, .right hr tL ctx, t => ctx.plug (.bin hr tL t)

private theorem cnftree_plug_yield {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N}
    {A : N} (ctx : CNFCtx G A) (t : CNFTree G A) :
    (ctx.plug t).yield = ctx.pre ++ t.yield ++ ctx.suf := by
  induction ctx with
  | hole => simp [CNFCtx.plug, CNFCtx.pre, CNFCtx.suf]
  | left hr tR ctx ih =>
      simp only [CNFCtx.plug, CNFCtx.pre, CNFCtx.suf, ih, CNFTree.yield, List.append_assoc]
  | right hr tL ctx ih =>
      simp only [CNFCtx.plug, CNFCtx.pre, CNFCtx.suf, ih, CNFTree.yield, List.append_assoc]

-- Swap left/right children across two CNF derivations using the same binary rule.
private theorem cnf_same_rule_plug {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N}
    {r₁ r₂ : {x : N × N × N // x ∈ G.binRules}} (hr : r₁ = r₂)
    (ctx₂ : CNFCtx G r₂.1.1) (tL₂ : CNFTree G r₂.1.2.1) (tR₂ : CNFTree G r₂.1.2.2)
    (tL₁ : CNFTree G r₁.1.2.1) (tR₁ : CNFTree G r₁.1.2.2) :
    (∃ tLp : CNFTree G G.start, tLp.yield = ctx₂.pre ++ tL₁.yield ++ tR₂.yield ++ ctx₂.suf) ∧
    (∃ tRp : CNFTree G G.start, tRp.yield = ctx₂.pre ++ tL₂.yield ++ tR₁.yield ++ ctx₂.suf) := by
  subst hr
  exact ⟨⟨(CNFCtx.left r₁.2 tR₂ ctx₂).plug tL₁, by
    simp [cnftree_plug_yield, CNFCtx.pre, CNFCtx.suf, List.append_assoc]⟩,
    ⟨(CNFCtx.right r₁.2 tL₂ ctx₂).plug tR₁, by
    simp [cnftree_plug_yield, CNFCtx.pre, CNFCtx.suf, List.append_assoc]⟩⟩

-- Find a lowest binary node in `t` whose yield has length `≥ 2n`.
private theorem cnftree_lowest_ge_2n {n : Nat} {N : Type} {G : CNFGrammar (Fin n) N}
    (hn : 1 ≤ n) {A : N} (ctx : CNFCtx G A) (t : CNFTree G A) (hlen : 2 * n ≤ t.yield.length) :
    ∃ (r : {x : N × N × N // x ∈ G.binRules}) (ctx' : CNFCtx G r.1.1)
      (tL : CNFTree G r.1.2.1) (tR : CNFTree G r.1.2.2),
      tL.yield.length < 2 * n ∧ tR.yield.length < 2 * n ∧
        2 * n ≤ tL.yield.length + tR.yield.length ∧
        (ctx'.plug (.bin r.2 tL tR)).yield = (ctx.plug t).yield := by
  induction t with
  | term _ =>
      simp [CNFTree.yield] at hlen
      omega
  | bin hr tL tR ihL ihR =>
      by_cases hL : 2 * n ≤ tL.yield.length
      · rcases ihL (CNFCtx.left hr tR ctx) hL with ⟨r, ctx', a, b, ha, hb, hab, heq⟩
        exact ⟨r, ctx', a, b, ha, hb, hab, by simpa [CNFCtx.plug] using heq⟩
      · by_cases hR : 2 * n ≤ tR.yield.length
        · rcases ihR (CNFCtx.right hr tL ctx) hR with ⟨r, ctx', a, b, ha, hb, hab, heq⟩
          exact ⟨r, ctx', a, b, ha, hb, hab, by simpa [CNFCtx.plug] using heq⟩
        · simp [CNFTree.yield] at hlen
          exact ⟨⟨(_, _, _), hr⟩, ctx, tL, tR, by omega, by omega, hlen, rfl⟩

/-- Repaired Theorem 10 (CFG version): any acyclic CNF grammar generating `L₁ ∩ L₂` needs
`n^n ≤ G.binRules.length * (n + 1)` binary productions (and `n^n / (2n + 1) ≤ G.binRules.length`). -/
theorem thm10_cnf_binRules_lb {n : Nat} (hn : 1 ≤ n) {N : Type} [Fintype N] [DecidableEq N]
    (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G)
    (hlang : ∀ x, x ∈ G.toCFG.lang ↔ (langL1 n x ∧ langL2 n x)) :
    n ^ n ≤ G.binRules.length * (n + 1) ∧ n ^ n / (2 * n + 1) ≤ G.binRules.length := by
  have hno_eps : G.acceptsEmpty = false := by
    by_contra htrue
    have hacc : G.acceptsEmpty = true := Bool.eq_true_of_not_eq_false htrue
    have hmem : ([] : List (Fin n)) ∈ G.toCFG.lang := by
      rw [mem_lang_iff_generates]
      refine Generates.rule ?_ Gen.nil
      simp [CNFGrammar.toCFG, hacc]
    rcases eq_thm10Word_of_inter ((hlang []).mp hmem) with ⟨u, hu⟩
    have hl := congrArg List.length hu
    rw [thm10Word_length] at hl
    simp at hl
    omega
  have htoCFG_eq : G.toCFG = G.nonemptyCFG := by
    have heps : (if G.acceptsEmpty = true then
        [(G.start, ([] : List (CS63DyckAndCFGCore.Symbol (Fin n) N)))] else []) = [] := by
      simp [hno_eps]
    dsimp only [CNFGrammar.toCFG, CNFGrammar.nonemptyCFG]
    rw [heps, List.append_nil]
  have hlang' : ∀ x, Generates G.nonemptyCFG G.start x ↔ (langL1 n x ∧ langL2 n x) := by
    intro x
    rw [← hlang x, mem_lang_iff_generates, htoCFG_eq]
    rfl
  have hchoose : ∀ w : Fin n → Fin n,
      ∃ (r : {x : N × N × N // x ∈ G.binRules}) (ctx : CNFCtx G r.1.1)
        (tL : CNFTree G r.1.2.1) (tR : CNFTree G r.1.2.2),
        tL.yield.length < 2 * n ∧ tR.yield.length < 2 * n ∧
          2 * n ≤ tL.yield.length + tR.yield.length ∧
          ctx.pre.length ≤ n ∧
          ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf = thm10Word n w := by
    intro w
    have hgen := (hlang' (thm10Word n w)).mpr (thm10Word_mem_inter n w)
    rcases generates_to_cnftree hacyc (Fintype.card N) G.start (cnfRank_lt_card G G.start)
      (thm10Word n w) hgen with ⟨t, ht⟩
    have hlen : 2 * n ≤ t.yield.length := by rw [ht, thm10Word_length]; omega
    rcases cnftree_lowest_ge_2n hn CNFCtx.hole t hlen with
      ⟨r, ctx, tL, tR, htL, htR, hsum, hplug⟩
    have heq : ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf = thm10Word n w := by
      have hp := cnftree_plug_yield ctx (.bin r.2 tL tR)
      simp only [CNFTree.yield, List.append_assoc] at hp hplug ⊢
      rw [← hp, hplug, CNFCtx.plug, ht]
    have hl3 : (ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf).length = 3 * n := by
      rw [heq, thm10Word_length]
    simp only [List.length_append] at hl3
    exact ⟨r, ctx, tL, tR, htL, htR, hsum, by omega, heq⟩
  choose rOf ctxOf tLOf tROf hspecOf using hchoose
  let f : (Fin n → Fin n) → {x : N × N × N // x ∈ G.binRules} × Fin (n + 1) :=
    fun w => (rOf w, ⟨(ctxOf w).pre.length, Nat.lt_succ_of_le (hspecOf w).2.2.2.1⟩)
  have hlb : n ^ n ≤ Fintype.card {x : N × N × N // x ∈ G.binRules} * (n + 1) := by
    refine thm10_cross_subst_injective f ?_
    intro w w' hfw
    have hr_eq : rOf w = rOf w' := congrArg Prod.fst hfw
    have ha_eq : (ctxOf w).pre.length = (ctxOf w').pre.length :=
      Fin.mk.inj (congrArg Prod.snd hfw)
    rcases cnf_same_rule_plug hr_eq (ctxOf w') (tLOf w') (tROf w') (tLOf w) (tROf w) with
      ⟨⟨tLp, htLp⟩, ⟨tRp, htRp⟩⟩
    have hL_mem : langL1 n tLp.yield ∧ langL2 n tLp.yield :=
      (hlang' _).mp (cnftree_to_generates tLp)
    have hR_mem : langL1 n tRp.yield ∧ langL2 n tRp.yield :=
      (hlang' _).mp (cnftree_to_generates tRp)
    have hw_eq := (hspecOf w).2.2.2.2
    have heq' := (hspecOf w').2.2.2.2
    have hlen_w : (ctxOf w).pre.length + (tLOf w).yield.length + (tROf w).yield.length +
        (ctxOf w).suf.length = 3 * n := by
      have := congrArg List.length hw_eq
      simpa [List.length_append, thm10Word_length, Nat.add_assoc] using this
    have hlen' : (ctxOf w').pre.length + (tLOf w').yield.length + (tROf w').yield.length +
        (ctxOf w').suf.length = 3 * n := by
      have := congrArg List.length heq'
      simpa [List.length_append, thm10Word_length, Nat.add_assoc] using this
    have hL_len : (tLOf w).yield.length = (tLOf w').yield.length := by
      rcases eq_thm10Word_of_inter hL_mem with ⟨u, hu⟩
      have hl := congrArg List.length (htLp.symm.trans hu)
      simp only [List.length_append, thm10Word_length] at hl
      omega
    have hR_len : (tROf w).yield.length = (tROf w').yield.length := by
      rcases eq_thm10Word_of_inter hR_mem with ⟨u, hu⟩
      have hl := congrArg List.length (htRp.symm.trans hu)
      simp only [List.length_append, thm10Word_length] at hl
      omega
    let b := (f w).2.val + (tLOf w).yield.length
    let c := b + (tROf w).yield.length
    have hf_val : (f w).2.val = (ctxOf w).pre.length := rfl
    have hba2 : b - (f w).2.val < 2 * n := by dsimp only [b]; have := (hspecOf w).1; omega
    have hcb2 : c - b < 2 * n := by dsimp only [c]; have := (hspecOf w).2.1; omega
    have hca2 : 2 * n ≤ c - (f w).2.val := by dsimp only [c, b]; have := (hspecOf w).2.2.1; omega
    refine ⟨b, c, by omega, by omega, by dsimp only [c, b]; omega, hba2, hcb2, hca2, ?_, ?_⟩
    · refine ⟨(ctxOf w').pre ++ (tLOf w).yield ++ (tROf w').yield ++ (ctxOf w').suf,
        by simp only [List.length_append]; omega, htLp ▸ hL_mem, fun j hj => ?_⟩
      exact four_block_swap_left (ctxOf w).pre (tLOf w).yield (tROf w).yield (ctxOf w).suf
        (ctxOf w').pre (tLOf w').yield (tROf w').yield (ctxOf w').suf w w'
        ha_eq hL_len hw_eq heq' j hj
    · refine ⟨(ctxOf w').pre ++ (tLOf w').yield ++ (tROf w).yield ++ (ctxOf w').suf,
        by simp only [List.length_append]; omega, htRp ▸ hR_mem, fun j hj => ?_⟩
      exact four_block_swap_right (ctxOf w).pre (tLOf w).yield (tROf w).yield (ctxOf w).suf
        (ctxOf w').pre (tLOf w').yield (tROf w').yield (ctxOf w').suf w w'
        ha_eq hL_len hR_len hw_eq heq' j hj
  have hcard_rules : Fintype.card {x : N × N × N // x ∈ G.binRules} ≤ G.binRules.length := by
    have heqv := Fintype.card_le_of_injective
      (fun (x : {x : N × N × N // x ∈ G.binRules}) => (⟨G.binRules.idxOf x.1,
        List.idxOf_lt_length_of_mem x.2⟩ : Fin G.binRules.length))
      (fun a b h => by
        apply Subtype.ext
        have hidx : G.binRules.idxOf a.1 = G.binRules.idxOf b.1 := Fin.mk.inj h
        have ha := List.getElem_idxOf (xs := G.binRules) (List.idxOf_lt_length_of_mem a.2)
        have hb := List.getElem_idxOf (xs := G.binRules) (List.idxOf_lt_length_of_mem b.2)
        have hget : G.binRules[G.binRules.idxOf a.1]'(List.idxOf_lt_length_of_mem a.2) =
            G.binRules[G.binRules.idxOf b.1]'(List.idxOf_lt_length_of_mem b.2) := by
          congr 1
        rw [ha, hb] at hget
        exact hget)
    simpa using heqv
  have h1 : n ^ n ≤ G.binRules.length * (n + 1) :=
    le_trans hlb (Nat.mul_le_mul_right (n + 1) hcard_rules)
  have h2 : n ^ n ≤ G.binRules.length * (2 * n + 1) :=
    le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_comm] at h2
  exact ⟨h1, Nat.div_le_of_le_mul h2⟩

-- Explicit parse tree for a monotone `NCCircuit ℚ n`.
private inductive CircTree {n : Nat} (C : NCCircuit ℚ n) : Fin C.size → Type
  | const {v : Fin C.size} {q : ℚ} : C.gate v = .const q → q ≠ 0 → CircTree C v
  | var {v : Fin C.size} {i : Fin n} : C.gate v = .var i → CircTree C v
  | addL {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .add a b → CircTree C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ → CircTree C v
  | addR {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .add a b → CircTree C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ → CircTree C v
  | mul {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .mul a b →
      CircTree C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ →
      CircTree C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ →
      CircTree C v

private def CircTree.yield {n : Nat} {C : NCCircuit ℚ n} :
    {v : Fin C.size} → CircTree C v → List (Fin n)
  | _, .const _ _ => []
  | _, .var (i := i) _ => [i]
  | _, .addL _ t => t.yield
  | _, .addR _ t => t.yield
  | _, .mul _ tL tR => tL.yield ++ tR.yield

private theorem circtree_to_ncCoeff_pos {n : Nat} {C : NCCircuit ℚ n} (hmono : IsMonotoneCircuit C) :
    ∀ {v : Fin C.size} (t : CircTree C v), 0 < ncCoeff t.yield (C.evalGate v)
  | v, .const hCg hq => by
      have hnn := monotone_ncCoeff_gate_nonneg C hmono v.val v.isLt []
      rw [C.evalGate_const _ _ hCg, ncCoeff_ncConst] at hnn ⊢
      simp only [CircTree.yield, ↓reduceIte] at hnn ⊢
      exact lt_of_le_of_ne hnn hq.symm
  | _, .var hCg => by
      rw [C.evalGate_var _ _ hCg, ncCoeff_ncVar]
      simp [CircTree.yield]
  | v, @CircTree.addL _ _ _ a b hCg t => by
      rw [C.evalGate_add _ _ _ hCg, ncCoeff_add]
      dsimp only [CircTree.yield]
      have ih := circtree_to_ncCoeff_pos hmono t
      have hnn := monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt v.isLt) t.yield
      exact add_pos_of_pos_of_nonneg ih hnn
  | v, @CircTree.addR _ _ _ a b hCg t => by
      rw [C.evalGate_add _ _ _ hCg, ncCoeff_add]
      dsimp only [CircTree.yield]
      have ih := circtree_to_ncCoeff_pos hmono t
      have hnn := monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt v.isLt) t.yield
      exact add_pos_of_nonneg_of_pos hnn ih
  | v, @CircTree.mul _ _ _ a b hCg tL tR => by
      rw [C.evalGate_mul _ _ _ hCg, ncCoeff_mul]
      dsimp only [CircTree.yield]
      have ihL := circtree_to_ncCoeff_pos hmono tL
      have ihR := circtree_to_ncCoeff_pos hmono tR
      let idx : Fin ((tL.yield ++ tR.yield).length + 1) := ⟨tL.yield.length, by simp⟩
      have hpos : 0 < ncCoeff ((tL.yield ++ tR.yield).take idx.val)
            (C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩) *
          ncCoeff ((tL.yield ++ tR.yield).drop idx.val)
            (C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩) := by
        simp only [idx, List.take_left, List.drop_left]
        exact mul_pos ihL ihR
      exact Finset.sum_pos' (fun j _ => mul_nonneg
        (monotone_ncCoeff_gate_nonneg C hmono a.val (Nat.lt_trans a.isLt v.isLt) _)
        (monotone_ncCoeff_gate_nonneg C hmono b.val (Nat.lt_trans b.isLt v.isLt) _))
        ⟨idx, Finset.mem_univ _, hpos⟩

private theorem ncCoeff_ne_zero_to_circtree {n : Nat} (C : NCCircuit ℚ n) :
    ∀ (k : Nat) (hk : k < C.size) (w : List (Fin n)),
      ncCoeff w (C.evalGate ⟨k, hk⟩) ≠ 0 → ∃ t : CircTree C ⟨k, hk⟩, t.yield = w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk w hw
      cases hCg : C.gate ⟨k, hk⟩ with
      | const q =>
          rw [C.evalGate_const _ _ hCg, ncCoeff_ncConst] at hw
          split_ifs at hw with hw0
          · subst hw0; exact ⟨CircTree.const hCg hw, rfl⟩
          · exact absurd rfl hw
      | var i =>
          rw [C.evalGate_var _ _ hCg, ncCoeff_ncVar] at hw
          split_ifs at hw with hwi
          · subst hwi; exact ⟨CircTree.var hCg, rfl⟩
          · exact absurd rfl hw
      | add a b =>
          rw [C.evalGate_add _ _ _ hCg, ncCoeff_add] at hw
          by_cases ha : ncCoeff w (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩) = 0
          · have hb : ncCoeff w (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩) ≠ 0 := by
              intro h0; exact hw (by rw [ha, h0, add_zero])
            rcases ih b.val b.isLt (Nat.lt_trans b.isLt hk) w hb with ⟨tb, htb⟩
            exact ⟨CircTree.addR hCg tb, htb⟩
          · rcases ih a.val a.isLt (Nat.lt_trans a.isLt hk) w ha with ⟨ta, hta⟩
            exact ⟨CircTree.addL hCg ta, hta⟩
      | mul a b =>
          rw [C.evalGate_mul _ _ _ hCg, ncCoeff_mul] at hw
          have hex : ∃ j : Fin (w.length + 1),
              ncCoeff (w.take j.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩) *
                ncCoeff (w.drop j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hw (Finset.sum_eq_zero fun j _ => hall j)
          rcases hex with ⟨j, hj⟩
          have ha : ncCoeff (w.take j.val) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩) ≠ 0 :=
            fun h0 => hj (by rw [h0, zero_mul])
          have hb : ncCoeff (w.drop j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩) ≠ 0 :=
            fun h0 => hj (by rw [h0, mul_zero])
          rcases ih a.val a.isLt (Nat.lt_trans a.isLt hk) (w.take j.val) ha with ⟨ta, hta⟩
          rcases ih b.val b.isLt (Nat.lt_trans b.isLt hk) (w.drop j.val) hb with ⟨tb, htb⟩
          exact ⟨CircTree.mul hCg ta tb, by simp [CircTree.yield, hta, htb, List.take_append_drop]⟩

-- One-hole parse-tree context inside a circuit `C` rooted at `C.out`.
private inductive CircCtx {n : Nat} (C : NCCircuit ℚ n) : Fin C.size → Type
  | hole : CircCtx C C.out
  | addL {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .add a b → CircCtx C v → CircCtx C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩
  | addR {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .add a b → CircCtx C v → CircCtx C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩
  | mulL {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .mul a b → CircTree C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ →
      CircCtx C v → CircCtx C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩
  | mulR {v : Fin C.size} {a b : Fin v.val} :
      C.gate v = .mul a b → CircTree C ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ →
      CircCtx C v → CircCtx C ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩

private def CircCtx.pre {n : Nat} {C : NCCircuit ℚ n} : {v : Fin C.size} → CircCtx C v → List (Fin n)
  | _, .hole => []
  | _, .addL _ ctx => ctx.pre
  | _, .addR _ ctx => ctx.pre
  | _, .mulL _ _ ctx => ctx.pre
  | _, .mulR _ tL ctx => ctx.pre ++ tL.yield

private def CircCtx.suf {n : Nat} {C : NCCircuit ℚ n} : {v : Fin C.size} → CircCtx C v → List (Fin n)
  | _, .hole => []
  | _, .addL _ ctx => ctx.suf
  | _, .addR _ ctx => ctx.suf
  | _, .mulL _ tR ctx => tR.yield ++ ctx.suf
  | _, .mulR _ _ ctx => ctx.suf

private def CircCtx.plug {n : Nat} {C : NCCircuit ℚ n} :
    {v : Fin C.size} → CircCtx C v → CircTree C v → CircTree C C.out
  | _, .hole, t => t
  | _, .addL hCg ctx, t => ctx.plug (.addL hCg t)
  | _, .addR hCg ctx, t => ctx.plug (.addR hCg t)
  | _, .mulL hCg tR ctx, t => ctx.plug (.mul hCg t tR)
  | _, .mulR hCg tL ctx, t => ctx.plug (.mul hCg tL t)

private theorem circtree_plug_yield {n : Nat} {C : NCCircuit ℚ n}
    {v : Fin C.size} (ctx : CircCtx C v) (t : CircTree C v) :
    (ctx.plug t).yield = ctx.pre ++ t.yield ++ ctx.suf := by
  induction ctx with
  | hole => simp [CircCtx.plug, CircCtx.pre, CircCtx.suf]
  | addL _ _ ih => simp only [CircCtx.plug, CircCtx.pre, CircCtx.suf, ih, CircTree.yield]
  | addR _ _ ih => simp only [CircCtx.plug, CircCtx.pre, CircCtx.suf, ih, CircTree.yield]
  | mulL _ _ _ ih => simp only [CircCtx.plug, CircCtx.pre, CircCtx.suf, ih, CircTree.yield, List.append_assoc]
  | mulR _ _ _ ih => simp only [CircCtx.plug, CircCtx.pre, CircCtx.suf, ih, CircTree.yield, List.append_assoc]

-- Find a lowest `mul` gate in a circuit parse tree whose yield has length `≥ 2n`.
private theorem circtree_lowest_mul_ge_2n {n : Nat} {C : NCCircuit ℚ n} (hn : 1 ≤ n)
    {v : Fin C.size} (ctx : CircCtx C v) (t : CircTree C v) (hlen : 2 * n ≤ t.yield.length) :
    ∃ (g : Fin C.size) (a b : Fin g.val) (hg : C.gate g = .mul a b) (ctx' : CircCtx C g)
      (tL : CircTree C ⟨a.val, Nat.lt_trans a.isLt g.isLt⟩)
      (tR : CircTree C ⟨b.val, Nat.lt_trans b.isLt g.isLt⟩),
      tL.yield.length < 2 * n ∧ tR.yield.length < 2 * n ∧
        2 * n ≤ tL.yield.length + tR.yield.length ∧
        (ctx'.plug (.mul hg tL tR)).yield = (ctx.plug t).yield := by
  induction t with
  | const _ _ => simp [CircTree.yield] at hlen; omega
  | var _ => simp [CircTree.yield] at hlen; omega
  | addL hCg tSub ih =>
      rcases ih (CircCtx.addL hCg ctx) hlen with ⟨g, a, b, hg, ctx', tL, tR, ha, hb, hab, heq⟩
      exact ⟨g, a, b, hg, ctx', tL, tR, ha, hb, hab, by simpa [CircCtx.plug] using heq⟩
  | addR hCg tSub ih =>
      rcases ih (CircCtx.addR hCg ctx) hlen with ⟨g, a, b, hg, ctx', tL, tR, ha, hb, hab, heq⟩
      exact ⟨g, a, b, hg, ctx', tL, tR, ha, hb, hab, by simpa [CircCtx.plug] using heq⟩
  | mul hCg tL tR ihL ihR =>
      by_cases hL : 2 * n ≤ tL.yield.length
      · rcases ihL (CircCtx.mulL hCg tR ctx) hL with ⟨g, a, b, hg, ctx', uL, uR, ha, hb, hab, heq⟩
        exact ⟨g, a, b, hg, ctx', uL, uR, ha, hb, hab, by simpa [CircCtx.plug] using heq⟩
      · by_cases hR : 2 * n ≤ tR.yield.length
        · rcases ihR (CircCtx.mulR hCg tL ctx) hR with ⟨g, a, b, hg, ctx', uL, uR, ha, hb, hab, heq⟩
          exact ⟨g, a, b, hg, ctx', uL, uR, ha, hb, hab, by simpa [CircCtx.plug] using heq⟩
        · simp [CircTree.yield] at hlen
          exact ⟨_, _, _, hCg, ctx, tL, tR, by omega, by omega, hlen, rfl⟩

-- Swap left/right subcircuits across two parse trees sharing the same `mul` gate.
private theorem circ_same_mul_plug {n : Nat} {C : NCCircuit ℚ n}
    {g₁ g₂ : Fin C.size} (hg : g₁ = g₂)
    {a₁ b₁ : Fin g₁.val} {a₂ b₂ : Fin g₂.val}
    (hg₁ : C.gate g₁ = .mul a₁ b₁) (hg₂ : C.gate g₂ = .mul a₂ b₂)
    (ctx₂ : CircCtx C g₂)
    (tL₂ : CircTree C ⟨a₂.val, Nat.lt_trans a₂.isLt g₂.isLt⟩)
    (tR₂ : CircTree C ⟨b₂.val, Nat.lt_trans b₂.isLt g₂.isLt⟩)
    (tL₁ : CircTree C ⟨a₁.val, Nat.lt_trans a₁.isLt g₁.isLt⟩)
    (tR₁ : CircTree C ⟨b₁.val, Nat.lt_trans b₁.isLt g₁.isLt⟩) :
    (∃ tLp : CircTree C C.out, tLp.yield = ctx₂.pre ++ tL₁.yield ++ tR₂.yield ++ ctx₂.suf) ∧
    (∃ tRp : CircTree C C.out, tRp.yield = ctx₂.pre ++ tL₂.yield ++ tR₁.yield ++ ctx₂.suf) := by
  subst hg
  have hEq : (NCGate.mul a₁ b₁ : NCGate ℚ n g₁.val) = .mul a₂ b₂ := hg₁.symm.trans hg₂
  injection hEq with ha hb
  subst ha hb
  exact ⟨⟨(CircCtx.mulL hg₁ tR₂ ctx₂).plug tL₁, by
    simp [circtree_plug_yield, CircCtx.pre, CircCtx.suf, List.append_assoc]⟩,
    ⟨(CircCtx.mulR hg₁ tL₂ ctx₂).plug tR₁, by
    simp [circtree_plug_yield, CircCtx.pre, CircCtx.suf, List.append_assoc]⟩⟩

/-- Repaired Theorem 10 (Monotone circuit version): any monotone circuit `C : NCCircuit ℚ n`
whose formal support equals `L₁ ∩ L₂ = {w w^R w | |w| = n}` must satisfy `n^n ≤ C.size * (n + 1)`
and `n^n / (2n + 1) ≤ C.size`. -/
theorem thm10_monotone_hadamard_lb {n : Nat} (hn : 1 ≤ n) (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C)
    (hsupp : ∀ x, ncCoeff x C.evalOut ≠ 0 ↔ (langL1 n x ∧ langL2 n x)) :
    n ^ n ≤ C.size * (n + 1) ∧ n ^ n / (2 * n + 1) ≤ C.size := by
  have htree_mem : ∀ t : CircTree C C.out, langL1 n t.yield ∧ langL2 n t.yield := by
    intro t
    exact (hsupp t.yield).mp (ne_of_gt (circtree_to_ncCoeff_pos hmono t))
  have hchoose : ∀ w : Fin n → Fin n,
      ∃ (g : Fin C.size) (a b : Fin g.val) (hg : C.gate g = .mul a b) (ctx : CircCtx C g)
        (tL : CircTree C ⟨a.val, Nat.lt_trans a.isLt g.isLt⟩)
        (tR : CircTree C ⟨b.val, Nat.lt_trans b.isLt g.isLt⟩),
        tL.yield.length < 2 * n ∧ tR.yield.length < 2 * n ∧
          2 * n ≤ tL.yield.length + tR.yield.length ∧
          ctx.pre.length ≤ n ∧
          ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf = thm10Word n w := by
    intro w
    have hnz : ncCoeff (thm10Word n w) C.evalOut ≠ 0 :=
      (hsupp (thm10Word n w)).mpr (thm10Word_mem_inter n w)
    rcases ncCoeff_ne_zero_to_circtree C C.out.val C.out.isLt (thm10Word n w) hnz with ⟨t, ht⟩
    have hlen : 2 * n ≤ t.yield.length := by rw [ht, thm10Word_length]; omega
    rcases circtree_lowest_mul_ge_2n hn CircCtx.hole t hlen with
      ⟨g, a, b, hg, ctx, tL, tR, htL, htR, hsum, hplug⟩
    have heq : ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf = thm10Word n w := by
      have hp := circtree_plug_yield ctx (.mul hg tL tR)
      simp only [CircTree.yield, List.append_assoc] at hp hplug ⊢
      rw [← hp, hplug, CircCtx.plug, ht]
    have hl3 : (ctx.pre ++ tL.yield ++ tR.yield ++ ctx.suf).length = 3 * n := by
      rw [heq, thm10Word_length]
    simp only [List.length_append] at hl3
    exact ⟨g, a, b, hg, ctx, tL, tR, htL, htR, hsum, by omega, heq⟩
  choose gOf aOf bOf hgOf ctxOf tLOf tROf hspecOf using hchoose
  let f : (Fin n → Fin n) → Fin C.size × Fin (n + 1) :=
    fun w => (gOf w, ⟨(ctxOf w).pre.length, Nat.lt_succ_of_le (hspecOf w).2.2.2.1⟩)
  have hlb : n ^ n ≤ Fintype.card (Fin C.size) * (n + 1) := by
    refine thm10_cross_subst_injective f ?_
    intro w w' hfw
    have hg_eq : gOf w = gOf w' := congrArg Prod.fst hfw
    have ha_eq : (ctxOf w).pre.length = (ctxOf w').pre.length :=
      Fin.mk.inj (congrArg Prod.snd hfw)
    rcases circ_same_mul_plug hg_eq (hgOf w) (hgOf w') (ctxOf w')
        (tLOf w') (tROf w') (tLOf w) (tROf w) with
      ⟨⟨tLp, htLp⟩, ⟨tRp, htRp⟩⟩
    have hL_mem := htree_mem tLp
    have hR_mem := htree_mem tRp
    have hw_eq := (hspecOf w).2.2.2.2
    have heq' := (hspecOf w').2.2.2.2
    have hlen_w : (ctxOf w).pre.length + (tLOf w).yield.length + (tROf w).yield.length +
        (ctxOf w).suf.length = 3 * n := by
      have := congrArg List.length hw_eq
      simpa [List.length_append, thm10Word_length, Nat.add_assoc] using this
    have hlen' : (ctxOf w').pre.length + (tLOf w').yield.length + (tROf w').yield.length +
        (ctxOf w').suf.length = 3 * n := by
      have := congrArg List.length heq'
      simpa [List.length_append, thm10Word_length, Nat.add_assoc] using this
    have hL_len : (tLOf w).yield.length = (tLOf w').yield.length := by
      rcases eq_thm10Word_of_inter hL_mem with ⟨u, hu⟩
      have hl := congrArg List.length (htLp.symm.trans hu)
      simp only [List.length_append, thm10Word_length] at hl
      omega
    have hR_len : (tROf w).yield.length = (tROf w').yield.length := by
      rcases eq_thm10Word_of_inter hR_mem with ⟨u, hu⟩
      have hl := congrArg List.length (htRp.symm.trans hu)
      simp only [List.length_append, thm10Word_length] at hl
      omega
    let b := (f w).2.val + (tLOf w).yield.length
    let c := b + (tROf w).yield.length
    have hf_val : (f w).2.val = (ctxOf w).pre.length := rfl
    have hba2 : b - (f w).2.val < 2 * n := by dsimp only [b]; have := (hspecOf w).1; omega
    have hcb2 : c - b < 2 * n := by dsimp only [c]; have := (hspecOf w).2.1; omega
    have hca2 : 2 * n ≤ c - (f w).2.val := by dsimp only [c, b]; have := (hspecOf w).2.2.1; omega
    refine ⟨b, c, by omega, by omega, by dsimp only [c, b]; omega, hba2, hcb2, hca2, ?_, ?_⟩
    · refine ⟨(ctxOf w').pre ++ (tLOf w).yield ++ (tROf w').yield ++ (ctxOf w').suf,
        by simp only [List.length_append]; omega, htLp ▸ hL_mem, fun j hj => ?_⟩
      exact four_block_swap_left (ctxOf w).pre (tLOf w).yield (tROf w).yield (ctxOf w).suf
        (ctxOf w').pre (tLOf w').yield (tROf w').yield (ctxOf w').suf w w'
        ha_eq hL_len hw_eq heq' j hj
    · refine ⟨(ctxOf w').pre ++ (tLOf w').yield ++ (tROf w).yield ++ (ctxOf w').suf,
        by simp only [List.length_append]; omega, htRp ▸ hR_mem, fun j hj => ?_⟩
      exact four_block_swap_right (ctxOf w).pre (tLOf w).yield (tROf w).yield (ctxOf w).suf
        (ctxOf w').pre (tLOf w').yield (tROf w').yield (ctxOf w').suf w w'
        ha_eq hL_len hR_len hw_eq heq' j hj
  rw [Fintype.card_fin] at hlb
  have h2 : n ^ n ≤ C.size * (2 * n + 1) :=
    le_trans hlb (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_comm] at h2
  exact ⟨hlb, Nat.div_le_of_le_mul h2⟩

/-- Combined Theorem 10 separation: `circL1 n` and `circL2 n` are `O(n²)` monotone circuits,
while any monotone circuit `C` computing the support of `ncHadamard circL1.evalOut circL2.evalOut`
must have size at least `n^n / (2n + 1)` (and `2^n / (2n + 1)` for `2 ≤ n`). -/
theorem thm10_monotone_hadamard_separation {n : Nat} (hn : 1 ≤ n) (C : NCCircuit ℚ n)
    (hmono : IsMonotoneCircuit C)
    (hsupp : ∀ x, ncCoeff x C.evalOut ≠ 0 ↔
      ncCoeff x (ncHadamard (circL1 n).evalOut (circL2 n).evalOut) ≠ 0) :
    IsMonotoneCircuit (circL1 n) ∧ IsMonotoneCircuit (circL2 n) ∧
      (circL1 n).size ≤ 3 * n * n + 4 * n + 3 ∧
      (circL2 n).size ≤ 3 * n * n + 4 * n + 3 ∧
      n ^ n ≤ C.size * (n + 1) ∧ n ^ n / (2 * n + 1) ≤ C.size ∧
      (2 ≤ n → 2 ^ n / (2 * n + 1) ≤ C.size) := by
  have hsupp' : ∀ x, ncCoeff x C.evalOut ≠ 0 ↔ (langL1 n x ∧ langL2 n x) := by
    intro x
    rw [hsupp x, ncCoeff_ncHadamard_circL1_circL2, mem_langL1_inter_langL2_iff]
    by_cases h : ∃ w : List (Fin n), w.length = n ∧ x = w ++ w.reverse ++ w
    · simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
  have hlb := thm10_monotone_hadamard_lb hn C hmono hsupp'
  refine ⟨circL1_monotone n, circL2_monotone n, circL1_size_le n, circL2_size_le n, hlb.1, hlb.2,
    fun hn2 => le_trans (Nat.div_le_div_right (Nat.pow_le_pow_left hn2 n)) hlb.2⟩

/-- Explicit `n = 4, k = 2` counterexample showing that fixing a single nonterminal `A` and
length/offset shift without offset equality fails injectivity: `w₁ = ![0, 1, 1, 0]` at `[0, 8)`
and `w₂ = ![1, 0, 0, 1]` at `[2, 10)` yield the exact same length-`8` (`= 2 * 4`) substring
`01100110`, while length-`2` prefixes `[0, 2)` agree on `![0, 1, 2, 3]` and `![0, 1, 3, 2]`. -/
theorem thm10_n4_k2_single_nonterm_counterexample :
    ∃ (w₁ w₂ : Fin 4 → Fin 4), w₁ ≠ w₂ ∧
      (thm10Word 4 w₁).take 8 = ((thm10Word 4 w₂).drop 2).take 8 ∧
      (∃ (u₁ u₂ : Fin 4 → Fin 4), u₁ ≠ u₂ ∧
        (thm10Word 4 u₁).take 2 = (thm10Word 4 u₂).take 2) := by
  refine ⟨![0, 1, 1, 0], ![1, 0, 0, 1], by decide, by decide,
    ![0, 1, 2, 3], ![0, 1, 3, 2], by decide, by decide⟩

/-- Explicit `n = 4, k = 5` counterexample showing that choosing the larger child (`length 5 < 8`)
of a `≥ 8`-length node fails injectivity even with identical endpoints `[1, 6)`:
`w₁ = ![0, 1, 2, 3]` and `w₂ = ![1, 1, 2, 3]` differ at index `0` yet have identical substrings
`((thm10Word 4 w).drop 1).take 5`, so cross-substituting `[1, 6)` preserves `L₁ ∩ L₂`. -/
theorem thm10_n4_k5_larger_child_counterexample :
    ∃ (w₁ w₂ : Fin 4 → Fin 4), w₁ ≠ w₂ ∧
      ((thm10Word 4 w₁).drop 1).take 5 = ((thm10Word 4 w₂).drop 1).take 5 ∧
      let swapped := (thm10Word 4 w₂).take 1 ++
        ((thm10Word 4 w₁).drop 1).take 5 ++ (thm10Word 4 w₂).drop 6
      (langL1 4 swapped ∧ langL2 4 swapped) := by
  refine ⟨![0, 1, 2, 3], ![1, 1, 2, 3], by decide, by decide, ?_⟩
  have hsw : ((thm10Word 4 ![1, 1, 2, 3]).take 1 ++
      ((thm10Word 4 ![0, 1, 2, 3]).drop 1).take 5 ++
      (thm10Word 4 ![1, 1, 2, 3]).drop 6) = thm10Word 4 ![1, 1, 2, 3] := by decide
  change langL1 4 _ ∧ langL2 4 _
  rw [hsw]
  exact thm10Word_mem_inter 4 ![1, 1, 2, 3]

end MonotoneHadamardThm10

end PNP.AJ09MonotoneCFGAndIdealCore
