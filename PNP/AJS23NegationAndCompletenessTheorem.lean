/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJS23MonotoneDecisionTreeCore
import PNP.AJS23QueryHierarchyTheorem
import PNP.AJS23RestrictedQueryCircuitsCore
import PNP.AC0DepthHierarchyHRST17Atlas
import PNP.ConstructiveKarpLipton

/-!
# `AJS23` Negation-Limited `AC⁰` & `DT(mon-AC⁰)` Separation and Completeness

Formalizes `Proposition 8.3` (`DT_{O(log n)}(mon-AC⁰) ⊈ TDL`), Appendix A.2 sorted-input
monotone-inversion simulation (`Thm 1.3`, `O(n^{p/q})` negations), and `Theorem 8.3`
(`altPairsWord ∈ DT_{O(log n)}(mon-AC⁰) ⇒ AC⁰ ⊆ DT_{O(log n)}(mon-AC⁰)`) from
Amireddy, Jayasurya, & Sarma (*COCOON '20*, `https://arxiv.org/abs/2301.00136`,
`https://doi.org/10.1007/978-3-030-58150-3_23`, `0` direct `import Mathlib.*`).
-/

set_option autoImplicit false

namespace PNP.AJS23NegationAndCompletenessTheorem

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.AJS23MonotoneDecisionTreeCore (leVec leVec_iff wtVec wtVec_le IsMonotoneFn
  isMonotoneFn_const isMonotoneFn_and isMonotoneFn_or IsBoundaryChain evalBoundaryDNF
  MDT getElem_append_right_of_sub foldl_max_le_bound foldl_max_getD_le_bound
  le_foldl_max_start mem_le_foldl_max all_eq_true_of_filter_length_eq foldl_max_natAbs_le_bound
  prefixReadMDT prefixReadMDT_spec altPairsWord altPairsPrefixVec listOfFn_getD
  altPairsWord_prefixVec altPairs_alt_ge QTree bsearchBoundaryQTree bsearchBoundaryQTree_spec
  clog_two_two_mul_add_three sum_pair_path_lengths_le poly_mul_eq one_add_poly_le eval_lits_eq
  TDLRule TermDL evalTDLTerm evalTDLRules evalTDLRules_iff
  one_sub_mul_le_pow_rat two_mul_add_lt_pow2 div_ceil_bounds getD_mem_of_lt
  qtree_leafIdx_congr nat_add_one_le_pow_two pow_clog_two_le_two_mul qtree_leafCount_le_pow_height
  any_all_congr pow_r_ge_CM_mul inv_neg_mul_le coef_sum_le)

open PNP.AJS23QueryHierarchyTheorem
open PNP.AJS23RestrictedQueryCircuitsCore
open PNP.ABO84ProbAC0CircuitCore
open PNP.ABO84RandomizedAC0CollapseTheorem (evalWordCirc InAC0)
open AC0ParityLowerBound (AC0GateOp AC0Circuit)

/-- Uniform `DT_{O(log n)}(mon-AC⁰)` class: `O(log n)`-height `QTree`s over polynomial-size
constant-depth monotone `AC0Circ` queries. -/
def InDTMonAC0 (L : Word → Bool) : Prop :=
  ∃ (c b d A k : Nat) (t : ∀ n : Nat, QTree (AC0Circ n)),
    (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) ∧
    (∀ n, (t n).AllQueries fun C => C.WellFormed ∧ IsMonotoneFn (fun x => C.eval x) ∧
      C.depth ≤ d ∧ C.size ≤ A * (n + 2) ^ k) ∧
    (∀ n (x : Assignment n), ((t n).toMDT AC0Circ.eval).eval x = L (wordOfFun x))

/-! ## Section 1: `Proposition 8.3` — Separating `DT(mon-AC⁰)` from Term Decision Lists (`TDL`) -/

section Proposition83TDLSeparation

open PNP.HRST17SipserFunctionCore (sipserEval leafCount joinIdx sliceBlock hrst17FanIns
  hrst17FanIns_length hrst17FanIns_bounds hrst17TopIsOr hrst17VarCount hrst17Sipser
  targetBias buildInternalLayers_inv prodProb uniformProb uniformAgree sum_prodWeight_eq_one
  calibratedFanIn calibratedFanIn_le buildInternalLayers)
open PNP.AC0DepthHierarchyHRST17Atlas (isPureAC0 wireVal wireDepth wireVal_at_gate
  wireVal_take_eq wireDepth_at_gate wireDepth_take_eq hrst17_live_ac0circuit_avg_sep)
open AC0ParityLowerBound (AC0GateOp AC0Circuit ac0Depths ac0EvalGates ac0GateDepth)

/-- Uniform polynomial-size Term Decision List class `TDL`: families `dl n` with
`(dl n).clauses.length ≤ A * (n + 2) ^ k` agreeing with `L` on all length-`n` inputs. -/
def InTDL (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (dl : Nat → TermDL),
    (∀ n, (dl n).clauses.length ≤ A * (n + 2) ^ k) ∧
    (∀ n (x : Assignment n), (dl n).eval (wordOfFun x) = L (wordOfFun x))

/-- Wire index in `[0, 2 * n + 2)` representing signed literal `p = (idx, pol)` on `n` bits. -/
private def tdlLitWire (n : Nat) (p : Nat × Bool) : Nat :=
  if p.1 < n then (if p.2 then p.1 else n + p.1) else (if p.2 then 2 * n else 2 * n + 1)

/-- Gate table emitted for compiling `L : TermDL` on `n` Boolean inputs into depth-`3` `AC0Circuit`. -/
private def tdlGateAt (L : TermDL) (n : Nat) (idx : Nat) : AC0GateOp :=
  let base := 2 * n + 2
  let m := L.clauses.length
  if idx < n then .input idx
  else if idx < 2 * n then .neg (idx - n)
  else if idx = 2 * n then .const false
  else if idx = 2 * n + 1 then .const true
  else
    let rem := idx - base
    if rem < 2 * m then
      let k := rem / 2
      if rem % 2 = 0 then
        .andGate ((L.clauses.getD k ([], false)).1.map (tdlLitWire n))
      else
        .neg (base + 2 * k)
    else if rem < 3 * m then
      let k := rem - 2 * m
      if (L.clauses.getD k ([], false)).2 then
        .andGate ((base + 2 * k) :: (List.range k).map fun j => base + 2 * j + 1)
      else .const false
    else if rem = 3 * m then
      if L.dflt then .andGate ((List.range m).map fun j => base + 2 * j + 1) else .const false
    else
      .orGate ((List.range (m + 1)).map fun k => base + 2 * m + k)

private theorem tdlGateAt_in (L : TermDL) (n i : Nat) (hi : i < n) :
    tdlGateAt L n i = .input i := by simp [tdlGateAt, hi]

private theorem tdlGateAt_negIn (L : TermDL) (n i : Nat) (h1 : ¬ (i < n)) (h2 : i < 2 * n) :
    tdlGateAt L n i = .neg (i - n) := by simp [tdlGateAt, h1, h2]

private theorem tdlGateAt_rulePos (L : TermDL) (n k : Nat) (hk : k < L.clauses.length) :
    tdlGateAt L n (2 * n + 2 + 2 * k) =
      .andGate ((L.clauses[k]'hk).1.map (tdlLitWire n)) := by
  simp only [tdlGateAt, show ¬ (2 * n + 2 + 2 * k < n) by omega,
    show ¬ (2 * n + 2 + 2 * k < 2 * n) by omega, show 2 * n + 2 + 2 * k ≠ 2 * n by omega,
    show 2 * n + 2 + 2 * k ≠ 2 * n + 1 by omega,
    show 2 * n + 2 + 2 * k - (2 * n + 2) < 2 * L.clauses.length by omega,
    show (2 * n + 2 + 2 * k - (2 * n + 2)) % 2 = 0 by omega, ↓reduceIte]
  rw [show (2 * n + 2 + 2 * k - (2 * n + 2)) / 2 = k by omega]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem tdlGateAt_ruleNeg (L : TermDL) (n k : Nat) (hk : k < L.clauses.length) :
    tdlGateAt L n (2 * n + 2 + 2 * k + 1) = .neg (2 * n + 2 + 2 * k) := by
  simp only [tdlGateAt, show ¬ (2 * n + 2 + 2 * k + 1 < n) by omega,
    show ¬ (2 * n + 2 + 2 * k + 1 < 2 * n) by omega, show 2 * n + 2 + 2 * k + 1 ≠ 2 * n by omega,
    show 2 * n + 2 + 2 * k + 1 ≠ 2 * n + 1 by omega,
    show 2 * n + 2 + 2 * k + 1 - (2 * n + 2) < 2 * L.clauses.length by omega,
    show (2 * n + 2 + 2 * k + 1 - (2 * n + 2)) % 2 ≠ 0 by omega, ↓reduceIte]
  congr 1; omega

private theorem tdlGateAt_clause (L : TermDL) (n k : Nat) (hk : k < L.clauses.length) :
    tdlGateAt L n (2 * n + 2 + 2 * L.clauses.length + k) =
      if (L.clauses[k]'hk).2 then
        .andGate ((2 * n + 2 + 2 * k) :: (List.range k).map fun j => 2 * n + 2 + 2 * j + 1)
      else .const false := by
  simp only [tdlGateAt, show ¬ (2 * n + 2 + 2 * L.clauses.length + k < n) by omega,
    show ¬ (2 * n + 2 + 2 * L.clauses.length + k < 2 * n) by omega,
    show 2 * n + 2 + 2 * L.clauses.length + k ≠ 2 * n by omega,
    show 2 * n + 2 + 2 * L.clauses.length + k ≠ 2 * n + 1 by omega,
    show ¬ (2 * n + 2 + 2 * L.clauses.length + k - (2 * n + 2) < 2 * L.clauses.length) by omega,
    show 2 * n + 2 + 2 * L.clauses.length + k - (2 * n + 2) < 3 * L.clauses.length by omega,
    ↓reduceIte]
  rw [show 2 * n + 2 + 2 * L.clauses.length + k - (2 * n + 2) - 2 * L.clauses.length = k by omega]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem tdlGateAt_dflt (L : TermDL) (n : Nat) :
    tdlGateAt L n (2 * n + 2 + 3 * L.clauses.length) =
      if L.dflt then
        .andGate ((List.range L.clauses.length).map fun j => 2 * n + 2 + 2 * j + 1)
      else .const false := by
  simp only [tdlGateAt, show ¬ (2 * n + 2 + 3 * L.clauses.length < n) by omega,
    show ¬ (2 * n + 2 + 3 * L.clauses.length < 2 * n) by omega,
    show 2 * n + 2 + 3 * L.clauses.length ≠ 2 * n by omega,
    show 2 * n + 2 + 3 * L.clauses.length ≠ 2 * n + 1 by omega,
    show 2 * n + 2 + 3 * L.clauses.length - (2 * n + 2) = 3 * L.clauses.length by omega,
    show ¬ (3 * L.clauses.length < 2 * L.clauses.length) by omega,
    Nat.lt_irrefl (3 * L.clauses.length), ↓reduceIte]

private theorem tdlGateAt_out (L : TermDL) (n : Nat) :
    tdlGateAt L n (2 * n + 2 + 3 * L.clauses.length + 1) =
      .orGate ((List.range (L.clauses.length + 1)).map fun k => 2 * n + 2 + 2 * L.clauses.length + k) := by
  simp only [tdlGateAt, show ¬ (2 * n + 2 + 3 * L.clauses.length + 1 < n) by omega,
    show ¬ (2 * n + 2 + 3 * L.clauses.length + 1 < 2 * n) by omega,
    show 2 * n + 2 + 3 * L.clauses.length + 1 ≠ 2 * n by omega,
    show 2 * n + 2 + 3 * L.clauses.length + 1 ≠ 2 * n + 1 by omega,
    show ¬ (2 * n + 2 + 3 * L.clauses.length + 1 - (2 * n + 2) < 2 * L.clauses.length) by omega,
    show ¬ (2 * n + 2 + 3 * L.clauses.length + 1 - (2 * n + 2) < 3 * L.clauses.length) by omega,
    show 2 * n + 2 + 3 * L.clauses.length + 1 - (2 * n + 2) ≠ 3 * L.clauses.length by omega,
    ↓reduceIte]

/-- **Compiler from Term Decision Lists to Depth-`3` `AC0Circuit`:**
Every polynomial-size `TermDL` on `n` variables compiles into a pure `mod3`-free `AC0Circuit`
of depth at most `3` and linear-in-`n + |clauses|` gate count `2 * n + 3 * |clauses| + 4`. -/
def termDLToAC0Circuit (L : TermDL) (n : Nat) : AC0Circuit where
  varCount := n
  gates := List.ofFn (fun idx : Fin (2 * n + 3 * L.clauses.length + 4) => tdlGateAt L n idx.val)
  output := 2 * n + 3 * L.clauses.length + 3

private theorem tdl_depth_step (srcs ds : List Nat) (b : Nat) (hb : ∀ s ∈ srcs, ds.getD s 0 ≤ b) :
    1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ b + 1 := by
  have := foldl_max_getD_le_bound srcs ds 0 b (Nat.zero_le b) hb; omega

private theorem tdlLitWire_lt (n : Nat) (p : Nat × Bool) : tdlLitWire n p < 2 * n + 2 := by
  unfold tdlLitWire
  split_ifs <;> omega

private theorem tdlLitWire_eval {n m : Nat} {L : TermDL} (C : AC0Circuit) (x : Assignment n)
    (hlen : C.gates.length = 2 * n + 3 * m + 4)
    (hgates : ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i]'hi = tdlGateAt L n i)
    (p : Nat × Bool) :
    wireVal C (wordOfFun x) (tdlLitWire n p) = ((wordOfFun x).getD p.1 false == p.2) := by
  have hlt_w : tdlLitWire n p < 2 * n + 2 := tdlLitWire_lt n p
  have hwire : ∀ i (hi : i < 2 * n + 2),
      wireVal C (wordOfFun x) i =
        if i < n then (wordOfFun x).getD i false
        else if i < 2 * n then !((wordOfFun x).getD (i - n) false)
        else if i = 2 * n then false else true := by
    intro i hi
    have hic : i < C.gates.length := by omega
    rw [wireVal_at_gate C (wordOfFun x) i hic, hgates i hic]
    by_cases h1 : i < n
    · rw [tdlGateAt_in L n i h1]; simp [h1, AC0GateOp.eval, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
    · by_cases h2 : i < 2 * n
      · have hc1 : i - n < C.gates.length := by omega
        rw [tdlGateAt_negIn L n i h1 h2]
        simp only [h1, h2, ↓reduceIte, AC0GateOp.eval,
          wireVal_take_eq C (wordOfFun x) i (i - n) (le_of_lt hic) (by omega)]
        rw [wireVal_at_gate C (wordOfFun x) (i - n) hc1, hgates (i - n) hc1,
          tdlGateAt_in L n (i - n) (by omega)]
        simp [AC0GateOp.eval, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
      · by_cases h3 : i = 2 * n
        · subst h3; simp [tdlGateAt, show ¬ (2 * n < n) by omega, AC0GateOp.eval]
        · have h4 : i = 2 * n + 1 := by omega
          subst h4
          simp [tdlGateAt, show ¬ (2 * n + 1 < n) by omega, show ¬ (2 * n + 1 < 2 * n) by omega,
            AC0GateOp.eval]
  rw [hwire (tdlLitWire n p) hlt_w]
  unfold tdlLitWire
  by_cases hp1 : p.1 < n
  · cases hp2 : p.2
    · have ha : ¬ (n + p.1 < n) := by omega
      have hb : n + p.1 < 2 * n := by omega
      simp [hp1, ha, hb, show n + p.1 - n = p.1 by omega, List.getD_eq_getElem?_getD]
    · simp [hp1, List.getD_eq_getElem?_getD]
  · have hlen_w : (wordOfFun x).length = n := List.length_ofFn
    have hget_f : (wordOfFun x).getD p.1 false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (wordOfFun x).length ≤ p.1)]
      rfl
    simp only [List.getD_eq_getElem?_getD] at hget_f
    cases hp2 : p.2
    · have ha : ¬ (2 * n + 1 < n) := by omega
      have hb : ¬ (2 * n + 1 < 2 * n) := by omega
      simp [hp1, ha, hb, hget_f]
    · have ha : ¬ (2 * n < n) := by omega
      simp [hp1, ha, hget_f]

/-- Correctness, depth `≤ 3`, `mod3`-purity, well-formedness, and gate count of
`termDLToAC0Circuit`. -/
theorem termDLToAC0Circuit_spec (L : TermDL) (n : Nat) :
    let C := termDLToAC0Circuit L n
    C.WellFormed ∧ isPureAC0 C ∧ C.varCount = n ∧ C.depth ≤ 3 ∧
    C.gates.length = 2 * n + 3 * L.clauses.length + 4 ∧
    ∀ x : Assignment n, C.eval (wordOfFun x) = L.eval (wordOfFun x) := by
  intro C
  set m := L.clauses.length
  set base := 2 * n + 2
  have hlen : C.gates.length = 2 * n + 3 * m + 4 := List.length_ofFn
  have hgate : ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i]'hi = tdlGateAt L n i := fun _ _ =>
    List.getElem_ofFn _
  have hwf : C.WellFormed := by
    refine ⟨by change 2 * n + 3 * m + 3 < C.gates.length; rw [hlen]; omega, fun idx => ?_⟩
    rw [hgate idx.val idx.isLt]; dsimp only [tdlGateAt]
    have hvc : C.varCount = n := rfl
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [hvc]; simp [AC0GateOp.valid]; omega
    · simp [AC0GateOp.valid]; omega
    · rfl
    · rfl
    · simp only [AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro p _; have := tdlLitWire_lt n p; omega
    · simp only [AC0GateOp.valid, decide_eq_true_eq]; omega
    · simp only [AC0GateOp.valid, List.all_cons, List.all_map, List.all_eq_true,
        Function.comp_def, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨by omega, fun j hj => by rw [List.mem_range] at hj; omega⟩
    · rfl
    · simp only [AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro j hj; rw [List.mem_range] at hj; omega
    · rfl
    · simp only [AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro k hk; rw [List.mem_range] at hk; omega
  have hpure : isPureAC0 C := by
    intro g hg srcs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [hgate i hi]; dsimp only [tdlGateAt]; split_ifs <;> intro h <;> cases h
  have hdep0 : ∀ i, i < base → wireDepth C i = 0 := fun i hi => by
    have hic : i < C.gates.length := by omega
    rw [wireDepth_at_gate C i hic, hgate i hic]
    by_cases h1 : i < n
    · rw [tdlGateAt_in L n i h1]; rfl
    · by_cases h2 : i < 2 * n
      · have hsub : i - n < C.gates.length := by omega
        have hd_in : wireDepth C (i - n) = 0 := by
          rw [wireDepth_at_gate C (i - n) hsub, hgate (i - n) hsub,
            tdlGateAt_in L n (i - n) (by omega)]; rfl
        rw [tdlGateAt_negIn L n i h1 h2]; dsimp only [ac0GateDepth]
        rw [wireDepth_take_eq C i (i - n) (le_of_lt hic) (by omega), hd_in]
      · by_cases h3 : i = 2 * n
        · subst h3; simp [tdlGateAt, show ¬ (2 * n < n) by omega, ac0GateDepth]
        · have : i = 2 * n + 1 := by omega
          subst this; simp [tdlGateAt, show ¬ (2 * n + 1 < n) by omega,
            show ¬ (2 * n + 1 < 2 * n) by omega, ac0GateDepth]
  have hdep1 : ∀ i, i < base + 2 * m → wireDepth C i ≤ 1 := fun i hi => by
    by_cases h0 : i < base
    · rw [hdep0 i h0]; omega
    · have h_even : ∀ k (hk : k < m), wireDepth C (base + 2 * k) ≤ 1 := fun k hk => by
        have hwc : base + 2 * k < C.gates.length := by omega
        rw [wireDepth_at_gate C _ hwc, hgate _ hwc, tdlGateAt_rulePos L n k hk]
        dsimp only [ac0GateDepth]; apply tdl_depth_step _ _ 0
        intro s hs; rw [List.mem_map] at hs; obtain ⟨p, _, rfl⟩ := hs
        rw [wireDepth_take_eq C _ _ (le_of_lt hwc) (by have := tdlLitWire_lt n p; omega),
          hdep0 _ (tdlLitWire_lt n p)]
      by_cases hev : (i - base) % 2 = 0
      · rw [show i = base + 2 * ((i - base) / 2) by omega]; exact h_even _ (by omega)
      · have hk : (i - base) / 2 < m := by omega
        rw [show i = base + 2 * ((i - base) / 2) + 1 by omega, wireDepth_at_gate C _ (by omega),
          hgate _ (by omega), tdlGateAt_ruleNeg L n _ hk]; dsimp only [ac0GateDepth]
        rw [wireDepth_take_eq C (base + 2 * ((i - base) / 2) + 1) _ (by omega) (by omega)]
        exact h_even _ hk
  have hdep2 : ∀ i, i < base + 3 * m + 1 → wireDepth C i ≤ 2 := fun i hi => by
    by_cases h1 : i < base + 2 * m
    · exact le_trans (hdep1 i h1) (by omega)
    · by_cases h6 : i - base < 3 * m
      · have hk : i - base - 2 * m < m := by omega
        rw [show i = base + 2 * m + (i - base - 2 * m) by omega, wireDepth_at_gate C _ (by omega),
          hgate _ (by omega), tdlGateAt_clause L n _ hk]
        split_ifs
        · dsimp only [ac0GateDepth]; apply tdl_depth_step _ _ 1
          intro s hs; rcases List.mem_cons.mp hs with rfl | hm
          · rw [wireDepth_take_eq C _ _ (by omega) (by omega)]; exact hdep1 _ (by omega)
          · rw [List.mem_map] at hm; obtain ⟨j, hj, rfl⟩ := hm; rw [List.mem_range] at hj
            rw [wireDepth_take_eq C _ _ (by omega) (by omega)]; exact hdep1 _ (by omega)
        · simp [ac0GateDepth]
      · rw [show i = base + 3 * m by omega, wireDepth_at_gate C _ (by omega), hgate _ (by omega),
          tdlGateAt_dflt L n]
        split_ifs
        · dsimp only [ac0GateDepth]; apply tdl_depth_step _ _ 1
          intro s hs; rw [List.mem_map] at hs; obtain ⟨j, hj, rfl⟩ := hs
          rw [List.mem_range] at hj
          rw [wireDepth_take_eq C _ _ (by omega) (by omega)]; exact hdep1 _ (by omega)
        · simp [ac0GateDepth]
  have hdepth : C.depth ≤ 3 := by
    unfold AC0Circuit.depth; apply foldl_max_le_bound _ 0 3 (Nat.zero_le 3)
    intro a ha; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hlen_d : (ac0Depths C.gates).length = C.gates.length := by
      have hf : ∀ (gs : List AC0GateOp) (ds : List Nat),
          (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + gs.length := by
        intro gs; induction gs with
        | nil => intro ds; rfl
        | cons _ _ ih => intro ds; rw [List.foldl_cons, ih]; simp; omega
      simpa [ac0Depths] using hf C.gates []
    have hic : i < C.gates.length := by omega
    have hget : (let arr := ac0Depths C.gates; arr[i]'hi) = wireDepth C i := by
      simp [wireDepth, List.getD_eq_getElem?_getD, hi]
    change (let arr := ac0Depths C.gates; arr[i]'hi) ≤ 3; rw [hget]
    by_cases h2 : i < base + 3 * m + 1
    · exact le_trans (hdep2 i h2) (by omega)
    · rw [show i = base + 3 * m + 1 by omega, wireDepth_at_gate C _ (by omega), hgate _ (by omega),
        tdlGateAt_out L n]
      dsimp only [ac0GateDepth]; apply tdl_depth_step _ _ 2
      intro s hs; rw [List.mem_map] at hs; obtain ⟨k, hk, rfl⟩ := hs; rw [List.mem_range] at hk
      rw [wireDepth_take_eq C _ _ (by omega) (by omega)]; exact hdep2 _ (by omega)
  refine ⟨hwf, hpure, rfl, hdepth, hlen, fun x => ?_⟩
  have hrulePos : ∀ k (hk : k < m),
      wireVal C (wordOfFun x) (base + 2 * k) = evalTDLTerm (L.clauses[k]'hk).1 (wordOfFun x) :=
    fun k hk => by
      have hkc : base + 2 * k < C.gates.length := by omega
      rw [wireVal_at_gate C (wordOfFun x) (base + 2 * k) hkc, hgate _ hkc, tdlGateAt_rulePos L n k hk]
      dsimp only [AC0GateOp.eval]; unfold evalTDLTerm; rw [List.all_map]; congr 1; funext p
      dsimp only [Function.comp_def]
      rw [wireVal_take_eq C (wordOfFun x) (base + 2 * k) (tdlLitWire n p) (le_of_lt hkc)
        (by have := tdlLitWire_lt n p; omega)]
      exact tdlLitWire_eval C x hlen hgate p
  have hruleNeg : ∀ k (hk : k < m),
      wireVal C (wordOfFun x) (base + 2 * k + 1) =
        !(evalTDLTerm (L.clauses[k]'hk).1 (wordOfFun x)) := fun k hk => by
    have hkc : base + 2 * k + 1 < C.gates.length := by omega
    rw [wireVal_at_gate C (wordOfFun x) (base + 2 * k + 1) hkc, hgate _ hkc,
      tdlGateAt_ruleNeg L n k hk]
    dsimp only [AC0GateOp.eval]
    rw [wireVal_take_eq C (wordOfFun x) (base + 2 * k + 1) (base + 2 * k) (le_of_lt hkc) (by omega),
      hrulePos k hk]
  have hclause : ∀ k (hk : k < m + 1), wireVal C (wordOfFun x) (base + 2 * m + k) = true ↔
      if hkm : k < m then evalTDLTerm (L.clauses[k]'hkm).1 (wordOfFun x) = true ∧
        (L.clauses[k]'hkm).2 = true ∧
        ∀ j (hj : j < k), evalTDLTerm (L.clauses[j]'(by omega)).1 (wordOfFun x) = false
      else L.dflt = true ∧ ∀ j (hj : j < m), evalTDLTerm (L.clauses[j]'hj).1 (wordOfFun x) = false :=
    fun k hk => by
      have hkc : base + 2 * m + k < C.gates.length := by omega
      rw [wireVal_at_gate C (wordOfFun x) (base + 2 * m + k) hkc, hgate _ hkc]
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceDIte]; rw [tdlGateAt_clause L n k hkm]
        cases (L.clauses[k]'hkm).2
        · simp [AC0GateOp.eval]
        · simp only [↓reduceIte, AC0GateOp.eval, List.all_cons, List.all_map, List.all_eq_true,
            Function.comp_def, Bool.and_eq_true, List.mem_range, true_and]
          rw [wireVal_take_eq C (wordOfFun x) _ (base + 2 * k) (le_of_lt hkc) (by omega),
            hrulePos k hkm]
          exact ⟨fun ⟨ht, hp⟩ => ⟨ht, fun j hj => by
              have := hp j hj
              rw [wireVal_take_eq C (wordOfFun x) _ (base + 2 * j + 1) (le_of_lt hkc) (by omega),
                hruleNeg j (by omega)] at this; simpa using this⟩,
            fun ⟨ht, hp⟩ => ⟨ht, fun j hj => by
              rw [wireVal_take_eq C (wordOfFun x) _ (base + 2 * j + 1) (le_of_lt hkc) (by omega),
                hruleNeg j (by omega)]; simp [hp j hj]⟩⟩
      · have hkm_eq : k = m := by omega
        subst hkm_eq; simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [show base + 2 * m + m = base + 3 * m by omega, tdlGateAt_dflt L n]
        cases L.dflt
        · simp [AC0GateOp.eval]
        · simp only [↓reduceIte, AC0GateOp.eval, List.all_map, List.all_eq_true,
            Function.comp_def, List.mem_range, true_and]
          exact ⟨fun hp j hj => by
              have := hp j hj
              rw [wireVal_take_eq C (wordOfFun x) (base + 3 * m) (base + 2 * j + 1)
                (by omega) (by omega), hruleNeg j hj] at this; simpa using this,
            fun hp j hj => by
              rw [wireVal_take_eq C (wordOfFun x) (base + 3 * m) (base + 2 * j + 1)
                (by omega) (by omega), hruleNeg j hj]; simp [hp j hj]⟩
  have hic : base + 3 * m + 1 < C.gates.length := by omega
  have hout : C.output = base + 3 * m + 1 := by simp [C, termDLToAC0Circuit, base, m]; omega
  dsimp only [AC0Circuit.eval]; change wireVal C (wordOfFun x) C.output = _
  rw [hout, wireVal_at_gate C (wordOfFun x) (base + 3 * m + 1) hic, hgate _ hic, tdlGateAt_out L n]
  simp only [AC0GateOp.eval, List.any_map, Function.comp_def]; apply Bool.eq_iff_iff.mpr
  rw [TermDL.eval, evalTDLRules_iff]; simp only [List.any_eq_true, List.mem_range]
  refine ⟨fun ⟨k, hk, hwk⟩ => ?_, ?_⟩
  · rw [wireVal_take_eq C (wordOfFun x) _ _ (le_of_lt hic) (by omega), hclause k hk] at hwk
    split_ifs at hwk with hkm; exact Or.inl ⟨k, hkm, hwk⟩; exact Or.inr hwk
  · rintro (⟨k, hk, hkt⟩ | hdflt)
    · refine ⟨k, by omega, ?_⟩
      rw [wireVal_take_eq C (wordOfFun x) _ _ (le_of_lt hic) (by omega), hclause k (by omega)]
      simp only [show k < m from hk, ↓reduceDIte]; exact hkt
    · refine ⟨m, Nat.lt_succ_self _, ?_⟩
      rw [wireVal_take_eq C (wordOfFun x) _ _ (le_of_lt hic) (by omega),
        hclause m (Nat.lt_succ_self _)]
      simp only [Nat.lt_irrefl m, ↓reduceDIte]; exact hdflt

/-- Monotonicity of `sipserEval topIsOr ws` in the Boolean assignment. -/
theorem sipserEval_mono : ∀ (ws : List Nat) (topIsOr : Bool)
    (x y : Fin (leafCount ws) → Bool), (∀ i, x i = true → y i = true) →
    sipserEval topIsOr ws x = true → sipserEval topIsOr ws y = true
  | [], _, x, y, hxy, hx => by
      dsimp only [sipserEval] at hx ⊢; exact hxy ⟨0, Nat.zero_lt_one⟩ hx
  | w :: rest, true, x, y, hxy, hx => by
      simp only [sipserEval, ↓reduceIte, decide_eq_true_eq] at hx ⊢
      obtain ⟨b, hb⟩ := hx
      refine ⟨b, sipserEval_mono rest false (sliceBlock b x) (sliceBlock b y) (fun j hj => ?_) hb⟩
      exact hxy (joinIdx b j) hj
  | w :: rest, false, x, y, hxy, hx => by
      simp only [sipserEval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hx ⊢
      intro b
      exact sipserEval_mono rest true (sliceBlock b x) (sliceBlock b y) (fun j hj => hxy (joinIdx b j) hj)
        (hx b)

/-- Compiles `sipserEval topIsOr ws` directly into a monotone `AC0Circ (leafCount ws)`. -/
def sipserToAC0Circ : (topIsOr : Bool) → (ws : List Nat) → AC0Circ (leafCount ws)
  | _, [] => ⟨[], .input ⟨0, Nat.zero_lt_one⟩ true⟩
  | topIsOr, w :: rest =>
      let child := sipserToAC0Circ (!topIsOr) rest
      let children := (List.finRange w).map fun b => child.mapInput (joinIdx b)
      if topIsOr then orMany children else andMany children

/-- Well-formedness, depth `ws.length`, size `≤ 2 * leafCount ws`, monotonicity, and exact
semantics of `sipserToAC0Circ`. -/
theorem sipserToAC0Circ_spec : ∀ (topIsOr : Bool) (ws : List Nat),
    (∀ w ∈ ws, 2 ≤ w) →
    let C := sipserToAC0Circ topIsOr ws
    C.WellFormed ∧ IsMonotoneFn C.eval ∧ C.depth ≤ ws.length ∧
    C.size + 1 ≤ 2 * leafCount ws ∧
    ∀ x : Fin (leafCount ws) → Bool, C.eval x = sipserEval topIsOr ws x
  | _, [], _ => by
      refine ⟨⟨by rfl, fun i => i.elim0⟩,
        AJS23MonotoneDecisionTreeCore.isMonotoneFn_proj ⟨0, Nat.zero_lt_one⟩, ?_, ?_, ?_⟩
      · simp [sipserToAC0Circ, AC0Circ.depth, gateDepths, gateDepthsFrom]
      · simp [sipserToAC0Circ, AC0Circ.size, leafCount]
      · intro x; simp [sipserToAC0Circ, AC0Circ.eval, WireRef.eval, sipserEval]
  | topIsOr, w :: rest, hpos => by
      have hw2 : 2 ≤ w := hpos w List.mem_cons_self
      have ⟨hwf_c, _, hdep_c, hsz_c, hev_c⟩ :=
        sipserToAC0Circ_spec (!topIsOr) rest (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
      dsimp only [sipserToAC0Circ]
      let child := sipserToAC0Circ (!topIsOr) rest
      let join (b : Fin w) : Fin (leafCount rest) → Fin (leafCount (w :: rest)) := joinIdx b
      let children : List (AC0Circ (leafCount (w :: rest))) :=
        (List.finRange w).map fun b => child.mapInput (join b)
      have hwf_ch : ∀ D ∈ children, D.WellFormed := fun D hD => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hD; exact AC0Circ.mapInput_wellFormed (join b) hwf_c
      have hdep_ch : ∀ D ∈ children, D.depth ≤ rest.length := fun D hD => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hD; simpa [AC0Circ.mapInput_depth] using hdep_c
      have hsum_sz : (children.map AC0Circ.size).sum = w * child.size := by
        have h1 : children.map AC0Circ.size = List.replicate w child.size := by
          simp [children, List.map_map, Function.comp_def, AC0Circ.mapInput_size,
            List.map_const', List.length_finRange]
        rw [h1, List.sum_replicate, smul_eq_mul]
      have hsz_bnd : (1 + (children.map AC0Circ.size).sum) + 1 ≤ 2 * (w * leafCount rest) := by
        rw [hsum_sz]
        have : w * (child.size + 1) ≤ w * (2 * leafCount rest) := Nat.mul_le_mul_left w hsz_c
        nlinarith [hw2]
      have hev_fn : ∀ x, (if topIsOr then orMany children else andMany children).eval x =
          sipserEval topIsOr (w :: rest) x := fun x => by
        cases topIsOr <;> simp only [Bool.false_eq_true, ↓reduceIte, sipserEval]
        · rw [andMany_eval hwf_ch]; apply Bool.eq_iff_iff.mpr
          dsimp only [children]
          simp only [List.all_map, List.all_eq_true, List.mem_finRange, true_imp_iff,
            Function.comp_def, decide_eq_true_eq]
          exact ⟨fun h b => by have := h b; rwa [AC0Circ.mapInput_eval, hev_c] at this,
            fun h b => by have := h b; rw [AC0Circ.mapInput_eval, hev_c]; exact this⟩
        · rw [orMany_eval hwf_ch]; apply Bool.eq_iff_iff.mpr
          dsimp only [children]
          simp only [List.any_map, List.any_eq_true, List.mem_finRange, true_and,
            Function.comp_def, decide_eq_true_eq]
          exact ⟨fun ⟨b, hb⟩ => ⟨b, by rwa [AC0Circ.mapInput_eval, hev_c] at hb⟩,
            fun ⟨b, hb⟩ => ⟨b, by rw [AC0Circ.mapInput_eval, hev_c]; exact hb⟩⟩
      have hmono : IsMonotoneFn
          (fun x => (if topIsOr then orMany children else andMany children).eval x) :=
        fun x y hxy hx => by
          dsimp only at hx ⊢; rw [hev_fn x] at hx; rw [hev_fn y]
          exact sipserEval_mono (w :: rest) topIsOr x y
            ((AJS23MonotoneDecisionTreeCore.leVec_iff x y).mp hxy) hx
      cases topIsOr
      · refine ⟨andMany_wellFormed hwf_ch, hmono, andMany_depth_le hwf_ch rest.length hdep_ch, ?_, hev_fn⟩
        change (andMany children).size + 1 ≤ 2 * leafCount (w :: rest)
        rw [andMany_size hwf_ch]; exact le_trans (by omega) hsz_bnd
      · refine ⟨orMany_wellFormed hwf_ch, hmono, orMany_depth_le hwf_ch rest.length hdep_ch, ?_, hev_fn⟩
        change (orMany children).size + 1 ≤ 2 * leafCount (w :: rest)
        rw [orMany_size hwf_ch]; exact le_trans (by omega) hsz_bnd

private theorem hrst17VarCount_bounds (h : Nat) (hh : 6 ≤ h) :
    2 ^ (16 * h - 1) ≤ hrst17VarCount 5 (2 * h) (by decide) (by omega) ∧
    hrst17VarCount 5 (2 * h) (by decide) (by omega) ≤ 2 ^ (85 * h + 25) := by
  set m := 2 * h
  have hm : 1 ≤ m := by omega
  set ws := hrst17FanIns 5 m (by decide) hm
  have hws_len : ws.length = 5 := hrst17FanIns_length 5 m (by decide) hm
  have hws_b := hrst17FanIns_bounds 5 m (by decide) hm
  have hlow : 2 ^ (16 * h - 1) ≤ leafCount ws := by
    unfold ws hrst17FanIns; set inner := (buildInternalLayers m hm (5 - 2)).1
    have hinv := buildInternalLayers_inv m hm (5 - 2)
    have hp1 : inner.2 ≤ 1 :=
      le_trans hinv.2.1 (by unfold targetBias; exact pow_le_one₀ (by norm_num) (by norm_num))
    set wTop := calibratedFanIn inner.2 (1 / 2) hinv.1 hp1 (by norm_num)
    have hspec := calibratedFanIn_le inner.2 (1 / 2) hinv.1 hp1 (by norm_num)
    have hbern := one_sub_mul_le_pow_rat inner.2 (le_of_lt hinv.1) hp1 wTop
    have hmul_pow : (1 / 2 : ℚ) ≤ (wTop : ℚ) * (1 / 2 : ℚ) ^ (8 * m) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_left hinv.2.1 (Nat.cast_nonneg wTop))
    have h2pow : (2 : ℚ) ^ (8 * m - 1) ≤ (wTop : ℚ) := by
      have hrew : (1 / 2 : ℚ) ^ (8 * m) = (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (8 * m - 1) := by
        conv_lhs => rw [show 8 * m = (8 * m - 1) + 1 by omega, pow_succ']
      rw [hrew] at hmul_pow
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (8 * m - 1) := by positivity
      have hdiv : (1 : ℚ) ≤ (wTop : ℚ) * ((2 : ℚ) ^ (8 * m - 1))⁻¹ := by
        simpa [one_div, inv_pow] using (by linarith : (1 : ℚ) ≤ (wTop : ℚ) * (1 / 2 : ℚ) ^ (8 * m - 1))
      simpa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos)] using
        mul_le_mul_of_nonneg_right hdiv (le_of_lt hpos)
    have hnat : 2 ^ (8 * m - 1) ≤ wTop := by exact_mod_cast h2pow
    have hleaf_ge : 1 ≤ leafCount inner.1 := by
      have hgen : ∀ l : List Nat, (∀ r ∈ l, 1 ≤ r) → 1 ≤ leafCount l := fun l hl => by
        induction l with
        | nil => exact le_refl 1
        | cons a as ih =>
            exact Nat.mul_pos (hl a List.mem_cons_self) (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
      exact hgen inner.1 fun r hr => le_trans (by omega) (hws_b r (List.mem_cons_of_mem _ hr)).1
    exact le_trans (le_trans (congrArg (2 ^ ·) (by omega) |>.le) hnat)
      (le_trans (Nat.mul_one wTop).symm.le (Nat.mul_le_mul_left wTop hleaf_ge))
  have hup : leafCount ws ≤ 2 ^ (85 * h + 25) := by
    have hsingle : ∀ w ∈ ws, w ≤ 2 ^ (17 * h + 5) := fun w hw => by
      have hwle : w ≤ 16 * m * 2 ^ (8 * m) := (hws_b w hw).2
      have h32 : w ≤ 32 * h * 2 ^ (16 * h) := by
        simpa [m, show 16 * (2 * h) = 32 * h by omega, show 8 * (2 * h) = 16 * h by omega] using hwle
      calc w ≤ 32 * 2 ^ h * 2 ^ (16 * h) :=
            le_trans h32 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.lt_pow_self (by omega : 1 < 2)).le))
        _ = 2 ^ 5 * 2 ^ h * 2 ^ (16 * h) := rfl
        _ = 2 ^ (17 * h + 5) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hprod_bound : ∀ l : List Nat, (∀ w ∈ l, w ≤ 2 ^ (17 * h + 5)) →
        leafCount l ≤ (2 ^ (17 * h + 5)) ^ l.length := fun l hl => by
      induction l with
      | nil => simp [leafCount]
      | cons a as ih =>
          rw [leafCount, List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hl a List.mem_cons_self) (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have hp := hprod_bound ws hsingle
    rwa [hws_len, ← Nat.pow_mul, show (17 * h + 5) * 5 = 85 * h + 25 by omega] at hp
  exact ⟨hlow, hup⟩

/-- Strictly increasing scale sequence for the uniform `DT(mon-AC⁰) ⊈ TDL` separator. -/
def sipserTDLScale : Nat → Nat
  | 0 => 15
  | r + 1 => 6 * sipserTDLScale r + 5

private theorem sipserTDLScale_ge (r : Nat) : 15 + r ≤ sipserTDLScale r := by
  induction r with
  | zero => exact le_refl 15
  | succ r ih => dsimp only [sipserTDLScale]; omega

private theorem sipserTDLScale_varCount_strictMono :
    StrictMono fun r => hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
      (by have := sipserTDLScale_ge r; omega) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  have hr15 : 15 ≤ sipserTDLScale r := by have := sipserTDLScale_ge r; omega
  have hb1 := hrst17VarCount_bounds (sipserTDLScale r) (by omega)
  have hb2 := hrst17VarCount_bounds (sipserTDLScale (r + 1)) (by dsimp only [sipserTDLScale]; omega)
  have hexp : 85 * sipserTDLScale r + 25 < 16 * sipserTDLScale (r + 1) - 1 := by
    dsimp only [sipserTDLScale]; omega
  have hpow : 2 ^ (85 * sipserTDLScale r + 25) < 2 ^ (16 * sipserTDLScale (r + 1) - 1) :=
    Nat.pow_lt_pow_right (by omega) hexp
  omega

private theorem hrstWordOfFun_getD {n : Nat} (x : Fin n → Bool) (i : Nat) (hi : i < n) :
    (AC0DepthHierarchyHRST17Atlas.wordOfFun x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, AC0DepthHierarchyHRST17Atlas.wordOfFun, List.getElem?_ofFn]
  simp [hi]

private theorem hrst17Sipser_heq {d m₁ m₂ : Nat} (hd : 2 ≤ d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm : m₁ = m₂) (f₁ : Fin (hrst17VarCount d m₁ hd hm₁) → Bool)
    (f₂ : Fin (hrst17VarCount d m₂ hd hm₂) → Bool)
    (hf : ∀ i : Nat, (h₁ : i < hrst17VarCount d m₁ hd hm₁) →
      (h₂ : i < hrst17VarCount d m₂ hd hm₂) → f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) :
    hrst17Sipser d m₁ hd hm₁ f₁ = hrst17Sipser d m₂ hd hm₂ f₂ := by
  subst hm; have : hm₁ = hm₂ := Subsingleton.elim _ _; subst this
  exact congrArg (hrst17Sipser d m₁ hd hm₁) (funext fun i => hf i.val i.isLt i.isLt)

private theorem uniformAgree_eq_one {N : Nat} {f g : Assignment N → Bool}
    (h : ∀ x, f x = g x) : uniformAgree f g = 1 := by
  have htr : (fun x : Assignment N => f x == g x) = fun _ => true :=
    funext fun x => beq_iff_eq.mpr (h x)
  unfold uniformAgree uniformProb prodProb
  rw [htr]
  simp only [↓reduceIte]
  exact sum_prodWeight_eq_one _

/-- Uniform language separating `DT(mon-AC⁰)` from `TDL`: at every input length matching
`N_r = hrst17VarCount 5 (2 * sipserTDLScale r)`, evaluates depth-5 monotone Sipser; otherwise `false`. -/
noncomputable def sipserSepLang (w : Word) : Bool :=
  by
    classical
    exact if h : ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
        (by have := sipserTDLScale_ge r; omega) = w.length then
      hrst17Sipser 5 (2 * sipserTDLScale (Classical.choose h)) (by decide)
        (by have := sipserTDLScale_ge (Classical.choose h); omega)
        (fun i => w.getD i.val false)
    else false

private def sipserCircCast (r n : Nat)
    (hvc : leafCount (hrst17FanIns 5 (2 * sipserTDLScale r) (by decide)
      (by have := sipserTDLScale_ge r; omega)) = n) : AC0Circ n :=
  (sipserToAC0Circ (hrst17TopIsOr 5) (hrst17FanIns 5 (2 * sipserTDLScale r) (by decide)
    (by have := sipserTDLScale_ge r; omega))).mapInput (Fin.cast hvc)

private theorem sipserCircCast_spec (r n : Nat)
    (hvc : leafCount (hrst17FanIns 5 (2 * sipserTDLScale r) (by decide)
      (by have := sipserTDLScale_ge r; omega)) = n) :
    (sipserCircCast r n hvc).WellFormed ∧
      IsMonotoneFn (sipserCircCast r n hvc).eval ∧
      (sipserCircCast r n hvc).depth ≤ 5 ∧
      (sipserCircCast r n hvc).size ≤ 2 * (n + 2) ^ 1 ∧
      ∀ x : Fin n → Bool, (sipserCircCast r n hvc).eval x =
        hrst17Sipser 5 (2 * sipserTDLScale r) (by decide)
          (by have := sipserTDLScale_ge r; omega)
          (fun i => x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hvc⟩) := by
  have hs := sipserToAC0Circ_spec (hrst17TopIsOr 5)
    (hrst17FanIns 5 (2 * sipserTDLScale r) (by decide) (by have := sipserTDLScale_ge r; omega))
    (fun w hw => (hrst17FanIns_bounds _ _ _ _ w hw).1)
  refine ⟨AC0Circ.mapInput_wellFormed _ hs.1, ?_, ?_, ?_, fun x => ?_⟩
  · intro x y hxy hx; dsimp only [sipserCircCast] at hx ⊢
    rw [AC0Circ.mapInput_eval] at hx ⊢
    refine hs.2.1 _ _ ?_ hx
    exact (AJS23MonotoneDecisionTreeCore.leVec_iff _ _).mpr fun i hi =>
      (AJS23MonotoneDecisionTreeCore.leVec_iff x y).mp hxy (Fin.cast hvc i) hi
  · dsimp only [sipserCircCast]; rw [AC0Circ.mapInput_depth]
    exact le_trans hs.2.2.1 (by rw [hrst17FanIns_length])
  · dsimp only [sipserCircCast]; rw [AC0Circ.mapInput_size, Nat.pow_one]
    exact le_trans (Nat.le_of_succ_le hs.2.2.2.1) (by rw [hvc]; omega)
  · dsimp only [sipserCircCast]; rw [AC0Circ.mapInput_eval, hs.2.2.2.2]; rfl

/-- `sipserSepLang` lies in uniform 1-query `DT_{O(log n)}(mon-AC⁰)` (with `height ≤ 1`,
monotone depth-`5` `AC0Circ` queries of linear size `≤ 2 * n + 2`). -/
theorem sipserSepLang_in_DTMonAC0 : InDTMonAC0 sipserSepLang := by
  classical
  let qFam : ∀ n : Nat, AC0Circ n := fun n =>
    if h : ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
        (by have := sipserTDLScale_ge r; omega) = n then
      sipserCircCast (Classical.choose h) n (Classical.choose_spec h)
    else ⟨[], .const false⟩
  let tFam : ∀ n : Nat, QTree (AC0Circ n) := fun n => .branch (qFam n) (.leaf false) (.leaf true)
  refine ⟨0, 1, 5, 2, 1, tFam, fun n => by simp [tFam, QTree.height], fun n => ?_, fun n x => ?_⟩
  · simp only [tFam, QTree.AllQueries]
    refine ⟨?_, ⟨True.intro, True.intro⟩⟩
    by_cases h : ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
        (by have := sipserTDLScale_ge r; omega) = n
    · dsimp only [qFam]; simp only [h, ↓reduceDIte]
      have hs := sipserCircCast_spec (Classical.choose h) n (Classical.choose_spec h)
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    · dsimp only [qFam]; simp only [h, ↓reduceDIte]
      refine ⟨⟨by rfl, fun i => i.elim0⟩,
        fun _ _ _ hx => hx, by simp [AC0Circ.depth, gateDepths, gateDepthsFrom],
        by simp [AC0Circ.size]⟩
  · have hq_eq : (qFam n).eval x = sipserSepLang (wordOfFun x) := by
      have hlen : (wordOfFun x).length = n := List.length_ofFn
      dsimp only [qFam, sipserSepLang]
      by_cases h : ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
          (by have := sipserTDLScale_ge r; omega) = n
      · have h' : ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
            (by have := sipserTDLScale_ge r; omega) = (wordOfFun x).length := by
          rw [hlen]; exact h
        simp only [h, h', ↓reduceDIte]
        have heq_ex : Classical.choose h = Classical.choose h' :=
          sipserTDLScale_varCount_strictMono.injective
            ((Classical.choose_spec h).trans (hlen.symm.trans (Classical.choose_spec h').symm))
        have hs := (sipserCircCast_spec (Classical.choose h) n (Classical.choose_spec h)).2.2.2.2 x
        rw [hs]
        have hm_eq : 2 * sipserTDLScale (Classical.choose h) =
            2 * sipserTDLScale (Classical.choose h') := by rw [heq_ex]
        refine hrst17Sipser_heq (by decide) _ _ hm_eq _ _ fun i h₁ _ => ?_
        exact (hrstWordOfFun_getD x i (Nat.lt_of_lt_of_eq h₁ (Classical.choose_spec h))).symm
      · have hn' : ¬ ∃ r, hrst17VarCount 5 (2 * sipserTDLScale r) (by decide)
            (by have := sipserTDLScale_ge r; omega) = (wordOfFun x).length := by
          rw [hlen]; exact h
        simp only [h, hn', ↓reduceDIte]; rfl
    simp only [tFam, QTree.toMDT, MDT.eval, hq_eq]
    cases sipserSepLang (wordOfFun x) <;> rfl

/-- `sipserSepLang` cannot be computed by any polynomial-size Term Decision List (`¬ InTDL`). -/
theorem sipserSepLang_not_in_TDL : ¬ InTDL sipserSepLang := by
  classical
  rintro ⟨A, k, dl, hsz, hev⟩
  set r := A + k + 5
  set h := sipserTDLScale r
  have hh15 : 15 ≤ h := by have := sipserTDLScale_ge r; omega
  have hr_ge : r ≤ h := by have := sipserTDLScale_ge r; omega
  set N := hrst17VarCount 5 (2 * h) (by decide) (by omega)
  have hN_b := hrst17VarCount_bounds h (by omega)
  let C := termDLToAC0Circuit (dl N) N
  have hC := termDLToAC0Circuit_spec (dl N) N
  have hbound : (2 * C.gates.length + 1) ^ (5 - 1) ≤ 2 ^ (2 ^ (2 * h - 1)) := by
    have hg_le : C.gates.length ≤ 2 * N + 3 * (A * (N + 2) ^ k) + 4 := by
      rw [hC.2.2.2.2.1]; have := hsz N; omega
    have hN2 : N + 2 ≤ 2 ^ (85 * h + 26) := by
      have h1 : N ≤ 2 ^ (85 * h + 25) := hN_b.2
      have h2 : 2 ≤ 2 ^ (85 * h + 25) := Nat.le_self_pow (by omega) 2
      rw [Nat.pow_succ]; omega
    have hA1 : A + 1 ≤ 2 ^ h := by
      have : A + 1 ≤ h := by omega
      exact le_trans this (Nat.lt_pow_self (by omega : 1 < 2)).le
    have hpow_le : (N + 2) ^ k ≤ 2 ^ ((85 * h + 26) * (k + 1)) := by
      calc (N + 2) ^ k ≤ (2 ^ (85 * h + 26)) ^ k := Nat.pow_le_pow_left hN2 k
        _ = 2 ^ ((85 * h + 26) * k) := (Nat.pow_mul 2 (85 * h + 26) k).symm
        _ ≤ 2 ^ ((85 * h + 26) * (k + 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
    have hprod_ge1 : 1 ≤ (A + 1) * (N + 2) ^ k :=
      Nat.mul_pos (Nat.succ_pos A) (Nat.pow_pos (by omega))
    have hgate_lin : 2 * C.gates.length + 1 ≤ 16 * ((A + 1) * (N + 2) ^ k) * (N + 2) := by
      have h1 : 6 * (A * (N + 2) ^ k) ≤ 6 * ((A + 1) * (N + 2) ^ k) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ (Nat.le_succ A))
      have h2 : 4 * (N + 2) ≤ 4 * ((A + 1) * (N + 2) ^ k * (N + 2)) :=
        Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left (N + 2) hprod_ge1)
      have h3 : 12 * ((A + 1) * (N + 2) ^ k) ≤ 12 * ((A + 1) * (N + 2) ^ k * (N + 2)) :=
        Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right _ (by omega : 0 < N + 2))
      nlinarith
    have hbase_le : 2 * C.gates.length + 1 ≤ 2 ^ (h + (85 * h + 26) * (k + 2) + 4) := by
      have hmul_pow : 2 ^ 4 * (2 ^ h * 2 ^ ((85 * h + 26) * (k + 1))) * 2 ^ (85 * h + 26) =
          2 ^ (h + (85 * h + 26) * (k + 2) + 4) :=
        calc _ = 2 ^ 4 * 2 ^ (h + (85 * h + 26) * (k + 1)) * 2 ^ (85 * h + 26) := by rw [← Nat.pow_add]
          _ = 2 ^ (4 + (h + (85 * h + 26) * (k + 1))) * 2 ^ (85 * h + 26) := by rw [← Nat.pow_add]
          _ = 2 ^ ((4 + (h + (85 * h + 26) * (k + 1))) + (85 * h + 26)) := by rw [← Nat.pow_add]
          _ = _ := congrArg (2 ^ ·) (by ring)
      exact le_trans hgate_lin (le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul hA1 hpow_le)) hN2) hmul_pow.le)
    have hexp_le : 4 * (h + (85 * h + 26) * (k + 2) + 4) ≤ 2 ^ (2 * h - 1) := by
      have hquad : 4 * (h + (85 * h + 26) * (k + 2) + 4) ≤ 400 * h * (h + 2) + 300 := by
        nlinarith [show k ≤ h by omega]
      have hge : ∀ t : Nat, 15 ≤ t → 400 * t * (t + 2) + 300 ≤ 2 ^ (2 * t - 1) := fun t ht => by
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ t ht iht =>
            have hstep : 400 * (t + 1) * (t + 3) + 300 ≤ 4 * (400 * t * (t + 2) + 300) := by nlinarith
            have hpow4 : 2 ^ (2 * (t + 1) - 1) = 4 * 2 ^ (2 * t - 1) := by
              rw [show 2 * (t + 1) - 1 = (2 * t - 1) + 2 by omega, Nat.pow_add]; exact Nat.mul_comm _ 4
            rw [hpow4]; exact le_trans (by show 400 * (t + 1) * (t + 1 + 2) + 300 ≤ _; linarith [hstep])
              (Nat.mul_le_mul_left 4 iht)
      exact le_trans hquad (hge h hh15)
    calc (2 * C.gates.length + 1) ^ (5 - 1)
        ≤ (2 ^ (h + (85 * h + 26) * (k + 2) + 4)) ^ 4 := Nat.pow_le_pow_left hbase_le 4
      _ = 2 ^ (4 * (h + (85 * h + 26) * (k + 2) + 4)) := by rw [← Nat.pow_mul, Nat.mul_comm _ 4]
      _ ≤ 2 ^ (2 ^ (2 * h - 1)) := Nat.pow_le_pow_right (by omega) hexp_le
  have havg := hrst17_live_ac0circuit_avg_sep 5 h (by decide) (by omega) C hC.1 hC.2.1 hC.2.2.1
    (le_trans hC.2.2.2.1 (by decide)) hbound
  have hlt1 : (1 / 2 : ℚ) + (20 * ((2 * h : Nat) : ℚ) + (5 : ℚ)) * (1 / 2 : ℚ) ^ h < 1 := by
    have hq : (2 : ℚ) * (40 * (h : ℚ) + 5) < (2 : ℚ) ^ h := by
      exact_mod_cast two_mul_add_lt_pow2 h hh15
    have hpos : (0 : ℚ) < (2 : ℚ) ^ h := by positivity
    rw [one_div, inv_pow]
    have : (20 * ((2 * h : Nat) : ℚ) + 5) * ((2 : ℚ) ^ h)⁻¹ < 1 / 2 := by
      rw [mul_inv_lt_iff₀ hpos]; push_cast; linarith
    linarith
  have heq_fun : ∀ x : Assignment N,
      C.eval (AC0DepthHierarchyHRST17Atlas.wordOfFun x) =
        hrst17Sipser 5 (2 * h) (by decide) (by omega) x := fun x => by
    change C.eval (wordOfFun x) = _; rw [hC.2.2.2.2.2 x, hev N x]; simp only [sipserSepLang]
    have hwl : (wordOfFun x).length = N := List.length_ofFn
    have hex : ∃ r', hrst17VarCount 5 (2 * sipserTDLScale r') (by decide)
        (by have := sipserTDLScale_ge r'; omega) = (wordOfFun x).length := ⟨r, hwl.symm⟩
    simp only [hex, ↓reduceDIte]
    have hr_eq := sipserTDLScale_varCount_strictMono.injective ((Classical.choose_spec hex).trans hwl)
    exact hrst17Sipser_heq (by decide) _ _ (by dsimp only [h]; rw [hr_eq]) _ _ fun i h₁ _ =>
      hrstWordOfFun_getD x i (Nat.lt_of_lt_of_eq h₁ ((Classical.choose_spec hex).trans hwl))
  exact absurd (havg.trans_lt hlt1) (by rw [uniformAgree_eq_one heq_fun]; exact lt_irrefl 1)

/-- **AJS23 `Proposition 8.3` (`DT(mon-AC⁰) ⊈ TDL`):**
The uniform Sipser family `sipserSepLang` lies in 1-query `DT_{O(log n)}(mon-AC⁰)` (`height ≤ 1`,
monotone depth-`5` `AC0Circ` queries) yet is outside polynomial-size Term Decision Lists (`TDL`),
backed unconditionally by HRST17 `AC⁰` depth hierarchy (`hrst17_live_ac0circuit_avg_sep`). -/
theorem ajs23_prop8_3 :
    InDTMonAC0 sipserSepLang ∧ ¬ InTDL sipserSepLang :=
  ⟨sipserSepLang_in_DTMonAC0, sipserSepLang_not_in_TDL⟩

end Proposition83TDLSeparation

/-! ## Section 2: Appendix `A.2`, `Theorem 1.3` (`O(n^ε)` Negations), & `Theorem 8.3` (`altPairsWord`) -/

section UniformCircuitsAndNegations

/-! ### Part 4.1: `CircuitGate` Depth & Appendix `A.2` Sorted-Wire Inversion -/

/-- Gate-level depth contribution in a `CircuitGate n` DAG. -/
def dagDepthAt {n : Nat} (ds : List Nat) : CircuitGate n → Nat
  | .const _ | .input _ => 0
  | .notGate s => ds.getD s 0 + 1
  | .andList ins | .orList ins => 1 + ins.foldl (fun a w => max a (ds.getD w 0)) 0

/-- Wire-indexed depth table aligned with `evalWireList`. -/
def dagWireDepths {n : Nat} (gs : List (CircuitGate n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [dagDepthAt ds g]) []

/-- Circuit depth of a `CircuitGate n` list. -/
def dagDepth {n : Nat} (gs : List (CircuitGate n)) : Nat :=
  (dagWireDepths gs).foldl max 0

private theorem dagWireDepths_length {n : Nat} (gs : List (CircuitGate n)) :
    (dagWireDepths gs).length = gs.length := by
  have h : ∀ (l : List (CircuitGate n)) (acc : List Nat),
      (l.foldl (fun ds g => ds ++ [dagDepthAt ds g]) acc).length = acc.length + l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons _ _ ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
  simpa [dagWireDepths] using h gs []

private theorem dagWireDepths_append_singleton {n : Nat} (gs : List (CircuitGate n)) (g : CircuitGate n) :
    dagWireDepths (gs ++ [g]) = dagWireDepths gs ++ [dagDepthAt (dagWireDepths gs) g] := by
  dsimp only [dagWireDepths]; rw [List.foldl_append]; rfl

private theorem dagWireDepths_append_left {n : Nat} (gs extra : List (CircuitGate n)) :
    ∃ suf : List Nat, dagWireDepths (gs ++ extra) = dagWireDepths gs ++ suf := by
  induction extra using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
      obtain ⟨suf, hsuf⟩ := ih
      exact ⟨suf ++ [dagDepthAt (dagWireDepths gs ++ suf) g], by
        rw [← List.append_assoc, dagWireDepths_append_singleton, hsuf, List.append_assoc]⟩

private theorem dagWireDepth_append_left {n : Nat} (gs extra : List (CircuitGate n)) {w : Nat}
    (hw : w < gs.length) :
    (dagWireDepths (gs ++ extra)).getD w 0 = (dagWireDepths gs).getD w 0 := by
  obtain ⟨suf, hsuf⟩ := dagWireDepths_append_left gs extra
  rw [hsuf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [dagWireDepths_length]; exact hw)]

private theorem dagWireDepth_append_singleton {n : Nat} (gs : List (CircuitGate n)) (g : CircuitGate n) :
    (dagWireDepths (gs ++ [g])).getD gs.length 0 = dagDepthAt (dagWireDepths gs) g := by
  rw [dagWireDepths_append_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [dagWireDepths_length]), dagWireDepths_length, Nat.sub_self]; rfl

private theorem dagDepth_le_of_getD {n : Nat} (gs : List (CircuitGate n)) (D : Nat)
    (h : ∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D) : dagDepth gs ≤ D :=
  foldl_max_le_bound (dagWireDepths gs) 0 D (Nat.zero_le D) fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      h i (by simpa [dagWireDepths_length] using hi)

private theorem gatesWellFormed_appendList {n : Nat} {gs extra : List (CircuitGate n)}
    (hgs : GatesWellFormed gs)
    (hex : ∀ (j : Nat) (hj : j < extra.length), (extra[j]'hj).RefsLt (gs.length + j)) :
    GatesWellFormed (gs ++ extra) := fun i hi => by
  by_cases hilt : i < gs.length
  · rw [List.getElem_append_left hilt]; exact hgs i hilt
  · simp only [List.length_append] at hi
    rw [List.getElem_append_right (Nat.le_of_not_lt hilt)]
    simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt hilt)] using hex (i - gs.length) (by omega)

private theorem evalWire_append_singleton_lt {n : Nat} (gs : List (CircuitGate n)) (g : CircuitGate n)
    (x : Assignment n) {w : Nat} (hw : w < gs.length) :
    evalWire (gs ++ [g]) x w = evalWire gs x w := evalWire_append_left gs [g] x hw

private theorem evalGate_congr_lt {n : Nat} (gs : List (CircuitGate n)) (x : Assignment n)
    (suf : List Bool) {g : CircuitGate n} (hg : g.RefsLt gs.length) :
    evalGate (evalWireList gs x ++ suf) x g = evalGate (evalWireList gs x) x g := by
  have hl : ∀ w < gs.length,
      (evalWireList gs x ++ suf).getD w false = (evalWireList gs x).getD w false := fun w hw => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [evalWireList_length]; exact hw)]
  cases g with
  | const _ | input _ => rfl
  | notGate s => simp only [CircuitGate.RefsLt] at hg; simp only [evalGate, hl s hg]
  | andList ins =>
      simp only [CircuitGate.RefsLt] at hg; simp only [evalGate]
      apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
      exact ⟨fun h w hw => by rw [← hl w (hg w hw)]; exact h w hw,
        fun h w hw => by rw [hl w (hg w hw)]; exact h w hw⟩
  | orList ins =>
      simp only [CircuitGate.RefsLt] at hg; simp only [evalGate]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, by rw [← hl w (hg w hw)]; exact h⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, by rw [hl w (hg w hw)]; exact h⟩⟩

private theorem dagDepthAt_congr_lt {n : Nat} (gs : List (CircuitGate n)) (suf : List Nat)
    {g : CircuitGate n} (hg : g.RefsLt gs.length) :
    dagDepthAt (dagWireDepths gs ++ suf) g = dagDepthAt (dagWireDepths gs) g := by
  have hl : ∀ w < gs.length, (dagWireDepths gs ++ suf).getD w 0 = (dagWireDepths gs).getD w 0 :=
    fun w hw => by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [dagWireDepths_length]; exact hw)]
  cases g with
  | const _ | input _ => rfl
  | notGate s => simp only [CircuitGate.RefsLt] at hg; simp only [dagDepthAt, hl s hg]
  | andList ins | orList ins =>
      simp only [CircuitGate.RefsLt] at hg; simp only [dagDepthAt]; congr 1
      have hcongr : ∀ l : List Nat, (∀ w ∈ l, w < gs.length) → ∀ init : Nat,
          l.foldl (fun a w => max a ((dagWireDepths gs ++ suf).getD w 0)) init =
          l.foldl (fun a w => max a ((dagWireDepths gs).getD w 0)) init := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons w ws ih =>
            intro hwl init
            simp only [List.foldl_cons, hl w (hwl w List.mem_cons_self)]
            exact ih (fun u hu => hwl u (List.mem_cons_of_mem _ hu)) _
      exact hcongr ins hg 0

private theorem appendLayer_spec {n : Nat} (gs extra : List (CircuitGate n)) (D_g D_e : Nat)
    (hwf : GatesWellFormed gs) (hall : ∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D_g)
    (href : ∀ g ∈ extra, g.RefsLt gs.length)
    (hdep : ∀ g ∈ extra, dagDepthAt (dagWireDepths gs) g ≤ D_e) :
    GatesWellFormed (gs ++ extra) ∧ negCount (gs ++ extra) = negCount gs + negCount extra ∧
    (∀ w < (gs ++ extra).length, (dagWireDepths (gs ++ extra)).getD w 0 ≤ max D_g D_e) ∧
    (∀ (j : Nat) (hj : j < extra.length),
      (dagWireDepths (gs ++ extra)).getD (gs.length + j) 0 =
        dagDepthAt (dagWireDepths gs) (extra[j]'hj)) ∧
    (∀ x w, w < gs.length → evalWire (gs ++ extra) x w = evalWire gs x w) ∧
    (∀ x (j : Nat) (hj : j < extra.length),
      evalWire (gs ++ extra) x (gs.length + j) = evalGate (evalWireList gs x) x (extra[j]'hj)) := by
  induction extra using List.reverseRecOn with
  | nil =>
      repeat rw [List.append_nil]
      exact ⟨hwf, rfl, fun w hw => le_trans (hall w hw) (Nat.le_max_left _ _),
        fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ _ => rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | append_singleton pref g ih =>
      have ih' := ih (fun h hh => href h (List.mem_append_left [g] hh))
        (fun h hh => hdep h (List.mem_append_left [g] hh))
      have hgr : g.RefsLt gs.length := href g (by simp)
      have hgd : dagDepthAt (dagWireDepths gs) g ≤ D_e := hdep g (by simp)
      have hg_refs : g.RefsLt (gs ++ pref).length := by
        cases g with
        | const _ | input _ => trivial
        | notGate s => simp only [CircuitGate.RefsLt, List.length_append] at hgr ⊢; omega
        | andList ins | orList ins =>
            simp only [CircuitGate.RefsLt, List.length_append] at hgr ⊢
            intro w hw; have := hgr w hw; omega
      obtain ⟨suf_d, hsuf_d⟩ := dagWireDepths_append_left gs pref
      have hcg_d : dagDepthAt (dagWireDepths (gs ++ pref)) g = dagDepthAt (dagWireDepths gs) g := by
        rw [hsuf_d]; exact dagDepthAt_congr_lt gs suf_d hgr
      refine ⟨by rw [← List.append_assoc]; exact gatesWellFormed_append_singleton ih'.1 hg_refs,
        by simp [negCount, List.countP_append], fun w hw => ?_, fun j hj => ?_,
        fun x w hw => ?_, fun x j hj => ?_⟩
      · rw [← List.append_assoc] at hw ⊢; simp only [List.length_append, List.length_singleton] at hw
        have hlen_ap : (gs ++ pref).length = gs.length + pref.length := List.length_append
        by_cases hlt : w < (gs ++ pref).length
        · rw [dagWireDepth_append_left (gs ++ pref) [g] hlt]; exact ih'.2.2.1 w hlt
        · have heq : w = (gs ++ pref).length := by rw [hlen_ap]; omega
          subst heq; rw [dagWireDepth_append_singleton, hcg_d]; exact le_trans hgd (Nat.le_max_right _ _)
      · simp only [List.length_append, List.length_singleton] at hj; rw [← List.append_assoc]
        by_cases hjp : j < pref.length
        · rw [dagWireDepth_append_left (gs ++ pref) [g] (by simp; omega), ih'.2.2.2.1 j hjp]
          simp [List.getElem_append_left hjp]
        · have hje : j = pref.length := by omega
          subst hje; rw [show gs.length + pref.length = (gs ++ pref).length by simp,
            dagWireDepth_append_singleton, hcg_d]; simp
      · rw [← List.append_assoc, evalWire_append_singleton_lt (gs ++ pref) g x (by simp; omega),
          ih'.2.2.2.2.1 x w hw]
      · simp only [List.length_append, List.length_singleton] at hj; rw [← List.append_assoc]
        by_cases hjp : j < pref.length
        · rw [evalWire_append_singleton_lt (gs ++ pref) g x (by simp; omega), ih'.2.2.2.2.2 x j hjp]
          simp [List.getElem_append_left hjp]
        · have hje : j = pref.length := by omega
          subst hje; rw [show gs.length + pref.length = (gs ++ pref).length by simp, evalWire_append_singleton]
          obtain ⟨suf, hsuf⟩ := evalWireList_append_left gs pref x
          rw [hsuf, evalGate_congr_lt gs x suf hgr]; simp

/-- Sorted nondecreasing wire predicate: for `i ≤ j`, `ws[i] = true → ws[j] = true` on all `x`. -/
def SortedAscWires {n : Nat} (gs : List (CircuitGate n)) (ws : List Nat) : Prop :=
  (∀ w ∈ ws, w < gs.length) ∧
  ∀ (x : Assignment n) (i j : Nat) (hi : i < ws.length) (hj : j < ws.length),
    i ≤ j → evalWire gs x (ws[i]'hi) = true → evalWire gs x (ws[j]'hj) = true

private theorem sortedInvPow_negCount_zero {n : Nat} (extra : List (CircuitGate n))
    (h : ∀ g ∈ extra, g.isNot = false) : negCount extra = 0 := by
  induction extra with
  | nil => rfl
  | cons g gs ih =>
      simp only [negCount, List.countP_cons, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

private theorem pushDNF_full_spec {n : Nat} (gs : List (CircuitGate n)) (D_g D_in : Nat)
    (hwf : GatesWellFormed gs) (hall : ∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D_g)
    (clauses : List (List Nat)) (hcl : ∀ ins ∈ clauses, ∀ v ∈ ins, v < gs.length)
    (hd : ∀ ins ∈ clauses, ∀ v ∈ ins, (dagWireDepths gs).getD v 0 ≤ D_in) :
    let res := pushDNF gs clauses
    (∃ suf, gs ++ suf = res.1) ∧ GatesWellFormed res.1 ∧ negCount res.1 = negCount gs ∧
    res.1.length = gs.length + clauses.length + 1 ∧ res.2 = gs.length + clauses.length ∧
    res.2 < res.1.length ∧
    (∀ w < res.1.length, (dagWireDepths res.1).getD w 0 ≤ max D_g (D_in + 2)) ∧
    (dagWireDepths res.1).getD res.2 0 ≤ D_in + 2 ∧
    (∀ x, evalWire res.1 x res.2 = clauses.any (fun ins => ins.all fun v => evalWire gs x v)) := by
  have hp := pushDNF_spec gs hwf clauses hcl
  let gs1 := gs ++ clauses.map (CircuitGate.andList (n := n))
  have h1 := appendLayer_spec gs (clauses.map CircuitGate.andList) D_g (D_in + 1) hwf hall
    (fun g hg => by obtain ⟨ins, hi, rfl⟩ := List.mem_map.mp hg; exact hcl ins hi)
    (fun g hg => by
      obtain ⟨ins, hi, rfl⟩ := List.mem_map.mp hg; simp only [dagDepthAt]
      have := foldl_max_getD_le_bound ins (dagWireDepths gs) 0 D_in (Nat.zero_le _) (hd ins hi)
      omega)
  let orG : CircuitGate n := .orList ((List.range clauses.length).map (gs.length + ·))
  have hor_d : dagDepthAt (dagWireDepths gs1) orG ≤ D_in + 2 := by
    simp only [orG, dagDepthAt]
    have hfd := foldl_max_getD_le_bound ((List.range clauses.length).map (gs.length + ·))
      (dagWireDepths gs1) 0 (D_in + 1) (Nat.zero_le _) fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hjc : j < clauses.length := List.mem_range.mp hj
      rw [h1.2.2.2.1 j (by simp [hjc]), List.getElem_map]
      have hfd0 := foldl_max_getD_le_bound (clauses[j]'hjc) (dagWireDepths gs) 0 D_in
        (Nat.zero_le _) (hd _ (List.getElem_mem hjc))
      change 1 + _ ≤ D_in + 1; omega
    exact le_trans (Nat.add_le_add_left hfd 1) (by omega)
  have h2 := appendLayer_spec gs1 [orG] (max D_g (D_in + 1)) (D_in + 2) h1.1 h1.2.2.1
    (fun g hg => by
      simp only [List.mem_singleton] at hg; subst hg; simp only [CircuitGate.RefsLt]
      rintro w hw; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_range] at hj; simp only [gs1, List.length_append, List.length_map]; omega)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hor_d)
  refine ⟨hp.1, hp.2.1, hp.2.2.1, by simp [pushDNF]; omega, by simp [pushDNF], hp.2.2.2.1,
    fun w hw => by dsimp only [pushDNF] at hw ⊢; exact le_trans (h2.2.2.1 w hw) (by omega),
    by dsimp only [pushDNF]; rw [dagWireDepth_append_singleton]; exact hor_d, hp.2.2.2.2⟩

private def foldlPushDNF {n : Nat} (gs : List (CircuitGate n)) :
    List (List (List Nat)) → List (CircuitGate n) × List Nat
  | [] => (gs, [])
  | cls :: rest =>
      let r1 := pushDNF gs cls
      let r2 := foldlPushDNF r1.1 rest
      (r2.1, r1.2 :: r2.2)

private theorem foldlPushDNF_len {n : Nat} (gs : List (CircuitGate n)) :
    ∀ clss : List (List (List Nat)), (foldlPushDNF gs clss).2.length = clss.length
  | [] => rfl
  | _ :: rest => by simp [foldlPushDNF, foldlPushDNF_len _ rest]

private theorem foldlPushDNF_spec {n : Nat} (gs : List (CircuitGate n)) (D_g D_in : Nat)
    (hwf : GatesWellFormed gs) (hall : ∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D_g) :
    ∀ clss : List (List (List Nat)),
      (∀ cls ∈ clss, ∀ ins ∈ cls, ∀ v ∈ ins, v < gs.length) →
      (∀ cls ∈ clss, ∀ ins ∈ cls, ∀ v ∈ ins, (dagWireDepths gs).getD v 0 ≤ D_in) →
      let res := foldlPushDNF gs clss
      (∃ suf, gs ++ suf = res.1) ∧ res.2.length = clss.length ∧ GatesWellFormed res.1 ∧
      negCount res.1 = negCount gs ∧
      res.1.length = gs.length + clss.length + (clss.map List.length).sum ∧
      (∀ w < res.1.length, (dagWireDepths res.1).getD w 0 ≤ max D_g (D_in + 2)) ∧
      (∀ v ∈ res.2, v < res.1.length ∧ (dagWireDepths res.1).getD v 0 ≤ D_in + 2) ∧
      ∀ x (j : Nat) (hj : j < clss.length),
        evalWire res.1 x (res.2[j]'(by rw [foldlPushDNF_len]; exact hj)) =
          (clss[j]'hj).any (fun ins => ins.all fun v => evalWire gs x v) := by
  intro clss; induction clss generalizing gs D_g with
  | nil =>
      intro _ _
      exact ⟨⟨[], by simp [foldlPushDNF]⟩, rfl, hwf, rfl, by simp [foldlPushDNF],
        fun w hw => by simpa [foldlPushDNF] using le_trans (hall w hw) (Nat.le_max_left _ _),
        (fun _ h => by simp [foldlPushDNF] at h), fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons cls rest ih =>
      intro hcl hd
      obtain ⟨⟨suf1, hsuf1⟩, hwf1, hnc1, hlen1, _, hr2lt1, hda1, hdr1, hev1⟩ :=
        pushDNF_full_spec gs D_g D_in hwf hall cls
          (hcl cls List.mem_cons_self) (hd cls List.mem_cons_self)
      obtain ⟨⟨suf2, hsuf2⟩, hr2len, hwf2, hnc2, hlen2, hda2, hdr2, hev2⟩ :=
        ih (pushDNF gs cls).1 (max D_g (D_in + 2)) hwf1 hda1
          (fun c hc ins hi v hv => by
            rw [← hsuf1, List.length_append]
            have := hcl c (List.mem_cons_of_mem _ hc) ins hi v hv; omega)
          (fun c hc ins hi v hv => by
            rw [← hsuf1, dagWireDepth_append_left gs suf1
              (hcl c (List.mem_cons_of_mem _ hc) ins hi v hv)]
            exact hd c (List.mem_cons_of_mem _ hc) ins hi v hv)
      refine ⟨⟨suf1 ++ suf2, by dsimp only [foldlPushDNF]; rw [← List.append_assoc, hsuf1, hsuf2]⟩,
        by simp [foldlPushDNF, hr2len], hwf2, by simp only [foldlPushDNF]; rw [hnc2, hnc1],
        by simp only [foldlPushDNF, List.length_cons, List.map_cons, List.sum_cons]
           rw [hlen2, hlen1]; omega,
        fun w hw => by
          simp only [foldlPushDNF] at hw ⊢
          simpa [show max (max D_g (D_in + 2)) (D_in + 2) = max D_g (D_in + 2) by omega] using
            hda2 w hw,
        fun v hv => by
          simp only [foldlPushDNF, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact ⟨by change _ < (foldlPushDNF (pushDNF gs cls).1 rest).1.length
                      rw [← hsuf2, List.length_append]; omega,
              by change (dagWireDepths (foldlPushDNF (pushDNF gs cls).1 rest).1).getD _ 0 ≤ _
                 rw [← hsuf2, dagWireDepth_append_left _ suf2 hr2lt1]; exact hdr1⟩
          · exact hdr2 v hv,
        fun x j hj => by
          cases j with
          | zero =>
              simp only [foldlPushDNF, List.getElem_cons_zero]
              rw [← hsuf2, evalWire_append_left _ suf2 x hr2lt1, hev1 x]
          | succ j =>
              simp only [foldlPushDNF, List.getElem_cons_succ]
              rw [hev2 x j (by simp only [List.length_cons] at hj; omega)]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.all_eq_true]
              let cs := cls :: rest
              refine exists_congr fun ins => and_congr_right fun hi => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
              · have hv0 := hcl (cs[j + 1]) (List.getElem_mem hj) ins hi v hv
                have := h v hv; rwa [← hsuf1, evalWire_append_left gs suf1 x hv0] at this
              · have hv0 := hcl (cs[j + 1]) (List.getElem_mem hj) ins hi v hv
                have := h v hv; rwa [← hsuf1, evalWire_append_left gs suf1 x hv0]⟩

/-- **Appendix `A.2` (`sortedInvPow`):** Inverts `m ≤ b ^ r` sorted nondecreasing wires
in `CircuitGate n` using `≤ r * (b + 1) + 1` `.notGate`s, `+ (5 * r + 1)` depth, and
`≤ (8 * r + 1) * m` additional gates. -/
def sortedInvPow {n : Nat} (b : Nat) :
    Nat → List (CircuitGate n) → List Nat → List (CircuitGate n) × List Nat
  | _, gs, [] => (gs, [])
  | 0, gs, ws =>
      (gs ++ ws.map CircuitGate.notGate, (List.range ws.length).map (gs.length + ·))
  | r + 1, gs, ws =>
      let m := ws.length
      let c := max 1 (b ^ r)
      let k := (m + c - 1) / c
      let L := min m c
      let s := (List.range (k + 1)).map fun j => ws.getD (min (j * c) (m - 1)) 0
      let gs1 := gs ++ s.map CircuitGate.notGate
      let uClauses := (List.range L).map fun t => (List.range k).map fun j =>
        [s.getD (j + 1) 0, gs.length + j, ws.getD (min (j * c + t) (m - 1)) 0]
      let uRes := foldlPushDNF gs1 uClauses
      let rRes := sortedInvPow b r uRes.1 uRes.2
      let rClauses := (List.range m).map fun i =>
        [[gs.length + (i / c + 1)], [gs.length + (i / c), rRes.2.getD (i % c) 0]]
      foldlPushDNF rRes.1 rClauses

private theorem sortedInvPow_len {n : Nat} (b : Nat) :
    ∀ (r : Nat) (gs : List (CircuitGate n)) (ws : List Nat),
      (sortedInvPow b r gs ws).2.length = ws.length
  | 0, gs, [] => rfl
  | 0, gs, a :: tl => by simp [sortedInvPow]
  | _ + 1, gs, [] => rfl
  | r + 1, gs, a :: tl => by simp [sortedInvPow, foldlPushDNF_len]

/-- Specification for `sortedInvPow` (`Appendix A.2`): appends monotonically, preserves
well-formedness, bounds `.notGate`s at `≤ r * (b + 1) + 1`, depth at `≤ D + 5 * r + 1`,
and added gates at `≤ (8 * r + 1) * ws.length`, and inverts every wire in `ws`. -/
theorem ajs23_appA2_sortedInv {n : Nat} (b : Nat) (hb : 2 ≤ b) :
    ∀ (r : Nat) (gs : List (CircuitGate n)) (ws : List Nat) (D : Nat),
      GatesWellFormed gs → ws.length ≤ b ^ r → SortedAscWires gs ws →
      (∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D) →
      let res := sortedInvPow b r gs ws
      (∃ suf, gs ++ suf = res.1) ∧ res.2.length = ws.length ∧ GatesWellFormed res.1 ∧
      negCount res.1 ≤ negCount gs + r * (b + 1) + 1 ∧
      res.1.length ≤ gs.length + (8 * r + 1) * ws.length ∧
      (∀ v < res.1.length, (dagWireDepths res.1).getD v 0 ≤ D + 5 * r + 1) ∧
      (∀ v ∈ res.2, v < res.1.length) ∧
      (∀ x (i : Nat) (hi : i < ws.length),
        evalWire res.1 x (res.2[i]'(by rw [sortedInvPow_len]; exact hi)) = !(evalWire gs x (ws[i]'hi))) := by
  intro r; induction r with
  | zero =>
      intro gs ws D hwf hlen hsort hall; cases ws with
      | nil =>
          exact ⟨⟨[], by simp [sortedInvPow]⟩, rfl, hwf, by simp [sortedInvPow], by simp [sortedInvPow],
            fun v hv => le_trans (hall v hv) (by omega), (fun _ h => by simp [sortedInvPow] at h),
            fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | cons w₀ tl =>
          simp only [Nat.pow_zero, List.length_cons] at hlen
          have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega); subst htl
          have hw0 : w₀ < gs.length := hsort.1 w₀ List.mem_cons_self
          have hlay := appendLayer_spec gs [.notGate w₀] D (D + 1) hwf hall
            (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hw0)
            (fun g hg => by
              simp only [List.mem_singleton] at hg; subst hg; simp only [dagDepthAt]
              have := hall w₀ hw0; omega)
          refine ⟨⟨[.notGate w₀], rfl⟩, by simp [sortedInvPow], by simpa [sortedInvPow] using hlay.1,
            by simp only [sortedInvPow, List.map_cons, List.map_nil]; rw [hlay.2.1]; simp [negCount, CircuitGate.isNot],
            by simp [sortedInvPow], fun v hv => by
              simp only [sortedInvPow, List.map_cons, List.map_nil] at hv ⊢; have := hlay.2.2.1 v hv; omega,
            fun v hv => by simp [sortedInvPow] at hv; simp [hv, sortedInvPow],
            fun x i hi => by
              have : i = 0 := by simp at hi; exact hi
              subst this; simp only [sortedInvPow, List.length_cons, List.length_nil,
                List.map_cons, List.map_nil, List.getElem_cons_zero]
              change evalWire (gs ++ [.notGate w₀]) x ([gs.length + 0][0]) = _
              rw [List.getElem_cons_zero, hlay.2.2.2.2.2 x 0 (by simp)]; rfl⟩
  | succ r ih =>
      intro gs ws D hwf hlen hsort hall; by_cases hnil : ws = []
      · subst hnil
        exact ⟨⟨[], by simp [sortedInvPow]⟩, rfl, hwf, by simp [sortedInvPow]; omega,
          by simp [sortedInvPow], fun v hv => le_trans (hall v hv) (by omega),
          (fun _ h => by simp [sortedInvPow] at h), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
      · obtain ⟨a, rest, hws⟩ := List.exists_cons_of_ne_nil hnil
        have hm : 0 < ws.length := by rw [hws]; simp
        set m := ws.length; set c := max 1 (b ^ r)
        have hc_eq : c = b ^ r := max_eq_right (Nat.pow_pos (by omega))
        have hc : 0 < c := by omega
        have hdiv := div_ceil_bounds m c hm hc
        set k := (m + c - 1) / c; set L := min m c
        have hk_le_b : k ≤ b := by
          have hm_le : m ≤ b * c := by rw [hc_eq, Nat.mul_comm]; simpa [Nat.pow_succ] using hlen
          exact Nat.le_of_lt_succ (by have := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hdiv.2.2.1 hm_le); omega)
        let s := (List.range (k + 1)).map fun j => ws.getD (min (j * c) (m - 1)) 0
        have hs_len : s.length = k + 1 := by simp [s]
        have hgetD_elem : ∀ (l : List Nat) (idx d : Nat) (hi : idx < l.length), l.getD idx d = l[idx]'hi :=
          fun l idx d hi => by simp [List.getD_eq_getElem?_getD, hi]
        have hs_at : ∀ j ≤ k, s.getD j 0 = ws[min (j * c) (m - 1)]'(by dsimp only [m]; omega) := fun j hj => by
          rw [hgetD_elem s j 0 (by rw [hs_len]; omega)]; simp only [s, List.getElem_map, List.getElem_range]
          exact hgetD_elem ws _ 0 (by dsimp only [m]; omega)
        have hs_in : ∀ w ∈ s, w < gs.length := fun w hw => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
          exact hsort.1 _ (getD_mem_of_lt ws _ 0 (by omega : min (j * c) (m - 1) < ws.length))
        let gs1 := gs ++ s.map CircuitGate.notGate
        have hL1 := appendLayer_spec gs (s.map CircuitGate.notGate) D (D + 1) hwf hall
          (fun g hg => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg; exact hs_in w hw)
          (fun g hg => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg; simp only [dagDepthAt]
            have := hall w (hs_in w hw); omega)
        have hns_nc : negCount (s.map (CircuitGate.notGate (n := n))) = k + 1 := by
          simp only [negCount, List.countP_map, Function.comp_def, CircuitGate.isNot, List.countP_true]; exact hs_len
        have hgs1_len : gs1.length = gs.length + (k + 1) := by simp [gs1, hs_len]
        let uClauses := (List.range L).map fun t => (List.range k).map fun j =>
          [s.getD (j + 1) 0, gs.length + j, ws.getD (min (j * c + t) (m - 1)) 0]
        have hu_ref : ∀ cls ∈ uClauses, ∀ ins ∈ cls, ∀ v ∈ ins,
            v < gs1.length ∧ (dagWireDepths gs1).getD v 0 ≤ D + 1 := by
          intro cls hc' ins hi v hv
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          have hjk : j < k := List.mem_range.mp hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          have hlt_v : v < gs1.length := by
            rcases hv with rfl | rfl | rfl
            · have := hs_in _ (getD_mem_of_lt s (j + 1) 0 (by rw [hs_len]; omega)); rw [hgs1_len]; omega
            · rw [hgs1_len]; omega
            · have := hsort.1 _ (getD_mem_of_lt ws (min (j * c + t) (m - 1)) 0 (by dsimp only [m]; omega))
              rw [hgs1_len]; omega
          exact ⟨hlt_v, by simpa [show max D (D + 1) = D + 1 by omega] using hL1.2.2.1 _ hlt_v⟩
        obtain ⟨⟨sufU, hsufU⟩, hu_len2, hu_wf, hu_nc, hu_len1, hu_da, hu_mem, hu_ev⟩ :=
          foldlPushDNF_spec gs1 (D + 1) (D + 1) hL1.1
            (fun w hw => by simpa [show max D (D + 1) = D + 1 by omega] using hL1.2.2.1 w hw)
            uClauses (fun cls hc' ins hi v hv => (hu_ref cls hc' ins hi v hv).1)
            (fun cls hc' ins hi v hv => (hu_ref cls hc' ins hi v hv).2)
        let uRes := foldlPushDNF gs1 uClauses
        have hu_len_eq : uRes.2.length = L := by rw [hu_len2]; simp [uClauses]
        have hu_eval : ∀ x t (ht : t < L),
            evalWire uRes.1 x (uRes.2[t]'(by omega)) = true ↔
              ∃ j < k, evalWire gs x (s.getD (j + 1) 0) = true ∧ evalWire gs x (s.getD j 0) = false ∧
                evalWire gs x (ws.getD (min (j * c + t) (m - 1)) 0) = true := fun x t ht => by
          rw [hu_ev x t (by simp [uClauses, ht])]
          simp only [uClauses, List.getElem_map, List.getElem_range, List.any_map, List.any_eq_true, List.mem_range]
          refine exists_congr fun j => and_congr_right fun hj => ?_
          have h1 := hL1.2.2.2.2.1 x _ (hs_in _ (getD_mem_of_lt s (j + 1) 0 (by rw [hs_len]; omega)))
          have h2 : evalWire gs1 x (gs.length + j) = !(evalWire gs x (s.getD j 0)) := by
            rw [hL1.2.2.2.2.2 x j (by simp [hs_len]; omega), List.getElem_map]
            change (!(evalWire gs x (s[j]'(by rw [hs_len]; omega)))) = _
            rw [← hgetD_elem s j 0 (by rw [hs_len]; omega)]
          have h3 := hL1.2.2.2.2.1 x _ (hsort.1 _
            (getD_mem_of_lt ws (min (j * c + t) (m - 1)) 0 (by dsimp only [m]; omega)))
          dsimp only [Function.comp_def, gs1] at h1 h3 ⊢
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
          rw [h1, h2, h3, Bool.not_eq_true']
        have hsort_u : SortedAscWires uRes.1 uRes.2 := ⟨fun v hv => (hu_mem v hv).1,
          fun x t₁ t₂ ht₁ ht₂ hle h1 => by
            obtain ⟨j, hj, hs1, hs0, hbw1⟩ := (hu_eval x t₁ (by omega)).mp h1
            refine (hu_eval x t₂ (by omega)).mpr ⟨j, hj, hs1, hs0, ?_⟩
            have hi1 : min (j * c + t₁) (m - 1) < ws.length := by dsimp only [m]; omega
            have hi2 : min (j * c + t₂) (m - 1) < ws.length := by dsimp only [m]; omega
            rw [hgetD_elem ws _ 0 hi1] at hbw1; rw [hgetD_elem ws _ 0 hi2]
            exact hsort.2 x _ _ hi1 hi2 (by omega) hbw1⟩
        obtain ⟨⟨sufR, hsufR⟩, hrec_len2, hrec_wf, hrec_nc, hrec_len1, hrec_dp, hrec_mem, hrec_ev⟩ :=
          ih uRes.1 uRes.2 (D + 3) hu_wf (by rw [hu_len_eq]; exact le_trans (Nat.min_le_right m c) (by omega))
            hsort_u fun w hw => by simpa [show max (D + 1) (D + 1 + 2) = D + 3 by omega] using hu_da w hw
        let rRes := sortedInvPow b r uRes.1 uRes.2
        have hdiv_lt : ∀ i < m, i / c < k := fun i hi => by
          have hm_kc := hdiv.2.2.2.1; rw [Nat.mul_comm] at hm_kc; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hm_kc)
        have hmod_lt : ∀ i < m, i % c < L := fun i hi => by
          dsimp only [L]; by_cases hmc : m ≤ c
          · have := Nat.div_add_mod i c; have : i / c = 0 := Nat.div_eq_of_lt (by omega); rw [min_eq_left hmc]; omega
          · rw [min_eq_right (by omega : c ≤ m)]; exact Nat.mod_lt i hc
        have hrec_eq : ∀ x w, w < gs1.length → evalWire rRes.1 x w = evalWire gs1 x w := fun x w hw => by
          rw [← hsufR, evalWire_append_left _ sufR x (by rw [← hsufU, List.length_append]; omega),
            ← hsufU, evalWire_append_left gs1 sufU x hw]
        let rClauses := (List.range m).map fun i =>
          [[gs.length + (i / c + 1)], [gs.length + (i / c), rRes.2.getD (i % c) 0]]
        have hr_ref : ∀ cls ∈ rClauses, ∀ ins ∈ cls, ∀ v ∈ ins,
            v < rRes.1.length ∧ (dagWireDepths rRes.1).getD v 0 ≤ D + 5 * r + 4 := by
          intro cls hcl ins hi v hv; obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hcl; have him := List.mem_range.mp hi'
          have hv_lt : v < rRes.1.length := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            · subst hv
              have := hdiv_lt i him; rw [← hsufR, ← hsufU, List.length_append, List.length_append, hgs1_len]; omega
            · rcases hv with rfl | rfl
              · have := hdiv_lt i him; rw [← hsufR, ← hsufU, List.length_append, List.length_append, hgs1_len]; omega
              · exact hrec_mem _ (getD_mem_of_lt rRes.2 _ 0 (by rw [hrec_len2, hu_len_eq]; exact hmod_lt i him))
          exact ⟨hv_lt, by simpa [show D + 3 + 5 * r + 1 = D + 5 * r + 4 by omega] using hrec_dp _ hv_lt⟩
        obtain ⟨⟨sufF, hsufF⟩, hr_len2, hr_wf, hr_nc, hr_len1, hr_da, hr_mem, hr_ev⟩ :=
          foldlPushDNF_spec rRes.1 (D + 5 * r + 4) (D + 5 * r + 4) hrec_wf
            (fun w hw => by simpa [show D + 3 + 5 * r + 1 = D + 5 * r + 4 by omega] using hrec_dp w hw)
            rClauses (fun cls hcl ins hi v hv => (hr_ref cls hcl ins hi v hv).1)
            (fun cls hcl ins hi v hv => (hr_ref cls hcl ins hi v hv).2)
        have huf_sum : (uClauses.map List.length).sum = L * k := by
          dsimp only [uClauses]; simp [List.map_map, Function.comp_def, List.sum_replicate]
        have hrf_sum : (rClauses.map List.length).sum = 2 * m := by
          dsimp only [rClauses]; simp [List.map_map, Function.comp_def, List.sum_replicate]; omega
        have hres_eq : sortedInvPow b (r + 1) gs ws = foldlPushDNF rRes.1 rClauses := by
          cases hws_c : ws with | nil => exact absurd hws_c hnil | cons _ _ => subst hws_c; rfl
        refine ⟨by rw [hres_eq]; exact ⟨s.map CircuitGate.notGate ++ sufU ++ sufR ++ sufF, by
              rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
              change ((gs1 ++ sufU) ++ sufR) ++ sufF = _; rw [hsufU, hsufR, hsufF]⟩,
          by rw [hres_eq, hr_len2]; simp [rClauses, m], by rw [hres_eq]; exact hr_wf,
          by rw [hres_eq, hr_nc]; dsimp only [rRes, uRes, gs1] at hrec_nc hu_nc ⊢
             rw [hu_nc, hL1.2.1, hns_nc] at hrec_nc
             have hkb : r * (k + 1) ≤ r * (b + 1) := Nat.mul_le_mul_left r (by omega)
             rw [Nat.succ_mul]; omega,
          ?_, fun v hv => by rw [hres_eq] at hv ⊢; exact le_trans (hr_da v hv) (by omega),
          fun v hv => by rw [hres_eq] at hv ⊢; exact (hr_mem v hv).1, fun x i hi => ?_⟩
        · change (sortedInvPow b (r + 1) gs ws).1.length ≤ gs.length + (8 * (r + 1) + 1) * m
          rw [hres_eq, hr_len1, hrf_sum]
          have he1 : rRes.1.length ≤ uRes.1.length + (8 * r + 1) * L := by
            change (sortedInvPow b r uRes.1 uRes.2).1.length ≤ _; rw [← hu_len_eq]; exact hrec_len1
          have he2 : uRes.1.length = gs.length + (k + 1) + L + L * k := by
            simpa [uRes, gs1, hs_len, huf_sum, show uClauses.length = L by simp [uClauses], Nat.add_assoc] using hu_len1
          have hrec_m : (8 * r + 1) * L ≤ (8 * r + 1) * m := Nat.mul_le_mul_left _ (Nat.min_le_left m c)
          have hLk : L * k ≤ 2 * m := by rw [Nat.mul_comm]; exact hdiv.2.2.2.2
          have heq8 : (8 * (r + 1) + 1) * m = (8 * r + 1) * m + 8 * m := by
            rw [show 8 * (r + 1) + 1 = (8 * r + 1) + 8 by omega, Nat.add_mul]
          have hL_m : L ≤ m := Nat.min_le_left m c
          have hrc_len : rClauses.length = m := by simp [rClauses]
          rw [hrc_len]; dsimp only [rRes] at he1 ⊢; omega
        · have hre_x : ((sortedInvPow b (r + 1) gs ws).2[i]'(by rw [sortedInvPow_len]; exact hi)) =
              ((foldlPushDNF rRes.1 rClauses).2[i]'(by rw [hr_len2]; simp [rClauses]; exact hi)) := by
            have aux : ∀ (l₁ l₂ : List Nat) (hl : l₁ = l₂) h1 h2, l₁[i]'h1 = l₂[i]'h2 :=
              fun _ _ hl => by subst hl; intro _ _; rfl
            exact aux _ _ (congrArg Prod.snd hres_eq) _ _
          rw [hre_x]; change evalWire (sortedInvPow b (r + 1) gs ws).1 x _ = !(evalWire gs x (ws[i]'hi))
          rw [hres_eq]
          have him : i < m := hi; have hj0 : i / c < k := hdiv_lt i him; have ht0 : i % c < L := hmod_lt i him
          rw [hr_ev x i (by simp [rClauses, him])]
          simp only [rClauses, List.getElem_map, List.getElem_range, List.any_cons, List.any_nil,
            Bool.or_false, List.all_cons, List.all_nil, Bool.and_true]
          have hns_r : ∀ j < k + 1, evalWire rRes.1 x (gs.length + j) = !(evalWire gs x (s.getD j 0)) := fun j hj => by
            rw [hrec_eq x _ (by rw [hgs1_len]; omega), hL1.2.2.2.2.2 x j (by simp [hs_len]; omega), List.getElem_map]
            change (!(evalWire gs x (s[j]'(by rw [hs_len]; omega)))) = _
            rw [← hgetD_elem s j 0 (by rw [hs_len]; omega)]
          have hnu_eq : evalWire rRes.1 x (rRes.2.getD (i % c) 0) =
              !(evalWire uRes.1 x (uRes.2[i % c]'(by rw [hu_len_eq]; exact ht0))) := by
            have hlt_r : i % c < uRes.2.length := by rw [hu_len_eq]; exact ht0
            rw [hgetD_elem rRes.2 (i % c) 0 (by rw [hrec_len2]; exact hlt_r), hrec_ev x (i % c) hlt_r]
          rw [hns_r _ (by omega), hns_r _ (by omega), hnu_eq]
          have hs_mono : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ k → evalWire gs x (s.getD j₁ 0) = true →
              evalWire gs x (s.getD j₂ 0) = true := fun j₁ j₂ hle hjk hv1 => by
            have hidx1 : min (j₁ * c) (m - 1) < ws.length := by dsimp only [m]; omega
            have hidx2 : min (j₂ * c) (m - 1) < ws.length := by dsimp only [m]; omega
            rw [hs_at j₁ (by omega)] at hv1; rw [hs_at j₂ hjk]
            exact hsort.2 x _ _ hidx1 hidx2
              (le_min (le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right c hle)) (Nat.min_le_right _ _)) hv1
          have hi_mod : i = (i / c) * c + (i % c) := by
            have := Nat.div_add_mod i c; rw [Nat.mul_comm] at this; exact this.symm
          have hb_i : evalWire gs x (ws.getD (min ((i / c) * c + i % c) (m - 1)) 0) = evalWire gs x (ws[i]'him) := by
            have hmn : min ((i / c) * c + i % c) (m - 1) = i := by rw [← hi_mod]; dsimp only [m] at *; omega
            rw [hmn, hgetD_elem ws i 0 him]
          cases hwi : evalWire gs x (ws[i]'him) with
          | true =>
              have hs1_t : evalWire gs x (s.getD (i / c + 1) 0) = true := by
                have hle_i : i ≤ min ((i / c + 1) * c) (m - 1) := by
                  have hml := Nat.mod_lt i hc
                  have hmul : (i / c + 1) * c = (i / c) * c + c := by rw [Nat.add_mul, Nat.one_mul]
                  dsimp only [m] at *; apply le_min <;> omega
                rw [hs_at (i / c + 1) (by omega)]; exact hsort.2 x i _ him _ hle_i hwi
              rw [hs1_t, Bool.not_true, Bool.false_or]
              cases hs0 : evalWire gs x (s.getD (i / c) 0)
              · simp [(hu_eval x (i % c) ht0).mpr ⟨i / c, hj0, hs1_t, hs0, by rw [hb_i, hwi]⟩]
              · simp
          | false =>
              cases hs1 : evalWire gs x (s.getD (i / c + 1) 0)
              · simp
              · have hs0_f : evalWire gs x (s.getD (i / c) 0) = false := by
                  by_contra hne
                  have hs0_t := Bool.eq_true_of_not_eq_false hne; rw [hs_at (i / c) (by omega)] at hs0_t
                  have hle_c : (i / c) * c ≤ i := by
                    have := Nat.le_add_right ((i / c) * c) (i % c); rwa [← hi_mod] at this
                  have : evalWire gs x (ws[i]'him) = true :=
                    hsort.2 x _ i _ him (le_trans (Nat.min_le_left _ _) hle_c) hs0_t
                  rw [hwi] at this; cases this
                have hu_f : evalWire uRes.1 x (uRes.2[i % c]'(by rw [hu_len_eq]; exact ht0)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hut
                  obtain ⟨j, hj, hjs1, hjs0, hjb⟩ := (hu_eval x (i % c) ht0).mp hut
                  rcases Nat.lt_trichotomy j (i / c) with hlt | rfl | hgt
                  · have := hs_mono (j + 1) (i / c) hlt (by omega) hjs1; rw [hs0_f] at this; cases this
                  · rw [hb_i, hwi] at hjb; cases hjb
                  · have := hs_mono (i / c + 1) j hgt (by omega) hs1; rw [hjs0] at this; cases this
                rw [hs0_f, hu_f]; simp

/-! ### Part 4.2: Syntactic-Monotone `DT_{O(log n)}(mon-AC⁰)` & `Theorem 1.3` (`O(n^ε)` Negations) -/

/-- Uniform `DT_{O(log n)}(mon-AC⁰)` with syntactic-monotone (`0`-negation) `AndOrNegDAG`
queries of constant depth and polynomial size (`Theorem 1.3`). -/
def InDTMonAC0Syn (L : Word → Bool) : Prop :=
  ∃ (d H K R c : Nat) (t : ∀ n : Nat, QTree (AndOrNegDAG n)),
    (∀ n, (t n).height ≤ H * Nat.clog 2 (n + 2) + K) ∧
    (∀ n, (t n).AllQueries fun C =>
      C.WellFormed ∧ C.negGates = 0 ∧ dagDepth C.gates ≤ d ∧ C.gates.length ≤ R * (n + 2) ^ c) ∧
    (∀ n (x : Assignment n), (t n).eval AndOrNegDAG.eval x = L (wordOfFun x))

/-- Shifts internal wire references of a `CircuitGate n` by `off`. -/
def shiftCG {n : Nat} (off : Nat) : CircuitGate n → CircuitGate n
  | .const b => .const b
  | .input idx => .input idx
  | .notGate w => .notGate (off + w)
  | .andList ins => .andList (ins.map (off + ·))
  | .orList ins => .orList (ins.map (off + ·))

private theorem shiftCG_refsLt {n : Nat} (off k : Nat) (g : CircuitGate n) :
    g.RefsLt k → (shiftCG off g).RefsLt (off + k) := by
  cases g with
  | const _ | input _ => intro _; trivial
  | notGate w => intro hw; exact Nat.add_lt_add_left hw off
  | andList ins | orList ins =>
      intro h v hv; simp only [List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv; exact Nat.add_lt_add_left (h u hu) off

private theorem negCount_append_singleton {n : Nat} (gs : List (CircuitGate n)) (g : CircuitGate n) :
    negCount (gs ++ [g]) = negCount gs + if g.isNot then 1 else 0 := by
  simp [negCount, List.countP_append]

private theorem appendShifted_spec {n : Nat} (gs ext : List (CircuitGate n)) (D d : Nat)
    (hgs : GatesWellFormed gs) (hall : ∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D)
    (hext : GatesWellFormed ext) (hedp : ∀ w < ext.length, (dagWireDepths ext).getD w 0 ≤ d) :
    let res := gs ++ ext.map (shiftCG gs.length)
    GatesWellFormed res ∧
    negCount res = negCount gs + negCount ext ∧
    (∀ w < res.length, (dagWireDepths res).getD w 0 ≤ max D d) ∧
    (∀ (j : Nat), j < ext.length →
      (dagWireDepths res).getD (gs.length + j) 0 = (dagWireDepths ext).getD j 0) ∧
    (∀ (x : Assignment n) (j : Nat), j < ext.length →
      evalWire res x (gs.length + j) = evalWire ext x j) := by
  induction ext using List.reverseRecOn with
  | nil =>
      simp only [List.map_nil, List.append_nil]
      exact ⟨hgs, by simp [negCount], fun w hw => le_trans (hall w hw) (Nat.le_max_left _ _),
        fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | append_singleton pre g ih =>
      have hpre_wf : GatesWellFormed pre := fun i hi => by
        simpa [List.getElem_append_left hi] using hext i (Nat.lt_trans hi (by simp))
      have hpre_dp : ∀ w < pre.length, (dagWireDepths pre).getD w 0 ≤ d := fun w hw => by
        obtain ⟨suf, hsuf⟩ := dagWireDepths_append_left pre [g]
        simpa [hsuf, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [dagWireDepths_length]; exact hw)] using
          hedp w (Nat.lt_trans hw (by simp))
      obtain ⟨hwf1, hnc1, hdp1, hdpeq, heveq⟩ := ih hpre_wf hpre_dp
      have hg_lt : g.RefsLt pre.length := by simpa using hext pre.length (by simp)
      have res_eq : gs ++ (pre ++ [g]).map (shiftCG gs.length) =
          (gs ++ pre.map (shiftCG gs.length)) ++ [shiftCG gs.length g] := by simp [List.append_assoc]
      have hwf2 : GatesWellFormed (gs ++ (pre ++ [g]).map (shiftCG gs.length)) := by
        rw [res_eq]
        exact gatesWellFormed_append_singleton hwf1
          (by simpa [List.length_append, List.length_map] using shiftCG_refsLt gs.length pre.length g hg_lt)
      have hnc2 : negCount (gs ++ (pre ++ [g]).map (shiftCG gs.length)) =
          negCount gs + negCount (pre ++ [g]) := by
        have hisn : (shiftCG gs.length g).isNot = g.isNot := by cases g <;> rfl
        rw [res_eq, negCount_append_singleton, negCount_append_singleton, hnc1, hisn]; omega
      have hdp_at : dagDepthAt (dagWireDepths (gs ++ pre.map (shiftCG gs.length))) (shiftCG gs.length g) =
          dagDepthAt (dagWireDepths pre) g := by
        have hfl : ∀ (ins : List Nat) (hins : ∀ s ∈ ins, s < pre.length) (init : Nat),
            (ins.map (gs.length + ·)).foldl
              (fun acc s => max acc ((dagWireDepths (gs ++ pre.map (shiftCG gs.length))).getD s 0)) init =
            ins.foldl (fun acc s => max acc ((dagWireDepths pre).getD s 0)) init := by
          intro ins hins init; induction ins generalizing init with
          | nil => rfl
          | cons a as iha =>
              simp only [List.map_cons, List.foldl_cons]; rw [hdpeq a (hins a List.mem_cons_self)]
              exact iha (fun b hb => hins b (List.mem_cons_of_mem _ hb)) _
        cases g with
        | const _ | input _ => rfl
        | notGate w => simp only [shiftCG, dagDepthAt]; rw [hdpeq w hg_lt]
        | andList ins | orList ins => simp only [shiftCG, dagDepthAt]; rw [hfl ins hg_lt]
      have h1len : (dagWireDepths (gs ++ pre.map (shiftCG gs.length))).length = gs.length + pre.length := by
        rw [dagWireDepths_length, List.length_append, List.length_map]
      have h2len : (dagWireDepths pre).length = pre.length := dagWireDepths_length pre
      have hdp_end : (dagWireDepths (gs ++ (pre ++ [g]).map (shiftCG gs.length))).getD
          (gs.length + pre.length) 0 = (dagWireDepths (pre ++ [g])).getD pre.length 0 := by
        rw [res_eq, dagWireDepths_append_singleton, dagWireDepths_append_singleton,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), h1len, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_right (by omega), h2len, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some, Option.getD_some, hdp_at]
      refine ⟨hwf2, hnc2, fun w hw => ?_, fun j hj => ?_, fun x j hj => ?_⟩
      · simp only [List.length_append, List.length_map, List.length_singleton] at hw
        by_cases hwlt : w < gs.length + pre.length
        · rw [res_eq, dagWireDepths_append_singleton, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hdp1 w (by simp; exact hwlt)
        · have hwe : w = gs.length + pre.length := by omega
          subst hwe; rw [hdp_end]; exact le_trans (hedp pre.length (by simp)) (Nat.le_max_right _ _)
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < pre.length
        · rw [res_eq, dagWireDepths_append_singleton, dagWireDepths_append_singleton,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
          exact hdpeq j hjlt
        · have hje : j = pre.length := by omega
          subst hje; exact hdp_end
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < pre.length
        · rw [res_eq, evalWire_append_left _ [shiftCG gs.length g] x (by simp; omega),
            evalWire_append_left pre [g] x hjlt, heveq x j hjlt]
        · have hje : j = pre.length := by omega
          subst hje
          have hlen1 : (gs ++ pre.map (shiftCG gs.length)).length = gs.length + pre.length := by simp
          rw [res_eq, ← hlen1, evalWire_append_singleton, evalWire_append_singleton]
          cases g with
          | const _ | input _ => rfl
          | notGate w =>
              have hwe := heveq x w hg_lt; dsimp only [evalWire] at hwe
              simp only [shiftCG, evalGate, hwe]
          | andList ins =>
              simp only [shiftCG, evalGate, List.all_map]; apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, Function.comp_def]
              refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
              · have hwe := heveq x w (hg_lt w hw); dsimp only [evalWire] at hwe
                rw [← hwe]; exact h w hw
              · have hwe := heveq x w (hg_lt w hw); dsimp only [evalWire] at hwe
                rw [hwe]; exact h w hw
          | orList ins =>
              simp only [shiftCG, evalGate, List.any_map]; apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true, Function.comp_def]
              refine ⟨fun ⟨w, hw, hwt⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hwt⟩ => ⟨w, hw, ?_⟩⟩
              · have hwe := heveq x w (hg_lt w hw); dsimp only [evalWire] at hwe
                rw [← hwe]; exact hwt
              · have hwe := heveq x w (hg_lt w hw); dsimp only [evalWire] at hwe
                rw [hwe]; exact hwt

/-- Compiles all query DAGs inside `t : QTree (AndOrNegDAG n)` sequentially into one shared gate
array, returning the extended gate list and the corresponding index-tree `QTree Nat`. -/
def compileQTreeDAGs {n : Nat} :
    List (CircuitGate n) → QTree (AndOrNegDAG n) → List (CircuitGate n) × QTree Nat
  | gs, .leaf b => (gs, .leaf b)
  | gs, .branch C lo hi =>
      let gs1 := gs ++ C.gates.map (shiftCG gs.length)
      let wC := gs.length + C.output
      let rLo := compileQTreeDAGs gs1 lo
      let rHi := compileQTreeDAGs rLo.1 hi
      (rHi.1, .branch wC rLo.2 rHi.2)

private theorem compileQTreeDAGs_spec {n : Nat} : ∀ (t : QTree (AndOrNegDAG n))
    (gs : List (CircuitGate n)) (D d S : Nat),
    GatesWellFormed gs → (∀ w < gs.length, (dagWireDepths gs).getD w 0 ≤ D) →
    t.AllQueries (fun C => C.WellFormed ∧ C.negGates = 0 ∧ dagDepth C.gates ≤ d ∧
      C.gates.length ≤ S) →
    let res := compileQTreeDAGs gs t
    (∃ suf, gs ++ suf = res.1) ∧ GatesWellFormed res.1 ∧ negCount res.1 = negCount gs ∧
    res.1.length ≤ gs.length + (t.leafCount - 1) * S ∧
    (∀ w < res.1.length, (dagWireDepths res.1).getD w 0 ≤ max D d) ∧
    res.2.height = t.height ∧ res.2.leafCount = t.leafCount ∧ res.2.leaves = t.leaves ∧
    res.2.AllQueries (fun w => w < res.1.length) ∧
    (∀ x : Assignment n, res.2.leafIdx (fun w y => evalWire res.1 y w) x =
      t.leafIdx AndOrNegDAG.eval x)
  | .leaf b, gs, D, d, S, hwf, hall, _ =>
      ⟨⟨[], by simp [compileQTreeDAGs]⟩, hwf, rfl, Nat.le_add_right _ _,
        fun w hw => le_trans (hall w hw) (Nat.le_max_left _ _), rfl, rfl, rfl, trivial, fun _ => rfl⟩
  | .branch C lo hi, gs, D, d, S, hwf, hall, ⟨⟨hCwf, hCneg, hCdp, hClen⟩, hloP, hhiP⟩ => by
      have hCd : ∀ w < C.gates.length, (dagWireDepths C.gates).getD w 0 ≤ d := fun w hw => by
        have hmem := mem_le_foldl_max (dagWireDepths C.gates) _ 0
          (List.getElem_mem (by rw [dagWireDepths_length]; exact hw))
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [dagWireDepths_length]; exact hw), Option.getD_some]
        exact le_trans hmem hCdp
      have hsh := appendShifted_spec gs C.gates D d hwf hall hCwf.1 hCd
      let gs1 := gs ++ C.gates.map (shiftCG gs.length)
      have hgs1_len : gs1.length = gs.length + C.gates.length := by simp [gs1]
      obtain ⟨⟨sufLo, hsufLo⟩, hlo_wf, hlo_nc, hlo_len, hlo_dp, hlo_h, hlo_lc, hlo_lv, hlo_q, hlo_idx⟩ :=
        compileQTreeDAGs_spec lo gs1 (max D d) d S hsh.1 hsh.2.2.1 hloP
      obtain ⟨⟨sufHi, hsufHi⟩, hhi_wf, hhi_nc, hhi_len, hhi_dp, hhi_h, hhi_lc, hhi_lv, hhi_q, hhi_idx⟩ :=
        compileQTreeDAGs_spec hi (compileQTreeDAGs gs1 lo).1 (max D d) d S hlo_wf
          (by simpa [Nat.max_assoc, Nat.max_self] using hlo_dp) hhiP
      dsimp only [compileQTreeDAGs]
      have hwC1 : gs.length + C.output < gs1.length := by rw [hgs1_len]; exact Nat.add_lt_add_left hCwf.2 _
      have hwC_res : gs.length + C.output < (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1.length := by
        rw [← hsufHi, ← hsufLo]; simp only [List.length_append]; omega
      have hsuf_tot : gs ++ (C.gates.map (shiftCG gs.length) ++ sufLo ++ sufHi) =
          (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1 := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact (congrArg (· ++ sufHi) (congrArg (· ++ sufLo) rfl |>.trans hsufLo)).trans hsufHi
      have hlen_tot : (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1.length ≤
          gs.length + (lo.leafCount + hi.leafCount - 1) * S := by
        have hlp1 := QTree.leafCount_pos lo; have hlp2 := QTree.leafCount_pos hi
        have hmul : (1 + (lo.leafCount - 1) + (hi.leafCount - 1)) * S =
            (lo.leafCount + hi.leafCount - 1) * S := by congr 1; omega
        rw [← hmul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [gs1] at hlo_h hhi_h hlo_lc hhi_lc hlo_lv hhi_lv
      refine ⟨⟨_, hsuf_tot⟩, hhi_wf, by rw [hhi_nc, hlo_nc, hsh.2.1]; exact Nat.add_eq_left.mpr hCneg, hlen_tot,
        by simpa [Nat.max_assoc, Nat.max_self] using hhi_dp, by simp [QTree.height, hlo_h, hhi_h],
        by simp [QTree.leafCount, hlo_lc, hhi_lc], by simp [QTree.leaves, hlo_lv, hhi_lv],
        ⟨hwC_res, QTree.AllQueries.mono (fun w hw => by rw [← hsufHi, List.length_append]; omega) hlo_q, hhi_q⟩,
        fun x => ?_⟩
      · have hev_wC : evalWire (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1 x
            (gs.length + C.output) = C.eval x := by
          rw [← hsufHi, ← hsufLo, List.append_assoc, evalWire_append_left gs1 (sufLo ++ sufHi) x hwC1]
          exact hsh.2.2.2.2 x C.output hCwf.2
        have hlo_congr := qtree_leafIdx_congr
          (fun w y => evalWire (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1 y w)
          (fun w y => evalWire (compileQTreeDAGs gs1 lo).1 y w)
          (fun w => w < (compileQTreeDAGs gs1 lo).1.length) (compileQTreeDAGs gs1 lo).2 hlo_q
          (fun w hw y => by rw [← hsufHi, evalWire_append_left _ sufHi y hw]) x
        dsimp only [gs1] at hev_wC hlo_congr hlo_idx hhi_idx hlo_lc
        change (if evalWire (compileQTreeDAGs (compileQTreeDAGs gs1 lo).1 hi).1 x (gs.length + C.output) = true
          then (compileQTreeDAGs gs1 lo).2.leafCount + _ else _) = _
        rw [hev_wC, hlo_congr, hlo_idx x, hhi_idx x, hlo_lc]; rfl

/-- Maps input indices of a `CircuitGate m₁` along `f : Fin m₁ → Fin m₂`. -/
def mapInputCG {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) : CircuitGate m₁ → CircuitGate m₂
  | .input idx => .input (f idx) | .const b => .const b | .notGate w => .notGate w
  | .andList ins => .andList ins | .orList ins => .orList ins

private theorem mapInputCG_spec {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (gs : List (CircuitGate m₁)) :
    (GatesWellFormed gs → GatesWellFormed (gs.map (mapInputCG f))) ∧
    negCount (gs.map (mapInputCG f)) = negCount gs ∧
    dagWireDepths (gs.map (mapInputCG f)) = dagWireDepths gs ∧
    (∀ x w, evalWire (gs.map (mapInputCG f)) x w = evalWire gs (fun i => x (f i)) w) := by
  have hrefs : ∀ (k : Nat) (g : CircuitGate m₁), (mapInputCG f g).RefsLt k ↔ g.RefsLt k :=
    fun _ g => by cases g <;> rfl
  have hdp_aux : ∀ (l : List (CircuitGate m₁)) (acc : List Nat),
      (l.map (mapInputCG f)).foldl (fun ds g => ds ++ [dagDepthAt ds g]) acc =
      l.foldl (fun ds g => ds ++ [dagDepthAt ds g]) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons g rs ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons]
        rw [show dagDepthAt acc (mapInputCG f g) = dagDepthAt acc g by cases g <;> rfl]; exact ih _
  have hev_aux : ∀ (x : Assignment m₂) (l : List (CircuitGate m₁)) (acc : List Bool),
      (l.map (mapInputCG f)).foldl (fun vals g => vals ++ [evalGate vals x g]) acc =
      l.foldl (fun vals g => vals ++ [evalGate vals (fun i => x (f i)) g]) acc := by
    intro x l; induction l with
    | nil => intro _; rfl
    | cons g rs ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons]
        rw [show evalGate acc x (mapInputCG f g) = evalGate acc (fun i => x (f i)) g by
          cases g <;> simp [mapInputCG, evalGate]]
        exact ih _
  refine ⟨fun hwf i hi => ?_, ?_, hdp_aux gs [], fun x w => ?_⟩
  · simp only [List.length_map] at hi; rw [List.getElem_map]; exact (hrefs i _).mpr (hwf i hi)
  · simp only [negCount, List.countP_map, Function.comp_def]
    congr 1; funext g; cases g <;> rfl
  · dsimp only [evalWire, evalWireList]; rw [hev_aux x gs []]

/-- Compiles `sipserEval topIsOr ws` into a `0`-negation
`AndOrNegDAG (HRST17SipserFunctionCore.leafCount ws)`. -/
def sipserToDAG : (topIsOr : Bool) → (ws : List Nat) →
    AndOrNegDAG (HRST17SipserFunctionCore.leafCount ws)
  | _, [] => ⟨[.input ⟨0, Nat.zero_lt_one⟩], 0⟩
  | topIsOr, w :: rest =>
      let child := sipserToDAG (!topIsOr) rest
      let cs : List (AndOrNegDAG (HRST17SipserFunctionCore.leafCount (w :: rest))) :=
        (List.finRange w).map fun b =>
          AndOrNegDAG.mk (child.gates.map (mapInputCG (HRST17SipserFunctionCore.joinIdx b))) child.output
      let res := cs.foldl (fun (acc : List (CircuitGate _) × List Nat) C =>
        (acc.1 ++ C.gates.map (shiftCG acc.1.length), acc.2 ++ [acc.1.length + C.output])) ([], [])
      ⟨res.1 ++ [if topIsOr then .orList res.2 else .andList res.2], res.1.length⟩

private theorem packDAGs_spec {n : Nat} (Cs : List (AndOrNegDAG n)) (D : Nat)
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.negGates = 0 ∧
      ∀ w < C.gates.length, (dagWireDepths C.gates).getD w 0 ≤ D) :
    let res := Cs.foldl (fun (acc : List (CircuitGate n) × List Nat) C =>
      (acc.1 ++ C.gates.map (shiftCG acc.1.length), acc.2 ++ [acc.1.length + C.output])) ([], [])
    GatesWellFormed res.1 ∧ negCount res.1 = 0 ∧ res.1.length = (Cs.map (·.gates.length)).sum ∧
    res.2.length = Cs.length ∧ (∀ v ∈ res.2, v < res.1.length) ∧
    (∀ w < res.1.length, (dagWireDepths res.1).getD w 0 ≤ D) ∧
    (∀ x (i : Nat) (hi : i < Cs.length) (hi2 : i < res.2.length),
      evalWire res.1 x (res.2[i]'hi2) = (Cs[i]'hi).eval x) := by
  induction Cs using List.reverseRecOn with
  | nil =>
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, rfl, (fun _ h => by cases h),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | append_singleton Cs C ih =>
      have hC := hCs C (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨hwf1, hnc1, hsz1, hlen1, hmem1, hdp1, hev1⟩ := ih fun B hB => hCs B (List.mem_append_left _ hB)
      set res1 := Cs.foldl (fun (acc : List (CircuitGate n) × List Nat) C =>
        (acc.1 ++ C.gates.map (shiftCG acc.1.length), acc.2 ++ [acc.1.length + C.output])) ([], [])
      have hsh := appendShifted_spec res1.1 C.gates D D hwf1 hdp1 hC.1.1 hC.2.2
      have hfold_eq : (Cs ++ [C]).foldl (fun (acc : List (CircuitGate n) × List Nat) C =>
          (acc.1 ++ C.gates.map (shiftCG acc.1.length), acc.2 ++ [acc.1.length + C.output])) ([], []) =
          (res1.1 ++ C.gates.map (shiftCG res1.1.length), res1.2 ++ [res1.1.length + C.output]) := by
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hfold_eq]
      have hnc0 : negCount C.gates = 0 := hC.2.1
      refine ⟨hsh.1, by rw [hsh.2.1, hnc1, hnc0], by simp [hsz1], by simp [hlen1], fun v hv => ?_, ?_,
        fun x i hi hi2 => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (hmem1 v hv) (by simp)
        · simp; exact hC.1.2
      · simpa [Nat.max_self] using hsh.2.2.1
      · by_cases hilt : i < Cs.length
        · have hi2' : i < res1.2.length := by omega
          rw [List.getElem_append_left hi2', List.getElem_append_left hilt,
            evalWire_append_left _ _ x (hmem1 _ (List.getElem_mem hi2'))]
          exact hev1 x i hilt hi2'
        · have hie : i = Cs.length := by simp at hi; omega
          subst hie
          rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl _)]
          simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]; exact hsh.2.2.2.2 x C.output hC.1.2

private theorem sipserToDAG_spec : ∀ (topIsOr : Bool) (ws : List Nat),
    (∀ w ∈ ws, 2 ≤ w) →
    let C := sipserToDAG topIsOr ws
    C.WellFormed ∧ C.negGates = 0 ∧ dagDepth C.gates ≤ ws.length ∧
    C.gates.length + 1 ≤ 2 * HRST17SipserFunctionCore.leafCount ws ∧
    ∀ x : Fin (HRST17SipserFunctionCore.leafCount ws) → Bool,
      C.eval x = HRST17SipserFunctionCore.sipserEval topIsOr ws x
  | _, [], _ => by
      refine ⟨⟨fun i hi => by simp only [sipserToDAG, List.length_singleton] at hi; interval_cases i; trivial,
        by simp [sipserToDAG]⟩, by simp [AndOrNegDAG.negGates, sipserToDAG, negCount, CircuitGate.isNot],
        by simp [sipserToDAG, dagDepth, dagWireDepths, dagDepthAt],
        by simp [sipserToDAG, HRST17SipserFunctionCore.leafCount],
        fun x => by simp [AndOrNegDAG.eval, sipserToDAG, evalWire, evalWireList, evalGate,
          HRST17SipserFunctionCore.sipserEval]⟩
  | topIsOr, w :: rest, hpos => by
      have hw2 : 2 ≤ w := hpos w List.mem_cons_self
      obtain ⟨hwf_c, hnc_c, hdp_c, hsz_c, hev_c⟩ :=
        sipserToDAG_spec (!topIsOr) rest fun r hr => hpos r (List.mem_cons_of_mem _ hr)
      dsimp only [sipserToDAG]
      set child := sipserToDAG (!topIsOr) rest
      let cs : List (AndOrNegDAG (HRST17SipserFunctionCore.leafCount (w :: rest))) :=
        (List.finRange w).map fun b =>
          AndOrNegDAG.mk (child.gates.map (mapInputCG (HRST17SipserFunctionCore.joinIdx b))) child.output
      have hcs : ∀ B ∈ cs, B.WellFormed ∧ B.negGates = 0 ∧
          ∀ u < B.gates.length, (dagWireDepths B.gates).getD u 0 ≤ rest.length := by
        intro B hB; rw [List.mem_map] at hB; obtain ⟨b, _, rfl⟩ := hB
        have hm := mapInputCG_spec (HRST17SipserFunctionCore.joinIdx b) child.gates
        refine ⟨⟨hm.1 hwf_c.1, by simp; exact hwf_c.2⟩,
          by change negCount (child.gates.map (mapInputCG (HRST17SipserFunctionCore.joinIdx b))) = 0
             rw [hm.2.1]; exact hnc_c, fun u hu => ?_⟩
        dsimp only at hu ⊢
        change (dagWireDepths (child.gates.map (mapInputCG (HRST17SipserFunctionCore.joinIdx b)))).getD u 0 ≤
          rest.length
        rw [hm.2.2.1]; simp only [List.length_map] at hu
        have hmem := mem_le_foldl_max (dagWireDepths child.gates) _ 0
          (List.getElem_mem (by rw [dagWireDepths_length]; exact hu))
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [dagWireDepths_length]; exact hu), Option.getD_some]
        exact le_trans hmem hdp_c
      obtain ⟨hwf_p, hnc_p, hsz_p, hlen_p, hmem_p, hdp_p, hev_p⟩ := packDAGs_spec cs rest.length hcs
      set res := cs.foldl (fun (acc : List (CircuitGate
          (HRST17SipserFunctionCore.leafCount (w :: rest))) × List Nat) C =>
        (acc.1 ++ C.gates.map (shiftCG acc.1.length), acc.2 ++ [acc.1.length + C.output])) ([], [])
      let topG : CircuitGate (HRST17SipserFunctionCore.leafCount (w :: rest)) :=
        if topIsOr then .orList res.2 else .andList res.2
      have htop_lt : topG.RefsLt res.1.length := by cases topIsOr <;> exact hmem_p
      have hwf_top : GatesWellFormed (res.1 ++ [topG]) := gatesWellFormed_append_singleton hwf_p htop_lt
      have hsum_sz : (cs.map (·.gates.length)).sum = w * child.gates.length := by
        have h1 : cs.map (·.gates.length) = List.replicate w child.gates.length := by
          simp [cs, List.map_map, Function.comp_def, List.map_const', List.length_finRange]
        rw [h1, List.sum_replicate, smul_eq_mul]
      have hsz_bnd : (res.1 ++ [topG]).length + 1 ≤ 2 * HRST17SipserFunctionCore.leafCount (w :: rest) := by
        rw [List.length_append, List.length_singleton, hsz_p, hsum_sz]
        change _ ≤ 2 * (w * HRST17SipserFunctionCore.leafCount rest); nlinarith [hw2, hsz_c]
      have hdp_top : dagDepth (res.1 ++ [topG]) ≤ rest.length + 1 := by
        rw [dagDepth, dagWireDepths_append_singleton]
        refine foldl_max_le_bound _ 0 (rest.length + 1) (Nat.zero_le _) fun u hu => ?_
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
          have hi' : i < res.1.length := by rw [dagWireDepths_length] at hi; exact hi
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using le_trans (hdp_p i hi') (Nat.le_succ _)
        · have hfl := foldl_max_getD_le_bound res.2 (dagWireDepths res.1) 0 rest.length
            (Nat.zero_le _) fun s hs => hdp_p s (hmem_p s hs)
          rw [Nat.add_comm rest.length 1]
          cases topIsOr <;> simp only [topG, dagDepthAt] <;>
            exact Nat.add_le_add_left (by simpa [List.getD_eq_getElem?_getD] using hfl) 1
      have hnc_top : negCount (res.1 ++ [topG]) = 0 := by
        rw [negCount_append_singleton, hnc_p]; cases topIsOr <;> rfl
      refine ⟨⟨hwf_top, by simp⟩, hnc_top, hdp_top, hsz_bnd, fun x => ?_⟩
      dsimp only [AndOrNegDAG.eval]; rw [evalWire_append_singleton]
      have hev_cs : ∀ i (hi : i < w) (hi2 : i < res.2.length),
          (evalWireList res.1 x).getD (res.2[i]'hi2) false =
            HRST17SipserFunctionCore.sipserEval (!topIsOr) rest
              (HRST17SipserFunctionCore.sliceBlock ⟨i, hi⟩ x) := fun i hi hi2 => by
        have hics : i < cs.length := by simp [cs]; exact hi
        have hevi := hev_p x i hics hi2
        dsimp only [evalWire] at hevi; rw [hevi]
        let fr := List.finRange w
        have hfin : fr[i]'(by simp [fr]; exact hi) = ⟨i, hi⟩ := Fin.ext (by simp [fr])
        have hci : cs[i]'hics = AndOrNegDAG.mk (child.gates.map (mapInputCG
            (HRST17SipserFunctionCore.joinIdx ⟨i, hi⟩))) child.output := by
          simp only [cs, List.getElem_map]; change AndOrNegDAG.mk (child.gates.map (mapInputCG
            (HRST17SipserFunctionCore.joinIdx (fr[i]'(by simp [fr]; exact hi))))) child.output = _
          rw [hfin]
        rw [hci]; dsimp only [AndOrNegDAG.eval]
        erw [(mapInputCG_spec (HRST17SipserFunctionCore.joinIdx ⟨i, hi⟩) child.gates).2.2.2]
        exact hev_c (HRST17SipserFunctionCore.sliceBlock ⟨i, hi⟩ x)
      cases topIsOr
      · simp only [Bool.false_eq_true, ↓reduceIte, evalGate, HRST17SipserFunctionCore.sipserEval]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun h b => ?_, fun h v hv => ?_⟩
        · have hb : (b : Nat) < res.2.length := by rw [hlen_p]; simp [cs]
          have hsub : (evalWireList res.1 x).getD (res.2[b.1]'hb) false =
              HRST17SipserFunctionCore.sipserEval true rest (HRST17SipserFunctionCore.sliceBlock b x) := by
            simpa using hev_cs b.1 b.isLt hb
          rw [← hsub]; exact h _ (List.getElem_mem hb)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          have hiw : i < w := by rw [hlen_p] at hi; simp [cs] at hi; exact hi
          have hsub : (evalWireList res.1 x).getD (res.2[i]'hi) false =
              HRST17SipserFunctionCore.sipserEval true rest
                (HRST17SipserFunctionCore.sliceBlock ⟨i, hiw⟩ x) := by
            simpa using hev_cs i hiw hi
          rw [hsub]; exact h ⟨i, hiw⟩
      · simp only [↓reduceIte, evalGate, HRST17SipserFunctionCore.sipserEval]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, decide_eq_true_eq]
        refine ⟨fun ⟨v, hv, hvt⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          have hiw : i < w := by rw [hlen_p] at hi; simp [cs] at hi; exact hi
          have hsub : (evalWireList res.1 x).getD (res.2[i]'hi) false =
              HRST17SipserFunctionCore.sipserEval false rest
                (HRST17SipserFunctionCore.sliceBlock ⟨i, hiw⟩ x) := by
            simpa using hev_cs i hiw hi
          exact ⟨⟨i, hiw⟩, by rw [← hsub]; exact hvt⟩
        · have hb' : (b : Nat) < res.2.length := by rw [hlen_p]; simp [cs]
          have hsub : (evalWireList res.1 x).getD (res.2[b.1]'hb') false =
              HRST17SipserFunctionCore.sipserEval false rest (HRST17SipserFunctionCore.sliceBlock b x) := by
            simpa using hev_cs b.1 b.isLt hb'
          exact ⟨res.2[b.1]'hb', List.getElem_mem hb', by rw [hsub]; exact hb⟩

private def sipserDAGForScale (r : Nat) :
    AndOrNegDAG (HRST17SipserFunctionCore.hrst17VarCount 5 (2 * sipserTDLScale r)
      (by decide) (by have := sipserTDLScale_ge r; omega)) :=
  sipserToDAG (HRST17SipserFunctionCore.hrst17TopIsOr 5)
    (HRST17SipserFunctionCore.hrst17FanIns 5 (2 * sipserTDLScale r)
      (by decide) (by have := sipserTDLScale_ge r; omega))

/-- `sipserSepLang` lies in `InDTMonAC0Syn` (via `sipserToDAG` of depth `≤ 5` and linear size). -/
theorem sipserSepLang_in_DTMonAC0Syn : InDTMonAC0Syn sipserSepLang := by
  classical
  let vc := fun r => HRST17SipserFunctionCore.hrst17VarCount 5 (2 * sipserTDLScale r)
    (by decide) (by have := sipserTDLScale_ge r; omega)
  let qFam : ∀ n : Nat, AndOrNegDAG n := fun n =>
    if h : ∃ r, vc r = n then
      ⟨(sipserDAGForScale (Classical.choose h)).gates.map (mapInputCG (Fin.cast (Classical.choose_spec h))),
        (sipserDAGForScale (Classical.choose h)).output⟩
    else ⟨[.const false], 0⟩
  let tFam : ∀ n : Nat, QTree (AndOrNegDAG n) := fun n => .branch (qFam n) (.leaf false) (.leaf true)
  refine ⟨5, 0, 1, 2, 1, tFam, fun n => by simp [tFam, QTree.height], fun n => ?_, fun n x => ?_⟩
  · simp only [tFam, QTree.AllQueries]; refine ⟨?_, ⟨True.intro, True.intro⟩⟩
    dsimp only [qFam]; split_ifs with h
    · have hsc := sipserToDAG_spec (HRST17SipserFunctionCore.hrst17TopIsOr 5)
        (HRST17SipserFunctionCore.hrst17FanIns 5 (2 * sipserTDLScale (Classical.choose h))
          (by decide) (by have := sipserTDLScale_ge (Classical.choose h); omega))
        (fun w hw => (HRST17SipserFunctionCore.hrst17FanIns_bounds _ _ _ _ w hw).1)
      have hm := mapInputCG_spec (Fin.cast (Classical.choose_spec h))
        (sipserDAGForScale (Classical.choose h)).gates
      dsimp only [AndOrNegDAG.negGates]
      refine ⟨⟨hm.1 hsc.1.1, by simp only [List.length_map]; exact hsc.1.2⟩,
        by rw [hm.2.1]; exact hsc.2.1,
        by dsimp only [dagDepth]; rw [hm.2.2.1]
           exact le_trans hsc.2.2.1 (le_of_eq (HRST17SipserFunctionCore.hrst17FanIns_length _ _ _ _)),
        by simp only [List.length_map, pow_one]
           have hsz := hsc.2.2.2.1
           change (sipserDAGForScale (Classical.choose h)).gates.length + 1 ≤
             2 * HRST17SipserFunctionCore.leafCount (HRST17SipserFunctionCore.hrst17FanIns 5
               (2 * sipserTDLScale (Classical.choose h)) (by decide)
               (by have := sipserTDLScale_ge (Classical.choose h); omega)) at hsz
           have hn_eq := Classical.choose_spec h
           change HRST17SipserFunctionCore.leafCount (HRST17SipserFunctionCore.hrst17FanIns 5
             (2 * sipserTDLScale (Classical.choose h)) (by decide)
             (by have := sipserTDLScale_ge (Classical.choose h); omega)) = n at hn_eq
           rw [hn_eq] at hsz; omega⟩
    · refine ⟨⟨fun i hi => by simp only [List.length_singleton] at hi; interval_cases i; trivial,
          by simp⟩, by simp [AndOrNegDAG.negGates, negCount, CircuitGate.isNot],
        by simp [dagDepth, dagWireDepths, dagDepthAt], by simp; omega⟩
  · have hq_eq : (qFam n).eval x = sipserSepLang (wordOfFun x) := by
      have hlen : (wordOfFun x).length = n := List.length_ofFn
      dsimp only [qFam, sipserSepLang, vc]; split_ifs with h h' h'
      · have heq_ex : Classical.choose h = Classical.choose h' :=
          sipserTDLScale_varCount_strictMono.injective
            ((Classical.choose_spec h).trans (hlen.symm.trans (Classical.choose_spec h').symm))
        dsimp only [AndOrNegDAG.eval]
        rw [(mapInputCG_spec (Fin.cast (Classical.choose_spec h))
          (sipserDAGForScale (Classical.choose h)).gates).2.2.2]
        have hsc := (sipserToDAG_spec (HRST17SipserFunctionCore.hrst17TopIsOr 5)
          (HRST17SipserFunctionCore.hrst17FanIns 5 (2 * sipserTDLScale (Classical.choose h))
            (by decide) (by have := sipserTDLScale_ge (Classical.choose h); omega))
          (fun w hw => (HRST17SipserFunctionCore.hrst17FanIns_bounds _ _ _ _ w hw).1)).2.2.2.2
        dsimp only [AndOrNegDAG.eval] at hsc; change evalWire _ _ _ = _
        rw [show evalWire (sipserDAGForScale (Classical.choose h)).gates
            (fun j => x (Fin.cast (Classical.choose_spec h) j))
            (sipserDAGForScale (Classical.choose h)).output = _ from hsc _]
        exact hrst17Sipser_heq (by decide) _ _ (by rw [heq_ex]) _ _ fun i h₁ _ =>
          (hrstWordOfFun_getD x i (Nat.lt_of_lt_of_eq h₁ (Classical.choose_spec h))).symm
      · exact absurd ⟨Classical.choose h, (Classical.choose_spec h).trans hlen.symm⟩ h'
      · exact absurd ⟨Classical.choose h', (Classical.choose_spec h').trans hlen⟩ h
      · simp [AndOrNegDAG.eval, evalWire, evalWireList, evalGate]
    simp only [tFam, QTree.eval, hq_eq]; cases sipserSepLang (wordOfFun x) <;> rfl

/-- **`Theorem 1.3` (`AJS23 §8`):** Every language in uniform `DT_{O(log n)}(mon-AC⁰)`
(`InDTMonAC0Syn`) is computed for every `ε = p / q > 0` (`0 < q`, `0 < p`) by a constant-depth,
polynomial-size `AndOrNegDAG` family using at most `O(n^{p/q})` negation gates
(`C.negGates ^ q ≤ K * (n + 2) ^ p`). -/
theorem ajs23_thm1_3 (L : Word → Bool) (q p : Nat) (hq : 0 < q) (hp : 0 < p)
    (hL : InDTMonAC0Syn L) :
    ∃ d K c : Nat, ∀ n : Nat, ∃ C : AndOrNegDAG n,
      C.WellFormed ∧ (∀ w < C.gates.length, (dagWireDepths C.gates).getD w 0 ≤ d) ∧
      C.gates.length ≤ K * (n + 2) ^ c ∧ C.negGates ^ q ≤ K * (n + 2) ^ p ∧
      ∀ x : Assignment n, C.eval x = L (wordOfFun x) := by
  obtain ⟨d₀, H, K₀, R, c₀, fam, hH, hQ, hEv⟩ := hL
  let CM := 2 ^ (H + K₀ + 1)
  let r := Nat.clog 2 CM + 2 * q * H + 1
  let B₀ := 2 ^ (H + K₀)
  let K_sz := B₀ * R + 2 * B₀ + 2 * B₀ ^ 2 + (8 * r + 1) * (2 * B₀) + 3
  let K_ng := (6 * r + 3) ^ q * 2 ^ p
  refine ⟨d₀ + 5 * r + 5, max K_sz K_ng, 2 * H + c₀, fun n => ?_⟩
  let t := fam n
  let h := t.height
  let M := t.leafCount
  have hm_pos : 0 < M := QTree.leafCount_pos t
  have hclog : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := pow_clog_two_le_two_mul (n + 2) (by omega)
  have h2h : 2 ^ h ≤ B₀ * (n + 2) ^ H := by
    have h1 : 2 ^ h ≤ 2 ^ (H * Nat.clog 2 (n + 2) + K₀) := Nat.pow_le_pow_right (by decide) (hH n)
    have h2 : 2 ^ (H * Nat.clog 2 (n + 2) + K₀) = (2 ^ Nat.clog 2 (n + 2)) ^ H * 2 ^ K₀ := by
      rw [Nat.pow_add, Nat.mul_comm H _, Nat.pow_mul]
    have h3 : (2 ^ Nat.clog 2 (n + 2)) ^ H ≤ (2 * (n + 2)) ^ H := Nat.pow_le_pow_left hclog H
    rw [h2] at h1
    have h4 : (2 * (n + 2)) ^ H * 2 ^ K₀ = B₀ * (n + 2) ^ H := by
      dsimp only [B₀]; rw [Nat.mul_pow, Nat.pow_add]; ring
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ h3) (le_of_eq h4))
  have hM_le : M ≤ B₀ * (n + 2) ^ H := le_trans (qtree_leafCount_le_pow_height t) h2h
  have hh1_le : h + 1 ≤ B₀ * (n + 2) ^ H := le_trans (nat_add_one_le_pow_two h) h2h
  obtain ⟨⟨_, _⟩, h0_wf, h0_nc, h0_len, h0_dp, h0_h, h0_lc, h0_lv, h0_q, h0_idx⟩ :=
    compileQTreeDAGs_spec t [] d₀ d₀ (R * (n + 2) ^ c₀) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _)) (hQ n)
  set c0 := compileQTreeDAGs [] t
  have h0_dp' : ∀ w < c0.1.length, (dagWireDepths c0.1).getD w 0 ≤ d₀ := by
    simpa [Nat.max_self] using h0_dp
  have hL_f := appendLayer_spec c0.1 [.const false] d₀ d₀ h0_wf h0_dp'
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; trivial)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; simp [dagDepthAt])
  set gs1 := c0.1 ++ [.const false]
  let wFalse := c0.1.length
  have hwF_lt : wFalse < gs1.length := by simp [gs1, wFalse]
  have hgs1_dp : ∀ w < gs1.length, (dagWireDepths gs1).getD w 0 ≤ d₀ := by
    simpa [Nat.max_self] using hL_f.2.2.1
  let preClauses := (List.range M).map fun j => c0.2.qtreePrefixDNF (M - (j + 1))
  have hpre_ref : ∀ cls ∈ preClauses, ∀ ins ∈ cls, ∀ v ∈ ins,
      v < gs1.length ∧ (dagWireDepths gs1).getD v 0 ≤ d₀ := by
    intro cls hc ins hi v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hqpd := (QTree.qtreePrefixDNF_spec (fun w y => evalWire c0.1 y w) c0.2
      (fun w => w < c0.1.length) h0_q (M - (j + 1))).2.1 ins hi
    have hvlt : v < gs1.length := by have := hqpd.2 v hv; simp [gs1]; omega
    exact ⟨hvlt, hgs1_dp v hvlt⟩
  obtain ⟨⟨suf2, hsuf2⟩, h2_len2, h2_wf, h2_nc, h2_len1, h2_da, h2_mem, h2_ev⟩ :=
    foldlPushDNF_spec gs1 d₀ d₀ hL_f.1 hgs1_dp preClauses
      (fun c hc ins hi v hv => (hpre_ref c hc ins hi v hv).1)
      (fun c hc ins hi v hv => (hpre_ref c hc ins hi v hv).2)
  set gs2res := foldlPushDNF gs1 preClauses
  let ws := wFalse :: gs2res.2
  have hws_len : ws.length = M + 1 := by simp [ws, h2_len2, preClauses, M]
  have hgs1_eq : ∀ x w, w < c0.1.length → evalWire gs1 x w = evalWire c0.1 x w :=
    fun x w hw => hL_f.2.2.2.2.1 x w hw
  have hws_ev : ∀ x (i : Nat) (hi : i < M + 1),
      evalWire gs2res.1 x (ws[i]'(by rw [hws_len]; exact hi)) =
        decide (M - i ≤ t.leafIdx AndOrNegDAG.eval x) := fun x i hi => by
    cases i with
    | zero =>
        have hlt := QTree.leafIdx_lt AndOrNegDAG.eval t x
        rw [List.getElem_cons_zero]
        have hevf : evalWire gs2res.1 x wFalse = false := by
          rw [← hsuf2, evalWire_append_left gs1 suf2 x hwF_lt]
          exact hL_f.2.2.2.2.2 x 0 (by simp)
        rw [hevf]; simp [M, hlt]
    | succ j =>
        have hjM : j < M := by omega
        have hj_pre : j < preClauses.length := by simp [preClauses, hjM]
        rw [List.getElem_cons_succ, h2_ev x j hj_pre]
        have hcongr : preClauses[j]'hj_pre = c0.2.qtreePrefixDNF (M - (j + 1)) := by
          simp [preClauses]
        rw [hcongr]
        have hqspec := QTree.qtreePrefixDNF_spec (fun w y => evalWire c0.1 y w) c0.2
          (fun w => w < c0.1.length) h0_q (M - (j + 1))
        have hany := any_all_congr (c0.2.qtreePrefixDNF (M - (j + 1))) (fun w => w < c0.1.length)
          (fun v => evalWire gs1 x v) (fun v => evalWire c0.1 x v)
          (fun ins hi v hv => (hqspec.2.1 ins hi).2 v hv) (fun v hv => hgs1_eq x v hv)
        rw [hany, hqspec.2.2 x, h0_idx x]
  have hsort : SortedAscWires gs2res.1 ws := by
    refine ⟨fun v hv => ?_, fun x i₁ i₂ hi1 hi2 hle h1 => ?_⟩
    · simp only [ws, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rw [← hsuf2, List.length_append]; simp [gs1, wFalse]; omega
      · exact (h2_mem v hv').1
    · have hi1' : i₁ < M + 1 := by omega
      have hi2' : i₂ < M + 1 := by omega
      rw [hws_ev x i₁ hi1'] at h1; rw [hws_ev x i₂ hi2']
      simp only [decide_eq_true_eq] at h1 ⊢; omega
  let m₂ := Nat.clog 2 (n + 2)
  let b := 2 + 2 ^ ((p * m₂) / q)
  have hb2 : 2 ≤ b := Nat.le_add_right 2 _
  have hM1_pow : M + 1 ≤ b ^ r := by
    have h1 : M + 1 ≤ CM * 2 ^ (H * m₂) := by
      have hpw : n + 2 ≤ 2 ^ m₂ := Nat.le_pow_clog (by decide) (n + 2)
      have hpwH : (n + 2) ^ H ≤ 2 ^ (H * m₂) := by
        rw [Nat.mul_comm H m₂, Nat.pow_mul]; exact Nat.pow_le_pow_left hpw H
      have hM_pw : M ≤ 2 ^ (H + K₀) * 2 ^ (H * m₂) := le_trans hM_le (Nat.mul_le_mul_left _ hpwH)
      have hcm : 2 * 2 ^ (H + K₀) = CM := by dsimp [CM]; rw [Nat.pow_succ]; ring
      calc M + 1 ≤ 2 * M := by omega
        _ ≤ 2 * (2 ^ (H + K₀) * 2 ^ (H * m₂)) := Nat.mul_le_mul_left 2 hM_pw
        _ = CM * 2 ^ (H * m₂) := by rw [← Nat.mul_assoc, hcm]
    exact le_trans h1 (pow_r_ge_CM_mul CM H q p m₂ hq hp)
  have hinv := ajs23_appA2_sortedInv b hb2 r gs2res.1 ws (d₀ + 2) h2_wf
    (by rw [hws_len]; exact hM1_pow) hsort fun w hw => by simpa using h2_da w hw
  rcases hinv with ⟨⟨suf3, hsuf3⟩, h3_len2, h3_wf, h3_nc, h3_len1, h3_dp, h3_mem, h3_ev⟩
  set gs3 := sortedInvPow b r gs2res.1 ws
  let finalClauses := ((List.range M).filter fun k => c0.2.leaves.getD k false).map fun k =>
    [ws.getD (M - k) 0, gs3.2.getD (M - k - 1) 0]
  have hfin_ref : ∀ ins ∈ finalClauses, ∀ v ∈ ins,
      v < gs3.1.length ∧ (dagWireDepths gs3.1).getD v 0 ≤ d₀ + 5 * r + 3 := by
    intro ins hi v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    have hkM : k < M := List.mem_range.mp (List.mem_filter.mp hk).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · have hvlt : ws.getD (M - k) 0 < gs3.1.length := by
        rw [← hsuf3, List.length_append]
        have := hsort.1 _ (getD_mem_of_lt ws (M - k) 0 (by rw [hws_len]; omega)); omega
      exact ⟨hvlt, le_trans (h3_dp _ hvlt) (by omega)⟩
    · have hvlt := h3_mem _ (getD_mem_of_lt gs3.2 (M - k - 1) 0 (by rw [h3_len2, hws_len]; omega))
      exact ⟨hvlt, le_trans (h3_dp _ hvlt) (by omega)⟩
  obtain ⟨⟨suf4, hsuf4⟩, h4_wf, h4_nc, h4_len, h4_out_eq, h4_out, h4_dp, _, h4_ev⟩ :=
    pushDNF_full_spec gs3.1 (d₀ + 5 * r + 3) (d₀ + 5 * r + 3) h3_wf
      (fun w hw => le_trans (h3_dp w hw) (by omega)) finalClauses
      (fun ins hi v hv => (hfin_ref ins hi v hv).1)
      (fun ins hi v hv => (hfin_ref ins hi v hv).2)
  set gs4 := pushDNF gs3.1 finalClauses
  refine ⟨⟨gs4.1, gs4.2⟩, ⟨h4_wf, h4_out⟩, fun w hw => le_trans (h4_dp w hw) (by omega), ?_, ?_, fun x => ?_⟩
  · have h_pre_sum : (preClauses.map List.length).sum ≤ M * (h + 1) := by
      have hsum_fn : ∀ (ls : List (List (List Nat))) (B : Nat),
          (∀ cls ∈ ls, cls.length ≤ B) → (ls.map List.length).sum ≤ ls.length * B := by
        intro ls B hls; induction ls with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hls a List.mem_cons_self; have has := iha fun z hz => hls z (List.mem_cons_of_mem _ hz); omega
      calc (preClauses.map List.length).sum ≤ preClauses.length * (h + 1) :=
          hsum_fn preClauses (h + 1) (fun cls hc => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; dsimp only [h]; rw [← h0_h]
            exact (QTree.qtreePrefixDNF_spec (fun w y => evalWire c0.1 y w) c0.2
              (fun w => w < c0.1.length) h0_q _).1)
        _ = M * (h + 1) := by simp [preClauses, M]
    have hfin_le : finalClauses.length ≤ M := by
      simpa [finalClauses] using List.length_filter_le (fun k => c0.2.leaves.getD k false) (List.range M)
    let P := (n + 2) ^ (2 * H + c₀)
    have h_pow1 : 1 ≤ P := Nat.pow_pos (by omega)
    have h_powM : M ≤ B₀ * P := le_trans hM_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    have h_powMc : M * (R * (n + 2) ^ c₀) ≤ (B₀ * R) * P := by
      calc M * (R * (n + 2) ^ c₀) ≤ (B₀ * (n + 2) ^ H) * (R * (n + 2) ^ c₀) := Nat.mul_le_mul_right _ hM_le
        _ = (B₀ * R) * (n + 2) ^ (H + c₀) := by rw [Nat.pow_add]; ring
        _ ≤ (B₀ * R) * P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have h_powMh : M * (h + 1) ≤ B₀ ^ 2 * P := by
      calc M * (h + 1) ≤ (B₀ * (n + 2) ^ H) * (B₀ * (n + 2) ^ H) := Nat.mul_le_mul hM_le hh1_le
        _ = B₀ ^ 2 * (n + 2) ^ (2 * H) := by rw [show 2 * H = H + H by omega, Nat.pow_add]; ring
        _ ≤ B₀ ^ 2 * P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have h_gs0 : c0.1.length ≤ M * (R * (n + 2) ^ c₀) :=
      le_trans (by simpa using h0_len) (Nat.mul_le_mul_right _ (Nat.sub_le M 1))
    have h1P : 1 ≤ B₀ * P := Nat.mul_pos (Nat.pow_pos (by decide)) h_pow1
    have h8r : (8 * r + 1) * ws.length ≤ ((8 * r + 1) * (2 * B₀)) * P := by
      have hM1 : M + 1 ≤ (2 * B₀) * P := by
        rw [show (2 * B₀) * P = B₀ * P + B₀ * P by ring]; exact Nat.add_le_add h_powM h1P
      rw [hws_len, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hM1
    have h_s1 : gs4.1.length ≤ gs3.1.length + M + 1 := by
      rw [h4_len]; exact Nat.add_le_add_right (Nat.add_le_add_left hfin_le _) 1
    have h_s3 : gs2res.1.length ≤ gs1.length + M + M * (h + 1) := by
      have := h2_len1; rw [show preClauses.length = M by simp [preClauses]] at this
      exact le_trans (le_of_eq this) (Nat.add_le_add_left h_pre_sum _)
    have h_s4 : gs1.length ≤ M * (R * (n + 2) ^ c₀) + 1 := by
      rw [show gs1.length = c0.1.length + 1 by simp [gs1]]; exact Nat.add_le_add_right h_gs0 1
    have hs14 : (gs4.1).length ≤
        (M * (R * (n + 2) ^ c₀) + 1) + M + M * (h + 1) + (8 * r + 1) * ws.length + M + 1 :=
      calc (gs4.1).length ≤ gs3.1.length + M + 1 := h_s1
        _ ≤ gs2res.1.length + (8 * r + 1) * ws.length + M + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right h3_len1 M) 1
        _ ≤ gs1.length + M + M * (h + 1) + (8 * r + 1) * ws.length + M + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h_s3 _) M) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right h_s4 M) (M * (h + 1))) _) (M + 1)
    have h6 : (M * (R * (n + 2) ^ c₀) + 1) + M + M * (h + 1) ≤ (B₀ * R) * P + P + B₀ * P + B₀ ^ 2 * P :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_powMc h_pow1) h_powM) h_powMh
    have hcomb : (gs4.1).length ≤ (B₀ * R + 1 + B₀ + B₀ ^ 2 + (8 * r + 1) * (2 * B₀) + B₀ + 1) * P :=
      calc (gs4.1).length ≤ _ := hs14
        _ ≤ (B₀ * R) * P + P + B₀ * P + B₀ ^ 2 * P + ((8 * r + 1) * (2 * B₀)) * P + B₀ * P + P :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h6 h8r) h_powM) h_pow1
        _ = _ := by ring
    exact le_trans (le_trans hcomb (Nat.mul_le_mul_right P (coef_sum_le B₀ R r (Nat.pow_pos (by decide)))))
      (Nat.mul_le_mul_right _ (le_max_left K_sz K_ng))
  · have hb2 : 2 ≤ b := Nat.le_add_right 2 _
    have hb1 : 1 ≤ b := by omega
    have hng1 : (AndOrNegDAG.mk gs4.1 gs4.2).negGates ≤ (2 * r + 1) * b := by
      dsimp only [AndOrNegDAG.negGates]; rw [h4_nc]
      have h2nc : negCount gs2res.1 = 0 := by
        rw [h2_nc, hL_f.2.1, h0_nc]; simp [negCount, CircuitGate.isNot]
      rw [h2nc, Nat.zero_add] at h3_nc
      exact le_trans h3_nc (inv_neg_mul_le r b hb1)
    have hb_le : b ≤ 3 * 2 ^ ((p * m₂) / q) := by
      have hp1 : 1 ≤ 2 ^ ((p * m₂) / q) := Nat.pow_pos (by decide)
      dsimp only [b]; omega
    have hng2 : (AndOrNegDAG.mk gs4.1 gs4.2).negGates ≤ (6 * r + 3) * 2 ^ ((p * m₂) / q) :=
      le_trans hng1 (le_trans (Nat.mul_le_mul_left _ hb_le) (by ring_nf; exact le_refl _))
    have hq_pow : (AndOrNegDAG.mk gs4.1 gs4.2).negGates ^ q ≤
        (6 * r + 3) ^ q * (2 ^ ((p * m₂) / q)) ^ q := by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left hng2 q
    have hdiv_le : q * ((p * m₂) / q) ≤ p * m₂ := Nat.mul_div_le (p * m₂) q
    have hpow_le : (2 ^ ((p * m₂) / q)) ^ q ≤ (2 * (n + 2)) ^ p := by
      rw [← Nat.pow_mul, Nat.mul_comm ((p * m₂) / q) q]
      calc 2 ^ (q * ((p * m₂) / q)) ≤ 2 ^ (p * m₂) := Nat.pow_le_pow_right (by decide) hdiv_le
        _ = (2 ^ m₂) ^ p := by rw [← Nat.pow_mul, Nat.mul_comm p m₂]
        _ ≤ (2 * (n + 2)) ^ p := Nat.pow_le_pow_left hclog p
    have h_max : K_ng ≤ max K_sz K_ng := le_max_right _ _
    calc (AndOrNegDAG.mk gs4.1 gs4.2).negGates ^ q ≤ (6 * r + 3) ^ q * ((2 * (n + 2)) ^ p) :=
          le_trans hq_pow (Nat.mul_le_mul_left _ hpow_le)
      _ = K_ng * (n + 2) ^ p := by dsimp [K_ng]; rw [Nat.mul_pow]; ring
      _ ≤ max K_sz K_ng * (n + 2) ^ p := Nat.mul_le_mul_right _ h_max
  · dsimp only [AndOrNegDAG.eval]; rw [h4_ev x, ← hEv n x]
    have hidx_lt : t.leafIdx AndOrNegDAG.eval x < M := QTree.leafIdx_lt AndOrNegDAG.eval t x
    have hws_at : ∀ k (hk : k < M),
        evalWire gs3.1 x (ws.getD (M - k) 0) = decide (k ≤ t.leafIdx AndOrNegDAG.eval x) := fun k hk => by
      have hlt : M - k < ws.length := by rw [hws_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        ← hsuf3, evalWire_append_left _ suf3 x (hsort.1 _ (List.getElem_mem hlt)),
        hws_ev x (M - k) (by omega), show M - (M - k) = k by omega]
    have hinv_at : ∀ k (hk : k < M),
        evalWire gs3.1 x (gs3.2.getD (M - k - 1) 0) = !(decide (k + 1 ≤ t.leafIdx AndOrNegDAG.eval x)) :=
      fun k hk => by
        have hlt : M - k - 1 < ws.length := by rw [hws_len]; omega
        have hlt2 : M - k - 1 < gs3.2.length := by rw [h3_len2]; exact hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
          h3_ev x (M - k - 1) hlt, hws_ev x (M - k - 1) (by omega), show M - (M - k - 1) = k + 1 by omega]
    have hlv_eq : c0.2.leaves.getD (t.leafIdx AndOrNegDAG.eval x) false = t.eval AndOrNegDAG.eval x := by
      rw [h0_lv, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [QTree.leaves_length]; exact hidx_lt), Option.getD_some]
      exact QTree.leaves_getElem_leafIdx AndOrNegDAG.eval t x
    apply Bool.eq_iff_iff.mpr
    simp only [finalClauses, List.any_map, List.any_eq_true, List.mem_filter, List.mem_range,
      Function.comp_def, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    constructor
    · rintro ⟨k, ⟨hkM, hkT⟩, hw1, hw2⟩
      rw [hws_at k hkM] at hw1; rw [hinv_at k hkM] at hw2
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hw1 hw2
      have hkeq : k = t.leafIdx AndOrNegDAG.eval x := by omega
      subst hkeq; rw [← hlv_eq]; exact hkT
    · intro htev
      refine ⟨t.leafIdx AndOrNegDAG.eval x, ⟨hidx_lt, by rw [hlv_eq]; exact htev⟩, ?_, ?_⟩
      · rw [hws_at _ hidx_lt]; simp
      · rw [hinv_at _ hidx_lt]; simp

end UniformCircuitsAndNegations

/-! ### Part 4.3: Completeness of `altPairsWord` for `DT_{O(log n)}(mon-AC⁰)` (`Theorem 8.3`) -/

section AltPairsCompleteness

private theorem list_any_eq {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem sum_le_mul_of_mem {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a List.mem_cons_self; have has := ih fun b hb => h b (List.mem_cons_of_mem _ hb); omega

private theorem clog_two_mul_pow_le {x c e n : Nat} (h : x ≤ 2 ^ c * (n + 2) ^ e) :
    Nat.clog 2 x ≤ c + e * Nat.clog 2 (n + 2) := by
  have h1 := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (n + 2)) e
  have h2 : x ≤ 2 ^ (c + e * Nat.clog 2 (n + 2)) := by
    rw [Nat.pow_add, Nat.mul_comm e _, Nat.pow_mul]; exact le_trans h (Nat.mul_le_mul_left _ h1)
  exact (Nat.clog_le_iff_le_pow (b := 2) (by decide : 1 < 2)).mpr h2

private def qtreeMap {α β : Type} (f : α → β) : QTree α → QTree β
  | .leaf b => .leaf b
  | .branch q l r => .branch (f q) (qtreeMap f l) (qtreeMap f r)

private theorem qtreeMap_spec {α β : Type} {n : Nat} (f : α → β)
    (evalB : β → Assignment n → Bool) (t : QTree α) (P : β → Prop) :
    (qtreeMap f t).height = t.height ∧ ((qtreeMap f t).AllQueries P ↔ t.AllQueries (P ∘ f)) ∧
    ∀ x, (qtreeMap f t).eval evalB x = t.eval (fun a y => evalB (f a) y) x := by
  refine ⟨?_, ?_, ?_⟩
  · induction t with | leaf _ => rfl | branch _ l r ihl ihr => simp [qtreeMap, QTree.height, ihl, ihr]
  · induction t with
    | leaf _ => simp [qtreeMap, QTree.AllQueries]
    | branch q l r ihl ihr => simp [qtreeMap, QTree.AllQueries, ihl, ihr]
  · intro x; induction t with
    | leaf _ => rfl
    | branch q l r ihl ihr => dsimp only [qtreeMap, QTree.eval]; rw [ihl, ihr]

/-- Positive monotone DNF circuit over conjunctions of `AC0Circ n` subcircuits. -/
private def dnfCirc {n : Nat} (dnfs : List (List (AC0Circ n))) : AC0Circ n :=
  orMany (dnfs.map andMany)

private theorem dnfCirc_spec {n d W S : Nat} (dnfs : List (List (AC0Circ n)))
    (hWF : ∀ cl ∈ dnfs, ∀ C ∈ cl, C.WellFormed)
    (hD : ∀ cl ∈ dnfs, ∀ C ∈ cl, C.depth ≤ d)
    (hM : ∀ cl ∈ dnfs, ∀ C ∈ cl, IsMonotoneFn C.eval)
    (hlen : ∀ cl ∈ dnfs, cl.length ≤ W) (hS : ∀ cl ∈ dnfs, ∀ C ∈ cl, C.size ≤ S) :
    (dnfCirc dnfs).WellFormed ∧ IsMonotoneFn (dnfCirc dnfs).eval ∧
    (dnfCirc dnfs).depth ≤ d + 2 ∧ (dnfCirc dnfs).size ≤ 1 + dnfs.length * (1 + W * S) ∧
    ∀ x, (dnfCirc dnfs).eval x = dnfs.any (fun cl => cl.all fun C => C.eval x) := by
  have hcWF : ∀ D ∈ dnfs.map andMany, D.WellFormed := fun D hD' => by
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hD'; exact andMany_wellFormed (hWF cl hcl)
  have hev : ∀ x, (dnfCirc dnfs).eval x = dnfs.any (fun cl => cl.all fun C => C.eval x) := fun x => by
    rw [dnfCirc, orMany_eval hcWF, List.any_map]
    exact list_any_eq dnfs _ _ fun cl hcl => andMany_eval (hWF cl hcl) x
  refine ⟨orMany_wellFormed hcWF, fun x y hxy hx => ?_, orMany_depth_le hcWF (d + 1) fun D hD' => ?_, ?_, hev⟩
  · rw [hev x] at hx; rw [hev y]; rw [List.any_eq_true] at hx ⊢
    obtain ⟨cl, hcl, hall⟩ := hx
    exact ⟨cl, hcl, List.all_eq_true.mpr fun C hC => hM cl hcl C hC x y hxy (List.all_eq_true.mp hall C hC)⟩
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hD'
    exact andMany_depth_le (hWF cl hcl) d (hD cl hcl)
  · rw [dnfCirc, orMany_size hcWF]
    have hsm : ((dnfs.map andMany).map AC0Circ.size).sum ≤ dnfs.length * (1 + W * S) := by
      rw [List.map_map]; dsimp only [Function.comp_def]; exact sum_le_mul_of_mem dnfs
        (fun cl => (andMany cl).size) (1 + W * S) fun cl hcl => by
        rw [andMany_size (hWF cl hcl)]
        have := sum_le_mul_of_mem cl AC0Circ.size S (hS cl hcl)
        have := Nat.mul_le_mul_right S (hlen cl hcl); omega
    omega

private def packAC0 {n : Nat} : List (AC0Circ n) → List (AC0Gate n) × List (WireRef n)
  | [] => ([], [])
  | y :: ys =>
      let r := packAC0 ys
      (y.gates ++ r.1.map (AC0Gate.shift y.gates.length),
       y.output :: r.2.map (WireRef.shift y.gates.length))

private theorem packAC0_len {n : Nat} : ∀ (ys : List (AC0Circ n)), (packAC0 ys).2.length = ys.length
  | [] => rfl
  | _ :: ys => by simp [packAC0, packAC0_len ys]

private theorem packAC0_spec {n dy Sy : Nat} :
    ∀ (ys : List (AC0Circ n)), (∀ y ∈ ys, y.WellFormed ∧ y.depth ≤ dy ∧ y.size ≤ Sy) →
      let res := packAC0 ys
      (∀ i : Fin res.1.length, res.1[i.val].valid i.val = true) ∧
      (∀ u ∈ gateDepths res.1, u ≤ dy) ∧
      (∀ r ∈ res.2, r.valid res.1.length = true ∧ r.depthOf (gateDepths res.1) ≤ dy) ∧
      res.1.length ≤ ys.length * Sy ∧ res.2.length = ys.length ∧
      ∀ (x : Assignment n) (j : Nat) (hj : j < ys.length),
        (res.2.getD j (.const false)).eval x (evalGates x res.1 []) = (ys[j]'hj).eval x := by
  intro ys hY; induction ys with
  | nil =>
      refine ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), ?_, ?_, ?_, rfl,
        fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · simp [packAC0]
  | cons y ys ih =>
      have hy := hY y List.mem_cons_self
      replace ih := ih fun z hz => hY z (List.mem_cons_of_mem _ hz)
      dsimp only [packAC0]
      let r := packAC0 ys
      let gs := y.gates ++ r.1.map (AC0Gate.shift y.gates.length)
      have hlen_yd : (gateDepths y.gates).length = y.gates.length := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have hlen_rd : (gateDepths r.1).length = r.1.length := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have hds_eq : gateDepths gs = gateDepths y.gates ++ gateDepths r.1 := by
        dsimp only [gs, gateDepths]; rw [gateDepthsFrom_append, ← hlen_yd]
        exact gateDepthsFrom_shift_append r.1 ih.1 (gateDepths y.gates)
      refine ⟨fun ⟨i, hi⟩ => ?_, fun u hu => ?_, fun w hw => ?_, ?_, ?_, fun x j hj => ?_⟩
      · simp only [List.length_append, List.length_map] at hi
        by_cases hlt : i < y.gates.length
        · rw [List.getElem_append_left hlt]; exact hy.1.2 ⟨i, hlt⟩
        · have hle_y : y.gates.length ≤ i := Nat.le_of_not_lt hlt
          have hlt_r : i - y.gates.length < r.1.length := by dsimp only [r]; omega
          rw [List.getElem_append_right hle_y, List.getElem_map]
          have h_sh := (AC0Gate.valid_shift y.gates.length (i - y.gates.length) _).trans
            (ih.1 ⟨i - y.gates.length, hlt_r⟩)
          rwa [show i - y.gates.length + y.gates.length = i by omega] at h_sh
      · rw [hds_eq, List.mem_append] at hu
        rcases hu with hu1 | hu2
        · exact le_trans (mem_le_foldl_max hu1) hy.2.1
        · exact ih.2.1 u hu2
      · rcases List.mem_cons.mp hw with rfl | hw'
        · refine ⟨?_, ?_⟩
          · have hg := hy.1.1
            cases hq : y.output with
            | const _ | input _ _ => rfl
            | gate g _ =>
                rw [hq] at hg; simp only [WireRef.valid, decide_eq_true_eq,
                  List.length_append, List.length_map] at hg ⊢; omega
          · dsimp only [gateDepths]; rw [gateDepthsFrom_append]
            rw [show gateDepthsFrom y.gates [] = gateDepths y.gates from rfl]
            rw [WireRef.depthOf_stable _ (gateDepths y.gates) (by rw [hlen_yd]; exact hy.1.1)]
            exact le_trans (WireRef.depthOf_le_depth y y.output) hy.2.1
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
          have hus := ih.2.2.1 u hu
          refine ⟨?_, ?_⟩
          · rw [List.length_append, List.length_map, Nat.add_comm]
            exact (WireRef.valid_shift y.gates.length r.1.length u).trans hus.1
          · rw [hds_eq, ← hlen_yd, WireRef.depthOf_shift_append (gateDepths y.gates) (gateDepths r.1)
              (by rw [hlen_rd]; exact hus.1)]
            exact hus.2
      · rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add ih.2.2.2.1 hy.2.2
      · simp [List.length_cons, List.length_map, ih.2.2.2.2.1]
      · have hlen_ye : (evalGates x y.gates []).length = y.gates.length := by
          rw [evalGates_length, List.length_nil, Nat.zero_add]
        cases j with
        | zero =>
            rw [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              List.getElem_cons_zero, evalGates_append,
              WireRef.eval_stable _ _ _ (by rw [hlen_ye]; exact hy.1.1)]; rfl
        | succ j' =>
            have hj' : j' < ys.length := by simp at hj; omega
            have hrm : j' < r.2.length := by rw [ih.2.2.2.2.1]; exact hj'
            have hsh := evalGates_shift_append x r.1 ih.1 (evalGates x y.gates [])
            rw [hlen_ye] at hsh
            have hu := (ih.2.2.1 _ (List.getElem_mem hrm)).1
            have hev_s := WireRef.eval_shift_append x (evalGates x y.gates []) (evalGates x r.1 [])
              (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact hu)
            rw [hlen_ye] at hev_s
            have hih_s := ih.2.2.2.2.2 x j' hj'
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrm, Option.getD_some] at hih_s
            rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hrm, Option.map_some, Option.getD_some,
              List.getElem_cons_succ, evalGates_append, hsh, hev_s]
            exact hih_s

private theorem le_foldl_max_wire {n : Nat} (ds : List Nat) (ins : List (WireRef n)) (init : Nat) :
    init ≤ ins.foldl (fun acc r => max acc (r.depthOf ds)) init := by
  induction ins generalizing init with
  | nil => exact le_refl init
  | cons r rs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left _ _) (ih (max init (r.depthOf ds)))

private theorem foldl_max_wire_le {n : Nat} (ds : List Nat) (ins : List (WireRef n)) (init : Nat)
    {w : WireRef n} (hw : w ∈ ins) :
    w.depthOf ds ≤ ins.foldl (fun acc r => max acc (r.depthOf ds)) init := by
  induction ins generalizing init with
  | nil => cases hw
  | cons r rs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hrs
      · exact le_trans (Nat.le_max_right init (w.depthOf ds))
          (le_foldl_max_wire ds rs (max init (w.depthOf ds)))
      · exact ih _ hrs

private def substWire {m n : Nat} (off : Nat) (refs : List (WireRef n)) : WireRef m → WireRef n
  | .const b => .const b
  | .input idx pos => let r := refs.getD idx.1 (.const false); if pos then r else r.neg
  | .gate idx pos => .gate (off + idx) pos

private def substGate {m n : Nat} (off : Nat) (refs : List (WireRef n)) : AC0Gate m → AC0Gate n
  | .andGate ins => .andGate (ins.map (substWire off refs))
  | .orGate ins => .orGate (ins.map (substWire off refs))

private theorem substWire_valid {m n : Nat} (off : Nat) (refs : List (WireRef n))
    (hr : ∀ r ∈ refs, r.valid off = true) (w : WireRef m) {b : Nat} (hw : w.valid b = true) :
    (substWire off refs w).valid (off + b) = true := by
  cases w with
  | const _ => rfl
  | gate idx _ => simp only [substWire, WireRef.valid, decide_eq_true_eq] at hw ⊢; omega
  | input idx pos =>
      have hrv : (refs.getD idx.1 (.const false)).valid off = true := by
        by_cases hi : idx.1 < refs.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hr _ (List.getElem_mem hi)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; rfl
      have hneg : ∀ r : WireRef n, r.valid off = true → r.neg.valid off = true := fun r h => by
        cases r with | const _ | input _ _ => rfl | gate g _ => exact h
      have hwk : ∀ r : WireRef n, r.valid off = true → r.valid (off + b) = true := fun r h => by
        cases r with | const _ | input _ _ => rfl | gate g _ =>
          simp only [WireRef.valid, decide_eq_true_eq] at h ⊢; omega
      cases pos <;> [exact hwk _ (hneg _ hrv); exact hwk _ hrv]

private theorem substWire_eval_ctx {m n : Nat} (off : Nat) (refs : List (WireRef n))
    (hr : ∀ r ∈ refs, r.valid off = true) (prev : List Bool) (hp : prev.length = off) (acc : List Bool)
    (ys : List (AC0Circ n)) (hlen : refs.length = ys.length) (x : Assignment n)
    (hy : ∀ (j : Nat) (hj : j < ys.length),
      (refs.getD j (.const false)).eval x prev = (ys[j]'hj).eval x)
    (w : WireRef m) :
    (substWire off refs w).eval x (prev ++ acc) =
      w.eval (fun i => (ys.getD i.1 (constCirc n false)).eval x) acc := by
  have hr_stable : ∀ r : WireRef n, r.valid off = true → r.eval x (prev ++ acc) = r.eval x prev := by
    intro r hrv; cases r with
    | const _ | input _ _ => rfl
    | gate g _ =>
        simp only [WireRef.valid, decide_eq_true_eq] at hrv
        simp only [WireRef.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left (hp ▸ hrv)]
  cases w with
  | const _ => rfl
  | gate k pos =>
      simp only [substWire, WireRef.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hp]; omega), hp, Nat.add_sub_cancel_left]
  | input idx pos =>
      dsimp only [substWire]
      have hbase : (refs.getD idx.1 (.const false)).eval x (prev ++ acc) =
          (ys.getD idx.1 (constCirc n false)).eval x := by
        by_cases hi : idx.1 < ys.length
        · have hir : idx.1 < refs.length := by omega
          have hrv : (refs.getD idx.1 (.const false)).valid off = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir, Option.getD_some]
            exact hr _ (List.getElem_mem hir)
          rw [hr_stable _ hrv, hy idx.1 hi,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl
      have hneg_ev : ∀ (r : WireRef n) (v : List Bool), r.neg.eval x v = !(r.eval x v)
        | .const b, _ => by cases b <;> rfl
        | .input _ b, _ | .gate _ b, _ => by cases b <;> simp [WireRef.neg, WireRef.eval]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hneg_ev, hbase]; rfl
      · simp only [↓reduceIte]; exact hbase

private theorem list_all_eq {α : Type} : ∀ (l : List α) (f g : α → Bool),
    (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _, _, _ => rfl
  | a :: as, f, g, h => by
      simp only [List.all_cons, h a List.mem_cons_self,
        list_all_eq as f g fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem substGates_spec {m n dy : Nat} (p : List (AC0Gate n) × List (WireRef n))
    (hwfP : ∀ i : Fin p.1.length, p.1[i.val].valid i.val = true)
    (hdpP : ∀ u ∈ gateDepths p.1, u ≤ dy)
    (hrP : ∀ r ∈ p.2, r.valid p.1.length = true ∧ r.depthOf (gateDepths p.1) ≤ dy)
    (ys : List (AC0Circ n)) (hy_len : p.2.length = ys.length)
    (hy_ev : ∀ (x : Assignment n) (j : Nat) (hj : j < ys.length),
      (p.2.getD j (.const false)).eval x (evalGates x p.1 []) = (ys[j]'hj).eval x) :
    ∀ (gs : List (AC0Gate m)), (∀ i : Fin gs.length, gs[i.val].valid i.val = true) →
      let res := p.1 ++ gs.map (substGate p.1.length p.2)
      (∀ i : Fin res.length, res[i.val].valid i.val = true) ∧
      (∀ v < p.1.length, (gateDepths res).getD v 0 ≤ dy) ∧
      (∀ j < gs.length, (gateDepths res).getD (p.1.length + j) 0 ≤ dy + (gateDepths gs).getD j 0) ∧
      ∀ (x : Assignment n),
        evalGates x res [] =
          evalGates x p.1 [] ++ evalGates (fun i => (ys.getD i.1 (constCirc n false)).eval x) gs [] := by
  intro gs; induction gs using List.reverseRecOn with
  | nil =>
      intro _
      refine ⟨fun ⟨i, hi⟩ => ?_, fun v hv => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ => ?_⟩
      · simp only [List.map_nil, List.append_nil]; exact hwfP ⟨i, by simpa using hi⟩
      · simp only [List.map_nil, List.append_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          unfold gateDepths; rw [gateDepthsFrom_length]; simpa using hv), Option.getD_some]
        exact hdpP _ (List.getElem_mem _)
      · simp only [List.map_nil, List.append_nil]
        dsimp only [evalGates]; rw [List.foldl_nil, List.append_nil]
  | append_singleton gs g ih =>
      intro hwf_app
      have hwf_gs : ∀ i : Fin gs.length, gs[i.val].valid i.val = true := fun ⟨i, hi⟩ => by
        simpa [List.getElem_append_left hi] using hwf_app ⟨i, by simp; omega⟩
      have hwf_g : g.valid gs.length = true := by
        simpa [List.getElem_append_right le_rfl] using hwf_app ⟨gs.length, by simp⟩
      obtain ⟨ih_wf, ih_dp0, ih_dp, ih_ev⟩ := ih hwf_gs
      let pre := p.1 ++ gs.map (substGate p.1.length p.2)
      let g' := substGate p.1.length p.2 g
      let res' := pre ++ [g']
      have hres_eq : p.1 ++ (gs ++ [g]).map (substGate p.1.length p.2) = res' := by
        simp [res', pre, g', List.append_assoc]
      have hpre_len : pre.length = p.1.length + gs.length := by simp [pre]
      have hds_pre_len : (gateDepths pre).length = pre.length := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have hds_gs_len : (gateDepths gs).length = gs.length := by
        unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
      have hwf_new : ∀ i : Fin res'.length, res'[i.val].valid i.val = true := fun ⟨i, hi⟩ => by
        simp only [res', List.length_append, List.length_singleton] at hi
        by_cases hlt : i < pre.length
        · dsimp only [res']; rw [List.getElem_append_left hlt]; exact ih_wf ⟨i, hlt⟩
        · have hie : i = pre.length := by omega
          subst hie; dsimp only [res']
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          rw [hpre_len]
          cases g with
          | andGate ins | orGate ins =>
              simp only [AC0Gate.valid, List.all_eq_true] at hwf_g
              simp only [g', substGate, AC0Gate.valid, List.all_map, List.all_eq_true, Function.comp_def]
              exact fun w hw => substWire_valid p.1.length p.2 (fun r hr => (hrP r hr).1) w (hwf_g w hw)
      have hds_step : gateDepths (pre ++ [g']) = gateDepths pre ++ [g'.depthOf (gateDepths pre)] := by
        unfold gateDepths; rw [gateDepthsFrom_append]; rfl
      have hds_gs_step : gateDepths (gs ++ [g]) = gateDepths gs ++ [g.depthOf (gateDepths gs)] := by
        unfold gateDepths; rw [gateDepthsFrom_append]; rfl
      have hrP_pre : ∀ r ∈ p.2, r.depthOf (gateDepths pre) = r.depthOf (gateDepths p.1) := fun r hr => by
        dsimp only [pre, gateDepths]; rw [gateDepthsFrom_append]
        exact WireRef.depthOf_stable _ (gateDepthsFrom p.1 [])
          (by rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]; exact (hrP r hr).1)
      have hg'_dp : g'.depthOf (gateDepths pre) ≤ dy + g.depthOf (gateDepths gs) := by
        have hwire_b : ∀ ins : List (WireRef m), (∀ w ∈ ins, w.valid gs.length = true) →
            let B := ins.foldl (fun acc r => max acc (r.depthOf (gateDepths gs))) 0
            ∀ r ∈ ins.map (substWire p.1.length p.2), r.depthOf (gateDepths pre) ≤ dy + B := by
          intro ins hins B r hr; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
          have hwv := hins w hw; have hwb := foldl_max_wire_le (gateDepths gs) ins 0 hw
          cases w with
          | const _ => simp [substWire, WireRef.depthOf]
          | gate k pos =>
              simp only [WireRef.valid, decide_eq_true_eq] at hwv
              have this_dp : ((WireRef.gate (p.1.length + k) pos : WireRef n)).depthOf (gateDepths pre) ≤
                  dy + ((WireRef.gate k pos : WireRef m)).depthOf (gateDepths gs) := by
                dsimp only [pre]; exact ih_dp k hwv
              exact le_trans this_dp (Nat.add_le_add_left hwb dy)
          | input idx pos =>
              dsimp only [substWire]
              have hrd : (p.2.getD idx.1 (.const false)).depthOf (gateDepths pre) ≤ dy := by
                by_cases hi : idx.1 < p.2.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                    hrP_pre _ (List.getElem_mem hi)]
                  exact (hrP _ (List.getElem_mem hi)).2
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none]; simp [WireRef.depthOf]
              cases pos
              · simp only [Bool.false_eq_true, ↓reduceIte, WireRef.depthOf_neg]; omega
              · simp only [↓reduceIte]; omega
        cases g with
        | andGate ins | orGate ins =>
            simp only [AC0Gate.valid, List.all_eq_true] at hwf_g
            exact le_trans (AC0Gate.depthOf_le_succ_of_forall (gateDepths pre) _ _
              fun r hr => hwire_b ins hwf_g r hr) (by simp [AC0Gate.depthOf])
      have hwf_tr : ∀ (l₁ l₂ : List (AC0Gate n)), l₁ = l₂ →
          (∀ i : Fin l₂.length, l₂[i.val].valid i.val = true) →
          ∀ i : Fin l₁.length, l₁[i.val].valid i.val = true := fun _ _ h hwf => h ▸ hwf
      refine ⟨hwf_tr _ _ hres_eq hwf_new, fun v hv => ?_, fun j hj => ?_, fun x => ?_⟩
      · rw [hres_eq, hds_step, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hds_pre_len, hpre_len]; omega), ← List.getD_eq_getElem?_getD]
        exact ih_dp0 v hv
      · rw [hres_eq, hds_step, hds_gs_step]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < gs.length
        · conv_lhs =>
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hds_pre_len, hpre_len]; omega),
              ← List.getD_eq_getElem?_getD]
          conv_rhs =>
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hds_gs_len]; exact hlt),
              ← List.getD_eq_getElem?_getD]
          exact ih_dp j hlt
        · have hje : j = gs.length := by omega
          subst hje
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hds_pre_len, hpre_len]),
            hds_pre_len, hpre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hds_gs_len]),
            hds_gs_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hg'_dp
      · have h1 : ∀ (n' : Nat) (g0 : AC0Gate n') (y' : Fin n' → Bool) (acc : List Bool),
            evalGates y' [g0] acc = acc ++ [g0.eval y' acc] := fun _ _ _ _ => rfl
        rw [hres_eq]
        conv_lhs => rw [evalGates_append, h1]
        conv_rhs => rw [evalGates_append, h1, ← List.append_assoc]
        rw [ih_ev x]
        apply congrArg (List.append _); apply congrArg (fun b => [b])
        have hlen_p : (evalGates x p.1 []).length = p.1.length := by
          rw [evalGates_length, List.length_nil, Nat.zero_add]
        have hev_eq : ∀ w : WireRef m,
            (substWire p.1.length p.2 w).eval x
              (evalGates x p.1 [] ++ evalGates (fun i => (ys.getD i.1 (constCirc n false)).eval x) gs []) =
            w.eval (fun i => (ys.getD i.1 (constCirc n false)).eval x)
              (evalGates (fun i => (ys.getD i.1 (constCirc n false)).eval x) gs []) :=
          fun w => substWire_eval_ctx p.1.length p.2 (fun r hr => (hrP r hr).1)
            (evalGates x p.1 []) hlen_p _ ys hy_len x (hy_ev x) w
        cases g with
        | andGate ins =>
            simp only [g', substGate, AC0Gate.eval, List.all_map]
            dsimp only [Function.comp_def]
            exact list_all_eq ins _ _ fun w _ => hev_eq w
        | orGate ins =>
            simp only [g', substGate, AC0Gate.eval, List.any_map]
            dsimp only [Function.comp_def]
            exact list_any_eq ins _ _ fun w _ => hev_eq w

private def substAC0Circ {m n : Nat} (Q : AC0Circ m) (ys : List (AC0Circ n)) : AC0Circ n :=
  let p := packAC0 ys
  ⟨p.1 ++ Q.gates.map (substGate p.1.length p.2), substWire p.1.length p.2 Q.output⟩

private theorem substAC0Circ_spec {m n dy Sy dQ SQ : Nat} (Q : AC0Circ m) (ys : List (AC0Circ n))
    (hQ : Q.WellFormed ∧ IsMonotoneFn Q.eval ∧ Q.depth ≤ dQ ∧ Q.size ≤ SQ)
    (hY : ∀ y ∈ ys, y.WellFormed ∧ IsMonotoneFn y.eval ∧ y.depth ≤ dy ∧ y.size ≤ Sy) :
    (substAC0Circ Q ys).WellFormed ∧ IsMonotoneFn (substAC0Circ Q ys).eval ∧
    (substAC0Circ Q ys).depth ≤ dy + dQ ∧ (substAC0Circ Q ys).size ≤ ys.length * Sy + SQ ∧
    ∀ x, (substAC0Circ Q ys).eval x = Q.eval (fun i => (ys.getD i.1 (constCirc n false)).eval x) := by
  have hp := packAC0_spec ys (fun y hy => ⟨(hY y hy).1, (hY y hy).2.2.1, (hY y hy).2.2.2⟩)
  have hsg := substGates_spec (packAC0 ys) hp.1 hp.2.1 hp.2.2.1 ys hp.2.2.2.2.1 hp.2.2.2.2.2 Q.gates hQ.1.2
  have hres_len : (substAC0Circ Q ys).gates.length = (packAC0 ys).1.length + Q.gates.length := by
    simp [substAC0Circ]
  have hev : ∀ x, (substAC0Circ Q ys).eval x =
      Q.eval (fun i => (ys.getD i.1 (constCirc n false)).eval x) := fun x => by
    dsimp only [substAC0Circ, AC0Circ.eval]; rw [hsg.2.2.2 x]
    exact substWire_eval_ctx _ _ (fun r hr => (hp.2.2.1 r hr).1) _
      (by rw [evalGates_length, List.length_nil, Nat.zero_add]) _ ys hp.2.2.2.2.1 x (hp.2.2.2.2.2 x) Q.output
  refine ⟨⟨by simpa [substAC0Circ, hres_len] using substWire_valid _ _ (fun r hr => (hp.2.2.1 r hr).1) Q.output hQ.1.1,
      hsg.1⟩, fun x y hxy hx => ?_, ?_, ?_, hev⟩
  · rw [hev x] at hx; rw [hev y]
    refine hQ.2.1 _ _ ?_ hx
    exact (leVec_iff _ _).mpr fun i hi => by
      by_cases hij : i.1 < ys.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij, Option.getD_some] at hi ⊢
        exact (hY _ (List.getElem_mem hij)).2.1 x y hxy hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hij),
          Option.getD_none, constCirc_eval] at hi ⊢
        exact hi
  · unfold AC0Circ.depth; apply foldl_max_le_of_forall (Nat.zero_le _)
    intro d hd; obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hd
    let ds := gateDepths (substAC0Circ Q ys).gates
    have hidx : idx < (substAC0Circ Q ys).gates.length := by
      rw [← show ds.length = (substAC0Circ Q ys).gates.length by
        dsimp only [ds]; unfold gateDepths; rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]]; exact hi
    have hgd : ds[idx]'hi = ds.getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgd]; rw [hres_len] at hidx
    by_cases hlt : idx < (packAC0 ys).1.length
    · exact le_trans (hsg.2.1 idx hlt) (Nat.le_add_right _ _)
    · have hj : idx - (packAC0 ys).1.length < Q.gates.length := by omega
      have := hsg.2.2.1 (idx - (packAC0 ys).1.length) hj
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact le_trans this (Nat.add_le_add_left (le_trans (getD_le_foldl_max (gateDepths Q.gates) _) hQ.2.2.1) _)
  · rw [AC0Circ.size, hres_len]; exact Nat.add_le_add hp.2.2.2.1 hQ.2.2.2

private def allValidWires (n M : Nat) : List (WireRef n) :=
  [.const false, .const true] ++
  (List.finRange n).flatMap (fun i => [.input i true, .input i false]) ++
  (List.range M).flatMap (fun k => [.gate k true, .gate k false])

private def dedupWires (n M : Nat) (ins : List (WireRef n)) : List (WireRef n) :=
  (allValidWires n M).filter fun r => ins.contains r

private theorem dedupWires_spec (n M : Nat) (ins : List (WireRef n))
    (hval : ∀ r ∈ ins, r.valid M = true) :
    (dedupWires n M ins).length ≤ 2 + 2 * n + 2 * M ∧
    ∀ r, r ∈ dedupWires n M ins ↔ r ∈ ins := by
  have hall_len : (allValidWires n M).length ≤ 2 + 2 * n + 2 * M := by
    simp only [allValidWires, List.length_append, List.length_cons, List.length_nil,
      List.length_flatMap, List.map_const', List.length_finRange, List.length_range,
      List.sum_replicate, smul_eq_mul]; omega
  refine ⟨le_trans (List.length_filter_le _ _) hall_len, fun r => ?_⟩
  simp only [dedupWires, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hr := hval r h
  cases r with
  | const b => cases b <;> simp [allValidWires]
  | input i pos =>
      cases pos <;> simp only [allValidWires, List.mem_append, List.mem_flatMap, List.mem_finRange,
        List.mem_cons, List.not_mem_nil, or_false, true_and]
      · exact Or.inl (Or.inr ⟨i, Or.inr rfl⟩)
      · exact Or.inl (Or.inr ⟨i, Or.inl rfl⟩)
  | gate k pos =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      cases pos <;> simp only [allValidWires, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      · exact Or.inr ⟨k, hr, Or.inr rfl⟩
      · exact Or.inr ⟨k, hr, Or.inl rfl⟩

private def pairCircList {n : Nat} : List (AC0Circ n × AC0Circ n) → List (AC0Circ n)
  | [] => []
  | (u, v) :: rest => u :: v :: pairCircList rest

private theorem pairCircList_length {n : Nat} (ps : List (AC0Circ n × AC0Circ n)) :
    (pairCircList ps).length = 2 * ps.length := by
  induction ps with | nil => rfl | cons _ _ ih => simp [pairCircList, ih]; omega

private theorem pairCircList_mem {n : Nat} {ps : List (AC0Circ n × AC0Circ n)} {y : AC0Circ n}
    (hy : y ∈ pairCircList ps) : ∃ uv ∈ ps, y = uv.1 ∨ y = uv.2 := by
  induction ps with
  | nil => cases hy
  | cons uv rs ih =>
      simp only [pairCircList, List.mem_cons] at hy
      rcases hy with rfl | rfl | hy'
      · exact ⟨uv, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨uv, List.mem_cons_self, Or.inr rfl⟩
      · obtain ⟨p, hp, h⟩ := ih hy'; exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- Recurrence for `altPairsWord` peeling the first two bits. -/
theorem altPairsWord_cons_cons (a b : Bool) (w : Word) :
    altPairsWord (a :: b :: w) = ((a && !b) || altPairsWord w) := by
  dsimp only [altPairsWord]; rw [Bool.eq_iff_iff]
  simp only [List.length_cons, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true']
  have hdiv : (w.length + 1 + 1) / 2 = w.length / 2 + 1 := by omega
  rw [hdiv]; constructor
  · rintro ⟨j, hj, h1, h2⟩
    cases j with
    | zero => exact Or.inl ⟨h1, h2⟩
    | succ j' => exact Or.inr ⟨j', by omega, by simpa [Nat.mul_succ] using h1,
        by simpa [Nat.mul_succ, Nat.add_assoc] using h2⟩
  · rintro (⟨h1, h2⟩ | ⟨j', hj', h1, h2⟩)
    · exact ⟨0, Nat.zero_lt_succ _, h1, h2⟩
    · exact ⟨j' + 1, by omega, by simpa [Nat.mul_succ] using h1,
        by simpa [Nat.mul_succ, Nat.add_assoc] using h2⟩

private theorem altPairsWord_pairCircList {n : Nat} (ps : List (AC0Circ n × AC0Circ n))
    (x : Fin n → Bool) :
    altPairsWord ((pairCircList ps).map (fun C => C.eval x)) =
      ps.any fun uv => uv.1.eval x && !uv.2.eval x := by
  induction ps with
  | nil => simp [pairCircList, altPairsWord]
  | cons uv rs ih =>
      simp only [pairCircList, List.map_cons, altPairsWord_cons_cons, ih, List.any_cons]

private def treeLeafPairs {n : Nat} (t : QTree (AC0Circ n)) : List (AC0Circ n × AC0Circ n) :=
  ((List.range t.leaves.length).filter fun k => t.leaves.getD k false).map fun k =>
    (dnfCirc (t.qtreePrefixDNF k), dnfCirc (t.qtreePrefixDNF (k + 1)))

private theorem treeLeafPairs_spec {n dt St : Nat} (t : QTree (AC0Circ n))
    (hQ : t.AllQueries fun C => C.WellFormed ∧ IsMonotoneFn C.eval ∧ C.depth ≤ dt ∧ C.size ≤ St) :
    (treeLeafPairs t).length ≤ t.leafCount ∧
    (∀ uv ∈ treeLeafPairs t, ∀ C ∈ [uv.1, uv.2], C.WellFormed ∧ IsMonotoneFn C.eval ∧
      C.depth ≤ dt + 2 ∧ C.size ≤ 1 + (t.height + 1) * (1 + t.height * St)) ∧
    ∀ x, (treeLeafPairs t).any (fun uv => uv.1.eval x && !uv.2.eval x) = t.eval AC0Circ.eval x := by
  have h1 : (treeLeafPairs t).length ≤ t.leafCount := by
    rw [treeLeafPairs, List.length_map, ← t.leaves_length]
    simpa using List.length_filter_le (fun k => t.leaves.getD k false) (List.range t.leaves.length)
  have hd_spec : ∀ j, (dnfCirc (t.qtreePrefixDNF j)).WellFormed ∧
      IsMonotoneFn (dnfCirc (t.qtreePrefixDNF j)).eval ∧
      (dnfCirc (t.qtreePrefixDNF j)).depth ≤ dt + 2 ∧
      (dnfCirc (t.qtreePrefixDNF j)).size ≤ 1 + (t.height + 1) * (1 + t.height * St) ∧
      ∀ x, (dnfCirc (t.qtreePrefixDNF j)).eval x = decide (j ≤ t.leafIdx AC0Circ.eval x) := by
    intro j
    have hq := QTree.qtreePrefixDNF_spec AC0Circ.eval t _ hQ j
    have hd := dnfCirc_spec (n := n) (d := dt) (W := t.height) (S := St) (t.qtreePrefixDNF j)
      (fun cl hcl C hC => ((hq.2.1 cl hcl).2 C hC).1)
      (fun cl hcl C hC => ((hq.2.1 cl hcl).2 C hC).2.2.1)
      (fun cl hcl C hC => ((hq.2.1 cl hcl).2 C hC).2.1)
      (fun cl hcl => (hq.2.1 cl hcl).1) (fun cl hcl C hC => ((hq.2.1 cl hcl).2 C hC).2.2.2)
    refine ⟨hd.1, hd.2.1, hd.2.2.1, le_trans hd.2.2.2.1 ?_, fun x => ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hq.1) 1
    · rw [hd.2.2.2.2 x, hq.2.2 x]
  refine ⟨h1, fun uv huv C hC => ?_, fun x => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp huv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨(hd_spec k).1, (hd_spec k).2.1, (hd_spec k).2.2.1, (hd_spec k).2.2.2.1⟩
    · exact ⟨(hd_spec (k + 1)).1, (hd_spec (k + 1)).2.1, (hd_spec (k + 1)).2.2.1, (hd_spec (k + 1)).2.2.2.1⟩
  · rw [treeLeafPairs, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      Bool.and_eq_true, Bool.not_eq_true', (hd_spec _).2.2.2.2 x, decide_eq_true_eq,
      decide_eq_false_iff_not]
    have hlt := t.leafIdx_lt AC0Circ.eval x
    have hlv : t.leaves.getD (t.leafIdx AC0Circ.eval x) false = t.eval AC0Circ.eval x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [t.leaves_length]; exact hlt),
        Option.getD_some]
      exact t.leaves_getElem_leafIdx AC0Circ.eval x
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hk3, hk4⟩
      have heq : k = t.leafIdx AC0Circ.eval x := by omega
      subst heq; rw [← hlv]; exact hk2
    · intro htev
      exact ⟨t.leafIdx AC0Circ.eval x, ⟨by rw [t.leaves_length]; exact hlt, by rw [hlv]; exact htev⟩,
        le_refl _, by omega⟩

private def wireRefToQTree (tAlt : ∀ m, QTree (AC0Circ m)) {n : Nat} (C : AC0Circ n) :
    Nat → WireRef n → QTree (AC0Circ n)
  | _, .const b => .leaf b
  | _, .input idx pos => .branch (inputCirc n idx true) (.leaf (!pos)) (.leaf pos)
  | 0, .gate _ _ => .leaf false
  | e + 1, .gate idx pos =>
      if h : idx < C.gates.length then
        let g := C.gates[idx]'h
        let isAnd := match g with | .andGate _ => true | .orGate _ => false
        let ins := match g with | .andGate l | .orGate l => l
        let ws := (dedupWires n C.gates.length ins).map fun w => if isAnd then w.neg else w
        let ts := ws.map (wireRefToQTree tAlt C e)
        let ys := pairCircList (ts.flatMap treeLeafPairs)
        let tOr := qtreeMap (substAC0Circ · ys) (tAlt ys.length)
        if isAnd == pos then tOr.flipLeaves else tOr
      else .leaf false

private theorem list_take_succ_getElem {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append,
            ih i' (by simp at hi; omega)]

private theorem wireRef_gate_step {n : Nat} (C : AC0Circ n) (hwf : C.WellFormed)
    (idx : Nat) (hi : idx < C.gates.length) :
    let g := C.gates[idx]'hi
    let ins := match g with | .andGate l | .orGate l => l
    1 ≤ (gateDepths C.gates).getD idx 0 ∧
    (∀ w ∈ ins, w.valid C.gates.length = true ∧
      w.depthOf (gateDepths C.gates) + 1 ≤ (gateDepths C.gates).getD idx 0) ∧
    ∀ x, (evalGates x C.gates []).getD idx false = g.eval x (evalGates x C.gates []) := by
  have htk_eq : C.gates = C.gates.take (idx + 1) ++ C.gates.drop (idx + 1) := (List.take_append_drop _ _).symm
  have htk0 : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop _ _).symm
  have hdp_len0 : (gateDepthsFrom (C.gates.take idx) []).length = idx := by
    rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take]; omega
  have hdp_at : (gateDepths C.gates).getD idx 0 =
      (C.gates[idx]'hi).depthOf (gateDepthsFrom (C.gates.take idx) []) := by
    conv_lhs => rw [htk_eq]
    dsimp only [gateDepths]; rw [gateDepthsFrom_append, gateDepthsFrom_getD_lt _ _ (by
      rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take]; omega)]
    rw [list_take_succ_getElem C.gates idx hi, gateDepthsFrom_append]
    have h1 : ∀ g0 : AC0Gate n, ∀ acc, gateDepthsFrom [g0] acc = acc ++ [g0.depthOf acc] := fun _ _ => rfl
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hdp_len0]), hdp_len0,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hgv := hwf.2 ⟨idx, hi⟩
  refine ⟨by rw [hdp_at]; cases C.gates[idx]'hi <;> simp [AC0Gate.depthOf], fun w hw => ?_, fun x => ?_⟩
  · have hwv : w.valid idx = true := by
      cases hg : C.gates[idx]'hi <;> simp only [hg, AC0Gate.valid, List.all_eq_true] at hgv hw ⊢ <;> exact hgv w hw
    have hw_C : w.valid C.gates.length = true := by
      cases w with | const _ | input _ _ => rfl | gate k _ =>
        simp only [WireRef.valid, decide_eq_true_eq] at hwv ⊢; omega
    have hws : w.depthOf (gateDepths C.gates) = w.depthOf (gateDepthsFrom (C.gates.take idx) []) := by
      conv_lhs => rw [htk0]
      dsimp only [gateDepths]; rw [gateDepthsFrom_append]
      exact WireRef.depthOf_stable _ _ (by rw [hdp_len0]; exact hwv)
    refine ⟨hw_C, ?_⟩
    rw [hdp_at, hws]; cases hg : C.gates[idx]'hi with
    | andGate ins' | orGate ins' =>
        simp only [hg] at hw; simp only [AC0Gate.depthOf]
        have hf := foldl_max_wire_le (gateDepthsFrom (C.gates.take idx) []) ins' 0 hw; omega
  · have hev_len0 : (evalGates x (C.gates.take idx) []).length = idx := by
      rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take]; omega
    have hev_eq : (evalGates x C.gates []).getD idx false =
        (C.gates[idx]'hi).eval x (evalGates x (C.gates.take idx) []) := by
      conv_lhs => rw [htk_eq]
      rw [evalGates_append, evalGates_getD_lt _ _ _ (by
        rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take]; omega)]
      rw [list_take_succ_getElem C.gates idx hi, evalGates_append]
      have h1 : ∀ g0 : AC0Gate n, ∀ acc, evalGates x [g0] acc = acc ++ [g0.eval x acc] := fun _ _ => rfl
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hev_len0]), hev_len0,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hev_eq]
    have hw_st : ∀ w ∈ (match C.gates[idx]'hi with | .andGate l | .orGate l => l),
        w.eval x (evalGates x (C.gates.take idx) []) = w.eval x (evalGates x C.gates []) := by
      intro w hw
      have hwv : w.valid idx = true := by
        cases hg : C.gates[idx]'hi <;> simp only [hg, AC0Gate.valid, List.all_eq_true] at hgv hw ⊢ <;> exact hgv w hw
      conv_rhs => rw [htk0]
      rw [evalGates_append, WireRef.eval_stable x (C.gates.drop idx) (evalGates x (C.gates.take idx) [])
        (by rw [hev_len0]; exact hwv)]
    cases hg : C.gates[idx]'hi with
    | andGate ins =>
        simp only [AC0Gate.eval]; exact list_all_eq ins _ _ fun w hw => hw_st w (by simp [hg, hw])
    | orGate ins =>
        simp only [AC0Gate.eval]; exact list_any_eq ins _ _ fun w hw => hw_st w (by simp [hg, hw])

private theorem list_any_not_eq_not_all {α : Type} (l : List α) (p : α → Bool) :
    l.any (fun a => !(p a)) = !(l.all p) := by
  induction l with | nil => rfl | cons a as ih => simp [ih]

private theorem wordOfFun_getD_eval {n : Nat} (ys : List (AC0Circ n)) (x : Assignment n) :
    wordOfFun (fun i : Fin ys.length => (ys.getD i.1 (constCirc n false)).eval x) =
      ys.map (fun C => C.eval x) := by
  apply List.ext_getElem (by simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun])
  intro i hi1 hi2
  simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun, List.getD_eq_getElem?_getD]

private theorem wireRefToQTree_spec {cAlt bAlt dAlt AAlt kAlt A k : Nat}
    {tAlt : ∀ m, QTree (AC0Circ m)}
    (hhAlt : ∀ m, (tAlt m).height ≤ cAlt * Nat.clog 2 (m + 2) + bAlt)
    (hqAlt : ∀ m, (tAlt m).AllQueries fun Q => Q.WellFormed ∧ IsMonotoneFn Q.eval ∧
      Q.depth ≤ dAlt ∧ Q.size ≤ AAlt * (m + 2) ^ kAlt)
    (hevAlt : ∀ m (y : Assignment m), (tAlt m).eval AC0Circ.eval y = altPairsWord (wordOfFun y)) :
    ∀ e : Nat, ∃ ce be de Ae ke : Nat, ∀ n (C : AC0Circ n),
      C.WellFormed → C.size ≤ A * (n + 2) ^ k →
      ∀ r : WireRef n, r.valid C.gates.length = true → r.depthOf (gateDepths C.gates) ≤ e →
      let t := wireRefToQTree tAlt C e r
      t.height ≤ ce * Nat.clog 2 (n + 2) + be ∧
      (t.AllQueries fun Q => Q.WellFormed ∧ IsMonotoneFn Q.eval ∧ Q.depth ≤ de ∧ Q.size ≤ Ae * (n + 2) ^ ke) ∧
      ∀ x : Assignment n, t.eval AC0Circ.eval x = r.eval x (evalGates x C.gates [])
  | 0 =>
      ⟨0, 1, 0, 0, 0, fun n C hwf _ r hr hdep => by
        cases r with
        | const b =>
            exact ⟨by simp [wireRefToQTree, QTree.height], by simp [wireRefToQTree, QTree.AllQueries], fun _ => rfl⟩
        | input idx pos =>
            refine ⟨by simp [wireRefToQTree, QTree.height], ?_, fun x => by
                simp only [wireRefToQTree, QTree.eval, inputCirc_eval, WireRef.eval]
                cases pos <;> cases x idx <;> rfl⟩
            exact ⟨⟨inputCirc_wellFormed n idx true, fun x y hxy hx => by
                exact (leVec_iff _ _).mp hxy idx (by simpa [inputCirc_eval] using hx),
              by simp, by simp⟩, trivial, trivial⟩
        | gate idx pos =>
            simp only [WireRef.valid, decide_eq_true_eq] at hr
            have := (wireRef_gate_step C hwf idx hr).1
            dsimp only [WireRef.depthOf] at hdep; omega⟩
  | e + 1 => by
      obtain ⟨ce, be, de, Ae, ke, hih⟩ := wireRefToQTree_spec hhAlt hqAlt hevAlt e
      let R1 := 2 ^ (ce + be)
      let Wc := 2 * A + 4
      let ew := max k 1
      let Syc := 1 + (R1 + 1) * (1 + R1 * Ae)
      let esy := 2 * ce + ke
      let Lc := 2 * Wc * R1
      let el := ew + ce
      let ce' := max ce (cAlt * el)
      let be' := max (max be 1) (cAlt * Nat.clog 2 (Lc + 2) + bAlt)
      let de' := de + 2 + dAlt
      let Ae' := max Ae (Lc * Syc + AAlt * (Lc + 2) ^ kAlt)
      let ke' := max ke (max (el + esy) (el * kAlt))
      refine ⟨ce', be', de', Ae', ke', fun n C hwf hsz r hr hdep => ?_⟩
      have hn1 : 1 ≤ n + 2 := by omega
      cases r with
      | const b =>
          exact ⟨by simp [wireRefToQTree, QTree.height], by simp [wireRefToQTree, QTree.AllQueries], fun _ => rfl⟩
      | input idx pos =>
          refine ⟨by simp [wireRefToQTree, QTree.height]; omega, ?_, fun x => by
              simp only [wireRefToQTree, QTree.eval, inputCirc_eval, WireRef.eval]
              cases pos <;> cases x idx <;> rfl⟩
          exact ⟨⟨inputCirc_wellFormed n idx true, fun x y hxy hx => by
              exact (leVec_iff _ _).mp hxy idx (by simpa [inputCirc_eval] using hx),
            by simp, by simp⟩, trivial, trivial⟩
      | gate idx pos =>
          simp only [WireRef.valid, decide_eq_true_eq] at hr
          have hstep := wireRef_gate_step C hwf idx hr
          have h_dite_pos : ∀ {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (hc : c),
              (if h : c then t h else e h) = t hc := fun hc => by split_ifs; rfl
          dsimp only [wireRefToQTree]; rw [h_dite_pos hr]
          let g := C.gates[idx]'hr
          let isAnd := match g with | .andGate _ => true | .orGate _ => false
          let ins := match g with | .andGate l | .orGate l => l
          let ws := (dedupWires n C.gates.length ins).map fun w => if isAnd then w.neg else w
          let ts := ws.map (wireRefToQTree tAlt C e)
          let ys := pairCircList (ts.flatMap treeLeafPairs)
          let tOr := qtreeMap (substAC0Circ · ys) (tAlt ys.length)
          have hd_ins := dedupWires_spec n C.gates.length ins fun w hw => (hstep.2.1 w hw).1
          have hws_sub : ∀ w ∈ ws, w.valid C.gates.length = true ∧ w.depthOf (gateDepths C.gates) ≤ e := by
            intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
            have h0 := hstep.2.1 w0 (hd_ins.2 w0 |>.mp hw0)
            have h1 : w0.depthOf (gateDepths C.gates) ≤ e := by
              have := h0.2; dsimp only [WireRef.depthOf] at hdep; omega
            cases isAnd
            · exact ⟨h0.1, h1⟩
            · exact ⟨by cases w0 with | const _ | input _ _ => rfl | gate g p => exact h0.1,
                by simp only [↓reduceIte, WireRef.depthOf_neg]; exact h1⟩
          have hts_spec : ∀ t' ∈ ts, t'.height ≤ ce * Nat.clog 2 (n + 2) + be ∧
              (t'.AllQueries fun Q => Q.WellFormed ∧ IsMonotoneFn Q.eval ∧
                Q.depth ≤ de ∧ Q.size ≤ Ae * (n + 2) ^ ke) := by
            intro t' ht'; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht'
            have hs := hih n C hwf hsz w (hws_sub w hw).1 (hws_sub w hw).2
            exact ⟨hs.1, hs.2.1⟩
          have ht_lc : ∀ t' ∈ ts, t'.leafCount ≤ R1 * (n + 2) ^ ce := fun t' ht' =>
            le_trans (qtree_leafCount_le_pow_height t')
              (le_trans (Nat.pow_le_pow_right (by decide) (hts_spec t' ht').1)
                (two_pow_linear_clog_le ce be n))
          have hws_len : ws.length ≤ Wc * (n + 2) ^ ew := by
            have hn2 : n ≤ (n + 2) ^ ew := le_trans (by omega)
              (Nat.le_self_pow (by omega : ew ≠ 0) (n + 2))
            have h1 : 1 ≤ (n + 2) ^ ew := Nat.pow_pos hn1
            have hk : C.gates.length ≤ A * (n + 2) ^ ew :=
              le_trans hsz (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
            have hhk : 2 * C.gates.length ≤ (2 * A) * (n + 2) ^ ew := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hk
            have h0 : ws.length ≤ 2 + 2 * n + 2 * C.gates.length := by rw [List.length_map]; exact hd_ins.1
            change _ ≤ (2 * A + 4) * (n + 2) ^ ew; rw [Nat.add_mul]; omega
          have hys_len : ys.length ≤ Lc * (n + 2) ^ el := by
            dsimp only [ys]; rw [pairCircList_length]
            have hsum : ((ts.map fun t' => (treeLeafPairs t').length).sum) ≤
                ts.length * (R1 * (n + 2) ^ ce) :=
              sum_le_mul_of_mem ts _ _ fun t' ht' =>
                le_trans (treeLeafPairs_spec t' (hts_spec t' ht').2).1 (ht_lc t' ht')
            have hfl : (ts.flatMap treeLeafPairs).length = (ts.map fun t' => (treeLeafPairs t').length).sum := by
              induction ts with | nil => rfl | cons a as ih' => simp [List.flatMap_cons, ih']
            have htsl : ts.length ≤ Wc * (n + 2) ^ ew := by simpa [ts] using hws_len
            calc 2 * (ts.flatMap treeLeafPairs).length ≤ 2 * (ts.length * (R1 * (n + 2) ^ ce)) :=
                  Nat.mul_le_mul_left 2 (hfl ▸ hsum)
              _ ≤ 2 * ((Wc * (n + 2) ^ ew) * (R1 * (n + 2) ^ ce)) :=
                  Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ htsl)
              _ = Lc * (n + 2) ^ el := by
                  rw [poly_mul_eq (n + 2) Wc R1 ew ce]; dsimp only [Lc, el]; ring
          have hys_sub : ∀ y ∈ ys, y.WellFormed ∧ IsMonotoneFn y.eval ∧ y.depth ≤ de + 2 ∧
              y.size ≤ Syc * (n + 2) ^ esy := fun y hy' => by
            obtain ⟨uv, huv, hmem⟩ := pairCircList_mem hy'
            obtain ⟨t', ht', huv'⟩ := List.mem_flatMap.mp huv
            have htp := (treeLeafPairs_spec t' (hts_spec t' ht').2).2.1 uv huv' y (by
              rcases hmem with rfl | rfl <;> simp)
            have hht : t'.height ≤ R1 * (n + 2) ^ ce :=
              le_trans (nat_le_two_pow _) (le_trans (Nat.pow_le_pow_right (by decide) (hts_spec t' ht').1)
                (two_pow_linear_clog_le ce be n))
            have hht1 : t'.height + 1 ≤ (R1 + 1) * (n + 2) ^ ce := by
              have := Nat.pow_pos hn1 (n := ce); rw [Nat.add_mul, Nat.one_mul]; omega
            have hm1 : t'.height * (Ae * (n + 2) ^ ke) ≤ (R1 * Ae) * (n + 2) ^ (ce + ke) :=
              le_trans (Nat.mul_le_mul_right _ hht) (le_of_eq (poly_mul_eq (n + 2) R1 Ae ce ke))
            have hp_pos : 1 ≤ (n + 2) ^ (ce + ke) := Nat.pow_pos hn1
            have h1p : 1 + t'.height * (Ae * (n + 2) ^ ke) ≤ (1 + R1 * Ae) * (n + 2) ^ (ce + ke) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hm2 : (t'.height + 1) * (1 + t'.height * (Ae * (n + 2) ^ ke)) ≤
                ((R1 + 1) * (1 + R1 * Ae)) * (n + 2) ^ esy := by
              calc _ ≤ ((R1 + 1) * (n + 2) ^ ce) * ((1 + R1 * Ae) * (n + 2) ^ (ce + ke)) :=
                    Nat.mul_le_mul hht1 h1p
                _ = _ := by rw [poly_mul_eq (n + 2) (R1 + 1) _ ce _, show ce + (ce + ke) = esy by omega]
            have hp2 : 1 ≤ (n + 2) ^ esy := Nat.pow_pos hn1
            refine ⟨htp.1, htp.2.1, htp.2.2.1, le_trans htp.2.2.2 (le_trans (Nat.add_le_add_left hm2 1) ?_)⟩
            dsimp only [Syc]; rw [Nat.add_mul 1 _ _, Nat.one_mul]; exact Nat.add_le_add_right hp2 _
          have hm2_le : ys.length + 2 ≤ 2 ^ Nat.clog 2 (Lc + 2) * (n + 2) ^ el := by
            have hp : 1 ≤ (n + 2) ^ el := Nat.pow_pos hn1
            have h1 : ys.length + 2 ≤ (Lc + 2) * (n + 2) ^ el := by rw [Nat.add_mul]; omega
            exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) (Lc + 2)))
          have hqm := qtreeMap_spec (substAC0Circ · ys) AC0Circ.eval (tAlt ys.length)
            (fun Q => Q.WellFormed ∧ IsMonotoneFn Q.eval ∧ Q.depth ≤ de' ∧ Q.size ≤ Ae' * (n + 2) ^ ke')
          have h_ht : tOr.height ≤ ce' * Nat.clog 2 (n + 2) + be' := by
            rw [hqm.1]
            have h1 := le_trans (hhAlt ys.length)
              (Nat.add_le_add_right (Nat.mul_le_mul_left cAlt (clog_two_mul_pow_le hm2_le)) bAlt)
            rw [Nat.mul_add, ← Nat.mul_assoc] at h1
            have hce : (cAlt * el) * Nat.clog 2 (n + 2) ≤ ce' * Nat.clog 2 (n + 2) :=
              Nat.mul_le_mul_right _ (le_max_right _ _)
            have hbe : cAlt * Nat.clog 2 (Lc + 2) + bAlt ≤ be' := le_max_right _ _
            omega
          have h_q : tOr.AllQueries fun Q =>
              Q.WellFormed ∧ IsMonotoneFn Q.eval ∧ Q.depth ≤ de' ∧ Q.size ≤ Ae' * (n + 2) ^ ke' := by
            rw [hqm.2.1]; refine QTree.AllQueries.mono (fun Q hQ => ?_) (hqAlt ys.length)
            have hs := substAC0Circ_spec Q ys hQ hys_sub
            have hsz1 : ys.length * (Syc * (n + 2) ^ esy) ≤ (Lc * Syc) * (n + 2) ^ (el + esy) := by
              calc _ ≤ (Lc * (n + 2) ^ el) * (Syc * (n + 2) ^ esy) := Nat.mul_le_mul_right _ hys_len
                _ = _ := poly_mul_eq (n + 2) Lc Syc el esy
            have hsz2 : AAlt * (ys.length + 2) ^ kAlt ≤ (AAlt * (Lc + 2) ^ kAlt) * (n + 2) ^ (el * kAlt) := by
              have hp : 1 ≤ (n + 2) ^ el := Nat.pow_pos hn1
              have h1 : ys.length + 2 ≤ (Lc + 2) * (n + 2) ^ el := by rw [Nat.add_mul]; omega
              calc _ ≤ AAlt * ((Lc + 2) * (n + 2) ^ el) ^ kAlt :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 kAlt)
                _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
            have hpk1 : (n + 2) ^ (el + esy) ≤ (n + 2) ^ ke' :=
              Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_right _ _))
            have hpk2 : (n + 2) ^ (el * kAlt) ≤ (n + 2) ^ ke' :=
              Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_right _ _))
            have hs_fin : (substAC0Circ Q ys).size ≤ Ae' * (n + 2) ^ ke' := by
              have hA1 : Lc * Syc + AAlt * (Lc + 2) ^ kAlt ≤ Ae' := le_max_right _ _
              calc (substAC0Circ Q ys).size ≤ ys.length * (Syc * (n + 2) ^ esy) + AAlt * (ys.length + 2) ^ kAlt :=
                    hs.2.2.2.1
                _ ≤ (Lc * Syc) * (n + 2) ^ ke' + (AAlt * (Lc + 2) ^ kAlt) * (n + 2) ^ ke' :=
                    Nat.add_le_add (le_trans hsz1 (Nat.mul_le_mul_left _ hpk1))
                      (le_trans hsz2 (Nat.mul_le_mul_left _ hpk2))
                _ = (Lc * Syc + AAlt * (Lc + 2) ^ kAlt) * (n + 2) ^ ke' := (Nat.add_mul _ _ _).symm
                _ ≤ Ae' * (n + 2) ^ ke' := Nat.mul_le_mul_right _ hA1
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs_fin⟩
          have h_ev : ∀ x : Assignment n, tOr.eval AC0Circ.eval x =
              ins.any fun w => (if isAnd then w.neg else w).eval x (evalGates x C.gates []) := fun x => by
            rw [hqm.2.2 x]
            have hsub_eval : ∀ t0 : QTree (AC0Circ ys.length), t0.AllQueries (fun Q => Q.WellFormed ∧
                IsMonotoneFn Q.eval ∧ Q.depth ≤ dAlt ∧ Q.size ≤ AAlt * (ys.length + 2) ^ kAlt) →
                t0.eval (fun Q y => (substAC0Circ Q ys).eval y) x =
                  t0.eval AC0Circ.eval (fun i => (ys.getD i.1 (constCirc n false)).eval x) := by
              intro t0 ht0; induction t0 with
              | leaf _ => rfl
              | branch Q l r ihl ihr =>
                  simp only [QTree.eval, (substAC0Circ_spec Q ys ht0.1 hys_sub).2.2.2.2 x, ihl ht0.2.1, ihr ht0.2.2]
            rw [hsub_eval (tAlt ys.length) (hqAlt ys.length), hevAlt ys.length _, wordOfFun_getD_eval]
            dsimp only [ys]; rw [altPairsWord_pairCircList, List.any_flatMap]
            rw [list_any_eq ts _ _ fun t' ht' => (treeLeafPairs_spec t' (hts_spec t' ht').2).2.2 x]
            dsimp only [ts]; rw [List.any_map]; dsimp only [Function.comp_def]
            rw [list_any_eq ws _ _ fun w hw => (hih n C hwf hsz w (hws_sub w hw).1 (hws_sub w hw).2).2.2 x]
            dsimp only [ws]; rw [List.any_map, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            exact ⟨fun ⟨w, hw, hwe⟩ => ⟨w, (hd_ins.2 w).mp hw, hwe⟩,
              fun ⟨w, hw, hwe⟩ => ⟨w, (hd_ins.2 w).mpr hw, hwe⟩⟩
          have hfin_ev : ∀ x, (if isAnd == pos then tOr.flipLeaves else tOr).eval AC0Circ.eval x =
              (WireRef.gate idx pos).eval x (evalGates x C.gates []) := fun x => by
            dsimp only [WireRef.eval]; rw [hstep.2.2 x]
            cases hfl : (isAnd == pos) with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, h_ev x]
                cases hg : C.gates[idx]'hr <;> cases pos <;>
                  simp only [g, isAnd, ins, hg] at hfl ⊢
                · simp [AC0Gate.eval, list_any_not_eq_not_all]
                · cases hfl
                · cases hfl
                · simp [AC0Gate.eval]
            | true =>
                simp only [↓reduceIte, (QTree.flipLeaves_spec AC0Circ.eval tOr).2.2.2 x, h_ev x]
                cases hg : C.gates[idx]'hr <;> cases pos <;>
                  simp only [g, isAnd, ins, hg] at hfl ⊢
                · cases hfl
                · simp [AC0Gate.eval, list_any_not_eq_not_all]
                · simp [AC0Gate.eval]
                · cases hfl
          cases hfl : (isAnd == pos)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨h_ht, h_q, fun x => by
              have hfe := hfin_ev x; rw [hfl] at hfe
              simp only [Bool.false_eq_true, ↓reduceIte] at hfe; exact hfe⟩
          · simp only [↓reduceIte]
            have hflp := QTree.flipLeaves_spec AC0Circ.eval tOr
            exact ⟨by rw [hflp.1]; exact h_ht, (hflp.2.2.1 _).mpr h_q, fun x => by
              have hfe := hfin_ev x; rw [hfl] at hfe
              simp only [↓reduceIte] at hfe; exact hfe⟩

/-- **`Theorem 8.3` (`AJS23 §8.3`):** `altPairsWord ∈ DT_{O(log n)}(mon-AC⁰)` implies
`AC⁰ ⊆ DT_{O(log n)}(mon-AC⁰)`. -/
theorem ajs23_thm8_3 : InDTMonAC0 altPairsWord → ∀ L : Word → Bool, InAC0 L → InDTMonAC0 L := by
  rintro ⟨cAlt, bAlt, dAlt, AAlt, kAlt, tAlt, hhAlt, hqAlt, hevAlt⟩ L ⟨d, A, k, C, hwf, hdp, hsz, hev⟩
  have htot := wireRefToQTree_spec (A := A) (k := k) hhAlt hqAlt (fun m y => by
    have := hevAlt m y; rw [QTree.toMDT_eval] at this; exact this) d
  obtain ⟨ce, be, de, Ae, ke, hspec⟩ := htot
  refine ⟨ce, be, de, Ae, ke, fun n => wireRefToQTree tAlt (C n) d (C n).output, ?_, ?_, ?_⟩
  · intro n; exact (hspec n (C n) (hwf n) (hsz n) (C n).output (hwf n).1
      (le_trans (WireRef.depthOf_le_depth (C n) (C n).output) (hdp n))).1
  · intro n; exact (hspec n (C n) (hwf n) (hsz n) (C n).output (hwf n).1
      (le_trans (WireRef.depthOf_le_depth (C n) (C n).output) (hdp n))).2.1
  · intro n x
    rw [QTree.toMDT_eval, (hspec n (C n) (hwf n) (hsz n) (C n).output (hwf n).1
      (le_trans (WireRef.depthOf_le_depth (C n) (C n).output) (hdp n))).2.2 x]
    have hmem : wordOfFun x ∈ ConstructiveKarpLipton.wordsOfLen n :=
      (ConstructiveKarpLipton.mem_wordsOfLen_iff n (wordOfFun x)).mpr List.length_ofFn
    have hweq := hev n (wordOfFun x) hmem
    dsimp only [evalWordCirc] at hweq
    have hwf_vec : HardnessVsRandomnessNW.wordToFinVec n (wordOfFun x) = x := by
      funext i; simp [HardnessVsRandomnessNW.wordToFinVec, OracleCircuit.lookup,
        wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]
    rw [hwf_vec] at hweq; exact hweq

end AltPairsCompleteness

end PNP.AJS23NegationAndCompletenessTheorem
