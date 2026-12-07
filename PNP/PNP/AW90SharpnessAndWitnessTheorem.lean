/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AW90WidthBoundedOracleCircuitCore
import PNP.AW90WidthReductionAndBinarySearchCore

/-!
# Allender–Wilson (1990): Sharpness Contrasts and Concrete `decide` Witnesses

This module establishes three sharp boundary contrasts explaining why each hypothesis of
Allender and Wilson (1990), *"Width-bounded reducibility and binary search over complexity
classes"* (`SCT '90`, pp. 122–129, `doi:10.1109/sct.1990.113961`), is indispensable, together
with five executable `decide`-verified concrete witnesses.

## Main Results

1. **Sharpness Contrast 1 (`aw90_full_width_breaks_rst`):**
   Allowing linear bus width `w(n) = n + 1` (even at constant per-layer depth `0`) strictly breaks
   `L_{RST}^A` containment: `fullWidthChainFamily : AC0Width (fun n => n + 1)` decides
   `adaptiveChain aw90WidthOracle` exactly, yet `adaptiveChain aw90WidthOracle ∉ L_{RST}^A`,
   `∉ AC^0(A)_{O(log n)}`, and `∉ NC^1(A)_{O(log n)}`, while `2 ^ n` reachable query paths exceed
   every `LogSpaceOracleProg` polynomial query pool.
2. **Sharpness Contrast 2 (`aw90_binary_search_to_parallel_collapse`):**
   Every `k`-step adaptive query tree collapses cleanly to `2 ^ k - 1` parallel queries of width
   `≤ max_q`, yielding `P^{NP[O(log n)]} = P_{||}^{NP}`, whereas linear adaptive queries cannot
   collapse to `InWidthDepthRedNP` without collapsing `Δ_2^P = Θ_2^P`, and unconditionally fail to
   collapse relative to `aw90WidthOracle`.
3. **Sharpness Contrast 3 (`aw90_zero_width_equals_unrelativized`):**
   Zero oracle width (`maxOracleWidth = 0`) erases oracle dependence completely (`eraseZeroOracles`
   has `oracleDepth = 0` and `oracleGateCount = 0`), uniform zero-oracle-width `O(log n)` circuits
   collapse identically to unrelativized deterministic logspace `L`, and no width-`0` circuit can
   detect oracle membership.
4. **Executable `decide` Witnesses (`Section 4`):**
   - `aw90_witness_binary_search_3step_vs_7census`
   - `aw90_witness_rst_3state_determinism`
   - `aw90_witness_circuit_width_depth_4input`
   - `aw90_witness_width_log_vs_full_3bit`
   - `aw90_witness_zero_width_erasure`
-/

set_option autoImplicit false

namespace PNP.AW90

/-! ## Section 1: Sharpness Contrast 1 — Full Width `n + 1` Breaks `L_{RST}^A` Containment -/

/-- Stage `ℓ` of the depth-`0`, linear-width (`w = n + 1`) layered oracle circuit computing
`adaptiveChain`: reads the `ℓ` previously accumulated oracle answers from bus wires `0..ℓ-1`,
issues `chainProg`'s stage-`ℓ` query, and writes the answer onto bus wire `ℓ`. -/
def fullWidthChainLayer (n ℓ : Nat) : WidthLayer (n + 1) where
  askGate := .const true
  queryBits := List.ofFn fun j : Fin (1 + (2 * n + 1 + ℓ)) =>
    if j.val = 0 then .const (decide (ℓ = n))
    else if j.val - 1 < n then .const true
    else if j.val - 1 = n then .const false
    else if j.val - 1 < 2 * n + 1 then .const false
    else .input (j.val - 1 - (2 * n + 1))
  nextBusBits := fun i =>
    if i.val = ℓ then .input (n + 1) else .input i.val
  ask_oracleFree := rfl
  query_oracleFree := by
    intro c hc
    rw [List.mem_ofFn] at hc
    rcases hc with ⟨j, rfl⟩
    split_ifs <;> rfl
  next_oracleFree := by
    intro i
    split_ifs <;> rfl

/-- Every layer of `fullWidthChainLayer` has per-layer circuit depth `0`. -/
theorem fullWidthChainLayer_depth (n ℓ : Nat) :
    (fullWidthChainLayer n ℓ).layerDepth (n + 1) = 0 := by
  unfold WidthLayer.layerDepth fullWidthChainLayer
  dsimp only
  have hq : OracleCircuitW.circuitDepthList (List.ofFn fun j : Fin (1 + (2 * n + 1 + ℓ)) =>
      if j.val = 0 then OracleCircuitW.const (decide (ℓ = n))
      else if j.val - 1 < n then .const true
      else if j.val - 1 = n then .const false
      else if j.val - 1 < 2 * n + 1 then .const false
      else .input (j.val - 1 - (2 * n + 1))) ≤ 0 := by
    apply circuitDepthList_le_of_forall
    intro c hc
    rw [List.mem_ofFn] at hc
    rcases hc with ⟨j, rfl⟩
    split_ifs <;> simp [OracleCircuitW.circuitDepth]
  have hn : OracleCircuitW.circuitDepthList (List.ofFn fun i : Fin (n + 1) =>
      if i.val = ℓ then OracleCircuitW.input (n + 1) else .input i.val) ≤ 0 := by
    apply circuitDepthList_le_of_forall
    intro c hc
    rw [List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    split_ifs <;> simp [OracleCircuitW.circuitDepth]
  have ha : (OracleCircuitW.const true).circuitDepth = 0 := rfl
  omega

/-- Concrete linear-width (`w = n + 1`), linear-stage (`depth = PolyBound.idPlusOne.eval n = n + 1`),
per-layer depth-`0` layered oracle circuit computing `adaptiveChain A` on inputs of length `n`. -/
def fullWidthChainCircuit (n : Nat) :
    LayeredWidthCircuit (n + 1) (PolyBound.idPlusOne.eval n) where
  initBus := 0
  layers := fun ℓ => fullWidthChainLayer n ℓ.val
  outputGate := .input n
  output_oracleFree := rfl

/-- Exact evaluation theorem: `fullWidthChainCircuit x.length` computes `adaptiveChain A x`
for every oracle `A` and every input word `x`. -/
theorem fullWidthChainCircuit_eval (A : Lang) (x : Word) :
    (fullWidthChainCircuit x.length).eval A x = adaptiveChain A x := by
  let n := x.length
  let C := fullWidthChainCircuit n
  have hdepth : PolyBound.idPlusOne.eval n = n + 1 := by
    simp [PolyBound.idPlusOne, PolyBound.eval]
  have hInv : ∀ (t : Nat) (ht : t ≤ PolyBound.idPlusOne.eval n),
      C.runBus A x t ht = natOfBits (chainProg.evalAnswers A x t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [C, fullWidthChainCircuit, LayeredWidthCircuit.runBus, OracleWordProg.evalAnswers,
        natOfBits]
    | succ t ih =>
      intro ht
      have htN : t + 1 ≤ n + 1 := by omega
      have hprev := ih (Nat.le_of_succ_le ht)
      let hist := chainProg.evalAnswers A x t
      have hhistLen : hist.length = t := chainProg.evalAnswers_length A x t
      have hbusEq : C.runBus A x t (Nat.le_of_succ_le ht) = natOfBits hist := hprev
      have hbusLt : natOfBits hist < 2 ^ (n + 1) := by
        have h1 : natOfBits hist < 2 ^ t := hhistLen ▸ natOfBits_lt hist
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      change (fullWidthChainLayer n t).eval (n + 1) A x
        (C.runBus A x t (Nat.le_of_succ_le ht)) = _
      rw [hbusEq]
      unfold WidthLayer.eval fullWidthChainLayer
      dsimp only
      -- Step 1: verify the query word matches `chainProg.makeQuery x hist t`.
      have hqEq : (List.ofFn fun j : Fin (1 + (2 * n + 1 + t)) =>
          if j.val = 0 then OracleCircuitW.const (decide (t = n))
          else if j.val - 1 < n then .const true
          else if j.val - 1 = n then .const false
          else if j.val - 1 < 2 * n + 1 then .const false
          else .input (j.val - 1 - (2 * n + 1))).map
          (fun c => c.eval (fun _ => false) (layerWireWord (n + 1) (natOfBits hist) false x)) =
          chainProg.makeQuery x hist t := by
        rw [chainProg_makeQuery]
        apply List.ext_getElem
        · simp [pairWord_length, hhistLen, n]; omega
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_ofFn]
          cases j with
          | zero => simp [OracleCircuitW.eval, n]
          | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.getElem_cons_succ]
            have hj'Lt : j' < (pairWord (List.replicate n false) hist).length := by
              simp only [List.length_cons] at hj2; exact Nat.lt_of_succ_lt_succ hj2
            have hgetL : (pairWord (List.replicate n false) hist).getD j' false =
                (pairWord (List.replicate n false) hist)[j']'hj'Lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'Lt]; rfl
            rw [← hgetL, getD_pairWord]
            simp only [List.length_replicate]
            by_cases h1 : j' < n
            · simp [h1, OracleCircuitW.eval]
            · simp only [h1, ↓reduceIte]
              by_cases h2 : j' = n
              · simp [h2, OracleCircuitW.eval]
              · simp only [h2, ↓reduceIte]
                by_cases h3 : j' < 2 * n + 1
                · simp only [h3, ↓reduceIte, OracleCircuitW.eval]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
                  split_ifs <;> rfl
                · simp only [h3, ↓reduceIte, OracleCircuitW.eval]
                  have hidxLt : j' - (2 * n + 1) < n + 1 := by
                    simp only [List.length_map, List.length_ofFn] at hj1; omega
                  unfold layerWireWord
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by simp [hidxLt]),
                    ← List.getD_eq_getElem?_getD, bitsOfNat_getD hidxLt, testBit_natOfBits]
      simp only [OracleCircuitW.eval, ↓reduceIte, hqEq]
      -- Step 2: verify the updated bus equals `natOfBits (hist ++ [A q])`.
      let q := chainProg.makeQuery x hist t
      have hlenEA : (chainProg.evalAnswers A x t).length = t := hhistLen
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_natOfBits, testBit_natOfBits]
      by_cases hk : k < n + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk])]
        simp only [Option.getD_some, List.getElem_ofFn]
        have hwire := layerWireWord_decode hbusLt (A q) x
        by_cases hkt : k = t
        · subst hkt
          simp only [↓reduceIte, OracleCircuitW.eval]
          have hans : (layerWireWord (n + 1) (natOfBits hist) (A q) x).getD (n + 1) false = A q :=
            hwire.2.2.1
          rw [show chainProg.makeQuery x hist k = q from rfl, hans]
          simp only [OracleWordProg.evalAnswers]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [hlenEA, q, hist]
        · simp only [hkt, ↓reduceIte, OracleCircuitW.eval]
          unfold layerWireWord
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk]),
            ← List.getD_eq_getElem?_getD, bitsOfNat_getD hk, testBit_natOfBits]
          simp only [OracleWordProg.evalAnswers]
          by_cases hlt : k < t
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          · have hgt : t + 1 ≤ k := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [OracleWordProg.evalAnswers]; omega)]
  change C.eval A x = adaptiveChain A x
  unfold LayeredWidthCircuit.eval adaptiveChain OracleWordProg.eval
  rw [hInv (PolyBound.idPlusOne.eval n) le_rfl]
  dsimp only [C, fullWidthChainCircuit]
  rw [hdepth]
  simp only [OracleCircuitW.eval, chainProg, WordProg.eval, NatExpr.eval]
  unfold layerWireWord
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
    ← List.getD_eq_getElem?_getD, bitsOfNat_getD (Nat.lt_succ_self n), testBit_natOfBits]

/-- Uniform linear-width (`w(n) = n + 1`), constant-depth (`d0 = 0`) `AC0Width` oracle circuit
family computing `adaptiveChain A` on every oracle `A`. -/
def fullWidthChainFamily : AC0Width (fun n => n + 1) :=
  let ellE := NatExpr.unpairL (.var 0)
  let idxE := NatExpr.unpairR (.var 0)
  let jInPair := NatExpr.sub idxE (.const 1)
  let queryBitDesc : LocalExpr :=
    .ite (.eq idxE (.const 0))
      (.eq ellE .inLen)
      (.ite (.le (.add jInPair (.const 1)) .inLen)
        (.const true)
        (.ite (.eq jInPair .inLen)
          (.const false)
          (.ite (.le (.add jInPair (.const 1)) (.add (.mul (.const 2) .inLen) (.const 1)))
            (.const false)
            (.stateBit (.sub jInPair (.add (.mul (.const 2) .inLen) (.const 1)))))))
  let nextBusBitDesc : LocalExpr :=
    .ite (.eq idxE ellE) .ansBit (.stateBit idxE)
  { stageBound := PolyBound.idPlusOne
    constLayerDepth := 0
    circuit := fullWidthChainCircuit
    depth_le := fun n ℓ => by
      have := fullWidthChainLayer_depth n ℓ.val
      dsimp only [fullWidthChainCircuit]
      omega
    initBusDesc := 0
    queryLenDesc := .add (.const 1) (.add (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0))
    askDesc := .const true
    queryBitDesc := queryBitDesc
    nextBusBitDesc := nextBusBitDesc
    outputDesc := .stateBit .inLen
    init_agree := fun _ => rfl
    ask_agree := fun _ _ _ _ => rfl
    query_agree := by
      intro x ℓ bus hbus
      dsimp only [fullWidthChainCircuit, fullWidthChainLayer]
      apply List.ext_getElem
      · simp [NatExpr.eval]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_ofFn]
        dsimp only [queryBitDesc, ellE, idxE, jInPair]
        simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, Nat.unpair_pair]
        by_cases h0 : j = 0
        · simp [h0, OracleCircuitW.eval]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : j - 1 < x.length
          · have hle1 : j - 1 + 1 ≤ x.length := h1
            simp [h1, hle1, OracleCircuitW.eval]
          · have hnle1 : ¬ (j - 1 + 1 ≤ x.length) := by omega
            simp only [h1, hnle1, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : j - 1 = x.length
            · simp [h2, OracleCircuitW.eval]
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : j - 1 < 2 * x.length + 1
              · have hle3 : j - 1 + 1 ≤ 2 * x.length + 1 := h3
                simp [h3, hle3, OracleCircuitW.eval]
              · have hnle3 : ¬ (j - 1 + 1 ≤ 2 * x.length + 1) := by omega
                simp only [h3, hnle3, decide_false, Bool.false_eq_true, ↓reduceIte,
                  OracleCircuitW.eval]
                have hidxLt : j - 1 - (2 * x.length + 1) < x.length + 1 := by
                  simp only [List.length_map, List.length_ofFn] at hj1
                  have hlt := ℓ.isLt
                  simp only [PolyBound.idPlusOne, PolyBound.eval, pow_one, one_mul] at hlt
                  omega
                unfold layerWireWord
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by simp [hidxLt]),
                  ← List.getD_eq_getElem?_getD, bitsOfNat_getD hidxLt]
    next_agree := by
      intro x ℓ bus ans i hbus
      dsimp only [fullWidthChainCircuit, fullWidthChainLayer, nextBusBitDesc, ellE, idxE]
      simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, Nat.unpair_pair]
      have hwire := layerWireWord_decode hbus ans x
      by_cases hi : i.val = ℓ.val
      · simp only [hi, decide_true, ↓reduceIte, OracleCircuitW.eval]
        exact hwire.2.2.1
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, OracleCircuitW.eval]
        unfold layerWireWord
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [i.isLt]),
          ← List.getD_eq_getElem?_getD, bitsOfNat_getD i.isLt]
    output_agree := by
      intro x bus hbus
      dsimp only [fullWidthChainCircuit]
      simp only [OracleCircuitW.eval, LocalExpr.eval, NatExpr.eval]
      unfold layerWireWord
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp),
        ← List.getD_eq_getElem?_getD, bitsOfNat_getD (Nat.lt_succ_self x.length)] }

/-- **Sharpness Contrast 1 (`aw90_full_width_breaks_rst`):**
Relaxing oracle-circuit bus width from `O(log n)` to linear width `w(n) = n + 1` (even while
keeping per-layer depth `0` and uniform `AC0Width` descriptors) strictly breaks `L_{RST}^A`
containment: `fullWidthChainFamily` computes `adaptiveChain aw90WidthOracle` on every input,
yet `adaptiveChain aw90WidthOracle` lies outside `L_{RST}^A`, `AC^0(A)_{O(log n)}`, and
`NC^1(A)_{O(log n)}`. Moreover, for every `LogSpaceOracleProg` `M`, there exists an input length
`n` where the `2 ^ n` distinct full-width terminal queries strictly outnumber `M.rstQueryPool`. -/
theorem aw90_full_width_breaks_rst :
    let A := aw90WidthOracle
    let L := adaptiveChain A
    (∃ F : AC0Width (fun n => n + 1),
      F.constLayerDepth = 0 ∧ ∀ x : Word, (F.circuit x.length).eval A x = L x) ∧
    ¬ InLRST A L ∧
    ¬ InAC0LogWidth A L ∧
    ¬ InNC1LogWidth A L ∧
    (∀ M : LogSpaceOracleProg, ∃ n : Nat,
      (M.rstQueryPool (List.replicate n false)).length < (allWordsOfLen n).length) := by
  intro A L
  have hsep := aw90_width_log_vs_poly_separation
  refine ⟨⟨fullWidthChainFamily, rfl, fun x => fullWidthChainCircuit_eval A x⟩,
    hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, fun M => ?_⟩
  let n := pickDiagLen M.widthBound.powPoly 1
  have hspec := pickDiagLen_spec M.widthBound.powPoly 1
  refine ⟨n, ?_⟩
  have hpool := (M.rstQueryPool_length (List.replicate n false)).2
  rw [List.length_replicate] at hpool
  rw [allWordsOfLen_length]
  exact lt_of_le_of_lt hpool hspec.2

/-! ## Section 2: Sharpness Contrast 2 — Parallel Query Collapse vs Linear Adaptive Obstruction -/

/-- Uniform query-length bound for every query in `P.queryTree x k`. -/
theorem OracleWordProg.queryTree_query_length_le (P : OracleWordProg) (x : Word) (k : Nat) :
    ∀ q ∈ P.queryTree x k, q.length ≤ P.queryLen.valBound.eval (max x.length k) := by
  induction k with
  | zero => intro q hq; cases hq
  | succ k ih =>
    intro q hq
    simp only [OracleWordProg.queryTree, List.mem_append, List.mem_map] at hq
    rcases hq with hprev | ⟨hist, hmem, rfl⟩
    · exact le_trans (ih q hprev) (P.queryLen.valBound.eval_mono (by omega))
    · have hlen : hist.length = k := length_of_mem_allWordsOfLen hmem
      unfold OracleWordProg.makeQuery
      simp only [List.length_ofFn]
      have hctx : ctxSize x hist [k] ≤ max x.length (k + 1) := by
        unfold ctxSize
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max, hlen]
        omega
      exact le_trans (P.queryLen.eval_le_valBound x hist [k])
        (P.queryLen.valBound.eval_mono hctx)

/-- `P^{A[O(log n)]} ⊆ P^A` for every oracle `A`: pad the answer history to `lb.powPoly` queries
and slice back to the first `lb.eval x.length` answers in `finalize`. -/
theorem inPWithLog_subset_inPWith {A L : Lang} (hL : InPWithLog A L) : InPWith A L := by
  rcases hL with ⟨P, lb, hP⟩
  let P' : OracleWordProg :=
    { queryLen := P.queryLen
      queryBit := P.queryBit
      finalize := .subSlice (.const 0) .inLen (.const 0) (.logBound lb .inLen) P.finalize }
  have hTake : ∀ (x : Word) (k r : Nat),
      (P'.evalAnswers A x (k + r)).take k = P.evalAnswers A x k := by
    intro x k r
    have hSame : ∀ t, P'.evalAnswers A x t = P.evalAnswers A x t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp [OracleWordProg.evalAnswers, OracleWordProg.makeQuery, P', ih]
    rw [hSame]
    induction r with
    | zero =>
      simp only [Nat.add_zero]
      have hl : (P.evalAnswers A x k).length = k := P.evalAnswers_length A x k
      conv_lhs => arg 1; rw [← hl]
      exact List.take_length
    | succ r ihr =>
      change ((P.evalAnswers A x (k + r)) ++
          [A (P.makeQuery x (P.evalAnswers A x (k + r)) (k + r))]).take k = _
      rw [List.take_append_of_le_length (by rw [P.evalAnswers_length]; omega)]
      exact ihr
  refine ⟨P', lb.powPoly, fun x => ?_⟩
  have hle : lb.eval x.length ≤ lb.powPoly.eval x.length :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (lb.pow2_le_poly x.length)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  unfold OracleWordProg.eval
  dsimp only [P']
  simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length, hr]
  rw [hTake x (lb.eval x.length) r]
  exact hP x

/-- `P^{NP[O(log n)]} ⊆ P^{NP}` (`Θ_2^P ⊆ Δ_2^P`). -/
theorem inPNPLog_subset_inPNP {L : Lang} (hL : InPNPLog L) : InPNP L := by
  rcases hL with ⟨A, hA, hLog⟩
  exact ⟨A, hA, inPWithLog_subset_inPWith hLog⟩

/-- **Sharpness Contrast 2 (`aw90_binary_search_to_parallel_collapse`):**
1. Any `k` sequential adaptive oracle queries collapse cleanly into `2 ^ k - 1` oracle-independent
   parallel queries of width `≤ P.queryLen.valBound.eval (max x.length k)` determining `P.eval`;
2. Over `NP`, `O(log n)`-query binary search collapses identically to width-bounded parallel
   queries (`InPNPLog L ↔ InPParNP L` and `InWidthDepthRedNP L ↔ InPNPLog L`);
3. Collapsing full linear adaptive `P^{NP}` (`InPNP`) into `InWidthDepthRedNP` implies `Δ_2^P = Θ_2^P`
   (`∀ L, InPNP L ↔ InPNPLog L`);
4. Relative to `aw90WidthOracle`, linear adaptive queries strictly exceed parallel and logarithmic
   adaptive queries (`InPWith A L ∧ ¬ InPParWith A L ∧ ¬ InWidthDepthRed A L ∧ ¬ InPWithLog A L`). -/
theorem aw90_binary_search_to_parallel_collapse :
    (∀ (P : OracleWordProg) (A B : Lang) (x : Word) (k : Nat),
      (P.queryTree x k).length = 2 ^ k - 1 ∧
      (∀ q ∈ P.queryTree x k, q.length ≤ P.queryLen.valBound.eval (max x.length k)) ∧
      ((∀ q ∈ P.queryTree x k, A q = B q) → P.eval A x k = P.eval B x k)) ∧
    (∀ L : Lang, (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L)) ∧
    ((∀ L : Lang, InPNP L → InWidthDepthRedNP L) → (∀ L : Lang, InPNP L ↔ InPNPLog L)) ∧
    (let A := aw90WidthOracle
     let L := adaptiveChain A
     InPWith A L ∧ ¬ InPParWith A L ∧ ¬ InWidthDepthRed A L ∧ ¬ InPWithLog A L) := by
  have hsep := aw90_width_log_vs_poly_separation
  refine ⟨fun P A B x k => ⟨P.queryTree_length x k, P.queryTree_query_length_le x k,
      P.eval_congr A B x k⟩,
    aw90_binary_search_width_depth_char,
    fun hcol L => ⟨fun hL => (aw90_binary_search_width_depth_char L).1.mp (hcol L hL),
      inPNPLog_subset_inPNP⟩,
    ⟨hsep.1, hsep.2.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2.2, hsep.2.2.2.2.2.1⟩⟩

/-! ## Section 3: Sharpness Contrast 3 — Zero Oracle Width Collapses to Unrelativized Classes -/

mutual
  /-- Erasing zero-width oracle gates yields a circuit with `maxOracleWidth = 0`, `oracleDepth = 0`,
  `oracleGateCount = 0`, and identical evaluation under all oracles `A, B`. -/
  theorem OracleCircuitW.eraseZeroOracles_spec :
      (c : OracleCircuitW) → c.maxOracleWidth = 0 →
      c.eraseZeroOracles.maxOracleWidth = 0 ∧
      c.eraseZeroOracles.oracleDepth = 0 ∧
      c.eraseZeroOracles.oracleGateCount = 0 ∧
      ∀ (A B : Lang) (x : Word), c.eraseZeroOracles.eval A x = c.eval B x
    | .const _, _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | .input _, _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | .not c, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := OracleCircuitW.eraseZeroOracles_spec c hw
      exact ⟨h1, h2, h3, fun A B x => by
        simp [OracleCircuitW.eraseZeroOracles, OracleCircuitW.eval, h4 A B x]⟩
    | .and cs, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := OracleCircuitW.eraseZeroOraclesList_spec cs hw
      exact ⟨h1, h2, h3, fun A B x => (h4 A B x).1⟩
    | .or cs, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := OracleCircuitW.eraseZeroOraclesList_spec cs hw
      exact ⟨h1, h2, h3, fun A B x => (h4 A B x).2⟩
    | .oracle [], _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | .oracle (_ :: _), hw => by simp [OracleCircuitW.maxOracleWidth] at hw

  /-- List-level zero-width oracle erasure invariant. -/
  theorem OracleCircuitW.eraseZeroOraclesList_spec :
      (cs : List OracleCircuitW) → OracleCircuitW.maxOracleWidthList cs = 0 →
      OracleCircuitW.maxOracleWidthList (OracleCircuitW.eraseZeroOraclesList cs) = 0 ∧
      OracleCircuitW.oracleDepthList (OracleCircuitW.eraseZeroOraclesList cs) = 0 ∧
      OracleCircuitW.oracleGateCountList (OracleCircuitW.eraseZeroOraclesList cs) = 0 ∧
      ∀ (A B : Lang) (x : Word),
        OracleCircuitW.evalAndList A x (OracleCircuitW.eraseZeroOraclesList cs) =
          OracleCircuitW.evalAndList B x cs ∧
        OracleCircuitW.evalOrList A x (OracleCircuitW.eraseZeroOraclesList cs) =
          OracleCircuitW.evalOrList B x cs
    | [], _ => ⟨rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | c :: cs, hw => by
      simp only [OracleCircuitW.maxOracleWidthList, Nat.max_eq_zero_iff] at hw
      obtain ⟨hc1, hc2, hc3, hc4⟩ := OracleCircuitW.eraseZeroOracles_spec c hw.1
      obtain ⟨hs1, hs2, hs3, hs4⟩ := OracleCircuitW.eraseZeroOraclesList_spec cs hw.2
      refine ⟨by simp [OracleCircuitW.eraseZeroOraclesList, OracleCircuitW.maxOracleWidthList, hc1, hs1],
        by simp [OracleCircuitW.eraseZeroOraclesList, OracleCircuitW.oracleDepthList, hc2, hs2],
        by simp [OracleCircuitW.eraseZeroOraclesList, OracleCircuitW.oracleGateCountList, hc3, hs3],
        fun A B x => ⟨by simp [OracleCircuitW.eraseZeroOraclesList, OracleCircuitW.evalAndList,
            hc4 A B x, (hs4 A B x).1],
          by simp [OracleCircuitW.eraseZeroOraclesList, OracleCircuitW.evalOrList,
            hc4 A B x, (hs4 A B x).2]⟩⟩
end

/-- Uniform `O(log n)`-width `AC^0` oracle circuit class restricted to zero oracle-gate width
(`askDesc = .const false`, so no oracle query is ever activated). -/
def InAC0LogWidthZeroOracle (A : Lang) (L : Lang) : Prop :=
  ∃ (wb : LogBound) (F : AC0Width wb.eval),
    F.askDesc = .const false ∧ ∀ x : Word, (F.circuit x.length).eval A x = L x

/-- Uniform zero-oracle-width `O(log n)` `AC^0` circuits coincide with unrelativized `InL L`. -/
theorem inAC0LogWidthZeroOracle_iff_inL (A L : Lang) :
    InAC0LogWidthZeroOracle A L ↔ InL L := by
  constructor
  · rintro ⟨wb, F, haskF, hF⟩
    let Fnc1 : NC1Width wb.eval :=
      { stageBound := F.stageBound
        logLayerDepth := LogBound.const F.constLayerDepth
        circuit := F.circuit
        depth_le := fun n ℓ => by simpa [LogBound.eval, LogBound.const] using F.depth_le n ℓ
        initBusDesc := F.initBusDesc
        queryLenDesc := F.queryLenDesc
        askDesc := F.askDesc
        queryBitDesc := F.queryBitDesc
        nextBusBitDesc := F.nextBusBitDesc
        outputDesc := F.outputDesc
        init_agree := F.init_agree
        ask_agree := F.ask_agree
        query_agree := F.query_agree
        next_agree := F.next_agree
        output_agree := F.output_agree }
    let M0 := Fnc1.toLogSpaceOracleProg
    let M : LogSpaceOracleProg := { M0 with askQuery := .const false }
    have haskZero : ∀ (x : Word) (st : Nat), M0.askQuery.eval x st false 0 = false := by
      intro x st
      dsimp only [M0, NC1Width.toLogSpaceOracleProg, Fnc1]
      rw [haskF]
      simp [LocalExpr.substAll, LocalExpr.eval]
    have hRunEq : ∀ (x : Word) (t : Nat),
        M.runSteps (fun _ => false) x t = M0.runSteps A x t := by
      intro x t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [LogSpaceOracleProg.runSteps, ih]
        unfold LogSpaceOracleProg.step
        have h1 : M.askQuery.eval x (M0.runSteps A x t) false 0 = false := rfl
        have h2 : M0.askQuery.eval x (M0.runSteps A x t) false 0 = false :=
          haskZero x (M0.runSteps A x t)
        rw [h1, h2]
        rfl
    refine ⟨M, rfl, fun x => ?_⟩
    unfold LogSpaceOracleProg.eval
    rw [hRunEq x (M.stepBound.eval x.length)]
    change M0.eval A x = L x
    rw [Fnc1.toLogSpaceOracleProg_eval A x]
    exact hF x
  · rintro ⟨M, haskM, hM⟩
    let F0 := M.toAC0Width
    let F : AC0Width (M.widthBound.add (LogBound.const 1)).eval :=
      { F0 with
        askDesc := .const false
        ask_agree := fun x ℓ bus hbus => by
          rw [F0.ask_agree x ℓ bus hbus]
          dsimp only [F0, LogSpaceOracleProg.toAC0Width]
          rw [haskM]
          simp [LocalExpr.substAll, LocalExpr.eval] }
    have hEval : ∀ x : Word, (F.circuit x.length).eval A x = L x := by
      intro x
      change (F0.circuit x.length).eval A x = L x
      rw [M.toAC0Width_eval A x]
      have hrun : ∀ t, M.runSteps A x t = M.runSteps (fun _ => false) x t := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [LogSpaceOracleProg.runSteps, ih, LogSpaceOracleProg.step, haskM,
            LocalExpr.eval]
          rfl
      unfold LogSpaceOracleProg.eval
      rw [hrun]
      exact hM x
    exact ⟨M.widthBound.add (LogBound.const 1), F, rfl, hEval⟩

/-- **Sharpness Contrast 3 (`aw90_zero_width_equals_unrelativized`):**
Oracle gates of width `0` erase oracle dependence completely:
1. Every width-`0` `OracleCircuitW` compiles to an oracle-free circuit (`oracleDepth = 0`,
   `oracleGateCount = 0`) invariant across all oracles `A, B`;
2. Uniform zero-oracle-width `O(log n)` `AC^0` circuits collapse identically to unrelativized
   deterministic logspace (`InAC0LogWidthZeroOracle A L ↔ InL L`), independent of `A`;
3. No width-`0` `OracleCircuitW` can decide oracle membership `fun A => A []`. -/
theorem aw90_zero_width_equals_unrelativized :
    (∀ (c : OracleCircuitW), c.maxOracleWidth = 0 →
      c.eraseZeroOracles.oracleDepth = 0 ∧
      c.eraseZeroOracles.oracleGateCount = 0 ∧
      ∀ (A B : Lang) (x : Word), c.eval A x = c.eval B x ∧
        c.eraseZeroOracles.eval A x = c.eval B x) ∧
    (∀ (A L : Lang), InAC0LogWidthZeroOracle A L ↔ InL L) ∧
    (¬ ∃ c : OracleCircuitW, c.maxOracleWidth = 0 ∧ ∀ A : Lang, c.eval A [] = A []) := by
  refine ⟨fun c hw => ?_, inAC0LogWidthZeroOracle_iff_inL, ?_⟩
  · obtain ⟨_, h2, h3, h4⟩ := c.eraseZeroOracles_spec hw
    exact ⟨h2, h3, fun A B x => ⟨c.eval_eq_of_maxOracleWidth_zero hw A B x, h4 A B x⟩⟩
  · rintro ⟨c, hw, hc⟩
    have h0 := hc (fun _ => false)
    have h1 := hc (fun _ => true)
    have heq := c.eval_eq_of_maxOracleWidth_zero hw (fun _ => false) (fun _ => true) []
    rw [h0, h1] at heq
    cases heq

/-! ## Section 4: Executable `decide` Witnesses (`5` Concrete Machine-Checked Witnesses) -/

/-- Witness 1 helper: 7-query parallel response vector with exact count `5`. -/
def witnessParAnswers7 : Word :=
  [true, false, true, true, false, true, true]

/-- Witness 1 helper: monotone census predicate `k ↦ decide (k ≤ 5)` over `[0..7]`. -/
def witnessThreshold5 (k : Nat) : Bool :=
  decide (k ≤ witnessParAnswers7.count true)

/-- **Executable `decide` Witness 1:**
Exact 3-step binary search on `[0..8)` over the 7-query parallel census `witnessParAnswers7`
produces the exact trace `[(4, true), (6, false), (5, true)]`, converges to `5 = count true`,
and matches the 3-bit MSB-first binary reconstruction `natOfBits [true, false, true] = 5`. -/
theorem aw90_witness_binary_search_3step_vs_7census :
    witnessParAnswers7.length = 7 ∧
    witnessParAnswers7.count true = 5 ∧
    binSearchLo witnessThreshold5 0 8 3 = 5 ∧
    binSearchTrace witnessThreshold5 0 8 3 = [(4, true), (6, false), (5, true)] ∧
    (binSearchTrace witnessThreshold5 0 8 3).length = 3 ∧
    natOfBits [true, false, true] = 5 := by
  decide

/-- Witness 2 helper: concrete 3-state (`width = 2`) Ruzzo–Simon–Tompa logspace oracle program
cycling through states `0 → 1 → 2` and writing deterministic queries `[state.testBit 0, x[0]]`. -/
def rstWitnessProg : LogSpaceOracleProg where
  widthBound := LogBound.const 2
  stepBound := PolyBound.const 3
  initState := 0
  queryLen := .const 2
  askQuery := .le (.var 1) (.const 2)
  queryBit := .ite (.eq (.var 0) (.const 0)) (.stateBit (.const 0)) (.inBit (.const 0))
  nextStateBit :=
    .ite (.eq (.var 0) (.const 0))
      (.ite .ansBit (.not (.stateBit (.const 0))) (.stateBit (.const 0)))
      (.ite .ansBit (.const true) (.stateBit (.const 1)))
  acceptProg := .stateBit (.const 1)

/-- Witness 2 oracle `A₁`: accepts words whose first bit is `false`. -/
def rstOracleA1 : Lang
  | false :: _ => true
  | _ => false

/-- Witness 2 oracle `A₂`: agrees with `rstOracleA1` on all length-`2` words, differs at length `3`. -/
def rstOracleA2 : Lang
  | [false, _] => true
  | [true, true, true] => true
  | _ => false

/-- Witness 2 oracle `A₃`: differs from `rstOracleA1` inside `rstQueryPool` (always `false`). -/
def rstOracleA3 : Lang := fun _ => false

/-- **Executable `decide` Witness 2:**
Exact RST deterministic query-generation check on `rstWitnessProg` over a 3-state logspace tape:
both `askQuery` and `queryBit` are syntactically `isQueryIndependent`, `rstQueryPool` has size `4`,
`rstOracleA1` and `rstOracleA2` agree on `rstQueryPool` and produce identical trajectories & output,
while `rstOracleA3` diverges. -/
theorem aw90_witness_rst_3state_determinism :
    rstWitnessProg.askQuery.isQueryIndependent = true ∧
    rstWitnessProg.queryBit.isQueryIndependent = true ∧
    (rstWitnessProg.rstQueryPool [true, false, true]).length = 4 ∧
    rstWitnessProg.rstQueryPool [true, false, true] =
      [[false, true], [true, true], [false, true], [true, true]] ∧
    rstWitnessProg.eval rstOracleA1 [true, false, true] = true ∧
    rstWitnessProg.eval rstOracleA2 [true, false, true] = true ∧
    rstWitnessProg.eval rstOracleA3 [true, false, true] = false := by
  decide

/-- Witness 3 helper: concrete 4-input threshold-indexed oracle circuit whose width-`4` oracle gate
receives `[x₀, ¬x₁, x₂ ∧ x₃, x₀ ∨ x₂]`. -/
def thresholdOracleGate4 : OracleCircuitW :=
  .oracle [.input 0, .not (.input 1), .and [.input 2, .input 3], .or [.input 0, .input 2]]

/-- Witness 3 helper: 2-of-4 threshold oracle `q ↦ decide (2 ≤ q.count true)`. -/
def thresh2Oracle : Lang := fun q => decide (2 ≤ q.count true)

/-- **Executable `decide` Witness 3:**
Exact oracle-circuit width (`4`), circuit depth (`2`), oracle depth (`1`), active oracle gate count
(`1`), and evaluation on 4-bit inputs for `thresholdOracleGate4`. -/
theorem aw90_witness_circuit_width_depth_4input :
    thresholdOracleGate4.maxOracleWidth = 4 ∧
    thresholdOracleGate4.circuitDepth = 2 ∧
    thresholdOracleGate4.oracleDepth = 1 ∧
    thresholdOracleGate4.oracleGateCount = 1 ∧
    thresholdOracleGate4.eval thresh2Oracle [true, false, true, false] = true ∧
    thresholdOracleGate4.eval thresh2Oracle [false, true, false, false] = false ∧
    (thresholdOracleGate4.querySet thresh2Oracle [true, false, true, false]).length = 1 ∧
    ((thresholdOracleGate4.querySet thresh2Oracle [true, false, true, false]).getD 0 []).length = 4 := by
  decide

/-- Witness 4 helper: concrete 3-bit pointer-chasing oracle following path `[true, false, true]`
and returning `true` on its terminal leaf. -/
def witnessChainOracle3 : Lang := fun q =>
  let x := [false, false, false]
  let h := [true, false, true]
  if q = false :: pairWord x [] then true
  else if q = false :: pairWord x [true] then false
  else if q = false :: pairWord x [true, false] then true
  else if q = true :: pairWord x h then true
  else false

/-- Witness 4 helper: width-`1` (`≤ ⌊log₂ 3⌋ = 1`), 2-stage layered oracle circuit on `{0, 1}^3`
whose query pool has size `2 * 2^1 = 4 < 8 = 2^3`. -/
def logWidthCircuit3 : LayeredWidthCircuit 1 2 where
  initBus := 0
  layers := fun ℓ =>
    { askGate := .const true
      queryBits := [.const true, .const (decide (ℓ.val = 1)), .input 0]
      nextBusBits := fun _ => .input 1
      ask_oracleFree := rfl
      query_oracleFree := by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> rfl
      next_oracleFree := fun _ => rfl }
  outputGate := .input 0
  output_oracleFree := rfl

/-- **Executable `decide` Witness 4:**
Exact `O(log n)`-width vs linear-width separation witness on `{0, 1}^3`:
`fullWidthChainCircuit 3` (bus width `4`, depth `4`) matches `adaptiveChain witnessChainOracle3`
(`true`), while the width-`1` circuit `logWidthCircuit3` has query-pool size `4 < 8 = 2^3`,
misses the terminal query `true :: pairWord [false, false, false] [true, false, true]`, and outputs
`false`. -/
theorem aw90_witness_width_log_vs_full_3bit :
    (allWordsOfLen 3).length = 8 ∧
    (fullWidthChainCircuit 3).eval witnessChainOracle3 [false, false, false] = true ∧
    adaptiveChain witnessChainOracle3 [false, false, false] = true ∧
    (logWidthCircuit3.queryPool [false, false, false]).length = 4 ∧
    (logWidthCircuit3.queryPool [false, false, false]).length < (allWordsOfLen 3).length ∧
    decide ((true :: pairWord [false, false, false] [true, false, true]) ∈
      logWidthCircuit3.queryPool [false, false, false]) = false ∧
    logWidthCircuit3.eval witnessChainOracle3 [false, false, false] = false := by
  decide

/-- Witness 5 helper: width-`0` oracle circuit containing an inactive `.oracle []` gate. -/
def zeroWidthCircuitWitness : OracleCircuitW :=
  .or [.oracle [], .and [.input 0, .not (.input 1)]]

/-- **Executable `decide` Witness 5:**
Concrete zero-width oracle circuit erasure check: `zeroWidthCircuitWitness` has
`maxOracleWidth = 0`, evaluates identically under constant-`false` and constant-`true` oracles,
and agrees with `eraseZeroOracles`. -/
theorem aw90_witness_zero_width_erasure :
    zeroWidthCircuitWitness.maxOracleWidth = 0 ∧
    zeroWidthCircuitWitness.eraseZeroOracles.oracleDepth = 0 ∧
    zeroWidthCircuitWitness.eval (fun _ => false) [true, false] = true ∧
    zeroWidthCircuitWitness.eval (fun _ => true) [true, false] = true ∧
    zeroWidthCircuitWitness.eraseZeroOracles.eval (fun _ => true) [true, false] = true := by
  decide

end PNP.AW90
