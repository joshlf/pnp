/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.KW98LearnerAndCollapseTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Köbler–Watanabe (1998) Sparse-Oracle Collapse & Unified Complexity Atlas

Completes the sparse-oracle Turing-reduction corollary and unified repository atlas for
Johannes Köbler and Osamu Watanabe (1998), *"New Collapse Consequences of `NP` Having Small
Circuits"*, *SIAM Journal on Computing* **27**(3):632–646 (`doi:10.1137/s0097539795296206`;
preliminary version *22nd ICALP '95*, LNCS 944, pp. 196–207, `doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Section 3 (Flagship Theorem 2 — `SAT ≤_T^p SPARSE ⇒ PH = ZPP^{NP}`):** Compiles any
   polynomial-time Turing reduction to a sparse oracle into non-uniform polynomial-size circuits
   (`polyTuringRed_sparse_implies_inPPoly`) via `compilePolyProg` and `emitEqBits`, deducing
   `kw98_sparse_turing_implies_ph_eq_zppnp`.
2. **Section 4 (Master Theorem & Five Public Bridges):** Bundles both flagship theorems with the
   three executable sharpness witnesses (`kw98_ph_collapse_and_sharpness_master`) and bridges to
   `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`, `PNP.CKSAPTimeEqPSPACETheorem`,
   `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`
   (`zppnp_collapse_kobler_watanabe98_atlas`).
-/

namespace PNP.KW98

open Classical in
attribute [local instance] Classical.propDecidable

/-- Local `getD` reduction for in-bounds indices. -/
private theorem kw98p_getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-! ## Section 3: Flagship Theorem 2 (`SAT ≤_T^p SPARSE ⇒ PH = ZPP^{NP}`)

Any language `A` polynomial-time Turing reducible to a sparse oracle `B` admits polynomial-size
non-uniform circuits: hardwire the `≤ p(qLen(n))` positive strings of `B` at length `qLen(n)` via
`emitEqBits` + OR-folding, and unroll the `queryCount(n)` adaptive steps of `oracleLoopAux` via
`compilePolyProg`. Composing with `kw98_sat_in_ppoly_implies_ph_eq_zppnp` yields
`SAT ≤_T^p SPARSE ⇒ PH = ZPP^{NP}`. -/

/-- A language `S` is sparse (`SPARSE`) if the number of `n`-bit positive instances is bounded by
a polynomial `p(n)`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat,
    (Finset.univ.filter fun w : BinVec n => S (List.ofFn w) = true).card ≤ p.eval n

/-- Helper folding `emitEqBits` equality checks with `Gate.or` over a list of positive strings. -/
private def emitSparseOracleAux {inBits : Nat} (gs : List (Gate inBits)) (acc : Nat)
    (qWs : List Nat) : List Word → List (Gate inBits) × Nat
  | [] => (gs, acc)
  | w :: ws =>
    let (gs1, eqW) := emitEqBits gs qWs w
    let (gs2, acc') := addGate gs1 (.or acc eqW)
    emitSparseOracleAux gs2 acc' qWs ws

/-- Emits a circuit gadget deciding membership of the wire vector `qWs` in an explicit finite list
`posWords` of equal-length words. -/
def emitSparseOracle {inBits : Nat} (gs : List (Gate inBits)) (qWs : List Nat)
    (posWords : List Word) : List (Gate inBits) × Nat :=
  let (gs0, fW) := addGate gs (.const false)
  emitSparseOracleAux gs0 fW qWs posWords

/-- Correctness and linear-in-`|posWords|` gate bound for `emitSparseOracle`. -/
theorem emitSparseOracle_spec {inBits : Nat} (gs : List (Gate inBits)) (qWs : List Nat)
    (posWords : List Word) (hLens : ∀ u ∈ posWords, u.length = qWs.length)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ qWs, w < gs.length) :
    let r := emitSparseOracle gs qWs posWords
    (∃ ext, r.1 = gs ++ ext) ∧
    GatesWellFormed 0 r.1 ∧
    r.1.length ≤ gs.length + 1 + posWords.length * (2 + 2 * qWs.length) ∧
    r.2 < r.1.length ∧
    ∀ x vals, WiresAgree gs x qWs vals →
      (evalGatesAux x [] r.1).getD r.2 false = decide (vals ∈ posWords) := by
  have hAux : ∀ (ws : List Word) (cur : List (Gate inBits)) (acc : Nat),
      (∀ u ∈ ws, u.length = qWs.length) →
      GatesWellFormed 0 cur → acc < cur.length → (∀ w ∈ qWs, w < cur.length) →
      let r := emitSparseOracleAux cur acc qWs ws
      (∃ ext, r.1 = cur ++ ext) ∧
      GatesWellFormed 0 r.1 ∧
      r.1.length ≤ cur.length + ws.length * (2 + 2 * qWs.length) ∧
      r.2 < r.1.length ∧
      ∀ x vals, WiresAgree cur x qWs vals →
        (evalGatesAux x [] r.1).getD r.2 false =
          ((evalGatesAux x [] cur).getD acc false || decide (vals ∈ ws)) := by
    intro ws; induction ws with
    | nil =>
      intro cur acc _ hwfC hacc _
      refine ⟨⟨[], by simp [emitSparseOracleAux]⟩, hwfC, by simp [emitSparseOracleAux], hacc,
        fun x vals _ => by simp [emitSparseOracleAux]⟩
    | cons u us ih =>
      intro cur acc hL hwfC hacc hbC
      have huL : u.length = qWs.length := hL u (List.mem_cons_self ..)
      set r1 := emitEqBits cur qWs u
      obtain ⟨⟨ext1, hEq1⟩, hwf1, hlen1, heqLt, hEqEv⟩ := emitEqBits_spec cur qWs u huL hwfC hbC
      have hacc1 : acc < r1.1.length := by rw [hEq1, List.length_append]; omega
      have hwf2 : GatesWellFormed 0 (r1.1 ++ [.or acc r1.2]) :=
        gatesWellFormed_snoc hwf1 ⟨hacc1, heqLt⟩
      have hRec := ih (r1.1 ++ [.or acc r1.2]) r1.1.length
        (fun v hv => hL v (List.mem_cons_of_mem u hv)) hwf2 (by simp)
        (fun w hw => by rw [List.length_append, hEq1, List.length_append]; have := hbC w hw; omega)
      obtain ⟨⟨ext2, hEq2⟩, hwfF, hlenF, hltF, hEvF⟩ := hRec
      refine ⟨⟨ext1 ++ [.or acc r1.2] ++ ext2, by
          simp only [emitSparseOracleAux, addGate, List.append_assoc] at hEq2 ⊢
          rw [hEq2, hEq1, List.append_assoc]⟩,
        hwfF, ?_, hltF, fun x vals hAg => ?_⟩
      · simp only [emitSparseOracleAux, addGate, List.length_cons] at hlenF ⊢
        simp only [List.length_append, List.length_singleton] at hlenF
        change r1.1.length ≤ cur.length + 1 + 2 * qWs.length at hlen1
        change (emitSparseOracleAux (r1.1 ++ [.or acc r1.2]) r1.1.length qWs us).1.length ≤ _
        have hmul : (us.length + 1) * (2 + 2 * qWs.length) =
            (2 + 2 * qWs.length) + us.length * (2 + 2 * qWs.length) := by ring
        omega
      · simp only [emitSparseOracleAux, addGate]
        have hAg2 : WiresAgree (r1.1 ++ [.or acc r1.2]) x qWs vals := by
          rw [hEq1, List.append_assoc]; exact wiresAgree_append hAg
        rw [hEvF x vals hAg2, evalGatesAux_snoc_last]
        simp only [Gate.eval]
        rw [hEq1, evalGatesAux_append_getD_lt x cur ext1 hacc, ← hEq1, hEqEv x vals hAg]
        have hOrD : (decide (vals = u) || decide (vals ∈ us)) = decide (vals ∈ u :: us) := by
          apply Bool.eq_iff_iff.mpr; simp [List.mem_cons]
        rw [Bool.or_assoc, hOrD]
  have hwf0 : GatesWellFormed 0 (gs ++ [.const false]) := gatesWellFormed_snoc hwf trivial
  have hRes := hAux posWords (gs ++ [.const false]) gs.length hLens hwf0 (by simp)
    (fun w hw => by simp only [List.length_append, List.length_singleton]; have := hb w hw; omega)
  obtain ⟨⟨ext, hEq⟩, hwfF, hlenF, hltF, hEvF⟩ := hRes
  refine ⟨⟨[.const false] ++ ext, by simpa [emitSparseOracle, addGate, List.append_assoc] using hEq⟩,
    hwfF, by simpa [emitSparseOracle, addGate] using hlenF, hltF, fun x vals hAg => ?_⟩
  simp only [emitSparseOracle, addGate]
  rw [hEvF x vals (wiresAgree_append hAg), evalGatesAux_snoc_last]
  simp [Gate.eval]

/-- Unrolls `k` adaptive iterations of `oracleLoopAux M B n` into a fan-in-2 Boolean circuit
using `compilePolyProg` and the hardwired sparse-oracle lookup `emitSparseOracle`. -/
private def compileOracleLoop {inBits : Nat} (M : OracleProg) (n : Nat) (posWords : List Word)
    (xWs : List Nat) : Nat → List (Gate inBits) → List Nat → List (Gate inBits) × List Nat
  | 0, gs, sWs => (gs, sWs)
  | k + 1, gs, sWs =>
    let (gs1, qRaw) := compilePolyProg M.queryProg n (xWs ++ sWs) gs
    let (gs2, qWs) := emitSlicePad gs1 qRaw 0 (M.queryLen.eval n)
    let (gs3, ansW) := emitSparseOracle gs2 qWs posWords
    let (gs4, sRaw) := compilePolyProg M.stepProg n (xWs ++ sWs ++ [ansW]) gs3
    let (gs5, sWs') := emitSlicePad gs4 sRaw 0 (M.stateLen.eval n)
    compileOracleLoop M n posWords xWs k gs5 sWs'

/-- **Sparse-Oracle Circuit Compilation (`polyTuringRed_sparse_implies_inPPoly`):**
Any language `A` polynomial-time Turing reducible to a sparse oracle `B` lies in `InPPoly`. -/
theorem polyTuringRed_sparse_implies_inPPoly (A B : Lang)
    (hRed : PolyTuringRed A B) (hSp : IsSparse B) : InPPoly A := by
  rcases hRed with ⟨M, hM⟩
  rcases hSp with ⟨p, hp⟩
  let qLenE := M.queryLen
  let sLenE := M.stateLen
  let pE := p.toPolyExpr.subst qLenE
  let qsInE := PolyExpr.add .varN sLenE
  let stepInE := PolyExpr.add qsInE (.const 1)
  let initSizeE := PolyExpr.add (M.initProg.circSizeExpr .varN .varN) (.const 1)
  let oracleSizeE := PolyExpr.add (.const 1)
    (.mul pE (.add (.const 2) (.mul (.const 2) qLenE)))
  let oneStepE := PolyExpr.add (M.queryProg.circSizeExpr .varN qsInE)
    (.add (.const 1) (.add oracleSizeE
      (.add (M.stepProg.circSizeExpr .varN stepInE) (.const 1))))
  let outSizeE := PolyExpr.add (M.outProg.circSizeExpr .varN qsInE) (.const 1)
  let totalE := PolyExpr.add .varN
    (.add initSizeE (.add (.mul M.queryCount oneStepE) outSizeE))
  refine ⟨totalE.toPolyBound, fun n => ?_⟩
  let qL := qLenE.eval n
  let sL := sLenE.eval n
  let posFin : Finset (BinVec qL) := Finset.univ.filter fun w => B (List.ofFn w) = true
  let posWords : List Word := posFin.toList.map List.ofFn
  have hPosLen : posWords.length ≤ pE.eval n := by
    simp only [posWords, List.length_map, Finset.length_toList, pE, PolyExpr.eval_subst,
      PolyBound.eval_toPolyExpr]
    exact hp qL
  have hPosWordsLen : ∀ u ∈ posWords, u.length = qL := by
    intro u hu; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu; exact List.length_ofFn
  have hPosIff : ∀ q : Word, q.length = qL → decide (q ∈ posWords) = B q := by
    intro q hq
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, posWords, List.mem_map, Finset.mem_toList, posFin,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hB; exact ⟨wordToBinVec qL q, by rwa [list_ofFn_wordToBinVec_eq hq],
        list_ofFn_wordToBinVec_eq hq⟩
  -- Build input wires, initial state, unrolled oracle loop, and output head wire:
  let rIn := emitInputWires n
  have hInSpec := emitInputWires_spec n
  have hInLen : rIn.1.length = n := hInSpec.2.1
  have hInW : ∀ w ∈ rIn.2, w < rIn.1.length := hInSpec.2.2.1
  let rInitRaw := compilePolyProg M.initProg n rIn.2 rIn.1
  obtain ⟨⟨eIR, hEIR⟩, hwfIR, hLIR, hAgIR⟩ :=
    compilePolyProg_spec M.initProg .varN .varN n rIn.2 rIn.1
      hInSpec.1 hInSpec.2.2.1 (by simp [rIn, emitInputWires, PolyExpr.eval])
  change rInitRaw.1 = rIn.1 ++ eIR at hEIR
  change GatesWellFormed 0 rInitRaw.1 at hwfIR
  change rInitRaw.1.length ≤ rIn.1.length + (M.initProg.circSizeExpr .varN .varN).eval n at hLIR
  change ∀ x vals, WiresAgree rIn.1 x rIn.2 vals →
    WiresAgree rInitRaw.1 x rInitRaw.2 (M.initProg.eval n vals) at hAgIR
  let rInit := emitSlicePad rInitRaw.1 rInitRaw.2 0 sL
  obtain ⟨⟨eIS, hEIS⟩, hwfIS, hLIS, hAgIS⟩ := emitSlicePad_spec rInitRaw.1 rInitRaw.2 0 sL hwfIR
    (fun w hw => (hAgIR (fun _ => false) (List.ofFn fun _ => false)
      (hInSpec.2.2.2 _)).2.1 w hw)
  change rInit.1 = rInitRaw.1 ++ eIS at hEIS
  change GatesWellFormed 0 rInit.1 at hwfIS
  change rInit.1.length = rInitRaw.1.length + 1 at hLIS
  change ∀ x vals, WiresAgree rInitRaw.1 x rInitRaw.2 vals →
    WiresAgree rInit.1 x rInit.2 (slicePad vals 0 sL) at hAgIS
  have hSelfAg : ∀ (gs : List (Gate n)) (ws : List Nat),
      (∀ w ∈ ws, w < gs.length) →
      WiresAgree gs (fun _ => false) ws
        (ws.map fun w => (evalGatesAux (fun _ => false) [] gs).getD w false) := fun gs ws hb =>
    ⟨by simp, hb, fun i hi => by
      have hR := kw98p_getD_lt (ws.map fun w => (evalGatesAux (fun _ => false) [] gs).getD w false)
        false (i := i) (by simp [hi])
      rw [hR, List.getElem_map]⟩
  have hAppAg : ∀ (gs : List (Gate n)) (x : BinVec n) (w1 w2 : List Nat) (v1 v2 : Word),
      WiresAgree gs x w1 v1 → WiresAgree gs x w2 v2 →
      WiresAgree gs x (w1 ++ w2) (v1 ++ v2) := by
    intro gs x w1 w2 v1 v2 h1 h2
    have hL1 := h1.1; have hL2 := h2.1
    refine ⟨by simp [hL1, hL2], fun w hw => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.mp hw with ha | hb
      · exact h1.2.1 w ha
      · exact h2.2.1 w hb
    · by_cases hlt : i < w1.length
      · rw [List.getElem_append_left hlt, h1.2.2 i hlt,
          kw98p_getD_lt v1 false (by omega), kw98p_getD_lt (v1 ++ v2) false (by simp; omega),
          List.getElem_append_left (by omega)]
      · have hge : w1.length ≤ i := Nat.le_of_not_lt hlt
        have hi2 : i - w1.length < w2.length := by simp at hi; omega
        rw [List.getElem_append_right hge, h2.2.2 (i - w1.length) hi2,
          kw98p_getD_lt v2 false (by omega), kw98p_getD_lt (v1 ++ v2) false (by simp; omega),
          List.getElem_append_right (by omega)]
        simp [hL1]
  -- Loop invariant for `compileOracleLoop`:
  have hLoopSpec : ∀ (k : Nat) (gs : List (Gate n)) (sWs : List Nat),
      GatesWellFormed 0 gs →
      (∀ w ∈ rIn.2, w < gs.length) →
      (∀ w ∈ sWs, w < gs.length) →
      sWs.length = sL →
      let r := compileOracleLoop M n posWords rIn.2 k gs sWs
      (∃ ext, r.1 = gs ++ ext) ∧
      GatesWellFormed 0 r.1 ∧
      r.1.length ≤ gs.length + k * oneStepE.eval n ∧
      (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ (x : BinVec n) (s : Word),
        WiresAgree gs x rIn.2 (List.ofFn x) →
        WiresAgree gs x sWs s →
        WiresAgree r.1 x r.2 (oracleLoopAux M B n (List.ofFn x) k s) := by
    intro k; induction k with
    | zero =>
      intro gs sWs hwf hxb hsb _
      exact ⟨⟨[], by simp [compileOracleLoop]⟩, hwf, by simp [compileOracleLoop], hsb,
        fun _ _ _ hsAg => hsAg⟩
    | succ k ih =>
      intro gs sWs hwf hxb hsb hsLen
      have hxLen : rIn.2.length = n := by simp [rIn, emitInputWires]
      have hxsb : ∀ w ∈ rIn.2 ++ sWs, w < gs.length := fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact hxb w h1
        · exact hsb w h2
      have hxsL : (rIn.2 ++ sWs).length ≤ qsInE.eval n := by
        simp [qsInE, PolyExpr.eval, hxLen, hsLen, sL]
      set r1 := compilePolyProg M.queryProg n (rIn.2 ++ sWs) gs
      obtain ⟨⟨e1, hE1⟩, hwf1, hL1, hAg1⟩ :=
        compilePolyProg_spec M.queryProg .varN qsInE n (rIn.2 ++ sWs) gs hwf hxsb hxsL
      change r1.1 = gs ++ e1 at hE1
      change GatesWellFormed 0 r1.1 at hwf1
      change r1.1.length ≤ gs.length + (M.queryProg.circSizeExpr .varN qsInE).eval n at hL1
      change ∀ x vals, WiresAgree gs x (rIn.2 ++ sWs) vals →
        WiresAgree r1.1 x r1.2 (M.queryProg.eval n vals) at hAg1
      have hqRawB : ∀ w ∈ r1.2, w < r1.1.length :=
        (hAg1 _ _ (hSelfAg gs (rIn.2 ++ sWs) hxsb)).2.1
      set r2 := emitSlicePad r1.1 r1.2 0 qL
      obtain ⟨⟨e2, hE2⟩, hwf2, hL2, hAg2⟩ := emitSlicePad_spec r1.1 r1.2 0 qL hwf1 hqRawB
      change r2.1.length = r1.1.length + 1 at hL2
      have hqWsB : ∀ w ∈ r2.2, w < r2.1.length :=
        (hAg2 _ _ (hSelfAg r1.1 r1.2 hqRawB)).2.1
      have hqWsL : r2.2.length = qL := (hAg2 _ _ (hSelfAg r1.1 r1.2 hqRawB)).1.trans (slicePad_length ..)
      set r3 := emitSparseOracle r2.1 r2.2 posWords
      obtain ⟨⟨e3, hE3⟩, hwf3, hL3, hAnsLt, hAg3⟩ := emitSparseOracle_spec r2.1 r2.2 posWords
        (fun u hu => (hPosWordsLen u hu).trans hqWsL.symm) hwf2 hqWsB
      change r3.1.length ≤ r2.1.length + 1 + posWords.length * (2 + 2 * r2.2.length) at hL3
      have hLenGe3 : gs.length ≤ r3.1.length := by
        rw [hE3, hE2, hE1]; simp only [List.length_append]; omega
      have hxsab : ∀ w ∈ rIn.2 ++ sWs ++ [r3.2], w < r3.1.length := fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact lt_of_lt_of_le (hxsb w h1) hLenGe3
        · rw [List.mem_singleton.mp h2]; exact hAnsLt
      have hxsaL : (rIn.2 ++ sWs ++ [r3.2]).length ≤ stepInE.eval n := by
        simp [stepInE, qsInE, PolyExpr.eval, hxLen, hsLen, sL]; omega
      set r4 := compilePolyProg M.stepProg n (rIn.2 ++ sWs ++ [r3.2]) r3.1
      obtain ⟨⟨e4, hE4⟩, hwf4, hL4, hAg4⟩ :=
        compilePolyProg_spec M.stepProg .varN stepInE n (rIn.2 ++ sWs ++ [r3.2]) r3.1 hwf3 hxsab hxsaL
      change r4.1 = r3.1 ++ e4 at hE4
      change GatesWellFormed 0 r4.1 at hwf4
      change r4.1.length ≤ r3.1.length + (M.stepProg.circSizeExpr .varN stepInE).eval n at hL4
      change ∀ x vals, WiresAgree r3.1 x (rIn.2 ++ sWs ++ [r3.2]) vals →
        WiresAgree r4.1 x r4.2 (M.stepProg.eval n vals) at hAg4
      have hsRawB : ∀ w ∈ r4.2, w < r4.1.length :=
        (hAg4 _ _ (hSelfAg r3.1 _ hxsab)).2.1
      set r5 := emitSlicePad r4.1 r4.2 0 sL
      obtain ⟨⟨e5, hE5⟩, hwf5, hL5, hAg5⟩ := emitSlicePad_spec r4.1 r4.2 0 sL hwf4 hsRawB
      change r5.1.length = r4.1.length + 1 at hL5
      have hs5B : ∀ w ∈ r5.2, w < r5.1.length := (hAg5 _ _ (hSelfAg r4.1 r4.2 hsRawB)).2.1
      have hs5L : r5.2.length = sL := (hAg5 _ _ (hSelfAg r4.1 r4.2 hsRawB)).1.trans (slicePad_length ..)
      have hLenGe5 : gs.length ≤ r5.1.length := by
        rw [hE5, hE4]; simp only [List.length_append]; omega
      obtain ⟨⟨eRec, hERec⟩, hwfF, hLF, hBndF, hAgF⟩ := ih r5.1 r5.2 hwf5
        (fun w hw => lt_of_lt_of_le (hxb w hw) hLenGe5) hs5B hs5L
      have hExt5 : r5.1 = gs ++ (e1 ++ e2 ++ e3 ++ e4 ++ e5) := by
        rw [hE5, hE4, hE3, hE2, hE1]; simp [List.append_assoc]
      refine ⟨⟨(e1 ++ e2 ++ e3 ++ e4 ++ e5) ++ eRec, by
          simp only [compileOracleLoop]; rw [hERec, hExt5, List.append_assoc]⟩,
        hwfF, ?_, hBndF, fun x s hxAg hsAg => ?_⟩
      · have hOrB : posWords.length * (2 + 2 * qL) ≤ pE.eval n * (2 + 2 * qL) :=
          Nat.mul_le_mul_right _ hPosLen
        have hStepB : r5.1.length ≤ gs.length + oneStepE.eval n := by
          simp only [oneStepE, oracleSizeE, PolyExpr.eval]
          change r5.1.length ≤ gs.length + ((M.queryProg.circSizeExpr .varN qsInE).eval n +
            (1 + (1 + pE.eval n * (2 + 2 * qL) +
              ((M.stepProg.circSizeExpr .varN stepInE).eval n + 1))))
          rw [hqWsL] at hL3; omega
        have hmul : (k + 1) * oneStepE.eval n = oneStepE.eval n + k * oneStepE.eval n := by ring
        change (compileOracleLoop M n posWords rIn.2 k r5.1 r5.2).1.length ≤ _
        omega
      · simp only [compileOracleLoop, oracleLoopAux]
        have h1Ag := hAg1 x (List.ofFn x ++ s) (hAppAg gs x _ _ _ _ hxAg hsAg)
        have h2Ag := hAg2 x _ h1Ag
        have h3Ans := hAg3 x _ h2Ag
        have hBans : (evalGatesAux x [] r3.1).getD r3.2 false =
            B (slicePad (M.queryProg.eval n (List.ofFn x ++ s)) 0 qL) := by
          rw [h3Ans, hPosIff _ (slicePad_length ..)]
        have hAnsAg : WiresAgree r3.1 x [r3.2]
            [B (slicePad (M.queryProg.eval n (List.ofFn x ++ s)) 0 qL)] :=
          ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; exact hAnsLt,
            fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simpa using hBans⟩
        have hExt3 : r3.1 = gs ++ (e1 ++ e2 ++ e3) := by
          rw [hE3, hE2, hE1]; simp [List.append_assoc]
        have hIn3 : WiresAgree r3.1 x (rIn.2 ++ sWs) (List.ofFn x ++ s) := by
          rw [hExt3]; exact wiresAgree_append (hAppAg gs x _ _ _ _ hxAg hsAg)
        have h4Ag := hAg4 x _ (hAppAg r3.1 x _ _ _ _ hIn3 hAnsAg)
        have h5Ag := hAg5 x _ h4Ag
        have hx5Ag : WiresAgree r5.1 x rIn.2 (List.ofFn x) := by
          rw [hExt5]; exact wiresAgree_append hxAg
        exact hAgF x _ hx5Ag h5Ag
  -- Combine `rIn`, `rInit`, `rLoop`, and `M.outProg` + head extraction:
  have hInitRawB : ∀ w ∈ rInitRaw.2, w < rInitRaw.1.length :=
    (hAgIR (fun _ => false) _ (hInSpec.2.2.2 _)).2.1
  have hInitB : ∀ w ∈ rInit.2, w < rInit.1.length :=
    (hAgIS (fun _ => false) _ (hSelfAg rInitRaw.1 rInitRaw.2 hInitRawB)).2.1
  have hInitL : rInit.2.length = sL :=
    (hAgIS (fun _ => false) _ (hSelfAg rInitRaw.1 rInitRaw.2 hInitRawB)).1.trans (slicePad_length ..)
  have hInInitB : ∀ w ∈ rIn.2, w < rInit.1.length := fun w hw => by
    rw [hEIS, hEIR]; simp only [List.length_append]; have := hInW w hw; omega
  set rLoop := compileOracleLoop M n posWords rIn.2 (M.queryCount.eval n) rInit.1 rInit.2
  obtain ⟨⟨eLp, hELp⟩, hwfLp, hLLp, hLoopB, hLoopAg⟩ :=
    hLoopSpec (M.queryCount.eval n) rInit.1 rInit.2 hwfIS hInInitB hInitB hInitL
  change rLoop.1.length ≤ rInit.1.length + M.queryCount.eval n * oneStepE.eval n at hLLp
  have hInLpB : ∀ w ∈ rIn.2, w < rLoop.1.length := fun w hw => by
    rw [hELp]; simp only [List.length_append]; have := hInInitB w hw; omega
  have hOutInB : ∀ w ∈ rIn.2 ++ rLoop.2, w < rLoop.1.length := fun w hw => by
    rcases List.mem_append.mp hw with h1 | h2
    · exact hInLpB w h1
    · exact hLoopB w h2
  have hOutInL : (rIn.2 ++ rLoop.2).length ≤ qsInE.eval n := by
    have hLoopLen : rLoop.2.length = sL := by
      have h0 := hLoopAg (fun _ => false) (slicePad (M.initProg.eval n (List.ofFn fun _ => false)) 0 sL)
        (by rw [hEIS, hEIR, List.append_assoc]; exact wiresAgree_append (hInSpec.2.2.2 _))
        (hAgIS _ _ (hAgIR _ _ (hInSpec.2.2.2 _)))
      exact h0.1.trans (oracleLoopAux_length M B n _ _ _ (slicePad_length ..))
    simp [qsInE, PolyExpr.eval, rIn, emitInputWires, hLoopLen, sL]
  set rOut := compilePolyProg M.outProg n (rIn.2 ++ rLoop.2) rLoop.1
  obtain ⟨⟨eOut, hEOut⟩, hwfOut, hLOut, hOutAg⟩ :=
    compilePolyProg_spec M.outProg .varN qsInE n (rIn.2 ++ rLoop.2) rLoop.1 hwfLp hOutInB hOutInL
  change rOut.1 = rLoop.1 ++ eOut at hEOut
  change GatesWellFormed 0 rOut.1 at hwfOut
  change rOut.1.length ≤ rLoop.1.length + (M.outProg.circSizeExpr .varN qsInE).eval n at hLOut
  change ∀ x vals, WiresAgree rLoop.1 x (rIn.2 ++ rLoop.2) vals →
    WiresAgree rOut.1 x rOut.2 (M.outProg.eval n vals) at hOutAg
  set rHead := emitSlicePad rOut.1 rOut.2 0 1
  obtain ⟨⟨eHd, hEHd⟩, hwfHd, hLHd, hHdAg⟩ := emitSlicePad_spec rOut.1 rOut.2 0 1 hwfOut
    (hOutAg _ _ (hSelfAg rLoop.1 _ hOutInB)).2.1
  change rHead.1.length = rOut.1.length + 1 at hLHd
  change ∀ x vals, WiresAgree rOut.1 x rOut.2 vals →
    WiresAgree rHead.1 x rHead.2 (slicePad vals 0 1) at hHdAg
  let outW := rHead.2.getD 0 0
  have hHeadLen : rHead.2.length = 1 :=
    (hHdAg _ _ (hSelfAg rOut.1 rOut.2 (hOutAg _ _ (hSelfAg rLoop.1 _ hOutInB)).2.1)).1.trans
      (slicePad_length ..)
  have hOutWLt : outW < rHead.1.length := by
    have hMem : outW ∈ rHead.2 := by
      dsimp only [outW]; rw [kw98p_getD_lt _ _ (by omega)]; exact List.getElem_mem _
    exact (hHdAg _ _ (hSelfAg rOut.1 rOut.2 (hOutAg _ _ (hSelfAg rLoop.1 _ hOutInB)).2.1)).2.1 _ hMem
  refine ⟨⟨rHead.1, [outW]⟩, ⟨hwfHd, fun o ho => by rw [List.mem_singleton.mp ho]; exact hOutWLt⟩,
    ?_, fun x => ?_⟩
  · have hSz : rHead.1.length ≤ totalE.eval n := by
      simp only [totalE, initSizeE, outSizeE, PolyExpr.eval]
      omega
    exact hSz.trans (totalE.eval_le_toPolyBound n)
  · have hxInitAg : WiresAgree rInit.1 x rIn.2 (List.ofFn x) := by
      rw [hEIS, hEIR, List.append_assoc]; exact wiresAgree_append (hInSpec.2.2.2 x)
    have hs0Ag : WiresAgree rInit.1 x rInit.2
        (slicePad (M.initProg.eval n (List.ofFn x)) 0 sL) :=
      hAgIS x _ (hAgIR x _ (hInSpec.2.2.2 x))
    have hLpFinal := hLoopAg x _ hxInitAg hs0Ag
    have hxLpAg : WiresAgree rLoop.1 x rIn.2 (List.ofFn x) := by
      rw [hELp]; exact wiresAgree_append hxInitAg
    have hOutF := hOutAg x _ (hAppAg rLoop.1 x _ _ _ _ hxLpAg hLpFinal)
    have hHdF := hHdAg x _ hOutF
    have hBit : (evalGatesAux x [] rHead.1).getD outW false =
        (M.eval B n (List.ofFn x)).headD false := by
      have hAt := hHdF.2.2 0 (by omega)
      have hEqW : rHead.2[0]'(by omega) = outW := (kw98p_getD_lt _ _ (by omega)).symm
      rw [hEqW] at hAt
      rw [hAt]
      have hS0 : (slicePad (M.eval B n (List.ofFn x)) 0 1).getD 0 false =
          (M.eval B n (List.ofFn x)).headD false := by
        rw [kw98p_getD_lt _ _ (by simp)]
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
        cases M.eval B n (List.ofFn x) <;> rfl
      exact hS0
    have hAcc := hM (List.ofFn x)
    simp only [OracleProg.accepts, List.length_ofFn] at hAcc
    rw [← hAcc]
    simpa [Circuit.eval, Circuit.evalVec, Circuit.evalWires] using hBit

/-- **Flagship Theorem 2 (`kw98_sparse_turing_implies_ph_eq_zppnp`):**
Köbler–Watanabe (1998): if `SAT ≤_T^p S` for any sparse language `S`, then `SAT ∈ P/poly` and
therefore the entire Polynomial Hierarchy collapses to `ZPP^{NP}`. -/
theorem kw98_sparse_turing_implies_ph_eq_zppnp (S : Lang)
    (hRed : PolyTuringRed satLang S) (hSp : IsSparse S) :
    (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
    (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L)) :=
  kw98_sat_in_ppoly_implies_ph_eq_zppnp (polyTuringRed_sparse_implies_inPPoly satLang S hRed hSp)

/-! ## Section 4: Master Theorem, Five Public `PNP` Bridges & Unified Atlas -/

/-- **Master Theorem (`kw98_ph_collapse_and_sharpness_master`):**
Unites both Köbler–Watanabe (1998) collapse theorems (`NP ⊆ P/poly ⇒ PH = ZPP^{NP}` and
`SAT ≤_T^p SPARSE ⇒ PH = ZPP^{NP}`) with all three executable sharpness witnesses (GF(2)
factor-of-2 isolation uniformity, self-reducibility certification necessity, and majority-voting
error reduction). -/
theorem kw98_ph_collapse_and_sharpness_master :
    (InPPoly satLang →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    ((∀ L : Lang, InNP L → InPPoly L) →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    (∀ S : Lang, PolyTuringRed satLang S → IsSparse S →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    (let z0 : BinVec 2 := fun _ => false
     let z1 : BinVec 2 := fun i => decide (i.1 = 1)
     let z2 : BinVec 2 := fun i => decide (i.1 = 0)
     let H : Finset (BinVec 2) := {z0, z1, z2}
     H.card = 3 ∧
     ∀ z ∈ H,
       (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card = 9 ∧
       Fintype.card (HashSpec 2 2) ≤
         8 * (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card ∧
       4 * (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card ≤
         Fintype.card (HashSpec 2 2)) ∧
    (let N := satSelfRedSpec.inLen.eval 1
     let cBad : Circuit N := Circuit.constCircuit N true
     ∃ φ₁ φ₂ φ₃ : BinVec N,
       φ₁ ≠ φ₂ ∧
       cBad.eval φ₁ = satLang (List.ofFn φ₁) ∧
       cBad.eval φ₂ = satLang (List.ofFn φ₂) ∧
       cBad.eval φ₃ ≠ satLang (List.ofFn φ₃) ∧
       ¬ satSelfRedSpec.Consistent 1 cBad.eval) ∧
    (let U : Finset (Fin 4) := Finset.univ
     let Bad : Finset (Fin 4) := {0}
     (majBadTuples 1 U Bad).card = 10 ∧
     U.card ^ 3 = 64 ∧
     (majBadTuples 1 U Bad).card * U.card < Bad.card * U.card ^ 3) :=
  ⟨kw98_sat_in_ppoly_implies_ph_eq_zppnp,
   kw98_np_in_ppoly_implies_ph_eq_zppnp,
   kw98_sparse_turing_implies_ph_eq_zppnp,
   kw98_gf2_isolation_uniformity_witness,
   kw98_selfred_certification_necessity_witness,
   kw98_majority_vs_single_sample_witness⟩

/-- `PolyProg` testing whether the input length `n` equals a fixed constant `k`. -/
private def exactLenProg (k : Nat) : PolyProg :=
  let onesN := PolyProg.bitNot (.comp (.constBits []) (.slice (.const 0) .varN))
  let ltK := PolyProg.comp onesN (.slice (.const k) (.const 1))
  match k with
  | 0 => .bitNot ltK
  | k' + 1 => .bitAnd (.comp onesN (.slice (.const k') (.const 1))) (.bitNot ltK)

/-- `exactLenProg k` accepts at scale `n` iff `n = k`. -/
private theorem exactLenProg_eval (k n : Nat) (x : Word) :
    (exactLenProg k).eval n x = [decide (n = k)] := by
  let onesN := PolyProg.bitNot (.comp (.constBits []) (.slice (.const 0) .varN))
  have hAt : ∀ j : Nat,
      (PolyProg.comp onesN (.slice (.const j) (.const 1))).eval n x = [decide (j < n)] := by
    intro j
    simp only [onesN, PolyProg.eval, PolyExpr.eval, slicePad, List.range_one, List.map_cons,
      List.map_nil, Nat.add_zero, List.cons.injEq, and_true]
    by_cases hj : j < n
    · rw [kw98p_getD_lt _ _ (by simp [hj])]; simp [hj]
    · have hge : (((List.range n).map (fun i => [].getD (0 + i) false)).map (! ·)).length ≤ j := by
        simp; omega
      rw [List.getD, List.getElem?_eq_none hge]; simp [hj]
  cases k with
  | zero =>
    change List.map (! ·) ((PolyProg.comp onesN (.slice (.const 0) (.const 1))).eval n x) = _
    rw [hAt 0]
    cases n <;> rfl
  | succ k' =>
    change binOpPad (· && ·)
      ((PolyProg.comp onesN (.slice (.const k') (.const 1))).eval n x)
      (List.map (! ·) ((PolyProg.comp onesN (.slice (.const (k' + 1)) (.const 1))).eval n x)) = _
    rw [hAt k', hAt (k' + 1)]
    simp only [List.map_cons, List.map_nil, binOpPad, List.length_singleton, List.range_one,
      List.getD_cons_zero, List.cons.injEq, and_true]
    by_cases h1 : n = k' + 1
    · subst h1; simp
    · by_cases h2 : k' < n
      · have h3 : k' + 1 < n := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]

/-- `PolyProg` deciding membership in an explicit finite list of Boolean words `words`. -/
private def memListProg : List Word → PolyProg
  | [] => .constBits [false]
  | u :: us =>
    .bitOr (.bitAnd (exactLenProg u.length) (eqConstBitsProg 0 u.length u)) (memListProg us)

/-- `memListProg words` evaluates to `[decide (x ∈ words)]` whenever `n = x.length`. -/
private theorem memListProg_eval (words : List Word) (x : Word) :
    (memListProg words).eval x.length x = [decide (x ∈ words)] := by
  induction words with
  | nil => rfl
  | cons u us ih =>
    have hEq : (eqConstBitsProg 0 u.length u).eval x.length x =
        [decide (slicePad x 0 u.length = u)] := eqConstBitsProg_eval 0 u.length u rfl x.length x
    have hHit : (decide (x.length = u.length) && decide (slicePad x 0 u.length = u)) =
        decide (x = u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hL, hS⟩; rw [← hL, slicePad_self] at hS; exact hS
      · rintro rfl; exact ⟨rfl, slicePad_self x⟩
    simp only [memListProg, PolyProg.bitOr, PolyProg.eval, exactLenProg_eval, hEq, ih,
      List.map_cons, List.map_nil, binOpPad, List.length_singleton, List.range_one,
      List.getD_cons_zero, List.cons.injEq, and_true]
    cases h1 : decide (x.length = u.length) <;>
      cases h2 : decide (slicePad x 0 u.length = u) <;>
      cases h3 : decide (x ∈ us) <;>
      simp_all [List.mem_cons]

/-- **Public Bridge 1 (`kw98_bridge_finite_automata`):**
Connects `PNP.FiniteAutomata` with the Köbler–Watanabe framework: every finite word list `words`
is regular, decided by `PNP.FiniteAutomata.decideWord words`, sparse, in `InP` and `InZPPNP`,
and lies in `InPPoly` via `polyTuringRed_sparse_implies_inPPoly`. -/
theorem kw98_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    IsSparse (PNP.FiniteAutomata.decideWord words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InZPPNP (PNP.FiniteAutomata.decideWord words) ∧
    InPPoly (PNP.FiniteAutomata.decideWord words) := by
  have hReg := PNP.FiniteAutomata.list_language_regular words
  have hDec := PNP.FiniteAutomata.decideWord_iff words
  have hSp : IsSparse (PNP.FiniteAutomata.decideWord words) := by
    refine ⟨PolyBound.const words.length, fun n => ?_⟩
    have hInj : Set.InjOn (List.ofFn (n := n))
        ((Finset.univ.filter fun w : BinVec n =>
          PNP.FiniteAutomata.decideWord words (List.ofFn w) = true) : Set (BinVec n)) :=
      fun _ _ _ _ h => List.ofFn_injective h
    have hSub : (Finset.univ.filter fun w : BinVec n =>
        PNP.FiniteAutomata.decideWord words (List.ofFn w) = true).image List.ofFn ⊆
        words.toFinset := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_toFinset.mpr ((hDec (List.ofFn w)).mp (Finset.mem_filter.mp hw).2)
    calc (Finset.univ.filter fun w : BinVec n =>
            PNP.FiniteAutomata.decideWord words (List.ofFn w) = true).card
        = ((Finset.univ.filter fun w : BinVec n =>
            PNP.FiniteAutomata.decideWord words (List.ofFn w) = true).image List.ofFn).card :=
          (Finset.card_image_of_injOn hInj).symm
      _ ≤ words.toFinset.card := Finset.card_le_card hSub
      _ ≤ words.length := List.toFinset_card_le words
      _ = (PolyBound.const words.length).eval n := by simp [PolyBound.const, PolyBound.eval]
  have hP : InP (PNP.FiniteAutomata.decideWord words) := by
    refine ⟨memListProg words, fun x => ?_⟩
    simp only [PolyProg.accepts, PolyProg.acceptsAt, memListProg_eval, List.headD_cons]
    exact Bool.eq_iff_iff.mpr (by simp [hDec x])
  have hSelfRed : PolyTuringRed (PNP.FiniteAutomata.decideWord words)
      (PNP.FiniteAutomata.decideWord words) := by
    let M : OracleProg :=
      { queryCount := .const 1, queryLen := .varN, stateLen := .const 1
        initProg := .constBits [false], queryProg := .slice (.const 0) .varN
        stepProg := .slice (.add .varN (.const 1)) (.const 1), outProg := .slice .varN (.const 1) }
    refine ⟨M, fun x => ?_⟩
    have hF1 : slicePad [false] 0 1 = [false] := slicePad_self [false]
    have hX1 : slicePad (x ++ [false]) 0 x.length = x := slicePad_append_left ..
    have hX2 : slicePad x 0 x.length = x := slicePad_self x
    have hA1 : slicePad (x ++ [false] ++ [PNP.FiniteAutomata.decideWord words x])
        (x.length + 1) 1 = [PNP.FiniteAutomata.decideWord words x] := by
      have h1 : (x ++ [false]).length = x.length + 1 := by simp
      have hR := slicePad_append_right (x ++ [false]) [PNP.FiniteAutomata.decideWord words x]
      rw [h1] at hR; exact hR
    have hA2 : slicePad [PNP.FiniteAutomata.decideWord words x] 0 1 =
        [PNP.FiniteAutomata.decideWord words x] := slicePad_self _
    have hOut : slicePad (x ++ [PNP.FiniteAutomata.decideWord words x]) x.length 1 =
        [PNP.FiniteAutomata.decideWord words x] := slicePad_append_right ..
    simp only [OracleProg.accepts, OracleProg.eval, M, PolyProg.eval, PolyExpr.eval,
      oracleLoopAux, hF1, hX1, hX2, hA1, hA2, hOut, List.headD_cons]
  exact ⟨hReg, hDec, hSp, hP, inP_subset_inZPPNP hP,
    polyTuringRed_sparse_implies_inPPoly _ _ hSelfRed hSp⟩

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping in
/-- **Public Bridge 2 (`kw98_bridge_computable_peano_proof`):**
Connects `PNP.ComputablePeanoProof`'s primitive-recursive Peano proof verifier with the
Köbler–Watanabe zero-error certified `SAT` circuit learner. -/
theorem kw98_bridge_computable_peano_proof (S : PolyBound) (n : Nat) :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (let P := mkKW98Params satSelfRedSpec S
     let N := satSelfRedSpec.inLen.eval n
     let Sn := S.eval N
     let m := P.mE.eval n
     let randW := (kw98RandLenExpr P).eval n
     let Mprog := kw98LearnerProg satSelfRedSpec S
     ∀ (x : Word) (ρ : BinVec randW), x.length = n →
       let out := Mprog.eval (kw98Oracle satSelfRedSpec S) n (x ++ List.ofFn ρ)
       out.headD false = true →
       ∀ φ : BinVec N, decodeMajEval N Sn m (slicePad out 1 ((kw98MajW P).eval n)) φ =
         satLang (List.ofFn φ)) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   fun x ρ hx hF => ((kw98_zppnp_finds_certified_sat_circuit S n).1 x ρ hx hF).1⟩

/-- **Public Bridge 3 (`kw98_bridge_cks_aptime_pspace`):**
Connects `PNP.CKSAPTimeEqPSPACETheorem`'s `sigma_in_dspace` simulation of alternating
polynomial-hierarchy quantifiers in `DSPACE` with Köbler–Watanabe's `NP ⊆ P/poly ⇒ PH = ZPP^{NP}`
collapse. -/
theorem kw98_bridge_cks_aptime_pspace :
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L : Lang, InNP L → InPPoly L) →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace, kw98_np_in_ppoly_implies_ph_eq_zppnp⟩

/-- **Public Bridge 4 (`kw98_bridge_self_reducible_pspace`):**
Connects `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle separation with Köbler–Watanabe's
exact self-reducibility certification theorem for `SAT`. -/
theorem kw98_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ (K : Nat) (f : BinVec (satSelfRedSpec.inLen.eval K) → Bool),
      satSelfRedSpec.Consistent K f ↔
        ∀ x : BinVec (satSelfRedSpec.inLen.eval K), f x = satLang (List.ofFn x)) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   selfRedConsistent_iff_eq_sat⟩

/-- **Public Bridge 5 (`kw98_bridge_grand_barrier_synthesis`):**
Connects `PNP.GrandBarrierSynthesis`'s constructive active-variable `SAT` equivalence and
unconditional non-uniform lower bound against `diagonalHardLang` with Köbler–Watanabe's
`SAT ∈ P/poly ⇒ PH = ZPP^{NP}` collapse. -/
theorem kw98_bridge_grand_barrier_synthesis :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (InPPoly satLang →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) :=
  ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   kw98_sat_in_ppoly_implies_ph_eq_zppnp⟩

/-- **Unified Köbler–Watanabe (1998) Atlas (`zppnp_collapse_kobler_watanabe98_atlas`):**
Top-level entry point packaging the master `PH = ZPP^{NP}` collapse & sharpness theorem together
with all five live repository bridges (`FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem zppnp_collapse_kobler_watanabe98_atlas (words : List Word) (S : PolyBound) (n : Nat) :
    (InPPoly satLang →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    ((∀ L : Lang, InNP L → InPPoly L) →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    (∀ Sp : Lang, PolyTuringRed satLang Sp → IsSparse Sp →
      (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L))) ∧
    (InP (PNP.FiniteAutomata.decideWord words) ∧
      InZPPNP (PNP.FiniteAutomata.decideWord words) ∧
      InPPoly (PNP.FiniteAutomata.decideWord words)) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ (x : Word) (ρ : BinVec ((kw98RandLenExpr (mkKW98Params satSelfRedSpec S)).eval n)),
      x.length = n →
      let P := mkKW98Params satSelfRedSpec S
      let N := satSelfRedSpec.inLen.eval n
      let out := (kw98LearnerProg satSelfRedSpec S).eval (kw98Oracle satSelfRedSpec S) n
        (x ++ List.ofFn ρ)
      out.headD false = true →
      ∀ φ : BinVec N, decodeMajEval N (S.eval N) (P.mE.eval n)
        (slicePad out 1 ((kw98MajW P).eval n)) φ = satLang (List.ofFn φ)) :=
  ⟨kw98_ph_collapse_and_sharpness_master.1,
   kw98_ph_collapse_and_sharpness_master.2.1,
   kw98_ph_collapse_and_sharpness_master.2.2.1,
   ⟨(kw98_bridge_finite_automata words).2.2.2.1,
    (kw98_bridge_finite_automata words).2.2.2.2.1,
    (kw98_bridge_finite_automata words).2.2.2.2.2⟩,
   (kw98_bridge_computable_peano_proof S n).1,
   kw98_bridge_self_reducible_pspace.1,
   kw98_bridge_grand_barrier_synthesis.2.1,
   (kw98_bridge_computable_peano_proof S n).2.2.2⟩

end PNP.KW98
