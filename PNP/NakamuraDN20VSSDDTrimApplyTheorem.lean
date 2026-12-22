/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore
import PNP.NakamuraDN20VSSDDApplyTheorem
import PNP.NakamuraDN20VSSDDTrimCore

/-!
# Variable Shift SDDs: Concrete Trimmed `Apply` & Proposition 14 (Quadratic Size Bound)

This module formalizes concrete memoized **Algorithm 4** (`vssddApplyTrimmed`) and **Proposition
14 (Trimmed `Apply`)** of Kengo Nakamura, Shuhei Denzumi, and Masaaki Nishino, *"Variable Shift
SDD: A More Succinct Sentential Decision Diagram"* (*SEA 2020*, LIPIcs Vol. 160, pp. 22:1-22:13;
full version `arXiv:2004.02502v1`, Section 7 and Appendix B), anchored on
`PNP.NakamuraDN20VSSDDTrimCore`:

1. **Repaired Memoized Algorithm 4 (`vssddApplyTrimmed`):**
   - Uses `ConvTable(a1, a2, f1, f2, e1, e2, e(w), isOp)` and repaired `UniqTable(e(w), gamma)`
     returning `(nodeIdx, ID(w))` (repairing both typos in Algorithm 4 Line 25).
2. **Soundness & `IdenticalVtreeRule` Preservation (`applyTrimmedGo_sound`):**
   - Proves exact evaluation, `IsVSSDDRespecting v`, and `IdenticalVtreeRule v` via shift
     invariance (`vssdd_shift_invariance`) and `nodeEw` closure.
3. **Quadratic Size Bound (`proposition14_trimmed_apply`):**
   - Applies `claim18_ancestor_offset_uniqueness` across Cases (0), (i), (ii), (iii), and the
     Case (iv) direct-spawn charging invariant to prove
     `decompSize <= 360 * (G1.decompSize + 1) * (G2.decompSize + 1)` and
     `nodeCount <= 220 * (G1.decompSize + 1) * (G2.decompSize + 1)`.
-/

namespace PNP.NakamuraDN20VSSDDTrimApplyTheorem

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore
open PNP.NakamuraDN20VSSDDApplyTheorem
open PNP.NakamuraDN20VSSDDTrimCore

set_option autoImplicit false

section TrimmedApplyMemoized

/-- `ConvTable` lookup key for Algorithm 4: `(a1, a2, f1, f2, e1, e2, e(w), isOp)`. -/
structure TrimApplyKey where
  a1 : ApplyAtom
  a2 : ApplyAtom
  f1 : Bool
  f2 : Bool
  e1 : Nat
  e2 : Nat
  ew : Nat
  isOp : Bool
  deriving DecidableEq

/-- `UniqTable` lookup key for Algorithm 4 (repaired): `(e(w), gamma)`. -/
structure TrimUniqKey where
  ew : Nat
  elems : List VSSDDElem
  deriving DecidableEq

/-- Memoization state for concrete Algorithm 4 (`vssddApplyTrimmed`). -/
structure TrimApplyState where
  nodes : List VSSDDNode
  nodeEw : List Nat
  convTable : List (Prod TrimApplyKey Nat)
  uniqTable : List (Prod TrimUniqKey Nat)

/-- Initial state containing the four canonical base nodes `[const false, const true, lit true, lit false]`. -/
def TrimApplyState.init : TrimApplyState :=
  { nodes := [.const false, .const true, .lit true, .lit false],
    nodeEw := [0, 0, 0, 0],
    convTable := [],
    uniqTable := [] }

/-- Map a base `ApplyAtom` (`const`/`lit`) to its fixed index in `[0 .. 3]`. -/
def baseAtomToIdx : ApplyAtom -> Nat
  | .const false => 0
  | .const true => 1
  | .lit true => 2
  | .lit false => 3
  | .decomp _ => 0

/-- Insert or reuse a decomposition vertex via `UniqTable(e(w), gamma)` (Algorithm 4 Lines 23-24). -/
def trimApplyIntern (st : TrimApplyState) (ew : Nat) (elems : List VSSDDElem) :
    Prod TrimApplyState Nat :=
  let uk := TrimUniqKey.mk ew elems
  match st.uniqTable.lookup uk with
  | some uIdx => (st, uIdx)
  | none =>
    let uIdx := st.nodes.length
    ({ nodes := st.nodes ++ [.decomp elems],
       nodeEw := st.nodeEw ++ [ew],
       convTable := st.convTable,
       uniqTable := (uk, uIdx) :: st.uniqTable }, uIdx)

/-- Inner loop of Algorithm 4 (Lines 18-22) over `ex2` for a fixed expanded element `x1`. -/
def applyTrimmedInner {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool)
    (kw : Nat) (isOp : Bool)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (x1 : ExpandedElem) : List ExpandedElem -> TrimApplyState -> Prod TrimApplyState (List VSSDDElem)
  | [], st => (st, [])
  | x2 :: rest2, st =>
    let pr := recCall x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false st
    let st1 := pr.1
    let pIdx := pr.2.1
    let kp := pr.2.2
    if vssddConsistentAt st1.nodes pIdx then
      let sr := recCall x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp st1
      let st2 := sr.1
      let sIdx := sr.2.1
      let ks := sr.2.2
      let pd := if kp == 0 then 0 else kp - kw
      let sd := if ks == 0 then 0 else ks - kw
      let rest := applyTrimmedInner v G1 G2 op kw isOp recCall x1 rest2 st2
      (rest.1, VSSDDElem.mk pIdx pd sIdx sd :: rest.2)
    else
      applyTrimmedInner v G1 G2 op kw isOp recCall x1 rest2 st1

/-- Outer loop of Algorithm 4 (Lines 17-22) over `ex1` and `ex2`. -/
def applyTrimmedOuter {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool)
    (kw : Nat) (isOp : Bool)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (ex2 : List ExpandedElem) :
    List ExpandedElem -> TrimApplyState -> Prod TrimApplyState (List VSSDDElem)
  | [], st => (st, [])
  | x1 :: rest1, st =>
    let r1 := applyTrimmedInner v G1 G2 op kw isOp recCall x1 ex2 st
    let r2 := applyTrimmedOuter v G1 G2 op kw isOp recCall ex2 rest1 r1.1
    (r2.1, r1.2 ++ r2.2)

/-- Concrete memoized Algorithm 4 (`Apply`, repaired): uses `ConvTable` and `UniqTable(e(w), gamma)`,
returning `(state, nodeIdx, outputOffset)` with `fuel` bounded by `vtreeNodeCount v`. -/
def applyTrimmedGo {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool) :
    Nat -> ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
    TrimApplyState -> Prod TrimApplyState (Prod Nat Nat)
  | 0, _, _, _, _, _, _, _, st => (st, (0, 0))
  | fuel + 1, a1, a2, f1, f2, k1, k2, isOp, st =>
    let curOp := if isOp then op else Bool.and
    if isTrimmedBase a1 a2 k1 k2 then
      let r := evalTrimmedBaseOp curOp a1 a2 k1 k2
      (st, (baseAtomToIdx r.1, r.2))
    else
      let kw := vtreeLcaId v k1 k2
      let e1 := if a1.isConst then 0 else k1 - kw
      let e2 := if a2.isConst then 0 else k2 - kw
      let ew := vtreeMinIsoId v kw
      let key := TrimApplyKey.mk a1 a2 f1 f2 e1 e2 ew isOp
      match st.convTable.lookup key with
      | some cIdx => (st, (cIdx, kw))
      | none =>
        match vtreeNodeAtId v kw with
        | some (.node l _) =>
          let lSize := vtreeNodeCount l
          let ex1 := trimmedExpand G1.nodes a1 f1 k1 kw lSize
          let ex2 := trimmedExpand G2.nodes a2 f2 k2 kw lSize
          let lp := applyTrimmedOuter v G1 G2 op kw isOp (applyTrimmedGo v G1 G2 op fuel) ex2 ex1 st
          let intern := trimApplyIntern lp.1 ew lp.2
          let stFin : TrimApplyState :=
            { nodes := intern.1.nodes,
              nodeEw := intern.1.nodeEw,
              convTable := (key, intern.2) :: intern.1.convTable,
              uniqTable := intern.1.uniqTable }
          (stFin, (intern.2, kw))
        | _ => (st, (0, 0))

/-- **Concrete Trimmed `Apply` (Algorithm 4 & 5, Repaired):** computes a `VSSDD` representing
`op (evalVSSDD v G1 x) (evalVSSDD v G2 x)` for arbitrary (trimmed or untrimmed) VS-SDDs
`G1`, `G2` respecting `v`. -/
def vssddApplyTrimmed {n : Nat} (v : Vtree n) (op : Bool -> Bool -> Bool) (G1 G2 : VSSDD) : VSSDD :=
  let r1 := normApplyAtom G1.nodes G1.root false G1.offset
  let r2 := normApplyAtom G2.nodes G2.root false G2.offset
  let res := applyTrimmedGo v G1 G2 op (vtreeNodeCount v + 1) r1.1 r2.1 r1.2.1 r2.2.1 r1.2.2 r2.2.2
    true TrimApplyState.init
  { nodes := res.1.nodes, root := res.2.1, offset := res.2.2 }

/-- Prefix-extension relation between two `TrimApplyState` values. -/
private def TrimStateExtends (st1 st2 : TrimApplyState) : Prop :=
  (exists extraN, st2.nodes = st1.nodes ++ extraN) /\
  (exists extraE, st2.nodeEw = st1.nodeEw ++ extraE) /\
  (forall k idx, Membership.mem st1.convTable (k, idx) -> Membership.mem st2.convTable (k, idx)) /\
  (forall uk idx, Membership.mem st1.uniqTable (uk, idx) -> Membership.mem st2.uniqTable (uk, idx))

private theorem trimStateExtends_refl (st : TrimApplyState) : TrimStateExtends st st :=
  And.intro (Exists.intro [] (by simp))
    (And.intro (Exists.intro [] (by simp))
      (And.intro (fun _ _ h => h) (fun _ _ h => h)))

private theorem trimStateExtends_trans {s1 s2 s3 : TrimApplyState}
    (h12 : TrimStateExtends s1 s2) (h23 : TrimStateExtends s2 s3) :
    TrimStateExtends s1 s3 := by
  cases h12.1 with | intro e1 he1 =>
  cases h23.1 with | intro e2 he2 =>
  cases h12.2.1 with | intro f1 hf1 =>
  cases h23.2.1 with | intro f2 hf2 =>
  exact And.intro (Exists.intro (e1 ++ e2) (by rw [he2, he1, List.append_assoc]))
    (And.intro (Exists.intro (f1 ++ f2) (by rw [hf2, hf1, List.append_assoc]))
      (And.intro (fun k i h => h23.2.2.1 k i (h12.2.2.1 k i h))
        (fun uk i h => h23.2.2.2 uk i (h12.2.2.2 uk i h))))


/-- Core soundness invariant for `TrimApplyState` during Algorithm 4. -/
private def TrimApplySoundInv {n : Nat} (v : Vtree n) (G1 G2 : VSSDD)
    (op : Bool -> Bool -> Bool) (st : TrimApplyState) : Prop :=
  4 <= st.nodes.length /\
  st.nodes[0]? = some (.const false) /\
  st.nodes[1]? = some (.const true) /\
  st.nodes[2]? = some (.lit true) /\
  st.nodes[3]? = some (.lit false) /\
  st.nodeEw.length = st.nodes.length /\
  (forall idx (elems : List VSSDDElem), st.nodes[idx]? = some (VSSDDNode.decomp elems) ->
    forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx) /\
  (forall idx, 4 <= idx -> idx < st.nodes.length ->
    exists elems ew,
      st.nodes[idx]? = some (.decomp elems) /\
      st.nodeEw[idx]? = some ew /\
      (forall k w, vtreeNodeAtId v k = some w -> vtreeMinIsoId v k = ew ->
        VSSDDRespectsAt v st.nodes idx k /\
        (forall e, Membership.mem elems e ->
          (4 <= e.prime -> st.nodeEw[e.prime]? = some (vtreeMinIsoId v (k + e.primeDelta))) /\
          (4 <= e.sub -> st.nodeEw[e.sub]? = some (vtreeMinIsoId v (k + e.subDelta)))))) /\
  (forall uk idx, Membership.mem st.uniqTable (uk, idx) ->
    4 <= idx /\ idx < st.nodes.length /\
    st.nodes[idx]? = some (.decomp uk.elems) /\ st.nodeEw[idx]? = some uk.ew) /\
  (forall key idx, Membership.mem st.convTable (key, idx) ->
    4 <= idx /\ idx < st.nodes.length /\ st.nodeEw[idx]? = some key.ew /\
    (forall k1 k2 kw w,
      ApplyAtomRespects v G1.nodes key.a1 key.f1 k1 ->
      ApplyAtomRespects v G2.nodes key.a2 key.f2 k2 ->
      kw = vtreeLcaId v k1 k2 ->
      vtreeNodeAtId v kw = some w ->
      vtreeMinIsoId v kw = key.ew ->
      (if key.a1.isConst then 0 else k1 - kw) = key.e1 ->
      (if key.a2.isConst then 0 else k2 - kw) = key.e2 ->
      forall x : Fin n -> Bool,
        evalVSSDDAt v st.nodes x idx kw =
          (if key.isOp then op else Bool.and)
            (evalApplyAtom v G1.nodes x key.a1 key.f1 k1)
            (evalApplyAtom v G2.nodes x key.a2 key.f2 k2)))

/-- `TrimApplyState.init` satisfies `TrimApplySoundInv`. -/
private theorem trimApplySoundInv_init {n : Nat} (v : Vtree n) (G1 G2 : VSSDD)
    (op : Bool -> Bool -> Bool) :
    TrimApplySoundInv v G1 G2 op TrimApplyState.init := by
  refine And.intro (by decide) (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro idx elems hnd
    rcases (by omega : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ 4 <= idx) with
      rfl | rfl | rfl | rfl | hge
    all_goals simp [TrimApplyState.init] at hnd
    rw [List.getElem?_eq_none (by simp; omega)] at hnd; cases hnd
  . intro idx h4 hlt; simp [TrimApplyState.init] at hlt; omega
  . intro uk idx hmem; cases hmem
  . intro key idx hmem; cases hmem

/-- Base-case evaluation specification for Algorithm 4 Lines 8-11. -/
private theorem evalTrimmedBaseOp_spec {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    {st : TrimApplyState} {a1 a2 : ApplyAtom} {f1 f2 : Bool} {k1 k2 : Nat}
    (hv : v.IsValid) (curOp : Bool -> Bool -> Bool)
    (hBase : 4 <= st.nodes.length /\ st.nodes[0]? = some (.const false) /\
      st.nodes[1]? = some (.const true) /\ st.nodes[2]? = some (.lit true) /\
      st.nodes[3]? = some (.lit false))
    (hr1 : ApplyAtomRespects v G1.nodes a1 f1 k1)
    (hr2 : ApplyAtomRespects v G2.nodes a2 f2 k2)
    (hisB : isTrimmedBase a1 a2 k1 k2 = true) :
    let r := evalTrimmedBaseOp curOp a1 a2 k1 k2
    let idx := baseAtomToIdx r.1
    idx < 4 /\
    VSSDDRespectsAt v st.nodes idx r.2 /\
    ((r.2 = 0 /\ exists b, st.nodes[idx]? = some (.const b)) \/
     (r.2 = vtreeLcaId v k1 k2 /\ (idx = 2 \/ idx = 3) /\
       exists var, vtreeNodeAtId v r.2 = some (.leaf var))) /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v st.nodes x idx r.2 =
        curOp (evalApplyAtom v G1.nodes x a1 f1 k1) (evalApplyAtom v G2.nodes x a2 f2 k2)) := by
  have hConstCase : forall (b : Bool),
      baseAtomToIdx (.const b) < 4 /\
      VSSDDRespectsAt v st.nodes (baseAtomToIdx (.const b)) 0 /\
      (exists bv, st.nodes[baseAtomToIdx (.const b)]? = some (.const bv)) /\
      (forall x, evalVSSDDAt v st.nodes x (baseAtomToIdx (.const b)) 0 = b) := by
    intro b
    cases b
    . exact And.intro (by decide) (And.intro (by dsimp only [baseAtomToIdx]; rw [VSSDDRespectsAt, hBase.2.1]; trivial)
        (And.intro (Exists.intro false hBase.2.1) (fun _ => evalVSSDDAt_const _ _ _ hBase.2.1)))
    . exact And.intro (by decide) (And.intro (by dsimp only [baseAtomToIdx]; rw [VSSDDRespectsAt, hBase.2.2.1]; trivial)
        (And.intro (Exists.intro true hBase.2.2.1) (fun _ => evalVSSDDAt_const _ _ _ hBase.2.2.1)))
  have hLitCase : forall (pos : Bool) (kl : Nat) (var : Fin n),
      vtreeNodeAtId v kl = some (.leaf var) ->
      baseAtomToIdx (.lit pos) < 4 /\
      (baseAtomToIdx (.lit pos) = 2 \/ baseAtomToIdx (.lit pos) = 3) /\
      VSSDDRespectsAt v st.nodes (baseAtomToIdx (.lit pos)) kl /\
      (forall x, evalVSSDDAt v st.nodes x (baseAtomToIdx (.lit pos)) kl =
        if pos then x var else !(x var)) := by
    intro pos kl var hkl
    cases pos
    . exact And.intro (by decide) (And.intro (Or.inr rfl)
        (And.intro (by dsimp only [baseAtomToIdx]; rw [VSSDDRespectsAt, hBase.2.2.2.2]; exact Exists.intro var hkl)
          (fun x => by dsimp only [baseAtomToIdx]; rw [evalVSSDDAt_lit _ _ _ hBase.2.2.2.2 hkl])))
    . exact And.intro (by decide) (And.intro (Or.inl rfl)
        (And.intro (by dsimp only [baseAtomToIdx]; rw [VSSDDRespectsAt, hBase.2.2.2.1]; exact Exists.intro var hkl)
          (fun x => by dsimp only [baseAtomToIdx]; rw [evalVSSDDAt_lit _ _ _ hBase.2.2.2.1 hkl])))
  cases a1 with
  | decomp _ => simp [isTrimmedBase] at hisB
  | const b1 =>
    have hk10 : k1 = 0 := hr1.2; subst hk10
    cases a2 with
    | decomp _ => simp [isTrimmedBase] at hisB
    | const b2 =>
      have hk20 : k2 = 0 := hr2.2; subst hk20
      simp only [evalTrimmedBaseOp, beq_self_eq_true, ite_true]
      have hc := hConstCase (curOp b1 b2)
      exact And.intro hc.1 (And.intro hc.2.1 (And.intro (Or.inl (And.intro trivial hc.2.2.1))
        (fun x => by rw [hc.2.2.2 x]; rfl)))
    | lit pos2 =>
      cases hr2.2 with | intro var hvar =>
      have hkw : vtreeLcaId v 0 k2 = k2 := by simp [vtreeLcaId]
      have hmx : max 0 k2 = k2 := by omega
      unfold evalTrimmedBaseOp; dsimp only
      by_cases heq : (curOp b1 (!pos2) == curOp b1 pos2) = true
      . have hvEq : curOp b1 (!pos2) = curOp b1 pos2 := beq_iff_eq.1 heq
        simp only [heq, ite_true]
        have hc := hConstCase (curOp b1 (!pos2))
        refine And.intro hc.1 (And.intro hc.2.1 (And.intro (Or.inl (And.intro trivial hc.2.2.1)) (fun x => ?_)))
        rw [hc.2.2.2 x]; simp only [evalApplyAtom, hvar]
        cases x var <;> cases pos2 <;> simp_all
      . simp only [Bool.eq_false_iff.2 heq, Bool.false_eq_true, ite_false, hmx]
        have hne : Ne (curOp b1 (!pos2)) (curOp b1 pos2) := fun h => heq (beq_iff_eq.2 h)
        have hl := hLitCase (curOp b1 pos2) k2 var hvar
        refine And.intro hl.1 (And.intro hl.2.2.1
          (And.intro (Or.inr (And.intro hkw.symm (And.intro hl.2.1 (Exists.intro var hvar)))) (fun x => ?_)))
        rw [hl.2.2.2 x]; simp only [evalApplyAtom, hvar]
        cases hxv : x var <;> cases hpt : curOp b1 pos2 <;> cases hpf : curOp b1 (!pos2) <;>
          cases pos2 <;> simp_all
  | lit pos1 =>
    cases hr1.2 with | intro var1 hvar1 =>
    have hp1 := ((vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro _ hvar1)).1
    have hk1ne : (k1 == 0) = false := by simp; omega
    cases a2 with
    | decomp _ => simp [isTrimmedBase] at hisB
    | const b2 =>
      have hk20 : k2 = 0 := hr2.2; subst hk20
      have hkw : vtreeLcaId v k1 0 = k1 := by simp [vtreeLcaId, hk1ne]
      have hmx : max k1 0 = k1 := by omega
      unfold evalTrimmedBaseOp; dsimp only
      by_cases heq : (curOp (!pos1) b2 == curOp pos1 b2) = true
      . have hvEq : curOp (!pos1) b2 = curOp pos1 b2 := beq_iff_eq.1 heq
        simp only [heq, ite_true]
        have hc := hConstCase (curOp (!pos1) b2)
        refine And.intro hc.1 (And.intro hc.2.1 (And.intro (Or.inl (And.intro trivial hc.2.2.1)) (fun x => ?_)))
        rw [hc.2.2.2 x]; simp only [evalApplyAtom, hvar1]
        cases x var1 <;> cases pos1 <;> simp_all
      . simp only [Bool.eq_false_iff.2 heq, Bool.false_eq_true, ite_false, hmx]
        have hne : Ne (curOp (!pos1) b2) (curOp pos1 b2) := fun h => heq (beq_iff_eq.2 h)
        have hl := hLitCase (curOp pos1 b2) k1 var1 hvar1
        refine And.intro hl.1 (And.intro hl.2.2.1
          (And.intro (Or.inr (And.intro hkw.symm (And.intro hl.2.1 (Exists.intro var1 hvar1)))) (fun x => ?_)))
        rw [hl.2.2.2 x]; simp only [evalApplyAtom, hvar1]
        cases hxv : x var1 <;> cases hpt : curOp pos1 b2 <;> cases hpf : curOp (!pos1) b2 <;>
          cases pos1 <;> simp_all
    | lit pos2 =>
      cases hr2.2 with | intro var2 hvar2 =>
      have hp2 := ((vtreeNodeAtId_isSome_iff v k2).1 (Exists.intro _ hvar2)).1
      have hk12 : k1 = k2 := by
        simp only [isTrimmedBase, Bool.or_eq_true, beq_iff_eq] at hisB; omega
      subst hk12
      have hveq : var1 = var2 := by
        rw [hvar1] at hvar2; simp only [Option.some.injEq, Vtree.leaf.injEq] at hvar2; exact hvar2
      subst hveq
      have hkw : vtreeLcaId v k1 k1 = k1 := by
        have hsp := vtreeLcaId_spec hv hvar1 hvar1; dsimp only at hsp
        have hlc := lowestCover_in_subtree hv (vtreeNodeAtId_subtree hvar1)
          (Union.union (Vtree.leaf var1).vars (Vtree.leaf var1).vars)
          (by simp [Vtree.vars]) (by simp [Vtree.vars])
        simp only [Vtree.lowestCover] at hlc
        have h1s := hsp.1; rw [hlc] at h1s
        exact vtreeNodeAtId_injective hv h1s hvar1
      have hmx : max k1 k1 = k1 := by omega
      unfold evalTrimmedBaseOp; dsimp only
      by_cases heq : (curOp (!pos1) (!pos2) == curOp pos1 pos2) = true
      . have hvEq : curOp (!pos1) (!pos2) = curOp pos1 pos2 := beq_iff_eq.1 heq
        simp only [heq, ite_true]
        have hc := hConstCase (curOp (!pos1) (!pos2))
        refine And.intro hc.1 (And.intro hc.2.1 (And.intro (Or.inl (And.intro trivial hc.2.2.1)) (fun x => ?_)))
        rw [hc.2.2.2 x]; simp only [evalApplyAtom, hvar1]
        cases x var1 <;> cases pos1 <;> cases pos2 <;> simp_all
      . simp only [Bool.eq_false_iff.2 heq, Bool.false_eq_true, ite_false, hmx]
        have hne : Ne (curOp (!pos1) (!pos2)) (curOp pos1 pos2) := fun h => heq (beq_iff_eq.2 h)
        have hl := hLitCase (curOp pos1 pos2) k1 var1 hvar1
        refine And.intro hl.1 (And.intro hl.2.2.1
          (And.intro (Or.inr (And.intro hkw.symm (And.intro hl.2.1 (Exists.intro var1 hvar1)))) (fun x => ?_)))
        rw [hl.2.2.2 x]; simp only [evalApplyAtom, hvar1]
        cases hxv : x var1 <;> cases hpt : curOp pos1 pos2 <;> cases hpf : curOp (!pos1) (!pos2) <;>
          cases pos1 <;> cases pos2 <;> simp_all

/-- Helper: preservation of `TrimApplySoundInv` under `trimApplyIntern` and `convTable` insertion. -/
private theorem trimApplyIntern_and_insert_sound {n : Nat} {v l r : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (op : Bool -> Bool -> Bool)
    {st : TrimApplyState} (hinv : TrimApplySoundInv v G1 G2 op st)
    {a1 a2 : ApplyAtom} {f1 f2 : Bool} {k1 k2 kw : Nat} {isOp : Bool}
    (hr1 : ApplyAtomRespects v G1.nodes a1 f1 k1)
    (hr2 : ApplyAtomRespects v G2.nodes a2 f2 k2)
    (hkwEq : kw = vtreeLcaId v k1 k2)
    (hkwNode : vtreeNodeAtId v kw = some (.node l r))
    {elems : List VSSDDElem}
    (hElWf : forall e, Membership.mem elems e -> e.prime < st.nodes.length /\ e.sub < st.nodes.length)
    (hElResp : forall e, Membership.mem elems e ->
      ((exists b, st.nodes[e.prime]? = some (.const b)) \/
        (1 <= e.primeDelta /\ e.primeDelta <= vtreeNodeCount l /\
         VSSDDRespectsAt v st.nodes e.prime (kw + e.primeDelta) /\
         (4 <= e.prime -> st.nodeEw[e.prime]? = some (vtreeMinIsoId v (kw + e.primeDelta))))) /\
      ((exists b, st.nodes[e.sub]? = some (.const b)) \/
        (vtreeNodeCount l < e.subDelta /\ e.subDelta <= vtreeNodeCount l + vtreeNodeCount r /\
         VSSDDRespectsAt v st.nodes e.sub (kw + e.subDelta) /\
         (4 <= e.sub -> st.nodeEw[e.sub]? = some (vtreeMinIsoId v (kw + e.subDelta))))))
    (hPart : IsVSSDDPartition v st.nodes kw elems)
    (hEval : forall x : Fin n -> Bool,
      elems.any (fun e =>
        evalVSSDDAt v st.nodes x e.prime (kw + e.primeDelta) &&
        evalVSSDDAt v st.nodes x e.sub (kw + e.subDelta)) =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x a1 f1 k1)
          (evalApplyAtom v G2.nodes x a2 f2 k2)) :
    let ew := vtreeMinIsoId v kw
    let key := TrimApplyKey.mk a1 a2 f1 f2
      (if a1.isConst then 0 else k1 - kw) (if a2.isConst then 0 else k2 - kw) ew isOp
    let intern := trimApplyIntern st ew elems
    let stFin : TrimApplyState :=
      { nodes := intern.1.nodes, nodeEw := intern.1.nodeEw,
        convTable := (key, intern.2) :: intern.1.convTable,
        uniqTable := intern.1.uniqTable }
    TrimStateExtends st stFin /\
    TrimApplySoundInv v G1 G2 op stFin /\
    4 <= intern.2 /\ intern.2 < stFin.nodes.length /\
    stFin.nodeEw[intern.2]? = some ew /\
    VSSDDRespectsAt v stFin.nodes intern.2 kw /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v stFin.nodes x intern.2 kw =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x a1 f1 k1)
          (evalApplyAtom v G2.nodes x a2 f2 k2)) := by
  let ew := vtreeMinIsoId v kw
  let key := TrimApplyKey.mk a1 a2 f1 f2
    (if a1.isConst then 0 else k1 - kw) (if a2.isConst then 0 else k2 - kw) ew isOp
  let intern := trimApplyIntern st ew elems
  let stFin : TrimApplyState :=
    { nodes := intern.1.nodes, nodeEw := intern.1.nodeEw,
      convTable := (key, intern.2) :: intern.1.convTable,
      uniqTable := intern.1.uniqTable }
  have hInternProp : TrimStateExtends st intern.1 /\
      intern.1.convTable = st.convTable /\
      4 <= intern.2 /\ intern.2 < intern.1.nodes.length /\
      intern.1.nodes[intern.2]? = some (.decomp elems) /\
      intern.1.nodeEw[intern.2]? = some ew /\
      (4 <= intern.1.nodes.length /\
       intern.1.nodes[0]? = some (.const false) /\
       intern.1.nodes[1]? = some (.const true) /\
       intern.1.nodes[2]? = some (.lit true) /\
       intern.1.nodes[3]? = some (.lit false) /\
       intern.1.nodeEw.length = intern.1.nodes.length) /\
      (forall idx (el : List VSSDDElem), intern.1.nodes[idx]? = some (VSSDDNode.decomp el) ->
        forall e, Membership.mem el e -> e.prime < idx /\ e.sub < idx) /\
      (forall idx, 4 <= idx -> idx < intern.1.nodes.length ->
        exists el ew0, intern.1.nodes[idx]? = some (.decomp el) /\ intern.1.nodeEw[idx]? = some ew0 /\
          (forall k w, vtreeNodeAtId v k = some w -> vtreeMinIsoId v k = ew0 ->
            VSSDDRespectsAt v intern.1.nodes idx k /\
            (forall e, Membership.mem el e ->
              (4 <= e.prime -> intern.1.nodeEw[e.prime]? = some (vtreeMinIsoId v (k + e.primeDelta))) /\
              (4 <= e.sub -> intern.1.nodeEw[e.sub]? = some (vtreeMinIsoId v (k + e.subDelta)))))) /\
      (forall uk idx, Membership.mem intern.1.uniqTable (uk, idx) ->
        4 <= idx /\ idx < intern.1.nodes.length /\
        intern.1.nodes[idx]? = some (.decomp uk.elems) /\ intern.1.nodeEw[idx]? = some uk.ew) /\
      (forall x, evalVSSDDAt v intern.1.nodes x intern.2 kw =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x a1 f1 k1)
          (evalApplyAtom v G2.nodes x a2 f2 k2)) := by
    unfold intern trimApplyIntern; dsimp only
    cases hlu : st.uniqTable.lookup (TrimUniqKey.mk ew elems) with
    | some uIdx =>
      have hmem := vssdd_mem_of_lookup_eq_some hlu
      have huk := hinv.2.2.2.2.2.2.2.2.1 _ _ hmem
      refine And.intro (trimStateExtends_refl st) (And.intro rfl
        (And.intro huk.1 (And.intro huk.2.1 (And.intro huk.2.2.1 (And.intro huk.2.2.2
          (And.intro (And.intro hinv.1 (And.intro hinv.2.1 (And.intro hinv.2.2.1
            (And.intro hinv.2.2.2.1 (And.intro hinv.2.2.2.2.1 hinv.2.2.2.2.2.1)))))
          (And.intro hinv.2.2.2.2.2.2.1 (And.intro hinv.2.2.2.2.2.2.2.1
            (And.intro hinv.2.2.2.2.2.2.2.2.1 (fun x => ?_))))))))))
      rw [evalVSSDDAt_decomp huk.2.2.1 (hinv.2.2.2.2.2.2.1 _ _ huk.2.2.1)]
      exact hEval x
    | none =>
      let newNodes := st.nodes ++ [VSSDDNode.decomp elems]
      let newEw := st.nodeEw ++ [ew]
      have hlen4 : 4 <= st.nodes.length := hinv.1
      have hlenN : newNodes.length = st.nodes.length + 1 := by simp [newNodes]
      have hlenS : (st.nodes ++ [VSSDDNode.decomp elems]).length = st.nodes.length + 1 := by simp
      have hlenE : newEw.length = newNodes.length := by
        simp [newEw, newNodes, hinv.2.2.2.2.2.1]
      have hPref : forall {idx : Nat}, idx < st.nodes.length ->
          newNodes[idx]? = st.nodes[idx]? /\ newEw[idx]? = st.nodeEw[idx]? := by
        intro idx hlt
        exact And.intro (List.getElem?_append_left hlt)
          (List.getElem?_append_left (by rw [hinv.2.2.2.2.2.1]; exact hlt))
      have hAtNew : newNodes[st.nodes.length]? = some (.decomp elems) /\
          newEw[st.nodes.length]? = some ew := by
        refine And.intro (by simp [newNodes]) ?_
        have hlenEq := hinv.2.2.2.2.2.1
        simp [newEw, <- hlenEq]
      have hNewRespKw : VSSDDRespectsAt v newNodes st.nodes.length kw := by
        rw [VSSDDRespectsAt, hAtNew.1]
        refine Exists.intro l (Exists.intro r (And.intro hkwNode (And.intro ?_ ?_)))
        . intro e he
          have hwfE := hElWf e he
          have hrE := hElResp e he
          refine Exists.intro hwfE.1 (Exists.intro hwfE.2 (And.intro ?_ ?_))
          . rcases hrE.1 with hbc | hnc
            . cases hbc with | intro b hb =>
              exact Or.inl (Exists.intro b (by rw [(hPref hwfE.1).1]; exact hb))
            . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1
                (VSSDDRespectsAt.append_prefix (l2 := [VSSDDNode.decomp elems]) hwfE.1 hnc.2.2.1)))
          . rcases hrE.2 with hbc | hnc
            . cases hbc with | intro b hb =>
              exact Or.inl (Exists.intro b (by rw [(hPref hwfE.2).1]; exact hb))
            . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1
                (VSSDDRespectsAt.append_prefix (l2 := [VSSDDNode.decomp elems]) hwfE.2 hnc.2.2.1)))
        . refine And.intro (fun e he => ?_) (And.intro (fun i j hij x hboth => ?_) (fun x => ?_))
          . cases hPart.1 e he with | intro x hx =>
            have hwfE := hElWf e he
            exact Exists.intro x
              (by rw [evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfE.1]; exact hx)
          . have hwfI := hElWf elems[i] (List.getElem_mem i.isLt)
            have hwfJ := hElWf elems[j] (List.getElem_mem j.isLt)
            rw [evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfI.1,
              evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfJ.1] at hboth
            exact hPart.2.1 i j hij x hboth
          . cases hPart.2.2 x with | intro e he =>
            have hwfE := hElWf e he.1
            exact Exists.intro e (And.intro he.1
              (by rw [evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfE.1]; exact he.2))
      have hExt : TrimStateExtends st
          { nodes := newNodes, nodeEw := newEw, convTable := st.convTable,
            uniqTable := (TrimUniqKey.mk ew elems, st.nodes.length) :: st.uniqTable } :=
        And.intro (Exists.intro [VSSDDNode.decomp elems] rfl)
          (And.intro (Exists.intro [ew] rfl)
            (And.intro (fun _ _ h => h) (fun _ _ h => List.mem_cons_of_mem _ h)))
      refine And.intro hExt (And.intro rfl (And.intro hinv.1 (And.intro (by dsimp only; rw [hlenS]; omega)
        (And.intro hAtNew.1 (And.intro hAtNew.2
          (And.intro (And.intro (by rw [hlenS]; omega)
            (And.intro (by rw [(hPref (by omega)).1]; exact hinv.2.1)
            (And.intro (by rw [(hPref (by omega)).1]; exact hinv.2.2.1)
            (And.intro (by rw [(hPref (by omega)).1]; exact hinv.2.2.2.1)
            (And.intro (by rw [(hPref (by omega)).1]; exact hinv.2.2.2.2.1) hlenE)))))
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
      . intro idx el hnd e he
        by_cases hlt : idx < st.nodes.length
        . rw [(hPref hlt).1] at hnd
          exact hinv.2.2.2.2.2.2.1 idx el hnd e he
        . by_cases heq : idx = st.nodes.length
          . subst heq; rw [hAtNew.1] at hnd; simp only [Option.some.injEq, VSSDDNode.decomp.injEq] at hnd
            subst hnd; exact hElWf e he
          . rw [List.getElem?_eq_none (by rw [hlenS]; omega)] at hnd; cases hnd
      . intro idx h4 hlt
        by_cases hltOld : idx < st.nodes.length
        . cases hinv.2.2.2.2.2.2.2.1 idx h4 hltOld with | intro el h1 =>
          cases h1 with | intro ew0 h2 =>
          refine Exists.intro el (Exists.intro ew0
            (And.intro (by rw [(hPref hltOld).1]; exact h2.1)
              (And.intro (by rw [(hPref hltOld).2]; exact h2.2.1) (fun k w hk hew => ?_))))
          have hOld := h2.2.2 k w hk hew
          refine And.intro (VSSDDRespectsAt.append_prefix (l2 := [VSSDDNode.decomp elems]) hltOld hOld.1)
            (fun e he => ?_)
          have hwfOld := hinv.2.2.2.2.2.2.1 idx el h2.1 e he
          have heChild := hOld.2 e he
          exact And.intro (fun hp4 => by rw [(hPref (by omega)).2]; exact heChild.1 hp4)
            (fun hs4 => by rw [(hPref (by omega)).2]; exact heChild.2 hs4)
        . have heq : idx = st.nodes.length := by rw [hlenS] at hlt; omega
          subst heq
          refine Exists.intro elems (Exists.intro ew
            (And.intro hAtNew.1 (And.intro hAtNew.2 (fun k w hk hew => ?_))))
          have hiso : vtreeIsIso (.node l r) w = true := (vtreeMinIsoId_eq_iff hkwNode hk).1 hew.symm
          have hpi := isoPerm_spec hv (vtreeNodeAtId_subtree hkwNode) (vtreeNodeAtId_subtree hk) hiso
          have hsh := vssdd_shift_invariance hkwNode hk hiso hpi hNewRespKw
          refine And.intro hsh.1 (fun e he => ?_)
          have hwfE := hElWf e he
          have hrE := hElResp e he
          refine And.intro (fun hp4 => ?_) (fun hs4 => ?_)
          . rcases hrE.1 with hbc | hnc
            . cases hbc with | intro b hb =>
              cases hinv.2.2.2.2.2.2.2.1 e.prime hp4 hwfE.1 with | intro _ h1 =>
              cases h1 with | intro _ h2 => rw [hb] at h2; cases h2.1
            . have hdlt : e.primeDelta < vtreeNodeCount (.node l r) := by
                simp [vtreeNodeCount]; omega
              have hps := preorder_shift_invariance hkwNode hk hiso hdlt
              cases hps.1 with | intro u1 h1 => cases h1 with | intro u2 h2 =>
              have hewEq : vtreeMinIsoId v (kw + e.primeDelta) = vtreeMinIsoId v (k + e.primeDelta) :=
                (vtreeMinIsoId_eq_iff h2.1 h2.2.1).2 h2.2.2
              rw [(hPref hwfE.1).2, hnc.2.2.2 hp4, hewEq]
          . rcases hrE.2 with hbc | hnc
            . cases hbc with | intro b hb =>
              cases hinv.2.2.2.2.2.2.2.1 e.sub hs4 hwfE.2 with | intro _ h1 =>
              cases h1 with | intro _ h2 => rw [hb] at h2; cases h2.1
            . have hdlt : e.subDelta < vtreeNodeCount (.node l r) := by
                simp [vtreeNodeCount]; omega
              have hps := preorder_shift_invariance hkwNode hk hiso hdlt
              cases hps.1 with | intro u1 h1 => cases h1 with | intro u2 h2 =>
              have hewEq : vtreeMinIsoId v (kw + e.subDelta) = vtreeMinIsoId v (k + e.subDelta) :=
                (vtreeMinIsoId_eq_iff h2.1 h2.2.1).2 h2.2.2
              rw [(hPref hwfE.2).2, hnc.2.2.2 hs4, hewEq]
      . intro uk idx hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hhead | hOld
        . rw [hhead.1, hhead.2]
          exact And.intro hinv.1 (And.intro (by rw [hlenS]; omega) (And.intro hAtNew.1 hAtNew.2))
        . have ho := hinv.2.2.2.2.2.2.2.2.1 uk idx hOld
          exact And.intro ho.1 (And.intro (by rw [hlenS]; have := ho.2.1; omega)
            (And.intro (by rw [(hPref ho.2.1).1]; exact ho.2.2.1)
              (by rw [(hPref ho.2.1).2]; exact ho.2.2.2)))
      . intro x
        rw [evalVSSDDAt_decomp hAtNew.1 hElWf]
        have hcong : elems.any (fun e =>
            evalVSSDDAt v newNodes x e.prime (kw + e.primeDelta) &&
            evalVSSDDAt v newNodes x e.sub (kw + e.subDelta)) =
            elems.any (fun e =>
              evalVSSDDAt v st.nodes x e.prime (kw + e.primeDelta) &&
              evalVSSDDAt v st.nodes x e.sub (kw + e.subDelta)) := by
          apply q_any_congr
          intro e he
          have hwfE := hElWf e he
          rw [evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfE.1,
            evalVSSDDAt_append_prefix v st.nodes [VSSDDNode.decomp elems] _ _ _ hwfE.2]
        rw [hcong]; exact hEval x
  have hExtFin : TrimStateExtends st stFin :=
    And.intro hInternProp.1.1 (And.intro hInternProp.1.2.1
      (And.intro (fun k i h => List.mem_cons_of_mem _ (hInternProp.1.2.2.1 k i h))
        hInternProp.1.2.2.2))
  have hRespU : VSSDDRespectsAt v stFin.nodes intern.2 kw := by
    cases hInternProp.2.2.2.2.2.2.2.2.1 intern.2 hInternProp.2.2.1 hInternProp.2.2.2.1 with
    | intro el h1 => cases h1 with | intro ew0 h2 =>
      have hewEq : ew0 = ew := Option.some.inj (h2.2.1.symm.trans hInternProp.2.2.2.2.2.1)
      subst hewEq
      exact (h2.2.2 kw (.node l r) hkwNode rfl).1
  refine And.intro hExtFin (And.intro ?_ (And.intro hInternProp.2.2.1
    (And.intro hInternProp.2.2.2.1 (And.intro hInternProp.2.2.2.2.2.1
      (And.intro hRespU hInternProp.2.2.2.2.2.2.2.2.2.2)))))
  refine And.intro hInternProp.2.2.2.2.2.2.1.1
    (And.intro hInternProp.2.2.2.2.2.2.1.2.1
    (And.intro hInternProp.2.2.2.2.2.2.1.2.2.1
    (And.intro hInternProp.2.2.2.2.2.2.1.2.2.2.1
    (And.intro hInternProp.2.2.2.2.2.2.1.2.2.2.2.1
    (And.intro hInternProp.2.2.2.2.2.2.1.2.2.2.2.2
    (And.intro hInternProp.2.2.2.2.2.2.2.1
    (And.intro hInternProp.2.2.2.2.2.2.2.2.1
    (And.intro hInternProp.2.2.2.2.2.2.2.2.2.1 ?_))))))))
  intro k0 idx0 hmem0
  simp only [List.mem_cons, Prod.mk.injEq] at hmem0
  rcases hmem0 with hhead0 | hOld
  . cases hhead0 with | intro hk0Eq hi0Eq =>
    subst hk0Eq; subst hi0Eq
    refine And.intro hInternProp.2.2.1 (And.intro hInternProp.2.2.2.1
      (And.intro hInternProp.2.2.2.2.2.1 ?_))
    intro ka kb kw2 w2 hra hrb hkw2 hnode2 hew2 he1 he2 x
    have hiso : vtreeIsIso w2 (.node l r) = true := (vtreeMinIsoId_eq_iff hnode2 hkwNode).1 hew2
    have hpi := isoPerm_spec hv (vtreeNodeAtId_subtree hnode2) (vtreeNodeAtId_subtree hkwNode) hiso
    have hRespW2 : VSSDDRespectsAt v stFin.nodes intern.2 kw2 := by
      cases hInternProp.2.2.2.2.2.2.2.2.1 intern.2 hInternProp.2.2.1 hInternProp.2.2.2.1 with
      | intro el h1 => cases h1 with | intro ew0 h2 =>
        have hewEq : ew0 = ew := Option.some.inj (h2.2.1.symm.trans hInternProp.2.2.2.2.2.1)
        subst hewEq
        exact (h2.2.2 kw2 w2 hnode2 hew2).1
    have hshOut := vssdd_shift_invariance hnode2 hkwNode hiso hpi hRespW2
    rw [hshOut.2 x, hInternProp.2.2.2.2.2.2.2.2.2.2
      (fun i => x (isoPerm hv (vtreeNodeAtId_subtree hnode2) (vtreeNodeAtId_subtree hkwNode) hiso i))]
    have hShiftArg : forall {nodes : List VSSDDNode} {a : ApplyAtom} {f : Bool} {kx ky : Nat},
        ApplyAtomRespects v nodes a f kx ->
        ApplyAtomRespects v nodes a f ky ->
        (a.isConst = true \/ (kw2 <= kx /\ kx < kw2 + vtreeNodeCount w2)) ->
        (a.isConst = true \/ (kw <= ky /\ ky < kw + vtreeNodeCount (.node l r))) ->
        (if a.isConst then 0 else kx - kw2) = (if a.isConst then 0 else ky - kw) ->
        evalApplyAtom v nodes
          (fun i => x (isoPerm hv (vtreeNodeAtId_subtree hnode2) (vtreeNodeAtId_subtree hkwNode) hiso i))
          a f ky =
          evalApplyAtom v nodes x a f kx := by
      intro nodes a f kx ky hrx hry hbx hby hrel
      cases a with
      | const b => rfl
      | lit _ | decomp _ =>
        have hbx' : kw2 <= kx /\ kx < kw2 + vtreeNodeCount w2 := by
          rcases hbx with h | h
          . cases h
          . exact h
        have hby' : kw <= ky /\ ky < kw + vtreeNodeCount (.node l r) := by
          rcases hby with h | h
          . cases h
          . exact h
        simp only [ApplyAtom.isConst, Bool.false_eq_true, ite_false] at hrel
        have hrLt : kx - kw2 < vtreeNodeCount w2 := by omega
        cases (vtreeSubtreeAtOffset_isSome_iff w2 (kx - kw2)).2 hrLt with | intro ux hux =>
        cases vtreeSubtreeAtOffset_iso hiso hux with | intro uy huy =>
        have hkxN : vtreeNodeAtId v kx = some ux := by
          have := vtreeNodeAtId_add hnode2 hrLt
          have hs : kw2 + (kx - kw2) = kx := by omega
          rw [hs] at this; rw [this]; exact hux
        have hkyN : vtreeNodeAtId v ky = some uy := by
          have hrLt2 : ky - kw < vtreeNodeCount (.node l r) := by omega
          have := vtreeNodeAtId_add hkwNode hrLt2
          have hs : kw + (ky - kw) = ky := by omega
          rw [hs, <- hrel] at this; rw [this]; exact huy.1
        have hpermD := isIsoPerm_desc hpi hux huy.1
        exact ((applyAtom_shift_invariance hkxN hkyN huy.2 hpermD hrx).2 x).symm
    have hg1 := vtreeLcaId_general hv hra hrb
    have hg0 := vtreeLcaId_general hv hr1 hr2
    dsimp only at hg1 hg0
    have hbx1 : a1.isConst = true \/ (kw2 <= ka /\ ka < kw2 + vtreeNodeCount w2) := by
      rcases hg1 with h | h
      . exact Or.inl h.1
      . cases h with | intro w0 hw0 =>
        have heq : w0 = w2 := Option.some.inj (hw0.1.symm.trans (by rw [<- hkw2]; exact hnode2))
        subst heq; rw [<- hkw2] at hw0; exact hw0.2.1
    have hbx2 : a2.isConst = true \/ (kw2 <= kb /\ kb < kw2 + vtreeNodeCount w2) := by
      rcases hg1 with h | h
      . exact Or.inl h.2.1
      . cases h with | intro w0 hw0 =>
        have heq : w0 = w2 := Option.some.inj (hw0.1.symm.trans (by rw [<- hkw2]; exact hnode2))
        subst heq; rw [<- hkw2] at hw0; exact hw0.2.2
    have hby1 : a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r)) := by
      rcases hg0 with h | h
      . exact Or.inl h.1
      . cases h with | intro w0 hw0 =>
        have heq : w0 = .node l r := Option.some.inj (hw0.1.symm.trans (by rw [<- hkwEq]; exact hkwNode))
        subst heq; rw [<- hkwEq] at hw0; exact hw0.2.1
    have hby2 : a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r)) := by
      rcases hg0 with h | h
      . exact Or.inl h.2.1
      . cases h with | intro w0 hw0 =>
        have heq : w0 = .node l r := Option.some.inj (hw0.1.symm.trans (by rw [<- hkwEq]; exact hkwNode))
        subst heq; rw [<- hkwEq] at hw0; exact hw0.2.2
    rw [hShiftArg hra hr1 hbx1 hby1 he1, hShiftArg hrb hr2 hbx2 hby2 he2]
  . rw [hInternProp.2.1] at hOld
    have ho := hinv.2.2.2.2.2.2.2.2.2 k0 idx0 hOld
    cases hInternProp.1.1 with | intro extraN hextraN =>
    cases hInternProp.1.2.1 with | intro extraE hextraE =>
    refine And.intro ho.1 (And.intro (by rw [hextraN, List.length_append]; omega)
      (And.intro (by
        have hltE : idx0 < st.nodeEw.length := by rw [hinv.2.2.2.2.2.1]; exact ho.2.1
        rw [hextraE, List.getElem?_append_left hltE]; exact ho.2.2.1)
      (fun ka kb kw2 w2 hra hrb hkw2 hnode2 hew2 he1 he2 x => ?_)))
    change evalVSSDDAt v intern.1.nodes x idx0 kw2 = _
    rw [hextraN, evalVSSDDAt_append_prefix v st.nodes extraN _ _ _ ho.2.1]
    exact ho.2.2.2 ka kb kw2 w2 hra hrb hkw2 hnode2 hew2 he1 he2 x


private abbrev TrimElemOK {n : Nat} (v l r : Vtree n) (kw : Nat) (st : TrimApplyState) (e : VSSDDElem) : Prop :=
  (((exists b, st.nodes[e.prime]? = some (.const b)) \/
     (1 <= e.primeDelta /\ e.primeDelta <= vtreeNodeCount l /\
      VSSDDRespectsAt v st.nodes e.prime (kw + e.primeDelta) /\
      (4 <= e.prime -> st.nodeEw[e.prime]? = some (vtreeMinIsoId v (kw + e.primeDelta))))) /\
   ((exists b, st.nodes[e.sub]? = some (.const b)) \/
     (vtreeNodeCount l < e.subDelta /\ e.subDelta <= vtreeNodeCount l + vtreeNodeCount r /\
      VSSDDRespectsAt v st.nodes e.sub (kw + e.subDelta) /\
      (4 <= e.sub -> st.nodeEw[e.sub]? = some (vtreeMinIsoId v (kw + e.subDelta))))))

/-- Helper: lifts element well-formedness, vtree-respect, `nodeEw`, and evaluation across `TrimStateExtends`. -/
private theorem trimApply_liftElem {n : Nat} {v l r : Vtree n} {G1 G2 : VSSDD}
    {op : Bool -> Bool -> Bool} {kw : Nat} {sA sB : TrimApplyState} {e : VSSDDElem}
    (hext : TrimStateExtends sA sB)
    (hinvA : TrimApplySoundInv v G1 G2 op sA)
    (hpLt : e.prime < sA.nodes.length) (hsLt : e.sub < sA.nodes.length)
    (hrE : TrimElemOK v l r kw sA e) :
    e.prime < sB.nodes.length /\ e.sub < sB.nodes.length /\
    TrimElemOK v l r kw sB e /\
    (forall x, evalVSSDDAt v sB.nodes x e.prime (kw + e.primeDelta) =
        evalVSSDDAt v sA.nodes x e.prime (kw + e.primeDelta)) /\
    (forall x, evalVSSDDAt v sB.nodes x e.sub (kw + e.subDelta) =
        evalVSSDDAt v sA.nodes x e.sub (kw + e.subDelta)) := by
  cases hext.1 with | intro exN hexN =>
  cases hext.2.1 with | intro exE hexE =>
  have hpLtE : e.prime < sA.nodeEw.length := by rw [hinvA.2.2.2.2.2.1]; exact hpLt
  have hsLtE : e.sub < sA.nodeEw.length := by rw [hinvA.2.2.2.2.2.1]; exact hsLt
  refine And.intro (by rw [hexN, List.length_append]; omega)
    (And.intro (by rw [hexN, List.length_append]; omega)
    (And.intro (And.intro ?_ ?_)
      (And.intro (fun x => by rw [hexN]; exact evalVSSDDAt_append_prefix v sA.nodes exN _ _ _ hpLt)
        (fun x => by rw [hexN]; exact evalVSSDDAt_append_prefix v sA.nodes exN _ _ _ hsLt))))
  . rcases hrE.1 with hbc | hnc
    . cases hbc with | intro b hb =>
      exact Or.inl (Exists.intro b (by rw [hexN, List.getElem?_append_left hpLt]; exact hb))
    . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1
        (And.intro (by rw [hexN]; exact VSSDDRespectsAt.append_prefix (l2 := exN) hpLt hnc.2.2.1)
          (fun h4 => by rw [hexE, List.getElem?_append_left hpLtE]; exact hnc.2.2.2 h4))))
  . rcases hrE.2 with hbc | hnc
    . cases hbc with | intro b hb =>
      exact Or.inl (Exists.intro b (by rw [hexN, List.getElem?_append_left hsLt]; exact hb))
    . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1
        (And.intro (by rw [hexN]; exact VSSDDRespectsAt.append_prefix (l2 := exN) hsLt hnc.2.2.1)
          (fun h4 => by rw [hexE, List.getElem?_append_left hsLtE]; exact hnc.2.2.2 h4))))

private abbrev TrimSoundRecSpec {n : Nat} (v l r : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat)) : Prop :=
  forall (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 : Nat) (bOp : Bool) (st : TrimApplyState),
    TrimApplySoundInv v G1 G2 op st ->
    ApplyAtomRespects v G1.nodes a1 f1 k1 ->
    ApplyAtomRespects v G2.nodes a2 f2 k2 ->
    vtreeLcaSize v k1 k2 < vtreeNodeCount (.node l r) ->
    let res := recCall a1 a2 f1 f2 k1 k2 bOp st
    TrimStateExtends st res.1 /\
    TrimApplySoundInv v G1 G2 op res.1 /\
    res.2.1 < res.1.nodes.length /\
    VSSDDRespectsAt v res.1.nodes res.2.1 res.2.2 /\
    ((res.2.2 = 0 /\ exists b, res.1.nodes[res.2.1]? = some (.const b)) \/
     (res.2.2 = vtreeLcaId v k1 k2 /\
       (4 <= res.2.1 -> res.1.nodeEw[res.2.1]? = some (vtreeMinIsoId v res.2.2)))) /\
    (forall x : Fin n -> Bool,
      evalVSSDDAt v res.1.nodes x res.2.1 res.2.2 =
        (if bOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x a1 f1 k1)
          (evalApplyAtom v G2.nodes x a2 f2 k2))

private abbrev TrimChildBounds {n : Nat} (v l r : Vtree n) (kw : Nat) (ex1 ex2 : List ExpandedElem) : Prop :=
  forall (e1 e2 : ExpandedElem),
    Membership.mem ex1 e1 -> Membership.mem ex2 e2 ->
    vtreeLcaSize v e1.kp e2.kp < vtreeNodeCount (.node l r) /\
    vtreeLcaSize v e1.ks e2.ks < vtreeNodeCount (.node l r) /\
    (vtreeLcaId v e1.kp e2.kp = 0 \/
      (kw < vtreeLcaId v e1.kp e2.kp /\ vtreeLcaId v e1.kp e2.kp < kw + 1 + vtreeNodeCount l)) /\
    (vtreeLcaId v e1.ks e2.ks = 0 \/
      (kw + 1 + vtreeNodeCount l <= vtreeLcaId v e1.ks e2.ks /\
       vtreeLcaId v e1.ks e2.ks < kw + vtreeNodeCount (.node l r)))

private abbrev TrimInnerPost {n : Nat} (v l r : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool)
    (kw : Nat) (isOp : Bool) (x1 : ExpandedElem) (sub2 : List ExpandedElem)
    (s0 : TrimApplyState) (res : Prod TrimApplyState (List VSSDDElem)) : Prop :=
  TrimStateExtends s0 res.1 /\
  TrimApplySoundInv v G1 G2 op res.1 /\
  (forall e, Membership.mem res.2 e ->
    e.prime < res.1.nodes.length /\ e.sub < res.1.nodes.length /\
    TrimElemOK v l r kw res.1 e /\
    (exists x2, Membership.mem sub2 x2 /\
      (forall x, evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) =
        (evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp &&
         evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp)) /\
      (forall x, evalVSSDDAt v res.1.nodes x e.sub (kw + e.subDelta) =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks)
          (evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks))) /\
    (exists x, evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) = true)) /\
  (forall x2 x, Membership.mem sub2 x2 ->
    evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp = true ->
    evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp = true ->
    exists e, Membership.mem res.2 e /\
      evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) = true /\
      evalVSSDDAt v res.1.nodes x e.sub (kw + e.subDelta) =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks)
          (evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks)) /\
  (forall (i j : Fin res.2.length), i.val < j.val -> forall x,
    Not (evalVSSDDAt v res.1.nodes x res.2[i].prime (kw + res.2[i].primeDelta) = true /\
         evalVSSDDAt v res.1.nodes x res.2[j].prime (kw + res.2[j].primeDelta) = true))

private abbrev TrimOuterPost {n : Nat} (v l r : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool)
    (kw : Nat) (isOp : Bool) (ex2 sub1 : List ExpandedElem)
    (s0 : TrimApplyState) (res : Prod TrimApplyState (List VSSDDElem)) : Prop :=
  TrimStateExtends s0 res.1 /\
  TrimApplySoundInv v G1 G2 op res.1 /\
  (forall e, Membership.mem res.2 e ->
    e.prime < res.1.nodes.length /\ e.sub < res.1.nodes.length /\
    TrimElemOK v l r kw res.1 e /\
    (exists x1 x2, Membership.mem sub1 x1 /\ Membership.mem ex2 x2 /\
      (forall x, evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) =
        (evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp &&
         evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp)) /\
      (forall x, evalVSSDDAt v res.1.nodes x e.sub (kw + e.subDelta) =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks)
          (evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks))) /\
    (exists x, evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) = true)) /\
  (forall x1 x2 x, Membership.mem sub1 x1 -> Membership.mem ex2 x2 ->
    evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp = true ->
    evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp = true ->
    exists e, Membership.mem res.2 e /\
      evalVSSDDAt v res.1.nodes x e.prime (kw + e.primeDelta) = true /\
      evalVSSDDAt v res.1.nodes x e.sub (kw + e.subDelta) =
        (if isOp then op else Bool.and)
          (evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks)
          (evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks)) /\
  (forall (i j : Fin res.2.length), i.val < j.val -> forall x,
    Not (evalVSSDDAt v res.1.nodes x res.2[i].prime (kw + res.2[i].primeDelta) = true /\
         evalVSSDDAt v res.1.nodes x res.2[j].prime (kw + res.2[j].primeDelta) = true))

/-- Helper: soundness of the inner loop `applyTrimmedInner` parameterized by an abstract recursive step. -/
private theorem applyTrimmedInner_sound {n : Nat} {v l r : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (op : Bool -> Bool -> Bool) (kw : Nat) (isOp : Bool)
    (hkw : vtreeNodeAtId v kw = some (.node l r))
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (hrec : TrimSoundRecSpec v l r G1 G2 op recCall)
    (ex1 ex2 : List ExpandedElem)
    (hx1Spec : forall e1, Membership.mem ex1 e1 ->
      ApplyAtomRespects v G1.nodes e1.pAtom e1.pf e1.kp /\
      ApplyAtomRespects v G1.nodes e1.sAtom e1.sf e1.ks)
    (hx2Spec : forall e2, Membership.mem ex2 e2 ->
      ApplyAtomRespects v G2.nodes e2.pAtom e2.pf e2.kp /\
      ApplyAtomRespects v G2.nodes e2.sAtom e2.sf e2.ks)
    (hChildBounds : TrimChildBounds v l r kw ex1 ex2)
    (x1 : ExpandedElem) (hx1 : Membership.mem ex1 x1)
    (sub2 : List ExpandedElem)
    (hsub2Mem : forall x2, Membership.mem sub2 x2 -> Membership.mem ex2 x2)
    (hsub2Disj : forall (i j : Fin sub2.length), i.val < j.val -> forall x,
      Not (evalApplyAtom v G2.nodes x sub2[i].pAtom sub2[i].pf sub2[i].kp = true /\
           evalApplyAtom v G2.nodes x sub2[j].pAtom sub2[j].pf sub2[j].kp = true))
    (s0 : TrimApplyState) (hinv0 : TrimApplySoundInv v G1 G2 op s0) :
    TrimInnerPost v l r G1 G2 op kw isOp x1 sub2 s0
      (applyTrimmedInner v G1 G2 op kw isOp recCall x1 sub2 s0) := by
  induction sub2 generalizing s0 with
  | nil =>
    dsimp only [applyTrimmedInner]
    refine And.intro (trimStateExtends_refl s0) (And.intro hinv0
      (And.intro (fun _ he => by cases he) (And.intro (fun _ _ h => by cases h)
        (fun i => False.elim (by have := i.isLt; simp at this)))))
  | cons x2 rest2 ih2 =>
    suffices hmain : forall (res : Prod TrimApplyState (List VSSDDElem)),
        applyTrimmedInner v G1 G2 op kw isOp recCall x1 (x2 :: rest2) s0 = res ->
        TrimInnerPost v l r G1 G2 op kw isOp x1 (x2 :: rest2) s0 res from
      hmain _ rfl
    intro res hresEq
    have hx2 : Membership.mem ex2 x2 := hsub2Mem x2 List.mem_cons_self
    have hcb := hChildBounds x1 x2 hx1 hx2
    have h1s := hx1Spec x1 hx1
    have h2s := hx2Spec x2 hx2
    have hpr := hrec x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false s0 hinv0 h1s.1 h2s.1 hcb.1
    dsimp only at hpr
    let pr := recCall x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false s0
    have hRestDisj : forall (i j : Fin rest2.length), i.val < j.val -> forall x,
        Not (evalApplyAtom v G2.nodes x rest2[i].pAtom rest2[i].pf rest2[i].kp = true /\
             evalApplyAtom v G2.nodes x rest2[j].pAtom rest2[j].pf rest2[j].kp = true) :=
      fun i j hij x => hsub2Disj (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))
        (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt)) (Nat.succ_lt_succ hij) x
    have hDisjHead : forall x2', Membership.mem rest2 x2' -> forall x,
        Not (evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp = true /\
             evalApplyAtom v G2.nodes x x2'.pAtom x2'.pf x2'.kp = true) := by
      intro x2' hx2' x
      cases List.mem_iff_getElem.1 hx2' with | intro j hj =>
      cases hj with | intro hjlt hjeq =>
      have := hsub2Disj (Fin.mk 0 (Nat.zero_lt_succ _))
        (Fin.mk (j + 1) (Nat.succ_lt_succ hjlt)) (Nat.zero_lt_succ _) x
      simpa [hjeq] using this
    unfold applyTrimmedInner at hresEq
    dsimp only at hresEq
    change (if vssddConsistentAt pr.1.nodes pr.2.1 = true then _ else _) = res at hresEq
    by_cases hcons : vssddConsistentAt pr.1.nodes pr.2.1 = true
    . simp only [hcons, ite_true] at hresEq
      have hsr := hrec x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp pr.1 hpr.2.1 h1s.2 h2s.2 hcb.2.1
      dsimp only at hsr
      let sr := recCall x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp pr.1
      have hrest := ih2 (fun y hy => hsub2Mem y (List.mem_cons_of_mem _ hy)) hRestDisj sr.1 hsr.2.1
      let pd := if pr.2.2 == 0 then 0 else pr.2.2 - kw
      let sd := if sr.2.2 == 0 then 0 else sr.2.2 - kw
      let headEl := VSSDDElem.mk pr.2.1 pd sr.2.1 sd
      let tailRes := applyTrimmedInner v G1 G2 op kw isOp recCall x1 rest2 sr.1
      have hresPair : res = (tailRes.1, headEl :: tailRes.2) := hresEq.symm
      subst hresPair
      have hpDeltaSpec : (exists b, pr.1.nodes[pr.2.1]? = some (.const b)) \/
          (1 <= pd /\ pd <= vtreeNodeCount l /\ kw + pd = pr.2.2 /\
           VSSDDRespectsAt v pr.1.nodes pr.2.1 (kw + pd) /\
           (4 <= pr.2.1 -> pr.1.nodeEw[pr.2.1]? = some (vtreeMinIsoId v (kw + pd)))) := by
        rcases hpr.2.2.2.2.1 with h0 | hpos
        . exact Or.inl h0.2
        . rcases hcb.2.2.1 with hl0 | hlB
          . rw [hl0] at hpos
            have hrr := hpr.2.2.2.1; rw [hpos.1, VSSDDRespectsAt] at hrr
            cases hnd : pr.1.nodes[pr.2.1]? with
            | none => rw [hnd] at hrr; exact False.elim hrr
            | some nd =>
              cases nd with
              | const b => exact Or.inl (Exists.intro b rfl)
              | lit _ =>
                rw [hnd] at hrr; cases hrr with | intro _ h1 => simp [vtreeNodeAtId] at h1
              | decomp _ =>
                rw [hnd] at hrr; cases hrr with | intro _ h1 => cases h1 with | intro _ h2 =>
                simp [vtreeNodeAtId] at h2
          . have hne : (pr.2.2 == 0) = false := by
              have := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hkw)).1
              rw [hpos.1]; simp; omega
            have hpdEq : pd = pr.2.2 - kw := by simp [pd, hne]
            have hsum : kw + pd = pr.2.2 := by rw [hpdEq, hpos.1]; omega
            exact Or.inr (And.intro (by rw [hpdEq, hpos.1]; omega)
              (And.intro (by rw [hpdEq, hpos.1]; omega)
                (And.intro hsum (And.intro (by rw [hsum]; exact hpr.2.2.2.1)
                  (fun h4 => by rw [hsum]; exact hpos.2 h4)))))
      have hsDeltaSpec : (exists b, sr.1.nodes[sr.2.1]? = some (.const b)) \/
          (vtreeNodeCount l < sd /\ sd <= vtreeNodeCount l + vtreeNodeCount r /\ kw + sd = sr.2.2 /\
           VSSDDRespectsAt v sr.1.nodes sr.2.1 (kw + sd) /\
           (4 <= sr.2.1 -> sr.1.nodeEw[sr.2.1]? = some (vtreeMinIsoId v (kw + sd)))) := by
        have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
        rcases hsr.2.2.2.2.1 with h0 | hpos
        . exact Or.inl h0.2
        . rcases hcb.2.2.2 with hl0 | hlB
          . rw [hl0] at hpos
            have hrr := hsr.2.2.2.1; rw [hpos.1, VSSDDRespectsAt] at hrr
            cases hnd : sr.1.nodes[sr.2.1]? with
            | none => rw [hnd] at hrr; exact False.elim hrr
            | some nd =>
              cases nd with
              | const b => exact Or.inl (Exists.intro b rfl)
              | lit _ =>
                rw [hnd] at hrr; cases hrr with | intro _ h1 => simp [vtreeNodeAtId] at h1
              | decomp _ =>
                rw [hnd] at hrr; cases hrr with | intro _ h1 => cases h1 with | intro _ h2 =>
                simp [vtreeNodeAtId] at h2
          . have hne : (sr.2.2 == 0) = false := by
              have := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hkw)).1
              rw [hpos.1]; simp; omega
            have hsdEq : sd = sr.2.2 - kw := by simp [sd, hne]
            have hsum : kw + sd = sr.2.2 := by rw [hsdEq, hpos.1]; omega
            exact Or.inr (And.intro (by rw [hsdEq, hpos.1]; omega)
              (And.intro (by rw [hsdEq, hpos.1]; omega)
                (And.intro hsum (And.intro (by rw [hsum]; exact hsr.2.2.2.1)
                  (fun h4 => by rw [hsum]; exact hpos.2 h4)))))
      have hExtSrRest : TrimStateExtends sr.1 tailRes.1 := hrest.1
      have hExtPrRest : TrimStateExtends pr.1 tailRes.1 := trimStateExtends_trans hsr.1 hExtSrRest
      have hHeadAtSr : headEl.prime < sr.1.nodes.length /\ headEl.sub < sr.1.nodes.length /\
          TrimElemOK v l r kw sr.1 headEl := by
        cases hsr.1.1 with | intro exN hexN =>
        cases hsr.1.2.1 with | intro exE hexE =>
        have hpLtE : pr.2.1 < pr.1.nodeEw.length := by rw [hpr.2.1.2.2.2.2.2.1]; exact hpr.2.2.1
        refine And.intro (by
            dsimp only [headEl]; rw [hexN, List.length_append]
            exact Nat.lt_of_lt_of_le hpr.2.2.1 (Nat.le_add_right _ _))
          (And.intro hsr.2.2.1 (And.intro ?_ ?_))
        . rcases hpDeltaSpec with hbc | hnc
          . cases hbc with | intro b hb =>
            exact Or.inl (Exists.intro b (by rw [hexN, List.getElem?_append_left hpr.2.2.1]; exact hb))
          . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1
              (And.intro
                (by rw [hexN]; exact VSSDDRespectsAt.append_prefix (l2 := exN) hpr.2.2.1 hnc.2.2.2.1)
                (fun h4 => by rw [hexE, List.getElem?_append_left hpLtE]; exact hnc.2.2.2.2 h4))))
        . rcases hsDeltaSpec with hbc | hnc
          . exact Or.inl hbc
          . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1 hnc.2.2.2))
      have hHeadLift := trimApply_liftElem hExtSrRest hsr.2.1 hHeadAtSr.1 hHeadAtSr.2.1 hHeadAtSr.2.2
      have hHeadEvalP : forall x,
          evalVSSDDAt v tailRes.1.nodes x headEl.prime (kw + headEl.primeDelta) =
          (evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp &&
           evalApplyAtom v G2.nodes x x2.pAtom x2.pf x2.kp) := by
        intro x
        cases hExtPrRest.1 with | intro exN hexN =>
        rw [hexN, evalVSSDDAt_append_prefix v pr.1.nodes exN _ _ _ hpr.2.2.1]
        rcases hpDeltaSpec with hbc | hnc
        . cases hbc with | intro b hb =>
          rw [evalVSSDDAt_const _ _ _ hb]
          have he := hpr.2.2.2.2.2 x
          rw [evalVSSDDAt_const _ _ _ hb] at he; simpa using he
        . rw [hnc.2.2.1]; simpa using hpr.2.2.2.2.2 x
      have hHeadEvalS : forall x,
          evalVSSDDAt v tailRes.1.nodes x headEl.sub (kw + headEl.subDelta) =
          (if isOp then op else Bool.and)
            (evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks)
            (evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks) := by
        intro x
        cases hExtSrRest.1 with | intro exN hexN =>
        rw [hexN, evalVSSDDAt_append_prefix v sr.1.nodes exN _ _ _ hsr.2.2.1]
        rcases hsDeltaSpec with hbc | hnc
        . cases hbc with | intro b hb =>
          rw [evalVSSDDAt_const _ _ _ hb]
          have he := hsr.2.2.2.2.2 x
          rw [evalVSSDDAt_const _ _ _ hb] at he; exact he
        . rw [hnc.2.2.1]; exact hsr.2.2.2.2.2 x
      have hHeadSat : exists x, evalVSSDDAt v tailRes.1.nodes x
          headEl.prime (kw + headEl.primeDelta) = true := by
        cases (vssddConsistentAt_iff_sat hv hpr.2.2.2.1).1 hcons with | intro x hx =>
        refine Exists.intro x ?_
        rw [hHeadEvalP x]
        have := hpr.2.2.2.2.2 x; simp only [Bool.false_eq_true, ite_false] at this
        rw [<- this]; exact hx
      refine And.intro (trimStateExtends_trans hpr.1 hExtPrRest)
        (And.intro hrest.2.1 (And.intro ?_ (And.intro ?_ ?_)))
      . intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hmemR
        . exact And.intro hHeadLift.1 (And.intro hHeadLift.2.1 (And.intro hHeadLift.2.2.1
            (And.intro (Exists.intro x2 (And.intro List.mem_cons_self
              (And.intro hHeadEvalP hHeadEvalS))) hHeadSat)))
        . have hr := hrest.2.2.1 e hmemR
          cases hr.2.2.2.1 with | intro x2' hx2' =>
          exact And.intro hr.1 (And.intro hr.2.1 (And.intro hr.2.2.1
            (And.intro (Exists.intro x2' (And.intro (List.mem_cons_of_mem _ hx2'.1) hx2'.2))
              hr.2.2.2.2)))
      . intro x2' x hx2' hp1 hp2
        simp only [List.mem_cons] at hx2'
        rcases hx2' with rfl | hmemR
        . exact Exists.intro headEl (And.intro List.mem_cons_self
            (And.intro (by rw [hHeadEvalP x, hp1, hp2]; rfl) (hHeadEvalS x)))
        . cases hrest.2.2.2.1 x2' x hmemR hp1 hp2 with | intro e he =>
          exact Exists.intro e (And.intro (List.mem_cons_of_mem _ he.1) he.2)
      . intro i j hij x hboth
        cases i with | mk iv hiLt =>
        cases j with | mk jv hjLt =>
        dsimp only at hij hboth
        cases iv with
        | zero =>
          cases jv with
          | zero => omega
          | succ j' =>
            have hj'Lt : j' < tailRes.2.length := by simp only [List.length_cons] at hjLt; omega
            have h1 := hboth.1; simp only [Fin.getElem_fin, List.getElem_cons_zero] at h1; rw [hHeadEvalP x] at h1
            have h2 := hboth.2; simp only [Fin.getElem_fin, List.getElem_cons_succ] at h2
            have hrel := hrest.2.2.1 _ (List.getElem_mem hj'Lt)
            cases hrel.2.2.2.1 with | intro x2' hx2' =>
            rw [hx2'.2.1 x] at h2
            exact hDisjHead x2' hx2'.1 x
              (And.intro ((Bool.and_eq_true _ _).mp h1).2 ((Bool.and_eq_true _ _).mp h2).2)
        | succ i' =>
          cases jv with
          | zero => omega
          | succ j' =>
            have hi'Lt : i' < tailRes.2.length := by simp only [List.length_cons] at hiLt; omega
            have hj'Lt : j' < tailRes.2.length := by simp only [List.length_cons] at hjLt; omega
            have h1 := hboth.1; simp only [Fin.getElem_fin, List.getElem_cons_succ] at h1
            have h2 := hboth.2; simp only [Fin.getElem_fin, List.getElem_cons_succ] at h2
            exact hrest.2.2.2.2 (Fin.mk i' hi'Lt) (Fin.mk j' hj'Lt) (Nat.lt_of_succ_lt_succ hij) x (And.intro h1 h2)
    . simp only [Bool.eq_false_iff.2 hcons, Bool.false_eq_true, ite_false] at hresEq
      subst hresEq
      have hrest := ih2 (fun y hy => hsub2Mem y (List.mem_cons_of_mem _ hy)) hRestDisj pr.1 hpr.2.1
      refine And.intro (trimStateExtends_trans hpr.1 hrest.1)
        (And.intro hrest.2.1 (And.intro ?_ (And.intro ?_ hrest.2.2.2.2)))
      . intro e he
        have hr := hrest.2.2.1 e he
        cases hr.2.2.2.1 with | intro x2' hx2' =>
        exact And.intro hr.1 (And.intro hr.2.1 (And.intro hr.2.2.1
          (And.intro (Exists.intro x2' (And.intro (List.mem_cons_of_mem _ hx2'.1) hx2'.2))
            hr.2.2.2.2)))
      . intro x2' x hx2' hp1 hp2
        simp only [List.mem_cons] at hx2'
        rcases hx2' with rfl | hmemR
        . exfalso
          have hsat : exists y, evalVSSDDAt v pr.1.nodes y pr.2.1 pr.2.2 = true := by
            refine Exists.intro x ?_
            have := hpr.2.2.2.2.2 x; simp only [Bool.false_eq_true, ite_false] at this
            rw [this, hp1, hp2]; rfl
          exact hcons ((vssddConsistentAt_iff_sat hv hpr.2.2.2.1).2 hsat)
        . exact hrest.2.2.2.1 x2' x hmemR hp1 hp2

/-- Helper: soundness of the outer loop `applyTrimmedOuter` parameterized by an abstract recursive step. -/
private theorem applyTrimmedOuter_sound {n : Nat} {v l r : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (op : Bool -> Bool -> Bool) (kw : Nat) (isOp : Bool)
    (hkw : vtreeNodeAtId v kw = some (.node l r))
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (hrec : TrimSoundRecSpec v l r G1 G2 op recCall)
    (ex1 ex2 : List ExpandedElem)
    (hx1Spec : forall e1, Membership.mem ex1 e1 ->
      ApplyAtomRespects v G1.nodes e1.pAtom e1.pf e1.kp /\
      ApplyAtomRespects v G1.nodes e1.sAtom e1.sf e1.ks)
    (hx2Spec : forall e2, Membership.mem ex2 e2 ->
      ApplyAtomRespects v G2.nodes e2.pAtom e2.pf e2.kp /\
      ApplyAtomRespects v G2.nodes e2.sAtom e2.sf e2.ks)
    (hex2Disj : forall (i j : Fin ex2.length), i.val < j.val -> forall x,
      Not (evalApplyAtom v G2.nodes x ex2[i].pAtom ex2[i].pf ex2[i].kp = true /\
           evalApplyAtom v G2.nodes x ex2[j].pAtom ex2[j].pf ex2[j].kp = true))
    (hChildBounds : TrimChildBounds v l r kw ex1 ex2)
    (sub1 : List ExpandedElem)
    (hsub1Mem : forall x1, Membership.mem sub1 x1 -> Membership.mem ex1 x1)
    (hsub1Disj : forall (i j : Fin sub1.length), i.val < j.val -> forall x,
      Not (evalApplyAtom v G1.nodes x sub1[i].pAtom sub1[i].pf sub1[i].kp = true /\
           evalApplyAtom v G1.nodes x sub1[j].pAtom sub1[j].pf sub1[j].kp = true))
    (s0 : TrimApplyState) (hinv0 : TrimApplySoundInv v G1 G2 op s0) :
    TrimOuterPost v l r G1 G2 op kw isOp ex2 sub1 s0
      (applyTrimmedOuter v G1 G2 op kw isOp recCall ex2 sub1 s0) := by
  induction sub1 generalizing s0 with
  | nil =>
    dsimp only [applyTrimmedOuter]
    refine And.intro (trimStateExtends_refl s0) (And.intro hinv0
      (And.intro (fun _ he => by cases he) (And.intro (fun _ _ _ h => by cases h)
        (fun i => False.elim (by have := i.isLt; simp at this)))))
  | cons x1 rest1 ih1 =>
    have hx1 : Membership.mem ex1 x1 := hsub1Mem x1 List.mem_cons_self
    have hRestDisj : forall (i j : Fin rest1.length), i.val < j.val -> forall x,
        Not (evalApplyAtom v G1.nodes x rest1[i].pAtom rest1[i].pf rest1[i].kp = true /\
             evalApplyAtom v G1.nodes x rest1[j].pAtom rest1[j].pf rest1[j].kp = true) :=
      fun i j hij x => hsub1Disj (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))
        (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt)) (Nat.succ_lt_succ hij) x
    have hDisjHead : forall x1', Membership.mem rest1 x1' -> forall x,
        Not (evalApplyAtom v G1.nodes x x1.pAtom x1.pf x1.kp = true /\
             evalApplyAtom v G1.nodes x x1'.pAtom x1'.pf x1'.kp = true) := by
      intro x1' hx1' x
      cases List.mem_iff_getElem.1 hx1' with | intro j hj =>
      cases hj with | intro hjlt hjeq =>
      have := hsub1Disj (Fin.mk 0 (Nat.zero_lt_succ _))
        (Fin.mk (j + 1) (Nat.succ_lt_succ hjlt)) (Nat.zero_lt_succ _) x
      simpa [hjeq] using this
    have hr1In := applyTrimmedInner_sound hv op kw isOp hkw recCall hrec ex1 ex2
      hx1Spec hx2Spec hChildBounds x1 hx1 ex2 (fun _ h => h) hex2Disj s0 hinv0
    let r1 := applyTrimmedInner v G1 G2 op kw isOp recCall x1 ex2 s0
    have hr2Out := ih1 (fun y hy => hsub1Mem y (List.mem_cons_of_mem _ hy)) hRestDisj r1.1 hr1In.2.1
    let r2 := applyTrimmedOuter v G1 G2 op kw isOp recCall ex2 rest1 r1.1
    suffices hmain : forall (res : Prod TrimApplyState (List VSSDDElem)),
        res = (r2.1, r1.2 ++ r2.2) ->
        TrimOuterPost v l r G1 G2 op kw isOp ex2 (x1 :: rest1) s0 res from
      hmain _ rfl
    intro res hresEq; subst hresEq
    refine And.intro (trimStateExtends_trans hr1In.1 hr2Out.1)
      (And.intro hr2Out.2.1 (And.intro ?_ (And.intro ?_ ?_)))
    . intro e he
      rcases List.mem_append.1 he with he1 | he2
      . have h := hr1In.2.2.1 e he1
        have hL := trimApply_liftElem hr2Out.1 hr1In.2.1 h.1 h.2.1 h.2.2.1
        cases h.2.2.2.1 with | intro x2 hx2 =>
        cases h.2.2.2.2 with | intro xSat hxSat =>
        exact And.intro hL.1 (And.intro hL.2.1 (And.intro hL.2.2.1
          (And.intro (Exists.intro x1 (Exists.intro x2 (And.intro List.mem_cons_self
            (And.intro hx2.1 (And.intro (fun x => by rw [hL.2.2.2.1 x]; exact hx2.2.1 x)
              (fun x => by rw [hL.2.2.2.2 x]; exact hx2.2.2 x))))))
            (Exists.intro xSat (by rw [hL.2.2.2.1 xSat]; exact hxSat)))))
      . have h := hr2Out.2.2.1 e he2
        cases h.2.2.2.1 with | intro x1' h1 => cases h1 with | intro x2 h2 =>
        exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
          (And.intro (Exists.intro x1' (Exists.intro x2
            (And.intro (List.mem_cons_of_mem _ h2.1) h2.2))) h.2.2.2.2)))
    . intro x1' x2 x hx1' hx2 hp1 hp2
      simp only [List.mem_cons] at hx1'
      rcases hx1' with rfl | hmemR
      . cases hr1In.2.2.2.1 x2 x hx2 hp1 hp2 with | intro e he =>
        have h := hr1In.2.2.1 e he.1
        have hL := trimApply_liftElem hr2Out.1 hr1In.2.1 h.1 h.2.1 h.2.2.1
        exact Exists.intro e (And.intro (List.mem_append_left _ he.1)
          (And.intro (by rw [hL.2.2.2.1 x]; exact he.2.1)
            (by rw [hL.2.2.2.2 x]; exact he.2.2)))
      . cases hr2Out.2.2.2.1 x1' x2 x hmemR hx2 hp1 hp2 with | intro e he =>
        exact Exists.intro e (And.intro (List.mem_append_right _ he.1) he.2)
    . intro i j hij x hboth
      dsimp only at hboth
      simp only [Fin.getElem_fin] at hboth
      have hiLtA : i.val < (r1.2 ++ r2.2).length := i.isLt
      have hjLtA : j.val < (r1.2 ++ r2.2).length := j.isLt
      by_cases hjL : j.val < r1.2.length
      . have hiL : i.val < r1.2.length := by omega
        have h1 := hboth.1; have h2 := hboth.2
        rw [List.getElem_append_left hiL] at h1
        rw [List.getElem_append_left hjL] at h2
        have hiIn := hr1In.2.2.1 _ (List.getElem_mem hiL)
        have hjIn := hr1In.2.2.1 _ (List.getElem_mem hjL)
        have hLi := trimApply_liftElem hr2Out.1 hr1In.2.1 hiIn.1 hiIn.2.1 hiIn.2.2.1
        have hLj := trimApply_liftElem hr2Out.1 hr1In.2.1 hjIn.1 hjIn.2.1 hjIn.2.2.1
        rw [hLi.2.2.2.1 x] at h1; rw [hLj.2.2.2.1 x] at h2
        exact hr1In.2.2.2.2 (Fin.mk i.val hiL) (Fin.mk j.val hjL) hij x (And.intro h1 h2)
      . by_cases hiL : i.val < r1.2.length
        . have hjR : j.val - r1.2.length < r2.2.length := by
            simp only [List.length_append] at hjLtA; omega
          have h1 := hboth.1; have h2 := hboth.2
          rw [List.getElem_append_left hiL] at h1
          rw [List.getElem_append_right (by omega : r1.2.length <= j.val)] at h2
          have hiIn := hr1In.2.2.1 _ (List.getElem_mem hiL)
          have hLi := trimApply_liftElem hr2Out.1 hr1In.2.1 hiIn.1 hiIn.2.1 hiIn.2.2.1
          rw [hLi.2.2.2.1 x] at h1
          cases hiIn.2.2.2.1 with | intro x2 hx2 =>
          rw [hx2.2.1 x] at h1
          have hjOut := hr2Out.2.2.1 _ (List.getElem_mem hjR)
          cases hjOut.2.2.2.1 with | intro x1' h1' => cases h1' with | intro x2' h2' =>
          rw [h2'.2.2.1 x] at h2
          exact hDisjHead x1' h2'.1 x
            (And.intro ((Bool.and_eq_true _ _).mp h1).1 ((Bool.and_eq_true _ _).mp h2).1)
        . have hiR : i.val - r1.2.length < r2.2.length := by
            simp only [List.length_append] at hiLtA; omega
          have hjR : j.val - r1.2.length < r2.2.length := by
            simp only [List.length_append] at hjLtA; omega
          have h1 := hboth.1; have h2 := hboth.2
          rw [List.getElem_append_right (by omega : r1.2.length <= i.val)] at h1
          rw [List.getElem_append_right (by omega : r1.2.length <= j.val)] at h2
          exact hr2Out.2.2.2.2 (Fin.mk (i.val - r1.2.length) hiR)
            (Fin.mk (j.val - r1.2.length) hjR) (Nat.sub_lt_sub_right (by omega : r1.2.length <= i.val) hij) x
            (And.intro h1 h2)

private theorem nonBase_lca_node {n : Nat} {v : Vtree n} {nodes1 nodes2 : List VSSDDNode}
    {a1 a2 : ApplyAtom} {f1 f2 : Bool} {k1 k2 : Nat}
    (hv : v.IsValid)
    (hr1 : ApplyAtomRespects v nodes1 a1 f1 k1)
    (hr2 : ApplyAtomRespects v nodes2 a2 f2 k2)
    (hbaseF : isTrimmedBase a1 a2 k1 k2 = false) :
    let kw := vtreeLcaId v k1 k2
    exists l r : Vtree n,
      vtreeNodeAtId v kw = some (.node l r) /\
      (a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r))) /\
      (a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r))) := by
  dsimp only
  let kw := vtreeLcaId v k1 k2
  rcases vtreeLcaId_general hv hr1 hr2 with h00 | hw
  . cases a1 with
    | lit _ | decomp _ => cases h00.1
    | const _ =>
      cases a2 with
      | lit _ | decomp _ => cases h00.2.1
      | const _ => have hk10 : k1 = 0 := hr1.2; simp [isTrimmedBase, hk10] at hbaseF
  . cases hw with | intro w hw =>
    cases w with
    | node l r => exact Exists.intro l (Exists.intro r hw)
    | leaf var =>
      have hNotDecomp : forall {nodes : List VSSDDNode} {a : ApplyAtom} {f : Bool} {k : Nat},
          ApplyAtomRespects v nodes a f k ->
          (a.isConst = true \/ (kw <= k /\ k < kw + vtreeNodeCount (.leaf var))) ->
          (forall idx, Ne a (.decomp idx)) /\ (k = 0 \/ k = kw) := by
        intro nodes a f k hr hbd
        cases a with
        | const _ => exact And.intro (fun _ h => by cases h) (Or.inl hr.2)
        | lit _ =>
          have hbd' : kw <= k /\ k < kw + 1 :=
            hbd.elim (fun h => by cases h) (fun h => by simpa [vtreeNodeCount] using h)
          exact And.intro (fun _ h => by cases h) (Or.inr (by omega))
        | decomp idx =>
          have hbd' : kw <= k /\ k < kw + 1 :=
            hbd.elim (fun h => by cases h) (fun h => by simpa [vtreeNodeCount] using h)
          have hkeq : k = kw := by omega
          subst hkeq
          cases hr.1 with | intro _ he =>
          have hv0 := hr.2; rw [VSSDDRespectsAt, he] at hv0
          cases hv0 with | intro _ h1 => cases h1 with | intro _ h2 =>
          rw [hw.1] at h2; cases h2.1
      have hnd1 := hNotDecomp hr1 hw.2.1
      have hnd2 := hNotDecomp hr2 hw.2.2
      cases a1 with
      | decomp idx => exact False.elim (hnd1.1 idx rfl)
      | const _ | lit _ =>
        cases a2 with
        | decomp idx => exact False.elim (hnd2.1 idx rfl)
        | const _ | lit _ =>
          simp only [isTrimmedBase, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbaseF
          rcases hnd1.2 with h10 | h1w
          . exact False.elim (hbaseF.1.1 h10)
          . rcases hnd2.2 with h20 | h2w
            . exact False.elim (hbaseF.1.2 h20)
            . exact False.elim (hbaseF.2 (h1w.trans h2w.symm))

/-- Full soundness, `VSSDDRespectsAt`, and `nodeEw` preservation for `applyTrimmedGo`. -/
private theorem applyTrimmedGo_sound {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (op : Bool -> Bool -> Bool) :
    forall (fuel : Nat) (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 : Nat) (isOp : Bool)
      (st : TrimApplyState),
      TrimApplySoundInv v G1 G2 op st ->
      ApplyAtomRespects v G1.nodes a1 f1 k1 ->
      ApplyAtomRespects v G2.nodes a2 f2 k2 ->
      vtreeLcaSize v k1 k2 < fuel ->
      let res := applyTrimmedGo v G1 G2 op fuel a1 a2 f1 f2 k1 k2 isOp st
      TrimStateExtends st res.1 /\
      TrimApplySoundInv v G1 G2 op res.1 /\
      res.2.1 < res.1.nodes.length /\
      VSSDDRespectsAt v res.1.nodes res.2.1 res.2.2 /\
      ((res.2.2 = 0 /\ exists b, res.1.nodes[res.2.1]? = some (.const b)) \/
       (res.2.2 = vtreeLcaId v k1 k2 /\
         (4 <= res.2.1 -> res.1.nodeEw[res.2.1]? = some (vtreeMinIsoId v res.2.2)))) /\
      (forall x : Fin n -> Bool,
        evalVSSDDAt v res.1.nodes x res.2.1 res.2.2 =
          (if isOp then op else Bool.and)
            (evalApplyAtom v G1.nodes x a1 f1 k1)
            (evalApplyAtom v G2.nodes x a2 f2 k2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro a1 a2 f1 f2 k1 k2 isOp st hinv hr1 hr2 hfuel
    let curOp := if isOp then op else Bool.and
    by_cases hbase : isTrimmedBase a1 a2 k1 k2 = true
    . simp only [applyTrimmedGo, hbase, ite_true]
      have hbs := evalTrimmedBaseOp_spec hv curOp
        (And.intro hinv.1 (And.intro hinv.2.1 (And.intro hinv.2.2.1
          (And.intro hinv.2.2.2.1 hinv.2.2.2.2.1)))) hr1 hr2 hbase
      dsimp only [curOp] at hbs
      have hlen4 := hinv.1
      refine And.intro (trimStateExtends_refl st) (And.intro hinv
        (And.intro (by have := hbs.1; omega) (And.intro hbs.2.1 (And.intro ?_ hbs.2.2.2))))
      rcases hbs.2.2.1 with h0 | hl
      . exact Or.inl h0
      . exact Or.inr (And.intro hl.1 (fun h4 => by have := hbs.1; omega))
    . have hbaseF : isTrimmedBase a1 a2 k1 k2 = false := Bool.eq_false_iff.2 hbase
      let kw := vtreeLcaId v k1 k2
      let e1 := if a1.isConst then 0 else k1 - kw
      let e2 := if a2.isConst then 0 else k2 - kw
      let ew := vtreeMinIsoId v kw
      let key := TrimApplyKey.mk a1 a2 f1 f2 e1 e2 ew isOp
      have hNodeLR : exists l r : Vtree n,
          vtreeNodeAtId v kw = some (.node l r) /\
          (a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r))) /\
          (a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r))) :=
        nonBase_lca_node hv hr1 hr2 hbaseF
      cases hNodeLR with | intro l hl => cases hl with | intro r hlr =>
      simp only [applyTrimmedGo, hbaseF, Bool.false_eq_true, ite_false]
      cases hlu : st.convTable.lookup key with
      | some cIdx =>
        change TrimStateExtends st st /\ _
        have hmem := vssdd_mem_of_lookup_eq_some hlu
        have hc := hinv.2.2.2.2.2.2.2.2.2 key cIdx hmem
        have hRespC : VSSDDRespectsAt v st.nodes cIdx kw := by
          cases hinv.2.2.2.2.2.2.2.1 cIdx hc.1 hc.2.1 with | intro _ h1 =>
          cases h1 with | intro ew0 h2 =>
          have hewEq : ew0 = ew := Option.some.inj (h2.2.1.symm.trans hc.2.2.1)
          subst hewEq
          exact (h2.2.2 kw (.node l r) hlr.1 rfl).1
        exact And.intro (trimStateExtends_refl st) (And.intro hinv (And.intro hc.2.1
          (And.intro hRespC (And.intro (Or.inr (And.intro rfl (fun _ => hc.2.2.1)))
            (fun x => hc.2.2.2 k1 k2 kw (.node l r) hr1 hr2 rfl hlr.1 rfl rfl rfl x)))))
      | none =>
        have hlu' : st.convTable.lookup key = none := hlu
        dsimp only
        rw [hlr.1]
        dsimp only
        have hszW : vtreeNodeCount (.node l r) <= fuel := by
          have hsz : vtreeLcaSize v k1 k2 = vtreeNodeCount (.node l r) := by
            simp [vtreeLcaSize, kw, hlr.1]
          omega
        have hex1S := trimmedExpand_sound hlr.1 hr1 hlr.2.1
        have hex2S := trimmedExpand_sound hlr.1 hr2 hlr.2.2
        dsimp only at hex1S hex2S
        let ex1 := trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l)
        let ex2 := trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l)
        have hChildBounds : TrimChildBounds v l r kw ex1 ex2 := by
          intro e1 e2 he1 he2
          have h1 := hex1S.1 e1 he1; have h2 := hex2S.1 e2 he2
          have hP := lcaSize_lt_of_in_child hv hlr.1 (Or.inl (And.intro h1.2.2.1 h2.2.2.1))
          have hS := lcaSize_lt_of_in_child hv hlr.1 (Or.inr (And.intro h1.2.2.2 h2.2.2.2))
          refine And.intro hP.1 (And.intro hS.1 (And.intro ?_ ?_))
          . rcases hP.2 with h0 | hw
            . exact Or.inl h0
            . cases hw with | intro wc hwc =>
              rcases hwc.2.2.2 with hL | hR
              . exact Or.inr hL
              . exfalso
                have hkwL : wc.Subtree r := (vtreeId_left_right_split hv hlr.1 hwc.1
                  (by
                    have hlt : vtreeLcaId v e1.kp e2.kp - kw < vtreeNodeCount (.node l r) := by omega
                    have hadd := vtreeNodeAtId_add hlr.1 hlt
                    have hsum : kw + (vtreeLcaId v e1.kp e2.kp - kw) = vtreeLcaId v e1.kp e2.kp := by omega
                    rw [hsum, hwc.1] at hadd; exact vtreeSubtreeAtOffset_subtree hadd.symm)).2.2.1.1 hR
                have hP' := lcaSize_lt_of_in_child hv hlr.1 (Or.inl (And.intro h1.2.2.1 h2.2.2.1))
                -- Since e1.kp, e2.kp are 0 or in l, their LCA cannot lie in r
                rcases h1.2.2.1 with h10 | h1L
                . rcases h2.2.2.1 with h20 | h2L
                  . rw [h10, h20] at hwc; simp [vtreeLcaId] at hwc
                  . rw [h10] at hR; simp [vtreeLcaId] at hR; omega
                . rcases h2.2.2.1 with h20 | h2L
                  . have hne : (e1.kp == 0) = false := by
                      have := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hlr.1)).1; simp; omega
                    rw [h20] at hR; simp [vtreeLcaId, hne] at hR; omega
                  . have h1s := vtreeNodeAtId_left_desc hlr.1 (d := e1.kp - kw) (by omega) (by omega)
                    have h2s := vtreeNodeAtId_left_desc hlr.1 (d := e2.kp - kw) (by omega) (by omega)
                    have hs1 : kw + (e1.kp - kw) = e1.kp := by omega
                    have hs2 : kw + (e2.kp - kw) = e2.kp := by omega
                    rw [hs1] at h1s; rw [hs2] at h2s
                    cases (vtreeNodeAtId_isSome_iff l (e1.kp - kw)).2 (And.intro (by omega) (by omega)) with
                    | intro u1 hu1 =>
                    cases (vtreeNodeAtId_isSome_iff l (e2.kp - kw)).2 (And.intro (by omega) (by omega)) with
                    | intro u2 hu2 =>
                    rw [hu1] at h1s; rw [hu2] at h2s
                    have hsp := vtreeLcaId_spec hv h1s h2s; dsimp only at hsp
                    have hwEq : wc = v.lowestCover (Union.union u1.vars u2.vars) :=
                      Option.some.inj (hwc.1.symm.trans hsp.1)
                    have hu1l : u1.Subtree l := vtreeNodeAtId_subtree hu1
                    have hu2l : u2.Subtree l := vtreeNodeAtId_subtree hu2
                    have hSne : (Union.union u1.vars u2.vars).Nonempty := by
                      cases u1.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
                    have hSl : Union.union u1.vars u2.vars <= l.vars :=
                      Finset.union_subset hu1l.vars_subset hu2l.vars_subset
                    have hlV : l.Subtree v :=
                      Vtree.Subtree.trans (w := .node l r) (Or.inr (Or.inl (Vtree.Subtree.refl l)))
                        (vtreeNodeAtId_subtree hlr.1)
                    have hwcL : wc.Subtree l := by
                      rw [hwEq, lowestCover_in_subtree hv hlV _ hSne hSl]
                      exact (l.lowestCover_spec (hlV.isValid hv) _ hSne hSl).1
                    exact valid_not_subtree_both ((vtreeNodeAtId_subtree hlr.1).isValid hv).2.2 hwcL hkwL
          . rcases hS.2 with h0 | hw
            . exact Or.inl h0
            . cases hw with | intro wc hwc =>
              rcases hwc.2.2.2 with hL | hR
              . exfalso
                have hkwL : wc.Subtree l := (vtreeId_left_right_split hv hlr.1 hwc.1
                  (by
                    have hlt : vtreeLcaId v e1.ks e2.ks - kw < vtreeNodeCount (.node l r) := by omega
                    have hadd := vtreeNodeAtId_add hlr.1 hlt
                    have hsum : kw + (vtreeLcaId v e1.ks e2.ks - kw) = vtreeLcaId v e1.ks e2.ks := by omega
                    rw [hsum, hwc.1] at hadd; exact vtreeSubtreeAtOffset_subtree hadd.symm)).2.1.1 hL
                rcases h1.2.2.2 with h10 | h1R
                . rcases h2.2.2.2 with h20 | h2R
                  . rw [h10, h20] at hwc; simp [vtreeLcaId] at hwc
                  . rw [h10] at hL; simp [vtreeLcaId] at hL; omega
                . rcases h2.2.2.2 with h20 | h2R
                  . have hne : (e1.ks == 0) = false := by
                      have := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hlr.1)).1; simp; omega
                    rw [h20] at hL; simp [vtreeLcaId, hne] at hL; omega
                  . have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
                    have h1s := vtreeNodeAtId_right_desc hlr.1 (e := e1.ks - kw) (by omega) (by omega)
                    have h2s := vtreeNodeAtId_right_desc hlr.1 (e := e2.ks - kw) (by omega) (by omega)
                    have hs1 : kw + (e1.ks - kw) = e1.ks := by omega
                    have hs2 : kw + (e2.ks - kw) = e2.ks := by omega
                    rw [hs1] at h1s; rw [hs2] at h2s
                    cases (vtreeNodeAtId_isSome_iff r (e1.ks - kw - vtreeNodeCount l)).2
                        (And.intro (by omega) (by omega)) with | intro u1 hu1 =>
                    cases (vtreeNodeAtId_isSome_iff r (e2.ks - kw - vtreeNodeCount l)).2
                        (And.intro (by omega) (by omega)) with | intro u2 hu2 =>
                    rw [hu1] at h1s; rw [hu2] at h2s
                    have hsp := vtreeLcaId_spec hv h1s h2s; dsimp only at hsp
                    have hwEq : wc = v.lowestCover (Union.union u1.vars u2.vars) :=
                      Option.some.inj (hwc.1.symm.trans hsp.1)
                    have hu1r : u1.Subtree r := vtreeNodeAtId_subtree hu1
                    have hu2r : u2.Subtree r := vtreeNodeAtId_subtree hu2
                    have hSne : (Union.union u1.vars u2.vars).Nonempty := by
                      cases u1.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
                    have hSr : Union.union u1.vars u2.vars <= r.vars :=
                      Finset.union_subset hu1r.vars_subset hu2r.vars_subset
                    have hrV : r.Subtree v :=
                      Vtree.Subtree.trans (w := .node l r) (Or.inr (Or.inr (Vtree.Subtree.refl r)))
                        (vtreeNodeAtId_subtree hlr.1)
                    have hwcR : wc.Subtree r := by
                      rw [hwEq, lowestCover_in_subtree hv hrV _ hSne hSr]
                      exact (r.lowestCover_spec (hrV.isValid hv) _ hSne hSr).1
                    exact valid_not_subtree_both ((vtreeNodeAtId_subtree hlr.1).isValid hv).2.2 hkwL hwcR
              . exact Or.inr hR
        have hLp := applyTrimmedOuter_sound hv op kw isOp hlr.1 (applyTrimmedGo v G1 G2 op fuel)
          (fun a1' a2' f1' f2' k1' k2' bOp' st' hi hr1' hr2' hlt =>
            ih a1' a2' f1' f2' k1' k2' bOp' st' hi hr1' hr2' (by omega))
          ex1 ex2 (fun e1 he1 => And.intro (hex1S.1 e1 he1).1 (hex1S.1 e1 he1).2.1)
          (fun e2 he2 => And.intro (hex2S.1 e2 he2).1 (hex2S.1 e2 he2).2.1)
          hex2S.2.2.1 hChildBounds ex1 (fun _ h => h) hex1S.2.2.1 st hinv
        let lp := applyTrimmedOuter v G1 G2 op kw isOp (applyTrimmedGo v G1 G2 op fuel) ex2 ex1 st
        have hPart : IsVSSDDPartition v lp.1.nodes kw lp.2 := by
          refine And.intro (fun e he => (hLp.2.2.1 e he).2.2.2.2) (And.intro hLp.2.2.2.2 (fun x => ?_))
          cases hex1S.2.1 x with | intro x1 hx1 =>
          cases hex2S.2.1 x with | intro x2 hx2 =>
          cases hLp.2.2.2.1 x1 x2 x hx1.1 hx2.1 hx1.2 hx2.2 with | intro e he =>
          exact Exists.intro e (And.intro he.1 he.2.1)
        have hEvalLp : forall x : Fin n -> Bool,
            lp.2.any (fun e =>
              evalVSSDDAt v lp.1.nodes x e.prime (kw + e.primeDelta) &&
              evalVSSDDAt v lp.1.nodes x e.sub (kw + e.subDelta)) =
              curOp (evalApplyAtom v G1.nodes x a1 f1 k1) (evalApplyAtom v G2.nodes x a2 f2 k2) := by
          intro x
          cases hex1S.2.1 x with | intro x1 hx1 =>
          cases hex2S.2.1 x with | intro x2 hx2 =>
          have h1eq : evalApplyAtom v G1.nodes x a1 f1 k1 =
              evalApplyAtom v G1.nodes x x1.sAtom x1.sf x1.ks := by
            rw [<- hex1S.2.2.2 x]
            exact expanded_any_eq_of_prime (fun i j hij => hex1S.2.2.1 i j hij x) hx1.1 hx1.2
          have h2eq : evalApplyAtom v G2.nodes x a2 f2 k2 =
              evalApplyAtom v G2.nodes x x2.sAtom x2.sf x2.ks := by
            rw [<- hex2S.2.2.2 x]
            exact expanded_any_eq_of_prime (fun i j hij => hex2S.2.2.1 i j hij x) hx2.1 hx2.2
          cases hLp.2.2.2.1 x1 x2 x hx1.1 hx2.1 hx1.2 hx2.2 with | intro e he =>
          cases List.mem_iff_getElem.1 he.1 with | intro idx hidx =>
          cases hidx with | intro hidxLt hidxEq =>
          rw [vssdd_partition_any_eq_of_prime hPart x hidxLt (by rw [hidxEq]; exact he.2.1)]
          rw [hidxEq, he.2.2, h1eq, h2eq]
        have hFin := trimApplyIntern_and_insert_sound hv op hLp.2.1 hr1 hr2 rfl hlr.1
          (fun e he => And.intro (hLp.2.2.1 e he).1 (hLp.2.2.1 e he).2.1)
          (fun e he => (hLp.2.2.1 e he).2.2.1) hPart hEvalLp
        dsimp only at hFin
        refine And.intro (trimStateExtends_trans hLp.1 hFin.1)
          (And.intro hFin.2.1 (And.intro hFin.2.2.2.1 (And.intro hFin.2.2.2.2.2.1
            (And.intro (Or.inr (And.intro rfl (fun _ => hFin.2.2.2.2.1)))
              hFin.2.2.2.2.2.2))))

private theorem vtreeLcaSize_lt_succ {n : Nat} (v : Vtree n) (k1 k2 : Nat) :
    vtreeLcaSize v k1 k2 < vtreeNodeCount v + 1 := by
  unfold vtreeLcaSize
  cases hw : vtreeNodeAtId v (vtreeLcaId v k1 k2) with
  | none => dsimp only; omega
  | some w => dsimp only; have hle := subtree_nodeCount_le (vtreeNodeAtId_subtree hw); omega

/-- Soundness and `IdenticalVtreeRule` preservation of `vssddApplyTrimmed` (independent of input
`IdenticalVtreeRule`). -/
theorem vssddApplyTrimmed_sound {n : Nat} {v : Vtree n} (op : Bool -> Bool -> Bool)
    {G1 G2 : VSSDD} (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2) :
    let R := vssddApplyTrimmed v op G1 G2
    IsVSSDDRespecting v R /\
    IdenticalVtreeRule v R /\
    (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x)) := by
  let r1 := normApplyAtom G1.nodes G1.root false G1.offset
  let r2 := normApplyAtom G2.nodes G2.root false G2.offset
  have hr1 := normApplyAtom_spec false h1.2.2
  have hr2 := normApplyAtom_spec false h2.2.2
  have hlcaLt := vtreeLcaSize_lt_succ v r1.2.2 r2.2.2
  have hgo := applyTrimmedGo_sound h1.1 op (vtreeNodeCount v + 1)
    r1.1 r2.1 r1.2.1 r2.2.1 r1.2.2 r2.2.2 true TrimApplyState.init
    (trimApplySoundInv_init v G1 G2 op) hr1.1 hr2.1 hlcaLt
  dsimp only at hgo
  let res := applyTrimmedGo v G1 G2 op (vtreeNodeCount v + 1)
    r1.1 r2.1 r1.2.1 r2.2.1 r1.2.2 r2.2.2 true TrimApplyState.init
  let R : VSSDD := { nodes := res.1.nodes, root := res.2.1, offset := res.2.2 }
  have hinv : TrimApplySoundInv v G1 G2 op res.1 := hgo.2.1
  have hRespR : IsVSSDDRespecting v R :=
    And.intro h1.1 (And.intro (And.intro hgo.2.2.1 hinv.2.2.2.2.2.2.1) hgo.2.2.2.1)
  have hIdx4OfDecomp : forall {idx : Nat} {elems : List VSSDDElem},
      res.1.nodes[idx]? = some (VSSDDNode.decomp elems) -> 4 <= idx /\ idx < res.1.nodes.length := by
    intro idx elems hnd
    have h4 : 4 <= idx := by
      rcases (by omega : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ 4 <= idx) with
        rfl | rfl | rfl | rfl | hge
      . rw [hinv.2.1] at hnd; cases hnd
      . rw [hinv.2.2.1] at hnd; cases hnd
      . rw [hinv.2.2.2.1] at hnd; cases hnd
      . rw [hinv.2.2.2.2.1] at hnd; cases hnd
      . exact hge
    have hlt : idx < res.1.nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    exact And.intro h4 hlt
  have hReachStep : forall {idx k : Nat} {elems : List VSSDDElem} {e : VSSDDElem},
      ReachableAt R idx k -> res.1.nodes[idx]? = some (VSSDDNode.decomp elems) ->
      Membership.mem elems e ->
      (4 <= idx -> res.1.nodeEw[idx]? = some (vtreeMinIsoId v k)) ->
      (4 <= e.prime -> res.1.nodeEw[e.prime]? = some (vtreeMinIsoId v (k + e.primeDelta))) /\
      (4 <= e.sub -> res.1.nodeEw[e.sub]? = some (vtreeMinIsoId v (k + e.subDelta))) := by
    intro idx k elems e hrP hnd he ih
    have hidx := hIdx4OfDecomp hnd
    have hewP := ih hidx.1
    have hrespIdx := hrP.respectsAt hRespR
    rw [VSSDDRespectsAt, hnd] at hrespIdx
    cases hrespIdx with | intro l hl => cases hl with | intro r hr =>
    cases hinv.2.2.2.2.2.2.2.1 idx hidx.1 hidx.2 with | intro el h1' =>
    cases h1' with | intro ew0 h2' =>
    have helEq : el = elems := by
      have hEq := Option.some.inj (h2'.1.symm.trans hnd); cases hEq; rfl
    have hewEq : ew0 = vtreeMinIsoId v k := Option.some.inj (h2'.2.1.symm.trans hewP)
    subst helEq; subst hewEq
    exact (h2'.2.2 k (.node l r) hr.1 rfl).2 e he
  have hReachEw : forall {idx k : Nat}, ReachableAt R idx k ->
      4 <= idx -> res.1.nodeEw[idx]? = some (vtreeMinIsoId v k) := by
    intro idx k hr
    induction hr with
    | root =>
      intro h4
      rcases hgo.2.2.2.2.1 with h0 | hpos
      . cases h0.2 with | intro b hb =>
        cases hinv.2.2.2.2.2.2.2.1 res.2.1 h4 hgo.2.2.1 with | intro _ h1' =>
        cases h1' with | intro _ h2' => rw [hb] at h2'; cases h2'.1
      . exact hpos.2 h4
    | @prime idx k elems e hrP hnd he _ ih => exact (hReachStep hrP hnd he ih).1
    | @sub idx k elems e hrP hnd he _ ih => exact (hReachStep hrP hnd he ih).2
  have hIVR : IdenticalVtreeRule v R := by
    intro idx k1 k2 hrc1 hrc2 hnc
    have hrp1 := hrc1.respectsAt hRespR
    have hrp2 := hrc2.respectsAt hRespR
    dsimp only [R] at hrp1 hrp2
    rw [VSSDDRespectsAt] at hrp1 hrp2
    cases hnd : res.1.nodes[idx]? with
    | none => rw [hnd] at hrp1; exact False.elim hrp1
    | some nd =>
      rw [hnd] at hrp1 hrp2
      cases nd with
      | const b => exact absurd hnd (hnc b)
      | lit _ =>
        cases hrp1 with | intro v1 hv1 =>
        cases hrp2 with | intro v2 hv2 =>
        exact Exists.intro (.leaf v1) (Exists.intro (.leaf v2) (And.intro hv1 (And.intro hv2 rfl)))
      | decomp elems =>
        have hidx := hIdx4OfDecomp hnd
        cases hrp1 with | intro l1 hl1 => cases hl1 with | intro r1 hr1' =>
        cases hrp2 with | intro l2 hl2 => cases hl2 with | intro r2 hr2' =>
        have hew1 := hReachEw hrc1 hidx.1
        have hew2 := hReachEw hrc2 hidx.1
        have hewEq : vtreeMinIsoId v k1 = vtreeMinIsoId v k2 := Option.some.inj (hew1.symm.trans hew2)
        exact Exists.intro (.node l1 r1) (Exists.intro (.node l2 r2)
          (And.intro hr1'.1 (And.intro hr2'.1 ((vtreeMinIsoId_eq_iff hr1'.1 hr2'.1).1 hewEq))))
  have hEvalR : forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x) := by
    intro x
    have hg := hgo.2.2.2.2.2 x
    simp only [ite_true] at hg
    have he1 := hr1.2 x; simp only [Bool.false_eq_true, ite_false] at he1
    have he2 := hr2.2 x; simp only [Bool.false_eq_true, ite_false] at he2
    exact hg.trans (by rw [he1, he2]; rfl)
  exact And.intro hRespR (And.intro hIVR hEvalR)

/-! ## Section 2: Claim 18 Quadratic Size Bound & Proposition 14 (Trimmed `Apply`) -/

/-- Element count of node `idx` in `nodes` (`0` for constants, literals, or out-of-bounds). -/
private def decompLen (nodes : List VSSDDNode) (idx : Nat) : Nat :=
  match nodes[idx]? with
  | some (VSSDDNode.decomp elems) => elems.length
  | _ => 0

/-- Expansion degree of an `ApplyAtom` relative to `nodes`. -/
private def atomDeg (nodes : List VSSDDNode) : ApplyAtom -> Nat
  | .const _ => 1
  | .lit _ => 2
  | .decomp idx => decompLen nodes idx

/-- Whether a `ConvTable` key belongs to Case (iv) (both non-constant, both `e1 > 0` and `e2 > 0`). -/
private def isCase4Key (k : TrimApplyKey) : Bool :=
  (!k.a1.isConst) && (!k.a2.isConst) && decide (0 < k.e1) && decide (0 < k.e2)

/-- Work/element weight charged to a single `ConvTable` key across Cases (0a)-(iv). -/
private def keyWeight (G1 G2 : VSSDD) (k : TrimApplyKey) : Nat :=
  if k.a1.isConst then atomDeg G2.nodes k.a2
  else if k.a2.isConst then atomDeg G1.nodes k.a1
  else if k.e1 == 0 && k.e2 == 0 then atomDeg G1.nodes k.a1 * atomDeg G2.nodes k.a2
  else if k.e2 == 0 then 2 * atomDeg G2.nodes k.a2
  else if k.e1 == 0 then 2 * atomDeg G1.nodes k.a1
  else 2

/-- Number of Case (iv) keys in a `ConvTable` list. -/
private def case4Count (tb : List (Prod TrimApplyKey Nat)) : Nat :=
  (tb.filter (fun p => isCase4Key p.1)).length

/-- Total `keyWeight` of all non-Case-(iv) entries in a `ConvTable` list. -/
private def nonCase4Weight (G1 G2 : VSSDD) (tb : List (Prod TrimApplyKey Nat)) : Nat :=
  (tb.map (fun p => if isCase4Key p.1 then 0 else keyWeight G1 G2 p.1)).sum

/-- Total `keyWeight` of all entries in a `ConvTable` list. -/
private def totalKeyWeight (G1 G2 : VSSDD) (tb : List (Prod TrimApplyKey Nat)) : Nat :=
  (tb.map (fun p => keyWeight G1 G2 p.1)).sum

/-- Vtree node count of the canonical isomorphism class `k.ew` (`0` if out of bounds). -/
private def keyNodeCount {n : Nat} (v : Vtree n) (k : TrimApplyKey) : Nat :=
  match vtreeNodeAtId v k.ew with
  | some w => vtreeNodeCount w
  | none => 0

/-- Sum of `VSSDDNode.decompSize` across a node list. -/
private def nodesDecompSize (nodes : List VSSDDNode) : Nat :=
  (nodes.map VSSDDNode.decompSize).sum

private theorem case4Count_append (l1 l2 : List (Prod TrimApplyKey Nat)) :
    case4Count (l1 ++ l2) = case4Count l1 + case4Count l2 := by
  simp [case4Count, List.filter_append, List.length_append]

private theorem nonCase4Weight_append (G1 G2 : VSSDD) (l1 l2 : List (Prod TrimApplyKey Nat)) :
    nonCase4Weight G1 G2 (l1 ++ l2) = nonCase4Weight G1 G2 l1 + nonCase4Weight G1 G2 l2 := by
  simp [nonCase4Weight, List.map_append, List.sum_append]

private theorem totalKeyWeight_append (G1 G2 : VSSDD) (l1 l2 : List (Prod TrimApplyKey Nat)) :
    totalKeyWeight G1 G2 (l1 ++ l2) = totalKeyWeight G1 G2 l1 + totalKeyWeight G1 G2 l2 := by
  simp [totalKeyWeight, List.map_append, List.sum_append]

private theorem totalKeyWeight_eq (G1 G2 : VSSDD) (tb : List (Prod TrimApplyKey Nat)) :
    totalKeyWeight G1 G2 tb = nonCase4Weight G1 G2 tb + 2 * case4Count tb := by
  induction tb with
  | nil => rfl
  | cons p rest ih =>
    simp only [totalKeyWeight, nonCase4Weight, case4Count, List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hc : isCase4Key p.1 = true
    . have hkw2 : keyWeight G1 G2 p.1 = 2 := by
        simp only [isCase4Key, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        unfold keyWeight
        have he1 : (p.1.e1 == 0) = false := by simp; omega
        have he2 : (p.1.e2 == 0) = false := by simp; omega
        simp [hc.1.1.1, hc.1.1.2, he1, he2]
      simp only [hc, ite_true, List.length_cons, hkw2]
      simp only [totalKeyWeight, nonCase4Weight, case4Count] at ih
      omega
    . have hcF : isCase4Key p.1 = false := Bool.eq_false_iff.2 hc
      simp only [hcF, Bool.false_eq_true, ite_false]
      simp only [totalKeyWeight, nonCase4Weight, case4Count] at ih
      omega

private theorem convTable_length_le (G1 G2 : VSSDD) (tb : List (Prod TrimApplyKey Nat))
    (hpos : forall p, Membership.mem tb p -> isCase4Key p.1 = false -> 1 <= keyWeight G1 G2 p.1) :
    tb.length <= nonCase4Weight G1 G2 tb + case4Count tb := by
  induction tb with
  | nil => simp [nonCase4Weight, case4Count]
  | cons p rest ih =>
    have hih := ih (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    simp only [nonCase4Weight, case4Count] at hih
    simp only [List.length_cons, nonCase4Weight, case4Count, List.map_cons, List.sum_cons,
      List.filter_cons]
    by_cases hc : isCase4Key p.1 = true
    . simp only [hc, ite_true, List.length_cons]; omega
    . have hcF : isCase4Key p.1 = false := Bool.eq_false_iff.2 hc
      have h1 := hpos p List.mem_cons_self hcF
      simp only [hcF, Bool.false_eq_true, ite_false]; omega

private theorem list_sum_flatMap {alpha beta : Type} (l : List alpha) (f : alpha -> List beta)
    (w : beta -> Nat) :
    ((l.flatMap f).map w).sum = (l.map (fun a => ((f a).map w).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_decompLen_range (nodes : List VSSDDNode) :
    ((List.range nodes.length).map (decompLen nodes)).sum = nodesDecompSize nodes := by
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton l nd ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append]
    have hEqPref : (List.range l.length).map (decompLen (l ++ [nd])) =
        (List.range l.length).map (decompLen l) := by
      apply List.map_congr_left
      intro i hi
      have hlt : i < l.length := List.mem_range.1 hi
      simp [decompLen, List.getElem?_append_left hlt]
    have hLast : decompLen (l ++ [nd]) l.length = nd.decompSize := by
      unfold decompLen
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      cases nd <;> rfl
    rw [hEqPref, ih]
    simp [nodesDecompSize, List.map_append, List.sum_append, hLast]

/-- Choice-free injective-relation sum bound on a `Nodup` list. -/
private theorem list_sum_le_of_rel {alpha beta : Type}
    (L : List alpha) (T : List beta) (w : alpha -> Nat) (wt : beta -> Nat) (R : alpha -> beta -> Prop)
    (hnd : L.Nodup)
    (hex : forall a, Membership.mem L a -> exists b, Membership.mem T b /\ R a b /\ w a <= wt b)
    (hinj : forall a1 a2 b, Membership.mem L a1 -> Membership.mem L a2 -> R a1 b -> R a2 b -> a1 = a2) :
    (L.map w).sum <= (T.map wt).sum := by
  induction L generalizing T with
  | nil => simp
  | cons a rest ih =>
    have hndC := List.nodup_cons.1 hnd
    cases hex a List.mem_cons_self with | intro b hb =>
    cases List.append_of_mem hb.1 with | intro t1 h1 =>
    cases h1 with | intro t2 htEq =>
    have hexRest : forall x, Membership.mem rest x ->
        exists b', Membership.mem (t1 ++ t2) b' /\ R x b' /\ w x <= wt b' := by
      intro x hx
      cases hex x (List.mem_cons_of_mem a hx) with | intro b' hb' =>
      refine Exists.intro b' (And.intro ?_ hb'.2)
      have hmb := hb'.1; rw [htEq] at hmb
      simp only [List.mem_append, List.mem_cons] at hmb
      simp only [List.mem_append]
      rcases hmb with hL | hEq | hR
      . exact Or.inl hL
      . exfalso
        rw [hEq] at hb'
        have hxa : x = a := hinj x a b (List.mem_cons_of_mem a hx) List.mem_cons_self hb'.2.1 hb.2.1
        subst hxa; exact hndC.1 hx
      . exact Or.inr hR
    have hrec := ih (t1 ++ t2) hndC.2 hexRest
      (fun x y b' hx hy => hinj x y b' (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    rw [htEq]
    simp only [List.map_append, List.sum_append] at hrec
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    omega

/-- Claim 18 recursion provenance invariant for one argument `(a, k)` of Algorithm 4 relative to
its partner `(otherA, otherK)`. -/
private def ArgOriginValid {n : Nat} (v : Vtree n) (G : VSSDD)
    (a : ApplyAtom) (k : Nat) (otherA : ApplyAtom) (otherK : Nat) : Prop :=
  a.isConst = true \/
  (k = G.offset /\ ReachableAt G G.root G.offset /\
    ((exists elems, G.nodes[G.root]? = some (VSSDDNode.decomp elems) /\ a = .decomp G.root) \/
     (exists pos, G.nodes[G.root]? = some (.lit pos) /\ exists pos', a = .lit pos'))) \/
  (exists (p pos : Nat) (isPrime : Bool) (elems : List VSSDDElem) (kp : Nat) (wp w : Vtree n),
    ReachableAt G p kp /\ vtreeNodeAtId v kp = some wp /\
    G.nodes[p]? = some (VSSDDNode.decomp elems) /\
    exists (hpos : pos < elems.length),
      let e := elems[pos]'hpos
      let c := if isPrime then e.prime else e.sub
      let d := if isPrime then e.primeDelta else e.subDelta
      k = kp + d /\ ReachableAt G c k /\
      vtreeNodeAtId v k = some w /\ w.Subtree wp /\
      ((exists elsC, G.nodes[c]? = some (VSSDDNode.decomp elsC) /\ a = .decomp c) \/
       (exists posC, G.nodes[c]? = some (.lit posC) /\ exists pos', a = .lit pos')) /\
      (forall wOther, otherA.isConst = false -> vtreeNodeAtId v otherK = some wOther -> wOther.Subtree wp))

/-- Key validity predicate recorded for every `ConvTable` entry during Algorithm 4. -/
private def ValidConvKey {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (key : TrimApplyKey) : Prop :=
  exists (k1 k2 kw : Nat) (l r : Vtree n),
    ApplyAtomRespects v G1.nodes key.a1 key.f1 k1 /\
    ApplyAtomRespects v G2.nodes key.a2 key.f2 k2 /\
    kw = vtreeLcaId v k1 k2 /\
    vtreeNodeAtId v kw = some (.node l r) /\
    key.ew = vtreeMinIsoId v kw /\
    key.e1 = (if key.a1.isConst then 0 else k1 - kw) /\
    key.e2 = (if key.a2.isConst then 0 else k2 - kw) /\
    ArgOriginValid v G1 key.a1 k1 key.a2 k2 /\
    ArgOriginValid v G2 key.a2 k2 key.a1 k1

private theorem argOriginValid_root {n : Nat} {v : Vtree n} {G : VSSDD}
    (hG : IsVSSDDRespecting v G) (otherA : ApplyAtom) (otherK : Nat) :
    let r := normApplyAtom G.nodes G.root false G.offset
    ArgOriginValid v G r.1 r.2.2 otherA otherK := by
  have hresp := hG.2.2; rw [VSSDDRespectsAt] at hresp
  cases hnd : G.nodes[G.root]? with
  | none => simp [hnd] at hresp
  | some nd =>
    cases nd with
    | const b => exact Or.inl (by simp [normApplyAtom, hnd, ApplyAtom.isConst])
    | lit pos =>
      refine Or.inr (Or.inl (And.intro (by simp [normApplyAtom, hnd]) (And.intro ReachableAt.root ?_)))
      exact Or.inr (Exists.intro pos (And.intro hnd (Exists.intro pos (by simp [normApplyAtom, hnd]))))
    | decomp elems =>
      refine Or.inr (Or.inl (And.intro (by simp [normApplyAtom, hnd]) (And.intro ReachableAt.root ?_)))
      exact Or.inl (Exists.intro elems (And.intro hnd (by simp [normApplyAtom, hnd])))

private theorem argOriginValid_reach_decomp {n : Nat} {v : Vtree n} {G : VSSDD}
    {idx k otherK : Nat} {otherA : ApplyAtom}
    (hOrig : ArgOriginValid v G (.decomp idx) k otherA otherK) :
    ReachableAt G idx k := by
  rcases hOrig with hc | hrt | hed
  . cases hc
  . rcases hrt.2.2 with h1 | h2
    . cases h1 with | intro _ h =>
      cases h.2; rw [hrt.1]; exact hrt.2.1
    . cases h2 with | intro _ h => cases h.2 with | intro _ h' => cases h'
  . cases hed with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ h3 =>
    cases h3 with | intro _ h4 => cases h4 with | intro _ h5 => cases h5 with | intro _ h6 =>
    cases h6 with | intro _ h7 => cases h7.2.2.2 with | intro hpos h8 =>
    rcases h8.2.2.2.2.1 with hd | hl
    . cases hd with | intro _ h => cases h.2; exact h8.2.1
    . cases hl with | intro _ h => cases h.2 with | intro _ h' => cases h'

private theorem vtreeLcaId_comm {n : Nat} (v : Vtree n) (k1 k2 : Nat) :
    vtreeLcaId v k1 k2 = vtreeLcaId v k2 k1 := by
  unfold vtreeLcaId
  by_cases h1 : (k1 == 0) = true
  . have hk1 : k1 = 0 := beq_iff_eq.1 h1; subst hk1
    by_cases h2 : (k2 == 0) = true
    . have hk2 : k2 = 0 := beq_iff_eq.1 h2; subst hk2; rfl
    . simp [Bool.eq_false_iff.2 h2]
  . have h1f : (k1 == 0) = false := Bool.eq_false_iff.2 h1
    by_cases h2 : (k2 == 0) = true
    . have hk2 : k2 = 0 := beq_iff_eq.1 h2; subst hk2; simp [h1f]
    . have h2f : (k2 == 0) = false := Bool.eq_false_iff.2 h2
      simp only [h1f, h2f, Bool.false_eq_true, ite_false]
      cases vtreeNodeAtId v k1 with
      | none => cases vtreeNodeAtId v k2 <;> rfl
      | some u1 =>
        cases vtreeNodeAtId v k2 with
        | none => rfl
        | some u2 =>
          dsimp only
          have hu : Union.union u1.vars u2.vars = Union.union u2.vars u1.vars := Finset.union_comm _ _
          rw [hu]

private theorem applyAtomRespects_const_or_node {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k : Nat} (hr : ApplyAtomRespects v nodes a f k) :
    (a.isConst = true /\ k = 0) \/ (a.isConst = false /\ exists w, vtreeNodeAtId v k = some w) := by
  cases a with
  | const b => exact Or.inl (And.intro rfl hr.2)
  | lit pos =>
    cases hr.2 with | intro var hvar =>
    exact Or.inr (And.intro rfl (Exists.intro (.leaf var) hvar))
  | decomp idx =>
    cases hr.1 with | intro elems helems =>
    have hrv := hr.2; rw [VSSDDRespectsAt, helems] at hrv
    cases hrv with | intro l hl => cases hl with | intro r hr' =>
    exact Or.inr (And.intro rfl (Exists.intro (.node l r) hr'.1))

private theorem trimmedExpand_origin_and_len {n : Nat} {v l r : Vtree n} {G : VSSDD}
    {a otherA : ApplyAtom} {f : Bool} {k kw otherK : Nat}
    (hv : v.IsValid) (_hG : IsVSSDDRespecting v G)
    (hkw : vtreeNodeAtId v kw = some (.node l r))
    (hr : ApplyAtomRespects v G.nodes a f k)
    (hsub : a.isConst = true \/ (kw <= k /\ k < kw + vtreeNodeCount (.node l r)))
    (hOrig : ArgOriginValid v G a k otherA otherK)
    (hlca : kw = vtreeLcaId v k otherK)
    (hOtherOk : (otherA.isConst = true /\ otherK = 0) \/
      (otherA.isConst = false /\ exists wo, vtreeNodeAtId v otherK = some wo)) :
    let ex := trimmedExpand G.nodes a f k kw (vtreeNodeCount l)
    (a.isConst = true -> ex.length = 1 /\
      forall x, Membership.mem ex x -> x.pAtom.isConst = true /\ x.sAtom.isConst = true) /\
    (a.isConst = false -> k = kw -> ex.length = atomDeg G.nodes a) /\
    (a.isConst = false -> kw < k -> k < kw + 1 + vtreeNodeCount l -> ex.length = 2 /\
      forall x, Membership.mem ex x -> x.sAtom.isConst = true) /\
    (a.isConst = false -> kw + 1 + vtreeNodeCount l <= k -> ex.length = 1 /\
      forall x, Membership.mem ex x -> x.pAtom.isConst = true) /\
    (forall x, Membership.mem ex x ->
      forall oA oK, (oA.isConst = true \/ exists wo, vtreeNodeAtId v oK = some wo /\ wo.Subtree (.node l r)) ->
        ArgOriginValid v G x.pAtom x.kp oA oK /\ ArgOriginValid v G x.sAtom x.ks oA oK) := by
  have hkwPos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hkw)).1
  have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
  have hKeepOrigin : forall (a' : ApplyAtom) (oA : ApplyAtom) (oK : Nat),
      a.isConst = false -> Not (k = kw) ->
      (a' = a \/ (exists p1 p2, a = .lit p1 /\ a' = .lit p2)) ->
      (oA.isConst = true \/ exists wo, vtreeNodeAtId v oK = some wo /\ wo.Subtree (.node l r)) ->
      ArgOriginValid v G a' k oA oK := by
    intro a' oA oK hnc hnek haRel hoSub
    rcases hOrig with hc | hrt | hed
    . rw [hc] at hnc; cases hnc
    . refine Or.inr (Or.inl (And.intro hrt.1 (And.intro hrt.2.1 ?_)))
      rcases haRel with rfl | hlit
      . exact hrt.2.2
      . cases hlit with | intro p1 h1 => cases h1 with | intro p2 h2 =>
        rcases hrt.2.2 with hd | hl
        . cases hd with | intro _ h => rw [h2.1] at h; cases h.2
        . cases hl with | intro pos h => exact Or.inr (Exists.intro pos (And.intro h.1 (Exists.intro p2 h2.2)))
    . cases hed with | intro p h1 => cases h1 with | intro pos h2 => cases h2 with | intro isP h3 =>
      cases h3 with | intro elems h4 => cases h4 with | intro kp h5 => cases h5 with | intro wp h6 =>
      cases h6 with | intro w h7 => cases h7.2.2.2 with | intro hpos h8 =>
      have hlrSubWp : (Vtree.node l r).Subtree wp := by
        rcases hOtherOk with hoC | hoW
        . have hkPos : 0 < k := by
            rcases hsub with h | h
            . rw [h] at hnc; cases hnc
            . omega
          have hne : (k == 0) = false := by simp; omega
          have hkwEq : kw = k := by rw [hlca, hoC.2]; simp [vtreeLcaId, hne]
          exact False.elim (hnek hkwEq.symm)
        . cases hoW.2 with | intro wo hwo =>
          have hwoSub := h8.2.2.2.2.2 wo hoW.1 hwo
          have hsp := vtreeLcaId_spec hv h8.2.2.1 hwo; dsimp only at hsp
          rw [<- hlca, hkw] at hsp
          have hlrEq : Vtree.node l r = v.lowestCover (Union.union w.vars wo.vars) :=
            Option.some.inj hsp.1
          have hSne : (Union.union w.vars wo.vars).Nonempty := by
            cases w.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
          have hSwp : Union.union w.vars wo.vars <= wp.vars :=
            Finset.union_subset h8.2.2.2.1.vars_subset hwoSub.vars_subset
          rw [hlrEq, lowestCover_in_subtree hv (vtreeNodeAtId_subtree h7.2.1) _ hSne hSwp]
          exact (wp.lowestCover_spec ((vtreeNodeAtId_subtree h7.2.1).isValid hv) _ hSne hSwp).1
      refine Or.inr (Or.inr (Exists.intro p (Exists.intro pos (Exists.intro isP
        (Exists.intro elems (Exists.intro kp (Exists.intro wp (Exists.intro w
          (And.intro h7.1 (And.intro h7.2.1 (And.intro h7.2.2.1 (Exists.intro hpos
            (And.intro h8.1 (And.intro h8.2.1 (And.intro h8.2.2.1 (And.intro h8.2.2.2.1
              (And.intro ?_ ?_)))))))))))))))))
      . rcases haRel with rfl | hlit
        . exact h8.2.2.2.2.1
        . cases hlit with | intro p1 h1' => cases h1' with | intro p2 h2' =>
          rcases h8.2.2.2.2.1 with hd | hl
          . cases hd with | intro _ h => rw [h2'.1] at h; cases h.2
          . cases hl with | intro posC h =>
            exact Or.inr (Exists.intro posC (And.intro h.1 (Exists.intro p2 h2'.2)))
      . intro wO hoNc hwO
        rcases hoSub with hoC | hwO'
        . rw [hoC] at hoNc; cases hoNc
        . cases hwO' with | intro wo2 hwo2 =>
          have heq : wo2 = wO := Option.some.inj (hwo2.1.symm.trans hwO)
          subst heq
          exact hwo2.2.trans hlrSubWp
  dsimp only
  cases a with
  | const b =>
    have hk0 : k = 0 := hr.2; subst hk0
    have hne : (0 == kw) = false := by simp; omega
    have h0lt : (decide (0 < 0) && decide (0 < kw + 1 + vtreeNodeCount l)) = false := rfl
    have hexEq : trimmedExpand G.nodes (.const b) f 0 kw (vtreeNodeCount l) =
        [ExpandedElem.mk (.const true) false 0 (.const b) f 0] := by
      simp only [trimmedExpand, hne, h0lt, Bool.false_eq_true, ite_false]
    rw [hexEq]
    refine And.intro (fun _ => And.intro rfl (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact And.intro rfl rfl))
      (And.intro (fun h => by cases h) (And.intro (fun h => by cases h) (And.intro (fun h => by cases h)
        (fun x hx _ _ _ => by
          simp only [List.mem_singleton] at hx; subst hx
          exact And.intro (Or.inl rfl) (Or.inl rfl)))))
  | lit pos =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) :=
      hsub.elim (fun h => by cases h) id
    cases hr.2 with | intro var hvar =>
    have hnek : Not (k = kw) := fun h => by subst h; rw [hkw] at hvar; cases hvar
    have hbeq : (k == kw) = false := by simp [hnek]
    by_cases hLeft : k < kw + 1 + vtreeNodeCount l
    . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
      have hexEq : trimmedExpand G.nodes (.lit pos) f k kw (vtreeNodeCount l) =
          [ExpandedElem.mk (.lit pos) f k (.const true) false 0,
           ExpandedElem.mk (.lit (!pos)) false k (.const false) false 0] := by
        simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false, ite_true, negApplyAtom]
      rw [hexEq]
      refine And.intro (fun h => by cases h) (And.intro (fun _ h => absurd h hnek)
        (And.intro (fun _ _ _ => And.intro rfl (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl))
          (And.intro (fun _ hge => by omega) (fun x hx oA oK hoSub => ?_))))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      . exact And.intro (hKeepOrigin (.lit pos) oA oK rfl hnek (Or.inl rfl) hoSub) (Or.inl rfl)
      . exact And.intro
          (hKeepOrigin (.lit (!pos)) oA oK rfl hnek
            (Or.inr (Exists.intro pos (Exists.intro (!pos) (And.intro rfl rfl)))) hoSub)
          (Or.inl rfl)
    . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by simp [hLeft]
      have hexEq : trimmedExpand G.nodes (.lit pos) f k kw (vtreeNodeCount l) =
          [ExpandedElem.mk (.const true) false 0 (.lit pos) f k] := by
        simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false]
      rw [hexEq]
      refine And.intro (fun h => by cases h) (And.intro (fun _ h => absurd h hnek)
        (And.intro (fun _ _ hlt => absurd hlt hLeft)
          (And.intro (fun _ _ => And.intro rfl (fun x hx => by
              simp only [List.mem_singleton] at hx; subst hx; rfl))
            (fun x hx oA oK hoSub => ?_))))
      simp only [List.mem_singleton] at hx; subst hx
      exact And.intro (Or.inl rfl) (hKeepOrigin (.lit pos) oA oK rfl hnek (Or.inl rfl) hoSub)
  | decomp idx =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) :=
      hsub.elim (fun h => by cases h) id
    by_cases hEq : k = kw
    . subst hEq
      cases hr.1 with | intro elems helems =>
      have hreachP : ReachableAt G idx k := argOriginValid_reach_decomp hOrig
      have hrv := hr.2; rw [VSSDDRespectsAt, helems] at hrv
      cases hrv with | intro l1 hl1 => cases hl1 with | intro r1 hr1 =>
      have hlrEq : Vtree.node l1 r1 = .node l r := Option.some.inj (hr1.1.symm.trans hkw)
      cases hlrEq
      have hexEq : trimmedExpand G.nodes (.decomp idx) f k k (vtreeNodeCount l) =
          elems.map (fun e =>
            let p := normApplyAtom G.nodes e.prime false (k + e.primeDelta)
            let s := normApplyAtom G.nodes e.sub f (k + e.subDelta)
            ExpandedElem.mk p.1 p.2.1 p.2.2 s.1 s.2.1 s.2.2) := by
        simp only [trimmedExpand, beq_self_eq_true, ite_true, helems]
      rw [hexEq]
      refine And.intro (fun h => by cases h)
        (And.intro (fun _ _ => by simp [atomDeg, decompLen, helems])
          (And.intro (fun _ hlt _ => by omega) (And.intro (fun _ hge => by omega)
            (fun x hx oA oK hoSub => ?_))))
      cases List.mem_iff_getElem.1 hx with | intro pos hposAll =>
      cases hposAll with | intro hposMap hposEq =>
      have hpos : pos < elems.length := by simp only [List.length_map] at hposMap; exact hposMap
      rw [List.getElem_map] at hposEq
      have heMem : Membership.mem elems (elems[pos]'hpos) := List.getElem_mem hpos
      cases hr1.2.1 (elems[pos]'hpos) heMem with | intro _ h1 => cases h1 with | intro _ hps =>
      have hChildOrigin : forall (isP : Bool) (neg : Bool),
          let c := if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub
          let d := if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta
          let na := normApplyAtom G.nodes c neg (k + d)
          ArgOriginValid v G na.1 na.2.2 oA oK := by
        intro isP neg
        dsimp only
        have hch : (exists b, G.nodes[if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub]? =
              some (.const b)) \/
            ((1 <= (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta) /\
              (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta) <
                vtreeNodeCount (.node l r)) /\
             VSSDDRespectsAt v G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub)
               (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))) := by
          cases isP
          . simp only [Bool.false_eq_true, ite_false]
            rcases hps.2 with hb | hnc
            . exact Or.inl hb
            . exact Or.inr (And.intro (And.intro (by have := vtreeNodeCount_pos l; omega) (by omega)) hnc.2.2)
          . simp only [ite_true]
            rcases hps.1 with hb | hnc
            . exact Or.inl hb
            . exact Or.inr (And.intro (And.intro hnc.1 (by omega)) hnc.2.2)
        have hBuildEdge : forall (hndNotConst : Not (exists b,
            G.nodes[if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub]? = some (.const b)))
            (hnaK : (normApplyAtom G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) neg
              (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))).2.2 =
              k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))
            (hAtomRel :
              (exists elsC, G.nodes[if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub]? =
                some (VSSDDNode.decomp elsC) /\
                (normApplyAtom G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) neg
                  (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))).1 =
                .decomp (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub)) \/
              (exists posC, G.nodes[if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub]? =
                some (.lit posC) /\ exists pos',
                (normApplyAtom G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) neg
                  (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))).1 =
                .lit pos')),
            ArgOriginValid v G
              (normApplyAtom G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) neg
                (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))).1
              (normApplyAtom G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) neg
                (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta))).2.2 oA oK := by
          intro hndNotConst hnaK hAtomRel
          have hncNode : IsNonConstNode G.nodes (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub) :=
            fun b hb => hndNotConst (Exists.intro b hb)
          have hrcC : ReachableAt G (if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub)
              (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta)) := by
            cases isP
            . exact ReachableAt.sub hreachP helems heMem hncNode
            . exact ReachableAt.prime hreachP helems heMem hncNode
          rcases hch with hb | hnc
          . exact False.elim (hndNotConst hb)
          . cases (vtreeSubtreeAtOffset_isSome_iff (.node l r)
              (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta)).2 hnc.1.2 with
            | intro wc hwc =>
            have hkC : vtreeNodeAtId v
                (k + (if isP then (elems[pos]'hpos).primeDelta else (elems[pos]'hpos).subDelta)) = some wc := by
              rw [vtreeNodeAtId_add hkw hnc.1.2]; exact hwc
            refine Or.inr (Or.inr (Exists.intro idx (Exists.intro pos (Exists.intro isP
              (Exists.intro elems (Exists.intro k (Exists.intro (.node l r) (Exists.intro wc
                (And.intro hreachP (And.intro hkw (And.intro helems (Exists.intro hpos
                  (And.intro hnaK (And.intro (by rw [hnaK]; exact hrcC)
                    (And.intro (by rw [hnaK]; exact hkC) (And.intro (vtreeSubtreeAtOffset_subtree hwc)
                      (And.intro hAtomRel ?_)))))))))))))))))
            intro wO hoNc hwO
            rcases hoSub with hoC | hwO'
            . rw [hoC] at hoNc; cases hoNc
            . cases hwO' with | intro wo2 hwo2 =>
              have heq : wo2 = wO := Option.some.inj (hwo2.1.symm.trans hwO)
              subst heq; exact hwo2.2
        cases hndC : G.nodes[if isP then (elems[pos]'hpos).prime else (elems[pos]'hpos).sub]? with
        | none =>
          rcases hch with hb | hnc
          . cases hb with | intro _ h => rw [hndC] at h; cases h
          . have := hnc.2; rw [VSSDDRespectsAt, hndC] at this; exact False.elim this
        | some ndC =>
          cases ndC with
          | const b => exact Or.inl (by simp [normApplyAtom, hndC, ApplyAtom.isConst])
          | lit posC =>
            exact hBuildEdge (fun h => by cases h with | intro _ hb => rw [hndC] at hb; cases hb)
              (by simp [normApplyAtom, hndC])
              (Or.inr (Exists.intro posC (And.intro hndC
                (Exists.intro (if neg then !posC else posC) (by simp [normApplyAtom, hndC])))))
          | decomp elsC =>
            exact hBuildEdge (fun h => by cases h with | intro _ hb => rw [hndC] at hb; cases hb)
              (by simp [normApplyAtom, hndC])
              (Or.inl (Exists.intro elsC (And.intro hndC (by simp [normApplyAtom, hndC]))))
      rw [<- hposEq]
      exact And.intro (hChildOrigin true false) (hChildOrigin false f)
    . have hbeq : (k == kw) = false := by simp [hEq]
      by_cases hLeft : k < kw + 1 + vtreeNodeCount l
      . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
        have hexEq : trimmedExpand G.nodes (.decomp idx) f k kw (vtreeNodeCount l) =
            [ExpandedElem.mk (.decomp idx) f k (.const true) false 0,
             ExpandedElem.mk (.decomp idx) (!f) k (.const false) false 0] := by
          simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false, ite_true, negApplyAtom]
        rw [hexEq]
        refine And.intro (fun h => by cases h) (And.intro (fun _ h => absurd h hEq)
          (And.intro (fun _ _ _ => And.intro rfl (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> rfl))
            (And.intro (fun _ hge => by omega) (fun x hx oA oK hoSub => ?_))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        . exact And.intro (hKeepOrigin (.decomp idx) oA oK rfl hEq (Or.inl rfl) hoSub) (Or.inl rfl)
        . exact And.intro (hKeepOrigin (.decomp idx) oA oK rfl hEq (Or.inl rfl) hoSub) (Or.inl rfl)
      . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by simp [hLeft]
        have hexEq : trimmedExpand G.nodes (.decomp idx) f k kw (vtreeNodeCount l) =
            [ExpandedElem.mk (.const true) false 0 (.decomp idx) f k] := by
          simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false]
        rw [hexEq]
        refine And.intro (fun h => by cases h) (And.intro (fun _ h => absurd h hEq)
          (And.intro (fun _ _ hlt => absurd hlt hLeft)
            (And.intro (fun _ _ => And.intro rfl (fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx; rfl))
              (fun x hx oA oK hoSub => ?_))))
        simp only [List.mem_singleton] at hx; subst hx
        exact And.intro (Or.inl rfl) (hKeepOrigin (.decomp idx) oA oK rfl hEq (Or.inl rfl) hoSub)

private abbrev TrimBudgetRecSpec {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (maxCnt : Nat)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat)) : Prop :=
  forall (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 : Nat) (bOp : Bool) (st : TrimApplyState),
    ApplyAtomRespects v G1.nodes a1 f1 k1 ->
    ApplyAtomRespects v G2.nodes a2 f2 k2 ->
    ArgOriginValid v G1 a1 k1 a2 k2 ->
    ArgOriginValid v G2 a2 k2 a1 k1 ->
    vtreeLcaSize v k1 k2 < maxCnt ->
    (st.convTable.map Prod.fst).Nodup ->
    (forall key, Membership.mem (st.convTable.map Prod.fst) key -> ValidConvKey v G1 G2 key) ->
    let res := recCall a1 a2 f1 f2 k1 k2 bOp st
    (exists newKeys, res.1.convTable = newKeys ++ st.convTable /\
      (forall p, Membership.mem newKeys p -> ValidConvKey v G1 G2 p.1 /\ keyNodeCount v p.1 < maxCnt) /\
      nodesDecompSize res.1.nodes <= nodesDecompSize st.nodes + totalKeyWeight G1 G2 newKeys /\
      res.1.nodes.length <= st.nodes.length + newKeys.length /\
      case4Count newKeys <= (if (!a1.isConst && !a2.isConst) then 1 else 0) +
        2 * nonCase4Weight G1 G2 newKeys) /\
    (res.1.convTable.map Prod.fst).Nodup

private abbrev TrimBudgetPairOK {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (maxCnt : Nat) (allConst : Bool)
    (x1 x2 : ExpandedElem) : Prop :=
  ApplyAtomRespects v G1.nodes x1.pAtom x1.pf x1.kp /\
  ApplyAtomRespects v G2.nodes x2.pAtom x2.pf x2.kp /\
  ArgOriginValid v G1 x1.pAtom x1.kp x2.pAtom x2.kp /\
  ArgOriginValid v G2 x2.pAtom x2.kp x1.pAtom x1.kp /\
  vtreeLcaSize v x1.kp x2.kp < maxCnt /\
  ApplyAtomRespects v G1.nodes x1.sAtom x1.sf x1.ks /\
  ApplyAtomRespects v G2.nodes x2.sAtom x2.sf x2.ks /\
  ArgOriginValid v G1 x1.sAtom x1.ks x2.sAtom x2.ks /\
  ArgOriginValid v G2 x2.sAtom x2.ks x1.sAtom x1.ks /\
  vtreeLcaSize v x1.ks x2.ks < maxCnt /\
  (allConst = true ->
    (!x1.pAtom.isConst && !x2.pAtom.isConst) = false /\
    (!x1.sAtom.isConst && !x2.sAtom.isConst) = false)

private abbrev TrimBudgetLoopPost {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (maxCnt : Nat) (allConst : Bool)
    (lenBound : Nat) (s0 : TrimApplyState) (res : Prod TrimApplyState (List VSSDDElem)) : Prop :=
  res.2.length <= lenBound /\
  (res.1.convTable.map Prod.fst).Nodup /\
  exists newKeys, res.1.convTable = newKeys ++ s0.convTable /\
    (forall p, Membership.mem newKeys p -> ValidConvKey v G1 G2 p.1 /\ keyNodeCount v p.1 < maxCnt) /\
    nodesDecompSize res.1.nodes <= nodesDecompSize s0.nodes + totalKeyWeight G1 G2 newKeys /\
    res.1.nodes.length <= s0.nodes.length + newKeys.length /\
    case4Count newKeys <= (if allConst then 0 else 2 * lenBound) + 2 * nonCase4Weight G1 G2 newKeys

private theorem validConvKey_extend {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    {tb1 tb0 nk : List (Prod TrimApplyKey Nat)}
    (heq : tb1 = nk ++ tb0)
    (hnk : forall p, Membership.mem nk p -> ValidConvKey v G1 G2 p.1)
    (h0 : forall key, Membership.mem (tb0.map Prod.fst) key -> ValidConvKey v G1 G2 key) :
    forall key, Membership.mem (tb1.map Prod.fst) key -> ValidConvKey v G1 G2 key := by
  intro key hmem
  rw [heq, List.map_append, List.mem_append] at hmem
  rcases hmem with hNew | hOld
  . cases List.mem_map.1 hNew with | intro p hp => rw [<- hp.2]; exact hnk p hp.1
  . exact h0 key hOld

/-- Helper: budget invariant for `applyTrimmedInner` parameterized by an abstract recursive step. -/
private theorem applyTrimmedInner_budget {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (op : Bool -> Bool -> Bool) (kw : Nat) (isOp : Bool) (maxCnt : Nat) (allConst : Bool)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (hrec : TrimBudgetRecSpec v G1 G2 maxCnt recCall)
    (x1 : ExpandedElem) (sub2 : List ExpandedElem)
    (hPairs : forall x2, Membership.mem sub2 x2 -> TrimBudgetPairOK v G1 G2 maxCnt allConst x1 x2)
    (s0 : TrimApplyState)
    (hnd0 : (s0.convTable.map Prod.fst).Nodup)
    (hval0 : forall key, Membership.mem (s0.convTable.map Prod.fst) key -> ValidConvKey v G1 G2 key) :
    TrimBudgetLoopPost v G1 G2 maxCnt allConst sub2.length s0
      (applyTrimmedInner v G1 G2 op kw isOp recCall x1 sub2 s0) := by
  induction sub2 generalizing s0 with
  | nil =>
    dsimp only [applyTrimmedInner]
    refine And.intro (Nat.le_refl 0) (And.intro hnd0 (Exists.intro []
      (And.intro rfl (And.intro (fun _ h => by cases h) (And.intro (by simp [totalKeyWeight])
        (And.intro (by simp) (by simp [case4Count])))))))
  | cons x2 rest2 ih2 =>
    suffices hmain : forall (res : Prod TrimApplyState (List VSSDDElem)),
        applyTrimmedInner v G1 G2 op kw isOp recCall x1 (x2 :: rest2) s0 = res ->
        TrimBudgetLoopPost v G1 G2 maxCnt allConst (x2 :: rest2).length s0 res from hmain _ rfl
    intro res hresEq
    have hp2 := hPairs x2 List.mem_cons_self
    have hpr := hrec x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false s0
      hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2.1 hnd0 hval0
    dsimp only at hpr
    let pr := recCall x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false s0
    cases hpr.1 with | intro nkP hnkP =>
    have hvalP := validConvKey_extend hnkP.1 (fun p hp => (hnkP.2.1 p hp).1) hval0
    unfold applyTrimmedInner at hresEq; dsimp only at hresEq
    change (if vssddConsistentAt pr.1.nodes pr.2.1 = true then _ else _) = res at hresEq
    by_cases hcons : vssddConsistentAt pr.1.nodes pr.2.1 = true
    . simp only [hcons, ite_true] at hresEq
      have hsr := hrec x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp pr.1
        hp2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2.2.1
        hp2.2.2.2.2.2.2.2.2.2.1 hpr.2 hvalP
      dsimp only at hsr
      let sr := recCall x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp pr.1
      cases hsr.1 with | intro nkS hnkS =>
      have hvalS := validConvKey_extend hnkS.1 (fun p hp => (hnkS.2.1 p hp).1) hvalP
      have hrest := ih2 (fun y hy => hPairs y (List.mem_cons_of_mem _ hy)) sr.1 hsr.2 hvalS
      cases hrest.2.2 with | intro nkR hnkR =>
      rw [<- hresEq]; dsimp only [TrimBudgetLoopPost]
      dsimp only [pr, sr] at hnkP hnkS hnkR hrest
      refine And.intro (by simp only [List.length_cons]; have := hrest.1; omega) (And.intro hrest.2.1 ?_)
      refine Exists.intro (nkR ++ nkS ++ nkP) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . rw [hnkR.1, hnkS.1, hnkP.1, List.append_assoc, List.append_assoc]
      . intro p hp
        rcases List.mem_append.1 hp with hRS | hP
        . rcases List.mem_append.1 hRS with hR | hS
          . exact hnkR.2.1 p hR
          . exact hnkS.2.1 p hS
        . exact hnkP.2.1 p hP
      . rw [totalKeyWeight_append, totalKeyWeight_append]
        have := hnkR.2.2.1; have := hnkS.2.2.1; have := hnkP.2.2.1; omega
      . simp only [List.length_append]
        have := hnkR.2.2.2.1; have := hnkS.2.2.2.1; have := hnkP.2.2.2.1; omega
      . rw [case4Count_append, case4Count_append, nonCase4Weight_append, nonCase4Weight_append]
        have hR := hnkR.2.2.2.2; have hS := hnkS.2.2.2.2; have hP := hnkP.2.2.2.2
        cases allConst
        . simp only [Bool.false_eq_true, ite_false] at hR
          simp only [Bool.false_eq_true, ite_false, List.length_cons]
          have h1 : (if (!x1.pAtom.isConst && !x2.pAtom.isConst) = true then 1 else 0) <= 1 := by
            cases (!x1.pAtom.isConst && !x2.pAtom.isConst) <;> decide
          have h2 : (if (!x1.sAtom.isConst && !x2.sAtom.isConst) = true then 1 else 0) <= 1 := by
            cases (!x1.sAtom.isConst && !x2.sAtom.isConst) <;> decide
          omega
        . have hac := hp2.2.2.2.2.2.2.2.2.2.2 rfl
          simp only [ite_true] at hR; simp only [ite_true]
          simp only [hac.1, hac.2, Bool.false_eq_true, ite_false] at hP hS
          omega
    . simp only [Bool.eq_false_iff.2 hcons, Bool.false_eq_true, ite_false] at hresEq
      subst hresEq
      have hrest := ih2 (fun y hy => hPairs y (List.mem_cons_of_mem _ hy)) pr.1 hpr.2 hvalP
      cases hrest.2.2 with | intro nkR hnkR =>
      dsimp only [pr] at hnkP hnkR hrest
      refine And.intro (by simp only [List.length_cons]; have := hrest.1; omega) (And.intro hrest.2.1 ?_)
      refine Exists.intro (nkR ++ nkP) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . rw [hnkR.1, hnkP.1, List.append_assoc]
      . intro p hp
        rcases List.mem_append.1 hp with hR | hP
        . exact hnkR.2.1 p hR
        . exact hnkP.2.1 p hP
      . rw [totalKeyWeight_append]
        have := hnkR.2.2.1; have := hnkP.2.2.1; omega
      . simp only [List.length_append]
        have := hnkR.2.2.2.1; have := hnkP.2.2.2.1; omega
      . rw [case4Count_append, nonCase4Weight_append]
        have hR := hnkR.2.2.2.2; have hP := hnkP.2.2.2.2
        cases allConst
        . simp only [Bool.false_eq_true, ite_false] at hR
          simp only [Bool.false_eq_true, ite_false, List.length_cons]
          have h1 : (if (!x1.pAtom.isConst && !x2.pAtom.isConst) = true then 1 else 0) <= 1 := by
            cases (!x1.pAtom.isConst && !x2.pAtom.isConst) <;> decide
          omega
        . have hac := hp2.2.2.2.2.2.2.2.2.2.2 rfl
          simp only [ite_true] at hR; simp only [ite_true]
          simp only [hac.1, Bool.false_eq_true, ite_false] at hP
          omega

/-- Helper: budget invariant for `applyTrimmedOuter` parameterized by an abstract recursive step. -/
private theorem applyTrimmedOuter_budget {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (op : Bool -> Bool -> Bool) (kw : Nat) (isOp : Bool) (maxCnt : Nat) (allConst : Bool)
    (recCall : ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool ->
      TrimApplyState -> Prod TrimApplyState (Prod Nat Nat))
    (hrec : TrimBudgetRecSpec v G1 G2 maxCnt recCall)
    (ex2 sub1 : List ExpandedElem)
    (hPairs : forall x1 x2, Membership.mem sub1 x1 -> Membership.mem ex2 x2 ->
      TrimBudgetPairOK v G1 G2 maxCnt allConst x1 x2)
    (s0 : TrimApplyState)
    (hnd0 : (s0.convTable.map Prod.fst).Nodup)
    (hval0 : forall key, Membership.mem (s0.convTable.map Prod.fst) key -> ValidConvKey v G1 G2 key) :
    TrimBudgetLoopPost v G1 G2 maxCnt allConst (sub1.length * ex2.length) s0
      (applyTrimmedOuter v G1 G2 op kw isOp recCall ex2 sub1 s0) := by
  induction sub1 generalizing s0 with
  | nil =>
    dsimp only [applyTrimmedOuter]
    refine And.intro (by simp) (And.intro hnd0 (Exists.intro []
      (And.intro rfl (And.intro (fun _ h => by cases h) (And.intro (by simp [totalKeyWeight])
        (And.intro (by simp) (by simp [case4Count])))))))
  | cons x1 rest1 ih1 =>
    dsimp only [applyTrimmedOuter]
    have hIn := applyTrimmedInner_budget op kw isOp maxCnt allConst recCall hrec x1 ex2
      (fun x2 hx2 => hPairs x1 x2 List.mem_cons_self hx2) s0 hnd0 hval0
    let r1 := applyTrimmedInner v G1 G2 op kw isOp recCall x1 ex2 s0
    cases hIn.2.2 with | intro nk1 hnk1 =>
    have hval1 := validConvKey_extend hnk1.1 (fun p hp => (hnk1.2.1 p hp).1) hval0
    have hOut := ih1 (fun y x2 hy hx2 => hPairs y x2 (List.mem_cons_of_mem _ hy) hx2) r1.1 hIn.2.1 hval1
    cases hOut.2.2 with | intro nk2 hnk2 =>
    dsimp only [r1] at hIn hnk1 hOut hnk2; dsimp only [TrimBudgetLoopPost]
    refine And.intro (by
        simp only [List.length_append, List.length_cons, Nat.succ_mul]
        have := hIn.1; have := hOut.1; omega)
      (And.intro hOut.2.1 (Exists.intro (nk2 ++ nk1)
        (And.intro (by rw [hnk2.1, hnk1.1, List.append_assoc]) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . intro p hp
      rcases List.mem_append.1 hp with h2 | h1
      . exact hnk2.2.1 p h2
      . exact hnk1.2.1 p h1
    . rw [totalKeyWeight_append]
      have := hnk2.2.2.1; have := hnk1.2.2.1; omega
    . simp only [List.length_append]
      have := hnk2.2.2.2.1; have := hnk1.2.2.2.1; omega
    . rw [case4Count_append, nonCase4Weight_append]
      have h2 := hnk2.2.2.2.2; have h1 := hnk1.2.2.2.2
      cases allConst
      . simp only [Bool.false_eq_true, ite_false] at h1 h2
        simp only [Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]; omega
      . simp only [ite_true] at h1 h2; simp only [ite_true]; omega

/-- Full budget, `Nodup`, `ValidConvKey`, and Case (iv) charging invariant for `applyTrimmedGo`. -/
private theorem applyTrimmedGo_budget {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (op : Bool -> Bool -> Bool) :
    forall (fuel : Nat) (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 : Nat) (isOp : Bool)
      (st : TrimApplyState),
      ApplyAtomRespects v G1.nodes a1 f1 k1 ->
      ApplyAtomRespects v G2.nodes a2 f2 k2 ->
      ArgOriginValid v G1 a1 k1 a2 k2 ->
      ArgOriginValid v G2 a2 k2 a1 k1 ->
      vtreeLcaSize v k1 k2 < fuel ->
      (st.convTable.map Prod.fst).Nodup ->
      (forall key, Membership.mem (st.convTable.map Prod.fst) key -> ValidConvKey v G1 G2 key) ->
      let res := applyTrimmedGo v G1 G2 op fuel a1 a2 f1 f2 k1 k2 isOp st
      (exists newKeys, res.1.convTable = newKeys ++ st.convTable /\
        (forall p, Membership.mem newKeys p ->
          ValidConvKey v G1 G2 p.1 /\ keyNodeCount v p.1 <= vtreeLcaSize v k1 k2) /\
        nodesDecompSize res.1.nodes <= nodesDecompSize st.nodes + totalKeyWeight G1 G2 newKeys /\
        res.1.nodes.length <= st.nodes.length + newKeys.length /\
        case4Count newKeys <= (if (!a1.isConst && !a2.isConst) then 1 else 0) +
          2 * nonCase4Weight G1 G2 newKeys) /\
      (res.1.convTable.map Prod.fst).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro a1 a2 f1 f2 k1 k2 isOp st hr1 hr2 hOrig1 hOrig2 hfuel hnd hval
    by_cases hbase : isTrimmedBase a1 a2 k1 k2 = true
    . simp only [applyTrimmedGo, hbase, ite_true]
      exact And.intro (Exists.intro [] (And.intro rfl (And.intro (fun _ h => by cases h)
        (And.intro (by simp [totalKeyWeight]) (And.intro (by simp) (by simp [case4Count])))))) hnd
    . have hbaseF : isTrimmedBase a1 a2 k1 k2 = false := Bool.eq_false_iff.2 hbase
      let kw := vtreeLcaId v k1 k2
      let e1 := if a1.isConst then 0 else k1 - kw
      let e2 := if a2.isConst then 0 else k2 - kw
      let ew := vtreeMinIsoId v kw
      let key := TrimApplyKey.mk a1 a2 f1 f2 e1 e2 ew isOp
      have hNodeLR : exists l r : Vtree n,
          vtreeNodeAtId v kw = some (.node l r) /\
          (a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r))) /\
          (a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r))) :=
        nonBase_lca_node hv hr1 hr2 hbaseF
      cases hNodeLR with | intro l hl => cases hl with | intro r hlr =>
      simp only [applyTrimmedGo, hbaseF, Bool.false_eq_true, ite_false]
      cases hlu : st.convTable.lookup key with
      | some cIdx =>
        exact And.intro (Exists.intro [] (And.intro rfl (And.intro (fun _ h => by cases h)
          (And.intro (by simp [totalKeyWeight]) (And.intro (by simp) (by simp [case4Count])))))) hnd
      | none =>
        dsimp only
        rw [hlr.1]
        dsimp only
        have hlcaSz : vtreeLcaSize v k1 k2 = vtreeNodeCount (.node l r) := by
          simp [vtreeLcaSize, kw, hlr.1]
        have hszW : vtreeNodeCount (.node l r) <= fuel := by omega
        have hex1S := trimmedExpand_sound hlr.1 hr1 hlr.2.1
        have hex2S := trimmedExpand_sound hlr.1 hr2 hlr.2.2
        have hex1O := trimmedExpand_origin_and_len hv h1 hlr.1 hr1 hlr.2.1 hOrig1 rfl
          (applyAtomRespects_const_or_node hr2)
        have hex2O := trimmedExpand_origin_and_len hv h2 hlr.1 hr2 hlr.2.2 hOrig2 (vtreeLcaId_comm v k1 k2)
          (applyAtomRespects_const_or_node hr1)
        dsimp only at hex1S hex2S hex1O hex2O
        let ex1 := trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l)
        let ex2 := trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l)
        have hSubLR : forall {c : Nat} {a : ApplyAtom} {f : Bool} {nodes : List VSSDDNode},
            ApplyAtomRespects v nodes a f c ->
            (c = 0 \/ (kw < c /\ c < kw + vtreeNodeCount (.node l r))) ->
            a.isConst = true \/ exists wc, vtreeNodeAtId v c = some wc /\ wc.Subtree (.node l r) := by
          intro c a f nodes hra hcb
          rcases applyAtomRespects_const_or_node hra with hc | hnc
          . exact Or.inl hc.1
          . cases hnc.2 with | intro wc hwc =>
            rcases hcb with hc0 | hbd
            . subst hc0; simp [vtreeNodeAtId] at hwc
            . have hlt : c - kw < vtreeNodeCount (.node l r) := by omega
              have hadd := vtreeNodeAtId_add hlr.1 hlt
              have hs : kw + (c - kw) = c := by omega
              rw [hs, hwc] at hadd
              exact Or.inr (Exists.intro wc (And.intro hwc (vtreeSubtreeAtOffset_subtree hadd.symm)))
        have hNotBothSide : a1.isConst = false -> a2.isConst = false -> kw < k1 -> kw < k2 ->
            (k1 < kw + 1 + vtreeNodeCount l /\ kw + 1 + vtreeNodeCount l <= k2) \/
            (k2 < kw + 1 + vtreeNodeCount l /\ kw + 1 + vtreeNodeCount l <= k1) := by
          intro hnc1 hnc2 hk1gt hk2gt
          have hsub1 : kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r) :=
            hlr.2.1.elim (fun h => by rw [h] at hnc1; cases hnc1) id
          have hsub2 : kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r) :=
            hlr.2.2.elim (fun h => by rw [h] at hnc2; cases hnc2) id
          have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
          by_cases h1L : k1 < kw + 1 + vtreeNodeCount l
          . by_cases h2L : k2 < kw + 1 + vtreeNodeCount l
            . exfalso
              have hP := lcaSize_lt_of_in_child hv hlr.1 (c1 := k1) (c2 := k2)
                (Or.inl (And.intro (Or.inr (And.intro hk1gt h1L)) (Or.inr (And.intro hk2gt h2L))))
              omega
            . exact Or.inl (And.intro h1L (by omega))
          . by_cases h2L : k2 < kw + 1 + vtreeNodeCount l
            . exact Or.inr (And.intro h2L (by omega))
            . exfalso
              have hS := lcaSize_lt_of_in_child hv hlr.1 (c1 := k1) (c2 := k2)
                (Or.inr (And.intro (Or.inr (And.intro (by omega) hsub1.2))
                  (Or.inr (And.intro (by omega) hsub2.2))))
              omega
        have hExLenAndConst : ex1.length * ex2.length <= keyWeight G1 G2 key /\
            (isCase4Key key = true ->
              forall x1 x2, Membership.mem ex1 x1 -> Membership.mem ex2 x2 ->
                (!x1.pAtom.isConst && !x2.pAtom.isConst) = false /\
                (!x1.sAtom.isConst && !x2.sAtom.isConst) = false) := by
          by_cases hc1 : a1.isConst = true
          . have hk10 : k1 = 0 := by cases a1 with | const _ => exact hr1.2 | _ => cases hc1
            have hkw2 : kw = k2 := by simp [kw, hk10, vtreeLcaId]
            have hnc2 : a2.isConst = false := by
              cases a2 with
              | const _ =>
                have hk20 : k2 = 0 := hr2.2
                cases ha1 : a1 with
                | const _ => rw [ha1] at hbaseF; simp [isTrimmedBase, hk10, hk20] at hbaseF
                | lit _ | decomp _ => rw [ha1] at hc1; cases hc1
              | lit _ | decomp _ => rfl
            have hlen1 := (hex1O.1 hc1).1
            have hlen2 := hex2O.2.1 hnc2 hkw2.symm
            refine And.intro (by
                dsimp only [ex1, ex2]; rw [hlen1, hlen2]; simp [keyWeight, key, hc1])
              (fun h4 => by simp [isCase4Key, key, hc1] at h4)
          . have hnc1 : a1.isConst = false := Bool.eq_false_iff.2 hc1
            by_cases hc2 : a2.isConst = true
            . have hk20 : k2 = 0 := by cases a2 with | const _ => exact hr2.2 | _ => cases hc2
              have hsub1 : kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r) :=
                hlr.2.1.elim (fun h => by rw [h] at hnc1; cases hnc1) id
              have hk1ne : (k1 == 0) = false := by
                have := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hlr.1)).1; simp; omega
              have hkw1 : kw = k1 := by simp [kw, hk20, vtreeLcaId, hk1ne]
              have hlen1 := hex1O.2.1 hnc1 hkw1.symm
              have hlen2 := (hex2O.1 hc2).1
              refine And.intro (by
                  dsimp only [ex1, ex2]; rw [hlen1, hlen2]; simp [keyWeight, key, hnc1, hc2])
                (fun h4 => by simp [isCase4Key, key, hc2] at h4)
            . have hnc2 : a2.isConst = false := Bool.eq_false_iff.2 hc2
              have hsub1 : kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r) :=
                hlr.2.1.elim (fun h => by rw [h] at hnc1; cases hnc1) id
              have hsub2 : kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r) :=
                hlr.2.2.elim (fun h => by rw [h] at hnc2; cases hnc2) id
              have he1Def : e1 = k1 - kw := by simp [e1, hnc1]
              have he2Def : e2 = k2 - kw := by simp [e2, hnc2]
              by_cases he1z : e1 = 0
              . have hk1w : k1 = kw := by omega
                have hlen1 := hex1O.2.1 hnc1 hk1w
                by_cases he2z : e2 = 0
                . have hk2w : k2 = kw := by omega
                  have hlen2 := hex2O.2.1 hnc2 hk2w
                  refine And.intro (by
                      dsimp only [ex1, ex2]; rw [hlen1, hlen2]
                      simp [keyWeight, key, hnc1, hnc2, he1z, he2z])
                    (fun h4 => by simp [isCase4Key, key, he1z] at h4)
                . have hk2gt : kw < k2 := by omega
                  have hlen2Le : ex2.length <= 2 := by
                    by_cases hL : k2 < kw + 1 + vtreeNodeCount l
                    . rw [(hex2O.2.2.1 hnc2 hk2gt hL).1]
                    . rw [(hex2O.2.2.2.1 hnc2 (by omega)).1]; omega
                  have he2f : (e2 == 0) = false := by simp [he2z]
                  refine And.intro (by
                      simp only [keyWeight, key, hnc1, hnc2, he1z, he2f, beq_self_eq_true, Bool.false_eq_true,
                        Bool.and_false, ite_false, ite_true]
                      rw [hlen1]; have h := Nat.mul_le_mul_left (atomDeg G1.nodes a1) hlen2Le; omega)
                    (fun h4 => by simp [isCase4Key, key, he1z] at h4)
              . have hk1gt : kw < k1 := by omega
                have he1f : (e1 == 0) = false := by simp [he1z]
                by_cases he2z : e2 = 0
                . have hk2w : k2 = kw := by omega
                  have hlen2 := hex2O.2.1 hnc2 hk2w
                  have hlen1Le : ex1.length <= 2 := by
                    by_cases hL : k1 < kw + 1 + vtreeNodeCount l
                    . rw [(hex1O.2.2.1 hnc1 hk1gt hL).1]
                    . rw [(hex1O.2.2.2.1 hnc1 (by omega)).1]; omega
                  refine And.intro (by
                      simp only [keyWeight, key, hnc1, hnc2, he1f, he2z, beq_self_eq_true, Bool.false_eq_true,
                        Bool.false_and, ite_false, ite_true]
                      rw [hlen2]; have h := Nat.mul_le_mul_right (atomDeg G2.nodes a2) hlen1Le; omega)
                    (fun h4 => by simp [isCase4Key, key, he2z] at h4)
                . have hk2gt : kw < k2 := by omega
                  have he2f : (e2 == 0) = false := by simp [he2z]
                  rcases hNotBothSide hnc1 hnc2 hk1gt hk2gt with hLR | hRL
                  . have h1L := hex1O.2.2.1 hnc1 hk1gt hLR.1
                    have h2R := hex2O.2.2.2.1 hnc2 hLR.2
                    refine And.intro (by
                        simp only [keyWeight, key, hnc1, hnc2, he1f, he2f, Bool.false_eq_true,
                          Bool.false_and, ite_false]
                        rw [h1L.1, h2R.1])
                      (fun _ x1 x2 hx1 hx2 => And.intro
                        (by simp [(h2R.2 x2 hx2)]) (by simp [(h1L.2 x1 hx1)]))
                  . have h1R := hex1O.2.2.2.1 hnc1 hRL.2
                    have h2L := hex2O.2.2.1 hnc2 hk2gt hRL.1
                    refine And.intro (by
                        simp only [keyWeight, key, hnc1, hnc2, he1f, he2f, Bool.false_eq_true,
                          Bool.false_and, ite_false]
                        rw [h1R.1, h2L.1])
                      (fun _ x1 x2 hx1 hx2 => And.intro
                        (by simp [(h1R.2 x1 hx1)]) (by simp [(h2L.2 x2 hx2)]))
        have hLp := applyTrimmedOuter_budget op kw isOp (vtreeNodeCount (.node l r)) (isCase4Key key)
          (applyTrimmedGo v G1 G2 op fuel)
          (fun a1' a2' f1' f2' k1' k2' bOp' st' hr1' hr2' ho1' ho2' hlt' hnd' hval' => by
            have hr := ih a1' a2' f1' f2' k1' k2' bOp' st' hr1' hr2' ho1' ho2' (by omega) hnd' hval'
            dsimp only at hr
            cases hr.1 with | intro nk hnk =>
            exact And.intro (Exists.intro nk (And.intro hnk.1 (And.intro
              (fun p hp => And.intro (hnk.2.1 p hp).1 (by have := (hnk.2.1 p hp).2; omega))
              hnk.2.2))) hr.2)
          ex2 ex1
          (fun x1 x2 hx1 hx2 => by
            have h1s := hex1S.1 x1 hx1; have h2s := hex2S.1 x2 hx2
            have hP := lcaSize_lt_of_in_child hv hlr.1 (Or.inl (And.intro h1s.2.2.1 h2s.2.2.1))
            have hS := lcaSize_lt_of_in_child hv hlr.1 (Or.inr (And.intro h1s.2.2.2 h2s.2.2.2))
            have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
            have hSubP1 := hSubLR h1s.1 (by
              rcases h1s.2.2.1 with h | h; exact Or.inl h; exact Or.inr (And.intro h.1 (by omega)))
            have hSubP2 := hSubLR h2s.1 (by
              rcases h2s.2.2.1 with h | h; exact Or.inl h; exact Or.inr (And.intro h.1 (by omega)))
            have hSubS1 := hSubLR h1s.2.1 (by
              rcases h1s.2.2.2 with h | h; exact Or.inl h; exact Or.inr (And.intro (by omega) h.2))
            have hSubS2 := hSubLR h2s.2.1 (by
              rcases h2s.2.2.2 with h | h; exact Or.inl h; exact Or.inr (And.intro (by omega) h.2))
            exact And.intro h1s.1 (And.intro h2s.1 (And.intro (hex1O.2.2.2.2 x1 hx1 _ _ hSubP2).1
              (And.intro (hex2O.2.2.2.2 x2 hx2 _ _ hSubP1).1 (And.intro hP.1
                (And.intro h1s.2.1 (And.intro h2s.2.1 (And.intro (hex1O.2.2.2.2 x1 hx1 _ _ hSubS2).2
                  (And.intro (hex2O.2.2.2.2 x2 hx2 _ _ hSubS1).2 (And.intro hS.1
                    (fun h4 => hExLenAndConst.2 h4 x1 x2 hx1 hx2)))))))))))
          st hnd hval
        let lp := applyTrimmedOuter v G1 G2 op kw isOp (applyTrimmedGo v G1 G2 op fuel) ex2 ex1 st
        cases hLp.2.2 with | intro nkLp hnkLp =>
        let intern := trimApplyIntern lp.1 ew lp.2
        have hInternB : intern.1.convTable = lp.1.convTable /\
            intern.1.nodes.length <= lp.1.nodes.length + 1 /\
            nodesDecompSize intern.1.nodes <= nodesDecompSize lp.1.nodes + lp.2.length := by
          unfold intern trimApplyIntern; dsimp only
          cases lp.1.uniqTable.lookup (TrimUniqKey.mk ew lp.2) with
          | some _ => exact And.intro rfl (And.intro (Nat.le_succ _) (Nat.le_add_right _ _))
          | none =>
            refine And.intro rfl (And.intro (by simp) (by
              simp [nodesDecompSize, List.map_append, List.sum_append, VSSDDNode.decompSize]))
        have hKeyCnt : keyNodeCount v key = vtreeNodeCount (.node l r) := by
          have hewSome : exists u, vtreeNodeAtId v ew = some u /\ vtreeIsIso (.node l r) u = true := by
            have hkpos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hlr.1)).1
            have hne : (kw == 0) = false := by simp; omega
            let pIso : Nat -> Bool := fun id =>
              match vtreeNodeAtId v id with | some w => vtreeIsIso (.node l r) w | none => false
            have hEq : ew = match ((List.range (vtreeNodeCount v)).map (fun i => i + 1)).find? pIso with
                | some m => m | none => kw := by
              unfold ew vtreeMinIsoId; simp only [hne, Bool.false_eq_true, ite_false, hlr.1]; rfl
            rw [hEq]
            cases hf : ((List.range (vtreeNodeCount v)).map (fun i => i + 1)).find? pIso with
            | none => exact Exists.intro (.node l r) (And.intro hlr.1 (vtreeIsIso_refl _))
            | some m =>
              have hpm := List.find?_some hf
              cases hm : vtreeNodeAtId v m with
              | none => simp [pIso, hm] at hpm
              | some u => simp only [pIso, hm] at hpm; exact Exists.intro u (And.intro rfl hpm)
          cases hewSome with | intro u hu =>
          simp only [keyNodeCount, key, hu.1]
          exact (vtreeIsIso_nodeCount hu.2).symm
        have hNotMem : Not (Membership.mem (intern.1.convTable.map Prod.fst) key) := by
          rw [hInternB.1, hnkLp.1, List.map_append, List.mem_append]
          intro hor
          rcases hor with hNew | hOld
          . cases List.mem_map.1 hNew with | intro p hp =>
            have hlt := (hnkLp.2.1 p hp.1).2
            rw [hp.2, hKeyCnt] at hlt; omega
          . exact (vssdd_lookup_eq_none_iff.1 hlu) hOld
        have hKeyValid : ValidConvKey v G1 G2 key :=
          Exists.intro k1 (Exists.intro k2 (Exists.intro kw (Exists.intro l (Exists.intro r
            (And.intro hr1 (And.intro hr2 (And.intro rfl (And.intro hlr.1
              (And.intro rfl (And.intro rfl (And.intro rfl (And.intro hOrig1 hOrig2))))))))))))
        refine And.intro (Exists.intro ((key, intern.2) :: nkLp)
          (And.intro (by change _ = (key, intern.2) :: (nkLp ++ st.convTable); rw [hInternB.1, hnkLp.1])
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
          (by
            change (key :: intern.1.convTable.map Prod.fst).Nodup
            exact List.nodup_cons.2 (And.intro hNotMem (by rw [hInternB.1]; exact hLp.2.1)))
        . intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          . exact And.intro hKeyValid (by rw [hlcaSz, hKeyCnt])
          . have h := hnkLp.2.1 p hmem
            exact And.intro h.1 (by rw [hlcaSz]; omega)
        . simp only [totalKeyWeight, List.map_cons, List.sum_cons]
          have h1' := hInternB.2.2; have h2' := hnkLp.2.2.1; have h3' := hLp.1; have h4' := hExLenAndConst.1
          change nodesDecompSize intern.1.nodes <= _
          unfold totalKeyWeight at h2'
          dsimp only [lp] at h1' h3'
          omega
        . simp only [List.length_cons]
          have h1' := hInternB.2.1; have h2' := hnkLp.2.2.2.1
          change intern.1.nodes.length <= _
          dsimp only [lp] at h1'
          omega
        . simp only [case4Count, nonCase4Weight, List.filter_cons, List.map_cons, List.sum_cons]
          have hLpC4 := hnkLp.2.2.2.2
          simp only [case4Count, nonCase4Weight] at hLpC4
          by_cases hc4 : isCase4Key key = true
          . have hnc12 : (!a1.isConst && !a2.isConst) = true := by
              simp only [isCase4Key, key, Bool.and_eq_true] at hc4
              simp [hc4.1.1.1, hc4.1.1.2]
            simp only [hc4, ite_true] at hLpC4
            simp only [hc4, ite_true, List.length_cons, hnc12]
            omega
          . have hc4F : isCase4Key key = false := Bool.eq_false_iff.2 hc4
            simp only [hc4F, Bool.false_eq_true, ite_false] at hLpC4
            simp only [hc4F, Bool.false_eq_true, ite_false]
            have h4' := hExLenAndConst.1
            omega

/-- Polarity bit distinguishing `(a, f)` among atoms arising from the same non-constant node `c`. -/
private def atomPolBit (a : ApplyAtom) (f : Bool) : Bool :=
  match a with
  | .lit pos => pos
  | _ => f

private theorem atom_eq_of_same_origin {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {a1 a2 : ApplyAtom} {f1 f2 : Bool} {k1 k2 c : Nat}
    (hr1 : ApplyAtomRespects v nodes a1 f1 k1) (hr2 : ApplyAtomRespects v nodes a2 f2 k2)
    (ho1 : (exists els, nodes[c]? = some (VSSDDNode.decomp els) /\ a1 = .decomp c) \/
           (exists pos, nodes[c]? = some (.lit pos) /\ exists pos', a1 = .lit pos'))
    (ho2 : (exists els, nodes[c]? = some (VSSDDNode.decomp els) /\ a2 = .decomp c) \/
           (exists pos, nodes[c]? = some (.lit pos) /\ exists pos', a2 = .lit pos'))
    (hpol : atomPolBit a1 f1 = atomPolBit a2 f2) :
    a1 = a2 /\ f1 = f2 := by
  rcases ho1 with hd1 | hl1
  . cases hd1 with | intro els1 h1 =>
    rcases ho2 with hd2 | hl2
    . cases hd2 with | intro els2 h2 =>
      rw [h1.2, h2.2] at hpol; exact And.intro (h1.2.trans h2.2.symm) hpol
    . cases hl2 with | intro pos2 h2 => rw [h1.1] at h2; cases h2.1
  . cases hl1 with | intro pos1 h1 =>
    rcases ho2 with hd2 | hl2
    . cases hd2 with | intro els2 h2 => rw [h1.1] at h2; cases h2.1
    . cases hl2 with | intro pos2 h2 =>
      cases h1.2 with | intro p1 hp1 => cases h2.2 with | intro p2 hp2 =>
      rw [hp1] at hr1 hpol; rw [hp2] at hr2 hpol
      dsimp only [atomPolBit] at hpol; subst hpol
      exact And.intro (hp1.trans hp2.symm) (hr1.1.trans hr2.1.symm)

/-- Swap arguments 1 and 2 of a `TrimApplyKey` (involution unifying Cases (0a)/(0b) and (ii)/(iii)). -/
private def swapTrimKey (k : TrimApplyKey) : TrimApplyKey :=
  TrimApplyKey.mk k.a2 k.a1 k.f2 k.f1 k.e2 k.e1 k.ew k.isOp

private theorem swapTrimKey_injective : Function.Injective swapTrimKey := by
  intro k1 k2 h
  cases k1; cases k2; simp only [swapTrimKey, TrimApplyKey.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

private theorem validConvKey_swap {n : Nat} {v : Vtree n} {G1 G2 : VSSDD} {k : TrimApplyKey}
    (h : ValidConvKey v G1 G2 k) : ValidConvKey v G2 G1 (swapTrimKey k) := by
  cases h with | intro k1 h1 => cases h1 with | intro k2 h2 =>
  cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
  exact Exists.intro k2 (Exists.intro k1 (Exists.intro kw (Exists.intro l (Exists.intro r
    (And.intro h5.2.1 (And.intro h5.1 (And.intro (by rw [vtreeLcaId_comm]; exact h5.2.2.1)
      (And.intro h5.2.2.2.1 (And.intro h5.2.2.2.2.1 (And.intro h5.2.2.2.2.2.2.1
        (And.intro h5.2.2.2.2.2.1 (And.intro h5.2.2.2.2.2.2.2.2 h5.2.2.2.2.2.2.2.1))))))))))))

private theorem list_sum_mul_left (c : Nat) (l : List Nat) : (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with | nil => simp | cons a r ih => simp [ih, Nat.mul_add]

private theorem list_sum_mul_right (c : Nat) (l : List Nat) : (l.map (fun x => x * c)).sum = l.sum * c := by
  induction l with | nil => simp | cons a r ih => simp [ih, Nat.add_mul]

private theorem list_sum_const {alpha : Type} (l : List alpha) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega

private theorem decomp_lt_of_getElem {G : VSSDD} {idx : Nat} {elems : List VSSDDElem}
    (h : G.nodes[idx]? = some (VSSDDNode.decomp elems)) : idx < G.nodes.length := by
  by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h

private theorem ew_of_decomp_reach {n : Nat} {v : Vtree n} {G : VSSDD} (hIV : IdenticalVtreeRule v G)
    {idx k k' : Nat} {w w' : Vtree n} {elems : List VSSDDElem}
    (hndG : G.nodes[idx]? = some (VSSDDNode.decomp elems))
    (hr1 : ReachableAt G idx k) (hr2 : ReachableAt G idx k')
    (hk1 : vtreeNodeAtId v k = some w) (hk2 : vtreeNodeAtId v k' = some w') :
    vtreeIsIso w w' = true /\ vtreeMinIsoId v k = vtreeMinIsoId v k' := by
  have hnc : IsNonConstNode G.nodes idx := fun b hb => by rw [hndG] at hb; cases hb
  cases hIV idx k k' hr1 hr2 hnc with | intro u1 h1 => cases h1 with | intro u2 h2 =>
  have heq1 : u1 = w := Option.some.inj (h2.1.symm.trans hk1)
  have heq2 : u2 = w' := Option.some.inj (h2.2.1.symm.trans hk2)
  subst heq1; subst heq2
  exact And.intro h2.2.2 ((vtreeMinIsoId_eq_iff hk1 hk2).2 h2.2.2)

private theorem decomp_of_rel_zero {n : Nat} {v : Vtree n} {G : VSSDD} {a : ApplyAtom} {f : Bool}
    {k kw : Nat} {l r : Vtree n} (hr : ApplyAtomRespects v G.nodes a f k)
    (hkw : vtreeNodeAtId v kw = some (.node l r)) (hnc : a.isConst = false)
    (hle : kw <= k) (hz : k - kw = 0) :
    k = kw /\ exists idx elems, a = .decomp idx /\ G.nodes[idx]? = some (VSSDDNode.decomp elems) := by
  have hkeq : k = kw := by omega
  subst hkeq
  cases a with
  | const _ => cases hnc
  | lit _ => cases hr.2 with | intro _ hv0 => rw [hkw] at hv0; cases hv0
  | decomp idx =>
    cases hr.1 with | intro elems he =>
    exact And.intro rfl (Exists.intro idx (Exists.intro elems (And.intro rfl he)))

private theorem sub_of_valid_key {n : Nat} {v : Vtree n} {G1 G2 : VSSDD} (hv : v.IsValid)
    {k : TrimApplyKey} {k1 k2 kw : Nat} {l r : Vtree n}
    (hr1 : ApplyAtomRespects v G1.nodes k.a1 k.f1 k1) (hr2 : ApplyAtomRespects v G2.nodes k.a2 k.f2 k2)
    (hkw : kw = vtreeLcaId v k1 k2) (hndW : vtreeNodeAtId v kw = some (.node l r)) :
    (k.a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r))) /\
    (k.a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r))) := by
  rcases vtreeLcaId_general hv hr1 hr2 with h00 | hw
  . rw [hkw, h00.2.2] at hndW; simp [vtreeNodeAtId] at hndW
  . cases hw with | intro w hw =>
    rw [<- hkw] at hw
    have heq : w = .node l r := Option.some.inj (hw.1.symm.trans hndW)
    subst heq; exact hw.2

/-- Case (0a) weight bound (`k.a1.isConst = true`): `<= 8 * G2.decompSize`. -/
private theorem case0a_bound {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hIV2 : IdenticalVtreeRule v G2) (L : List TrimApplyKey) (hnd : L.Nodup)
    (hval : forall k, Membership.mem L k -> ValidConvKey v G1 G2 k /\ k.a1.isConst = true) :
    (L.map (keyWeight G1 G2)).sum <= 8 * G2.decompSize := by
  let T0a := (List.range G2.nodes.length).flatMap (fun idx2 =>
    [false, true].flatMap (fun b1 => [false, true].flatMap (fun f2 =>
      [false, true].map (fun isOp => (idx2, (b1, (f2, isOp)))))))
  have hT0a : (T0a.map (fun t => decompLen G2.nodes t.1)).sum = 8 * G2.decompSize := by
    dsimp only [T0a]; rw [list_sum_flatMap]
    have hEq : (List.range G2.nodes.length).map (fun idx2 =>
          (([false, true].flatMap (fun b1 => [false, true].flatMap (fun f2 =>
            [false, true].map (fun isOp => (idx2, (b1, (f2, isOp))))))).map
              (fun t => decompLen G2.nodes t.1)).sum) =
        (List.range G2.nodes.length).map (fun idx2 => 8 * decompLen G2.nodes idx2) :=
      List.map_congr_left (fun idx2 _ => by simp [List.flatMap_cons]; omega)
    rw [hEq]
    have hM := list_sum_mul_left 8 ((List.range G2.nodes.length).map (decompLen G2.nodes))
    rw [List.map_map] at hM
    change ((List.range G2.nodes.length).map (Function.comp (fun x => 8 * x) (decompLen G2.nodes))).sum = _
    rw [hM, sum_decompLen_range]; rfl
  rw [<- hT0a]
  apply list_sum_le_of_rel L T0a (keyWeight G1 G2) (fun t => decompLen G2.nodes t.1)
    (fun k t => k.a1 = .const t.2.1 /\ k.a2 = .decomp t.1 /\ k.f2 = t.2.2.1 /\ k.isOp = t.2.2.2) hnd
  . intro k hk
    have hv0 := hval k hk
    cases hv0.1 with | intro k1 h1 => cases h1 with | intro k2 h2 =>
    cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
    cases ha1 : k.a1 with
    | lit _ | decomp _ => rw [ha1] at hv0; cases hv0.2
    | const b1 =>
      have hr1 := h5.1; rw [ha1] at hr1
      have hkw2 : kw = k2 := by rw [h5.2.2.1, hr1.2]; simp [vtreeLcaId]
      have hnc2 : k.a2.isConst = false := by
        cases ha2 : k.a2 with
        | const _ => have hr2 := h5.2.1; rw [ha2] at hr2; rw [hkw2, hr2.2] at h5; simp [vtreeNodeAtId] at h5
        | lit _ | decomp _ => rfl
      have hdec2 := decomp_of_rel_zero h5.2.1 h5.2.2.2.1 hnc2 (by omega) (by omega)
      cases hdec2.2 with | intro idx2 h6 => cases h6 with | intro elems2 h7 =>
      refine Exists.intro (idx2, (b1, (k.f2, k.isOp))) (And.intro ?_ (And.intro
        (And.intro rfl (And.intro h7.1 (And.intro rfl rfl))) ?_))
      . apply List.mem_flatMap.2
        refine Exists.intro idx2 (And.intro (List.mem_range.2 (decomp_lt_of_getElem h7.2)) ?_)
        cases b1 <;> cases k.f2 <;> cases k.isOp <;> simp
      . simp [keyWeight, ha1, ApplyAtom.isConst, h7.1, atomDeg]
  . intro k k' t hk hk' hr hr'
    cases (hval k hk).1 with | intro k1 h1 => cases h1 with | intro k2 h2 =>
    cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
    cases (hval k' hk').1 with | intro k1' h1' => cases h1' with | intro k2' h2' =>
    cases h2' with | intro kw' h3' => cases h3' with | intro l' h4' => cases h4' with | intro r' h5' =>
    have hr1 := h5.1; have hr1' := h5'.1; rw [hr.1] at hr1; rw [hr'.1] at hr1'
    have hf1 : k.f1 = false := hr1.1; have hf1' : k'.f1 = false := hr1'.1
    have he1 : k.e1 = 0 := by rw [h5.2.2.2.2.2.1, hr.1]; rfl
    have he1' : k'.e1 = 0 := by rw [h5'.2.2.2.2.2.1, hr'.1]; rfl
    have hkw2 : kw = k2 := by rw [h5.2.2.1, hr1.2]; simp [vtreeLcaId]
    have hkw2' : kw' = k2' := by rw [h5'.2.2.1, hr1'.2]; simp [vtreeLcaId]
    have he2 : k.e2 = 0 := by rw [h5.2.2.2.2.2.2.1, hr.2.1, hkw2]; simp [ApplyAtom.isConst]
    have he2' : k'.e2 = 0 := by rw [h5'.2.2.2.2.2.2.1, hr'.2.1, hkw2']; simp [ApplyAtom.isConst]
    have hr2 := h5.2.1; rw [hr.2.1] at hr2
    cases hr2.1 with | intro els2 hels2 =>
    have hrc := argOriginValid_reach_decomp (by rw [<- hr.2.1]; exact h5.2.2.2.2.2.2.2.2)
    have hrc' := argOriginValid_reach_decomp (by rw [<- hr'.2.1]; exact h5'.2.2.2.2.2.2.2.2)
    have hewEq : k.ew = k'.ew := by
      rw [h5.2.2.2.2.1, h5'.2.2.2.2.1, hkw2, hkw2']
      exact (ew_of_decomp_reach hIV2 hels2 hrc hrc' (by rw [<- hkw2]; exact h5.2.2.2.1)
        (by rw [<- hkw2']; exact h5'.2.2.2.1)).2
    cases k; cases k'; dsimp only at *
    rw [hr.1, hr'.1, hr.2.1, hr'.2.1, hf1, hf1', hr.2.2.1, hr'.2.2.1, he1, he1', he2, he2', hewEq,
      hr.2.2.2, hr'.2.2.2]

private abbrev CaseIITarget : Type :=
  Sum (Prod Nat (Prod Bool (Prod Bool Bool)))
      (Prod Nat (Prod Nat (Prod Bool (Prod Nat (Prod Bool (Prod Bool Bool))))))

/-- Case (ii) weight bound via Claim 18: `<= 16 * G2.decompSize + 32 * G1.decompSize * G2.decompSize`. -/
private theorem caseii_bound {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2)
    (L : List TrimApplyKey) (hnd : L.Nodup)
    (hval : forall k, Membership.mem L k ->
      ValidConvKey v G1 G2 k /\ k.a1.isConst = false /\ k.a2.isConst = false /\ 0 < k.e1 /\ k.e2 = 0) :
    (L.map (keyWeight G1 G2)).sum <= 16 * G2.decompSize + 32 * G1.decompSize * G2.decompSize := by
  let mkRoot (idx2 : Nat) : List CaseIITarget :=
    [false, true].flatMap (fun pol1 => [false, true].flatMap (fun f2 =>
      [false, true].map (fun isOp => Sum.inl (idx2, (pol1, (f2, isOp))))))
  let mkEdge (p pos : Nat) (isP : Bool) (idx2 : Nat) : List CaseIITarget :=
    [false, true].flatMap (fun pol1 => [false, true].flatMap (fun f2 =>
      [false, true].map (fun isOp => Sum.inr (p, (pos, (isP, (idx2, (pol1, (f2, isOp)))))))))
  let Troot : List CaseIITarget := (List.range G2.nodes.length).flatMap mkRoot
  let Tedge : List CaseIITarget := (List.range G1.nodes.length).flatMap (fun p =>
    (List.range (decompLen G1.nodes p)).flatMap (fun pos =>
      [false, true].flatMap (fun isP => (List.range G2.nodes.length).flatMap (mkEdge p pos isP))))
  let wt : CaseIITarget -> Nat
    | Sum.inl t => 2 * decompLen G2.nodes t.1
    | Sum.inr t => 2 * decompLen G2.nodes t.2.2.2.1
  have hTrootSum : (Troot.map wt).sum = 16 * G2.decompSize := by
    dsimp only [Troot]; rw [list_sum_flatMap]
    have hEq : (List.range G2.nodes.length).map (fun idx2 => ((mkRoot idx2).map wt).sum) =
        (List.range G2.nodes.length).map (fun idx2 => 16 * decompLen G2.nodes idx2) :=
      List.map_congr_left (fun idx2 _ => by simp [mkRoot, List.flatMap_cons, wt]; omega)
    rw [hEq]
    have hM := list_sum_mul_left 16 ((List.range G2.nodes.length).map (decompLen G2.nodes))
    rw [List.map_map] at hM
    change ((List.range G2.nodes.length).map (Function.comp (fun x => 16 * x) (decompLen G2.nodes))).sum = _
    rw [hM, sum_decompLen_range]; rfl
  have hTedgeSum : (Tedge.map wt).sum = 32 * G1.decompSize * G2.decompSize := by
    dsimp only [Tedge]; rw [list_sum_flatMap]
    have hOne : forall p pos isP,
        (((List.range G2.nodes.length).flatMap (mkEdge p pos isP)).map wt).sum = 16 * G2.decompSize := by
      intro p pos isP; rw [list_sum_flatMap]
      have hEq2 : (List.range G2.nodes.length).map (fun idx2 => ((mkEdge p pos isP idx2).map wt).sum) =
          (List.range G2.nodes.length).map (fun idx2 => 16 * decompLen G2.nodes idx2) :=
        List.map_congr_left (fun idx2 _ => by simp [mkEdge, List.flatMap_cons, wt]; omega)
      rw [hEq2]
      have hM := list_sum_mul_left 16 ((List.range G2.nodes.length).map (decompLen G2.nodes))
      rw [List.map_map] at hM
      change ((List.range G2.nodes.length).map (Function.comp (fun x => 16 * x) (decompLen G2.nodes))).sum = _
      rw [hM, sum_decompLen_range]; rfl
    have hEq1 : (List.range G1.nodes.length).map (fun p =>
          (((List.range (decompLen G1.nodes p)).flatMap (fun pos =>
            [false, true].flatMap (fun isP => (List.range G2.nodes.length).flatMap (mkEdge p pos isP)))).map wt).sum) =
        (List.range G1.nodes.length).map (fun p => decompLen G1.nodes p * (32 * G2.decompSize)) := by
      apply List.map_congr_left; intro p _; rw [list_sum_flatMap]
      have hEqPos : (List.range (decompLen G1.nodes p)).map (fun pos =>
            (([false, true].flatMap (fun isP =>
              (List.range G2.nodes.length).flatMap (mkEdge p pos isP))).map wt).sum) =
          (List.range (decompLen G1.nodes p)).map (fun _ => 32 * G2.decompSize) := by
        apply List.map_congr_left; intro pos _; rw [list_sum_flatMap]; simp [hOne]; omega
      rw [hEqPos, list_sum_const, List.length_range]
    rw [hEq1]
    have hM := list_sum_mul_right (32 * G2.decompSize) ((List.range G1.nodes.length).map (decompLen G1.nodes))
    rw [List.map_map] at hM
    change ((List.range G1.nodes.length).map (Function.comp (fun x => x * (32 * G2.decompSize))
      (decompLen G1.nodes))).sum = _
    rw [hM, sum_decompLen_range]
    change G1.decompSize * (32 * G2.decompSize) = _
    rw [Nat.mul_comm 32 G1.decompSize, Nat.mul_assoc]
  have hTsum : ((Troot ++ Tedge).map wt).sum = 16 * G2.decompSize + 32 * G1.decompSize * G2.decompSize := by
    rw [List.map_append, List.sum_append, hTrootSum, hTedgeSum]
  rw [<- hTsum]
  let Rii (k : TrimApplyKey) : CaseIITarget -> Prop
    | Sum.inl (idx2, (pol1, (f2, isOp))) =>
      k.a2 = .decomp idx2 /\ atomPolBit k.a1 k.f1 = pol1 /\ k.f2 = f2 /\ k.isOp = isOp /\
      exists (k2 : Nat) (w1 l r : Vtree n),
        ApplyAtomRespects v G1.nodes k.a1 k.f1 G1.offset /\
        ApplyAtomRespects v G2.nodes (.decomp idx2) f2 k2 /\
        vtreeNodeAtId v G1.offset = some w1 /\ vtreeNodeAtId v k2 = some (.node l r) /\
        w1.Subtree (.node l r) /\ k.ew = vtreeMinIsoId v k2 /\ k.e1 = G1.offset - k2 /\ k.e2 = 0 /\
        ReachableAt G2 idx2 k2 /\
        ((exists els, G1.nodes[G1.root]? = some (VSSDDNode.decomp els) /\ k.a1 = .decomp G1.root) \/
         (exists pos, G1.nodes[G1.root]? = some (.lit pos) /\ exists pos', k.a1 = .lit pos'))
    | Sum.inr (p, (pos, (isP, (idx2, (pol1, (f2, isOp)))))) =>
      k.a2 = .decomp idx2 /\ atomPolBit k.a1 k.f1 = pol1 /\ k.f2 = f2 /\ k.isOp = isOp /\
      exists (elems : List VSSDDElem) (hpos : pos < elems.length) (kp k2 : Nat) (wp w1 l r : Vtree n),
        G1.nodes[p]? = some (VSSDDNode.decomp elems) /\
        let e := elems[pos]'hpos
        let c := if isP then e.prime else e.sub
        let d := if isP then e.primeDelta else e.subDelta
        ReachableAt G1 p kp /\ vtreeNodeAtId v kp = some wp /\
        ApplyAtomRespects v G1.nodes k.a1 k.f1 (kp + d) /\
        ApplyAtomRespects v G2.nodes (.decomp idx2) f2 k2 /\
        vtreeNodeAtId v (kp + d) = some w1 /\ vtreeNodeAtId v k2 = some (.node l r) /\
        w1.Subtree (.node l r) /\ (Vtree.node l r).Subtree wp /\
        k.ew = vtreeMinIsoId v k2 /\ k.e1 = (kp + d) - k2 /\ k.e2 = 0 /\ ReachableAt G2 idx2 k2 /\
        ((exists elsC, G1.nodes[c]? = some (VSSDDNode.decomp elsC) /\ k.a1 = .decomp c) \/
         (exists posC, G1.nodes[c]? = some (.lit posC) /\ exists pos', k.a1 = .lit pos'))
  apply list_sum_le_of_rel L (Troot ++ Tedge) (keyWeight G1 G2) wt Rii hnd
  . intro k hk
    have hv0 := hval k hk
    cases hv0.1 with | intro k1 h1 => cases h1 with | intro k2 h2 =>
    cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
    have hsub := sub_of_valid_key hv h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1
    have hsub1 : kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r) :=
      hsub.1.elim (fun h => by rw [h] at hv0; cases hv0.2.1) id
    have hsub2 : kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r) :=
      hsub.2.elim (fun h => by rw [h] at hv0; cases hv0.2.2.1) id
    have he1Eq : k.e1 = k1 - kw := by rw [h5.2.2.2.2.2.1]; simp [hv0.2.1]
    have he2z : k2 - kw = 0 := by have := h5.2.2.2.2.2.2.1; simp [hv0.2.2.1, hv0.2.2.2.2] at this; omega
    have hdec2 := decomp_of_rel_zero h5.2.1 h5.2.2.2.1 hv0.2.2.1 hsub2.1 he2z
    have hk2w : k2 = kw := hdec2.1; subst hk2w
    cases hdec2.2 with | intro idx2 h6 => cases h6 with | intro els2 h7 =>
    have hrc2 : ReachableAt G2 idx2 k2 := argOriginValid_reach_decomp (by rw [<- h7.1]; exact h5.2.2.2.2.2.2.2.2)
    have hkwVal : keyWeight G1 G2 k = 2 * decompLen G2.nodes idx2 := by
      have he1f : (k.e1 == 0) = false := by simp; have := hv0.2.2.2.1; omega
      unfold keyWeight
      rw [hv0.2.1, hv0.2.2.1, he1f, hv0.2.2.2.2, h7.1]
      simp [atomDeg]
    have hw1Sub : exists w1, vtreeNodeAtId v k1 = some w1 /\ w1.Subtree (.node l r) := by
      cases (vtreeSubtreeAtOffset_isSome_iff (.node l r) (k1 - k2)).2 (by omega) with | intro w1 hw1 =>
      have hadd := vtreeNodeAtId_add h5.2.2.2.1 (by omega : k1 - k2 < vtreeNodeCount (.node l r))
      have hs : k2 + (k1 - k2) = k1 := by omega
      rw [hs] at hadd
      exact Exists.intro w1 (And.intro (by rw [hadd]; exact hw1) (vtreeSubtreeAtOffset_subtree hw1))
    cases hw1Sub with | intro w1 hw1 =>
    rcases h5.2.2.2.2.2.2.2.1 with hc1 | hrt1 | hed1
    . rw [hc1] at hv0; cases hv0.2.1
    . refine Exists.intro (Sum.inl (idx2, (atomPolBit k.a1 k.f1, (k.f2, k.isOp))))
        (And.intro (List.mem_append_left _ ?_) (And.intro ?_ (by simp [wt, hkwVal])))
      . apply List.mem_flatMap.2
        refine Exists.intro idx2 (And.intro (List.mem_range.2 (decomp_lt_of_getElem h7.2)) ?_)
        cases atomPolBit k.a1 k.f1 <;> cases k.f2 <;> cases k.isOp <;> simp [mkRoot]
      . refine And.intro h7.1 (And.intro rfl (And.intro rfl (And.intro rfl
          (Exists.intro k2 (Exists.intro w1 (Exists.intro l (Exists.intro r
            (And.intro (by rw [<- hrt1.1]; exact h5.1) (And.intro (by rw [<- h7.1]; exact h5.2.1)
            (And.intro (by rw [<- hrt1.1]; exact hw1.1) (And.intro h5.2.2.2.1 (And.intro hw1.2
            (And.intro h5.2.2.2.2.1 (And.intro (by rw [<- hrt1.1]; exact he1Eq)
            (And.intro hv0.2.2.2.2 (And.intro hrc2 hrt1.2.2))))))))))))))))
    . cases hed1 with | intro p he1 => cases he1 with | intro pos he2 => cases he2 with | intro isP he3 =>
      cases he3 with | intro els1 he4 => cases he4 with | intro kp he5 => cases he5 with | intro wp he6 =>
      cases he6 with | intro w1' he7 => cases he7.2.2.2 with | intro hpos he8 =>
      have hw1Eq : w1' = w1 := Option.some.inj (he8.2.2.1.symm.trans hw1.1)
      subst hw1Eq
      refine Exists.intro (Sum.inr (p, (pos, (isP, (idx2, (atomPolBit k.a1 k.f1, (k.f2, k.isOp)))))))
        (And.intro (List.mem_append_right _ ?_) (And.intro ?_ (by simp [wt, hkwVal])))
      . apply List.mem_flatMap.2
        refine Exists.intro p (And.intro (List.mem_range.2 (decomp_lt_of_getElem he7.2.2.1)) ?_)
        apply List.mem_flatMap.2
        refine Exists.intro pos (And.intro (List.mem_range.2 (by simp [decompLen, he7.2.2.1]; exact hpos)) ?_)
        apply List.mem_flatMap.2
        refine Exists.intro isP (And.intro (by cases isP <;> simp) ?_)
        apply List.mem_flatMap.2
        refine Exists.intro idx2 (And.intro (List.mem_range.2 (decomp_lt_of_getElem h7.2)) ?_)
        cases atomPolBit k.a1 k.f1 <;> cases k.f2 <;> cases k.isOp <;> simp [mkEdge]
      . refine And.intro h7.1 (And.intro rfl (And.intro rfl (And.intro rfl
          (Exists.intro els1 (Exists.intro hpos (Exists.intro kp (Exists.intro k2
            (Exists.intro wp (Exists.intro w1' (Exists.intro l (Exists.intro r
              (And.intro he7.2.2.1 (And.intro he7.1 (And.intro he7.2.1
                (And.intro (by rw [<- he8.1]; exact h5.1) (And.intro (by rw [<- h7.1]; exact h5.2.1)
                (And.intro (by rw [<- he8.1]; exact hw1.1) (And.intro h5.2.2.2.1 (And.intro hw1.2
                (And.intro (he8.2.2.2.2.2 (.node l r) hv0.2.2.1 h5.2.2.2.1)
                (And.intro h5.2.2.2.2.1 (And.intro (by rw [<- he8.1]; exact he1Eq)
                (And.intro hv0.2.2.2.2 (And.intro hrc2 he8.2.2.2.2.1))))))))))))))))))))))))
  . intro k k' t _ _ hr hr'
    cases t with
    | inl t0 =>
      cases t0 with | mk idx2 t1 => cases t1 with | mk pol1 t2 => cases t2 with | mk f2 isOp =>
      cases hr.2.2.2.2 with | intro k2 h1 => cases h1 with | intro w1 h2 =>
      cases h2 with | intro l h3 => cases h3 with | intro r h4 =>
      cases hr'.2.2.2.2 with | intro k2' h1' => cases h1' with | intro w1' h2' =>
      cases h2' with | intro l' h3' => cases h3' with | intro r' h4' =>
      have hw1Eq : w1 = w1' := Option.some.inj (h4.2.2.1.symm.trans h4'.2.2.1)
      subst hw1Eq
      have ha1f1 := atom_eq_of_same_origin h4.1 h4'.1 h4.2.2.2.2.2.2.2.2.2 h4'.2.2.2.2.2.2.2.2.2
        (hr.2.1.trans hr'.2.1.symm)
      cases h4.2.1.1 with | intro els2 hels2 =>
      have hiso := ew_of_decomp_reach hIV2 hels2 h4.2.2.2.2.2.2.2.2.1 h4'.2.2.2.2.2.2.2.2.1
        h4.2.2.2.1 h4'.2.2.2.1
      have hk2Eq := (ancestor_unique_of_nodeCount hv h4.2.2.2.1 h4'.2.2.2.1 h4.2.2.2.2.1 h4'.2.2.2.2.1
        (vtreeIsIso_nodeCount hiso.1)).1
      have he1Eq : k.e1 = k'.e1 := by rw [h4.2.2.2.2.2.2.1, h4'.2.2.2.2.2.2.1, hk2Eq]
      have hewEq : k.ew = k'.ew := by rw [h4.2.2.2.2.2.1, h4'.2.2.2.2.2.1, hiso.2]
      have ha2 : k.a2 = k'.a2 := hr.1.trans hr'.1.symm
      have hf2 : k.f2 = k'.f2 := hr.2.2.1.trans hr'.2.2.1.symm
      have he2 : k.e2 = k'.e2 := h4.2.2.2.2.2.2.2.1.trans h4'.2.2.2.2.2.2.2.1.symm
      have hop : k.isOp = k'.isOp := hr.2.2.2.1.trans hr'.2.2.2.1.symm
      cases k; cases k'; dsimp only at ha1f1 ha2 hf2 he1Eq he2 hewEq hop
      rw [ha1f1.1, ha2, ha1f1.2, hf2, he1Eq, he2, hewEq, hop]
    | inr t0 =>
      cases t0 with | mk p t1 => cases t1 with | mk pos t2 => cases t2 with | mk isP t3 =>
      cases t3 with | mk idx2 t4 => cases t4 with | mk pol1 t5 => cases t5 with | mk f2 isOp =>
      cases hr.2.2.2.2 with | intro els1 h1 => cases h1 with | intro hpos h2 =>
      cases h2 with | intro kp h3 => cases h3 with | intro k2 h4 => cases h4 with | intro wp h5 =>
      cases h5 with | intro w1 h6 => cases h6 with | intro l h7 => cases h7 with | intro r h8 =>
      cases hr'.2.2.2.2 with | intro els1' h1' => cases h1' with | intro hpos' h2' =>
      cases h2' with | intro kp' h3' => cases h3' with | intro k2' h4' => cases h4' with | intro wp' h5' =>
      cases h5' with | intro w1' h6' => cases h6' with | intro l' h7' => cases h7' with | intro r' h8' =>
      have helsEq : els1 = els1' := by
        have := Option.some.inj (h8.1.symm.trans h8'.1); cases this; rfl
      subst helsEq
      have ha1f1 := atom_eq_of_same_origin h8.2.2.2.1 h8'.2.2.2.1
        h8.2.2.2.2.2.2.2.2.2.2.2.2.2 h8'.2.2.2.2.2.2.2.2.2.2.2.2.2 (hr.2.1.trans hr'.2.1.symm)
      cases h8.2.2.2.2.1.1 with | intro els2 hels2 =>
      have hisoP := (ew_of_decomp_reach hIV1 h8.1 h8.2.1 h8'.2.1 h8.2.2.1 h8'.2.2.1).1
      have hiso2 := ew_of_decomp_reach hIV2 hels2 h8.2.2.2.2.2.2.2.2.2.2.2.2.1 h8'.2.2.2.2.2.2.2.2.2.2.2.2.1
        h8.2.2.2.2.2.2.1 h8'.2.2.2.2.2.2.1
      have hc18 := claim18_ancestor_offset_uniqueness hv h8.2.2.1 h8'.2.2.1
        h8.2.2.2.2.2.2.1 h8'.2.2.2.2.2.2.1 h8.2.2.2.2.2.1 h8'.2.2.2.2.2.1
        h8.2.2.2.2.2.2.2.1 h8.2.2.2.2.2.2.2.2.1 h8'.2.2.2.2.2.2.2.1 h8'.2.2.2.2.2.2.2.2.1
        hisoP hiso2.1 (by omega)
      have he1Eq : k.e1 = k'.e1 := by rw [h8.2.2.2.2.2.2.2.2.2.2.1, h8'.2.2.2.2.2.2.2.2.2.2.1]; exact hc18.2.2.2.2.2
      have hewEq : k.ew = k'.ew := by rw [h8.2.2.2.2.2.2.2.2.2.1, h8'.2.2.2.2.2.2.2.2.2.1, hiso2.2]
      have ha2 : k.a2 = k'.a2 := hr.1.trans hr'.1.symm
      have hf2 : k.f2 = k'.f2 := hr.2.2.1.trans hr'.2.2.1.symm
      have he2 : k.e2 = k'.e2 := h8.2.2.2.2.2.2.2.2.2.2.2.1.trans h8'.2.2.2.2.2.2.2.2.2.2.2.1.symm
      have hop : k.isOp = k'.isOp := hr.2.2.2.1.trans hr'.2.2.2.1.symm
      cases k; cases k'; dsimp only at ha1f1 ha2 hf2 he1Eq he2 hewEq hop
      rw [ha1f1.1, ha2, ha1f1.2, hf2, he1Eq, he2, hewEq, hop]

/-- Claim 18 quadratic bound on `nonCase4Weight` across Cases (0a), (0b), (i), (ii), (iii). -/
private theorem nonCase4Weight_bound {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2)
    (tb : List (Prod TrimApplyKey Nat))
    (hnd : (tb.map Prod.fst).Nodup)
    (hval : forall k, Membership.mem (tb.map Prod.fst) k -> ValidConvKey v G1 G2 k) :
    nonCase4Weight G1 G2 tb <=
      72 * G1.decompSize * G2.decompSize + 24 * G1.decompSize + 24 * G2.decompSize := by
  let ks := tb.map Prod.fst
  let p0a (k : TrimApplyKey) : Bool := k.a1.isConst
  let p0b (k : TrimApplyKey) : Bool := !k.a1.isConst && k.a2.isConst
  let pi (k : TrimApplyKey) : Bool := !k.a1.isConst && !k.a2.isConst && (k.e1 == 0) && (k.e2 == 0)
  let pii (k : TrimApplyKey) : Bool := !k.a1.isConst && !k.a2.isConst && decide (0 < k.e1) && (k.e2 == 0)
  let piii (k : TrimApplyKey) : Bool := !k.a1.isConst && !k.a2.isConst && (k.e1 == 0) && decide (0 < k.e2)
  have hSplit : nonCase4Weight G1 G2 tb <=
      ((ks.filter p0a).map (keyWeight G1 G2)).sum +
      ((ks.filter p0b).map (keyWeight G1 G2)).sum +
      ((ks.filter pi).map (keyWeight G1 G2)).sum +
      ((ks.filter pii).map (keyWeight G1 G2)).sum +
      ((ks.filter piii).map (keyWeight G1 G2)).sum := by
    suffices hL : forall l : List TrimApplyKey,
        (l.map (fun k => if isCase4Key k then 0 else keyWeight G1 G2 k)).sum <=
          ((l.filter p0a).map (keyWeight G1 G2)).sum +
          ((l.filter p0b).map (keyWeight G1 G2)).sum +
          ((l.filter pi).map (keyWeight G1 G2)).sum +
          ((l.filter pii).map (keyWeight G1 G2)).sum +
          ((l.filter piii).map (keyWeight G1 G2)).sum by
      have hmap : tb.map (fun p => if isCase4Key p.1 then 0 else keyWeight G1 G2 p.1) =
          ks.map (fun k => if isCase4Key k then 0 else keyWeight G1 G2 k) := by
        simp only [ks, List.map_map]; rfl
      unfold nonCase4Weight; rw [hmap]; exact hL ks
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hle0 : forall (b : Bool) (r : List TrimApplyKey),
          (r.map (keyWeight G1 G2)).sum <= ((if b = true then k :: r else r).map (keyWeight G1 G2)).sum := by
        intro b r; cases b <;> simp
      have h1 := hle0 (p0a k) (rest.filter p0a); have h2 := hle0 (p0b k) (rest.filter p0b)
      have h3 := hle0 (pi k) (rest.filter pi); have h4 := hle0 (pii k) (rest.filter pii)
      have h5 := hle0 (piii k) (rest.filter piii)
      by_cases hc4 : isCase4Key k = true
      . simp only [hc4, ite_true]; omega
      . have hc4F : isCase4Key k = false := Bool.eq_false_iff.2 hc4
        simp only [hc4F, Bool.false_eq_true, ite_false]
        by_cases ha1 : k.a1.isConst = true
        . have hp : p0a k = true := ha1
          simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
        . have ha1F : k.a1.isConst = false := Bool.eq_false_iff.2 ha1
          by_cases ha2 : k.a2.isConst = true
          . have hp : p0b k = true := by simp [p0b, ha1F, ha2]
            simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
          . have ha2F : k.a2.isConst = false := Bool.eq_false_iff.2 ha2
            by_cases he1 : k.e1 = 0
            . by_cases he2 : k.e2 = 0
              . have hp : pi k = true := by simp [pi, ha1F, ha2F, he1, he2]
                simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
              . have hp : piii k = true := by simp [piii, ha1F, ha2F, he1]; omega
                simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
            . have he2 : k.e2 = 0 := by
                by_contra hne2
                have : isCase4Key k = true := by
                  simp only [isCase4Key, ha1F, ha2F, Bool.not_false, Bool.true_and,
                    Bool.and_eq_true, decide_eq_true_eq]
                  exact And.intro (by omega) (by omega)
                rw [this] at hc4F; cases hc4F
              have hp : pii k = true := by simp [pii, ha1F, ha2F, he2]; omega
              simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
  have hB0a : ((ks.filter p0a).map (keyWeight G1 G2)).sum <= 8 * G2.decompSize :=
    case0a_bound hIV2 (ks.filter p0a) (hnd.filter p0a) (fun k hk =>
      let hm := List.mem_filter.1 hk; And.intro (hval k hm.1) hm.2)
  have hB0b : ((ks.filter p0b).map (keyWeight G1 G2)).sum <= 8 * G1.decompSize := by
    have hEq : (ks.filter p0b).map (keyWeight G1 G2) =
        ((ks.filter p0b).map swapTrimKey).map (keyWeight G2 G1) := by
      rw [List.map_map]; apply List.map_congr_left
      intro k hk; have hp := (List.mem_filter.1 hk).2
      simp only [p0b, Bool.and_eq_true, Bool.not_eq_true'] at hp
      simp [Function.comp_apply, keyWeight, swapTrimKey, hp.1, hp.2]
    rw [hEq]
    apply case0a_bound hIV1 ((ks.filter p0b).map swapTrimKey) ((hnd.filter p0b).map swapTrimKey_injective)
    intro k hk; cases List.mem_map.1 hk with | intro k0 hk0 =>
    have hm := List.mem_filter.1 hk0.1
    have hp := hm.2; simp only [p0b, Bool.and_eq_true, Bool.not_eq_true'] at hp
    rw [<- hk0.2]; exact And.intro (validConvKey_swap (hval k0 hm.1)) hp.2
  have hBi : ((ks.filter pi).map (keyWeight G1 G2)).sum <= 8 * G1.decompSize * G2.decompSize := by
    let Ti := (List.range G1.nodes.length).flatMap (fun idx1 =>
      (List.range G2.nodes.length).flatMap (fun idx2 =>
        [false, true].flatMap (fun f1 => [false, true].flatMap (fun f2 =>
          [false, true].map (fun isOp => (idx1, (idx2, (f1, (f2, isOp)))))))))
    have hTi : (Ti.map (fun t => decompLen G1.nodes t.1 * decompLen G2.nodes t.2.1)).sum =
        8 * G1.decompSize * G2.decompSize := by
      dsimp only [Ti]; rw [list_sum_flatMap]
      have hEq1 : (List.range G1.nodes.length).map (fun idx1 =>
            (((List.range G2.nodes.length).flatMap (fun idx2 =>
              [false, true].flatMap (fun f1 => [false, true].flatMap (fun f2 =>
                [false, true].map (fun isOp => (idx1, (idx2, (f1, (f2, isOp))))))))).map
                  (fun t => decompLen G1.nodes t.1 * decompLen G2.nodes t.2.1)).sum) =
          (List.range G1.nodes.length).map (fun idx1 => (8 * decompLen G1.nodes idx1) * G2.decompSize) := by
        apply List.map_congr_left; intro idx1 _; rw [list_sum_flatMap]
        have hIn2 : (List.range G2.nodes.length).map (fun idx2 =>
              (([false, true].flatMap (fun f1 => [false, true].flatMap (fun f2 =>
                [false, true].map (fun isOp => (idx1, (idx2, (f1, (f2, isOp)))))))).map
                  (fun t => decompLen G1.nodes t.1 * decompLen G2.nodes t.2.1)).sum) =
            (List.range G2.nodes.length).map (fun idx2 => (8 * decompLen G1.nodes idx1) * decompLen G2.nodes idx2) :=
          List.map_congr_left (fun idx2 _ => by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
              List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
            rw [Nat.mul_assoc]; omega)
        rw [hIn2]
        have hM := list_sum_mul_left (8 * decompLen G1.nodes idx1)
          ((List.range G2.nodes.length).map (decompLen G2.nodes))
        rw [List.map_map] at hM
        change ((List.range G2.nodes.length).map (Function.comp (fun x => (8 * decompLen G1.nodes idx1) * x)
          (decompLen G2.nodes))).sum = _
        rw [hM, sum_decompLen_range]; rfl
      rw [hEq1]
      have hM1 := list_sum_mul_right G2.decompSize
        ((List.range G1.nodes.length).map (fun idx1 => 8 * decompLen G1.nodes idx1))
      rw [List.map_map] at hM1
      change ((List.range G1.nodes.length).map (Function.comp (fun x => x * G2.decompSize)
        (fun idx1 => 8 * decompLen G1.nodes idx1))).sum = _
      rw [hM1]
      have hM2 := list_sum_mul_left 8 ((List.range G1.nodes.length).map (decompLen G1.nodes))
      rw [List.map_map] at hM2
      change ((List.range G1.nodes.length).map (Function.comp (fun x => 8 * x)
        (decompLen G1.nodes))).sum * G2.decompSize = _
      rw [hM2, sum_decompLen_range]; rfl
    rw [<- hTi]
    apply list_sum_le_of_rel (ks.filter pi) Ti (keyWeight G1 G2)
      (fun t => decompLen G1.nodes t.1 * decompLen G2.nodes t.2.1)
      (fun k t => k.a1 = .decomp t.1 /\ k.a2 = .decomp t.2.1 /\ k.f1 = t.2.2.1 /\
        k.f2 = t.2.2.2.1 /\ k.isOp = t.2.2.2.2) (hnd.filter pi)
    . intro k hk
      have hmem := List.mem_filter.1 hk
      have hp := hmem.2; simp only [pi, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
      cases hval k hmem.1 with | intro k1 h1 => cases h1 with | intro k2 h2 =>
      cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
      have hsub := sub_of_valid_key hv h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1
      have hsub1 : kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r) :=
        hsub.1.elim (fun h => by rw [h] at hp; cases hp.1.1.1) id
      have hsub2 : kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r) :=
        hsub.2.elim (fun h => by rw [h] at hp; cases hp.1.1.2) id
      have he1z : k1 - kw = 0 := by have := h5.2.2.2.2.2.1; simp [hp.1.1.1, hp.1.2] at this; omega
      have he2z : k2 - kw = 0 := by have := h5.2.2.2.2.2.2.1; simp [hp.1.1.2, hp.2] at this; omega
      have hdec1 := decomp_of_rel_zero h5.1 h5.2.2.2.1 hp.1.1.1 hsub1.1 he1z
      have hdec2 := decomp_of_rel_zero h5.2.1 h5.2.2.2.1 hp.1.1.2 hsub2.1 he2z
      cases hdec1.2 with | intro idx1 h6 => cases h6 with | intro els1 h7 =>
      cases hdec2.2 with | intro idx2 h8 => cases h8 with | intro els2 h9 =>
      refine Exists.intro (idx1, (idx2, (k.f1, (k.f2, k.isOp)))) (And.intro ?_ (And.intro
        (And.intro h7.1 (And.intro h9.1 (And.intro rfl (And.intro rfl rfl)))) ?_))
      . apply List.mem_flatMap.2
        refine Exists.intro idx1 (And.intro (List.mem_range.2 (decomp_lt_of_getElem h7.2)) ?_)
        apply List.mem_flatMap.2
        refine Exists.intro idx2 (And.intro (List.mem_range.2 (decomp_lt_of_getElem h9.2)) ?_)
        cases k.f1 <;> cases k.f2 <;> cases k.isOp <;> simp
      . simp [keyWeight, hp.1.2, hp.2, h7.1, h9.1, ApplyAtom.isConst, atomDeg]
    . intro k k' t hk hk' hr hr'
      have hm := List.mem_filter.1 hk; have hm' := List.mem_filter.1 hk'
      have hp := hm.2; have hp' := hm'.2
      simp only [pi, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp hp'
      cases hval k hm.1 with | intro k1 h1 => cases h1 with | intro k2 h2 =>
      cases h2 with | intro kw h3 => cases h3 with | intro l h4 => cases h4 with | intro r h5 =>
      cases hval k' hm'.1 with | intro k1' h1' => cases h1' with | intro k2' h2' =>
      cases h2' with | intro kw' h3' => cases h3' with | intro l' h4' => cases h4' with | intro r' h5' =>
      have hsub := sub_of_valid_key hv h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1
      have hsub' := sub_of_valid_key hv h5'.1 h5'.2.1 h5'.2.2.1 h5'.2.2.2.1
      have hsub1 : kw <= k1 := hsub.1.elim (fun h => by rw [hr.1] at h; cases h) (fun h => h.1)
      have hsub1' : kw' <= k1' := hsub'.1.elim (fun h => by rw [hr'.1] at h; cases h) (fun h => h.1)
      have hk1w : k1 = kw := by have := h5.2.2.2.2.2.1; simp [hp.1.1.1, hp.1.2] at this; omega
      have hk1'w : k1' = kw' := by have := h5'.2.2.2.2.2.1; simp [hp'.1.1.1, hp'.1.2] at this; omega
      have hr1 := h5.1; rw [hr.1] at hr1
      cases hr1.1 with | intro els1 hels1 =>
      have hrc := argOriginValid_reach_decomp (by rw [<- hr.1]; exact h5.2.2.2.2.2.2.2.1)
      have hrc' := argOriginValid_reach_decomp (by rw [<- hr'.1]; exact h5'.2.2.2.2.2.2.2.1)
      have hewEq : k.ew = k'.ew := by
        rw [h5.2.2.2.2.1, h5'.2.2.2.2.1, <- hk1w, <- hk1'w]
        exact (ew_of_decomp_reach hIV1 hels1 hrc hrc' (by rw [hk1w]; exact h5.2.2.2.1)
          (by rw [hk1'w]; exact h5'.2.2.2.1)).2
      cases k; cases k'; dsimp only at *
      rw [hr.1, hr'.1, hr.2.1, hr'.2.1, hr.2.2.1, hr'.2.2.1, hr.2.2.2.1, hr'.2.2.2.1,
        hp.1.2, hp'.1.2, hp.2, hp'.2, hewEq, hr.2.2.2.2, hr'.2.2.2.2]
  have hBii : ((ks.filter pii).map (keyWeight G1 G2)).sum <=
      16 * G2.decompSize + 32 * G1.decompSize * G2.decompSize :=
    caseii_bound hv hIV1 hIV2 (ks.filter pii) (hnd.filter pii) (fun k hk => by
      have hm := List.mem_filter.1 hk
      have hp := hm.2; simp only [pii, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hp
      exact And.intro (hval k hm.1) (And.intro hp.1.1.1 (And.intro hp.1.1.2 (And.intro hp.1.2 hp.2))))
  have hBiii : ((ks.filter piii).map (keyWeight G1 G2)).sum <=
      16 * G1.decompSize + 32 * G1.decompSize * G2.decompSize := by
    have hEq : (ks.filter piii).map (keyWeight G1 G2) =
        ((ks.filter piii).map swapTrimKey).map (keyWeight G2 G1) := by
      rw [List.map_map]; apply List.map_congr_left
      intro k hk; have hp := (List.mem_filter.1 hk).2
      simp only [piii, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hp
      have he2f : (k.e2 == 0) = false := by simp; omega
      simp [Function.comp_apply, keyWeight, swapTrimKey, hp.1.1.1, hp.1.1.2, hp.1.2, he2f]
    rw [hEq]
    have hB := caseii_bound hv hIV2 hIV1 ((ks.filter piii).map swapTrimKey)
      ((hnd.filter piii).map swapTrimKey_injective) (fun k hk => by
        cases List.mem_map.1 hk with | intro k0 hk0 =>
        have hm := List.mem_filter.1 hk0.1
        have hp := hm.2; simp only [piii, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hp
        rw [<- hk0.2]
        exact And.intro (validConvKey_swap (hval k0 hm.1))
          (And.intro hp.1.1.2 (And.intro hp.1.1.1 (And.intro hp.2 hp.1.2))))
    have hcomm : 32 * G2.decompSize * G1.decompSize = 32 * G1.decompSize * G2.decompSize := by
      rw [Nat.mul_assoc, Nat.mul_comm G2.decompSize G1.decompSize, <- Nat.mul_assoc]
    omega
  rw [Nat.mul_assoc] at hBi hBii hBiii
  rw [Nat.mul_assoc]
  omega

/-- **Proposition 14 (Trimmed `Apply`, Algorithm 4 & 5, Repaired):**
given any two VS-SDDs `G1`, `G2` respecting valid vtree `v` and obeying `IdenticalVtreeRule v`,
`vssddApplyTrimmed v op G1 G2` respects `v`, obeys `IdenticalVtreeRule v`, computes
`op (evalVSSDD v G1 x) (evalVSSDD v G2 x)`, and has quadratic size
`decompSize <= 360 * (G1.decompSize + 1) * (G2.decompSize + 1)` and
`nodeCount <= 220 * (G1.decompSize + 1) * (G2.decompSize + 1)`. -/
theorem proposition14_trimmed_apply {n : Nat} {v : Vtree n}
    (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD}
    (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hIV1 : IdenticalVtreeRule v G1) (hIV2 : IdenticalVtreeRule v G2) :
    let R := vssddApplyTrimmed v op G1 G2
    IsVSSDDRespecting v R /\
    IdenticalVtreeRule v R /\
    R.decompSize <= 360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
    R.nodeCount <= 220 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
    (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x)) := by
  have hsnd := vssddApplyTrimmed_sound op h1 h2
  dsimp only at hsnd
  let r1 := normApplyAtom G1.nodes G1.root false G1.offset
  let r2 := normApplyAtom G2.nodes G2.root false G2.offset
  have hr1 := normApplyAtom_spec false h1.2.2
  have hr2 := normApplyAtom_spec false h2.2.2
  have hlcaLt := vtreeLcaSize_lt_succ v r1.2.2 r2.2.2
  have hbg := applyTrimmedGo_budget h1.1 h1 h2 op (vtreeNodeCount v + 1)
    r1.1 r2.1 r1.2.1 r2.2.1 r1.2.2 r2.2.2 true TrimApplyState.init
    hr1.1 hr2.1 (argOriginValid_root h1 r2.1 r2.2.2) (argOriginValid_root h2 r1.1 r1.2.2)
    hlcaLt List.nodup_nil (fun _ h => by cases h)
  dsimp only at hbg
  let res := applyTrimmedGo v G1 G2 op (vtreeNodeCount v + 1)
    r1.1 r2.1 r1.2.1 r2.2.1 r1.2.2 r2.2.2 true TrimApplyState.init
  cases hbg.1 with | intro nk hnk =>
  have hconvEq : res.1.convTable = nk := by
    have h : res.1.convTable = nk ++ [] := hnk.1
    rw [List.append_nil] at h; exact h
  have hndNk : (nk.map Prod.fst).Nodup := by rw [<- hconvEq]; exact hbg.2
  have hvalidAll : forall k, Membership.mem (nk.map Prod.fst) k -> ValidConvKey v G1 G2 k := by
    intro k hk; cases List.mem_map.1 hk with | intro p hp => rw [<- hp.2]; exact (hnk.2.1 p hp.1).1
  have hNC4 := nonCase4Weight_bound h1.1 hIV1 hIV2 nk hndNk hvalidAll
  rw [Nat.mul_assoc] at hNC4
  have hDegPos : forall {G : VSSDD} {a : ApplyAtom} {f : Bool} {k : Nat},
      ApplyAtomRespects v G.nodes a f k -> 1 <= atomDeg G.nodes a := by
    intro G a f k hra
    cases a with
    | const _ | lit _ => simp [atomDeg]
    | decomp idx =>
      cases hra.1 with | intro els hels =>
      have hrv := hra.2; rw [VSSDDRespectsAt, hels] at hrv
      cases hrv with | intro _ hl => cases hl with | intro _ hr =>
      cases hr.2.2.2.2 (fun _ => false) with | intro e he =>
      have hlen : 1 <= els.length := by cases els with | nil => cases he.1 | cons _ _ => simp
      simp [atomDeg, decompLen, hels, hlen]
  have hKeyPos : forall p, Membership.mem nk p -> isCase4Key p.1 = false -> 1 <= keyWeight G1 G2 p.1 := by
    intro p hp _
    cases (hnk.2.1 p hp).1 with | intro k1 h1' => cases h1' with | intro k2 h2' =>
    cases h2' with | intro kw h3' => cases h3' with | intro l h4' => cases h4' with | intro r h5' =>
    have h1p := hDegPos h5'.1; have h2p := hDegPos h5'.2.1
    have hmul : 1 <= atomDeg G1.nodes p.1.a1 * atomDeg G2.nodes p.1.a2 := Nat.mul_pos h1p h2p
    unfold keyWeight
    cases p.1.a1.isConst <;> cases p.1.a2.isConst <;> cases (p.1.e1 == 0) <;> cases (p.1.e2 == 0) <;>
      simp <;> omega
  have hC4 : case4Count nk <= 1 + 2 * nonCase4Weight G1 G2 nk := by
    have h := hnk.2.2.2.2
    have h1 : (if (!r1.1.isConst && !r2.1.isConst) = true then 1 else 0) <= 1 := by
      cases (!r1.1.isConst && !r2.1.isConst) <;> decide
    omega
  have hTot : totalKeyWeight G1 G2 nk <= 2 + 5 * nonCase4Weight G1 G2 nk := by
    rw [totalKeyWeight_eq]; omega
  have hLen : nk.length <= 1 + 3 * nonCase4Weight G1 G2 nk := by
    have := convTable_length_le G1 G2 nk hKeyPos; omega
  have hInitD : nodesDecompSize TrimApplyState.init.nodes = 0 := rfl
  have hInitN : TrimApplyState.init.nodes.length = 4 := rfl
  have hQuadExp : forall (c a b : Nat), c * (a + 1) * (b + 1) = c * (a * b) + c * a + c * b + c := by
    intro c a b
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    omega
  have hDecompB : (vssddApplyTrimmed v op G1 G2).decompSize <=
      360 * (G1.decompSize + 1) * (G2.decompSize + 1) := by
    have hd : (vssddApplyTrimmed v op G1 G2).decompSize = nodesDecompSize res.1.nodes := rfl
    have hle : nodesDecompSize res.1.nodes <= nodesDecompSize TrimApplyState.init.nodes + totalKeyWeight G1 G2 nk :=
      hnk.2.2.1
    rw [hInitD] at hle; rw [hd, hQuadExp]; omega
  have hNodeB : (vssddApplyTrimmed v op G1 G2).nodeCount <=
      220 * (G1.decompSize + 1) * (G2.decompSize + 1) := by
    have hn : (vssddApplyTrimmed v op G1 G2).nodeCount = res.1.nodes.length := rfl
    have hle : res.1.nodes.length <= TrimApplyState.init.nodes.length + nk.length := hnk.2.2.2.1
    rw [hInitN] at hle; rw [hn, hQuadExp]; omega
  exact And.intro hsnd.1 (And.intro hsnd.2.1 (And.intro hDecompB (And.intro hNodeB hsnd.2.2)))

end TrimmedApplyMemoized

end PNP.NakamuraDN20VSSDDTrimApplyTheorem
