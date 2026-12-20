/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BaeldeLS18TenseOrdinalSyntaxCore

/-!
# HK_t L_l.3 Hypersequent Rules, Ordinal Soundness, and Appendix A Hilbert Axioms

Rules, ordinal soundness (`Prop. 3.10`), bounded ordinal soundness (`Prop. 4.2`), and Appendix A
Hilbert axiom derivations for David Baelde, Anthony Lick, and Sylvain Schmitz,
*"A Hypersequent Calculus with Clusters for Tense Logic over Ordinals"*,
*FSTTCS 2018*, LIPIcs Vol. 122, pp. 15:1-15:19 (`doi:10.4230/LIPIcs.FSTTCS.2018.15`).

## Contents

1. **Sequent Enrichment and Hypersequent Surgery (`mapSeqAt`, `insertCellAt`, `appendClusterAt`):**
   - Uniform index, `RelPos`, `WellFormed`, `oType`, and subformula-closure invariants.
2. **Calculus Rules (`RuleId`, `applyRule`, `Derivable`):**
   - All 13 rules of Figures 1-3 plus bounded ordinal axiom `(ord_alpha)` (`Prop. 4.2`),
     branching bound `<= 5`, `oType` monotonicity, and `WellFormed` / subformula preservation.
3. **Ordinal Soundness (`Prop. 3.10` & `Prop. 4.2`):**
   - General `WellOrderFrame` counter-model transformation via `supSeg` for `(|- G)` and
     `wf_min` for `(|- H)`, plus `oType <= bound` embedding lemma.
4. **Appendix A Hilbert Axiom Derivations:**
   - Complete formal derivations of all 7 axioms (`Kr`, `Kl`, `tr`, `tl`, `.3r`, `.3l`, `Ll`).
-/

set_option autoImplicit false

namespace PNP.BaeldeLS18

universe u

/-! ## Section 1: Sequent Enrichment and Hypersequent Surgery -/

/-- Prepend formula `x` to sequent antecedent `lhs`. -/
def addLhs (x : TenseFormula) (s : Sequent) : Sequent := { s with lhs := x :: s.lhs }

/-- Prepend formula `x` to sequent succedent `rhs`. -/
def addRhs (x : TenseFormula) (s : Sequent) : Sequent := { s with rhs := x :: s.rhs }

/-- Prepend annotation body `x` (`(G x)`) to sequent annotations `ann`. -/
def addAnn (x : TenseFormula) (s : Sequent) : Sequent := { s with ann := x :: s.ann }

/-- Sum of sequent counts for the first `cIdx` cells of `H`. -/
def cellStart (H : Hypersequent) (cIdx : Nat) : Nat :=
  ((H.take cIdx).flatMap Cell.seqs).length

/-- Update sequent at offset `idx` inside a cell's sequent list. -/
def mapSeqListAt (idx : Nat) (f : Sequent -> Sequent) : List Sequent -> List Sequent
  | [] => []
  | s :: ss => match idx with | 0 => f s :: ss | k + 1 => s :: mapSeqListAt k f ss

/-- Update sequent at offset `idx` inside a `Cell`. -/
def mapCellAt (idx : Nat) (f : Sequent -> Sequent) : Cell -> Cell
  | .seq s => match idx with | 0 => .seq (f s) | _ + 1 => .seq s
  | .cluster h t => match idx with
    | 0 => .cluster (f h) t
    | k + 1 => .cluster h (mapSeqListAt k f t)

/-- Update the sequent at flat position `pos` in `H` using `f`. -/
def mapSeqAt (H : Hypersequent) (pos : Nat) (f : Sequent -> Sequent) : Hypersequent :=
  match H with
  | [] => []
  | c :: cs =>
    let k := c.seqs.length
    if pos < k then mapCellAt pos f c :: cs
    else c :: mapSeqAt cs (pos - k) f

/-- Insert a new cell `newCell` at cell index `cIdx` in `H`. -/
def insertCellAt (H : Hypersequent) (cIdx : Nat) (newCell : Cell) : Hypersequent :=
  H.take cIdx ++ [newCell] ++ H.drop cIdx

/-- Append sequent `newS` to the end of cluster cell `cIdx` in `H`. -/
def appendClusterAt (H : Hypersequent) (cIdx : Nat) (newS : Sequent) : Hypersequent :=
  match H, cIdx with
  | [], _ => []
  | c :: cs, 0 =>
    match c with | .seq _ => c :: cs | .cluster h t => .cluster h (t ++ [newS]) :: cs
  | c :: cs, k + 1 => c :: appendClusterAt cs k newS

/-- `(mapSeqListAt idx f ss).length = ss.length`. -/
theorem length_mapSeqListAt (idx : Nat) (f : Sequent -> Sequent) (ss : List Sequent) :
    (mapSeqListAt idx f ss).length = ss.length := by
  induction ss generalizing idx with
  | nil => simp [mapSeqListAt]
  | cons s ss ih => cases idx with | zero => rfl | succ k => simp [mapSeqListAt, ih]

/-- `(mapCellAt idx f c).seqs.length = c.seqs.length`. -/
theorem length_seqs_mapCellAt (idx : Nat) (f : Sequent -> Sequent) (c : Cell) :
    (mapCellAt idx f c).seqs.length = c.seqs.length := by
  cases c with
  | seq _ => cases idx <;> rfl
  | cluster _ t => cases idx with | zero => rfl | succ k => simp [mapCellAt, Cell.seqs, length_mapSeqListAt]

/-- `mapCellAt` preserves `Cell.isCluster`. -/
theorem isCluster_mapCellAt (idx : Nat) (f : Sequent -> Sequent) (c : Cell) :
    (mapCellAt idx f c).isCluster = c.isCluster := by
  cases c <;> cases idx <;> rfl

/-- Index lookup inside `mapSeqListAt`. -/
theorem getElem?_mapSeqListAt (idx j : Nat) (f : Sequent -> Sequent) (ss : List Sequent) :
    (mapSeqListAt idx f ss)[j]? = (ss[j]?).map (fun s => if j = idx then f s else s) := by
  induction ss generalizing idx j with
  | nil => simp [mapSeqListAt]
  | cons s ss ih =>
    cases idx with
    | zero => cases j with | zero => simp [mapSeqListAt] | succ k => simp [mapSeqListAt]
    | succ m => cases j with | zero => simp [mapSeqListAt] | succ k => simp [mapSeqListAt, ih]

/-- Index lookup inside `(mapCellAt idx f c).seqs`. -/
theorem getElem?_seqs_mapCellAt (idx j : Nat) (f : Sequent -> Sequent) (c : Cell) :
    (mapCellAt idx f c).seqs[j]? = (c.seqs[j]?).map (fun s => if j = idx then f s else s) := by
  cases c with
  | seq s => cases idx <;> cases j <;> simp [mapCellAt, Cell.seqs]
  | cluster h t =>
    cases idx with
    | zero => cases j <;> simp [mapCellAt, Cell.seqs]
    | succ m =>
      cases j with
      | zero => simp [mapCellAt, Cell.seqs]
      | succ k => simp [mapCellAt, Cell.seqs, getElem?_mapSeqListAt]

/-- Exact entry lookup in `flatEntriesAux` after `mapSeqAt`. -/
theorem flatEntriesAux_mapSeqAt (c0 pos j : Nat) (f : Sequent -> Sequent) (H : Hypersequent) :
    (flatEntriesAux c0 (mapSeqAt H pos f))[j]? =
      ((flatEntriesAux c0 H)[j]?).map (fun e => if j = pos then (e.1, e.2.1, f e.2.2) else e) := by
  induction H generalizing c0 pos j with
  | nil => rfl
  | cons c cs ih =>
    unfold mapSeqAt; dsimp only
    let k := c.seqs.length
    cases (inferInstance : Decidable (pos < k)) with
    | isTrue hpk =>
      rw [ite_eq_left hpk]; simp only [flatEntriesAux, List.getElem?_append]
      have hlen1 : (List.map (fun s => (c0, (mapCellAt pos f c).isCluster, s))
          (mapCellAt pos f c).seqs).length = k := by simp [k, length_seqs_mapCellAt]
      have hlen2 : (List.map (fun s => (c0, c.isCluster, s)) c.seqs).length = k := by simp [k]
      rw [hlen1, hlen2]
      cases (inferInstance : Decidable (j < k)) with
      | isTrue hjk =>
        rw [ite_eq_left hjk, ite_eq_left hjk]
        simp only [List.getElem?_map, getElem?_seqs_mapCellAt, isCluster_mapCellAt, Option.map_map]
        cases c.seqs[j]? with
        | none => simp
        | some s =>
          simp only [Option.map_some, Function.comp_apply]
          cases (inferInstance : Decidable (j = pos)) with
          | isTrue hjp => rw [ite_eq_left hjp, ite_eq_left hjp]
          | isFalse hjp => rw [ite_eq_right hjp, ite_eq_right hjp]
      | isFalse hjk =>
        rw [ite_eq_right hjk, ite_eq_right hjk]
        have hne : Not (j = pos) := fun heq => hjk (by rw [heq]; exact hpk)
        cases (flatEntriesAux (c0 + 1) cs)[j - k]? with
        | none => simp
        | some _ => simp [hne]
    | isFalse hpk =>
      rw [ite_eq_right hpk]; simp only [flatEntriesAux, List.getElem?_append]
      have hlen2 : (List.map (fun s => (c0, c.isCluster, s)) c.seqs).length = k := by simp [k]
      rw [hlen2]
      cases (inferInstance : Decidable (j < k)) with
      | isTrue hjk =>
        rw [ite_eq_left hjk, ite_eq_left hjk]
        have hne : Not (j = pos) := fun heq => hpk (by rw [heq.symm]; exact hjk)
        cases (List.map (fun s => (c0, c.isCluster, s)) c.seqs)[j]? with
        | none => simp
        | some _ => simp [hne]
      | isFalse hjk =>
        rw [ite_eq_right hjk, ite_eq_right hjk, ih]
        cases (flatEntriesAux (c0 + 1) cs)[j - k]? with
        | none => simp
        | some _ =>
          simp only [Option.map_some]
          have h1 := Nat.sub_add_cancel (Nat.le_of_not_lt hjk)
          have h2 := Nat.sub_add_cancel (Nat.le_of_not_lt hpk)
          have heqIff : (j - k = pos - k) <-> (j = pos) :=
            Iff.intro (fun hs => by rw [h1.symm, h2.symm, hs]) (fun h => by rw [h])
          cases (inferInstance : Decidable (j = pos)) with
          | isTrue hjp => rw [ite_eq_left hjp, ite_eq_left (heqIff.mpr hjp)]
          | isFalse hjp => rw [ite_eq_right hjp, ite_eq_right (fun h => hjp (heqIff.mp h))]

/-- `flatEntriesAux` length is independent of initial cell index `c0`. -/
theorem length_flatEntriesAux_indep (c0 c1 : Nat) (H : Hypersequent) :
    (flatEntriesAux c0 H).length = (flatEntriesAux c1 H).length := by
  induction H generalizing c0 c1 with
  | nil => rfl
  | cons c cs ih =>
    simp only [flatEntriesAux, List.length_append, List.length_map]
    rw [ih (c0 + 1) (c1 + 1)]

/-- `len (mapSeqAt H pos f) = len H`. -/
theorem len_mapSeqAt (H : Hypersequent) (pos : Nat) (f : Sequent -> Sequent) :
    len (mapSeqAt H pos f) = len H := by
  unfold len flatEntries
  induction H generalizing pos with
  | nil => rfl
  | cons c cs ih =>
    unfold mapSeqAt; dsimp only
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue h =>
      rw [ite_eq_left h]
      simp [flatEntriesAux, List.length_append, List.length_map, length_seqs_mapCellAt]
    | isFalse h =>
      rw [ite_eq_right h]
      simp only [flatEntriesAux, List.length_append, List.length_map]
      rw [length_flatEntriesAux_indep (0 + 1) 0 _, length_flatEntriesAux_indep (0 + 1) 0 cs, ih]

/-- Entry lookup in `mapSeqAt`. -/
theorem entryAt_mapSeqAt (H : Hypersequent) (pos j : Nat) (f : Sequent -> Sequent) :
    entryAt (mapSeqAt H pos f) j =
      (entryAt H j).map (fun e => if j = pos then (e.1, e.2.1, f e.2.2) else e) :=
  flatEntriesAux_mapSeqAt 0 pos j f H

/-- Sequent lookup in `mapSeqAt`. -/
theorem seqAt_mapSeqAt (H : Hypersequent) (pos j : Nat) (f : Sequent -> Sequent) :
    seqAt (mapSeqAt H pos f) j = (seqAt H j).map (fun s => if j = pos then f s else s) := by
  unfold seqAt; rw [entryAt_mapSeqAt]
  cases entryAt H j with
  | none => rfl
  | some _ => cases (inferInstance : Decidable (j = pos)) <;> simp [*]

/-- `mapSeqAt` preserves `isClusterAt`. -/
theorem isClusterAt_mapSeqAt (H : Hypersequent) (pos j : Nat) (f : Sequent -> Sequent) :
    isClusterAt (mapSeqAt H pos f) j = isClusterAt H j := by
  unfold isClusterAt; rw [entryAt_mapSeqAt]
  cases entryAt H j with
  | none => rfl
  | some _ => cases (inferInstance : Decidable (j = pos)) <;> simp [*]

/-- `mapSeqAt` preserves `RelPos`, `StrictRelPos`, and `SameClusterPos`. -/
theorem relPos_mapSeqAt (H : Hypersequent) (pos i j : Nat) (f : Sequent -> Sequent) :
    (RelPos (mapSeqAt H pos f) i j <-> RelPos H i j) /\
    (StrictRelPos (mapSeqAt H pos f) i j <-> StrictRelPos H i j) /\
    (SameClusterPos (mapSeqAt H pos f) i j <-> SameClusterPos H i j) := by
  unfold RelPos StrictRelPos SameClusterPos relPosBool strictRelPosBool sameClusterPosBool
  rw [entryAt_mapSeqAt, entryAt_mapSeqAt]
  cases entryAt H i with
  | none => simp
  | some _ =>
    cases entryAt H j with
    | none => simp
    | some _ =>
      cases (inferInstance : Decidable (i = pos)) <;>
        cases (inferInstance : Decidable (j = pos)) <;> simp [*]

/-- Non-empty `H` remains non-empty under `mapSeqAt`. -/
theorem mapSeqAt_ne_nil {H : Hypersequent} (hne : Not (H = [])) (pos : Nat) (f : Sequent -> Sequent) :
    Not (mapSeqAt H pos f = []) := by
  cases H with
  | nil => exact False.elim (hne rfl)
  | cons c cs =>
    unfold mapSeqAt; dsimp only
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue h => rw [ite_eq_left h]; intro hc; cases hc
    | isFalse h => rw [ite_eq_right h]; intro hc; cases hc

/-- `mapSeqAt` preserves `WellFormed` when `f` preserves `Sequent.WellFormed` and unique annotations. -/
theorem wellFormed_mapSeqAt {H : Hypersequent} (hwf : WellFormed H) (pos : Nat) (f : Sequent -> Sequent)
    (hfWF : forall s, seqAt H pos = some s -> s.WellFormed -> (f s).WellFormed)
    (hfAnn : forall s phi, seqAt H pos = some s -> MemL phi (f s).ann ->
      MemL phi s.ann \/ Not (hasAnnotation H phi))
    (hfNoDup : forall s, seqAt H pos = some s -> NoDup s.ann -> NoDup (f s).ann) :
    WellFormed (mapSeqAt H pos f) := by
  refine { nonempty := mapSeqAt_ne_nil hwf.nonempty pos f, ann_in_rhs := ?_, unique_pos := ?_, nodup_ann := ?_ }
  . intro i s hseq; rw [seqAt_mapSeqAt] at hseq
    cases horig : seqAt H i with
    | none => rw [horig] at hseq; cases hseq
    | some s0 =>
      rw [horig] at hseq; simp only [Option.map_some, Option.some.injEq] at hseq
      cases (inferInstance : Decidable (i = pos)) with
      | isTrue hip => rw [ite_eq_left hip] at hseq; subst hip hseq; exact hfWF s0 horig (hwf.ann_in_rhs i s0 horig)
      | isFalse hip => rw [ite_eq_right hip] at hseq; subst hseq; exact hwf.ann_in_rhs i s0 horig
  . intro i j s1 s2 phi hs1 hs2 ha1 ha2; rw [seqAt_mapSeqAt] at hs1 hs2
    cases h1 : seqAt H i with
    | none => rw [h1] at hs1; cases hs1
    | some o1 => cases h2 : seqAt H j with
      | none => rw [h2] at hs2; cases hs2
      | some o2 =>
        rw [h1] at hs1; rw [h2] at hs2; simp only [Option.map_some, Option.some.injEq] at hs1 hs2
        have m1 : MemL phi o1.ann \/ (i = pos /\ Not (hasAnnotation H phi)) := by
          cases (inferInstance : Decidable (i = pos)) with
          | isTrue hip =>
            rw [ite_eq_left hip] at hs1; subst hip hs1
            exact (hfAnn o1 phi h1 ha1).elim Or.inl (fun hn => Or.inr (And.intro rfl hn))
          | isFalse hip => rw [ite_eq_right hip] at hs1; subst hs1; exact Or.inl ha1
        have m2 : MemL phi o2.ann \/ (j = pos /\ Not (hasAnnotation H phi)) := by
          cases (inferInstance : Decidable (j = pos)) with
          | isTrue hjp =>
            rw [ite_eq_left hjp] at hs2; subst hjp hs2
            exact (hfAnn o2 phi h2 ha2).elim Or.inl (fun hn => Or.inr (And.intro rfl hn))
          | isFalse hjp => rw [ite_eq_right hjp] at hs2; subst hs2; exact Or.inl ha2
        cases m1 with
        | inl mo1 => cases m2 with
          | inl mo2 => exact hwf.unique_pos i j o1 o2 phi h1 h2 mo1 mo2
          | inr hn2 => exact False.elim (hn2.2 (Exists.intro i (Exists.intro o1 (And.intro h1 mo1))))
        | inr hn1 => cases m2 with
          | inl mo2 => exact False.elim (hn1.2 (Exists.intro j (Exists.intro o2 (And.intro h2 mo2))))
          | inr hn2 => exact hn1.1.trans hn2.1.symm
  . intro i s hseq; rw [seqAt_mapSeqAt] at hseq
    cases horig : seqAt H i with
    | none => rw [horig] at hseq; cases hseq
    | some s0 =>
      rw [horig] at hseq; simp only [Option.map_some, Option.some.injEq] at hseq
      cases (inferInstance : Decidable (i = pos)) with
      | isTrue hip => rw [ite_eq_left hip] at hseq; subst hip hseq; exact hfNoDup s0 horig (hwf.nodup_ann i s0 horig)
      | isFalse hip => rw [ite_eq_right hip] at hseq; subst hseq; exact hwf.nodup_ann i s0 horig

/-- `flatEntriesAux` of concatenation decomposes cleanly. -/
theorem flatEntriesAux_append (c0 : Nat) (H1 H2 : Hypersequent) :
    flatEntriesAux c0 (H1 ++ H2) = flatEntriesAux c0 H1 ++ flatEntriesAux (c0 + H1.length) H2 := by
  induction H1 generalizing c0 with
  | nil => simp [flatEntriesAux]
  | cons c cs ih =>
    simp only [List.cons_append, flatEntriesAux, List.length_cons]
    rw [ih (c0 + 1), Nat.add_assoc, Nat.add_comm 1 cs.length, List.append_assoc]

/-- `cellStart H cIdx` equals `len (H.take cIdx)`. -/
theorem cellStart_eq_len_take (H : Hypersequent) (cIdx : Nat) :
    cellStart H cIdx = len (H.take cIdx) := by
  unfold cellStart len flatEntries
  induction H generalizing cIdx with
  | nil => simp [flatEntriesAux]
  | cons c cs ih =>
    cases cIdx with
    | zero => simp [flatEntriesAux]
    | succ k =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, flatEntriesAux, List.length_map]
      rw [length_flatEntriesAux_indep 1 0 _, ih k]

/-- `cellIdxAt` offset lemma for `flatEntriesAux`. -/
theorem flatEntriesAux_cell_shift (c0 c1 j : Nat) (H : Hypersequent) :
    (flatEntriesAux (c0 + c1) H)[j]? =
      ((flatEntriesAux c0 H)[j]?).map (fun e => (e.1 + c1, e.2.1, e.2.2)) := by
  induction H generalizing c0 j with
  | nil => rfl
  | cons c cs ih =>
    simp only [flatEntriesAux, List.getElem?_append]
    have hlen1 : (c.seqs.map fun s => (c0 + c1, c.isCluster, s)).length = c.seqs.length := by simp
    have hlen2 : (c.seqs.map fun s => (c0, c.isCluster, s)).length = c.seqs.length := by simp
    rw [hlen1, hlen2]
    cases (inferInstance : Decidable (j < c.seqs.length)) with
    | isTrue hj =>
      rw [ite_eq_left hj, ite_eq_left hj]
      cases hcget : c.seqs[j]? with
      | none => simp [List.getElem?_map, hcget]
      | some _ => simp [List.getElem?_map, hcget]
    | isFalse hj =>
      rw [ite_eq_right hj, ite_eq_right hj]
      have hsum : c0 + c1 + 1 = (c0 + 1) + c1 := by rw [Nat.add_assoc, Nat.add_comm c1 1, Nat.add_assoc]
      rw [hsum, ih (c0 + 1) (j - c.seqs.length)]

/-- `appendClusterAt` decomposes identically via `take`/`drop`. -/
theorem appendClusterAt_eq_take_drop {H : Hypersequent} {cIdx : Nat} {h : Sequent} {t : List Sequent}
    (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t)) :
    appendClusterAt H cIdx newS = H.take cIdx ++ [.cluster h (t ++ [newS])] ++ H.drop (cIdx + 1) := by
  induction H generalizing cIdx with
  | nil => simp at hc
  | cons c cs ih =>
    cases cIdx with
    | zero => simp at hc; subst hc; rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at hc
      simp only [appendClusterAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [ih hc]

/-- Helper: `take (i + 1) = take i ++ [a]` when `l[i]? = some a`. -/
theorem bls18_take_succ_eq_append {alpha : Type} {l : List alpha} {i : Nat} {a : alpha}
    (h : l[i]? = some a) : l.take (i + 1) = l.take i ++ [a] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ k => simp only [List.getElem?_cons_succ] at h; simp [List.take_succ_cons, ih h]

/-- Helper: `drop i = a :: drop (i + 1)` when `l[i]? = some a`. -/
theorem bls18_drop_eq_cons {alpha : Type} {l : List alpha} {i : Nat} {a : alpha}
    (h : l[i]? = some a) : l.drop i = [a] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ k => simp only [List.getElem?_cons_succ] at h; simp [List.drop_succ_cons, ih h]

/-- Helper: index decomposition for `pref ++ [a] ++ suf`. -/
theorem bls18_getElem?_split_mid {alpha : Type} (pref suf : List alpha) (a : alpha) (j : Nat) :
    (pref ++ [a] ++ suf)[j]? =
      if j < pref.length then pref[j]?
      else if j = pref.length then some a
      else suf[j - 1 - pref.length]? := by
  rw [List.append_assoc, List.getElem?_append]
  cases (inferInstance : Decidable (j < pref.length)) with
  | isTrue hjp => rw [ite_eq_left hjp, ite_eq_left hjp]
  | isFalse hjp =>
    rw [ite_eq_right hjp, ite_eq_right hjp]
    cases (inferInstance : Decidable (j = pref.length)) with
    | isTrue heq => rw [ite_eq_left heq, heq, Nat.sub_self]; rfl
    | isFalse hne =>
      rw [ite_eq_right hne]
      have hgt : pref.length < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjp) (fun he => hne he.symm)
      have h1 : 1 <= j - pref.length := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt hgt)
      have hsub1 : j - pref.length = (j - 1 - pref.length) + 1 := by
        rw [Nat.sub_right_comm, Nat.sub_add_cancel h1]
      rw [hsub1]; rfl

/-- Exact entry lookup in `insertCellAt H cIdx newCell` when `newCell.seqs = [newS]`. -/
theorem entryAt_insertCellAt {H : Hypersequent} {cIdx : Nat} {newCell : Cell} {newS : Sequent}
    (hc : cIdx <= H.length) (hseqs : newCell.seqs = [newS]) (j : Nat) :
    entryAt (insertCellAt H cIdx newCell) j =
      if j < cellStart H cIdx then entryAt H j
      else if j = cellStart H cIdx then some (cIdx, newCell.isCluster, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + 1, e.2.1, e.2.2)) := by
  unfold insertCellAt entryAt flatEntries
  have hk : (flatEntriesAux 0 (H.take cIdx)).length = cellStart H cIdx :=
    (cellStart_eq_len_take H cIdx).symm
  have hTakeLen : (H.take cIdx).length = cIdx := List.length_take_of_le hc
  have hMain := flatEntriesAux_append 0 (H.take cIdx) ([newCell] ++ H.drop cIdx)
  have hMid : flatEntriesAux (0 + cIdx) ([newCell] ++ H.drop cIdx) =
      [(cIdx, newCell.isCluster, newS)] ++ flatEntriesAux (cIdx + 1) (H.drop cIdx) := by
    simp [flatEntriesAux, hseqs]
  rw [List.append_assoc, hMain, hTakeLen, hMid, (List.append_assoc _ _ _).symm,
    bls18_getElem?_split_mid, hk]
  have hOrig : flatEntriesAux 0 H =
      flatEntriesAux 0 (H.take cIdx) ++ flatEntriesAux cIdx (H.drop cIdx) := by
    conv => lhs; rw [(List.take_append_drop cIdx H).symm]
    rw [flatEntriesAux_append 0 (H.take cIdx) (H.drop cIdx), hTakeLen, Nat.zero_add]
  cases (inferInstance : Decidable (j < cellStart H cIdx)) with
  | isTrue hjk =>
    rw [ite_eq_left hjk, ite_eq_left hjk, hOrig, List.getElem?_append_left (by rw [hk]; exact hjk)]
  | isFalse hjk =>
    rw [ite_eq_right hjk, ite_eq_right hjk]
    cases (inferInstance : Decidable (j = cellStart H cIdx)) with
    | isTrue heq => rw [ite_eq_left heq, ite_eq_left heq]
    | isFalse hne =>
      rw [ite_eq_right hne, ite_eq_right hne]
      have hgt : cellStart H cIdx < j :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (fun he => hne he.symm)
      have hle : cellStart H cIdx <= j - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt)
      rw [hOrig, List.getElem?_append_right (by rw [hk]; exact hle), hk]
      exact flatEntriesAux_cell_shift cIdx 1 (j - 1 - cellStart H cIdx) (H.drop cIdx)

/-- Exact entry lookup in `appendClusterAt H cIdx newS` when `H[cIdx]? = some (.cluster h t)`. -/
theorem entryAt_appendClusterAt {H : Hypersequent} {cIdx : Nat} {h : Sequent} {t : List Sequent}
    (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t)) (j : Nat) :
    entryAt (appendClusterAt H cIdx newS) j =
      if j < cellStart H (cIdx + 1) then entryAt H j
      else if j = cellStart H (cIdx + 1) then some (cIdx, true, newS)
      else entryAt H (j - 1) := by
  rw [appendClusterAt_eq_take_drop newS hc]
  unfold entryAt flatEntries
  have hcLt : cIdx < H.length := ((List.getElem?_eq_some_iff).mp hc).1
  have hTake1 : H.take (cIdx + 1) = H.take cIdx ++ [.cluster h t] := bls18_take_succ_eq_append hc
  have hTakeLen : (H.take cIdx).length = cIdx := List.length_take_of_le (Nat.le_of_lt hcLt)
  have hDrop : H.drop cIdx = [.cluster h t] ++ H.drop (cIdx + 1) := bls18_drop_eq_cons hc
  let pref := flatEntriesAux 0 (H.take cIdx) ++ List.map (fun s => (cIdx, true, s)) (h :: t)
  have hOrig : flatEntriesAux 0 H = pref ++ flatEntriesAux (cIdx + 1) (H.drop (cIdx + 1)) := by
    conv => lhs; rw [(List.take_append_drop cIdx H).symm, hDrop]
    rw [(List.append_assoc _ _ _).symm, flatEntriesAux_append]
    have hLen1 : (H.take cIdx ++ [Cell.cluster h t]).length = cIdx + 1 := by
      rw [List.length_append, hTakeLen]; rfl
    rw [hLen1, Nat.zero_add, flatEntriesAux_append, hTakeLen, Nat.zero_add]
    simp only [flatEntriesAux, Cell.seqs, Cell.isCluster, List.append_nil]
    rfl
  have hkEq : pref.length = cellStart H (cIdx + 1) := by
    rw [cellStart_eq_len_take, len, flatEntries, hTake1, flatEntriesAux_append, hTakeLen, Nat.zero_add]
    simp only [flatEntriesAux, Cell.seqs, Cell.isCluster, List.append_nil, pref]
  have hNew : flatEntriesAux 0 (H.take cIdx ++ [.cluster h (t ++ [newS])] ++ H.drop (cIdx + 1)) =
      pref ++ [(cIdx, true, newS)] ++ flatEntriesAux (cIdx + 1) (H.drop (cIdx + 1)) := by
    rw [flatEntriesAux_append]
    have hLen1 : (H.take cIdx ++ [Cell.cluster h (t ++ [newS])]).length = cIdx + 1 := by
      rw [List.length_append, hTakeLen]; rfl
    rw [hLen1, Nat.zero_add, flatEntriesAux_append, hTakeLen, Nat.zero_add]
    have hCons : h :: (t ++ [newS]) = (h :: t) ++ [newS] := rfl
    simp only [flatEntriesAux, Cell.seqs, Cell.isCluster, List.append_nil, hCons,
      List.map_append, List.map_cons, List.map_nil]
    dsimp only [pref]
    simp only [List.append_assoc]
    rfl
  rw [hNew, bls18_getElem?_split_mid, hkEq]
  cases (inferInstance : Decidable (j < cellStart H (cIdx + 1))) with
  | isTrue hjk =>
    rw [ite_eq_left hjk, ite_eq_left hjk]
    conv => rhs; rw [hOrig, List.getElem?_append_left (by rw [hkEq]; exact hjk)]
  | isFalse hjk =>
    rw [ite_eq_right hjk, ite_eq_right hjk]
    cases (inferInstance : Decidable (j = cellStart H (cIdx + 1))) with
    | isTrue heq => rw [ite_eq_left heq, ite_eq_left heq]
    | isFalse hne =>
      rw [ite_eq_right hne, ite_eq_right hne]
      have hgt : cellStart H (cIdx + 1) < j :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (fun he => hne he.symm)
      have hle : cellStart H (cIdx + 1) <= j - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt)
      conv => rhs; rw [hOrig, List.getElem?_append_right (by rw [hkEq]; exact hle), hkEq]

/-! ## Section 2: Calculus Rules (`RuleId`, `applyRule`, `Derivable`) -/

/-- Exact syntactic rule identifiers covering all 13 rules of `HK_t L_l.3` (Figures 1-3). -/
inductive RuleId : Type where
  | ax (i : Nat) (phi : TenseFormula) : RuleId
  | bot (i : Nat) : RuleId
  | impL (i : Nat) (phi psi : TenseFormula) : RuleId
  | impR (i : Nat) (phi psi : TenseFormula) : RuleId
  | globL (i j : Nat) (phi : TenseFormula) : RuleId
  | globClL (i : Nat) (phi : TenseFormula) : RuleId
  | histL (i j : Nat) (phi : TenseFormula) : RuleId
  | histClL (i : Nat) (phi : TenseFormula) : RuleId
  | globR (cIdx offset : Nat) (phi : TenseFormula) : RuleId
  | histR (cIdx offset : Nat) (phi : TenseFormula) : RuleId
  | annG (i j : Nat) (phi : TenseFormula) : RuleId
  | annGCl (i : Nat) (phi : TenseFormula) : RuleId
  | annGBar (i j : Nat) (phi : TenseFormula) : RuleId
  deriving DecidableEq, Repr

/-- Premise list for right-future rule `(|- G)` given principal cell `c` at `cIdx`. -/
def globRPremises (H : Hypersequent) (cIdx : Nat) (c : Cell) (phi : TenseFormula) : List Hypersequent :=
  let newS : Sequent := Sequent.mk [] [phi] [phi]
  let p1 := insertCellAt H (cIdx + 1) (.seq newS)
  let p2 := insertCellAt H (cIdx + 1) (.cluster newS [])
  let base := if c.isCluster then [p1, p2, appendClusterAt H cIdx newS] else [p1, p2]
  match H[cIdx + 1]? with
  | some cNext =>
    let nextPos := cellStart H (cIdx + 1)
    let p4 := mapSeqAt H nextPos (addRhs (.glob phi))
    let p5 := mapSeqAt H nextPos (fun q => addAnn phi (addRhs phi q))
    let tail := if cNext.isCluster then [p4] else [p4, p5]
    base ++ tail
  | none => base

/-- Premise list for right-past rule `(|- H)` given principal cell at `cIdx`. -/
def histRPremises (H : Hypersequent) (cIdx : Nat) (phi : TenseFormula) : List Hypersequent :=
  let newS : Sequent := Sequent.mk [.hist phi] [phi] []
  let p1 := insertCellAt H cIdx (.seq newS)
  match cIdx with
  | 0 => [p1]
  | cPrevIdx + 1 =>
    match H[cPrevIdx]? with
    | some cPrev =>
      let prevPos := cellStart H cPrevIdx
      let p2 := mapSeqAt H prevPos (addRhs (.hist phi))
      let p3 := mapSeqAt H prevPos (fun q => addRhs phi (addLhs (.hist phi) q))
      let tail := if cPrev.isCluster then [p2] else [p2, p3]
      [p1] ++ tail
    | none => [p1]

/-- Computes the premises `some ps` of rule `r` on conclusion `H`, or `none` if inapplicable. -/
def applyRule (H : Hypersequent) : RuleId -> Option (List Hypersequent)
  | .ax i phi =>
    match seqAt H i with
    | some s => if s.lhs.contains phi && s.rhs.contains phi then some [] else none
    | none => none
  | .bot i =>
    match seqAt H i with
    | some s => if s.lhs.contains .bot then some [] else none
    | none => none
  | .impL i phi psi =>
    match seqAt H i with
    | some s =>
      if s.lhs.contains (.imp phi psi) then
        some [mapSeqAt H i (addRhs phi), mapSeqAt H i (addLhs psi)]
      else none
    | none => none
  | .impR i phi psi =>
    match seqAt H i with
    | some s =>
      if s.rhs.contains (.imp phi psi) then
        some [mapSeqAt H i (fun q => addRhs psi (addLhs phi q))]
      else none
    | none => none
  | .globL i j phi =>
    if i != j && relPosBool H i j then
      match seqAt H i with
      | some si =>
        if j < len H && si.lhs.contains (.glob phi) then
          some [mapSeqAt H j (fun q => addLhs phi (addLhs (.glob phi) q))]
        else none
      | none => none
    else none
  | .globClL i phi =>
    if isClusterAt H i then
      match seqAt H i with
      | some si => if si.lhs.contains (.glob phi) then some [mapSeqAt H i (addLhs phi)] else none
      | none => none
    else none
  | .histL i j phi =>
    if i != j && relPosBool H i j then
      match seqAt H j with
      | some sj =>
        if i < len H && sj.lhs.contains (.hist phi) then
          some [mapSeqAt H i (fun q => addLhs phi (addLhs (.hist phi) q))]
        else none
      | none => none
    else none
  | .histClL i phi =>
    if isClusterAt H i then
      match seqAt H i with
      | some si => if si.lhs.contains (.hist phi) then some [mapSeqAt H i (addLhs phi)] else none
      | none => none
    else none
  | .globR cIdx offset phi =>
    match H[cIdx]? with
    | some c =>
      match c.seqs[offset]? with
      | some s =>
        if s.rhs.contains (.glob phi) && !(hasAnnotationBool H phi) then
          some (globRPremises H cIdx c phi)
        else none
      | none => none
    | none => none
  | .histR cIdx offset phi =>
    match H[cIdx]? with
    | some c =>
      match c.seqs[offset]? with
      | some s => if s.rhs.contains (.hist phi) then some (histRPremises H cIdx phi) else none
      | none => none
    | none => none
  | .annG i j phi =>
    if strictRelPosBool H i j then
      match seqAt H i, seqAt H j with
      | some si, some sj => if si.ann.contains phi && sj.rhs.contains (.glob phi) then some [] else none
      | _, _ => none
    else none
  | .annGCl i phi =>
    if !(isClusterAt H i) then
      match seqAt H i with
      | some si => if si.ann.contains phi && si.rhs.contains (.glob phi) then some [] else none
      | none => none
    else none
  | .annGBar i j phi =>
    if strictRelPosBool H i j then
      match seqAt H i with
      | some si => if j < len H && si.ann.contains phi then some [mapSeqAt H j (addLhs phi)] else none
      | none => none
    else none

/-- Inductive provability in `HK_t L_l.3` (`bound = none`) or `HK_t L_l.3 + (ord_alpha)`
(`bound = some alpha`). -/
inductive Derivable (bound : Option Ord2) : Hypersequent -> Prop where
  | ord_close {alpha : Ord2} {H : Hypersequent}
      (hb : bound = some alpha) (hOrd : ord2Lt alpha (oType H)) : Derivable bound H
  | step {H : Hypersequent} (r : RuleId) {ps : List Hypersequent}
      (hApp : applyRule H r = some ps) (hPrem : forall p, MemL p ps -> Derivable bound p) :
      Derivable bound H

/-- Convenient 0-premise derivation constructor. -/
theorem deriv_zero {b : Option Ord2} {H : Hypersequent} (r : RuleId)
    (hApp : applyRule H r = some []) : Derivable b H :=
  Derivable.step r hApp (fun _ hm => by simp [MemL] at hm)

/-- Convenient 1-premise derivation constructor. -/
theorem deriv_one {b : Option Ord2} {H p1 : Hypersequent} (r : RuleId)
    (hApp : applyRule H r = some [p1]) (h1 : Derivable b p1) : Derivable b H :=
  Derivable.step r hApp (fun p hm => by simp [MemL] at hm; subst hm; exact h1)

/-- Convenient 2-premise derivation constructor. -/
theorem deriv_two {b : Option Ord2} {H p1 p2 : Hypersequent} (r : RuleId)
    (hApp : applyRule H r = some [p1, p2]) (h1 : Derivable b p1) (h2 : Derivable b p2) :
    Derivable b H :=
  Derivable.step r hApp (fun p hm => by
    simp [MemL] at hm; cases hm with | inl e => subst e; exact h1 | inr e => subst e; exact h2)

/-- Convenient 3-premise derivation constructor. -/
theorem deriv_three {b : Option Ord2} {H p1 p2 p3 : Hypersequent} (r : RuleId)
    (hApp : applyRule H r = some [p1, p2, p3])
    (h1 : Derivable b p1) (h2 : Derivable b p2) (h3 : Derivable b p3) : Derivable b H :=
  Derivable.step r hApp (fun p hm => by simp [MemL] at hm; rcases hm with rfl | rfl | rfl <;> assumption)

/-! ## Section 2b: Well-Formedness Invariants -/

/-- Exact sequent lookup in `insertCellAt H cIdx newCell` when `newCell.seqs = [newS]`. -/
theorem seqAt_insertCellAt {H : Hypersequent} {cIdx : Nat} {newCell : Cell} {newS : Sequent}
    (hc : cIdx <= H.length) (hseqs : newCell.seqs = [newS]) (j : Nat) :
    seqAt (insertCellAt H cIdx newCell) j =
      if j < cellStart H cIdx then seqAt H j
      else if j = cellStart H cIdx then some newS
      else seqAt H (j - 1) := by
  unfold seqAt
  rw [entryAt_insertCellAt hc hseqs j]
  cases (inferInstance : Decidable (j < cellStart H cIdx)) with
  | isTrue h => rw [ite_eq_left h, ite_eq_left h]
  | isFalse h =>
    rw [ite_eq_right h, ite_eq_right h]
    cases (inferInstance : Decidable (j = cellStart H cIdx)) with
    | isTrue he => rw [ite_eq_left he, ite_eq_left he]; rfl
    | isFalse hn =>
      rw [ite_eq_right hn, ite_eq_right hn]
      cases entryAt H (j - 1) <;> rfl

/-- Exact sequent lookup in `appendClusterAt H cIdx newS` when `H[cIdx]? = some (.cluster h t)`. -/
theorem seqAt_appendClusterAt {H : Hypersequent} {cIdx : Nat} {h : Sequent} {t : List Sequent}
    (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t)) (j : Nat) :
    seqAt (appendClusterAt H cIdx newS) j =
      if j < cellStart H (cIdx + 1) then seqAt H j
      else if j = cellStart H (cIdx + 1) then some newS
      else seqAt H (j - 1) := by
  unfold seqAt
  rw [entryAt_appendClusterAt newS hc j]
  cases (inferInstance : Decidable (j < cellStart H (cIdx + 1))) with
  | isTrue hlt => rw [ite_eq_left hlt, ite_eq_left hlt]
  | isFalse hlt =>
    rw [ite_eq_right hlt, ite_eq_right hlt]
    cases (inferInstance : Decidable (j = cellStart H (cIdx + 1))) with
    | isTrue he => rw [ite_eq_left he, ite_eq_left he]; rfl
    | isFalse hn => rw [ite_eq_right hn, ite_eq_right hn]

/-- Entry lookup at `cellStart H cIdx + offset` inside cell `cIdx`. -/
theorem entryAt_cellStart_add {H : Hypersequent} {cIdx offset : Nat} {c : Cell} {s : Sequent}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) :
    entryAt H (cellStart H cIdx + offset) = some (cIdx, c.isCluster, s) := by
  have hcLt : cIdx < H.length := ((List.getElem?_eq_some_iff).mp hc).1
  have hTakeLen : (H.take cIdx).length = cIdx := List.length_take_of_le (Nat.le_of_lt hcLt)
  have hDrop : H.drop cIdx = [c] ++ H.drop (cIdx + 1) := bls18_drop_eq_cons hc
  have hk : (flatEntriesAux 0 (H.take cIdx)).length = cellStart H cIdx :=
    (cellStart_eq_len_take H cIdx).symm
  have hFlat : flatEntriesAux 0 H =
      flatEntriesAux 0 (H.take cIdx) ++
        (c.seqs.map (fun q => (cIdx, c.isCluster, q)) ++
          flatEntriesAux (cIdx + 1) (H.drop (cIdx + 1))) := by
    conv => lhs; rw [(List.take_append_drop cIdx H).symm, hDrop]
    rw [flatEntriesAux_append, hTakeLen, Nat.zero_add]
    simp [flatEntriesAux]
  have hsLt : offset < c.seqs.length := ((List.getElem?_eq_some_iff).mp hs).1
  unfold entryAt flatEntries
  rw [hFlat, List.getElem?_append_right (by rw [hk]; exact Nat.le_add_right _ _)]
  rw [hk, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hsLt])]
  simp [List.getElem?_map, hs]

/-- Sequent lookup at `cellStart H cIdx + offset` inside cell `cIdx`. -/
theorem seqAt_cellStart_add {H : Hypersequent} {cIdx offset : Nat} {c : Cell} {s : Sequent}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) :
    seqAt H (cellStart H cIdx + offset) = some s := by
  unfold seqAt; rw [entryAt_cellStart_add hc hs]; rfl

/-- Cluster-flag lookup at `cellStart H cIdx + offset` inside cell `cIdx`. -/
theorem isClusterAt_cellStart_add {H : Hypersequent} {cIdx offset : Nat} {c : Cell} {s : Sequent}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) :
    isClusterAt H (cellStart H cIdx + offset) = c.isCluster := by
  unfold isClusterAt; rw [entryAt_cellStart_add hc hs]; rfl

/-- Shared helper: splicing one new sequent at position `k` preserves `WellFormed`. -/
private theorem wellFormed_splice_seq {H H' : Hypersequent} (hwf : WellFormed H)
    (hne : Not (H' = [])) (k : Nat) (newS : Sequent)
    (hseq : forall j, seqAt H' j =
      if j < k then seqAt H j else if j = k then some newS else seqAt H (j - 1))
    (hswf : newS.WellFormed) (hnd : NoDup newS.ann)
    (hann : forall phi, MemL phi newS.ann -> Not (hasAnnotation H phi)) :
    WellFormed H' := by
  have splitPos : forall j sp, seqAt H' j = some sp ->
      (j < k /\ seqAt H j = some sp) \/ (j = k /\ sp = newS) \/ (k < j /\ seqAt H (j - 1) = some sp) := by
    intro j sp hj; rw [hseq j] at hj
    cases (inferInstance : Decidable (j < k)) with
    | isTrue hlt => rw [ite_eq_left hlt] at hj; exact Or.inl (And.intro hlt hj)
    | isFalse hlt =>
      rw [ite_eq_right hlt] at hj
      cases (inferInstance : Decidable (j = k)) with
      | isTrue he => rw [ite_eq_left he] at hj; cases hj; exact Or.inr (Or.inl (And.intro he rfl))
      | isFalse hn =>
        rw [ite_eq_right hn] at hj
        exact Or.inr (Or.inr (And.intro (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun e => hn e.symm)) hj))
  refine { nonempty := hne, ann_in_rhs := ?_, unique_pos := ?_, nodup_ann := ?_ }
  . intro j sp hj
    rcases splitPos j sp hj with h1 | h2 | h3
    . exact hwf.ann_in_rhs j sp h1.2
    . rw [h2.2]; exact hswf
    . exact hwf.ann_in_rhs (j - 1) sp h3.2
  . intro i j s1 s2 phi hs1 hs2 ha1 ha2
    have hlt_contra : forall a b, a < k -> k < b -> a = b - 1 -> False := fun a b hak hkb hab =>
      Nat.lt_irrefl a (Nat.lt_of_lt_of_le hak (by rw [hab]; exact Nat.le_sub_of_add_le (Nat.succ_le_of_lt hkb)))
    rcases splitPos i s1 hs1 with hi | hi | hi <;> rcases splitPos j s2 hs2 with hj | hj | hj
    . exact hwf.unique_pos i j s1 s2 phi hi.2 hj.2 ha1 ha2
    . rw [hj.2] at ha2; exact False.elim (hann phi ha2 (Exists.intro i (Exists.intro s1 (And.intro hi.2 ha1))))
    . exact False.elim (hlt_contra i j hi.1 hj.1 (hwf.unique_pos i (j - 1) s1 s2 phi hi.2 hj.2 ha1 ha2))
    . rw [hi.2] at ha1; exact False.elim (hann phi ha1 (Exists.intro j (Exists.intro s2 (And.intro hj.2 ha2))))
    . exact hi.1.trans hj.1.symm
    . rw [hi.2] at ha1; exact False.elim (hann phi ha1 (Exists.intro (j - 1) (Exists.intro s2 (And.intro hj.2 ha2))))
    . exact False.elim (hlt_contra j i hj.1 hi.1 (hwf.unique_pos (i - 1) j s1 s2 phi hi.2 hj.2 ha1 ha2).symm)
    . rw [hj.2] at ha2; exact False.elim (hann phi ha2 (Exists.intro (i - 1) (Exists.intro s1 (And.intro hi.2 ha1))))
    . have hs : i - 1 = j - 1 := hwf.unique_pos (i - 1) (j - 1) s1 s2 phi hi.2 hj.2 ha1 ha2
      have h1i : 1 <= i := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_of_lt hi.1)
      have h1j : 1 <= j := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_of_lt hj.1)
      have ha : i = (i - 1) + 1 := (Nat.sub_add_cancel h1i).symm
      have hb : j = (j - 1) + 1 := (Nat.sub_add_cancel h1j).symm
      rw [ha, hb, hs]
  . intro j sp hj
    rcases splitPos j sp hj with h1 | h2 | h3
    . exact hwf.nodup_ann j sp h1.2
    . rw [h2.2]; exact hnd
    . exact hwf.nodup_ann (j - 1) sp h3.2

/-- Inserting a single-sequent cell preserves `WellFormed`. -/
theorem wellFormed_insertCellAt {H : Hypersequent} (hwf : WellFormed H) (cIdx : Nat)
    {newCell : Cell} {newS : Sequent} (hc : cIdx <= H.length) (hseqs : newCell.seqs = [newS])
    (hswf : newS.WellFormed) (hnd : NoDup newS.ann)
    (hann : forall phi, MemL phi newS.ann -> Not (hasAnnotation H phi)) :
    WellFormed (insertCellAt H cIdx newCell) := by
  have hne : Not (insertCellAt H cIdx newCell = []) := by unfold insertCellAt; cases H.take cIdx <;> simp
  exact wellFormed_splice_seq hwf hne (cellStart H cIdx) newS (seqAt_insertCellAt hc hseqs) hswf hnd hann

/-- Appending a sequent to a cluster cell preserves `WellFormed`. -/
theorem wellFormed_appendClusterAt {H : Hypersequent} (hwf : WellFormed H) {cIdx : Nat}
    {h : Sequent} {t : List Sequent} (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t))
    (hswf : newS.WellFormed) (hnd : NoDup newS.ann)
    (hann : forall phi, MemL phi newS.ann -> Not (hasAnnotation H phi)) :
    WellFormed (appendClusterAt H cIdx newS) := by
  have hne : Not (appendClusterAt H cIdx newS = []) := by
    rw [appendClusterAt_eq_take_drop newS hc]; cases H.take cIdx <;> simp
  exact wellFormed_splice_seq hwf hne (cellStart H (cIdx + 1)) newS
    (seqAt_appendClusterAt newS hc) hswf hnd hann

/-- Specialized `wellFormed_mapSeqAt` when `f` leaves `ann` intact and never shrinks `rhs`. -/
private theorem wellFormed_mapSeqAt_ann_id {H : Hypersequent} (hwf : WellFormed H) (pos : Nat)
    (f : Sequent -> Sequent) (hann : forall s, (f s).ann = s.ann)
    (hrhs : forall s x, MemL x s.rhs -> MemL x (f s).rhs) :
    WellFormed (mapSeqAt H pos f) :=
  wellFormed_mapSeqAt hwf pos f
    (fun s _ hswf phi ha => by rw [hann s] at ha; exact hrhs s phi (hswf phi ha))
    (fun s phi _ ha => by rw [hann s] at ha; exact Or.inl ha)
    (fun s _ hnd => by rw [hann s]; exact hnd)

/-- Decomposition of an applicable `globR` rule instance. -/
theorem globR_some_elim {H : Hypersequent} {cIdx offset : Nat} {phi : TenseFormula}
    {ps : List Hypersequent} (hApp : applyRule H (.globR cIdx offset phi) = some ps) :
    Exists fun c => Exists fun s =>
      H[cIdx]? = some c /\ c.seqs[offset]? = some s /\
      MemL (.glob phi) s.rhs /\ Not (hasAnnotation H phi) /\
      ps = globRPremises H cIdx c phi := by
  simp only [applyRule] at hApp
  cases hc : H[cIdx]? with
  | none => rw [hc] at hApp; cases hApp
  | some c =>
    rw [hc] at hApp; dsimp only at hApp
    cases hs : c.seqs[offset]? with
    | none => rw [hs] at hApp; cases hApp
    | some s =>
      rw [hs] at hApp; dsimp only at hApp
      cases hcond : s.rhs.contains (.glob phi) && !(hasAnnotationBool H phi) with
      | false => rw [hcond, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
      | true =>
        rw [hcond, ite_eq_left rfl] at hApp; cases hApp
        have hb := Bool.and_eq_true_iff.mp hcond
        have hnAnn : Not (hasAnnotation H phi) := fun ha => by
          have ht := hasAnnotationBool_iff.mpr ha; simp [ht] at hb
        exact Exists.intro c (Exists.intro s (And.intro rfl (And.intro hs
          (And.intro (List.contains_iff_mem.mp hb.1) (And.intro hnAnn rfl)))))

/-- Decomposition of an applicable `histR` rule instance. -/
theorem histR_some_elim {H : Hypersequent} {cIdx offset : Nat} {phi : TenseFormula}
    {ps : List Hypersequent} (hApp : applyRule H (.histR cIdx offset phi) = some ps) :
    Exists fun c => Exists fun s =>
      H[cIdx]? = some c /\ c.seqs[offset]? = some s /\
      MemL (.hist phi) s.rhs /\ ps = histRPremises H cIdx phi := by
  simp only [applyRule] at hApp
  cases hc : H[cIdx]? with
  | none => rw [hc] at hApp; cases hApp
  | some c =>
    rw [hc] at hApp; dsimp only at hApp
    cases hs : c.seqs[offset]? with
    | none => rw [hs] at hApp; cases hApp
    | some s =>
      rw [hs] at hApp; dsimp only at hApp
      cases hcond : s.rhs.contains (.hist phi) with
      | false => rw [hcond, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
      | true =>
        rw [hcond, ite_eq_left rfl] at hApp; cases hApp
        exact Exists.intro c (Exists.intro s (And.intro rfl (And.intro hs
          (And.intro (List.contains_iff_mem.mp hcond) rfl))))

/-- `WellFormed` preservation across `globRPremises`. -/
private theorem wellFormed_globRPremises {H : Hypersequent} (hwf : WellFormed H)
    {cIdx : Nat} {c : Cell} {phi : TenseFormula}
    (hc : H[cIdx]? = some c) (hnAnn : Not (hasAnnotation H phi)) :
    forall p, MemL p (globRPremises H cIdx c phi) -> WellFormed p := by
  intro p hp
  have hcLt : cIdx + 1 <= H.length := ((List.getElem?_eq_some_iff).mp hc).1
  let newS : Sequent := Sequent.mk [] [phi] [phi]
  have hswf : newS.WellFormed := fun _ hx => hx
  have hnd : NoDup newS.ann := And.intro (fun hm => by cases hm) trivial
  have hann : forall x, MemL x newS.ann -> Not (hasAnnotation H x) := fun x hx => by
    simp only [newS, MemL, List.mem_singleton] at hx; subst hx; exact hnAnn
  have hins : forall cell, cell.seqs = [newS] -> WellFormed (insertCellAt H (cIdx + 1) cell) :=
    fun _ hsq => wellFormed_insertCellAt hwf (cIdx + 1) hcLt hsq hswf hnd hann
  have hbase : forall q, MemL q (if c.isCluster then
        [insertCellAt H (cIdx + 1) (.seq newS),
         insertCellAt H (cIdx + 1) (.cluster newS []),
         appendClusterAt H cIdx newS]
      else [insertCellAt H (cIdx + 1) (.seq newS),
            insertCellAt H (cIdx + 1) (.cluster newS [])]) -> WellFormed q := by
    intro q hq
    cases c with
    | seq sc =>
      have hcf : Not ((Cell.seq sc).isCluster = true) := Bool.false_ne_true
      rw [ite_eq_right hcf] at hq
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
      cases hq with | inl e => subst e; exact hins _ rfl | inr e => subst e; exact hins _ rfl
    | cluster h t =>
      have hct : (Cell.cluster h t).isCluster = true := rfl
      rw [ite_eq_left hct] at hq
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      . exact hins _ rfl
      . exact hins _ rfl
      . exact wellFormed_appendClusterAt hwf newS hc hswf hnd hann
  unfold globRPremises at hp; dsimp only at hp
  cases hN : H[cIdx + 1]? with
  | none => rw [hN] at hp; exact hbase p hp
  | some cn =>
    rw [hN] at hp; dsimp only at hp
    cases List.mem_append.mp hp with
    | inl hb => exact hbase p hb
    | inr ht =>
      have hp4 : WellFormed (mapSeqAt H (cellStart H (cIdx + 1)) (addRhs (.glob phi))) :=
        wellFormed_mapSeqAt_ann_id hwf (cellStart H (cIdx + 1)) _ (fun _ => rfl)
          (fun _ _ hx => List.mem_cons_of_mem _ hx)
      cases hcn : cn.isCluster with
      | true =>
        rw [hcn, ite_eq_left rfl] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht; exact hp4
      | false =>
        rw [hcn, ite_eq_right Bool.false_ne_true] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        cases ht with
        | inl e => subst e; exact hp4
        | inr e =>
          subst e
          refine wellFormed_mapSeqAt hwf (cellStart H (cIdx + 1)) _ ?_ ?_ ?_
          . intro q _ hq psi hpsi; simp only [addAnn, addRhs, MemL, List.mem_cons] at hpsi |-
            cases hpsi with | inl heq => exact Or.inl heq | inr ha => exact Or.inr (hq psi ha)
          . intro q psi _ hpsi; simp only [addAnn, addRhs, MemL, List.mem_cons] at hpsi
            cases hpsi with | inl heq => subst heq; exact Or.inr hnAnn | inr ha => exact Or.inl ha
          . intro q hpos hndq
            exact And.intro (fun hm => hnAnn (Exists.intro _ (Exists.intro q (And.intro hpos hm)))) hndq

/-- `WellFormed` preservation across `histRPremises`. -/
private theorem wellFormed_histRPremises {H : Hypersequent} (hwf : WellFormed H)
    {cIdx : Nat} {c : Cell} (phi : TenseFormula) (hc : H[cIdx]? = some c) :
    forall p, MemL p (histRPremises H cIdx phi) -> WellFormed p := by
  intro p hp
  have hcLt : cIdx <= H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hc).1
  let newS : Sequent := Sequent.mk [.hist phi] [phi] []
  have hswf : newS.WellFormed := fun _ hx => by simp [newS, MemL] at hx
  have hnd : NoDup newS.ann := trivial
  have hann : forall x, MemL x newS.ann -> Not (hasAnnotation H x) := fun _ hx => by simp [newS, MemL] at hx
  have hp1 : forall i, i <= H.length -> WellFormed (insertCellAt H i (.seq newS)) := fun i hi =>
    wellFormed_insertCellAt hwf i hi rfl hswf hnd hann
  unfold histRPremises at hp
  cases cIdx with
  | zero =>
    dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hp1 0 (Nat.zero_le _)
  | succ k =>
    dsimp only at hp
    cases hk : H[k]? with
    | none =>
      rw [hk] at hp; dsimp only at hp
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hp1 (k + 1) hcLt
    | some cp =>
      rw [hk] at hp; dsimp only at hp
      have hmR : forall f : Sequent -> Sequent, (forall s, (f s).ann = s.ann) ->
          (forall s x, MemL x s.rhs -> MemL x (f s).rhs) -> WellFormed (mapSeqAt H (cellStart H k) f) :=
        fun f ha hr => wellFormed_mapSeqAt_ann_id hwf (cellStart H k) f ha hr
      cases hcp : cp.isCluster with
      | true =>
        rw [hcp, ite_eq_left rfl] at hp
        simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        cases hp with
        | inl e => subst e; exact hp1 (k + 1) hcLt
        | inr e => subst e; exact hmR _ (fun _ => rfl) (fun _ _ hx => List.mem_cons_of_mem _ hx)
      | false =>
        rw [hcp, ite_eq_right Bool.false_ne_true] at hp
        simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        . exact hp1 (k + 1) hcLt
        . exact hmR _ (fun _ => rfl) (fun _ _ hx => List.mem_cons_of_mem _ hx)
        . exact hmR _ (fun _ => rfl) (fun _ _ hx => List.mem_cons_of_mem _ hx)

/-- Every rule of `HK_t L_l.3` preserves hypersequent well-formedness. -/
theorem applyRule_preserves_wellFormed {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (hwf : WellFormed H) (hApp : applyRule H r = some ps) :
    forall p, MemL p ps -> WellFormed p := by
  intro p hp
  cases r with
  | globR cIdx offset phi =>
    cases globR_some_elim hApp with
    | intro c h1 =>
      cases h1 with
      | intro s h2 =>
        have hps := h2.2.2.2.2; subst hps
        exact wellFormed_globRPremises hwf h2.1 h2.2.2.2.1 p hp
  | histR cIdx offset phi =>
    cases histR_some_elim hApp with
    | intro c h1 =>
      cases h1 with
      | intro s h2 =>
        have hps := h2.2.2.2; subst hps
        exact wellFormed_histRPremises hwf phi h2.1 p hp
  | ax _ _ | bot _ | impL _ _ _ | impR _ _ _ | globL _ _ _ | globClL _ _
  | histL _ _ _ | histClL _ _ | annG _ _ _ | annGCl _ _ | annGBar _ _ _ =>
    simp only [applyRule] at hApp; repeat (split at hApp) <;> try cases hApp
    all_goals first
      | (simp [MemL] at hp; done)
      | (simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp;
         exact wellFormed_mapSeqAt_ann_id hwf _ _ (fun _ => rfl) (fun _ _ hx => hx))
      | (simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp;
         exact wellFormed_mapSeqAt_ann_id hwf _ _ (fun _ => rfl)
           (fun _ _ hx => List.mem_cons_of_mem _ hx))
      | (simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp;
         cases hp with
         | inl e =>
           subst e
           exact wellFormed_mapSeqAt_ann_id hwf _ _ (fun _ => rfl)
             (fun _ _ hx => List.mem_cons_of_mem _ hx)
         | inr e =>
           subst e
           exact wellFormed_mapSeqAt_ann_id hwf _ _ (fun _ => rfl) (fun _ _ hx => hx))

/-! ## Section 3: Ordinal Soundness (Proposition 3.10 and Bounded Soundness Prop 4.2) -/

/-- Default head sequent of any cell. -/
private def cellHead (c : Cell) : Sequent :=
  match c with
  | .seq s => s
  | .cluster h _ => h

private theorem cellHead_getElem (c : Cell) : c.seqs[0]? = some (cellHead c) := by
  cases c <;> rfl

/-- `entryAt H j = some e` implies `j < len H`. -/
private theorem lt_len_of_entryAt {H : Hypersequent} {j : Nat} {e : Prod Nat (Prod Bool Sequent)}
    (he : entryAt H j = some e) : j < len H := by
  unfold entryAt flatEntries at he; unfold len flatEntries
  exact ((List.getElem?_eq_some_iff).mp he).1

/-- `j < len H` yields some `entryAt H j`. -/
private theorem entryAt_of_lt_len {H : Hypersequent} {j : Nat} (hj : j < len H) :
    Exists fun e => entryAt H j = some e := by
  unfold len flatEntries at hj; unfold entryAt flatEntries
  cases h : (flatEntriesAux 0 H)[j]? with
  | none => exact False.elim (Nat.not_le_of_lt hj (List.getElem?_eq_none_iff.mp h))
  | some e => exact Exists.intro e rfl

/-- Every entry in `flatEntriesAux c0 H` has cell index `>= c0`. -/
private theorem flatEntriesAux_fst_ge (c0 j : Nat) (H : Hypersequent) {e : Prod Nat (Prod Bool Sequent)}
    (he : (flatEntriesAux c0 H)[j]? = some e) : c0 <= e.1 := by
  induction H generalizing c0 j with
  | nil => simp [flatEntriesAux] at he
  | cons c cs ih =>
    simp only [flatEntriesAux, List.getElem?_append] at he
    cases (inferInstance : Decidable (j < (c.seqs.map fun s => (c0, c.isCluster, s)).length)) with
    | isTrue hj =>
      rw [ite_eq_left hj] at he; simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      cases he with | intro _ hs => rw [hs.2.symm]; exact Nat.le_refl _
    | isFalse hj =>
      rw [ite_eq_right hj] at he
      exact Nat.le_trans (Nat.le_succ _) (ih (c0 + 1) (j - _) he)

/-- Auxiliary index-vs-cell bound for `flatEntriesAux`. -/
private theorem flatEntriesAux_cell_bounds (c0 cIdx j : Nat) (H : Hypersequent)
    {e : Prod Nat (Prod Bool Sequent)} (he : (flatEntriesAux c0 H)[j]? = some e) :
    j < len (H.take cIdx) <-> e.1 < c0 + cIdx := by
  induction H generalizing c0 cIdx j with
  | nil => simp [flatEntriesAux] at he
  | cons c cs ih =>
    cases cIdx with
    | zero =>
      simp only [len, flatEntries, List.take_zero, flatEntriesAux, List.length_nil, Nat.add_zero]
      have hge := flatEntriesAux_fst_ge c0 j (c :: cs) he
      exact Iff.intro (fun hlt => False.elim (Nat.not_lt_zero j hlt))
        (fun hlt => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge hlt)))
    | succ m =>
      simp only [len, flatEntries, List.take_succ_cons, flatEntriesAux, List.length_append,
        List.length_map] at he |-
      have hln := length_flatEntriesAux_indep 1 0 (cs.take m)
      have hMapLen : (c.seqs.map (fun s => (c0, c.isCluster, s))).length = c.seqs.length := by simp
      rw [List.getElem?_append] at he
      cases (inferInstance : Decidable (j < c.seqs.length)) with
      | isTrue hj =>
        have hj' : j < (c.seqs.map (fun s => (c0, c.isCluster, s))).length := by rw [hMapLen]; exact hj
        rw [ite_eq_left hj'] at he; simp only [List.getElem?_map, Option.map_eq_some_iff] at he
        cases he with | intro _ hs =>
        have hf : e.1 = c0 := by rw [hs.2.symm]
        rw [hf]
        exact Iff.intro (fun _ => Nat.lt_add_of_pos_right (Nat.zero_lt_succ m))
          (fun _ => Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      | isFalse hj =>
        have hj' : Not (j < (c.seqs.map (fun s => (c0, c.isCluster, s))).length) := by
          rw [hMapLen]; exact hj
        rw [ite_eq_right hj', hMapLen] at he
        have ihb := ih (c0 + 1) m (j - c.seqs.length) he
        have hsum : (c0 + 1) + m = c0 + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
        have hlenEq : (flatEntriesAux 0 (cs.take m)).length = len (cs.take m) := rfl
        have hle : c.seqs.length <= j := Nat.le_of_not_lt hj
        have hjlt : (j < c.seqs.length + len (cs.take m)) <-> (j - c.seqs.length < len (cs.take m)) := by
          refine Iff.intro (fun hlt => ?_) (fun hlt => ?_)
          . exact Nat.sub_lt_left_of_lt_add hle hlt
          . rw [(Nat.sub_add_cancel hle).symm, Nat.add_comm _ c.seqs.length]
            exact Nat.add_lt_add_left hlt c.seqs.length
        rw [hln, hlenEq, hjlt, ihb, hsum]

/-- Entry index `j < cellStart H cIdx` iff entry cell index `< cIdx`. -/
private theorem entryAt_lt_cellStart_iff {H : Hypersequent} {cIdx j : Nat}
    {e : Prod Nat (Prod Bool Sequent)} (he : entryAt H j = some e) :
    j < cellStart H cIdx <-> e.1 < cIdx := by
  rw [cellStart_eq_len_take]; simpa using flatEntriesAux_cell_bounds 0 cIdx j H he

/-- Two entries in the same cell share `isCluster`, and agree on position when non-cluster. -/
private theorem entryAt_same_cell_props {H : Hypersequent} {i j : Nat} {ei ej : Prod Nat (Prod Bool Sequent)}
    (hi : entryAt H i = some ei) (hj : entryAt H j = some ej) (heq : ei.1 = ej.1) :
    ei.2.1 = ej.2.1 /\ (ei.2.1 = false -> i = j) := by
  have aux : forall (c0 a b : Nat) (xs : Hypersequent) {ea eb : Prod Nat (Prod Bool Sequent)},
      (flatEntriesAux c0 xs)[a]? = some ea -> (flatEntriesAux c0 xs)[b]? = some eb ->
      ea.1 = eb.1 -> ea.2.1 = eb.2.1 /\ (ea.2.1 = false -> a = b) := by
    intro c0 a b xs ea eb ha hb hab
    induction xs generalizing c0 a b with
    | nil => simp [flatEntriesAux] at ha
    | cons c cs ih =>
      simp only [flatEntriesAux, List.getElem?_append] at ha hb
      have hlen : (c.seqs.map fun s => (c0, c.isCluster, s)).length = c.seqs.length := by simp
      cases (inferInstance : Decidable (a < c.seqs.length)) with
      | isTrue haL =>
        have haL' : a < (c.seqs.map fun s => (c0, c.isCluster, s)).length := by rw [hlen]; exact haL
        rw [ite_eq_left haL'] at ha; simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
        cases ha with | intro _ hsa =>
        have eaf : ea.1 = c0 := by rw [hsa.2.symm]
        have eac : ea.2.1 = c.isCluster := by rw [hsa.2.symm]
        cases (inferInstance : Decidable (b < c.seqs.length)) with
        | isTrue hbL =>
          have hbL' : b < (c.seqs.map fun s => (c0, c.isCluster, s)).length := by rw [hlen]; exact hbL
          rw [ite_eq_left hbL'] at hb; simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
          cases hb with | intro _ hsb =>
          refine And.intro (by rw [eac, hsb.2.symm]) (fun hnf => ?_)
          rw [eac] at hnf
          cases c with
          | cluster _ _ => cases hnf
          | seq _ =>
            simp only [Cell.seqs, List.length_singleton] at haL hbL
            exact (Nat.lt_one_iff.mp haL).trans (Nat.lt_one_iff.mp hbL).symm
        | isFalse hbL =>
          have hbL' : Not (b < (c.seqs.map fun s => (c0, c.isCluster, s)).length) := by
            rw [hlen]; exact hbL
          rw [ite_eq_right hbL'] at hb
          have hge := flatEntriesAux_fst_ge (c0 + 1) _ cs hb
          rw [hab.symm, eaf] at hge
          exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self c0))
      | isFalse haL =>
        have haL' : Not (a < (c.seqs.map fun s => (c0, c.isCluster, s)).length) := by
          rw [hlen]; exact haL
        rw [ite_eq_right haL'] at ha
        cases (inferInstance : Decidable (b < c.seqs.length)) with
        | isTrue hbL =>
          have hbL' : b < (c.seqs.map fun s => (c0, c.isCluster, s)).length := by rw [hlen]; exact hbL
          rw [ite_eq_left hbL'] at hb; simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
          cases hb with | intro _ hsb =>
          have ebf : eb.1 = c0 := by rw [hsb.2.symm]
          have hge := flatEntriesAux_fst_ge (c0 + 1) _ cs ha
          rw [hab, ebf] at hge
          exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self c0))
        | isFalse hbL =>
          have hbL' : Not (b < (c.seqs.map fun s => (c0, c.isCluster, s)).length) := by
            rw [hlen]; exact hbL
          rw [ite_eq_right hbL'] at hb
          have r := ih (c0 + 1) (a - (c.seqs.map fun s => (c0, c.isCluster, s)).length)
            (b - (c.seqs.map fun s => (c0, c.isCluster, s)).length) ha hb
          refine And.intro r.1 (fun hnf => ?_)
          have h1 : (c.seqs.map fun s => (c0, c.isCluster, s)).length <= a := by
            rw [hlen]; exact Nat.le_of_not_lt haL
          have h2 : (c.seqs.map fun s => (c0, c.isCluster, s)).length <= b := by
            rw [hlen]; exact Nat.le_of_not_lt hbL
          rw [(Nat.sub_add_cancel h1).symm, (Nat.sub_add_cancel h2).symm, r.2 hnf]
  exact aux 0 i j H hi hj heq

/-- Transfer `Embedding` across `mapSeqAt`. -/
private def embedding_mapSeqAt {alpha : Type} {F : WellOrderFrame alpha} {H : Hypersequent}
    (E : Embedding H F) (pos : Nat) (f : Sequent -> Sequent) : Embedding (mapSeqAt H pos f) F where
  mu := E.mu
  nonempty := fun i hi => E.nonempty i (by rw [(len_mapSeqAt H pos f).symm]; exact hi)
  mono_strict := fun i j hij => E.mono_strict i j ((relPos_mapSeqAt H pos i j f).2.1.mp hij)
  eq_cluster := fun i j hij => E.eq_cluster i j ((relPos_mapSeqAt H pos i j f).2.2.mp hij)
  cluster_iff_limit := fun i hi => by
    rw [isClusterAt_mapSeqAt]; exact E.cluster_iff_limit i (by rw [(len_mapSeqAt H pos f).symm]; exact hi)

/-- Shared entry decomposition for spliced hypersequents. -/
private theorem splice_entry_split {H H' : Hypersequent} {k thresh newC delta : Nat}
    {newIsCl : Bool} {newS : Sequent}
    (hEntry : forall j, entryAt H' j =
      if j < k then entryAt H j
      else if j = k then some (newC, newIsCl, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + delta, e.2.1, e.2.2)))
    (hOrigLt : forall j e, entryAt H j = some e -> (j < k <-> e.1 < thresh))
    {p : Nat} {ep : Prod Nat (Prod Bool Sequent)} (hp : entryAt H' p = some ep) :
    (p < k /\ entryAt H p = some ep /\ ep.1 < thresh) \/
    (p = k /\ ep = (newC, newIsCl, newS)) \/
    (k < p /\ Exists fun e0 => entryAt H (p - 1) = some e0 /\
      thresh <= e0.1 /\ ep = (e0.1 + delta, e0.2.1, e0.2.2)) := by
  rw [hEntry p] at hp
  cases (inferInstance : Decidable (p < k)) with
  | isTrue h => rw [ite_eq_left h] at hp; exact Or.inl (And.intro h (And.intro hp ((hOrigLt p ep hp).mp h)))
  | isFalse h =>
    rw [ite_eq_right h] at hp
    cases (inferInstance : Decidable (p = k)) with
    | isTrue heq => rw [ite_eq_left heq] at hp; cases hp; exact Or.inr (Or.inl (And.intro heq rfl))
    | isFalse hne =>
      rw [ite_eq_right hne] at hp; simp only [Option.map_eq_some_iff] at hp
      cases hp with | intro e0 he0 =>
      have hgt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e => hne e.symm)
      have hk0 : Not (p - 1 < k) := Nat.not_lt_of_le (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt))
      have hth : thresh <= e0.1 := Nat.le_of_not_lt (fun hlt => hk0 ((hOrigLt _ _ he0.1).mpr hlt))
      exact Or.inr (Or.inr (And.intro hgt (Exists.intro e0 (And.intro he0.1 (And.intro hth he0.2.symm)))))

/-- Shared splice embedding constructor covering both `insertCellAt` and `appendClusterAt`. -/
private def embedding_splice {alpha : Type} {F : WellOrderFrame alpha} {H H' : Hypersequent}
    (E : Embedding H F) (k thresh newC delta : Nat) (newIsCl : Bool) (newS : Sequent)
    (hEntry : forall j, entryAt H' j =
      if j < k then entryAt H j
      else if j = k then some (newC, newIsCl, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + delta, e.2.1, e.2.2)))
    (hOrigLt : forall j e, entryAt H j = some e -> (j < k <-> e.1 < thresh))
    (hLeftLe : forall j e, entryAt H j = some e -> j < k -> e.1 <= newC)
    (hRightGt : forall j e, entryAt H j = some e -> k <= j -> newC < e.1 + delta)
    (muNew : InitSeg F) (hneNew : segNonempty muNew)
    (hlimNew : newIsCl = true <-> segIsLimit F muNew)
    (hLeftLt : forall i e, entryAt H i = some e -> i < k -> e.1 < newC -> segLt (E.mu i) muNew)
    (hLeftEq : forall i e, entryAt H i = some e -> i < k -> e.1 = newC ->
      newIsCl = true /\ E.mu i = muNew)
    (hRightSegLt : forall i e, entryAt H i = some e -> k <= i -> segLt muNew (E.mu i)) :
    Embedding H' F where
  mu := fun j => if j < k then E.mu j else if j = k then muNew else E.mu (j - 1)
  nonempty := fun j hj => by
    cases entryAt_of_lt_len hj with | intro e he =>
    rcases splice_entry_split hEntry hOrigLt he with h1 | h2 | h3
    . rw [ite_eq_left h1.1]; exact E.nonempty j (lt_len_of_entryAt h1.2.1)
    . rw [ite_eq_right (fun hlt => Nat.ne_of_lt hlt h2.1), ite_eq_left h2.1]; exact hneNew
    . cases h3.2 with | intro e0 he0 =>
      rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt h3.1)), ite_eq_right (Nat.ne_of_gt h3.1)]
      exact E.nonempty (j - 1) (lt_len_of_entryAt he0.1)
  mono_strict := fun i j hij => by
    unfold StrictRelPos strictRelPosBool at hij
    cases hi' : entryAt H' i with
    | none => rw [hi'] at hij; cases hij
    | some ei =>
      cases hj' : entryAt H' j with
      | none => rw [hi', hj'] at hij; cases hij
      | some ej =>
        rw [hi', hj'] at hij; simp only [decide_eq_true_eq] at hij
        rcases splice_entry_split hEntry hOrigLt hi' with hi | hi | hi <;>
          rcases splice_entry_split hEntry hOrigLt hj' with hj | hj | hj
        . rw [ite_eq_left hi.1, ite_eq_left hj.1]
          exact E.mono_strict i j (by unfold StrictRelPos strictRelPosBool; rw [hi.2.1, hj.2.1]; simpa using hij)
        . rw [ite_eq_left hi.1, ite_eq_right (fun hlt => Nat.ne_of_lt hlt hj.1), ite_eq_left hj.1]
          rw [hj.2] at hij; exact hLeftLt i ei hi.2.1 hi.1 hij
        . cases hj.2 with | intro ej0 hej0 =>
          rw [ite_eq_left hi.1, ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hj.1)),
            ite_eq_right (Nat.ne_of_gt hj.1)]
          exact E.mono_strict i (j - 1) (by
            unfold StrictRelPos strictRelPosBool; rw [hi.2.1, hej0.1]
            simpa using Nat.lt_of_lt_of_le hi.2.2 hej0.2.1)
        . rw [hi.2] at hij; exact False.elim (Nat.not_le_of_lt hij (hLeftLe j ej hj.2.1 hj.1))
        . rw [hi.2, hj.2] at hij; exact False.elim (Nat.lt_irrefl _ hij)
        . cases hj.2 with | intro ej0 hej0 =>
          rw [ite_eq_right (fun hlt => Nat.ne_of_lt hlt hi.1), ite_eq_left hi.1,
            ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hj.1)), ite_eq_right (Nat.ne_of_gt hj.1)]
          exact hRightSegLt (j - 1) ej0 hej0.1 (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hj.1))
        . cases hi.2 with | intro ei0 hei0 =>
          rw [hei0.2.2] at hij
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
            (Nat.le_trans hei0.2.1 (Nat.le_add_right _ _)) (Nat.lt_trans hij hj.2.2)))
        . cases hi.2 with | intro ei0 hei0 =>
          rw [hei0.2.2, hj.2] at hij
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans
            (hRightGt (i - 1) ei0 hei0.1 (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi.1))) hij))
        . cases hi.2 with | intro ei0 hei0 => cases hj.2 with | intro ej0 hej0 =>
          rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hi.1)), ite_eq_right (Nat.ne_of_gt hi.1),
            ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hj.1)), ite_eq_right (Nat.ne_of_gt hj.1)]
          rw [hei0.2.2, hej0.2.2] at hij
          exact E.mono_strict (i - 1) (j - 1) (by
            unfold StrictRelPos strictRelPosBool; rw [hei0.1, hej0.1]
            simpa using Nat.lt_of_add_lt_add_right hij)
  eq_cluster := fun i j hij => by
    unfold SameClusterPos sameClusterPosBool at hij
    cases hi' : entryAt H' i with
    | none => rw [hi'] at hij; cases hij
    | some ei =>
      cases hj' : entryAt H' j with
      | none => rw [hi', hj'] at hij; cases hij
      | some ej =>
        rw [hi', hj'] at hij; simp only [Bool.and_eq_true, beq_iff_eq] at hij
        rcases splice_entry_split hEntry hOrigLt hi' with hi | hi | hi <;>
          rcases splice_entry_split hEntry hOrigLt hj' with hj | hj | hj
        . rw [ite_eq_left hi.1, ite_eq_left hj.1]
          exact E.eq_cluster i j (by
            unfold SameClusterPos sameClusterPosBool; rw [hi.2.1, hj.2.1]; simp [hij.1, hij.2])
        . rw [ite_eq_left hi.1, ite_eq_right (fun hlt => Nat.ne_of_lt hlt hj.1), ite_eq_left hj.1]
          rw [hj.2] at hij; exact (hLeftEq i ei hi.2.1 hi.1 hij.1).2
        . cases hj.2 with | intro ej0 hej0 =>
          rw [hej0.2.2] at hij
          exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi.2.2
            (Nat.le_trans hej0.2.1 (Nat.le_add_right _ _))) hij.1)
        . rw [ite_eq_right (fun hlt => Nat.ne_of_lt hlt hi.1), ite_eq_left hi.1, ite_eq_left hj.1]
          rw [hi.2] at hij; exact (hLeftEq j ej hj.2.1 hj.1 hij.1.symm).2.symm
        . rw [ite_eq_right (fun hlt => Nat.ne_of_lt hlt hi.1), ite_eq_left hi.1,
            ite_eq_right (fun hlt => Nat.ne_of_lt hlt hj.1), ite_eq_left hj.1]
        . cases hj.2 with | intro ej0 hej0 =>
          rw [hi.2, hej0.2.2] at hij
          exact False.elim (Nat.ne_of_lt (hRightGt (j - 1) ej0 hej0.1
            (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hj.1))) hij.1)
        . cases hi.2 with | intro ei0 hei0 =>
          rw [hei0.2.2] at hij
          exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj.2.2
            (Nat.le_trans hei0.2.1 (Nat.le_add_right _ _))) hij.1.symm)
        . cases hi.2 with | intro ei0 hei0 =>
          rw [hei0.2.2, hj.2] at hij
          exact False.elim (Nat.ne_of_lt (hRightGt (i - 1) ei0 hei0.1
            (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi.1))) hij.1.symm)
        . cases hi.2 with | intro ei0 hei0 => cases hj.2 with | intro ej0 hej0 =>
          rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hi.1)), ite_eq_right (Nat.ne_of_gt hi.1),
            ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hj.1)), ite_eq_right (Nat.ne_of_gt hj.1)]
          rw [hei0.2.2, hej0.2.2] at hij; dsimp only at hij
          exact E.eq_cluster (i - 1) (j - 1) (by
            unfold SameClusterPos sameClusterPosBool; rw [hei0.1, hej0.1]
            simp [Nat.add_right_cancel hij.1, hij.2])
  cluster_iff_limit := fun i hi => by
    cases entryAt_of_lt_len hi with | intro _ he =>
    unfold isClusterAt; rw [hEntry i] at he |-
    cases (inferInstance : Decidable (i < k)) with
    | isTrue hik => simp only [ite_eq_left hik] at he |-; exact E.cluster_iff_limit i (lt_len_of_entryAt he)
    | isFalse hik =>
      simp only [ite_eq_right hik] at he |-
      cases (inferInstance : Decidable (i = k)) with
      | isTrue hie => simp only [ite_eq_left hie, Option.map_some, Option.getD_some]; exact hlimNew
      | isFalse hin =>
        simp only [ite_eq_right hin] at he |-
        cases h0 : entryAt H (i - 1) with
        | none => rw [h0] at he; cases he
        | some _ =>
          have hcl := E.cluster_iff_limit (i - 1) (lt_len_of_entryAt h0)
          unfold isClusterAt at hcl; rw [h0] at hcl; simpa using hcl

/-- Extend `Embedding` across `insertCellAt H cIdx newCell`. -/
private def embedding_insertCellAt {alpha : Type} {F : WellOrderFrame alpha} {H : Hypersequent}
    (E : Embedding H F) {cIdx : Nat} {newCell : Cell} {newS : Sequent}
    (hc : cIdx <= H.length) (hseqs : newCell.seqs = [newS])
    (muNew : InitSeg F) (hne : segNonempty muNew)
    (hlim : newCell.isCluster = true <-> segIsLimit F muNew)
    (hltL : forall i e, entryAt H i = some e -> e.1 < cIdx -> segLt (E.mu i) muNew)
    (hltR : forall i e, entryAt H i = some e -> cIdx <= e.1 -> segLt muNew (E.mu i)) :
    Embedding (insertCellAt H cIdx newCell) F :=
  embedding_splice E (cellStart H cIdx) cIdx cIdx 1 newCell.isCluster newS
    (entryAt_insertCellAt hc hseqs)
    (fun _ _ he => entryAt_lt_cellStart_iff he)
    (fun _ _ hj hlt => Nat.le_of_lt ((entryAt_lt_cellStart_iff hj).mp hlt))
    (fun _ _ hj hge => Nat.lt_succ_of_le (Nat.le_of_not_lt (fun hlt =>
      Nat.not_lt_of_le hge ((entryAt_lt_cellStart_iff hj).mpr hlt))))
    muNew hne hlim
    (fun i e hi hik _ => hltL i e hi ((entryAt_lt_cellStart_iff hi).mp hik))
    (fun _ _ hi hik heq => False.elim (Nat.ne_of_lt ((entryAt_lt_cellStart_iff hi).mp hik) heq))
    (fun i e hi hge => hltR i e hi (Nat.le_of_not_lt (fun hlt =>
      Nat.not_lt_of_le hge ((entryAt_lt_cellStart_iff hi).mpr hlt))))

/-- Extend `Embedding` across `appendClusterAt H cIdx newS`. -/
private def embedding_appendClusterAt {alpha : Type} {F : WellOrderFrame alpha} {H : Hypersequent}
    (E : Embedding H F) {cIdx : Nat} {h : Sequent} {t : List Sequent}
    (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t)) :
    Embedding (appendClusterAt H cIdx newS) F :=
  let hcHead : entryAt H (cellStart H cIdx) = some (cIdx, true, h) := by
    have h0 := entryAt_cellStart_add hc (cellHead_getElem (.cluster h t))
    rw [Nat.add_zero] at h0; exact h0
  embedding_splice E (cellStart H (cIdx + 1)) (cIdx + 1) cIdx 0 true newS
    (fun j => by rw [entryAt_appendClusterAt newS hc j]; cases entryAt H (j - 1) <;> simp)
    (fun _ _ he => entryAt_lt_cellStart_iff he)
    (fun _ _ hj hlt => Nat.le_of_lt_succ ((entryAt_lt_cellStart_iff hj).mp hlt))
    (fun _ _ hj hge => Nat.lt_of_not_ge (fun hle =>
      Nat.not_lt_of_le hge ((entryAt_lt_cellStart_iff hj).mpr (Nat.lt_succ_of_le hle))))
    (E.mu (cellStart H cIdx)) (E.nonempty _ (lt_len_of_entryAt hcHead))
    (by
      have hcl := E.cluster_iff_limit (cellStart H cIdx) (lt_len_of_entryAt hcHead)
      unfold isClusterAt at hcl; rw [hcHead] at hcl; simpa using hcl)
    (fun i _ hi _ hlt => E.mono_strict i (cellStart H cIdx) (by
      unfold StrictRelPos strictRelPosBool; rw [hi, hcHead]; simpa using hlt))
    (fun i _ hi _ heq => And.intro rfl (E.eq_cluster i (cellStart H cIdx) (by
      unfold SameClusterPos sameClusterPosBool; rw [hi, hcHead]
      have hp := (entryAt_same_cell_props hi hcHead heq).1
      simp [heq, hp])))
    (fun i e hi hge => E.mono_strict (cellStart H cIdx) i (by
      unfold StrictRelPos strictRelPosBool; rw [hcHead, hi]
      have hgt : cIdx < e.1 := Nat.lt_of_not_ge (fun hle =>
        Nat.not_lt_of_le hge ((entryAt_lt_cellStart_iff hi).mpr (Nat.lt_succ_of_le hle)))
      simpa using hgt))

/-- Downward closure of an initial segment under a non-strict order bound. -/
private theorem seg_down_le {alpha : Type} {F : WellOrderFrame alpha}
    (s : InitSeg F) {a b : alpha} (hle : F.le a b) (hb : s.mem b) : s.mem a := by
  cases hle with
  | inl hlt => exact s.down hlt hb
  | inr he => rw [he]; exact hb

private theorem segLt_of_le_lt {alpha : Type} {F : WellOrderFrame alpha} {a b c : InitSeg F}
    (hab : segLe a b) (hbc : segLt b c) : segLt a c := by
  cases hbc with | intro x hx => exact Exists.intro x (And.intro hx.1 (fun hax => hx.2 (hab x hax)))

private theorem segLt_of_lt_le {alpha : Type} {F : WellOrderFrame alpha} {a b c : InitSeg F}
    (hab : segLt a b) (hbc : segLe b c) : segLt a c := by
  cases hab with | intro x hx => exact Exists.intro x (And.intro (hbc x hx.1) hx.2)

private theorem embedding_segLe_of_cell_le {alpha : Type} {F : WellOrderFrame alpha}
    {H : Hypersequent} (E : Embedding H F) {i j : Nat} {ei ej : Prod Nat (Prod Bool Sequent)}
    (hi : entryAt H i = some ei) (hj : entryAt H j = some ej) (hle : ei.1 <= ej.1) :
    segLe (E.mu i) (E.mu j) := by
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt =>
    exact segLe_of_segLt (E.mono_strict i j (by unfold StrictRelPos strictRelPosBool; rw [hi, hj]; simpa using hlt))
  | inr heq =>
    have hEq : E.mu i = E.mu j := by
      cases hcl : ei.2.1 with
      | true =>
        exact E.eq_cluster i j (by unfold SameClusterPos sameClusterPosBool; rw [hi, hj]; simp [heq, hcl])
      | false => rw [(entryAt_same_cell_props hi hj heq).2 hcl]
    intro x hx; rw [hEq.symm]; exact hx

private theorem cofinal_or {alpha : Type} {F : WellOrderFrame alpha} (s : InitSeg F)
    (P1 P2 : alpha -> Prop)
    (h : forall beta, s.mem beta -> Exists fun gamma => F.le beta gamma /\ s.mem gamma /\ (P1 gamma \/ P2 gamma)) :
    (forall beta, s.mem beta -> Exists fun gamma => F.le beta gamma /\ s.mem gamma /\ P1 gamma) \/
    (forall beta, s.mem beta -> Exists fun gamma => F.le beta gamma /\ s.mem gamma /\ P2 gamma) := by
  cases Classical.em (forall beta, s.mem beta ->
      Exists fun gamma => F.le beta gamma /\ s.mem gamma /\ P1 gamma) with
  | inl h1 => exact Or.inl h1
  | inr hn1 =>
    refine Or.inr (fun beta hbeta => ?_)
    have hex0 : Exists fun b0 => s.mem b0 /\ Not (Exists fun g => F.le b0 g /\ s.mem g /\ P1 g) :=
      Classical.byContradiction fun hnx => hn1 fun b hb =>
        Classical.byContradiction fun hnb => hnx (Exists.intro b (And.intro hb hnb))
    cases hex0 with | intro b0 hb0 =>
    have hmax : Exists fun bm => s.mem bm /\ F.le beta bm /\ F.le b0 bm := by
      cases F.lt_trich beta b0 with
      | inl hlt => exact Exists.intro b0 (And.intro hb0.1 (And.intro (Or.inl hlt) (F.le_refl b0)))
      | inr hr => cases hr with
        | inl heq => rw [heq]; exact Exists.intro b0 (And.intro hb0.1 (And.intro (F.le_refl _) (F.le_refl _)))
        | inr hgt => exact Exists.intro beta (And.intro hbeta (And.intro (F.le_refl _) (Or.inl hgt)))
    cases hmax with | intro bm hbm =>
    cases h bm hbm.1 with | intro g hg =>
    cases hg.2.2 with
    | inl hp1 =>
      exact False.elim (hb0.2 (Exists.intro g (And.intro (F.le_trans hbm.2.2 hg.1) (And.intro hg.2.1 hp1))))
    | inr hp2 =>
      exact Exists.intro g (And.intro (F.le_trans hbm.2.1 hg.1) (And.intro hg.2.1 hp2))

private theorem seqAt_lt {H : Hypersequent} {i : Nat} {si : Sequent} (hi : seqAt H i = some si) : i < len H := by
  unfold seqAt at hi; cases he : entryAt H i <;> simp [he] at hi; exact lt_len_of_entryAt he

private theorem not_eval_glob_witness {alpha : Type} {M : Model alpha} {g : alpha} {phi : TenseFormula}
    (hng : Not (eval M g (.glob phi))) : Exists fun y => M.frame.lt g y /\ Not (eval M y phi) :=
  Classical.byContradiction fun h => hng fun y hy => Classical.byContradiction fun hny =>
    h (Exists.intro y (And.intro hy hny))

private theorem not_eval_hist_witness {alpha : Type} {M : Model alpha} {g : alpha} {phi : TenseFormula}
    (hnh : Not (eval M g (.hist phi))) : Exists fun y => M.frame.lt y g /\ Not (eval M y phi) :=
  Classical.byContradiction fun h => hnh fun y hy => Classical.byContradiction fun hny =>
    h (Exists.intro y (And.intro hy hny))

private theorem not_sat_addLhs {alpha : Type} {M : Model alpha} {g : alpha} {s : Sequent} {f : TenseFormula}
    (hns : Not (satSequent M g s)) (hf : eval M g f) : Not (satSequent M g (addLhs f s)) := by
  have hs := (not_satSequent_iff M g s).mp hns
  refine (not_satSequent_iff M g _).mpr (And.intro (fun x hx => ?_) hs.2)
  cases List.mem_cons.mp hx with | inl e => subst e; exact hf | inr h0 => exact hs.1 x h0

private theorem not_sat_addLhs2 {alpha : Type} {M : Model alpha} {g : alpha} {s : Sequent}
    {f1 f2 : TenseFormula} (hns : Not (satSequent M g s)) (h1 : eval M g f1) (h2 : eval M g f2) :
    Not (satSequent M g (addLhs f1 (addLhs f2 s))) :=
  not_sat_addLhs (not_sat_addLhs hns h2) h1

private theorem not_sat_addRhs {alpha : Type} {M : Model alpha} {g : alpha} {s : Sequent} {f : TenseFormula}
    (hns : Not (satSequent M g s)) (hf : Not (eval M g f)) : Not (satSequent M g (addRhs f s)) := by
  have hs := (not_satSequent_iff M g s).mp hns
  refine (not_satSequent_iff M g _).mpr (And.intro hs.1 (fun x hx => ?_))
  cases List.mem_cons.mp hx with | inl e => subst e; exact hf | inr h0 => exact hs.2 x h0

private theorem not_sat_addAnn {alpha : Type} {M : Model alpha} {g : alpha} {s : Sequent} {f : TenseFormula}
    (hns : Not (satSequent M g s)) : Not (satSequent M g (addAnn f s)) := by
  have hs := (not_satSequent_iff M g s).mp hns
  exact (not_satSequent_iff M g _).mpr (And.intro hs.1 hs.2)

private theorem isCounterModel_mapSeqAt {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) {pos : Nat} {s0 : Sequent}
    (hs0 : seqAt H pos = some s0) (f : Sequent -> Sequent)
    (hann : forall phi w, MemL phi (f s0).ann -> Not (eval M w phi) -> (E.mu pos).mem w)
    (hfal : forall beta, (E.mu pos).mem beta ->
      Exists fun gamma => M.frame.le beta gamma /\ (E.mu pos).mem gamma /\ Not (satSequent M gamma (f s0))) :
    IsCounterModelOf M (mapSeqAt H pos f) (embedding_mapSeqAt E pos f) := by
  refine And.intro ?_ ?_
  . intro i s phi hi hseq ha w hnw
    rw [seqAt_mapSeqAt] at hseq
    cases horig : seqAt H i with
    | none => rw [horig] at hseq; cases hseq
    | some si =>
      rw [horig] at hseq; simp only [Option.map_some, Option.some.injEq] at hseq
      cases (inferInstance : Decidable (i = pos)) with
      | isTrue hip =>
        rw [ite_eq_left hip] at hseq; subst hip hseq; rw [horig] at hs0; cases hs0; exact hann phi w ha hnw
      | isFalse hip =>
        rw [ite_eq_right hip] at hseq; subst hseq
        exact hcm.1 i si phi (by rw [(len_mapSeqAt H pos f).symm]; exact hi) horig ha w hnw
  . intro i s hi hseq beta hbeta
    rw [seqAt_mapSeqAt] at hseq
    cases horig : seqAt H i with
    | none => rw [horig] at hseq; cases hseq
    | some si =>
      rw [horig] at hseq; simp only [Option.map_some, Option.some.injEq] at hseq
      cases (inferInstance : Decidable (i = pos)) with
      | isTrue hip =>
        rw [ite_eq_left hip] at hseq; subst hip hseq; rw [horig] at hs0; cases hs0; exact hfal beta hbeta
      | isFalse hip =>
        rw [ite_eq_right hip] at hseq; subst hseq
        exact hcm.2 i si (by rw [(len_mapSeqAt H pos f).symm]; exact hi) horig beta hbeta

private theorem mapSeqAt_sound {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) {pos : Nat} {s0 : Sequent}
    (hs0 : seqAt H pos = some s0) (f : Sequent -> Sequent) {ps : List Hypersequent}
    (hMem : MemL (mapSeqAt H pos f) ps)
    (hann : forall phi w, MemL phi (f s0).ann -> Not (eval M w phi) -> (E.mu pos).mem w)
    (hfal : forall beta, (E.mu pos).mem beta ->
      Exists fun gamma => M.frame.le beta gamma /\ (E.mu pos).mem gamma /\ Not (satSequent M gamma (f s0))) :
    Exists fun p => MemL p ps /\ Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' :=
  Exists.intro (mapSeqAt H pos f) (And.intro hMem (Exists.intro (embedding_mapSeqAt E pos f)
    (isCounterModel_mapSeqAt hcm hs0 f hann hfal)))

private theorem mapSeqAt_sound_pres {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) {pos : Nat} {s0 : Sequent}
    (hs0 : seqAt H pos = some s0) (f : Sequent -> Sequent) {ps : List Hypersequent}
    (hMem : MemL (mapSeqAt H pos f) ps) (hPres : forall phi, MemL phi (f s0).ann -> MemL phi s0.ann)
    (hfal : forall beta, (E.mu pos).mem beta ->
      Exists fun gamma => M.frame.le beta gamma /\ (E.mu pos).mem gamma /\ Not (satSequent M gamma (f s0))) :
    Exists fun p => MemL p ps /\ Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' :=
  mapSeqAt_sound hcm hs0 f hMem (fun phi w ha hnw => hcm.1 pos s0 phi (seqAt_lt hs0) hs0 (hPres phi ha) w hnw) hfal

private theorem isCounterModel_splice {alpha : Type} {M : Model alpha} {H H' : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) (E' : Embedding H' M.frame)
    (k : Nat) (newS : Sequent) (muNew : InitSeg M.frame)
    (hMu : forall j, E'.mu j = if j < k then E.mu j else if j = k then muNew else E.mu (j - 1))
    (hSeq : forall j, seqAt H' j = if j < k then seqAt H j else if j = k then some newS else seqAt H (j - 1))
    (hAnnNew : forall phi w, MemL phi newS.ann -> Not (eval M w phi) -> muNew.mem w)
    (hFalNew : forall beta, muNew.mem beta ->
      Exists fun gamma => M.frame.le beta gamma /\ muNew.mem gamma /\ Not (satSequent M gamma newS)) :
    IsCounterModelOf M H' E' := by
  refine And.intro ?_ ?_
  . intro i s phi _ hseq ha w hnw
    rw [hMu i]; rw [hSeq i] at hseq
    cases (inferInstance : Decidable (i < k)) with
    | isTrue hik => rw [ite_eq_left hik] at hseq |-; exact hcm.1 i s phi (seqAt_lt hseq) hseq ha w hnw
    | isFalse hik =>
      rw [ite_eq_right hik] at hseq |-
      cases (inferInstance : Decidable (i = k)) with
      | isTrue hie => rw [ite_eq_left hie] at hseq |-; cases hseq; exact hAnnNew phi w ha hnw
      | isFalse hin => rw [ite_eq_right hin] at hseq |-; exact hcm.1 (i - 1) s phi (seqAt_lt hseq) hseq ha w hnw
  . intro i s _ hseq beta hbeta
    rw [hMu i] at hbeta |-; rw [hSeq i] at hseq
    cases (inferInstance : Decidable (i < k)) with
    | isTrue hik => rw [ite_eq_left hik] at hseq hbeta |-; exact hcm.2 i s (seqAt_lt hseq) hseq beta hbeta
    | isFalse hik =>
      rw [ite_eq_right hik] at hseq hbeta |-
      cases (inferInstance : Decidable (i = k)) with
      | isTrue hie => rw [ite_eq_left hie] at hseq hbeta |-; cases hseq; exact hFalNew beta hbeta
      | isFalse hin => rw [ite_eq_right hin] at hseq hbeta |-; exact hcm.2 (i - 1) s (seqAt_lt hseq) hseq beta hbeta

private theorem globR_sound_helper {alpha : Type} {M : Model alpha} {H : Hypersequent}
    (_hwf : WellFormed H) {cIdx offset : Nat} {phi : TenseFormula}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E)
    {c : Cell} {s : Sequent} (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s)
    (hm : MemL (.glob phi) s.rhs) :
    Exists fun p => MemL p (globRPremises H cIdx c phi) /\
      Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' := by
  let pos0 := cellStart H cIdx + offset
  have he0 : entryAt H pos0 = some (cIdx, c.isCluster, s) := entryAt_cellStart_add hc hs
  have hseq0 : seqAt H pos0 = some s := seqAt_cellStart_add hc hs
  have hlen0 : pos0 < len H := lt_len_of_entryAt he0
  let muNew : InitSeg M.frame := supSeg M.frame (fun y => Not (eval M y phi))
  have hLe0 : segLe (E.mu pos0) muNew := fun beta hb => by
    cases hcm.2 pos0 s hlen0 hseq0 beta hb with | intro g hg =>
    cases not_eval_glob_witness (((not_satSequent_iff M g s).mp hg.2.2).2 (.glob phi) hm) with | intro y hy =>
    exact Exists.intro y (And.intro (M.frame.le_trans hg.1 (Or.inl hy.1)) hy.2)
  have hneNew : segNonempty muNew := by
    cases E.nonempty pos0 hlen0 with | intro w hw => exact Exists.intro w (hLe0 w hw)
  let newS : Sequent := Sequent.mk [] [phi] [phi]
  have hAnnNew : forall psi w, MemL psi newS.ann -> Not (eval M w psi) -> muNew.mem w := fun psi w hp hnw => by
    simp only [newS, MemL, List.mem_singleton] at hp; subst hp; exact Exists.intro w (And.intro (M.frame.le_refl w) hnw)
  have hFalNewS : forall w, Not (eval M w phi) -> Not (satSequent M w newS) := fun w hnw =>
    (not_satSequent_iff M w newS).mpr (And.intro (fun _ hx => by cases hx)
      (fun psi hp => by simp only [newS, MemL, List.mem_singleton] at hp; subst hp; exact hnw))
  have hFalSucc : forall theta, muNew = segSuccOf M.frame theta -> forall beta, muNew.mem beta ->
      Exists fun g => M.frame.le beta g /\ muNew.mem g /\ Not (satSequent M g newS) := fun t heqt b hb =>
    Exists.intro t (And.intro (by rw [heqt] at hb; exact hb)
      (And.intro (by rw [heqt]; exact M.frame.le_refl _)
        (hFalNewS t (@supSeg_succ_witness alpha M.frame (fun y => Not (eval M y phi)) t heqt))))
  have hFalLim : segIsLimit M.frame muNew -> forall beta, muNew.mem beta ->
      Exists fun g => M.frame.le beta g /\ muNew.mem g /\ Not (satSequent M g newS) := fun hl b hb => by
    cases supSeg_limit_witness hl hb with | intro y hy =>
    exact Exists.intro y (And.intro (Or.inl hy.1) (And.intro hy.2.1 (hFalNewS y hy.2.2)))
  have hInsOrApp : (forall i e, entryAt H i = some e -> cIdx + 1 <= e.1 -> segLt muNew (E.mu i)) ->
      Exists fun q => MemL q (if c.isCluster then
          [insertCellAt H (cIdx + 1) (.seq newS),
           insertCellAt H (cIdx + 1) (.cluster newS []), appendClusterAt H cIdx newS]
        else [insertCellAt H (cIdx + 1) (.seq newS), insertCellAt H (cIdx + 1) (.cluster newS [])]) /\
        Exists fun E' : Embedding q M.frame => IsCounterModelOf M q E' := fun hR => by
    have hcLt : cIdx + 1 <= H.length := ((List.getElem?_eq_some_iff).mp hc).1
    cases segLt_or_eq_of_segLe hLe0 with
    | inl hLt0 =>
      have hL : forall i e, entryAt H i = some e -> e.1 < cIdx + 1 -> segLt (E.mu i) muNew := fun i e hi hlt =>
        segLt_of_le_lt (embedding_segLe_of_cell_le E hi he0 (Nat.le_of_lt_succ hlt)) hLt0
      cases seg_cases M.frame muNew hneNew with
      | inl hsucc =>
        cases hsucc with | intro t ht =>
        let E' := embedding_insertCellAt E hcLt (newCell := .seq newS) rfl muNew hneNew
          (Iff.intro (fun hf => Bool.false_ne_true hf |>.elim)
            (fun hl => False.elim (not_segIsLimit_of_segIsSucc (Exists.intro t ht) hl))) hL hR
        exact Exists.intro _ (And.intro (by cases c.isCluster <;> simp [MemL]) (Exists.intro E'
          (isCounterModel_splice hcm E' (cellStart H (cIdx + 1)) newS muNew
            (fun _ => rfl) (seqAt_insertCellAt hcLt rfl) hAnnNew (hFalSucc t ht))))
      | inr hlim =>
        let E' := embedding_insertCellAt E hcLt (newCell := .cluster newS []) rfl muNew hneNew
          (Iff.intro (fun _ => hlim) (fun _ => rfl)) hL hR
        exact Exists.intro _ (And.intro (by cases c.isCluster <;> simp [MemL]) (Exists.intro E'
          (isCounterModel_splice hcm E' (cellStart H (cIdx + 1)) newS muNew
            (fun _ => rfl) (seqAt_insertCellAt hcLt rfl) hAnnNew (hFalLim hlim))))
    | inr hEq0 =>
      cases hcl : c with
      | seq _ =>
        have hsucc0 : segIsSucc M.frame (E.mu pos0) := by
          cases seg_cases M.frame (E.mu pos0) (E.nonempty pos0 hlen0) with
          | inl hs => exact hs
          | inr hl =>
            have hct := (E.cluster_iff_limit pos0 hlen0).mpr hl
            unfold isClusterAt at hct; rw [he0, hcl] at hct; cases hct
        cases hsucc0 with | intro t ht =>
        have hLt0 : segLt (E.mu pos0) muNew := by
          cases not_eval_glob_witness (((not_satSequent_iff M t s).mp
            (counterModel_succ_falsifies hcm hlen0 hseq0 ht)).2 (.glob phi) hm) with | intro y hy =>
          refine Exists.intro y (And.intro (Exists.intro y (And.intro (M.frame.le_refl y) hy.2)) ?_)
          rw [ht]; exact fun hle => M.frame.lt_irrefl t (M.frame.lt_of_lt_of_le hy.1 hle)
        exact False.elim (segLt_irrefl muNew (by rw [hEq0] at hLt0; exact hLt0))
      | cluster h t =>
        have hc' : H[cIdx]? = some (Cell.cluster h t) := by rw [hcl] at hc; exact hc
        have hcH := entryAt_cellStart_add hc' (cellHead_getElem (.cluster h t)); rw [Nat.add_zero] at hcH
        have hlim0 := (E.cluster_iff_limit (cellStart H cIdx) (lt_len_of_entryAt hcH)).mp
          (by unfold isClusterAt; rw [hcH]; simp [Cell.isCluster])
        have hSame := E.eq_cluster pos0 (cellStart H cIdx)
          (by unfold SameClusterPos sameClusterPosBool; rw [he0, hcH]; simp [hcl, Cell.isCluster])
        let E' := embedding_appendClusterAt E newS hc'
        refine Exists.intro (appendClusterAt H cIdx newS)
          (And.intro (by simp [Cell.isCluster, MemL]) (Exists.intro E' ?_))
        exact isCounterModel_splice hcm E' (cellStart H (cIdx + 1)) newS (E.mu (cellStart H cIdx))
          (fun _ => rfl) (seqAt_appendClusterAt newS hc')
          (fun psi w hp hnw => by rw [hSame.symm, hEq0]; exact hAnnNew psi w hp hnw)
          (fun b hb => by rw [hSame.symm, hEq0] at hb |-; exact hFalLim (by rw [hEq0.symm, hSame]; exact hlim0) b hb)
  unfold globRPremises; dsimp only
  cases hN : H[cIdx + 1]? with
  | none =>
    exact hInsOrApp (fun i e hi hge => by
      have hlt := (entryAt_lt_cellStart_iff (cIdx := H.length) hi).mp
        (by rw [cellStart_eq_len_take, List.take_length]; exact lt_len_of_entryAt hi)
      have hSome : H[cIdx + 1]? = some H[cIdx + 1] := List.getElem?_eq_getElem (Nat.lt_of_le_of_lt hge hlt)
      rw [hN] at hSome; cases hSome)
  | some cn =>
    let nextPos := cellStart H (cIdx + 1)
    have hNextHead := entryAt_cellStart_add hN (cellHead_getElem cn); rw [Nat.add_zero] at hNextHead
    have hSeqNext : seqAt H nextPos = some (cellHead cn) := by unfold seqAt; rw [hNextHead]; rfl
    have hLenNext : nextPos < len H := lt_len_of_entryAt hNextHead
    cases segLt_trich muNew (E.mu nextPos) with
    | inl hltN =>
      cases hInsOrApp (fun i e hi hge => segLt_of_lt_le hltN (embedding_segLe_of_cell_le E hNextHead hi hge)) with
      | intro q hq => exact Exists.intro q (And.intro (List.mem_append_left _ hq.1) hq.2)
    | inr hrest =>
      have mkP4 : (forall g, (E.mu nextPos).mem g -> Not (eval M g (.glob phi))) ->
          Exists fun p => MemL p (if cn.isCluster then [mapSeqAt H nextPos (addRhs (.glob phi))]
              else [mapSeqAt H nextPos (addRhs (.glob phi)),
                mapSeqAt H nextPos (fun q => addAnn phi (addRhs phi q))]) /\
            Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' := fun hG =>
        mapSeqAt_sound_pres hcm hSeqNext (addRhs (.glob phi)) (by cases cn.isCluster <;> simp [MemL])
          (fun _ h => h) (fun b hb => by
            cases hcm.2 nextPos (cellHead cn) hLenNext hSeqNext b hb with | intro g hg =>
            exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1 (not_sat_addRhs hg.2.2 (hG g hg.2.1)))))
      cases hrest with
      | inl heqN =>
        cases hcn : cn.isCluster with
        | true =>
          have hlimN : segIsLimit M.frame muNew := by
            rw [heqN]; exact (E.cluster_iff_limit nextPos hLenNext).mp (by unfold isClusterAt; rw [hNextHead, hcn]; rfl)
          cases mkP4 (fun g hg h => by
            rw [heqN.symm] at hg
            cases supSeg_limit_witness hlimN hg with | intro y hy => exact hy.2.2 (h y hy.1)) with
          | intro p hp => exact Exists.intro p (And.intro (List.mem_append_right _ hp.1) hp.2)
        | false =>
          have hsuccN : segIsSucc M.frame (E.mu nextPos) := by
            cases seg_cases M.frame (E.mu nextPos) (E.nonempty nextPos hLenNext) with
            | inl hs => exact hs
            | inr hl =>
              have hct := (E.cluster_iff_limit nextPos hLenNext).mpr hl
              unfold isClusterAt at hct; rw [hNextHead, hcn] at hct; cases hct
          cases hsuccN with | intro t ht =>
          refine mapSeqAt_sound hcm hSeqNext (fun q => addAnn phi (addRhs phi q)) ?_ ?_ ?_
          . apply List.mem_append_right; rw [ite_eq_right (by rw [hcn]; exact Bool.false_ne_true)]
            dsimp [nextPos]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          . intro psi w hp hnw; simp only [addAnn, addRhs, MemL, List.mem_cons] at hp
            cases hp with
            | inl he => subst he; rw [heqN.symm]; exact Exists.intro w (And.intro (M.frame.le_refl w) hnw)
            | inr ha => exact hcm.1 nextPos (cellHead cn) psi hLenNext hSeqNext ha w hnw
          . intro b hb
            exact Exists.intro t (And.intro (by rw [ht] at hb; exact hb)
              (And.intro (by rw [ht]; exact M.frame.le_refl _)
              (not_sat_addAnn (not_sat_addRhs (counterModel_succ_falsifies hcm hLenNext hSeqNext ht)
                (@supSeg_succ_witness alpha M.frame (fun y => Not (eval M y phi)) t (Eq.trans heqN ht))))))
      | inr hgtN =>
        cases mkP4 (fun g hg h => by
          cases hgtN with | intro x hx => cases hx.1 with | intro y hy =>
          have hny : Not ((E.mu nextPos).mem y) := fun hmy => hx.2 (seg_down_le (E.mu nextPos) hy.1 hmy)
          exact hy.2 (h y (by cases M.frame.lt_trich g y with
            | inl hlt => exact hlt
            | inr hr => cases hr with
              | inl he => rw [he] at hg; exact False.elim (hny hg)
              | inr hgt => exact False.elim (hny ((E.mu nextPos).down hgt hg))))) with
        | intro p hp => exact Exists.intro p (And.intro (List.mem_append_right _ hp.1) hp.2)

private theorem histR_sound_helper {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {cIdx offset : Nat} {phi : TenseFormula} {E : Embedding H M.frame}
    (hcm : IsCounterModelOf M H E) {c : Cell} {s : Sequent}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) (hm : MemL (.hist phi) s.rhs) :
    Exists fun p => MemL p (histRPremises H cIdx phi) /\
      Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' := by
  let pos0 := cellStart H cIdx + offset
  have he0 : entryAt H pos0 = some (cIdx, c.isCluster, s) := entryAt_cellStart_add hc hs
  have hseq0 : seqAt H pos0 = some s := seqAt_cellStart_add hc hs
  have hlen0 : pos0 < len H := lt_len_of_entryAt he0
  have hexW : Exists fun w => (E.mu pos0).mem w /\ Not (eval M w phi) := by
    cases E.nonempty pos0 hlen0 with | intro b hb =>
    cases hcm.2 pos0 s hlen0 hseq0 b hb with | intro g hg =>
    cases not_eval_hist_witness (((not_satSequent_iff M g s).mp hg.2.2).2 (.hist phi) hm) with | intro w hw =>
    exact Exists.intro w (And.intro ((E.mu pos0).down hw.1 hg.2.1) hw.2)
  cases hexW with | intro w0 hw0 =>
  cases M.frame.wf_min (fun z => Not (eval M z phi)) (Exists.intro w0 hw0.2) with | intro w hw =>
  have hHistW : eval M w (.hist phi) := fun z hz => Classical.byContradiction (fun hnz => hw.2 z hz hnz)
  have hWIn0 : (E.mu pos0).mem w := by
    cases M.frame.lt_trich w w0 with
    | inl hlt => exact (E.mu pos0).down hlt hw0.1
    | inr hr => cases hr with | inl heq => rw [heq]; exact hw0.1 | inr hgt => exact False.elim (hw.2 w0 hgt hw0.2)
  have hLt0 : segLt (segSuccOf M.frame w) (E.mu pos0) := by
    cases hcm.2 pos0 s hlen0 hseq0 w hWIn0 with | intro g hg =>
    cases not_eval_hist_witness (((not_satSequent_iff M g s).mp hg.2.2).2 (.hist phi) hm) with | intro y hy =>
    have hwg := M.frame.lt_of_le_of_lt (M.frame.le_of_not_lt (fun hlt => hw.2 y hlt hy.2)) hy.1
    exact Exists.intro g (And.intro hg.2.1 (fun hle => M.frame.lt_irrefl w (M.frame.lt_of_lt_of_le hwg hle)))
  let muNew := segSuccOf M.frame w
  have hneNew : segNonempty muNew := Exists.intro w (M.frame.le_refl w)
  let newS : Sequent := Sequent.mk [.hist phi] [phi] []
  have hFalNew : forall beta, muNew.mem beta ->
      Exists fun g => M.frame.le beta g /\ muNew.mem g /\ Not (satSequent M g newS) := fun b hb =>
    Exists.intro w (And.intro hb (And.intro (M.frame.le_refl w)
      ((not_satSequent_iff M w newS).mpr (And.intro
        (fun psi hp => by simp only [newS, MemL, List.mem_singleton] at hp; subst hp; exact hHistW)
        (fun psi hp => by simp only [newS, MemL, List.mem_singleton] at hp; subst hp; exact hw.1)))))
  have hcLt : cIdx <= H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hc).1
  have mkP1 : (forall i e, entryAt H i = some e -> e.1 < cIdx -> segLt (E.mu i) muNew) ->
      Exists fun E' : Embedding (insertCellAt H cIdx (.seq newS)) M.frame =>
        IsCounterModelOf M (insertCellAt H cIdx (.seq newS)) E' := fun hL => by
    let E' := embedding_insertCellAt E hcLt (newCell := .seq newS) rfl muNew hneNew
      (Iff.intro (fun hf => Bool.false_ne_true hf |>.elim)
        (fun hl => False.elim (not_segIsLimit_of_segIsSucc (Exists.intro w rfl) hl)))
      hL (fun i e hi hge => segLt_of_lt_le hLt0 (embedding_segLe_of_cell_le E he0 hi hge))
    exact Exists.intro E' (isCounterModel_splice hcm E' (cellStart H cIdx) newS muNew
      (fun _ => rfl) (seqAt_insertCellAt hcLt rfl) (fun _ _ h => by cases h) hFalNew)
  unfold histRPremises
  cases hci : cIdx with
  | zero =>
    subst hci; dsimp only
    cases mkP1 (fun _ _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)) with | intro E' hE' =>
    exact Exists.intro _ (And.intro (List.mem_cons_self ..) (Exists.intro E' hE'))
  | succ k =>
    subst hci; dsimp only
    have hkLt : k < H.length := Nat.lt_trans (Nat.lt_succ_self k) ((List.getElem?_eq_some_iff).mp hc).1
    cases hk : H[k]? with
    | none => have hs := List.getElem?_eq_getElem hkLt; rw [hk] at hs; cases hs
    | some cp =>
      dsimp only
      let prevPos := cellStart H k
      have hPrevHead := entryAt_cellStart_add hk (cellHead_getElem cp); rw [Nat.add_zero] at hPrevHead
      have hSeqPrev : seqAt H prevPos = some (cellHead cp) := by unfold seqAt; rw [hPrevHead]; rfl
      have hLenPrev : prevPos < len H := lt_len_of_entryAt hPrevHead
      cases segLt_trich (E.mu prevPos) muNew with
      | inl hltP =>
        cases mkP1 (fun i e hi hlt =>
            segLt_of_le_lt (embedding_segLe_of_cell_le E hi hPrevHead (Nat.le_of_lt_succ hlt)) hltP) with
        | intro E' hE' =>
        exact Exists.intro _ (And.intro (List.mem_append_left _ (List.mem_cons_self ..)) (Exists.intro E' hE'))
      | inr hrest =>
        cases hrest with
        | inl heqP =>
          have hcpFalse : cp.isCluster = false := by
            cases hcp : cp.isCluster with
            | false => rfl
            | true =>
              have hl := (E.cluster_iff_limit prevPos hLenPrev).mp (by unfold isClusterAt; rw [hPrevHead, hcp]; rfl)
              rw [heqP] at hl; exact False.elim (not_segIsLimit_of_segIsSucc (Exists.intro w rfl) hl)
          refine mapSeqAt_sound_pres hcm hSeqPrev (fun q => addRhs phi (addLhs (.hist phi) q)) ?_ (fun _ h => h) ?_
          . apply List.mem_append_right; rw [ite_eq_right (by rw [hcpFalse]; exact Bool.false_ne_true)]
            dsimp [prevPos]; simp
          . intro beta hb
            exact Exists.intro w (And.intro (by rw [heqP] at hb; exact hb)
              (And.intro (by rw [heqP]; exact M.frame.le_refl w)
                (not_sat_addRhs (not_sat_addLhs (counterModel_succ_falsifies hcm hLenPrev hSeqPrev heqP) hHistW) hw.1)))
        | inr hgtP =>
          cases hgtP with | intro x hx =>
          have hlt : M.frame.lt w x := by
            cases M.frame.lt_trich w x with
            | inl h => exact h
            | inr hr => cases hr with
              | inl e => exact False.elim (hx.2 (Or.inr e.symm))
              | inr h => exact False.elim (hx.2 (Or.inl h))
          refine mapSeqAt_sound_pres hcm hSeqPrev (addRhs (.hist phi))
            (List.mem_append_right _ (by cases cp.isCluster <;> simp [prevPos]))
            (fun _ h => h) (fun beta hb => ?_)
          have hstep : forall b', (E.mu prevPos).mem b' -> M.frame.le beta b' -> M.frame.le x b' ->
              Exists fun g => M.frame.le beta g /\ (E.mu prevPos).mem g /\
                Not (satSequent M g (addRhs (.hist phi) (cellHead cp))) := fun b' hb' hbb hxb => by
            cases hcm.2 prevPos (cellHead cp) hLenPrev hSeqPrev b' hb' with | intro g hg =>
            exact Exists.intro g (And.intro (M.frame.le_trans hbb hg.1) (And.intro hg.2.1
              (not_sat_addRhs hg.2.2 (fun h => hw.1 (h w (M.frame.lt_of_lt_of_le hlt (M.frame.le_trans hxb hg.1)))))))
          cases M.frame.lt_trich beta x with
          | inl hbx => exact hstep x hx.1 (Or.inl hbx) (M.frame.le_refl x)
          | inr hr =>
            exact hstep beta hb (M.frame.le_refl beta)
              (by cases hr with | inl e => exact Or.inr e.symm | inr h => exact Or.inl h)

/-- Witness above `beta` in `E.mu j` and outside `E.mu i` falsifying `sj` when `StrictRelPos H i j`. -/
private theorem strictRelPos_witness {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) {i j : Nat} {sj : Sequent}
    (hj : j < len H) (hsj : seqAt H j = some sj) (hst : StrictRelPos H i j)
    {beta : alpha} (hbeta : (E.mu j).mem beta) :
    Exists fun g => M.frame.le beta g /\ (E.mu j).mem g /\ Not ((E.mu i).mem g) /\
      Not (satSequent M g sj) := by
  cases E.mono_strict i j hst with | intro x hx =>
  cases M.frame.lt_trich beta x with
  | inl hlt =>
    cases hcm.2 j sj hj hsj x hx.1 with | intro g hg =>
    exact Exists.intro g (And.intro (M.frame.le_trans (Or.inl hlt) hg.1)
      (And.intro hg.2.1 (And.intro (fun hm => hx.2 (seg_down_le (E.mu i) hg.1 hm)) hg.2.2)))
  | inr hr =>
    have hxb : M.frame.le x beta := by
      cases hr with | inl e => exact Or.inr e.symm | inr h => exact Or.inl h
    cases hcm.2 j sj hj hsj beta hbeta with | intro g hg =>
    exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1
      (And.intro (fun hm => hx.2 (seg_down_le (E.mu i) (M.frame.le_trans hxb hg.1) hm)) hg.2.2)))

/-- `SameClusterPos H i j` with `seqAt H i` implies `isClusterAt H i = true`. -/
private theorem sameCluster_isCluster_fst {H : Hypersequent} {i j : Nat}
    (hsc : SameClusterPos H i j) (hsi : Exists fun s => seqAt H i = some s) : isClusterAt H i = true := by
  unfold SameClusterPos sameClusterPosBool isClusterAt at *
  cases hei : entryAt H i with
  | none => unfold seqAt at hsi; rw [hei] at hsi; cases hsi with | intro _ h => cases h
  | some ei =>
    cases hej : entryAt H j with
    | none => rw [hei, hej] at hsc; cases hsc
    | some ej => rw [hei, hej] at hsc; exact (Bool.and_eq_true_iff.mp hsc).2

/-- Soundness of every inference rule of `HK_t L_l.3` (Proposition 3.10 step). -/
theorem applyRule_sound {alpha : Type} {M : Model alpha} {H : Hypersequent}
    (hwf : WellFormed H) {r : RuleId} {ps : List Hypersequent}
    (hApp : applyRule H r = some ps) {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) :
    Exists fun p => MemL p ps /\ Exists fun E' : Embedding p M.frame => IsCounterModelOf M p E' := by
  have relPos_of_bool : forall i j, relPosBool H i j = true ->
      StrictRelPos H i j \/ SameClusterPos H i j := fun i j hr => by
    unfold relPosBool at hr
    cases hi : entryAt H i with
    | none => rw [hi] at hr; cases hr
    | some ei =>
      cases hj : entryAt H j with
      | none => rw [hi, hj] at hr; cases hr
      | some ej =>
        rw [hi, hj] at hr
        cases Bool.or_eq_true_iff.mp hr with
        | inl h1 => exact Or.inl (by unfold StrictRelPos strictRelPosBool; rw [hi, hj]; exact h1)
        | inr h2 => exact Or.inr (by unfold SameClusterPos sameClusterPosBool; rw [hi, hj]; exact h2)
  cases r with
  | globR cIdx offset phi =>
    cases globR_some_elim hApp with | intro _ h1 => cases h1 with | intro _ h2 =>
    have hps := h2.2.2.2.2; subst hps
    exact globR_sound_helper hwf hcm h2.1 h2.2.1 h2.2.2.1
  | histR cIdx offset phi =>
    cases histR_some_elim hApp with | intro _ h1 => cases h1 with | intro _ h2 =>
    have hps := h2.2.2.2; subst hps
    exact histR_sound_helper hcm h2.1 h2.2.1 h2.2.2.1
  | ax i phi =>
    cases hi : seqAt H i with
    | none => simp only [applyRule, hi] at hApp; cases hApp
    | some si =>
      cases hc : si.lhs.contains phi && si.rhs.contains phi with
      | false => simp only [applyRule, hi, hc, Bool.false_eq_true, ite_false] at hApp; cases hApp
      | true =>
        have hb := Bool.and_eq_true_iff.mp hc
        cases E.nonempty i (seqAt_lt hi) with | intro b hmem =>
        cases hcm.2 i si (seqAt_lt hi) hi b hmem with | intro g hg =>
        have hns := (not_satSequent_iff M g si).mp hg.2.2
        exact False.elim (hns.2 phi (List.contains_iff_mem.mp hb.2) (hns.1 phi (List.contains_iff_mem.mp hb.1)))
  | bot i =>
    cases hi : seqAt H i with
    | none => simp only [applyRule, hi] at hApp; cases hApp
    | some si =>
      cases hc : si.lhs.contains .bot with
      | false => simp only [applyRule, hi, hc, Bool.false_eq_true, ite_false] at hApp; cases hApp
      | true =>
        cases E.nonempty i (seqAt_lt hi) with | intro b hmem =>
        cases hcm.2 i si (seqAt_lt hi) hi b hmem with | intro g hg =>
        exact False.elim (((not_satSequent_iff M g si).mp hg.2.2).1 .bot (List.contains_iff_mem.mp hc))
  | impL i phi psi =>
    cases hi : seqAt H i with
    | none => simp only [applyRule, hi] at hApp; cases hApp
    | some si =>
      cases hc : si.lhs.contains (.imp phi psi) with
      | false => simp only [applyRule, hi, hc, Bool.false_eq_true, ite_false] at hApp; cases hApp
      | true =>
        simp only [applyRule, hi, hc, ite_true, Option.some.injEq] at hApp; subst hApp
        have hco := cofinal_or (E.mu i) (fun g => Not (satSequent M g (addRhs phi si)))
          (fun g => Not (satSequent M g (addLhs psi si))) (fun beta hb => by
            cases hcm.2 i si (seqAt_lt hi) hi beta hb with | intro g hg =>
            have hev := ((not_satSequent_iff M g si).mp hg.2.2).1 (.imp phi psi) (List.contains_iff_mem.mp hc)
            refine Exists.intro g (And.intro hg.1 (And.intro hg.2.1 ?_))
            cases Classical.em (eval M g phi) with
            | inl hp => exact Or.inr (not_sat_addLhs hg.2.2 (hev hp))
            | inr hnp => exact Or.inl (not_sat_addRhs hg.2.2 hnp))
        cases hco with
        | inl hf1 => exact mapSeqAt_sound_pres hcm hi (addRhs phi) (List.mem_cons_self ..) (fun _ h => h) hf1
        | inr hf2 =>
          exact mapSeqAt_sound_pres hcm hi (addLhs psi)
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ h => h) hf2
  | impR i phi psi =>
    cases hi : seqAt H i with
    | none => simp only [applyRule, hi] at hApp; cases hApp
    | some si =>
      cases hc : si.rhs.contains (.imp phi psi) with
      | false => simp only [applyRule, hi, hc, Bool.false_eq_true, ite_false] at hApp; cases hApp
      | true =>
        simp only [applyRule, hi, hc, ite_true, Option.some.injEq] at hApp; subst hApp
        refine mapSeqAt_sound_pres hcm hi (fun s => addRhs psi (addLhs phi s))
          (List.mem_cons_self ..) (fun _ h => h) (fun beta hb => by
            cases hcm.2 i si (seqAt_lt hi) hi beta hb with | intro g hg =>
            have hnimp := ((not_satSequent_iff M g si).mp hg.2.2).2 (.imp phi psi) (List.contains_iff_mem.mp hc)
            have hphi : eval M g phi := Classical.byContradiction (fun hn => hnimp (fun h => False.elim (hn h)))
            exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1
              (not_sat_addRhs (not_sat_addLhs hg.2.2 hphi) (fun hp => hnimp (fun _ => hp))))))
  | globL i j phi =>
    simp only [applyRule] at hApp
    cases hb : (i != j && relPosBool H i j) with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        rw [hi] at hApp; dsimp only at hApp
        cases hc : (j < len H && si.lhs.contains (.glob phi)) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          rw [hc, ite_eq_left rfl] at hApp; cases hApp
          have hbc := Bool.and_eq_true_iff.mp hc
          have hbb := Bool.and_eq_true_iff.mp hb
          have hG : MemL (.glob phi) si.lhs := List.contains_iff_mem.mp hbc.2
          cases entryAt_of_lt_len (of_decide_eq_true hbc.1) with | intro ej hej =>
          have hsj : Exists fun sj => seqAt H j = some sj :=
            Exists.intro ej.2.2 (by unfold seqAt; rw [hej]; rfl)
          cases hsj with | intro sj hseqj =>
          have hleni : i < len H := by
            unfold seqAt at hi; cases hei : entryAt H i with
            | none => rw [hei] at hi; cases hi | some _ => exact lt_len_of_entryAt hei
          have hjLen : j < len H := of_decide_eq_true hbc.1
          refine mapSeqAt_sound_pres hcm hseqj (fun s => addLhs phi (addLhs (.glob phi) s))
            (List.mem_cons_self ..) (fun _ h => h) (fun beta hbeta => by
              have hpt : forall g, (E.mu j).mem g ->
                  (Exists fun gi => (E.mu i).mem gi /\ M.frame.lt gi g /\ Not (satSequent M gi si)) ->
                  eval M g phi /\ eval M g (.glob phi) := fun g _ hgi => by
                cases hgi with | intro gi hgi =>
                have hevg := ((not_satSequent_iff M gi si).mp hgi.2.2).1 (.glob phi) hG
                exact And.intro (hevg g hgi.2.1) (fun z hz => hevg z (M.frame.lt_trans gi g z hgi.2.1 hz))
              cases relPos_of_bool i j hbb.2 with
              | inl hst =>
                cases strictRelPos_witness hcm hjLen hseqj hst hbeta with | intro g hg =>
                cases E.nonempty i hleni with | intro wi hwi =>
                cases hcm.2 i si hleni hi wi hwi with | intro gi hgi =>
                have hlt : M.frame.lt gi g := by
                  cases M.frame.lt_trich gi g with
                  | inl h => exact h
                  | inr hr => cases hr with
                    | inl e => rw [e] at hgi; exact False.elim (hg.2.2.1 hgi.2.1)
                    | inr h => exact False.elim (hg.2.2.1 ((E.mu i).down h hgi.2.1))
                have hev := hpt g hg.2.1 (Exists.intro gi (And.intro hgi.2.1 (And.intro hlt hgi.2.2)))
                exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1 (not_sat_addLhs2 hg.2.2.2 hev.1 hev.2)))
              | inr hsc =>
                have heqM := E.eq_cluster i j hsc
                have hlim := (E.cluster_iff_limit i hleni).mp
                  (sameCluster_isCluster_fst hsc (Exists.intro si hi))
                cases hcm.2 i si hleni hi beta (by rw [heqM]; exact hbeta) with | intro gi hgi =>
                cases hlim.2 gi hgi.2.1 with | intro b' hb' =>
                cases hcm.2 j sj hjLen hseqj b' (by rw [heqM.symm]; exact hb'.1) with | intro g hg =>
                have hlt : M.frame.lt gi g := M.frame.lt_of_lt_of_le hb'.2 hg.1
                have hev := hpt g hg.2.1 (Exists.intro gi (And.intro hgi.2.1 (And.intro hlt hgi.2.2)))
                exact Exists.intro g (And.intro (M.frame.le_trans hgi.1 (Or.inl hlt))
                  (And.intro hg.2.1 (not_sat_addLhs2 hg.2.2 hev.1 hev.2))))
  | globClL i phi =>
    simp only [applyRule] at hApp
    cases hb : isClusterAt H i with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        rw [hi] at hApp; dsimp only at hApp
        cases hc : si.lhs.contains (.glob phi) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          rw [hc, ite_eq_left rfl] at hApp; cases hApp
          have hG : MemL (.glob phi) si.lhs := List.contains_iff_mem.mp hc
          have hleni : i < len H := by
            unfold seqAt at hi; cases hei : entryAt H i with
            | none => rw [hei] at hi; cases hi | some _ => exact lt_len_of_entryAt hei
          have hlim := (E.cluster_iff_limit i hleni).mp hb
          cases E.nonempty i hleni with | intro b0 hb0 =>
          cases hcm.2 i si hleni hi b0 hb0 with | intro g0 hg0 =>
          have hevg0 := ((not_satSequent_iff M g0 si).mp hg0.2.2).1 (.glob phi) hG
          refine Exists.intro _ (And.intro (List.mem_cons_self ..)
            (Exists.intro (embedding_mapSeqAt E i _) (isCounterModel_mapSeqAt hcm hi _
              (fun x w ha => hcm.1 i si x hleni hi ha w) (fun beta hbeta => by
                have hexB' : Exists fun b' => (E.mu i).mem b' /\ M.frame.le beta b' /\ M.frame.lt g0 b' := by
                  cases M.frame.lt_trich g0 beta with
                  | inl hlt => exact Exists.intro beta (And.intro hbeta (And.intro (M.frame.le_refl _) hlt))
                  | inr hr =>
                    cases hlim.2 g0 hg0.2.1 with | intro y hy =>
                    have hle : M.frame.le beta y := M.frame.le_trans (by
                      cases hr with | inl he => exact Or.inr he.symm | inr hgt => exact Or.inl hgt) (Or.inl hy.2)
                    exact Exists.intro y (And.intro hy.1 (And.intro hle hy.2))
                cases hexB' with | intro b' hb' =>
                cases hcm.2 i si hleni hi b' hb'.1 with | intro g hg =>
                have hlt : M.frame.lt g0 g := M.frame.lt_of_lt_of_le hb'.2.2 hg.1
                have hns := (not_satSequent_iff M g si).mp hg.2.2
                refine Exists.intro g (And.intro (M.frame.le_trans hb'.2.1 hg.1) (And.intro hg.2.1
                  ((not_satSequent_iff M g _).mpr (And.intro ?_ hns.2))))
                intro f hf; simp only [addLhs, MemL, List.mem_cons] at hf
                cases hf with | inl e => subst e; exact hevg0 g hlt | inr h0 => exact hns.1 f h0))))
  | histL i j phi =>
    simp only [applyRule] at hApp
    cases hb : (i != j && relPosBool H i j) with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hj : seqAt H j with
      | none => rw [hj] at hApp; cases hApp
      | some sj =>
        rw [hj] at hApp; dsimp only at hApp
        cases hc : (i < len H && sj.lhs.contains (.hist phi)) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          rw [hc, ite_eq_left rfl] at hApp; cases hApp
          have hbc := Bool.and_eq_true_iff.mp hc
          have hbb := Bool.and_eq_true_iff.mp hb
          have hH : MemL (.hist phi) sj.lhs := List.contains_iff_mem.mp hbc.2
          cases entryAt_of_lt_len (of_decide_eq_true hbc.1) with | intro ei hei =>
          have hsi : Exists fun si => seqAt H i = some si := Exists.intro ei.2.2 (by unfold seqAt; rw [hei]; rfl)
          cases hsi with | intro si hseqi =>
          have hlenj : j < len H := by
            unfold seqAt at hj; cases hej : entryAt H j with
            | none => rw [hej] at hj; cases hj | some _ => exact lt_len_of_entryAt hej
          have hjseq : seqAt H j = some sj := hj
          have hiLen : i < len H := of_decide_eq_true hbc.1
          exact mapSeqAt_sound_pres hcm hseqi (fun s => addLhs phi (addLhs (.hist phi) s))
            (List.mem_cons_self ..) (fun _ h => h) (fun beta hbeta => by
              have hpt : forall g, (E.mu i).mem g ->
                  (Exists fun gj => (E.mu j).mem gj /\ M.frame.lt g gj /\ Not (satSequent M gj sj)) ->
                  eval M g phi /\ eval M g (.hist phi) := fun g _ hgj => by
                cases hgj with | intro gj hgj =>
                have hevh := ((not_satSequent_iff M gj sj).mp hgj.2.2).1 (.hist phi) hH
                exact And.intro (hevh g hgj.2.1) (fun z hz => hevh z (M.frame.lt_trans z g gj hz hgj.2.1))
              cases relPos_of_bool i j hbb.2 with
              | inl hst =>
                cases E.mono_strict i j hst with | intro x hx =>
                cases hcm.2 j sj hlenj hj x hx.1 with | intro gj hgj =>
                have hngj : Not ((E.mu i).mem gj) := fun hm => hx.2 (seg_down_le (E.mu i) hgj.1 hm)
                cases hcm.2 i si hiLen hseqi beta hbeta with | intro g hg =>
                have hlt : M.frame.lt g gj := by
                  cases M.frame.lt_trich g gj with
                  | inl h => exact h
                  | inr hr => cases hr with
                    | inl e => rw [e] at hg; exact False.elim (hngj hg.2.1)
                    | inr h => exact False.elim (hngj ((E.mu i).down h hg.2.1))
                have hev := hpt g hg.2.1 (Exists.intro gj (And.intro hgj.2.1 (And.intro hlt hgj.2.2)))
                exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1 (not_sat_addLhs2 hg.2.2 hev.1 hev.2)))
              | inr hsc =>
                have heqM := E.eq_cluster i j hsc
                have hlim := (E.cluster_iff_limit i hiLen).mp
                  (sameCluster_isCluster_fst hsc (Exists.intro si hseqi))
                cases hcm.2 i si hiLen hseqi beta hbeta with | intro g hg =>
                cases hlim.2 g hg.2.1 with | intro b' hb' =>
                cases hcm.2 j sj hlenj hj b' (by rw [heqM.symm]; exact hb'.1) with | intro gj hgj =>
                have hlt : M.frame.lt g gj := M.frame.lt_of_lt_of_le hb'.2 hgj.1
                have hev := hpt g hg.2.1 (Exists.intro gj (And.intro hgj.2.1 (And.intro hlt hgj.2.2)))
                exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1 (not_sat_addLhs2 hg.2.2 hev.1 hev.2))))
  | histClL i phi =>
    simp only [applyRule] at hApp
    cases hb : isClusterAt H i with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        rw [hi] at hApp; dsimp only at hApp
        cases hc : si.lhs.contains (.hist phi) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          rw [hc, ite_eq_left rfl] at hApp; cases hApp
          have hlim := (E.cluster_iff_limit i (seqAt_lt hi)).mp hb
          exact mapSeqAt_sound_pres hcm hi (addLhs phi) (List.mem_cons_self ..) (fun _ h => h) (fun beta hbeta => by
            cases hcm.2 i si (seqAt_lt hi) hi beta hbeta with | intro g hg =>
            cases hlim.2 g hg.2.1 with | intro b' hb' =>
            cases hcm.2 i si (seqAt_lt hi) hi b' hb'.1 with | intro g' hg' =>
            have hevh := ((not_satSequent_iff M g' si).mp hg'.2.2).1 (.hist phi) (List.contains_iff_mem.mp hc)
            exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1
              (not_sat_addLhs hg.2.2 (hevh g (M.frame.lt_of_lt_of_le hb'.2 hg'.1))))))
  | annG i j phi =>
    simp only [applyRule] at hApp
    cases hb : strictRelPosBool H i j with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        cases hj : seqAt H j with
        | none => rw [hi, hj] at hApp; cases hApp
        | some sj =>
          rw [hi, hj] at hApp; dsimp only at hApp
          cases hc : (si.ann.contains phi && sj.rhs.contains (.glob phi)) with
          | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
          | true =>
            have hbc := Bool.and_eq_true_iff.mp hc
            have ha := List.contains_iff_mem.mp hbc.1
            have hg := List.contains_iff_mem.mp hbc.2
            have hleni : i < len H := by
              unfold seqAt at hi; cases hei : entryAt H i with
              | none => rw [hei] at hi; cases hi | some _ => exact lt_len_of_entryAt hei
            cases E.mono_strict i j hb with | intro x hx =>
            cases hcm.2 j sj (seqAt_lt hj) hj x hx.1 with | intro g hg2 =>
            cases not_eval_glob_witness (((not_satSequent_iff M g sj).mp hg2.2.2).2 (.glob phi) hg) with | intro w hw =>
            exact False.elim (hx.2 (seg_down_le (E.mu i) (M.frame.le_trans hg2.1 (Or.inl hw.1))
              (hcm.1 i si phi (seqAt_lt hi) hi ha w hw.2)))
  | annGCl i phi =>
    simp only [applyRule] at hApp
    cases hb : isClusterAt H i with
    | true => rw [hb] at hApp; simp at hApp
    | false =>
      rw [hb] at hApp; simp only [Bool.not_false, ite_true] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        rw [hi] at hApp; dsimp only at hApp
        cases hc : (si.ann.contains phi && si.rhs.contains (.glob phi)) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          have hbc := Bool.and_eq_true_iff.mp hc
          have hsucc : segIsSucc M.frame (E.mu i) := by
            cases seg_cases M.frame (E.mu i) (E.nonempty i (seqAt_lt hi)) with
            | inl hs => exact hs
            | inr hl => have hct := (E.cluster_iff_limit i (seqAt_lt hi)).mpr hl; rw [hb] at hct; cases hct
          cases hsucc with | intro theta htheta =>
          have hng := ((not_satSequent_iff M theta si).mp
            (counterModel_succ_falsifies hcm (seqAt_lt hi) hi htheta)).2 (.glob phi) (List.contains_iff_mem.mp hbc.2)
          cases not_eval_glob_witness hng with | intro w hw =>
          have hmw := hcm.1 i si phi (seqAt_lt hi) hi (List.contains_iff_mem.mp hbc.1) w hw.2
          rw [htheta] at hmw
          exact False.elim (M.frame.lt_irrefl w (M.frame.lt_of_le_of_lt hmw hw.1))
  | annGBar i j phi =>
    simp only [applyRule] at hApp
    cases hb : strictRelPosBool H i j with
    | false => rw [hb, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
    | true =>
      rw [hb, ite_eq_left rfl] at hApp
      cases hi : seqAt H i with
      | none => rw [hi] at hApp; cases hApp
      | some si =>
        rw [hi] at hApp; dsimp only at hApp
        cases hc : (j < len H && si.ann.contains phi) with
        | false => rw [hc, ite_eq_right Bool.false_ne_true] at hApp; cases hApp
        | true =>
          rw [hc, ite_eq_left rfl] at hApp; cases hApp
          have hbc := Bool.and_eq_true_iff.mp hc
          have ha := List.contains_iff_mem.mp hbc.2
          have hjLen : j < len H := of_decide_eq_true hbc.1
          cases entryAt_of_lt_len hjLen with | intro ej hej =>
          have hsj : seqAt H j = some ej.2.2 := by unfold seqAt; rw [hej]; rfl
          exact mapSeqAt_sound_pres hcm hsj (addLhs phi) (List.mem_cons_self ..) (fun _ h => h) (fun beta hbeta => by
            cases strictRelPos_witness hcm hjLen hsj hb hbeta with | intro g hg =>
            have hphi : eval M g phi := Classical.byContradiction (fun hn =>
              hg.2.2.1 (hcm.1 i si phi (seqAt_lt hi) hi ha g hn))
            exact Exists.intro g (And.intro hg.1 (And.intro hg.2.1 (not_sat_addLhs hg.2.2.2 hphi))))

/-- General ordinal soundness: derivable well-formed hypersequents admit no counter-model. -/
theorem derivable_sound {alpha : Type} {M : Model alpha} {H : Hypersequent}
    (hwf : WellFormed H) (hDer : Derivable none H) (E : Embedding H M.frame) :
    Not (IsCounterModelOf M H E) := by
  have aux : forall b H', Derivable b H' -> b = none -> WellFormed H' ->
      forall E' : Embedding H' M.frame, Not (IsCounterModelOf M H' E') := by
    intro b H' hd
    induction hd with
    | ord_close hb _ => intro hn; rw [hb] at hn; cases hn
    | step r hApp _ ih =>
      intro hn hwf' E' hcm
      cases applyRule_sound hwf' hApp hcm with | intro p hp =>
      cases hp.2 with | intro E'' hE'' =>
      exact ih p hp.1 hn (applyRule_preserves_wellFormed hwf' hApp p hp.1) E'' hE''
  exact aux none H hDer rfl hwf E

/-- General ordinal validity of every `HK_t L_l.3`-derivable well-formed hypersequent (Prop 3.10). -/
theorem derivable_valid {H : Hypersequent} (hwf : WellFormed H) (hDer : Derivable none H) :
    Valid H := fun _ E hann =>
  Classical.byContradiction (fun hnm =>
    derivable_sound hwf hDer E ((not_isModel_iff_isCounterModel hann).mp hnm))

/-- Every `HK_t L_l.3`-derivable formula `|- phi` is valid over all ordinal structures. -/
theorem derivable_formula_valid {phi : TenseFormula}
    (hDer : Derivable none [.seq (Sequent.mk [] [phi] [])]) : FormulaValid phi := by
  apply (formulaValid_iff_valid_singleton phi).mpr
  refine derivable_valid ?_ hDer
  refine { nonempty := (fun h => by cases h), ann_in_rhs := ?_, unique_pos := ?_, nodup_ann := ?_ }
  . intro i s hseq psi hpsi
    have hi : i = 0 := by
      cases i with | zero => rfl | succ k => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hseq
    subst hi; simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hseq
    subst hseq; cases hpsi
  . intro i j s1 s2 _ hs1 _ ha1 _
    have hi : i = 0 := by
      cases i with | zero => rfl | succ k => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs1
    subst hi; simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hs1
    subst hs1; cases ha1
  . intro i s hseq
    have hi : i = 0 := by
      cases i with | zero => rfl | succ k => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hseq
    subst hi; simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hseq
    subst hseq; trivial

end PNP.BaeldeLS18
