/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25PairEncodingCore

/-!
# Deterministic Linear-Space Max-Plus Automaton Pair Parser in `PSPACE`

This module builds on `PNP.DaviaudPT25PairEncodingCore` to construct a deterministic
linear-space `MProg` parser for binary-encoded pairs `(A, B)` of max-plus automata:
1. **Token and Loop Subroutines:**
   - `parseUnaryProg` (`parseUnaryProg_isDet`) parses unary dimension headers (`encodeUnary`).
   - `parseNMaxEntryProg` (`parseNMaxEntryProg_isDet`) parses prefix-free `NMax` weights
     (`encodeNMax`) directly into their `OmegaBar` tape symbols.
2. **Aliasing-Free Pair Parser and Validity Language:**
   - `PairParserTapes`, `stdParserTapes`, `stdParserTapes_distinct`, and `parsePairProg`
     (`parsePairProg_isDet`, `parsePairProg_eval`), using `writeBaseZero` to duplicate `tQA`
     and `tQB` onto scratch tape `tQ2` so nested `forUnary` transition loops never alias.
   - `validPairLang_inPSPACE`: syntactic validity of encoded pairs (`ValidPairLang`) lies in
     `PSPACE`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem boolSym_ne_false {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

private theorem boolSym_false_ne_true {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA false = boolSym hA true) :=
  fun h => boolSym_ne_false hA h.symm

private theorem zero_ne_boolSym {alpha : Nat} (hA : 3 <= alpha) (b : Bool) :
    Not (Fin.mk 0 (by omega) = boolSym hA b) := by
  cases b <;> (intro h; have hv := congrArg Fin.val h; dsimp only [boolSym] at hv; cases hv)

private theorem isUnaryLen_unique {alpha n m : Nat} {f : Nat -> Fin alpha}
    (hn : IsUnaryLen f n) (hm : IsUnaryLen f m) : n = m := by
  by_cases hlt : n < m
  . exact False.elim (hm.1 n hlt hn.2)
  . by_cases hgt : m < n
    . exact False.elim (hn.1 m hgt hm.2)
    . omega

/-! ## Section 1: Token Parsers and Compositional Loop Specification -/

/-- `MProg` subroutine parsing one unary integer (`encodeUnary`) from `tIn` onto `tOut` if `tOk = true`. -/
def parseUnaryProg {k alpha : Nat} (hA : 3 <= alpha) (tIn tOut tOk : Fin k) : MProg k alpha :=
  .cond tOk (fun a => decide (a = boolSym hA true))
    (.seq (.whileSym tIn (fun a => decide (a = boolSym hA true))
            (.seq (.modify tOut (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
                  (.move tIn .right)))
      (.seq (.write tOut (Fin.mk 0 (by omega)))
        (.seq (.cond tIn (fun a => decide (a = boolSym hA false))
                (.move tIn .right)
                (.write tOk (boolSym hA false)))
          (rewind tOut))))
    .skip

/-- `parseUnaryProg` is deterministic. -/
theorem parseUnaryProg_isDet {k alpha : Nat} (hA : 3 <= alpha) (tIn tOut tOk : Fin k) :
    (parseUnaryProg hA tIn tOut tOk).isDet = true := by
  dsimp only [parseUnaryProg]
  refine MProg.cond_isDet ?_ rfl
  dsimp only [MProg.isDet, MProg.write, MProg.move]
  rw [MProg.cond_isDet rfl rfl, rewind_isDet]; rfl

/-- `MProg` subroutine parsing one `encodeNMax` entry from `tIn`, writing its `OmegaBar` symbol
    to `tDst` and advancing `tDst` right by `1`, guarded by `tOk`. -/
def parseNMaxEntryProg {k alpha : Nat} (hA : 5 <= alpha) (tIn tDst tOk : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .cond tOk (fun a => decide (a = boolSym h3 true))
    (.cond tIn (fun a => decide (a = boolSym h3 false))
      (.seq (.move tIn .right)
        (.cond tIn (fun a => decide (a = boolSym h3 false))
          (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .negInf) (fun _ => .right)))
          (.cond tIn (fun a => decide (a = boolSym h3 true))
            (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .zero) (fun _ => .right)))
            (.write tOk (boolSym h3 false)))))
      (.cond tIn (fun a => decide (a = boolSym h3 true))
        (.seq (.move tIn .right)
          (.seq (.whileSym tIn (fun a => decide (a = boolSym h3 true))
                  (.seq (.move tIn .right)
                    (.cond tIn (fun a => decide (Not (a.val = 0)))
                      (.move tIn .right)
                      (.write tOk (boolSym h3 false)))))
            (.cond tOk (fun a => decide (a = boolSym h3 true))
              (.cond tIn (fun a => decide (a = boolSym h3 false))
                (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .one) (fun _ => .right)))
                (.write tOk (boolSym h3 false)))
              .skip)))
        (.write tOk (boolSym h3 false))))
    .skip

/-- `parseNMaxEntryProg` is deterministic. -/
theorem parseNMaxEntryProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (tIn tDst tOk : Fin k) :
    (parseNMaxEntryProg hA tIn tDst tOk).isDet = true := by
  dsimp only [parseNMaxEntryProg]
  refine MProg.cond_isDet (MProg.cond_isDet ?_ ?_) rfl
  . dsimp only [MProg.isDet, MProg.move]
    rw [MProg.cond_isDet rfl (MProg.cond_isDet rfl rfl)]; rfl
  . refine MProg.cond_isDet ?_ rfl
    dsimp only [MProg.isDet, MProg.move]
    rw [MProg.cond_isDet rfl rfl, MProg.cond_isDet (MProg.cond_isDet rfl rfl) rfl]; rfl

/-- Bundle of the `12` tape indices used by `parsePairProg`. -/
structure PairParserTapes (k : Nat) where
  -- Input bit-string tape.
  tIn : Fin k
  -- Parsed unary alphabet size tape.
  tSig : Fin k
  -- Parsed unary state-count tape for `A`.
  tQA : Fin k
  -- Parsed unary state-count tape for `B`.
  tQB : Fin k
  -- Scratch unary duplicate of `tQA` or `tQB` avoiding nested `forUnary` aliasing.
  tQ2 : Fin k
  -- Parsed `A.init` `OmegaBar` tape.
  tInitA : Fin k
  -- Parsed `A.final` `OmegaBar` tape.
  tFinalA : Fin k
  -- Parsed `A.trans` `OmegaBar` tape.
  tTransA : Fin k
  -- Parsed `B.init` `OmegaBar` tape.
  tInitB : Fin k
  -- Parsed `B.final` `OmegaBar` tape.
  tFinalB : Fin k
  -- Parsed `B.trans` `OmegaBar` tape.
  tTransB : Fin k
  -- Validity flag output tape.
  tOk : Fin k

/-- `Nat`-indexed lookup of the `12` tapes in a `PairParserTapes` bundle. -/
abbrev PairParserTapes.atNat {k : Nat} (T : PairParserTapes k) : Nat -> Fin k
  | 0 => T.tIn | 1 => T.tSig | 2 => T.tQA | 3 => T.tQB | 4 => T.tQ2 | 5 => T.tInitA
  | 6 => T.tFinalA | 7 => T.tTransA | 8 => T.tInitB | 9 => T.tFinalB | 10 => T.tTransB | _ => T.tOk

/-- Indexed lookup of the `12` tapes in a `PairParserTapes` bundle. -/
abbrev PairParserTapes.idx {k : Nat} (T : PairParserTapes k) (i : Fin 12) : Fin k :=
  T.atNat i.val

/-- Pairwise distinctness of the `12` tapes in a `PairParserTapes` bundle. -/
def PairParserTapes.Distinct {k : Nat} (T : PairParserTapes k) : Prop :=
  forall i j : Fin 12, T.idx i = T.idx j -> i = j

/-- Deterministic linear-space `MProg` parser extracting a bit-string input on `T.tIn` into
    parsed unary sizes and flat `OmegaBar` arrays, setting `T.tOk = true` iff valid. -/
def parsePairProg {k alpha : Nat} (hA : 5 <= alpha) (T : PairParserTapes k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write T.tOk (boolSym h3 true))
    (.seq (.write T.tSig (Fin.mk 0 (by omega)))
      (.seq (.write T.tQA (Fin.mk 0 (by omega)))
        (.seq (.write T.tQB (Fin.mk 0 (by omega)))
          (.seq (parseUnaryProg h3 T.tIn T.tSig T.tOk)
            (.seq (parseUnaryProg h3 T.tIn T.tQA T.tOk)
              (.seq (parseUnaryProg h3 T.tIn T.tQB T.tOk)
                (.seq (.seq (forUnary T.tQA (parseNMaxEntryProg hA T.tIn T.tInitA T.tOk)) (rewind T.tInitA))
                  (.seq (.seq (forUnary T.tQA (parseNMaxEntryProg hA T.tIn T.tFinalA T.tOk)) (rewind T.tFinalA))
                    (.seq (writeBaseZero h3 T.tQA T.tQ2)
                      (.seq (.seq (forUnary T.tSig (forUnary T.tQA
                              (forUnary T.tQ2 (parseNMaxEntryProg hA T.tIn T.tTransA T.tOk)))) (rewind T.tTransA))
                        (.seq (.seq (forUnary T.tQB (parseNMaxEntryProg hA T.tIn T.tInitB T.tOk)) (rewind T.tInitB))
                          (.seq (.seq (forUnary T.tQB (parseNMaxEntryProg hA T.tIn T.tFinalB T.tOk))
                                  (rewind T.tFinalB))
                            (.seq (writeBaseZero h3 T.tQB T.tQ2)
                              (.seq (.seq (forUnary T.tSig (forUnary T.tQB
                                      (forUnary T.tQ2 (parseNMaxEntryProg hA T.tIn T.tTransB T.tOk))))
                                      (rewind T.tTransB))
                                (.seq (.cond T.tIn (fun a => decide (a.val = 0))
                                        .skip (.write T.tOk (boolSym h3 false)))
                                      (rewind T.tIn))))))))))))))))

/-- `parsePairProg` is deterministic. -/
theorem parsePairProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (T : PairParserTapes k) :
    (parsePairProg hA T).isDet = true := by
  dsimp only [parsePairProg, MProg.isDet, MProg.write]
  rw [parseUnaryProg_isDet, parseUnaryProg_isDet, parseUnaryProg_isDet,
      forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _), rewind_isDet,
      forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _), rewind_isDet, writeBaseZero_isDet,
      forUnary_isDet (forUnary_isDet (forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _))),
      rewind_isDet, forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _), rewind_isDet,
      forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _), rewind_isDet, writeBaseZero_isDet,
      forUnary_isDet (forUnary_isDet (forUnary_isDet (parseNMaxEntryProg_isDet hA _ _ _))),
      rewind_isDet, MProg.cond_isDet rfl rfl, rewind_isDet]; rfl

private theorem initTape_drop_eq {alpha : Nat} (hA : 3 <= alpha) (x : List Bool) (pos : Nat) :
    forall i, initTape alpha hA x (pos + i) = initTape alpha hA (x.drop pos) i := by
  induction x generalizing pos with
  | nil => intro i; simp [initTape]
  | cons b tl ih =>
    intro i; cases pos with
    | zero => simp
    | succ p =>
      simp only [List.drop_succ_cons]
      have h1 : p + 1 + i = (p + i) + 1 := by omega
      rw [h1]; exact ih p i

private theorem initTape_val_drop_zero {alpha : Nat} (hA : 3 <= alpha) (x : List Bool) (pos : Nat) :
    initTape alpha hA x pos = initTape alpha hA (x.drop pos) 0 := by
  have h := initTape_drop_eq hA x pos 0; rw [Nat.add_zero] at h; exact h

private theorem drop_cons_next {x tl : List Bool} {b : Bool} {pos : Nat}
    (h : x.drop pos = b :: tl) : pos < x.length /\ x.drop (pos + 1) = tl := by
  have hlt : pos < x.length := by
    by_cases hge : x.length <= pos
    . rw [List.drop_eq_nil_of_le hge] at h; cases h
    . omega
  have h1 := List.drop_eq_getElem_cons hlt
  rw [h] at h1; injection h1 with _ h2
  exact And.intro hlt h2.symm

private theorem parseUnaryProg_eval {k alpha S : Nat} (hA : 3 <= alpha)
    {tIn tOut tOk : Fin k} {st : MState k alpha} (x : List Bool)
    (hIO : Not (tIn = tOut)) (hIK : Not (tIn = tOk)) (hOK : Not (tOut = tOk))
    (hsp : st.InSpace S) (htIn : st.tapes tIn = initTape alpha hA x)
    (hpos : st.heads tIn <= x.length) (hx : x.length < S) (hhO : st.heads tOut = 0)
    (hok : st.read tOk = boolSym hA true \/ st.read tOk = boolSym hA false) :
    exists stEnd : MState k alpha,
      EvalMProg S (parseUnaryProg hA tIn tOut tOk) st stEnd /\
      stEnd.heads tIn <= x.length /\ stEnd.heads tOut = 0 /\
      (forall t, Not (t = tIn) -> Not (t = tOut) -> stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tOut) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) /\
      (st.read tOk = boolSym hA false -> stEnd = st) /\
      (st.read tOk = boolSym hA true ->
        match parseUnary (x.drop (st.heads tIn)) with
        | none => stEnd.read tOk = boolSym hA false /\
                  exists m, m <= x.length /\ IsUnaryLen (stEnd.tapes tOut) m
        | some (n, rem) => stEnd.read tOk = boolSym hA true /\ rem = x.drop (stEnd.heads tIn) /\
                           IsUnaryLen (stEnd.tapes tOut) n /\ n <= x.length) := by
  cases hok with
  | inr hf =>
    have hc : EvalMProg S (parseUnaryProg hA tIn tOut tOk) st st :=
      EvalMProg.condFalse (t := tOk) (pred := fun a => decide (a = boolSym hA true))
        hsp (by rw [hf]; exact decide_eq_false (boolSym_false_ne_true hA)) (EvalMProg.skip hsp)
    refine Exists.intro st (And.intro hc (And.intro hpos (And.intro hhO (And.intro (fun _ _ _ => rfl)
      (And.intro (fun _ _ _ => rfl) (And.intro (fun _ => rfl)
        (fun ht => by rw [hf] at ht; exact False.elim (boolSym_false_ne_true hA ht))))))))
  | inl ht =>
    let loopP : MProg k alpha :=
      .whileSym tIn (fun a => decide (a = boolSym hA true))
        (.seq (.modify tOut (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)) (.move tIn .right))
    have hrun : forall (rem : Nat) (s : MState k alpha) (cnt : Nat),
        x.length - s.heads tIn <= rem -> s.InSpace S -> s.heads tIn <= x.length ->
        s.tapes tIn = initTape alpha hA x -> s.heads tOut = cnt -> cnt <= s.heads tIn ->
        (forall j, j < cnt -> Not ((s.tapes tOut j).val = 0)) ->
        exists sL cntEnd, EvalMProg S loopP s sL /\
          sL.heads tIn <= x.length /\ sL.heads tOut = cntEnd /\ cntEnd <= sL.heads tIn /\
          sL.tapes tIn = initTape alpha hA x /\
          (forall j, j < cntEnd -> Not ((sL.tapes tOut j).val = 0)) /\
          (forall t, Not (t = tIn) -> Not (t = tOut) -> sL.heads t = s.heads t) /\
          (forall t, Not (t = tOut) -> sL.tapes t = s.tapes t) /\
          match parseUnary (x.drop (s.heads tIn)) with
          | none => Not (sL.read tIn = boolSym hA false)
          | some (n, rem0) => sL.read tIn = boolSym hA false /\ cntEnd = cnt + n /\
                              rem0 = x.drop (sL.heads tIn + 1) /\ sL.heads tIn < x.length := by
      intro rem; induction rem with
      | zero =>
        intro s cnt hrem hs hple htp hhO1 hcle hnz
        have hdrop : x.drop (s.heads tIn) = [] := List.drop_eq_nil_of_le (by omega)
        have h0 : s.read tIn = Fin.mk 0 (by omega) := by
          dsimp only [MState.read]; rw [htp, initTape_val_drop_zero, hdrop]; rfl
        have hnt : Not (s.read tIn = boolSym hA true) := by rw [h0]; exact zero_ne_boolSym hA true
        have hnf : Not (s.read tIn = boolSym hA false) := by rw [h0]; exact zero_ne_boolSym hA false
        refine Exists.intro s (Exists.intro cnt (And.intro
          (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym hA true))
            hs (decide_eq_false hnt))
          (And.intro hple (And.intro hhO1 (And.intro hcle (And.intro htp (And.intro hnz
            (And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ => rfl) ?_)))))))))
        rw [hdrop]; exact hnf
      | succ rem ih =>
        intro s cnt hrem hs hple htp hhO1 hcle hnz
        have hrd : s.read tIn = initTape alpha hA (x.drop (s.heads tIn)) 0 := by
          dsimp only [MState.read]; rw [htp, initTape_val_drop_zero]
        cases hds : x.drop (s.heads tIn) with
        | nil =>
          have h0 : s.read tIn = Fin.mk 0 (by omega) := by rw [hrd, hds]; rfl
          have hnt : Not (s.read tIn = boolSym hA true) := by rw [h0]; exact zero_ne_boolSym hA true
          have hnf : Not (s.read tIn = boolSym hA false) := by rw [h0]; exact zero_ne_boolSym hA false
          exact Exists.intro s (Exists.intro cnt (And.intro
            (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym hA true))
              hs (decide_eq_false hnt))
            (And.intro hple (And.intro hhO1 (And.intro hcle (And.intro htp (And.intro hnz
              (And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ => rfl) hnf)))))))))
        | cons b tl =>
          have hnx := drop_cons_next hds
          cases b with
          | false =>
            have hF : s.read tIn = boolSym hA false := by rw [hrd, hds]; rfl
            refine Exists.intro s (Exists.intro cnt (And.intro
              (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym hA true))
                hs (by rw [hF]; exact decide_eq_false (boolSym_false_ne_true hA)))
              (And.intro hple (And.intro hhO1 (And.intro hcle (And.intro htp (And.intro hnz
                (And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ => rfl) ?_)))))))))
            dsimp only [parseUnary]
            exact And.intro hF (And.intro (Nat.add_zero _).symm (And.intro hnx.2.symm hnx.1))
          | true =>
            have hT : s.read tIn = boolSym hA true := by rw [hrd, hds]; rfl
            have hmod := EvalMProg.modify (t := tOut) (w := fun _ => Fin.mk 1 (by omega))
              (mv := fun _ => .right) hs (by dsimp only [applyMove]; omega)
            have hmv := EvalMProg.move (t := tIn) (mv := .right) (evalMProg_inSpace hmod).2
              (by dsimp only [MState.stepTape, MState.move, MState.write, applyMove]
                  rw [ite_eq_right hIO]; omega)
            have hnz' : forall j, j < cnt + 1 ->
                Not ((((s.stepTape tOut (Fin.mk 1 (by omega)) .right).move tIn .right).tapes tOut j).val = 0) := by
              intro j hj; dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_left rfl, hhO1]
              by_cases hjc : j = cnt
              . rw [hjc, writeTape_self]; intro h; cases h
              . rw [writeTape_ne _ _ hjc]; exact hnz j (by omega)
            have hhI1 : ((s.stepTape tOut (Fin.mk 1 (by omega)) .right).move tIn .right).heads tIn =
                s.heads tIn + 1 := by
              dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
              rw [ite_eq_left rfl, ite_eq_right hIO]
            have hhO2 : ((s.stepTape tOut (Fin.mk 1 (by omega)) .right).move tIn .right).heads tOut =
                cnt + 1 := by
              dsimp only [MState.move, MState.stepTape, MState.write, applyMove]
              rw [ite_eq_right (fun h => hIO h.symm), ite_eq_left rfl, hhO1]
            cases ih _ (cnt + 1) (by rw [hhI1]; omega) (evalMProg_inSpace hmv).2 (by rw [hhI1]; omega)
              (by dsimp only [MState.move, MState.stepTape, MState.write]; rw [ite_eq_right hIO]; exact htp)
              hhO2 (by rw [hhI1]; omega) hnz' with | intro sL h1 => cases h1 with | intro cntEnd hL =>
            rw [hhI1, hnx.2] at hL
            refine Exists.intro sL (Exists.intro cntEnd (And.intro
              (EvalMProg.whileSymStep (t := tIn) (pred := fun a => decide (a = boolSym hA true))
                hs (decide_eq_true hT) (EvalMProg.seq hmod hmv) hL.1)
              (And.intro hL.2.1 (And.intro hL.2.2.1 (And.intro hL.2.2.2.1 (And.intro hL.2.2.2.2.1
                (And.intro hL.2.2.2.2.2.1
                  (And.intro (fun t htI htO => (hL.2.2.2.2.2.2.1 t htI htO).trans (by
                    dsimp only [MState.move, MState.stepTape, MState.write]
                    rw [ite_eq_right htI, ite_eq_right htO]))
                    (And.intro (fun t htO => (hL.2.2.2.2.2.2.2.1 t htO).trans (by
                      dsimp only [MState.move, MState.stepTape, MState.write]; exact ite_eq_right htO)) ?_)))))))))
            dsimp only [parseUnary]
            have hspec := hL.2.2.2.2.2.2.2.2
            cases hp : parseUnary tl with
            | none => rw [hp] at hspec; exact hspec
            | some nr =>
              cases nr with | mk n0 rem0 =>
              rw [hp] at hspec; dsimp only [] at hspec |-
              exact And.intro hspec.1 (And.intro (by omega) hspec.2.2)
    cases hrun (x.length - st.heads tIn) st 0 (Nat.le_refl _) hsp hpos htIn hhO (Nat.zero_le _)
      (fun _ hj => by omega) with | intro sL h1 => cases h1 with | intro cntEnd hL =>
    have hZ := EvalMProg.write (t := tOut) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hL.1).2
    have hspZ := (evalMProg_inSpace hZ).2
    have hspec := hL.2.2.2.2.2.2.2.2
    have huL : IsUnaryLen ((sL.write tOut (Fin.mk 0 (by omega))).tapes tOut) cntEnd := by
      refine And.intro (fun j hj => ?_) ?_
      . dsimp only [MState.write]; rw [ite_eq_left rfl, hL.2.2.1, writeTape_ne _ _ (by omega)]
        exact hL.2.2.2.2.2.1 j hj
      . dsimp only [MState.write]; rw [ite_eq_left rfl, hL.2.2.1, writeTape_self]
    cases hp : parseUnary (x.drop (st.heads tIn)) with
    | none =>
      rw [hp] at hspec
      have hrdZ : Not ((sL.write tOut (Fin.mk 0 (by omega))).read tIn = boolSym hA false) := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_right hIO]; exact hspec
      have hwrF := EvalMProg.write (t := tOk) (v := boolSym hA false) hspZ
      have hc2 : EvalMProg S (.cond tIn (fun a => decide (a = boolSym hA false))
          (.move tIn .right) (.write tOk (boolSym hA false))) _ _ :=
        EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym hA false))
          hspZ (decide_eq_false hrdZ) hwrF
      have hrew := rewind_eval (t := tOut) (evalMProg_inSpace hc2).2
      have hfull : EvalMProg S (parseUnaryProg hA tIn tOut tOk) st _ :=
        EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym hA true))
          hsp (decide_eq_true ht) (EvalMProg.seq hL.1 (EvalMProg.seq hZ (EvalMProg.seq hc2 hrew)))
      refine Exists.intro _ (And.intro hfull
        (And.intro (by dsimp only [MState.setHead, MState.write]; rw [ite_eq_right hIO]; exact hL.2.1)
          (And.intro (MState.setHead_heads_self _ _ _)
            (And.intro (fun t htI htO => by
              dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htO]
              exact hL.2.2.2.2.2.2.1 t htI htO)
              (And.intro (fun t htO htK => by
                dsimp only [MState.setHead, MState.write]; rw [ite_eq_right htK, ite_eq_right htO]
                exact hL.2.2.2.2.2.2.2.1 t htO)
                (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false hA hf))
                  (fun _ => by
                    refine And.intro ?_ (Exists.intro cntEnd (And.intro (by omega) ?_))
                    . dsimp only [MState.read, MState.setHead, MState.write]
                      rw [ite_eq_left rfl, ite_eq_right (fun h => hOK h.symm),
                          ite_eq_right (fun h => hOK h.symm), writeTape_self]
                    . dsimp only [MState.setHead, MState.write]; rw [ite_eq_right hOK]; exact huL)))))))
    | some nr =>
      cases nr with | mk n rem0 =>
      rw [hp] at hspec; dsimp only [] at hspec
      have hcnt : cntEnd = n := by omega
      subst hcnt
      have hrdZ : (sL.write tOut (Fin.mk 0 (by omega))).read tIn = boolSym hA false := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_right hIO]; exact hspec.1
      have hmv := EvalMProg.move (t := tIn) (mv := .right) hspZ (by dsimp only [MState.write, applyMove]; omega)
      have hc2 : EvalMProg S (.cond tIn (fun a => decide (a = boolSym hA false))
          (.move tIn .right) (.write tOk (boolSym hA false))) _ _ :=
        EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym hA false))
          hspZ (decide_eq_true hrdZ) hmv
      have hrew := rewind_eval (t := tOut) (evalMProg_inSpace hc2).2
      have hfull : EvalMProg S (parseUnaryProg hA tIn tOut tOk) st _ :=
        EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym hA true))
          hsp (decide_eq_true ht) (EvalMProg.seq hL.1 (EvalMProg.seq hZ (EvalMProg.seq hc2 hrew)))
      have hhdIn : (((sL.write tOut (Fin.mk 0 (by omega))).move tIn .right).setHead tOut 0).heads tIn =
          sL.heads tIn + 1 := by
        dsimp only [MState.setHead, MState.move, MState.write, applyMove]
        rw [ite_eq_right hIO, ite_eq_left rfl]
      refine Exists.intro _ (And.intro hfull (And.intro (by rw [hhdIn]; omega)
        (And.intro (MState.setHead_heads_self _ _ _)
          (And.intro (fun t htI htO => by
            dsimp only [MState.setHead, MState.move, MState.write]
            rw [ite_eq_right htO, ite_eq_right htI]; exact hL.2.2.2.2.2.2.1 t htI htO)
            (And.intro (fun t htO _ => by
              dsimp only [MState.setHead, MState.move, MState.write]
              rw [ite_eq_right htO]; exact hL.2.2.2.2.2.2.2.1 t htO)
              (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false hA hf))
                (fun _ => by
                  dsimp only []
                  refine And.intro ?_ (And.intro (by rw [hhdIn]; exact hspec.2.2.1)
                    (And.intro huL (by omega)))
                  dsimp only [MState.read, MState.setHead, MState.move, MState.write]
                  rw [ite_eq_right (fun h => hOK h.symm), ite_eq_right (fun h => hOK h.symm),
                      ite_eq_right (fun h => hIK h.symm), hL.2.2.2.2.2.2.2.1 tOk (fun h => hOK h.symm),
                      hL.2.2.2.2.2.2.1 tOk (fun h => hIK h.symm) (fun h => hOK h.symm)]; exact ht)))))))

/-- Unified compositional parse-and-store specification for an `MProg` with an extra tape invariant `Inv`. -/
private def ParseStoreSpec {k alpha S : Nat} {val : Type} (h3 : 3 <= alpha)
    (Inv : MState k alpha -> Prop) (tIn tDst tOk : Fin k) (x : List Bool)
    (p : List Bool -> Option (Prod val (List Bool)))
    (stride : Nat) (Write : val -> (Nat -> Fin alpha) -> Nat -> Prop) (prog : MProg k alpha) : Prop :=
  forall st : MState k alpha,
    Inv st -> st.InSpace S -> st.tapes tIn = initTape alpha h3 x ->
    st.heads tIn <= x.length -> st.heads tDst <= st.heads tIn ->
    (st.read tOk = boolSym h3 true \/ st.read tOk = boolSym h3 false) ->
    exists stEnd : MState k alpha,
      EvalMProg S prog st stEnd /\
      stEnd.heads tIn <= x.length /\ stEnd.heads tDst <= stEnd.heads tIn /\
      (forall t, Not (t = tIn) -> Not (t = tDst) -> stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tDst) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) /\
      (forall j, j < st.heads tDst -> stEnd.tapes tDst j = st.tapes tDst j) /\
      (st.read tOk = boolSym h3 false -> stEnd = st) /\
      (st.read tOk = boolSym h3 true ->
        match p (x.drop (st.heads tIn)) with
        | none => stEnd.read tOk = boolSym h3 false /\ st.heads tDst <= stEnd.heads tDst
        | some (v, rem) => stEnd.read tOk = boolSym h3 true /\ rem = x.drop (stEnd.heads tIn) /\
                           stEnd.heads tDst = st.heads tDst + stride /\
                           Write v (stEnd.tapes tDst) (st.heads tDst))

private theorem parseNMaxEntryProg_spec {k alpha S : Nat} (hA : 5 <= alpha)
    {tIn tDst tOk : Fin k} (x : List Bool) (hx : x.length < S)
    (hID : Not (tIn = tDst)) (hIK : Not (tIn = tOk)) (hDK : Not (tDst = tOk)) :
    ParseStoreSpec (S := S) (by omega) (fun _ => True) tIn tDst tOk x parseNMax 1
      (fun w f base => f base = omegaBarSym hA (NMax.bar w)) (parseNMaxEntryProg hA tIn tDst tOk) := by
  have h3 : 3 <= alpha := by omega
  intro st _ hsp htIn hpos hDle hok
  cases hok with
  | inr hf =>
    have hc : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st st :=
      EvalMProg.condFalse (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
        hsp (by rw [hf]; exact decide_eq_false (boolSym_false_ne_true h3)) (EvalMProg.skip hsp)
    exact Exists.intro st (And.intro hc (And.intro hpos (And.intro hDle (And.intro (fun _ _ _ => rfl)
      (And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ => rfl) (And.intro (fun _ => rfl)
        (fun ht => by rw [hf] at ht; exact False.elim (boolSym_false_ne_true h3 ht)))))))))
  | inl ht =>
    have hread0 : st.read tIn = initTape alpha h3 (x.drop (st.heads tIn)) 0 := by
      dsimp only [MState.read]; rw [htIn, initTape_val_drop_zero]
    cases hd0 : x.drop (st.heads tIn) with
    | nil =>
      have h0 : st.read tIn = Fin.mk 0 (by omega) := by rw [hread0, hd0]; rfl
      have hnf : Not (st.read tIn = boolSym h3 false) := by rw [h0]; exact zero_ne_boolSym h3 false
      have hnt : Not (st.read tIn = boolSym h3 true) := by rw [h0]; exact zero_ne_boolSym h3 true
      have hwr := EvalMProg.write (t := tOk) (v := boolSym h3 false) hsp
      have hev : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st (st.write tOk (boolSym h3 false)) :=
        EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
          hsp (decide_eq_true ht)
          (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
            hsp (decide_eq_false hnf)
            (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
              hsp (decide_eq_false hnt) hwr))
      refine Exists.intro _ (And.intro hev (And.intro hpos (And.intro hDle (And.intro (fun _ _ _ => rfl)
        (And.intro (fun t _ htK => by dsimp only [MState.write]; exact ite_eq_right htK)
          (And.intro (fun _ _ => by dsimp only [MState.write]; rw [ite_eq_right hDK])
            (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false h3 hf))
              (fun _ => by
                dsimp only [parseNMax, MState.read, MState.write]
                rw [ite_eq_left rfl, writeTape_self]; exact And.intro rfl (Nat.le_refl _)))))))))
    | cons b1 tl1 =>
      have hnx1 := drop_cons_next hd0
      cases b1 with
      | false =>
        have hF0 : st.read tIn = boolSym h3 false := by rw [hread0, hd0]; rfl
        have hm1 := EvalMProg.move (t := tIn) (mv := .right) hsp (by dsimp only [applyMove]; omega)
        have hsp1 := (evalMProg_inSpace hm1).2
        have hread1 : (st.move tIn .right).read tIn = initTape alpha h3 tl1 0 := by
          dsimp only [MState.read, MState.move, applyMove]
          rw [ite_eq_left rfl, htIn, initTape_val_drop_zero, hnx1.2]
        cases hd1 : tl1 with
        | nil =>
          have h0 : (st.move tIn .right).read tIn = Fin.mk 0 (by omega) := by rw [hread1, hd1]; rfl
          have hnf : Not ((st.move tIn .right).read tIn = boolSym h3 false) := by
            rw [h0]; exact zero_ne_boolSym h3 false
          have hnt : Not ((st.move tIn .right).read tIn = boolSym h3 true) := by
            rw [h0]; exact zero_ne_boolSym h3 true
          have hwr := EvalMProg.write (t := tOk) (v := boolSym h3 false) hsp1
          have hev : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st _ :=
            EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
              hsp (decide_eq_true ht)
              (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                hsp (decide_eq_true hF0)
                (EvalMProg.seq hm1
                  (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                    hsp1 (decide_eq_false hnf)
                    (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                      hsp1 (decide_eq_false hnt) hwr))))
          refine Exists.intro _ (And.intro hev
            (And.intro (by dsimp only [MState.write, MState.move, applyMove]; rw [ite_eq_left rfl]; omega)
              (And.intro (by dsimp only [MState.write, MState.move, applyMove]
                             rw [ite_eq_right (fun h => hID h.symm), ite_eq_left rfl]; omega)
                (And.intro (fun t htI _ => by dsimp only [MState.write, MState.move]; exact ite_eq_right htI)
                  (And.intro (fun t _ htK => by dsimp only [MState.write, MState.move]; exact ite_eq_right htK)
                    (And.intro (fun _ _ => by dsimp only [MState.write, MState.move]; rw [ite_eq_right hDK])
                      (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false h3 hf))
                        (fun _ => by
                          dsimp only [parseNMax, MState.read, MState.write, MState.move]
                          rw [ite_eq_left rfl, writeTape_self, ite_eq_right (fun h => hID h.symm)]
                          exact And.intro rfl (Nat.le_refl _)))))))))
        | cons b2 tl2 =>
          have hnx2 := drop_cons_next (hnx1.2.trans hd1)
          have hm2 := EvalMProg.move (t := tIn) (mv := .right) hsp1
            (by dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl]; omega)
          have hsp2 := (evalMProg_inSpace hm2).2
          let sym : Fin alpha := if b2 then omegaBarSym hA .zero else omegaBarSym hA .negInf
          have hmod := EvalMProg.modify (t := tDst) (w := fun _ => sym) (mv := fun _ => .right) hsp2
            (by dsimp only [MState.move, applyMove]
                rw [ite_eq_right (fun h => hID h.symm), ite_eq_right (fun h => hID h.symm)]; omega)
          have hbranch : EvalMProg S (.cond tIn (fun a => decide (a = boolSym h3 false))
              (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .negInf) (fun _ => .right)))
              (.cond tIn (fun a => decide (a = boolSym h3 true))
                (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .zero) (fun _ => .right)))
                (.write tOk (boolSym h3 false)))) (st.move tIn .right)
              (((st.move tIn .right).move tIn .right).stepTape tDst sym .right) := by
            cases b2 with
            | false =>
              have hF1 : (st.move tIn .right).read tIn = boolSym h3 false := by rw [hread1, hd1]; rfl
              exact EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                hsp1 (decide_eq_true hF1) (EvalMProg.seq hm2 hmod)
            | true =>
              have hT1 : (st.move tIn .right).read tIn = boolSym h3 true := by rw [hread1, hd1]; rfl
              exact EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                hsp1 (by rw [hT1]; exact decide_eq_false (boolSym_ne_false h3))
                (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                  hsp1 (decide_eq_true hT1) (EvalMProg.seq hm2 hmod))
          have hev : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st _ :=
            EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
              hsp (decide_eq_true ht)
              (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                hsp (decide_eq_true hF0) (EvalMProg.seq hm1 hbranch))
          have hhdI : (((st.move tIn .right).move tIn .right).stepTape tDst sym .right).heads tIn =
              st.heads tIn + 2 := by
            dsimp only [MState.stepTape, MState.move, MState.write, applyMove]
            rw [ite_eq_right hID, ite_eq_left rfl, ite_eq_left rfl]
          have hhdD : (((st.move tIn .right).move tIn .right).stepTape tDst sym .right).heads tDst =
              st.heads tDst + 1 := by
            dsimp only [MState.stepTape, MState.move, MState.write, applyMove]
            rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm), ite_eq_right (fun h => hID h.symm)]
          refine Exists.intro _ (And.intro hev (And.intro (by rw [hhdI]; omega)
            (And.intro (by rw [hhdI, hhdD]; omega)
              (And.intro (fun t htI htD => by
                dsimp only [MState.stepTape, MState.move, MState.write]
                rw [ite_eq_right htD, ite_eq_right htI, ite_eq_right htI])
                (And.intro (fun t htD _ => by
                  dsimp only [MState.stepTape, MState.move, MState.write]; exact ite_eq_right htD)
                  (And.intro (fun j hj => by
                    dsimp only [MState.stepTape, MState.move, MState.write]
                    rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm),
                        ite_eq_right (fun h => hID h.symm)]
                    exact writeTape_ne _ _ (by omega))
                    (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false h3 hf))
                      (fun _ => by
                        have hokE :
                            (((st.move tIn .right).move tIn .right).stepTape tDst sym .right).read tOk =
                            boolSym h3 true := by
                          dsimp only [MState.read, MState.stepTape, MState.move, MState.write]
                          rw [ite_eq_right (fun h => hDK h.symm), ite_eq_right (fun h => hDK h.symm),
                              ite_eq_right (fun h => hIK h.symm), ite_eq_right (fun h => hIK h.symm)]
                          exact ht
                        have htpD :
                            (((st.move tIn .right).move tIn .right).stepTape tDst sym .right).tapes
                              tDst (st.heads tDst) = sym := by
                          dsimp only [MState.stepTape, MState.move, MState.write]
                          rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm),
                              ite_eq_right (fun h => hID h.symm), writeTape_self]
                        cases b2 <;> dsimp only [parseNMax, sym] at htpD |-
                        . exact And.intro hokE (And.intro (by rw [hhdI, hnx2.2]) (And.intro hhdD htpD))
                        . exact And.intro hokE (And.intro (by rw [hhdI, hnx2.2])
                            (And.intro hhdD htpD))))))))))
      | true =>
        have hT0 : st.read tIn = boolSym h3 true := by rw [hread0, hd0]; rfl
        have hm1 := EvalMProg.move (t := tIn) (mv := .right) hsp (by dsimp only [applyMove]; omega)
        have hsp1 := (evalMProg_inSpace hm1).2
        let posLoop : MProg k alpha :=
          .whileSym tIn (fun a => decide (a = boolSym h3 true))
            (.seq (.move tIn .right)
              (.cond tIn (fun a => decide (Not (a.val = 0))) (.move tIn .right)
                (.write tOk (boolSym h3 false))))
        have hposRun : forall (rem : Nat) (s : MState k alpha),
            x.length - s.heads tIn <= rem -> s.InSpace S -> s.heads tIn <= x.length ->
            s.tapes tIn = initTape alpha h3 x -> s.read tOk = boolSym h3 true ->
            exists sL, EvalMProg S posLoop s sL /\
              s.heads tIn <= sL.heads tIn /\ sL.heads tIn <= x.length /\
              (forall t, Not (t = tIn) -> sL.heads t = s.heads t) /\
              (forall t, Not (t = tOk) -> sL.tapes t = s.tapes t) /\
              match parsePos (x.drop (s.heads tIn)) with
              | none => sL.read tOk = boolSym h3 false \/
                        (sL.read tOk = boolSym h3 true /\ Not (sL.read tIn = boolSym h3 false))
              | some (_, rem0) => sL.read tOk = boolSym h3 true /\ sL.read tIn = boolSym h3 false /\
                                  sL.heads tIn < x.length /\ rem0 = x.drop (sL.heads tIn + 1) := by
          intro rem; induction rem with
          | zero =>
            intro s hrem hs hple htp hokS
            have hdrop : x.drop (s.heads tIn) = [] := List.drop_eq_nil_of_le (by omega)
            have h0 : s.read tIn = Fin.mk 0 (by omega) := by
              dsimp only [MState.read]; rw [htp, initTape_val_drop_zero, hdrop]; rfl
            have hnt : Not (s.read tIn = boolSym h3 true) := by rw [h0]; exact zero_ne_boolSym h3 true
            have hnf : Not (s.read tIn = boolSym h3 false) := by rw [h0]; exact zero_ne_boolSym h3 false
            refine Exists.intro s (And.intro
              (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                hs (decide_eq_false hnt))
              (And.intro (Nat.le_refl _) (And.intro hple (And.intro (fun _ _ => rfl)
                (And.intro (fun _ _ => rfl) ?_)))))
            rw [hdrop]; exact Or.inr (And.intro hokS hnf)
          | succ rem ih =>
            intro s hrem hs hple htp hokS
            have hrd : s.read tIn = initTape alpha h3 (x.drop (s.heads tIn)) 0 := by
              dsimp only [MState.read]; rw [htp, initTape_val_drop_zero]
            cases hds : x.drop (s.heads tIn) with
            | nil =>
              have h0 : s.read tIn = Fin.mk 0 (by omega) := by rw [hrd, hds]; rfl
              have hnt : Not (s.read tIn = boolSym h3 true) := by rw [h0]; exact zero_ne_boolSym h3 true
              have hnf : Not (s.read tIn = boolSym h3 false) := by rw [h0]; exact zero_ne_boolSym h3 false
              exact Exists.intro s (And.intro
                (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                  hs (decide_eq_false hnt))
                (And.intro (Nat.le_refl _) (And.intro hple (And.intro (fun _ _ => rfl)
                  (And.intro (fun _ _ => rfl) (Or.inr (And.intro hokS hnf)))))))
            | cons c1 ctl1 =>
              have hnxC1 := drop_cons_next hds
              cases c1 with
              | false =>
                have hF : s.read tIn = boolSym h3 false := by rw [hrd, hds]; rfl
                exact Exists.intro s (And.intro
                  (EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                    hs (by rw [hF]; exact decide_eq_false (boolSym_false_ne_true h3)))
                  (And.intro (Nat.le_refl _) (And.intro hple (And.intro (fun _ _ => rfl)
                    (And.intro (fun _ _ => rfl)
                      (And.intro hokS (And.intro hF (And.intro hnxC1.1 hnxC1.2.symm))))))))
              | true =>
                have hT : s.read tIn = boolSym h3 true := by rw [hrd, hds]; rfl
                have hma := EvalMProg.move (t := tIn) (mv := .right) hs (by dsimp only [applyMove]; omega)
                have hspa := (evalMProg_inSpace hma).2
                have hrda : (s.move tIn .right).read tIn = initTape alpha h3 ctl1 0 := by
                  dsimp only [MState.read, MState.move, applyMove]
                  rw [ite_eq_left rfl, htp, initTape_val_drop_zero, hnxC1.2]
                cases hct : ctl1 with
                | nil =>
                  have h0 : (s.move tIn .right).read tIn = Fin.mk 0 (by omega) := by rw [hrda, hct]; rfl
                  have hwr := EvalMProg.write (t := tOk) (v := boolSym h3 false) hspa
                  have hbd : EvalMProg S (.seq (.move tIn .right)
                      (.cond tIn (fun a => decide (Not (a.val = 0))) (.move tIn .right)
                        (.write tOk (boolSym h3 false)))) s _ :=
                    EvalMProg.seq hma
                      (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (Not (a.val = 0)))
                        hspa (by rw [h0]; rfl) hwr)
                  have hnt' :
                      Not (((s.move tIn .right).write tOk (boolSym h3 false)).read tIn = boolSym h3 true) := by
                    dsimp only [MState.read, MState.write]
                    rw [ite_eq_right hIK]
                    dsimp only [MState.read] at h0
                    rw [h0]; exact zero_ne_boolSym h3 true
                  have hdone : EvalMProg S posLoop ((s.move tIn .right).write tOk (boolSym h3 false)) _ :=
                    EvalMProg.whileSymDone (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                      (evalMProg_inSpace hbd).2 (decide_eq_false hnt')
                  refine Exists.intro _ (And.intro
                    (EvalMProg.whileSymStep (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                      hs (decide_eq_true hT) hbd hdone)
                    (And.intro (by dsimp only [MState.write, MState.move, applyMove]; rw [ite_eq_left rfl]; omega)
                      (And.intro (by dsimp only [MState.write, MState.move, applyMove]; rw [ite_eq_left rfl]; omega)
                        (And.intro (fun t htI => by dsimp only [MState.write, MState.move]; exact ite_eq_right htI)
                          (And.intro (fun t htK => by dsimp only [MState.write, MState.move]; exact ite_eq_right htK)
                            (Or.inl (by dsimp only [MState.read, MState.write]
                                        rw [ite_eq_left rfl, writeTape_self])))))))
                | cons c2 ctl2 =>
                  have hnxC2 := drop_cons_next (hnxC1.2.trans hct)
                  have hnz : Not (((s.move tIn .right).read tIn).val = 0) := by
                    rw [hrda, hct]; cases c2 <;> (intro h; cases h)
                  have hmb := EvalMProg.move (t := tIn) (mv := .right) hspa
                    (by dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl]; omega)
                  have hbd : EvalMProg S (.seq (.move tIn .right)
                      (.cond tIn (fun a => decide (Not (a.val = 0))) (.move tIn .right)
                        (.write tOk (boolSym h3 false)))) s _ :=
                    EvalMProg.seq hma
                      (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (Not (a.val = 0)))
                        hspa (decide_eq_true hnz) hmb)
                  have hh2 : ((s.move tIn .right).move tIn .right).heads tIn = s.heads tIn + 2 := by
                    dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl]
                  cases ih _ (by rw [hh2]; omega) (evalMProg_inSpace hbd).2 (by rw [hh2]; omega) htp
                    (by dsimp only [MState.read, MState.move]
                        rw [ite_eq_right (fun h => hIK h.symm), ite_eq_right (fun h => hIK h.symm)]
                        exact hokS) with
                  | intro sL hsL =>
                    rw [hh2, hnxC2.2] at hsL
                    refine Exists.intro sL (And.intro
                      (EvalMProg.whileSymStep (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                        hs (decide_eq_true hT) hbd hsL.1)
                      (And.intro (by omega) (And.intro hsL.2.2.1
                        (And.intro (fun t htI => (hsL.2.2.2.1 t htI).trans (by
                          dsimp only [MState.move]; rw [ite_eq_right htI, ite_eq_right htI]))
                          (And.intro hsL.2.2.2.2.1 ?_)))))
                    dsimp only [parsePos]
                    have hsp' := hsL.2.2.2.2.2
                    cases hp : parsePos ctl2 with
                    | none => rw [hp] at hsp'; exact hsp'
                    | some qr => cases qr with | mk q r0 => rw [hp] at hsp'; exact hsp'
        have hh1 : (st.move tIn .right).heads tIn = st.heads tIn + 1 := by
          dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl]
        cases hposRun (x.length - (st.heads tIn + 1)) (st.move tIn .right) (by rw [hh1]; exact Nat.le_refl _)
          hsp1 (by rw [hh1]; omega) htIn
          (by dsimp only [MState.read, MState.move]; rw [ite_eq_right (fun h => hIK h.symm)]; exact ht) with
        | intro sL hsL =>
          rw [hh1, hnx1.2] at hsL
          have hspL := (evalMProg_inSpace hsL.1).2
          have hhDL : sL.heads tDst = st.heads tDst := by
            have h1 := hsL.2.2.2.1 tDst (fun h => hID h.symm)
            dsimp only [MState.move] at h1; rw [ite_eq_right (fun h => hID h.symm)] at h1; exact h1
          have hspec := hsL.2.2.2.2.2
          cases hp : parsePos tl1 with
          | none =>
            rw [hp] at hspec
            have hpost : exists sE, EvalMProg S (.cond tOk (fun a => decide (a = boolSym h3 true))
                (.cond tIn (fun a => decide (a = boolSym h3 false))
                  (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .one) (fun _ => .right)))
                  (.write tOk (boolSym h3 false))) .skip) sL sE /\
                sE.heads = sL.heads /\ (forall t, Not (t = tOk) -> sE.tapes t = sL.tapes t) /\
                sE.read tOk = boolSym h3 false := by
              cases hspec with
              | inl hfL =>
                exact Exists.intro sL (And.intro
                  (EvalMProg.condFalse (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
                    hspL (by rw [hfL]; exact decide_eq_false (boolSym_false_ne_true h3))
                    (EvalMProg.skip hspL)) (And.intro rfl (And.intro (fun _ _ => rfl) hfL)))
              | inr htfL =>
                exact Exists.intro (sL.write tOk (boolSym h3 false)) (And.intro
                  (EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
                    hspL (decide_eq_true htfL.1)
                    (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                      hspL (decide_eq_false htfL.2)
                      (EvalMProg.write (t := tOk) (v := boolSym h3 false) hspL)))
                  (And.intro rfl (And.intro (fun t htK => by dsimp only [MState.write]; exact ite_eq_right htK)
                    (by dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]))))
            cases hpost with | intro sE hsE =>
            have hev : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st sE :=
              EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
                hsp (decide_eq_true ht)
                (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                  hsp (by rw [hT0]; exact decide_eq_false (boolSym_ne_false h3))
                  (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                    hsp (decide_eq_true hT0) (EvalMProg.seq hm1 (EvalMProg.seq hsL.1 hsE.1))))
            refine Exists.intro sE (And.intro hev (And.intro (by rw [hsE.2.1]; exact hsL.2.2.1)
              (And.intro (by rw [hsE.2.1, hhDL]; omega)
                (And.intro (fun t htI _ => by
                  rw [hsE.2.1]; have h1 := hsL.2.2.2.1 t htI
                  dsimp only [MState.move] at h1; rw [ite_eq_right htI] at h1; exact h1)
                  (And.intro (fun t _ htK => (hsE.2.2.1 t htK).trans (hsL.2.2.2.2.1 t htK))
                    (And.intro (fun j _ => congrFun ((hsE.2.2.1 tDst hDK).trans (hsL.2.2.2.2.1 tDst hDK)) j)
                      (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false h3 hf))
                        (fun _ => by
                          dsimp only [parseNMax]; rw [hp]
                          exact And.intro hsE.2.2.2 (by rw [hsE.2.1, hhDL]; exact Nat.le_refl _)))))))))
          | some kr =>
            cases kr with | mk k rem0 =>
            rw [hp] at hspec; dsimp only [] at hspec
            have hkpos : 1 <= k := (parsePos_eq_some tl1 hp).1
            have hm2 := EvalMProg.move (t := tIn) (mv := .right) hspL (by dsimp only [applyMove]; omega)
            have hmod := EvalMProg.modify (t := tDst) (w := fun _ => omegaBarSym hA .one)
              (mv := fun _ => .right) (evalMProg_inSpace hm2).2
              (by dsimp only [MState.move, applyMove]; rw [ite_eq_right (fun h => hID h.symm), hhDL]; omega)
            have hpost : EvalMProg S (.cond tOk (fun a => decide (a = boolSym h3 true))
                (.cond tIn (fun a => decide (a = boolSym h3 false))
                  (.seq (.move tIn .right) (.modify tDst (fun _ => omegaBarSym hA .one) (fun _ => .right)))
                  (.write tOk (boolSym h3 false))) .skip) sL _ :=
              EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
                hspL (decide_eq_true hspec.1)
                (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                  hspL (decide_eq_true hspec.2.1) (EvalMProg.seq hm2 hmod))
            have hev : EvalMProg S (parseNMaxEntryProg hA tIn tDst tOk) st _ :=
              EvalMProg.condTrue (t := tOk) (pred := fun a => decide (a = boolSym h3 true))
                hsp (decide_eq_true ht)
                (EvalMProg.condFalse (t := tIn) (pred := fun a => decide (a = boolSym h3 false))
                  hsp (by rw [hT0]; exact decide_eq_false (boolSym_ne_false h3))
                  (EvalMProg.condTrue (t := tIn) (pred := fun a => decide (a = boolSym h3 true))
                    hsp (decide_eq_true hT0) (EvalMProg.seq hm1 (EvalMProg.seq hsL.1 hpost))))
            have hhdI : ((sL.move tIn .right).stepTape tDst (omegaBarSym hA .one) .right).heads tIn =
                sL.heads tIn + 1 := by
              dsimp only [MState.stepTape, MState.move, MState.write, applyMove]
              rw [ite_eq_right hID, ite_eq_left rfl]
            have hhdD : ((sL.move tIn .right).stepTape tDst (omegaBarSym hA .one) .right).heads tDst =
                st.heads tDst + 1 := by
              dsimp only [MState.stepTape, MState.move, MState.write, applyMove]
              rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm), hhDL]
            refine Exists.intro _ (And.intro hev (And.intro (by rw [hhdI]; omega)
              (And.intro (by rw [hhdI, hhdD]; omega)
                (And.intro (fun t htI htD => by
                  dsimp only [MState.stepTape, MState.move, MState.write]; rw [ite_eq_right htD, ite_eq_right htI]
                  have h1 := hsL.2.2.2.1 t htI; dsimp only [MState.move] at h1
                  rw [ite_eq_right htI] at h1; exact h1)
                  (And.intro (fun t htD htK => by
                    dsimp only [MState.stepTape, MState.move, MState.write]; rw [ite_eq_right htD]
                    exact hsL.2.2.2.2.1 t htK)
                    (And.intro (fun j hj => by
                      dsimp only [MState.stepTape, MState.move, MState.write]
                      rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm), hhDL, writeTape_ne _ _ (by omega)]
                      exact congrFun (hsL.2.2.2.2.1 tDst hDK) j)
                      (And.intro (fun hf => by rw [ht] at hf; exact False.elim (boolSym_ne_false h3 hf))
                        (fun _ => by
                          dsimp only [parseNMax]; rw [hp]; dsimp only []
                          refine And.intro ?_ (And.intro (by rw [hhdI]; exact hspec.2.2.2) (And.intro hhdD ?_))
                          . dsimp only [MState.read, MState.stepTape, MState.move, MState.write]
                            rw [ite_eq_right (fun h => hDK h.symm), ite_eq_right (fun h => hDK h.symm),
                                ite_eq_right (fun h => hIK h.symm)]; exact hspec.1
                          . have hbk : NMax.bar (NMax.fin k) = OmegaBar.one := by
                              cases k with | zero => omega | succ _ => rfl
                            dsimp only [MState.stepTape, MState.move, MState.write]
                            rw [ite_eq_left rfl, ite_eq_right (fun h => hID h.symm),
                                hhDL, writeTape_self, hbk]))))))))

private theorem parseForLoop_spec {k alpha S n stride : Nat} {val : Type} (h3 : 3 <= alpha)
    {Inv : MState k alpha -> Prop} {tIn tLim tDst tOk : Fin k} (x : List Bool)
    (p : List Bool -> Option (Prod val (List Bool)))
    (Write : val -> (Nat -> Fin alpha) -> Nat -> Prop)
    (hWriteLocal : forall v f1 f2 base,
      (forall j, j < base + stride -> f1 j = f2 j) -> Write v f1 base -> Write v f2 base)
    (hInvIndep : forall s1 s2 : MState k alpha,
      (forall t, Not (t = tIn) -> Not (t = tLim) -> Not (t = tDst) -> s1.heads t = s2.heads t) ->
      (forall t, Not (t = tDst) -> Not (t = tOk) -> s1.tapes t = s2.tapes t) ->
      Inv s1 -> Inv s2)
    {body : MProg k alpha}
    (hIL : Not (tIn = tLim)) (hID : Not (tIn = tDst)) (hIK : Not (tIn = tOk))
    (hLD : Not (tLim = tDst)) (hLK : Not (tLim = tOk)) (_hDK : Not (tDst = tOk))
    (hn : n < S)
    (hBody : ParseStoreSpec (S := S) h3 Inv tIn tDst tOk x p stride Write body) :
    ParseStoreSpec (S := S) h3
      (fun s => Inv s /\ s.heads tLim = 0 /\ IsUnaryLen (s.tapes tLim) n)
      tIn tDst tOk x (parseFinVec p n) (n * stride)
      (fun f tp base => forall i : Fin n, Write (f i) tp (base + i.val * stride))
      (forUnary tLim body) := by
  intro st hInvAll hsp htIn hpos hDle hok
  have hInv0 := hInvAll.1; have hhL := hInvAll.2.1; have hu := hInvAll.2.2
  have hloop : forall (m : Nat) (s : MState k alpha),
      Inv s -> s.InSpace S -> s.heads tLim + m = n -> s.tapes tLim = st.tapes tLim ->
      s.tapes tIn = initTape alpha h3 x -> s.heads tIn <= x.length -> s.heads tDst <= s.heads tIn ->
      (s.read tOk = boolSym h3 true \/ s.read tOk = boolSym h3 false) ->
      exists sEnd : MState k alpha,
        EvalMProg S (.whileSym tLim (fun a => decide (Not (a.val = 0))) (.seq body (.move tLim .right)))
          s sEnd /\
        sEnd.heads tIn <= x.length /\ sEnd.heads tDst <= sEnd.heads tIn /\
        (forall t, Not (t = tIn) -> Not (t = tLim) -> Not (t = tDst) -> sEnd.heads t = s.heads t) /\
        (forall t, Not (t = tDst) -> Not (t = tOk) -> sEnd.tapes t = s.tapes t) /\
        (forall j, j < s.heads tDst -> sEnd.tapes tDst j = s.tapes tDst j) /\
        (s.read tOk = boolSym h3 false -> sEnd = s.setHead tLim n) /\
        (s.read tOk = boolSym h3 true ->
          match parseFinVec p m (x.drop (s.heads tIn)) with
          | none => sEnd.read tOk = boolSym h3 false /\ s.heads tDst <= sEnd.heads tDst
          | some (f, rem) => sEnd.read tOk = boolSym h3 true /\ rem = x.drop (sEnd.heads tIn) /\
                             sEnd.heads tDst = s.heads tDst + m * stride /\
                             forall i : Fin m, Write (f i) (sEnd.tapes tDst) (s.heads tDst + i.val * stride)) := by
    intro m; induction m with
    | zero =>
      intro s _ hs hsm htpL _ hposS hDleS hokS
      have hhL' : s.heads tLim = n := by omega
      have hdone : EvalMProg S (.whileSym tLim (fun a => decide (Not (a.val = 0)))
          (.seq body (.move tLim .right))) s s :=
        EvalMProg.whileSymDone (t := tLim) (pred := fun a => decide (Not (a.val = 0))) hs
          (decide_eq_false (fun h => h (by dsimp only [MState.read]; rw [hhL', htpL]; exact hu.2)))
      exact Exists.intro s (And.intro hdone (And.intro hposS (And.intro hDleS (And.intro (fun _ _ _ _ => rfl)
        (And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ => rfl)
          (And.intro (fun _ => by rw [<- hhL', s.setHead_same tLim])
            (fun ht => And.intro ht (And.intro rfl (And.intro (by rw [Nat.zero_mul, Nat.add_zero])
              (fun i => Fin.elim0 i)))))))))))
    | succ m ih =>
      intro s hInvS hs hsm htpL htpI hposS hDleS hokS
      have hltL : s.heads tLim < n := by omega
      have hpL : decide (Not ((s.read tLim).val = 0)) = true :=
        decide_eq_true (by dsimp only [MState.read]; rw [htpL]; exact hu.1 _ hltL)
      cases hBody s hInvS hs htpI hposS hDleS hokS with | intro s1 hs1 =>
      have hsp1 := (evalMProg_inSpace hs1.1).2
      have hhL1 : s1.heads tLim = s.heads tLim := hs1.2.2.2.1 tLim (fun h => hIL h.symm) hLD
      have hmv := EvalMProg.move (t := tLim) (mv := .right) hsp1 (by dsimp only [applyMove]; omega)
      have hsp2 := (evalMProg_inSpace hmv).2
      have hhL2 : (s1.move tLim .right).heads tLim = s.heads tLim + 1 := by
        dsimp only [MState.move, applyMove]; rw [ite_eq_left rfl, hhL1]
      have htpL2 : (s1.move tLim .right).tapes tLim = st.tapes tLim :=
        (hs1.2.2.2.2.1 tLim hLD hLK).trans htpL
      have htpI2 : (s1.move tLim .right).tapes tIn = initTape alpha h3 x :=
        (hs1.2.2.2.2.1 tIn hID hIK).trans htpI
      have hhI2 : (s1.move tLim .right).heads tIn = s1.heads tIn := by
        dsimp only [MState.move]; exact ite_eq_right hIL
      have hhD2 : (s1.move tLim .right).heads tDst = s1.heads tDst := by
        dsimp only [MState.move]; exact ite_eq_right (fun h => hLD h.symm)
      have hok2 : (s1.move tLim .right).read tOk = s1.read tOk := by
        dsimp only [MState.read, MState.move]; rw [ite_eq_right (fun h => hLK h.symm)]
      have hInv2 : Inv (s1.move tLim .right) := hInvIndep s (s1.move tLim .right)
        (fun t htI htL htD => by
          dsimp only [MState.move]; rw [ite_eq_right htL]; exact (hs1.2.2.2.1 t htI htD).symm)
        (fun t htD htK => (hs1.2.2.2.2.1 t htD htK).symm) hInvS
      have hok1 : s1.read tOk = boolSym h3 true \/ s1.read tOk = boolSym h3 false := by
        cases hokS with
        | inr hf => rw [hs1.2.2.2.2.2.2.1 hf]; exact Or.inr hf
        | inl ht =>
          have hsp' := hs1.2.2.2.2.2.2.2 ht
          cases hp : p (x.drop (s.heads tIn)) with
          | none => rw [hp] at hsp'; exact Or.inr hsp'.1
          | some vr => rw [hp] at hsp'; exact Or.inl hsp'.1
      have hDle1 : s.heads tDst <= s1.heads tDst := by
        cases hokS with
        | inr hf => rw [hs1.2.2.2.2.2.2.1 hf]; exact Nat.le_refl _
        | inl ht =>
          have hsp' := hs1.2.2.2.2.2.2.2 ht
          cases hp : p (x.drop (s.heads tIn)) with
          | none => rw [hp] at hsp'; exact hsp'.2
          | some vr => rw [hp] at hsp'; omega
      cases ih (s1.move tLim .right) hInv2 hsp2 (by rw [hhL2]; omega) htpL2 htpI2
        (by rw [hhI2]; exact hs1.2.1) (by rw [hhI2, hhD2]; exact hs1.2.2.1) (by rw [hok2]; exact hok1) with
      | intro sEnd hsEnd =>
      refine Exists.intro sEnd (And.intro (EvalMProg.whileSymStep hs hpL (EvalMProg.seq hs1.1 hmv) hsEnd.1)
        (And.intro hsEnd.2.1 (And.intro hsEnd.2.2.1
          (And.intro (fun t htI htL htD => (hsEnd.2.2.2.1 t htI htL htD).trans (by
            dsimp only [MState.move]; rw [ite_eq_right htL]; exact hs1.2.2.2.1 t htI htD))
            (And.intro (fun t htD htK => (hsEnd.2.2.2.2.1 t htD htK).trans (hs1.2.2.2.2.1 t htD htK))
              (And.intro (fun j hj => (hsEnd.2.2.2.2.2.1 j (by rw [hhD2]; omega)).trans
                (hs1.2.2.2.2.2.1 j hj))
                (And.intro (fun hf => by
                  have h1 := hs1.2.2.2.2.2.2.1 hf
                  have h2 := hsEnd.2.2.2.2.2.2.1 (by rw [hok2, h1]; exact hf)
                  rw [h1] at h2; rw [h2]; dsimp only [MState.setHead, MState.move]; congr 1; funext t'
                  by_cases ht' : t' = tLim
                  . subst ht'; simp only [ite_true]
                  . simp only [ite_eq_right ht'])
                  (fun ht => by
                    dsimp only [parseFinVec]
                    have hsp1' := hs1.2.2.2.2.2.2.2 ht
                    cases hp1 : p (x.drop (s.heads tIn)) with
                    | none =>
                      rw [hp1] at hsp1'
                      have h2 := hsEnd.2.2.2.2.2.2.1 (by rw [hok2]; exact hsp1'.1)
                      rw [h2]; refine And.intro ?_ (by
                        dsimp only [MState.setHead, MState.move]
                        rw [ite_eq_right (fun h => hLD h.symm), ite_eq_right (fun h => hLD h.symm)]
                        exact hsp1'.2)
                      dsimp only [MState.read, MState.setHead, MState.move]
                      rw [ite_eq_right (fun h => hLK h.symm), ite_eq_right (fun h => hLK h.symm)]
                      exact hsp1'.1
                    | some vr =>
                      cases vr with | mk v r1 =>
                      rw [hp1] at hsp1'; dsimp only [] at hsp1' |-
                      have hsp2' := hsEnd.2.2.2.2.2.2.2 (by rw [hok2]; exact hsp1'.1)
                      rw [hhI2, <- hsp1'.2.1] at hsp2'
                      cases hp2 : parseFinVec p m r1 with
                      | none =>
                        rw [hp2] at hsp2'; rw [hhD2] at hsp2'; exact And.intro hsp2'.1 (by omega)
                      | some fr =>
                        cases fr with | mk f' rem' =>
                        rw [hp2] at hsp2'; dsimp only [] at hsp2' |-; rw [hhD2] at hsp2'
                        refine And.intro hsp2'.1 (And.intro hsp2'.2.1
                          (And.intro (by rw [hsp2'.2.2.1, hsp1'.2.2.1, Nat.succ_mul]; omega) (fun i => ?_)))
                        cases i using Fin.cases with
                        | zero =>
                          dsimp only [Fin.cases_zero, Fin.val_zero]; rw [Nat.zero_mul, Nat.add_zero]
                          exact hWriteLocal v (s1.tapes tDst) (sEnd.tapes tDst) (s.heads tDst)
                            (fun j hj => (hsEnd.2.2.2.2.2.1 j (by rw [hhD2, hsp1'.2.2.1]; exact hj)).symm)
                            hsp1'.2.2.2
                        | succ i' =>
                          dsimp only [Fin.cases_succ, Fin.val_succ]
                          have hidx : s.heads tDst + (i'.val + 1) * stride =
                              s1.heads tDst + i'.val * stride := by
                            rw [hsp1'.2.2.1, Nat.succ_mul]; omega
                          rw [hidx]; exact hsp2'.2.2.2 i'))))))))
  cases hloop n st hInv0 hsp (by omega) rfl htIn hpos hDle hok with | intro sEnd hsEnd =>
  have hrew := rewind_eval (t := tLim) (evalMProg_inSpace hsEnd.1).2
  refine Exists.intro (sEnd.setHead tLim 0) (And.intro (EvalMProg.seq hsEnd.1 hrew)
    (And.intro (by rw [MState.setHead_heads_ne _ _ hIL]; exact hsEnd.2.1)
      (And.intro (by rw [MState.setHead_heads_ne _ _ (fun h => hLD h.symm),
                         MState.setHead_heads_ne _ _ hIL]; exact hsEnd.2.2.1)
        (And.intro (fun t htI htD => by
          by_cases htL : t = tLim
          . subst htL; rw [MState.setHead_heads_self, hhL]
          . rw [MState.setHead_heads_ne _ _ htL]; exact hsEnd.2.2.2.1 t htI htL htD)
          (And.intro hsEnd.2.2.2.2.1 (And.intro hsEnd.2.2.2.2.2.1
            (And.intro (fun hf => by
              rw [hsEnd.2.2.2.2.2.2.1 hf, MState.setHead_setHead, <- hhL, st.setHead_same tLim])
              (fun ht => by
                have hsp' := hsEnd.2.2.2.2.2.2.2 ht
                cases hp : parseFinVec p n (x.drop (st.heads tIn)) with
                | none =>
                  rw [hp] at hsp'
                  refine And.intro ?_ (by rw [MState.setHead_heads_ne _ _ (fun h => hLD h.symm)]
                                          exact hsp'.2)
                  dsimp only [MState.read, MState.setHead]
                  rw [ite_eq_right (fun h => hLK h.symm)]; exact hsp'.1
                | some fr =>
                  cases fr with | mk f rem =>
                  rw [hp] at hsp'; dsimp only [] at hsp' |-
                  refine And.intro ?_
                    (And.intro (by rw [MState.setHead_heads_ne _ _ hIL]; exact hsp'.2.1)
                      (And.intro (by rw [MState.setHead_heads_ne _ _ (fun h => hLD h.symm)]
                                     exact hsp'.2.2.1) hsp'.2.2.2))
                  dsimp only [MState.read, MState.setHead]
                  rw [ite_eq_right (fun h => hLK h.symm)]; exact hsp'.1))))))))

private theorem parseVecRewind_eval {k alpha S n : Nat} (hA : 5 <= alpha)
    {tIn tLim tDst tOk : Fin k} {st : MState k alpha} (x : List Bool)
    (hIL : Not (tIn = tLim)) (hID : Not (tIn = tDst)) (hIK : Not (tIn = tOk))
    (hLD : Not (tLim = tDst)) (hLK : Not (tLim = tOk)) (hDK : Not (tDst = tOk))
    (hsp : st.InSpace S) (htIn : st.tapes tIn = initTape alpha (by omega) x)
    (hpos : st.heads tIn <= x.length) (hhD : st.heads tDst = 0)
    (hhL : st.heads tLim = 0) (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) (hx : x.length < S)
    (hok : st.read tOk = boolSym (by omega) true \/ st.read tOk = boolSym (by omega) false) :
    exists stEnd : MState k alpha,
      EvalMProg S (.seq (forUnary tLim (parseNMaxEntryProg hA tIn tDst tOk)) (rewind tDst)) st stEnd /\
      stEnd.heads tIn <= x.length /\ stEnd.heads tDst = 0 /\
      (forall t, Not (t = tIn) -> stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tDst) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) /\
      (st.read tOk = boolSym (by omega) false -> stEnd = st) /\
      (st.read tOk = boolSym (by omega) true ->
        match parseFinVec parseNMax n (x.drop (st.heads tIn)) with
        | none => stEnd.read tOk = boolSym (by omega) false
        | some (f, rem) => stEnd.read tOk = boolSym (by omega) true /\ rem = x.drop (stEnd.heads tIn) /\
                           forall i : Fin n, stEnd.tapes tDst i.val = omegaBarSym hA (NMax.bar (f i))) := by
  have h3 : 3 <= alpha := by omega
  have h1 := parseForLoop_spec (S := S) (n := n) (stride := 1) h3 x parseNMax
    (fun w f base => f base = omegaBarSym hA (NMax.bar w))
    (fun _ _ _ base hloc hw => by rw [<- hloc base (by omega)]; exact hw) (fun _ _ _ _ _ => trivial)
    hIL hID hIK hLD hLK hDK hn (parseNMaxEntryProg_spec hA x hx hID hIK hDK)
    st (And.intro trivial (And.intro hhL hu)) hsp htIn hpos (by omega) hok
  cases h1 with | intro s1 hs1 =>
  have hrew := rewind_eval (t := tDst) (evalMProg_inSpace hs1.1).2
  refine Exists.intro (s1.setHead tDst 0) (And.intro (EvalMProg.seq hs1.1 hrew)
    (And.intro (by rw [MState.setHead_heads_ne _ _ hID]; exact hs1.2.1)
      (And.intro (MState.setHead_heads_self _ _ _)
        (And.intro (fun t htI => by
          by_cases htD : t = tDst
          . subst htD; rw [MState.setHead_heads_self, hhD]
          . rw [MState.setHead_heads_ne _ _ htD]; exact hs1.2.2.2.1 t htI htD)
          (And.intro hs1.2.2.2.2.1
            (And.intro (fun hf => by rw [hs1.2.2.2.2.2.2.1 hf, <- hhD, st.setHead_same tDst])
              (fun ht => by
                have hsp' := hs1.2.2.2.2.2.2.2 ht
                cases hp : parseFinVec parseNMax n (x.drop (st.heads tIn)) with
                | none =>
                  rw [hp] at hsp'; dsimp only [MState.read, MState.setHead]
                  rw [ite_eq_right (fun h => hDK h.symm)]; exact hsp'.1
                | some fr =>
                  cases fr with | mk f rem =>
                  rw [hp] at hsp'; dsimp only [] at hsp' |-
                  refine And.intro (by dsimp only [MState.read, MState.setHead]
                                       rw [ite_eq_right (fun h => hDK h.symm)]; exact hsp'.1)
                    (And.intro (by rw [MState.setHead_heads_ne _ _ hID]; exact hsp'.2.1) (fun i => ?_))
                  have hi := hsp'.2.2.2 i; rw [hhD, Nat.zero_add, Nat.mul_one] at hi; exact hi)))))))

private theorem parseTransRewind_eval {k alpha S sig q : Nat} (hA : 5 <= alpha)
    {tIn tSig tQ tQ2 tDst tOk : Fin k} {st : MState k alpha} (x : List Bool)
    (hIS : Not (tIn = tSig)) (hIQ : Not (tIn = tQ)) (hIQ2 : Not (tIn = tQ2))
    (hID : Not (tIn = tDst)) (hIK : Not (tIn = tOk))
    (hSQ : Not (tSig = tQ)) (hSQ2 : Not (tSig = tQ2))
    (hSD : Not (tSig = tDst)) (hSK : Not (tSig = tOk))
    (hQQ2 : Not (tQ = tQ2)) (hQD : Not (tQ = tDst)) (hQK : Not (tQ = tOk))
    (hQ2D : Not (tQ2 = tDst)) (hQ2K : Not (tQ2 = tOk)) (hDK : Not (tDst = tOk))
    (hsp : st.InSpace S) (htIn : st.tapes tIn = initTape alpha (by omega) x)
    (hpos : st.heads tIn <= x.length) (hhD : st.heads tDst = 0)
    (hhS : st.heads tSig = 0) (hhQ : st.heads tQ = 0) (hhQ2 : st.heads tQ2 = 0)
    (hsig : sig < S) (hq : q < S)
    (huS : IsUnaryLen (st.tapes tSig) sig) (huQ : IsUnaryLen (st.tapes tQ) q)
    (huQ2 : IsUnaryLen (st.tapes tQ2) q) (hx : x.length < S)
    (hok : st.read tOk = boolSym (by omega) true \/ st.read tOk = boolSym (by omega) false) :
    exists stEnd : MState k alpha,
      EvalMProg S (.seq (forUnary tSig (forUnary tQ (forUnary tQ2
        (parseNMaxEntryProg hA tIn tDst tOk)))) (rewind tDst)) st stEnd /\
      stEnd.heads tIn <= x.length /\ stEnd.heads tDst = 0 /\
      (forall t, Not (t = tIn) -> stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tDst) -> Not (t = tOk) -> stEnd.tapes t = st.tapes t) /\
      (st.read tOk = boolSym (by omega) false -> stEnd = st) /\
      (st.read tOk = boolSym (by omega) true ->
        match parseFinVec (parseFinVec (parseFinVec parseNMax q) q) sig (x.drop (st.heads tIn)) with
        | none => stEnd.read tOk = boolSym (by omega) false
        | some (T, rem) => stEnd.read tOk = boolSym (by omega) true /\ rem = x.drop (stEnd.heads tIn) /\
                           forall (a : Fin sig) (p r : Fin q),
                             stEnd.tapes tDst ((a.val * q + p.val) * q + r.val) =
                               omegaBarSym hA (NMax.bar (T a p r))) := by
  have h3 : 3 <= alpha := by omega
  have hL1 := parseForLoop_spec (S := S) (n := q) (stride := 1) h3 x parseNMax
    (fun w f b => f b = omegaBarSym hA (NMax.bar w))
    (fun _ _ _ b hloc hw => by rw [<- hloc b (by omega)]; exact hw) (fun _ _ _ _ _ => trivial)
    hIQ2 hID hIK hQ2D hQ2K hDK hq (parseNMaxEntryProg_spec hA x hx hID hIK hDK)
  have hL2 := parseForLoop_spec (S := S) (n := q) (stride := q * 1) h3 x (parseFinVec parseNMax q)
    (fun v f b => forall r : Fin q, f (b + r.val * 1) = omegaBarSym hA (NMax.bar (v r)))
    (fun v f1 f2 b hloc hw r => by
      have hlt : b + r.val * 1 < b + q * 1 := by have := r.isLt; omega
      rw [<- hloc _ hlt]; exact hw r)
    (fun s1 s2 hhd htp h => And.intro trivial
      (And.intro (by rw [<- hhd tQ2 (fun e => hIQ2 e.symm) (fun e => hQQ2 e.symm) hQ2D]; exact h.2.1)
        (by rw [<- htp tQ2 hQ2D hQ2K]; exact h.2.2)))
    hIQ hID hIK hQD hQK hDK hq hL1
  have hL3 := parseForLoop_spec (S := S) (n := sig) (stride := q * (q * 1)) h3 x
    (parseFinVec (parseFinVec parseNMax q) q)
    (fun M f b => forall p : Fin q, forall r : Fin q,
      f (b + p.val * (q * 1) + r.val * 1) = omegaBarSym hA (NMax.bar (M p r)))
    (fun M f1 f2 b hloc hw p r => by
      have hlt : b + p.val * (q * 1) + r.val * 1 < b + q * (q * 1) := by
        have hp := p.isLt; have hr := r.isLt; rw [Nat.mul_one] at *; rw [Nat.mul_one]
        have hm : (p.val + 1) * q <= q * q := Nat.mul_le_mul_right q hp
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      rw [<- hloc _ hlt]; exact hw p r)
    (fun s1 s2 hhd htp h =>
      And.intro (And.intro trivial
        (And.intro (by rw [<- hhd tQ2 (fun e => hIQ2 e.symm) (fun e => hSQ2 e.symm) hQ2D]; exact h.1.2.1)
          (by rw [<- htp tQ2 hQ2D hQ2K]; exact h.1.2.2)))
        (And.intro (by rw [<- hhd tQ (fun e => hIQ e.symm) (fun e => hSQ e.symm) hQD]; exact h.2.1)
          (by rw [<- htp tQ hQD hQK]; exact h.2.2)))
    hIS hID hIK hSD hSK hDK hsig hL2
  have hInvSt : ((True /\ st.heads tQ2 = 0 /\ IsUnaryLen (st.tapes tQ2) q) /\
      st.heads tQ = 0 /\ IsUnaryLen (st.tapes tQ) q) /\
      st.heads tSig = 0 /\ IsUnaryLen (st.tapes tSig) sig :=
    And.intro (And.intro (And.intro trivial (And.intro hhQ2 huQ2)) (And.intro hhQ huQ)) (And.intro hhS huS)
  cases hL3 st hInvSt hsp htIn hpos (by omega) hok with | intro s1 hs1 =>
  have hrew := rewind_eval (t := tDst) (evalMProg_inSpace hs1.1).2
  refine Exists.intro (s1.setHead tDst 0) (And.intro (EvalMProg.seq hs1.1 hrew)
    (And.intro (by rw [MState.setHead_heads_ne _ _ hID]; exact hs1.2.1)
      (And.intro (MState.setHead_heads_self _ _ _)
        (And.intro (fun t htI => by
          by_cases htD : t = tDst
          . subst htD; rw [MState.setHead_heads_self, hhD]
          . rw [MState.setHead_heads_ne _ _ htD]; exact hs1.2.2.2.1 t htI htD)
          (And.intro hs1.2.2.2.2.1
            (And.intro (fun hf => by rw [hs1.2.2.2.2.2.2.1 hf, <- hhD, st.setHead_same tDst])
              (fun ht => by
                have hsp' := hs1.2.2.2.2.2.2.2 ht
                cases hp : parseFinVec (parseFinVec (parseFinVec parseNMax q) q) sig
                    (x.drop (st.heads tIn)) with
                | none =>
                  rw [hp] at hsp'; dsimp only [MState.read, MState.setHead]
                  rw [ite_eq_right (fun h => hDK h.symm)]; exact hsp'.1
                | some tr =>
                  cases tr with | mk T rem =>
                  rw [hp] at hsp'; dsimp only [] at hsp' |-
                  refine And.intro (by dsimp only [MState.read, MState.setHead]
                                       rw [ite_eq_right (fun h => hDK h.symm)]; exact hsp'.1)
                    (And.intro (by rw [MState.setHead_heads_ne _ _ hID]; exact hsp'.2.1) (fun a p r => ?_))
                  have ha := hsp'.2.2.2 a p r
                  have hidx : st.heads tDst + a.val * (q * (q * 1)) + p.val * (q * 1) + r.val * 1 =
                      (a.val * q + p.val) * q + r.val := by
                    rw [hhD, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
                  rw [hidx] at ha; exact ha)))))))

/-! ## Section 2: Pair Parser Evaluation and `ValidPairLang` in `PSPACE` -/

private theorem isUnaryLen_writeZero {alpha : Nat} (hA : 3 <= alpha) (f : Nat -> Fin alpha) :
    IsUnaryLen (writeTape f 0 (Fin.mk 0 (by omega))) 0 :=
  And.intro (fun _ hi => by omega) (by rw [writeTape_self])

private theorem PairParserTapes.neAt {k : Nat} {T : PairParserTapes k} (hD : T.Distinct)
    (a b : Nat) (ha : a < 12 := by omega) (hb : b < 12 := by omega)
    (hab : Not (a = b) := by omega) : Not (T.atNat a = T.atNat b) :=
  fun heq => hab (congrArg Fin.val (hD (Fin.mk a ha) (Fin.mk b hb) heq))

private theorem PairParserTapes.hhAt {k alpha : Nat} {T : PairParserTapes k} {st : MState k alpha}
    (hH : forall i : Fin 12, st.heads (T.idx i) = 0) (a : Nat) (ha : a < 12 := by omega) :
    st.heads (T.atNat a) = 0 :=
  hH (Fin.mk a ha)

/-- Big-step correctness of `parsePairProg`: evaluates in space `S > x.length`, sets `T.tOk = true`
    iff `decodeMaxPlusPair x = some P`, establishes `ParsedPairTapes` on valid inputs, and preserves
    all tapes and heads outside `T`. -/
theorem parsePairProg_eval {k alpha S : Nat} (hA : 5 <= alpha) (T : PairParserTapes k)
    (hD : T.Distinct) {st : MState k alpha} (x : List Bool)
    (hsp : st.InSpace S) (htIn : st.tapes T.tIn = initTape alpha (by omega) x)
    (hx : x.length < S) (hHeads0 : forall i : Fin 12, st.heads (T.idx i) = 0) :
    exists stEnd : MState k alpha,
      EvalMProg S (parsePairProg hA T) st stEnd /\
      stEnd.heads T.tIn = 0 /\ stEnd.tapes T.tIn = initTape alpha (by omega) x /\
      stEnd.heads T.tQ2 = 0 /\ stEnd.heads T.tOk = 0 /\
      (forall t, (forall i : Fin 12, Not (t = T.idx i)) ->
        stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) /\
      match decodeMaxPlusPair x with
      | none => stEnd.read T.tOk = boolSym (by omega) false
      | some P => stEnd.read T.tOk = boolSym (by omega) true /\
                  ParsedPairTapes hA T.tSig T.tQA T.tQB T.tInitA T.tFinalA T.tTransA
                    T.tInitB T.tFinalB T.tTransB P stEnd := by
  have h3 : 3 <= alpha := by omega
  let ne (a b : Nat) (ha : a < 12 := by omega) (hb : b < 12 := by omega)
      (hab : Not (a = b) := by omega) : Not (T.atNat a = T.atNat b) := T.neAt hD a b ha hb hab
  let hh (a : Nat) (ha : a < 12 := by omega) : st.heads (T.atNat a) = 0 := T.hhAt hHeads0 a ha
  have hInit0 := EvalMProg.write (t := T.tOk) (v := boolSym h3 true) hsp
  have hInit1 := EvalMProg.write (t := T.tSig) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hInit0).2
  have hInit2 := EvalMProg.write (t := T.tQA) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hInit1).2
  have hInit3 := EvalMProg.write (t := T.tQB) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hInit2).2
  let s0 := (((st.write T.tOk (boolSym h3 true)).write T.tSig (Fin.mk 0 (by omega))).write
    T.tQA (Fin.mk 0 (by omega))).write T.tQB (Fin.mk 0 (by omega))
  have h0_tp : forall t, Not (t = T.tOk) -> Not (t = T.tSig) -> Not (t = T.tQA) ->
      Not (t = T.tQB) -> s0.tapes t = st.tapes t := by
    intro t hk hs ha hb; dsimp only [s0, MState.write]
    rw [ite_eq_right hb, ite_eq_right ha, ite_eq_right hs, ite_eq_right hk]
  have h0_in : s0.tapes T.tIn = initTape alpha h3 x :=
    (h0_tp T.tIn (ne 0 11) (ne 0 1) (ne 0 2) (ne 0 3)).trans htIn
  have h0_ok : s0.read T.tOk = boolSym h3 true := by
    dsimp only [MState.read, s0, MState.write]
    rw [ite_eq_right (show Not (T.tOk = T.tQB) from ne 11 3),
        ite_eq_right (show Not (T.tOk = T.tQA) from ne 11 2),
        ite_eq_right (show Not (T.tOk = T.tSig) from ne 11 1), ite_eq_left rfl, writeTape_self]
  have h0_uQA : IsUnaryLen (s0.tapes T.tQA) 0 := by
    dsimp only [s0, MState.write]
    rw [ite_eq_right (show Not (T.tQA = T.tQB) from ne 2 3), ite_eq_left rfl,
        show st.heads T.tQA = 0 from hh 2]
    exact isUnaryLen_writeZero h3 _
  have h0_uQB : IsUnaryLen (s0.tapes T.tQB) 0 := by
    dsimp only [s0, MState.write]; rw [ite_eq_left rfl, show st.heads T.tQB = 0 from hh 3]
    exact isUnaryLen_writeZero h3 _
  cases parseUnaryProg_eval (tIn := T.tIn) (tOut := T.tSig) (tOk := T.tOk) h3 x
      (ne 0 1) (ne 0 11) (ne 1 11) (evalMProg_inSpace hInit3).2 h0_in
      (by change st.heads T.tIn <= _; rw [show st.heads T.tIn = 0 from hh 0]; exact Nat.zero_le _) hx (hh 1)
      (Or.inl h0_ok) with | intro s1 hs1 =>
  have h1_in : s1.tapes T.tIn = initTape alpha h3 x := (hs1.2.2.2.2.1 T.tIn (ne 0 1) (ne 0 11)).trans h0_in
  have h1_ok : s1.read T.tOk = boolSym h3 true \/ s1.read T.tOk = boolSym h3 false := by
    have h := hs1.2.2.2.2.2.2 h0_ok; cases hp : parseUnary (x.drop (s0.heads T.tIn)) with
    | none => rw [hp] at h; exact Or.inr h.1 | some _ => rw [hp] at h; exact Or.inl h.1
  have h1_uSig : exists mS, mS <= x.length /\ IsUnaryLen (s1.tapes T.tSig) mS := by
    have h := hs1.2.2.2.2.2.2 h0_ok; cases hp : parseUnary (x.drop (s0.heads T.tIn)) with
    | none => rw [hp] at h; exact h.2 | some nr => rw [hp] at h; exact Exists.intro nr.1 (And.intro h.2.2.2 h.2.2.1)
  cases parseUnaryProg_eval (tIn := T.tIn) (tOut := T.tQA) (tOk := T.tOk) h3 x
      (ne 0 2) (ne 0 11) (ne 2 11) (evalMProg_inSpace hs1.1).2 h1_in hs1.2.1 hx
      (by rw [hs1.2.2.2.1 T.tQA (ne 2 0) (ne 2 1)]; exact hh 2) h1_ok with | intro s2 hs2 =>
  have h2_in : s2.tapes T.tIn = initTape alpha h3 x := (hs2.2.2.2.2.1 T.tIn (ne 0 2) (ne 0 11)).trans h1_in
  have h2_ok : s2.read T.tOk = boolSym h3 true \/ s2.read T.tOk = boolSym h3 false := by
    cases h1_ok with
    | inr hf => rw [hs2.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs2.2.2.2.2.2.2 ht; cases hp : parseUnary (x.drop (s1.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h.1 | some _ => rw [hp] at h; exact Or.inl h.1
  have h2_uQA : exists mA, mA <= x.length /\ IsUnaryLen (s2.tapes T.tQA) mA := by
    cases h1_ok with
    | inr hf =>
      rw [hs2.2.2.2.2.2.1 hf, hs1.2.2.2.2.1 T.tQA (ne 2 1) (ne 2 11)]
      exact Exists.intro 0 (And.intro (Nat.zero_le _) h0_uQA)
    | inl ht =>
      have h := hs2.2.2.2.2.2.2 ht; cases hp : parseUnary (x.drop (s1.heads T.tIn)) with
      | none => rw [hp] at h; exact h.2 | some nr => rw [hp] at h; exact Exists.intro nr.1 (And.intro h.2.2.2 h.2.2.1)
  cases parseUnaryProg_eval (tIn := T.tIn) (tOut := T.tQB) (tOk := T.tOk) h3 x
      (ne 0 3) (ne 0 11) (ne 3 11) (evalMProg_inSpace hs2.1).2 h2_in hs2.2.1 hx
      (by rw [hs2.2.2.2.1 T.tQB (ne 3 0) (ne 3 2), hs1.2.2.2.1 T.tQB (ne 3 0) (ne 3 1)]; exact hh 3) h2_ok with
  | intro s3 hs3 =>
  have h3_in : s3.tapes T.tIn = initTape alpha h3 x := (hs3.2.2.2.2.1 T.tIn (ne 0 3) (ne 0 11)).trans h2_in
  have h3_ok : s3.read T.tOk = boolSym h3 true \/ s3.read T.tOk = boolSym h3 false := by
    cases h2_ok with
    | inr hf => rw [hs3.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs3.2.2.2.2.2.2 ht; cases hp : parseUnary (x.drop (s2.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h.1 | some _ => rw [hp] at h; exact Or.inl h.1
  cases h1_uSig with | intro mS hmS => cases h2_uQA with | intro mA hmA =>
  have h3_uQB : exists mB, mB <= x.length /\ IsUnaryLen (s3.tapes T.tQB) mB := by
    cases h2_ok with
    | inr hf =>
      rw [hs3.2.2.2.2.2.1 hf, hs2.2.2.2.2.1 T.tQB (ne 3 2) (ne 3 11),
          hs1.2.2.2.2.1 T.tQB (ne 3 1) (ne 3 11)]
      exact Exists.intro 0 (And.intro (Nat.zero_le _) h0_uQB)
    | inl ht =>
      have h := hs3.2.2.2.2.2.2 ht; cases hp : parseUnary (x.drop (s2.heads T.tIn)) with
      | none => rw [hp] at h; exact h.2 | some nr => rw [hp] at h; exact Exists.intro nr.1 (And.intro h.2.2.2 h.2.2.1)
  cases h3_uQB with | intro mB hmB =>
  let h3_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s3.heads (T.atNat a) = 0 := by
    by_cases h3a : a = 3
    . subst h3a; exact hs3.2.2.1
    . rw [hs3.2.2.2.1 _ (ne a 0 ha (by omega) ha0) (ne a 3 ha (by omega) h3a)]
      by_cases h2a : a = 2
      . subst h2a; exact hs2.2.2.1
      . rw [hs2.2.2.2.1 _ (ne a 0 ha (by omega) ha0) (ne a 2 ha (by omega) h2a)]
        by_cases h1a : a = 1
        . subst h1a; exact hs1.2.2.1
        . rw [hs1.2.2.2.1 _ (ne a 0 ha (by omega) ha0) (ne a 1 ha (by omega) h1a)]; exact hh a ha
  have h3_uSig : IsUnaryLen (s3.tapes T.tSig) mS := by
    rw [hs3.2.2.2.2.1 T.tSig (ne 1 3) (ne 1 11), hs2.2.2.2.2.1 T.tSig (ne 1 2) (ne 1 11)]; exact hmS.2
  have h3_uQA : IsUnaryLen (s3.tapes T.tQA) mA := by
    rw [hs3.2.2.2.2.1 T.tQA (ne 2 3) (ne 2 11)]; exact hmA.2
  cases parseVecRewind_eval (n := mA) (tIn := T.tIn) (tLim := T.tQA) (tDst := T.tInitA) (tOk := T.tOk)
      hA x (ne 0 2) (ne 0 5) (ne 0 11) (ne 2 5) (ne 2 11) (ne 5 11)
      (evalMProg_inSpace hs3.1).2 h3_in hs3.2.1 (h3_hd 5) (h3_hd 2) (by omega) h3_uQA hx h3_ok with | intro s4 hs4 =>
  have h4_in : s4.tapes T.tIn = initTape alpha h3 x := (hs4.2.2.2.2.1 T.tIn (ne 0 5) (ne 0 11)).trans h3_in
  have h4_ok : s4.read T.tOk = boolSym h3 true \/ s4.read T.tOk = boolSym h3 false := by
    cases h3_ok with
    | inr hf => rw [hs4.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs4.2.2.2.2.2.2 ht; cases hp : parseFinVec parseNMax mA (x.drop (s3.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h | some _ => rw [hp] at h; exact Or.inl h.1
  have h4_uQA : IsUnaryLen (s4.tapes T.tQA) mA := by rw [hs4.2.2.2.2.1 T.tQA (ne 2 5) (ne 2 11)]; exact h3_uQA
  let h4_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s4.heads (T.atNat a) = 0 := (hs4.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h3_hd a ha ha0)
  cases parseVecRewind_eval (n := mA) (tIn := T.tIn) (tLim := T.tQA) (tDst := T.tFinalA) (tOk := T.tOk)
      hA x (ne 0 2) (ne 0 6) (ne 0 11) (ne 2 6) (ne 2 11) (ne 6 11)
      (evalMProg_inSpace hs4.1).2 h4_in hs4.2.1 (h4_hd 6) (h4_hd 2) (by omega) h4_uQA hx h4_ok with | intro s5 hs5 =>
  have h5_in : s5.tapes T.tIn = initTape alpha h3 x := (hs5.2.2.2.2.1 T.tIn (ne 0 6) (ne 0 11)).trans h4_in
  have h5_ok : s5.read T.tOk = boolSym h3 true \/ s5.read T.tOk = boolSym h3 false := by
    cases h4_ok with
    | inr hf => rw [hs5.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs5.2.2.2.2.2.2 ht; cases hp : parseFinVec parseNMax mA (x.drop (s4.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h | some _ => rw [hp] at h; exact Or.inl h.1
  have h5_uQA : IsUnaryLen (s5.tapes T.tQA) mA := by rw [hs5.2.2.2.2.1 T.tQA (ne 2 6) (ne 2 11)]; exact h4_uQA
  have h5_uSig : IsUnaryLen (s5.tapes T.tSig) mS := by
    rw [hs5.2.2.2.2.1 T.tSig (ne 1 6) (ne 1 11), hs4.2.2.2.2.1 T.tSig (ne 1 5) (ne 1 11)]; exact h3_uSig
  let h5_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s5.heads (T.atNat a) = 0 := (hs5.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h4_hd a ha ha0)
  have hcpA := writeBaseZero_eval (w := mA) (tLen := T.tQA) (tDst := T.tQ2) h3 (ne 2 4)
    (evalMProg_inSpace hs5.1).2 (h5_hd 2) (h5_hd 4) (by omega) h5_uQA
  let s5b := s5.setTape T.tQ2 (fun i =>
    if i < mA then Fin.mk 1 (by omega) else if i = mA then Fin.mk 0 (by omega) else s5.tapes T.tQ2 i)
  have h5b_uQ2 : IsUnaryLen (s5b.tapes T.tQ2) mA := by
    dsimp only [s5b]; rw [MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s5.tapes T.tQ2)).1.toUnaryLen
  have h5b_tp : forall t, Not (t = T.tQ2) -> s5b.tapes t = s5.tapes t := fun t ht =>
    MState.setTape_tapes_ne s5 _ ht
  have h5b_ok : s5b.read T.tOk = s5.read T.tOk := by
    dsimp only [MState.read]; rw [h5b_tp T.tOk (ne 11 4)]; rfl
  cases parseTransRewind_eval (sig := mS) (q := mA) (tIn := T.tIn) (tSig := T.tSig) (tQ := T.tQA)
      (tQ2 := T.tQ2) (tDst := T.tTransA) (tOk := T.tOk) (st := s5b)
      hA x (ne 0 1) (ne 0 2) (ne 0 4) (ne 0 7) (ne 0 11)
      (ne 1 2) (ne 1 4) (ne 1 7) (ne 1 11) (ne 2 4) (ne 2 7) (ne 2 11) (ne 4 7) (ne 4 11) (ne 7 11)
      (evalMProg_inSpace hcpA).2 (by rw [h5b_tp T.tIn (ne 0 4)]; exact h5_in) hs5.2.1
      (h5_hd 7) (h5_hd 1) (h5_hd 2) (h5_hd 4) (by omega) (by omega)
      (by rw [h5b_tp T.tSig (ne 1 4)]; exact h5_uSig) (by rw [h5b_tp T.tQA (ne 2 4)]; exact h5_uQA)
      h5b_uQ2 hx (by rw [h5b_ok]; exact h5_ok) with | intro s6 hs6 =>
  have h6_in : s6.tapes T.tIn = initTape alpha h3 x :=
    (hs6.2.2.2.2.1 T.tIn (ne 0 7) (ne 0 11)).trans (by rw [h5b_tp T.tIn (ne 0 4)]; exact h5_in)
  have h6_ok : s6.read T.tOk = boolSym h3 true \/ s6.read T.tOk = boolSym h3 false := by
    cases h5_ok with
    | inr hf => rw [hs6.2.2.2.2.2.1 (by rw [h5b_ok]; exact hf), h5b_ok]; exact Or.inr hf
    | inl ht =>
      have h := hs6.2.2.2.2.2.2 (by rw [h5b_ok]; exact ht)
      cases hp : parseFinVec (parseFinVec (parseFinVec parseNMax mA) mA) mS (x.drop (s5b.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h | some _ => rw [hp] at h; exact Or.inl h.1
  have h6_uQB : IsUnaryLen (s6.tapes T.tQB) mB := by
    rw [hs6.2.2.2.2.1 T.tQB (ne 3 7) (ne 3 11), h5b_tp T.tQB (ne 3 4),
        hs5.2.2.2.2.1 T.tQB (ne 3 6) (ne 3 11), hs4.2.2.2.2.1 T.tQB (ne 3 5) (ne 3 11)]; exact hmB.2
  let h6_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s6.heads (T.atNat a) = 0 := (hs6.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h5_hd a ha ha0)
  cases parseVecRewind_eval (n := mB) (tIn := T.tIn) (tLim := T.tQB) (tDst := T.tInitB) (tOk := T.tOk)
      hA x (ne 0 3) (ne 0 8) (ne 0 11) (ne 3 8) (ne 3 11) (ne 8 11)
      (evalMProg_inSpace hs6.1).2 h6_in hs6.2.1 (h6_hd 8) (h6_hd 3) (by omega) h6_uQB hx h6_ok with | intro s7 hs7 =>
  have h7_in : s7.tapes T.tIn = initTape alpha h3 x := (hs7.2.2.2.2.1 T.tIn (ne 0 8) (ne 0 11)).trans h6_in
  have h7_ok : s7.read T.tOk = boolSym h3 true \/ s7.read T.tOk = boolSym h3 false := by
    cases h6_ok with
    | inr hf => rw [hs7.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs7.2.2.2.2.2.2 ht; cases hp : parseFinVec parseNMax mB (x.drop (s6.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h | some _ => rw [hp] at h; exact Or.inl h.1
  have h7_uQB : IsUnaryLen (s7.tapes T.tQB) mB := by rw [hs7.2.2.2.2.1 T.tQB (ne 3 8) (ne 3 11)]; exact h6_uQB
  let h7_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s7.heads (T.atNat a) = 0 := (hs7.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h6_hd a ha ha0)
  cases parseVecRewind_eval (n := mB) (tIn := T.tIn) (tLim := T.tQB) (tDst := T.tFinalB) (tOk := T.tOk)
      hA x (ne 0 3) (ne 0 9) (ne 0 11) (ne 3 9) (ne 3 11) (ne 9 11)
      (evalMProg_inSpace hs7.1).2 h7_in hs7.2.1 (h7_hd 9) (h7_hd 3) (by omega) h7_uQB hx h7_ok with | intro s8 hs8 =>
  have h8_in : s8.tapes T.tIn = initTape alpha h3 x := (hs8.2.2.2.2.1 T.tIn (ne 0 9) (ne 0 11)).trans h7_in
  have h8_ok : s8.read T.tOk = boolSym h3 true \/ s8.read T.tOk = boolSym h3 false := by
    cases h7_ok with
    | inr hf => rw [hs8.2.2.2.2.2.1 hf]; exact Or.inr hf
    | inl ht =>
      have h := hs8.2.2.2.2.2.2 ht; cases hp : parseFinVec parseNMax mB (x.drop (s7.heads T.tIn)) with
      | none => rw [hp] at h; exact Or.inr h | some _ => rw [hp] at h; exact Or.inl h.1
  have h8_uQB : IsUnaryLen (s8.tapes T.tQB) mB := by rw [hs8.2.2.2.2.1 T.tQB (ne 3 9) (ne 3 11)]; exact h7_uQB
  have h8_uSig : IsUnaryLen (s8.tapes T.tSig) mS := by
    rw [hs8.2.2.2.2.1 T.tSig (ne 1 9) (ne 1 11), hs7.2.2.2.2.1 T.tSig (ne 1 8) (ne 1 11),
        hs6.2.2.2.2.1 T.tSig (ne 1 7) (ne 1 11), h5b_tp T.tSig (ne 1 4)]; exact h5_uSig
  let h8_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s8.heads (T.atNat a) = 0 := (hs8.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h7_hd a ha ha0)
  have hcpB := writeBaseZero_eval (w := mB) (tLen := T.tQB) (tDst := T.tQ2) h3 (ne 3 4)
    (evalMProg_inSpace hs8.1).2 (h8_hd 3) (h8_hd 4) (by omega) h8_uQB
  let s8b := s8.setTape T.tQ2 (fun i =>
    if i < mB then Fin.mk 1 (by omega) else if i = mB then Fin.mk 0 (by omega) else s8.tapes T.tQ2 i)
  have h8b_uQ2 : IsUnaryLen (s8b.tapes T.tQ2) mB := by
    dsimp only [s8b]; rw [MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s8.tapes T.tQ2)).1.toUnaryLen
  have h8b_tp : forall t, Not (t = T.tQ2) -> s8b.tapes t = s8.tapes t := fun t ht =>
    MState.setTape_tapes_ne s8 _ ht
  have h8b_ok : s8b.read T.tOk = s8.read T.tOk := by
    dsimp only [MState.read]; rw [h8b_tp T.tOk (ne 11 4)]; rfl
  cases parseTransRewind_eval (sig := mS) (q := mB) (tIn := T.tIn) (tSig := T.tSig) (tQ := T.tQB)
      (tQ2 := T.tQ2) (tDst := T.tTransB) (tOk := T.tOk) (st := s8b)
      hA x (ne 0 1) (ne 0 3) (ne 0 4) (ne 0 10) (ne 0 11)
      (ne 1 3) (ne 1 4) (ne 1 10) (ne 1 11) (ne 3 4) (ne 3 10) (ne 3 11) (ne 4 10) (ne 4 11) (ne 10 11)
      (evalMProg_inSpace hcpB).2 (by rw [h8b_tp T.tIn (ne 0 4)]; exact h8_in) hs8.2.1
      (h8_hd 10) (h8_hd 1) (h8_hd 3) (h8_hd 4) (by omega) (by omega)
      (by rw [h8b_tp T.tSig (ne 1 4)]; exact h8_uSig) (by rw [h8b_tp T.tQB (ne 3 4)]; exact h8_uQB)
      h8b_uQ2 hx (by rw [h8b_ok]; exact h8_ok) with | intro s9 hs9 =>
  have h9_in : s9.tapes T.tIn = initTape alpha h3 x :=
    (hs9.2.2.2.2.1 T.tIn (ne 0 10) (ne 0 11)).trans (by rw [h8b_tp T.tIn (ne 0 4)]; exact h8_in)
  let h9_hd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
      s9.heads (T.atNat a) = 0 := (hs9.2.2.2.1 _ (ne a 0 ha (by omega) ha0)).trans (h8_hd a ha ha0)
  have hsp9 := (evalMProg_inSpace hs9.1).2
  let isEOF : Bool := decide ((s9.read T.tIn).val = 0)
  let s10 : MState k alpha := if isEOF then s9 else s9.write T.tOk (boolSym h3 false)
  have hEOF : EvalMProg S (.cond T.tIn (fun a => decide (a.val = 0)) .skip
      (.write T.tOk (boolSym h3 false))) s9 s10 := by
    cases he : isEOF
    . dsimp only [s10]; rw [he, ite_eq_right (by decide)]
      exact EvalMProg.condFalse (t := T.tIn) (pred := fun a => decide (a.val = 0)) hsp9 he (EvalMProg.write hsp9)
    . dsimp only [s10]; rw [he, ite_eq_left rfl]
      exact EvalMProg.condTrue (t := T.tIn) (pred := fun a => decide (a.val = 0)) hsp9 he (EvalMProg.skip hsp9)
  have hrewIn := rewind_eval (t := T.tIn) (evalMProg_inSpace hEOF).2
  let stEnd := s10.setHead T.tIn 0
  have hFull : EvalMProg S (parsePairProg hA T) st stEnd :=
    EvalMProg.seq hInit0 (EvalMProg.seq hInit1 (EvalMProg.seq hInit2 (EvalMProg.seq hInit3
      (EvalMProg.seq hs1.1 (EvalMProg.seq hs2.1 (EvalMProg.seq hs3.1 (EvalMProg.seq hs4.1
        (EvalMProg.seq hs5.1 (EvalMProg.seq hcpA (EvalMProg.seq hs6.1 (EvalMProg.seq hs7.1
          (EvalMProg.seq hs8.1 (EvalMProg.seq hcpB (EvalMProg.seq hs9.1 (EvalMProg.seq hEOF hrewIn)))))))))))))))
  have hEnd_hd_ne : forall t, Not (t = T.tIn) -> stEnd.heads t = s9.heads t := fun t ht => by
    dsimp only [stEnd]; rw [MState.setHead_heads_ne _ _ ht]; dsimp only [s10]; cases isEOF <;> rfl
  have hEnd_tp_ne : forall t, Not (t = T.tOk) -> stEnd.tapes t = s9.tapes t := fun t ht => by
    dsimp only [stEnd, MState.setHead, s10]; cases isEOF; { dsimp only [MState.write]; exact ite_eq_right ht }; rfl
  have hF9 : s9.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf => by
    dsimp only [MState.read, stEnd, MState.setHead, s10]
    rw [ite_eq_right (show Not (T.tOk = T.tIn) from ne 11 0)]
    cases isEOF
    . simp only [Bool.false_eq_true, ite_false]; dsimp only [MState.write]; rw [ite_eq_left rfl, writeTape_self]
    . simp only [ite_true]; exact hf
  have hF8 : s8.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF9 (by rw [hs9.2.2.2.2.2.1 (by rw [h8b_ok]; exact hf), h8b_ok]; exact hf)
  have hF7 : s7.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF8 (by rw [hs8.2.2.2.2.2.1 hf]; exact hf)
  have hF6 : s6.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF7 (by rw [hs7.2.2.2.2.2.1 hf]; exact hf)
  have hF5 : s5.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF6 (by rw [hs6.2.2.2.2.2.1 (by rw [h5b_ok]; exact hf), h5b_ok]; exact hf)
  have hF4 : s4.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF5 (by rw [hs5.2.2.2.2.2.1 hf]; exact hf)
  have hF3 : s3.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF4 (by rw [hs4.2.2.2.2.2.1 hf]; exact hf)
  have hF2 : s2.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF3 (by rw [hs3.2.2.2.2.2.1 hf]; exact hf)
  have hF1 : s1.read T.tOk = boolSym h3 false -> stEnd.read T.tOk = boolSym h3 false := fun hf =>
    hF2 (by rw [hs2.2.2.2.2.2.1 hf]; exact hf)
  have hFrame : forall t, (forall i : Fin 12, Not (t = T.idx i)) ->
      stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t := fun t ht => by
    let hti (a : Nat) (ha : a < 12 := by omega) : Not (t = T.atNat a) := ht (Fin.mk a ha)
    refine And.intro ?_ ?_
    . rw [hEnd_hd_ne t (hti 0), hs9.2.2.2.1 t (hti 0)]
      dsimp only [s8b, MState.setTape]
      rw [hs8.2.2.2.1 t (hti 0), hs7.2.2.2.1 t (hti 0), hs6.2.2.2.1 t (hti 0)]
      dsimp only [s5b, MState.setTape]
      rw [hs5.2.2.2.1 t (hti 0), hs4.2.2.2.1 t (hti 0),
          hs3.2.2.2.1 t (hti 0) (hti 3), hs2.2.2.2.1 t (hti 0) (hti 2), hs1.2.2.2.1 t (hti 0) (hti 1)]; rfl
    . rw [hEnd_tp_ne t (hti 11), hs9.2.2.2.2.1 t (hti 10) (hti 11), h8b_tp t (hti 4),
          hs8.2.2.2.2.1 t (hti 9) (hti 11), hs7.2.2.2.2.1 t (hti 8) (hti 11), hs6.2.2.2.2.1 t (hti 7) (hti 11),
          h5b_tp t (hti 4), hs5.2.2.2.2.1 t (hti 6) (hti 11), hs4.2.2.2.2.1 t (hti 5) (hti 11),
          hs3.2.2.2.2.1 t (hti 3) (hti 11), hs2.2.2.2.2.1 t (hti 2) (hti 11), hs1.2.2.2.2.1 t (hti 1) (hti 11)]
      exact h0_tp t (hti 11) (hti 1) (hti 2) (hti 3)
  refine Exists.intro stEnd (And.intro hFull (And.intro (MState.setHead_heads_self _ _ _)
    (And.intro (by rw [hEnd_tp_ne T.tIn (ne 0 11)]; exact h9_in)
      (And.intro (by rw [hEnd_hd_ne T.tQ2 (ne 4 0)]; exact h9_hd 4)
        (And.intro (by rw [hEnd_hd_ne T.tOk (ne 11 0)]; exact h9_hd 11) (And.intro hFrame ?_))))))
  have hDrop0 : x.drop (s0.heads T.tIn) = x := by
    change x.drop (st.heads T.tIn) = x; rw [show st.heads T.tIn = 0 from hh 0, List.drop_zero]
  dsimp only [decodeMaxPlusPair]
  have hsp1 := hs1.2.2.2.2.2.2 h0_ok; rw [hDrop0] at hsp1
  cases hu1 : parseUnary x with
  | none => rw [hu1] at hsp1; exact hF1 hsp1.1
  | some p1 =>
    cases p1 with | mk sig r1 =>
    rw [hu1] at hsp1; dsimp only [] at hsp1 |-
    have hmSe := isUnaryLen_unique hmS.2 hsp1.2.2.1; subst hmSe
    have hsp2 := hs2.2.2.2.2.2.2 hsp1.1; rw [<- hsp1.2.1] at hsp2
    cases hu2 : parseUnary r1 with
    | none => rw [hu2] at hsp2; exact hF2 hsp2.1
    | some p2 =>
      cases p2 with | mk qA r2 =>
      rw [hu2] at hsp2; dsimp only [] at hsp2 |-
      have hmAe := isUnaryLen_unique hmA.2 hsp2.2.2.1; subst hmAe
      have hsp3 := hs3.2.2.2.2.2.2 hsp2.1; rw [<- hsp2.2.1] at hsp3
      cases hu3 : parseUnary r2 with
      | none => rw [hu3] at hsp3; exact hF3 hsp3.1
      | some p3 =>
        cases p3 with | mk qB r3 =>
        rw [hu3] at hsp3; dsimp only [] at hsp3 |-
        have hmBe := isUnaryLen_unique hmB.2 hsp3.2.2.1; subst hmBe
        have hsp4 := hs4.2.2.2.2.2.2 hsp3.1; rw [<- hsp3.2.1] at hsp4
        cases hiA : parseFinVec parseNMax mA r3 with
        | none => rw [hiA] at hsp4; exact hF4 hsp4
        | some p4 =>
          cases p4 with | mk initA r4 =>
          rw [hiA] at hsp4; dsimp only [] at hsp4 |-
          have hsp5 := hs5.2.2.2.2.2.2 hsp4.1; rw [<- hsp4.2.1] at hsp5
          cases hfA : parseFinVec parseNMax mA r4 with
          | none => rw [hfA] at hsp5; exact hF5 hsp5
          | some p5 =>
            cases p5 with | mk finalA r5 =>
            rw [hfA] at hsp5; dsimp only [] at hsp5 |-
            have hsp6 := hs6.2.2.2.2.2.2 (by rw [h5b_ok]; exact hsp5.1)
            dsimp only [s5b, MState.setTape] at hsp6
            rw [<- hsp5.2.1] at hsp6
            cases htA : parseFinVec (parseFinVec (parseFinVec parseNMax mA) mA) mS r5 with
            | none => rw [htA] at hsp6; exact hF6 hsp6
            | some p6 =>
              cases p6 with | mk transA r6 =>
              rw [htA] at hsp6; dsimp only [] at hsp6 |-
              have hsp7 := hs7.2.2.2.2.2.2 hsp6.1; rw [<- hsp6.2.1] at hsp7
              cases hiB : parseFinVec parseNMax mB r6 with
              | none => rw [hiB] at hsp7; exact hF7 hsp7
              | some p7 =>
                cases p7 with | mk initB r7 =>
                rw [hiB] at hsp7; dsimp only [] at hsp7 |-
                have hsp8 := hs8.2.2.2.2.2.2 hsp7.1; rw [<- hsp7.2.1] at hsp8
                cases hfB : parseFinVec parseNMax mB r7 with
                | none => rw [hfB] at hsp8; exact hF8 hsp8
                | some p8 =>
                  cases p8 with | mk finalB r8 =>
                  rw [hfB] at hsp8; dsimp only [] at hsp8 |-
                  have hsp9 := hs9.2.2.2.2.2.2 (by rw [h8b_ok]; exact hsp8.1)
                  dsimp only [s8b, MState.setTape] at hsp9
                  rw [<- hsp8.2.1] at hsp9
                  cases htB : parseFinVec (parseFinVec (parseFinVec parseNMax mB) mB) mS r8 with
                  | none => rw [htB] at hsp9; exact hF9 hsp9
                  | some p9 =>
                    cases p9 with | mk transB r9 =>
                    rw [htB] at hsp9; dsimp only [] at hsp9 |-
                    have hrd9 : s9.read T.tIn = initTape alpha h3 r9 0 := by
                      dsimp only [MState.read]; rw [h9_in, initTape_val_drop_zero, <- hsp9.2.1]
                    cases r9 with
                    | cons b _ =>
                      have hne0 : Not ((s9.read T.tIn).val = 0) := by
                        rw [hrd9]; cases b <;> (intro h; cases h)
                      dsimp only [MState.read, stEnd, MState.setHead, s10]
                      rw [show isEOF = false from decide_eq_false hne0, ite_eq_right (by decide),
                          ite_eq_right (show Not (T.tOk = T.tIn) from ne 11 0)]
                      dsimp only [MState.write]; rw [ite_eq_left rfl, writeTape_self]
                    | nil =>
                      let hEndHd (a : Nat) (ha : a < 12 := by omega) (ha0 : Not (a = 0) := by omega) :
                          stEnd.heads (T.atNat a) = 0 :=
                        (hEnd_hd_ne _ (ne a 0 ha (by omega) ha0)).trans (h9_hd a ha ha0)
                      refine And.intro ?_
                        { hHeads := And.intro (hEndHd 1) (And.intro (hEndHd 2) (And.intro (hEndHd 3)
                            (And.intro (hEndHd 5) (And.intro (hEndHd 6) (And.intro (hEndHd 7)
                              (And.intro (hEndHd 8) (And.intro (hEndHd 9) (hEndHd 10))))))))
                          hSig := by rw [hEnd_tp_ne T.tSig (ne 1 11), hs9.2.2.2.2.1 T.tSig (ne 1 10) (ne 1 11),
                                         h8b_tp T.tSig (ne 1 4)]; exact h8_uSig
                          hQA := by rw [hEnd_tp_ne T.tQA (ne 2 11), hs9.2.2.2.2.1 T.tQA (ne 2 10) (ne 2 11),
                                        h8b_tp T.tQA (ne 2 4), hs8.2.2.2.2.1 T.tQA (ne 2 9) (ne 2 11),
                                        hs7.2.2.2.2.1 T.tQA (ne 2 8) (ne 2 11), hs6.2.2.2.2.1 T.tQA (ne 2 7) (ne 2 11),
                                        h5b_tp T.tQA (ne 2 4)]; exact h5_uQA
                          hQB := by rw [hEnd_tp_ne T.tQB (ne 3 11), hs9.2.2.2.2.1 T.tQB (ne 3 10) (ne 3 11),
                                        h8b_tp T.tQB (ne 3 4)]; exact h8_uQB
                          hInitA := fun p => by
                            rw [hEnd_tp_ne T.tInitA (ne 5 11), hs9.2.2.2.2.1 T.tInitA (ne 5 10) (ne 5 11),
                                h8b_tp T.tInitA (ne 5 4), hs8.2.2.2.2.1 T.tInitA (ne 5 9) (ne 5 11),
                                hs7.2.2.2.2.1 T.tInitA (ne 5 8) (ne 5 11), hs6.2.2.2.2.1 T.tInitA (ne 5 7) (ne 5 11),
                                h5b_tp T.tInitA (ne 5 4), hs5.2.2.2.2.1 T.tInitA (ne 5 6) (ne 5 11)]; exact hsp4.2.2 p
                          hFinalA := fun q => by
                            rw [hEnd_tp_ne T.tFinalA (ne 6 11), hs9.2.2.2.2.1 T.tFinalA (ne 6 10) (ne 6 11),
                                h8b_tp T.tFinalA (ne 6 4), hs8.2.2.2.2.1 T.tFinalA (ne 6 9) (ne 6 11),
                                hs7.2.2.2.2.1 T.tFinalA (ne 6 8) (ne 6 11), hs6.2.2.2.2.1 T.tFinalA (ne 6 7) (ne 6 11),
                                h5b_tp T.tFinalA (ne 6 4)]; exact hsp5.2.2 q
                          hTransA := fun a p q => by
                            rw [hEnd_tp_ne T.tTransA (ne 7 11), hs9.2.2.2.2.1 T.tTransA (ne 7 10) (ne 7 11),
                                h8b_tp T.tTransA (ne 7 4), hs8.2.2.2.2.1 T.tTransA (ne 7 9) (ne 7 11),
                                hs7.2.2.2.2.1 T.tTransA (ne 7 8) (ne 7 11)]; exact hsp6.2.2 a p q
                          hInitB := fun i => by
                            rw [hEnd_tp_ne T.tInitB (ne 8 11), hs9.2.2.2.2.1 T.tInitB (ne 8 10) (ne 8 11),
                                h8b_tp T.tInitB (ne 8 4), hs8.2.2.2.2.1 T.tInitB (ne 8 9) (ne 8 11)]; exact hsp7.2.2 i
                          hFinalB := fun j => by
                            rw [hEnd_tp_ne T.tFinalB (ne 9 11), hs9.2.2.2.2.1 T.tFinalB (ne 9 10) (ne 9 11),
                                h8b_tp T.tFinalB (ne 9 4)]; exact hsp8.2.2 j
                          hTransB := fun a i j => by
                            rw [hEnd_tp_ne T.tTransB (ne 10 11)]; exact hsp9.2.2 a i j }
                      dsimp only [MState.read, stEnd, MState.setHead, s10]
                      rw [show isEOF = true from decide_eq_true (by rw [hrd9]; rfl), ite_eq_left rfl,
                          ite_eq_right (show Not (T.tOk = T.tIn) from ne 11 0)]; exact hsp9.1

/-- Standard `12`-tape parser allocation using indices `0 .. 11` inside any `k >= 12`-tape machine. -/
def stdParserTapes {k : Nat} (hk : 12 <= k) : PairParserTapes k where
  tIn := Fin.mk 0 (by omega)
  tSig := Fin.mk 1 (by omega)
  tQA := Fin.mk 2 (by omega)
  tQB := Fin.mk 3 (by omega)
  tQ2 := Fin.mk 4 (by omega)
  tInitA := Fin.mk 5 (by omega)
  tFinalA := Fin.mk 6 (by omega)
  tTransA := Fin.mk 7 (by omega)
  tInitB := Fin.mk 8 (by omega)
  tFinalB := Fin.mk 9 (by omega)
  tTransB := Fin.mk 10 (by omega)
  tOk := Fin.mk 11 (by omega)

/-- `stdParserTapes hk` has pairwise distinct tape indices. -/
theorem stdParserTapes_distinct {k : Nat} (hk : 12 <= k) : (stdParserTapes hk).Distinct := by
  have hval : forall i : Fin 12, ((stdParserTapes hk).idx i).val = i.val := by
    intro i; cases i with | mk v hv =>
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | n + 12 => omega
  intro i j heq; exact Fin.ext (by rw [<- hval i, <- hval j, heq])

/-- Syntactic validity of encoded max-plus automaton pairs is decidable in `PSPACE`. -/
theorem validPairLang_inPSPACE : InPSPACE ValidPairLang := by
  let T := stdParserTapes (k := 12) (Nat.le_refl 12)
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  refine inPSPACE_of_MProg (k := 12) (alpha := 5) (c := 2) (d := 1) (by omega) h3
    (parsePairProg h5 T) (parsePairProg_isDet h5 T) T.tOk (fun a => decide (a = boolSym h3 true))
    ValidPairLang ?_
  intro x
  have hSx : x.length < polyBound 2 1 x.length := by dsimp only [polyBound]; rw [Nat.pow_one]; omega
  cases parsePairProg_eval (S := polyBound 2 1 x.length) h5 T (stdParserTapes_distinct (Nat.le_refl 12)) x
      (initMState_inSpace (by omega) h3 x (by omega) (by omega)) rfl hSx (fun _ => rfl) with
  | intro stEnd hEnd =>
  refine Exists.intro stEnd (And.intro hEnd.1 ?_)
  have hspec := hEnd.2.2.2.2.2.2
  cases hd : decodeMaxPlusPair x with
  | none =>
    rw [hd] at hspec; rw [hspec, decide_eq_false (boolSym_false_ne_true h3)]
    refine Iff.intro (fun h => by cases h) (fun hVal => ?_)
    cases hVal with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3' =>
    cases h3' with | intro A h4 => cases h4 with | intro B h5' =>
    rw [h5', decodeMaxPlusPair_encodeMaxPlusPair] at hd; cases hd
  | some P =>
    rw [hd] at hspec; rw [hspec.1, decide_eq_true rfl]
    refine Iff.intro (fun _ => Exists.intro P.sigmaSize (Exists.intro P.qASize (Exists.intro P.qBSize
      (Exists.intro P.autA (Exists.intro P.autB (encodeMaxPlusPair_of_decodeMaxPlusPair hd)))))) (fun _ => rfl)

end PNP.DaviaudPT25
