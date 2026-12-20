/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25PairParserCore

/-!
# Determinism, Totality, and Support Inclusion in `PSPACE`

This module builds on `PNP.DaviaudPT25PairParserCore` to decide the three structural
preconditions of the max-plus automaton Big-O problem in `PSPACE`:
1. **Determinism (`Section 1`):**
   - `checkAtMostOneFinProg` and `checkDetAProg` scan parsed `A.init` and `A.trans`
     in linear space using `writeBaseZero` on `T.tQ2` to avoid nested `forUnary` aliasing.
   - `validDetPairLang_inPSPACE`: `ValidDetPairLang` lies in `PSPACE`.
2. **Subset-Reachability Semantics and Short Witnesses (`Section 2`):**
   - `finAny`, `reachInit`, `reachStep`, `reachVecFrom`, `reachVec`, `boolVecRank`.
   - `not_isTotal_short_witness`: non-totality of `B` admits a counterexample word of length
     at most `2 ^ qBSize`.
   - `not_domSub_short_witness`: failure of `DomSub A B` admits a counterexample word of
     length at most `2 ^ (qASize + qBSize)`.
3. **Linear-Space Subset-Reachability Programs (`Section 3`):**
   - `IsBoolVecTape`, `initReachProg`, `seekMatOffset`, `stepReachProg`, and `checkNoFinalProg`
     implement forward subset tracking over parsed `OmegaBar` arrays, reused verbatim for
     both `A` and `B`.
   - `totalBLang_inPSPACE` and `domSubLang_inPSPACE`: both `TotalBLang` and `DomSubLang`
     lie in `PSPACE` via `nondetRepeatBounded`, `npspace_subset_pspace`, `inPSPACE_compl`,
     and `inPSPACE_inter`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem boolSym_ne_false {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

private theorem boolSym_false_ne_true {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA false = boolSym hA true) :=
  fun h => boolSym_ne_false hA h.symm

private theorem boolSym_inj {alpha : Nat} (hA : 3 <= alpha) {b1 b2 : Bool}
    (h : boolSym hA b1 = boolSym hA b2) : b1 = b2 := by
  cases b1 <;> cases b2
  . rfl
  . exact False.elim (boolSym_false_ne_true hA h)
  . exact False.elim (boolSym_ne_false hA h)
  . rfl

private theorem omegaBarSym_negInf_iff {alpha : Nat} (hA : 5 <= alpha) (v : NMax) :
    omegaBarSym hA (NMax.bar v) = omegaBarSym hA .negInf <-> v = NMax.negInf :=
  Iff.trans (Iff.intro (omegaBarSym_inj hA) (fun h => by rw [h])) (nmax_bar_eq_negInf_iff v)

private theorem write_write_self_local {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v1 v2 : Fin alpha) :
    (st.write t v1).write t v2 = st.write t v2 := by
  dsimp only [MState.write]; congr 1; funext t'; by_cases h : t' = t
  . subst h; simp only [ite_true]; funext i; by_cases hi : i = st.heads t'
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
  . simp only [ite_eq_right h]

private theorem write_comm_local {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (v1 v2 : Fin alpha) :
    (st.write t1 v1).write t2 v2 = (st.write t2 v2).write t1 v1 := by
  dsimp only [MState.write]; congr 1; funext t'
  by_cases h1 : t' = t1
  . subst h1; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne]
  . by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
    . rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

private theorem setHead_write_ne_local {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (p : Nat) (v : Fin alpha) :
    (st.setHead t1 p).write t2 v = (st.write t2 v).setHead t1 p := by
  dsimp only [MState.setHead, MState.write]; congr 1; funext t'; by_cases h : t' = t2
  . subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun hh => hne hh.symm)]
  . rw [ite_eq_right h, ite_eq_right h]

private theorem write_same_of_read {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha)
    (h : st.read t = v) : st.write t v = st := by
  cases st; dsimp only [MState.write, MState.read] at h |-; congr 1; funext t'
  by_cases ht : t' = t
  . subst ht; rw [ite_eq_left rfl, <- h, writeTape_same]
  . exact ite_eq_right ht

private theorem ne_symm {alpha : Type} {a b : alpha} (h : Not (a = b)) : Not (b = a) :=
  fun e => h e.symm

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) : dite p a b = a hp := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) : dite p a b = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

private theorem eval_cond_inv {k alpha S : Nat} {t : Fin k} {pred : Fin alpha -> Bool}
    {pT pF : MProg k alpha} {s1 s2 : MState k alpha}
    (h : EvalMProg S (.cond t pred pT pF) s1 s2) :
    (pred (s1.read t) = true /\ EvalMProg S pT s1 s2) \/
    (pred (s1.read t) = false /\ EvalMProg S pF s1 s2) := by
  cases h with | branchSym _ hb =>
  dsimp only [] at hb
  cases hp : pred (s1.read t)
  . rw [hp, ite_eq_right (by decide)] at hb; exact Or.inr (And.intro rfl hb)
  . rw [hp, ite_eq_left rfl] at hb; exact Or.inl (And.intro rfl hb)

private theorem stdParserTapes_val {k : Nat} (hk : 12 <= k) (i : Fin 12) :
    ((stdParserTapes hk).idx i).val = i.val := by
  cases i with | mk v hv =>
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | n + 12 => omega

private theorem stdParserTapes_ne_of_ge {k : Nat} (hk : 12 <= k) {t : Fin k} (ht : 12 <= t.val) :
    forall i : Fin 12, Not (t = (stdParserTapes hk).idx i) := fun i heq => by
  have hv := congrArg Fin.val heq; rw [stdParserTapes_val hk i] at hv; omega

private theorem fin_ne_of_val_ne {k : Nat} {a b : Fin k} (h : Not (a.val = b.val)) : Not (a = b) :=
  fun heq => h (congrArg Fin.val heq)

private theorem nat_pow_le_pow_right {b m n : Nat} (hb : 1 <= b) (hmn : m <= n) : b ^ m <= b ^ n := by
  have hd : n = m + (n - m) := by omega
  rw [hd, Nat.pow_add]
  have hp : 1 <= b ^ (n - m) := Nat.one_le_pow _ _ (by omega)
  calc b ^ m = b ^ m * 1 := (Nat.mul_one _).symm
    _ <= b ^ m * b ^ (n - m) := Nat.mul_le_mul_left _ hp

private theorem parsedPairTapes_of_val {k alpha : Nat} {hk : 12 <= k} {hA : 5 <= alpha}
    {P : MaxPlusPair} {s1 s2 : MState k alpha}
    (hP : ParsedPairTapes hA (stdParserTapes hk).tSig (stdParserTapes hk).tQA (stdParserTapes hk).tQB
      (stdParserTapes hk).tInitA (stdParserTapes hk).tFinalA (stdParserTapes hk).tTransA
      (stdParserTapes hk).tInitB (stdParserTapes hk).tFinalB (stdParserTapes hk).tTransB P s1)
    (hH : forall t : Fin k, t.val < 11 -> Not (t.val = 0) -> Not (t.val = 4) -> s2.heads t = s1.heads t)
    (hT : forall t : Fin k, t.val < 11 -> Not (t.val = 0) -> Not (t.val = 4) -> s2.tapes t = s1.tapes t) :
    ParsedPairTapes hA (stdParserTapes hk).tSig (stdParserTapes hk).tQA (stdParserTapes hk).tQB
      (stdParserTapes hk).tInitA (stdParserTapes hk).tFinalA (stdParserTapes hk).tTransA
      (stdParserTapes hk).tInitB (stdParserTapes hk).tFinalB (stdParserTapes hk).tTransB P s2 where
  hHeads :=
    And.intro ((hH (stdParserTapes hk).tSig (show 1 < 11 by omega) (show Not (1 = 0) by omega)
      (show Not (1 = 4) by omega)).trans hP.hHeads.1)
    (And.intro ((hH (stdParserTapes hk).tQA (show 2 < 11 by omega) (show Not (2 = 0) by omega)
      (show Not (2 = 4) by omega)).trans hP.hHeads.2.1)
    (And.intro ((hH (stdParserTapes hk).tQB (show 3 < 11 by omega) (show Not (3 = 0) by omega)
      (show Not (3 = 4) by omega)).trans hP.hHeads.2.2.1)
    (And.intro ((hH (stdParserTapes hk).tInitA (show 5 < 11 by omega) (show Not (5 = 0) by omega)
      (show Not (5 = 4) by omega)).trans hP.hHeads.2.2.2.1)
    (And.intro ((hH (stdParserTapes hk).tFinalA (show 6 < 11 by omega) (show Not (6 = 0) by omega)
      (show Not (6 = 4) by omega)).trans hP.hHeads.2.2.2.2.1)
    (And.intro ((hH (stdParserTapes hk).tTransA (show 7 < 11 by omega) (show Not (7 = 0) by omega)
      (show Not (7 = 4) by omega)).trans hP.hHeads.2.2.2.2.2.1)
    (And.intro ((hH (stdParserTapes hk).tInitB (show 8 < 11 by omega) (show Not (8 = 0) by omega)
      (show Not (8 = 4) by omega)).trans hP.hHeads.2.2.2.2.2.2.1)
    (And.intro ((hH (stdParserTapes hk).tFinalB (show 9 < 11 by omega) (show Not (9 = 0) by omega)
      (show Not (9 = 4) by omega)).trans hP.hHeads.2.2.2.2.2.2.2.1)
      ((hH (stdParserTapes hk).tTransB (show 10 < 11 by omega) (show Not (10 = 0) by omega)
        (show Not (10 = 4) by omega)).trans hP.hHeads.2.2.2.2.2.2.2.2))))))))
  hSig := by
    rw [hT (stdParserTapes hk).tSig (show 1 < 11 by omega) (show Not (1 = 0) by omega) (show Not (1 = 4) by omega)]
    exact hP.hSig
  hQA := by
    rw [hT (stdParserTapes hk).tQA (show 2 < 11 by omega) (show Not (2 = 0) by omega) (show Not (2 = 4) by omega)]
    exact hP.hQA
  hQB := by
    rw [hT (stdParserTapes hk).tQB (show 3 < 11 by omega) (show Not (3 = 0) by omega) (show Not (3 = 4) by omega)]
    exact hP.hQB
  hInitA := fun p => by
    rw [hT (stdParserTapes hk).tInitA (show 5 < 11 by omega) (show Not (5 = 0) by omega) (show Not (5 = 4) by omega)]
    exact hP.hInitA p
  hFinalA := fun p => by
    rw [hT (stdParserTapes hk).tFinalA (show 6 < 11 by omega) (show Not (6 = 0) by omega) (show Not (6 = 4) by omega)]
    exact hP.hFinalA p
  hTransA := fun a p q => by
    rw [hT (stdParserTapes hk).tTransA (show 7 < 11 by omega) (show Not (7 = 0) by omega) (show Not (7 = 4) by omega)]
    exact hP.hTransA a p q
  hInitB := fun p => by
    rw [hT (stdParserTapes hk).tInitB (show 8 < 11 by omega) (show Not (8 = 0) by omega) (show Not (8 = 4) by omega)]
    exact hP.hInitB p
  hFinalB := fun p => by
    rw [hT (stdParserTapes hk).tFinalB (show 9 < 11 by omega) (show Not (9 = 0) by omega) (show Not (9 = 4) by omega)]
    exact hP.hFinalB p
  hTransB := fun a p q => by
    rw [hT (stdParserTapes hk).tTransB (show 10 < 11 by omega)
      (show Not (10 = 0) by omega) (show Not (10 = 4) by omega)]
    exact hP.hTransB a p q

/-! ## Section 1: Determinism Checker (`checkDetAProg` and `validDetPairLang_inPSPACE`) -/

private def countAtMostOne (p : Nat -> Bool) : Nat -> Prod Bool Bool
  | 0 => (false, true)
  | n + 1 =>
    let r := countAtMostOne p n
    if p n then (true, r.2 && !r.1) else r

private theorem countAtMostOne_spec (p : Nat -> Bool) :
    forall n : Nat,
      ((countAtMostOne p n).1 = true <-> exists j, j < n /\ p j = true) /\
      ((countAtMostOne p n).2 = true <->
        forall j1 j2, j1 < n -> j2 < n -> p j1 = true -> p j2 = true -> j1 = j2) := by
  intro n; induction n with
  | zero =>
    dsimp only [countAtMostOne]
    exact And.intro
      (Iff.intro (fun h => by cases h) (fun h => by cases h with | intro j hj => omega))
      (Iff.intro (fun _ _ _ h1 => by omega) (fun _ => rfl))
  | succ n ih =>
    dsimp only [countAtMostOne]
    cases hpn : p n
    . rw [ite_eq_right (by decide)]
      refine And.intro (Iff.trans ih.1 ?_) (Iff.trans ih.2 ?_)
      . constructor
        . intro h; cases h with | intro j hj => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2)
        . intro h; cases h with | intro j hj =>
          by_cases hjn : j = n
          . rw [hjn, hpn] at hj; cases hj.2
          . exact Exists.intro j (And.intro (by omega) hj.2)
      . constructor
        . intro h j1 j2 h1 h2 hp1 hp2
          have h1' : j1 < n := by by_cases e : j1 = n; { rw [e, hpn] at hp1; cases hp1 }; omega
          have h2' : j2 < n := by by_cases e : j2 = n; { rw [e, hpn] at hp2; cases hp2 }; omega
          exact h j1 j2 h1' h2' hp1 hp2
        . intro h j1 j2 h1 h2; exact h j1 j2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
    . rw [ite_eq_left rfl]
      refine And.intro (Iff.intro (fun _ => Exists.intro n (And.intro (Nat.lt_succ_self n) hpn)) (fun _ => rfl)) ?_
      rw [Bool.and_eq_true, Bool.not_eq_true', ih.2]
      constructor
      . intro h j1 j2 h1 h2 hp1 hp2
        have hno : forall j, j < n -> Not (p j = true) := fun j hj hpj => by
          have ht := ih.1.mpr (Exists.intro j (And.intro hj hpj)); rw [h.2] at ht; cases ht
        have e1 : j1 = n := by by_cases lt1 : j1 < n; { exact absurd hp1 (hno j1 lt1) }; omega
        have e2 : j2 = n := by by_cases lt2 : j2 < n; { exact absurd hp2 (hno j2 lt2) }; omega
        omega
      . intro h
        refine And.intro (fun j1 j2 h1 h2 => h j1 j2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)) ?_
        cases hf : (countAtMostOne p n).1
        . rfl
        . cases ih.1.mp hf with | intro j hj =>
          have heq := h j n (Nat.lt_succ_of_lt hj.1) (Nat.lt_succ_self n) hj.2 hpn; omega

private def allNat (p : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => allNat p n && p n

private theorem allNat_eq_true_iff (p : Nat -> Bool) :
    forall n : Nat, allNat p n = true <-> forall j, j < n -> p j = true := by
  intro n; induction n with
  | zero => dsimp only [allNat]; exact Iff.intro (fun _ _ h => by omega) (fun _ => rfl)
  | succ n ih =>
    dsimp only [allNat]; rw [Bool.and_eq_true, ih]
    constructor
    . intro h j hj; by_cases e : j = n; { rw [e]; exact h.2 }; exact h.1 j (by omega)
    . intro h; exact And.intro (fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

/-- Deterministic `MProg` scanning `n` cells of `tArr` (guided by unary `tLim`) from the current
    head of `tArr`, advancing `tArr` right by `n`, resetting `tSeen` to `false`, and latching
    `tOk := false` if at least two scanned cells differ from `omegaBarSym hA .negInf`. -/
def checkAtMostOneFinProg {k alpha : Nat} (hA : 5 <= alpha)
    (tLim tArr tSeen tOk : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write tSeen (boolSym h3 false))
    (.seq (forUnary tLim
            (.seq (.cond tArr (fun a => decide (a = omegaBarSym hA .negInf))
                    .skip
                    (.cond tSeen (fun a => decide (a = boolSym h3 false))
                      (.write tSeen (boolSym h3 true))
                      (.write tOk (boolSym h3 false))))
                  (.move tArr .right)))
          (.write tSeen (boolSym h3 false)))

/-- `checkAtMostOneFinProg` is deterministic. -/
theorem checkAtMostOneFinProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tLim tArr tSeen tOk : Fin k) : (checkAtMostOneFinProg hA tLim tArr tSeen tOk).isDet = true := by
  dsimp only [checkAtMostOneFinProg, MProg.isDet]
  have hB : (MProg.seq (.cond tArr (fun a => decide (a = omegaBarSym hA .negInf))
      .skip (.cond tSeen (fun a => decide (a = boolSym (by omega) false))
        (.write tSeen (boolSym (by omega) true)) (.write tOk (boolSym (by omega) false))))
      (.move tArr .right)).isDet = true := by
    dsimp only [MProg.isDet]; rw [MProg.cond_isDet rfl (MProg.cond_isDet rfl rfl)]; rfl
  rw [forUnary_isDet hB]; rfl

/-- Exact big-step specification of `checkAtMostOneFinProg`. -/
theorem checkAtMostOneFinProg_eval {k alpha S n : Nat} (hA : 5 <= alpha)
    {tLim tArr tSeen tOk : Fin k} {st : MState k alpha} {b0 : Bool}
    (hLA : Not (tLim = tArr)) (hLS : Not (tLim = tSeen)) (hLO : Not (tLim = tOk))
    (hAS : Not (tArr = tSeen)) (hAO : Not (tArr = tOk)) (hSO : Not (tSeen = tOk))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hn : n < S)
    (hu : IsUnaryLen (st.tapes tLim) n) (hBnd : st.heads tArr + n < S)
    (hSeen : st.read tSeen = boolSym (by omega) false)
    (hOk : st.read tOk = boolSym (by omega) b0) :
    let h3 : 3 <= alpha := by omega
    let base := st.heads tArr
    exists okRow : Bool,
      EvalMProg S (checkAtMostOneFinProg hA tLim tArr tSeen tOk) st
        ((st.write tOk (boolSym h3 (b0 && okRow))).setHead tArr (base + n)) /\
      (okRow = true <-> forall j1 j2, j1 < n -> j2 < n ->
        Not (st.tapes tArr (base + j1) = omegaBarSym hA .negInf) ->
        Not (st.tapes tArr (base + j2) = omegaBarSym hA .negInf) -> j1 = j2) := by
  have h3 : 3 <= alpha := by omega
  let base := st.heads tArr
  let isFin (j : Nat) : Bool := decide (Not (st.tapes tArr (base + j) = omegaBarSym hA .negInf))
  let inv (i : Nat) : MState k alpha :=
    (((st.write tSeen (boolSym h3 (countAtMostOne isFin i).1)).write tOk
      (boolSym h3 (b0 && (countAtMostOne isFin i).2))).setHead tLim i).setHead tArr (base + i)
  have hInit : EvalMProg S (.write tSeen (boolSym h3 false)) st (inv 0) := by
    have heq : inv 0 = st.write tSeen (boolSym h3 false) := by
      dsimp only [inv, countAtMostOne]; rw [Bool.and_true, Nat.add_zero]
      have hro : (st.write tSeen (boolSym h3 false)).read tOk = boolSym h3 b0 := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_right (fun h => hSO h.symm)]; exact hOk
      rw [write_same_of_read _ tOk _ hro]
      have h1 : (st.write tSeen (boolSym h3 false)).setHead tLim 0 = st.write tSeen (boolSym h3 false) := by
        have : (st.write tSeen (boolSym h3 false)).heads tLim = 0 := hhL
        rw [<- this, MState.setHead_same]
      rw [h1]; have : (st.write tSeen (boolSym h3 false)).heads tArr = base := rfl
      rw [<- this, MState.setHead_same]
    rw [heq]; exact EvalMProg.write hsp
  have hfor : EvalMProg S (forUnary tLim
      (.seq (.cond tArr (fun a => decide (a = omegaBarSym hA .negInf))
              .skip
              (.cond tSeen (fun a => decide (a = boolSym h3 false))
                (.write tSeen (boolSym h3 true))
                (.write tOk (boolSym h3 false))))
            (.move tArr .right))) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (evalMProg_inSpace hInit).2
      (by dsimp only [inv, MState.setHead]; rw [ite_eq_right hLA, ite_eq_left rfl])
      hn (by dsimp only [inv, MState.setHead, MState.write]; rw [ite_eq_right hLO, ite_eq_right hLS]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hrArr : (inv i).read tArr = st.tapes tArr (base + i) := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_left rfl, ite_eq_right hAO, ite_eq_right hAS]
    have hrSeen : (inv i).read tSeen = boolSym h3 (countAtMostOne isFin i).1 := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_right (ne_symm hAS), ite_eq_right (ne_symm hLS),
          ite_eq_right hSO, ite_eq_left rfl, writeTape_self]
    let sMid : MState k alpha :=
      (((st.write tSeen (boolSym h3 (countAtMostOne isFin (i + 1)).1)).write tOk
        (boolSym h3 (b0 && (countAtMostOne isFin (i + 1)).2))).setHead tLim i).setHead tArr (base + i)
    have hcond : EvalMProg S (.cond tArr (fun a => decide (a = omegaBarSym hA .negInf))
        .skip (.cond tSeen (fun a => decide (a = boolSym h3 false))
          (.write tSeen (boolSym h3 true)) (.write tOk (boolSym h3 false)))) (inv i) sMid := by
      by_cases hneg : st.tapes tArr (base + i) = omegaBarSym hA .negInf
      . have hfi : isFin i = false := decide_eq_false (fun h => h hneg)
        have heq : sMid = inv i := by
          dsimp only [sMid, inv, countAtMostOne]; rw [hfi, ite_eq_right (by decide)]
        rw [heq]; exact EvalMProg.condTrue hspi (by rw [hrArr]; exact decide_eq_true hneg) (EvalMProg.skip hspi)
      . have hfi : isFin i = true := decide_eq_true hneg
        refine EvalMProg.condFalse hspi (by rw [hrArr]; exact decide_eq_false hneg) ?_
        cases hf : (countAtMostOne isFin i).1
        . have heq : (inv i).write tSeen (boolSym h3 true) = sMid := by
            dsimp only [inv, sMid, countAtMostOne]
            rw [hfi, ite_eq_left rfl, hf, Bool.not_false, Bool.and_true,
                setHead_write_ne_local _ hAS, setHead_write_ne_local _ hLS,
                write_comm_local _ (fun h => hSO h.symm), write_write_self_local]
          rw [<- heq]
          exact EvalMProg.condTrue hspi (by rw [hrSeen, hf]; exact decide_eq_true rfl) (EvalMProg.write hspi)
        . have heq : (inv i).write tOk (boolSym h3 false) = sMid := by
            dsimp only [inv, sMid, countAtMostOne]
            rw [hfi, ite_eq_left rfl, hf, Bool.not_true, Bool.and_false, Bool.and_false,
                setHead_write_ne_local _ hAO, setHead_write_ne_local _ hLO, write_write_self_local]
          rw [<- heq]
          exact EvalMProg.condFalse hspi (by rw [hrSeen, hf]; exact decide_eq_false (boolSym_ne_false h3))
            (EvalMProg.write hspi)
    have hmv := EvalMProg.move (t := tArr) (mv := .right) (evalMProg_inSpace hcond).2 (by
      dsimp only [sMid, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hcond hmv) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, sMid, MState.setHead]; rw [ite_eq_right hLA, ite_eq_right hLA, ite_eq_left rfl]
    . dsimp only [MState.move, sMid, inv, MState.setHead, MState.write]
      rw [ite_eq_right hLO, ite_eq_right hLS, ite_eq_right hLO, ite_eq_right hLS]
    . dsimp only [sMid, inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
      by_cases hl : t' = tLim
      . subst hl; simp only [ite_true, ite_eq_right hLA]
      . by_cases ha : t' = tArr
        . subst ha; simp only [ite_true, ite_eq_right hl]; omega
        . simp only [ite_eq_right hl, ite_eq_right ha]
  have hwr := EvalMProg.write (t := tSeen) (v := boolSym h3 false) (evalMProg_inSpace hfor).2
  have hend : (((inv n).setHead tLim 0).write tSeen (boolSym h3 false)) =
      (st.write tOk (boolSym h3 (b0 && (countAtMostOne isFin n).2))).setHead tArr (base + n) := by
    dsimp only [inv]
    rw [setHead_write_ne_local _ hLS, setHead_write_ne_local _ hAS, setHead_write_ne_local _ hLS,
        write_comm_local _ (ne_symm hSO), write_write_self_local, write_same_of_read st tSeen _ hSeen,
        MState.setHead_comm _ hLA, MState.setHead_setHead, <- MState.setHead_comm _ hLA]
    have h1 : (st.write tOk (boolSym h3 (b0 && (countAtMostOne isFin n).2))).setHead tLim 0 =
        st.write tOk (boolSym h3 (b0 && (countAtMostOne isFin n).2)) := by
      have : (st.write tOk (boolSym h3 (b0 && (countAtMostOne isFin n).2))).heads tLim = 0 := hhL
      rw [<- this, MState.setHead_same]
    rw [h1]
  rw [hend] at hwr
  refine Exists.intro (countAtMostOne isFin n).2 (And.intro (EvalMProg.seq hInit (EvalMProg.seq hfor hwr)) ?_)
  rw [(countAtMostOne_spec isFin n).2]
  constructor
  . intro h j1 j2 h1 h2 hn1 hn2; exact h j1 j2 h1 h2 (decide_eq_true hn1) (decide_eq_true hn2)
  . intro h j1 j2 h1 h2 hp1 hp2; exact h j1 j2 h1 h2 (of_decide_eq_true hp1) (of_decide_eq_true hp2)

/-- Deterministic `MProg` checking whether the parsed automaton `A` in `T` is deterministic,
    writing `boolSym h3 true` to `tDet` iff `P.autA.IsDeterministic`. -/
def checkDetAProg {k alpha : Nat} (hA : 5 <= alpha) (T : PairParserTapes k)
    (tSeen tDet : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write tDet (boolSym h3 true))
    (.seq (.write tSeen (boolSym h3 false))
      (.seq (checkAtMostOneFinProg hA T.tQA T.tInitA tSeen tDet)
        (.seq (rewind T.tInitA)
          (.seq (writeBaseZero h3 T.tQA T.tQ2)
            (.seq (forUnary T.tSig (forUnary T.tQA
                    (checkAtMostOneFinProg hA T.tQ2 T.tTransA tSeen tDet)))
                  (rewind T.tTransA))))))

/-- `checkDetAProg` is deterministic. -/
theorem checkDetAProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (T : PairParserTapes k)
    (tSeen tDet : Fin k) : (checkDetAProg hA T tSeen tDet).isDet = true := by
  dsimp only [checkDetAProg, MProg.isDet, MProg.write]
  rw [checkAtMostOneFinProg_isDet, rewind_isDet, writeBaseZero_isDet,
      forUnary_isDet (forUnary_isDet (checkAtMostOneFinProg_isDet hA _ _ _ _)), rewind_isDet]; rfl

/-- Exact big-step specification of `checkDetAProg` on parsed pair tapes. -/
theorem checkDetAProg_eval {k alpha S : Nat} (hA : 5 <= alpha) (T : PairParserTapes k)
    {tSeen tDet : Fin k} {P : MaxPlusPair} {st : MState k alpha}
    (hD : T.Distinct) (hSeenD : forall i : Fin 12, Not (tSeen = T.idx i))
    (hDetD : forall i : Fin 12, Not (tDet = T.idx i)) (hSD : Not (tSeen = tDet))
    (hsp : st.InSpace S)
    (hP : ParsedPairTapes hA T.tSig T.tQA T.tQB T.tInitA T.tFinalA T.tTransA T.tInitB T.tFinalB T.tTransB P st)
    (hhQ2 : st.heads T.tQ2 = 0)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTrS : P.sigmaSize * (P.qASize * P.qASize) < S) :
    let h3 : 3 <= alpha := by omega
    exists stEnd : MState k alpha,
      EvalMProg S (checkDetAProg hA T tSeen tDet) st stEnd /\
      (stEnd.read tDet = boolSym h3 true <-> P.autA.IsDeterministic) /\
      (stEnd.read tDet = boolSym h3 true \/ stEnd.read tDet = boolSym h3 false) /\
      stEnd.heads T.tQ2 = 0 /\
      (forall t, stEnd.heads t = st.heads t) /\
      (forall t, Not (t = T.tQ2) -> Not (t = tSeen) -> Not (t = tDet) -> stEnd.tapes t = st.tapes t) := by
  have h3 : 3 <= alpha := by omega
  let ne (a b : Nat) (ha : a < 12 := by omega) (hb : b < 12 := by omega) (hab : Not (a = b) := by omega) :
      Not (T.atNat a = T.atNat b) := fun h => hab (congrArg Fin.val (hD (Fin.mk a ha) (Fin.mk b hb) h))
  let neS (a : Nat) (ha : a < 12 := by omega) : Not (T.atNat a = tSeen) := fun h => hSeenD (Fin.mk a ha) h.symm
  let neD (a : Nat) (ha : a < 12 := by omega) : Not (T.atNat a = tDet) := fun h => hDetD (Fin.mk a ha) h.symm
  have hSigQA : Not (T.tSig = T.tQA) := ne 1 2
  have hSigQ2 : Not (T.tSig = T.tQ2) := ne 1 4
  have hSigTr : Not (T.tSig = T.tTransA) := ne 1 7
  have hSigSeen : Not (T.tSig = tSeen) := neS 1
  have hSigD : Not (T.tSig = tDet) := neD 1
  have hQAQ2 : Not (T.tQA = T.tQ2) := ne 2 4
  have hQATr : Not (T.tQA = T.tTransA) := ne 2 7
  have hQAS' : Not (T.tQA = tSeen) := neS 2
  have hQAD : Not (T.tQA = tDet) := neD 2
  have hQ2Tr : Not (T.tQ2 = T.tTransA) := ne 4 7
  have hQ2S : Not (T.tQ2 = tSeen) := neS 4
  have hQ2D : Not (T.tQ2 = tDet) := neD 4
  have hTrS' : Not (T.tTransA = tSeen) := neS 7
  have hTrD : Not (T.tTransA = tDet) := neD 7
  have hhSig : st.heads T.tSig = 0 := hP.hHeads.1
  have hhQA : st.heads T.tQA = 0 := hP.hHeads.2.1
  have hhInitA : st.heads T.tInitA = 0 := hP.hHeads.2.2.2.1
  have hhTransA : st.heads T.tTransA = 0 := hP.hHeads.2.2.2.2.2.1
  have h1 := EvalMProg.write (t := tDet) (v := boolSym h3 true) hsp
  let s1 := st.write tDet (boolSym h3 true)
  have h2 := EvalMProg.write (t := tSeen) (v := boolSym h3 false) (evalMProg_inSpace h1).2
  let s2 := s1.write tSeen (boolSym h3 false)
  have hs2_seen : s2.read tSeen = boolSym h3 false := by
    dsimp only [s2, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  have hs2_det : s2.read tDet = boolSym h3 true := by
    dsimp only [s2, s1, MState.read, MState.write]
    rw [ite_eq_right (ne_symm hSD), ite_eq_left rfl, writeTape_self]
  have hs2_tp : forall t, Not (t = tSeen) -> Not (t = tDet) -> s2.tapes t = st.tapes t := fun t htS htD => by
    dsimp only [s2, s1, MState.write]; rw [ite_eq_right htS, ite_eq_right htD]
  cases checkAtMostOneFinProg_eval (n := P.qASize) (tLim := T.tQA) (tArr := T.tInitA)
      (tSeen := tSeen) (tOk := tDet) (b0 := true) hA (ne 2 5) hQAS' hQAD (neS 5) (neD 5) hSD
      (evalMProg_inSpace h2).2 hhQA hQAS (by rw [hs2_tp T.tQA hQAS' hQAD]; exact hP.hQA)
      (by change st.heads T.tInitA + P.qASize < S; omega) hs2_seen hs2_det with | intro bInit hbInit =>
  have h4 := rewind_eval (t := T.tInitA) (evalMProg_inSpace hbInit.1).2
  let s4 := s2.write tDet (boolSym h3 bInit)
  have hs4Eq : (((s2.write tDet (boolSym h3 (true && bInit))).setHead T.tInitA
      (s2.heads T.tInitA + P.qASize)).setHead T.tInitA 0) = s4 := by
    rw [Bool.true_and, MState.setHead_setHead]
    have h0 : (s2.write tDet (boolSym h3 bInit)).heads T.tInitA = 0 := hhInitA
    rw [<- h0, MState.setHead_same]
  rw [hs4Eq] at h4
  have h5 := writeBaseZero_eval (w := P.qASize) (tLen := T.tQA) (tDst := T.tQ2) h3 hQAQ2
    (evalMProg_inSpace h4).2 hhQA hhQ2 hQAS
    (by dsimp only [s4, MState.write]; rw [ite_eq_right hQAD, hs2_tp T.tQA hQAS' hQAD]; exact hP.hQA)
  let s5 := s4.setTape T.tQ2 (fun i =>
    if i < P.qASize then Fin.mk 1 (by omega) else if i = P.qASize then Fin.mk 0 (by omega) else s4.tapes T.tQ2 i)
  have hs5_uQ2 : IsUnaryLen (s5.tapes T.tQ2) P.qASize := by
    dsimp only [s5]; rw [MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s4.tapes T.tQ2)).1.toUnaryLen
  have hs5_tp : forall t, Not (t = T.tQ2) -> Not (t = tSeen) -> Not (t = tDet) -> s5.tapes t = st.tapes t :=
    fun t hQ hS hD' => by
      dsimp only [s5, s4, MState.setTape, MState.write]; rw [ite_eq_right hQ, ite_eq_right hD']; exact hs2_tp t hS hD'
  have hs5_seen : s5.read tSeen = boolSym h3 false := by
    dsimp only [s5, s4, MState.read, MState.setTape, MState.write]
    rw [ite_eq_right (ne_symm hQ2S), ite_eq_right hSD]; exact hs2_seen
  have hs5_det : s5.read tDet = boolSym h3 bInit := by
    dsimp only [s5, s4, MState.read, MState.setTape, MState.write]
    rw [ite_eq_right (ne_symm hQ2D), ite_eq_left rfl, writeTape_self]
  let rowOk (a p : Nat) : Bool :=
    (countAtMostOne (fun q =>
      decide (Not (s5.tapes T.tTransA (a * (P.qASize * P.qASize) + p * P.qASize + q) = omegaBarSym hA .negInf)))
      P.qASize).2
  let rowsOk (a m : Nat) : Bool := allNat (rowOk a) m
  let letsOk (m : Nat) : Bool := allNat (fun a => rowsOk a P.qASize) m
  let invA (a : Nat) : MState k alpha :=
    ((s5.write tDet (boolSym h3 (bInit && letsOk a))).setHead T.tSig a).setHead
      T.tTransA (a * (P.qASize * P.qASize))
  have hinvA0 : invA 0 = s5 := by
    dsimp only [invA, letsOk, allNat]; rw [Bool.and_true, Nat.zero_mul, write_same_of_read s5 tDet _ hs5_det]
    have h1' : s5.setHead T.tSig 0 = s5 := by have : s5.heads T.tSig = 0 := hhSig; rw [<- this, MState.setHead_same]
    rw [h1']; have : s5.heads T.tTransA = 0 := hhTransA; rw [<- this, MState.setHead_same]
  have hforA : EvalMProg S (forUnary T.tSig (forUnary T.tQA
      (checkAtMostOneFinProg hA T.tQ2 T.tTransA tSeen tDet))) (invA 0) ((invA P.sigmaSize).setHead T.tSig 0) := by
    refine forUnary_eval (inv := invA) (by rw [hinvA0]; exact (evalMProg_inSpace h5).2)
      (by rw [hinvA0]; exact hhSig) hSigS
      (by rw [hinvA0, hs5_tp T.tSig hSigQ2 hSigSeen hSigD]; exact hP.hSig) ?_
    intro a ha hspA hhda htpa
    let bPrev : Bool := bInit && letsOk a
    let invP (p : Nat) : MState k alpha :=
      (((s5.write tDet (boolSym h3 (bPrev && rowsOk a p))).setHead T.tSig a).setHead T.tQA p).setHead
        T.tTransA (a * (P.qASize * P.qASize) + p * P.qASize)
    have hinvP0 : invP 0 = invA a := by
      dsimp only [invP, invA, bPrev, rowsOk, allNat]; rw [Bool.and_true, Nat.zero_mul, Nat.add_zero]
      have h1' : ((s5.write tDet (boolSym h3 (bInit && letsOk a))).setHead T.tSig a).setHead T.tQA 0 =
          (s5.write tDet (boolSym h3 (bInit && letsOk a))).setHead T.tSig a := by
        have : ((s5.write tDet (boolSym h3 (bInit && letsOk a))).setHead T.tSig a).heads T.tQA = 0 := by
          dsimp only [MState.setHead]; rw [ite_eq_right (ne_symm hSigQA)]; exact hhQA
        rw [<- this, MState.setHead_same]
      rw [h1']
    have hforP : EvalMProg S (forUnary T.tQA (checkAtMostOneFinProg hA T.tQ2 T.tTransA tSeen tDet))
        (invP 0) ((invP P.qASize).setHead T.tQA 0) := by
      refine forUnary_eval (inv := invP) (by rw [hinvP0]; exact hspA)
        (by rw [hinvP0]; dsimp only [invA, MState.setHead]
            rw [ite_eq_right hQATr, ite_eq_right (ne_symm hSigQA)]; exact hhQA)
        hQAS (by rw [hinvP0]; dsimp only [invA, MState.setHead, MState.write]
                 rw [ite_eq_right hQAD, hs5_tp T.tQA hQAQ2 hQAS' hQAD]; exact hP.hQA) ?_
      intro p hp hspP hhdp htpp
      have hBndP : a * (P.qASize * P.qASize) + p * P.qASize + P.qASize < S := by
        have h1' : p * P.qASize + P.qASize = (p + 1) * P.qASize := by rw [Nat.succ_mul]
        have h2' : (p + 1) * P.qASize <= P.qASize * P.qASize := Nat.mul_le_mul_right P.qASize hp
        have h3' : a * (P.qASize * P.qASize) + P.qASize * P.qASize = (a + 1) * (P.qASize * P.qASize) := by
          rw [Nat.succ_mul]
        have h4' : (a + 1) * (P.qASize * P.qASize) <= P.sigmaSize * (P.qASize * P.qASize) :=
          Nat.mul_le_mul_right _ ha
        omega
      cases checkAtMostOneFinProg_eval (n := P.qASize) (tLim := T.tQ2) (tArr := T.tTransA)
          (tSeen := tSeen) (tOk := tDet) (b0 := bPrev && rowsOk a p) hA
          hQ2Tr hQ2S hQ2D hTrS' hTrD hSD hspP
          (by dsimp only [invP, MState.setHead]
              rw [ite_eq_right hQ2Tr, ite_eq_right (ne_symm hQAQ2), ite_eq_right (ne_symm hSigQ2)]; exact hhQ2)
          hQAS (by dsimp only [invP, MState.setHead, MState.write]; rw [ite_eq_right hQ2D]; exact hs5_uQ2)
          (by dsimp only [invP, MState.setHead]; rw [ite_eq_left rfl]; exact hBndP)
          (by dsimp only [invP, MState.read, MState.setHead, MState.write]
              rw [ite_eq_right (ne_symm hTrS'), ite_eq_right (ne_symm hQAS'),
                  ite_eq_right (ne_symm hSigSeen), ite_eq_right hSD]; exact hs5_seen)
          (by dsimp only [invP, MState.read, MState.setHead, MState.write]
              rw [ite_eq_right (ne_symm hTrD), ite_eq_right (ne_symm hQAD),
                  ite_eq_right (ne_symm hSigD), ite_eq_left rfl, writeTape_self]) with
      | intro okR hokR =>
      have hokEq : okR = rowOk a p := by
        have htpTr : (invP p).tapes T.tTransA = s5.tapes T.tTransA := by
          dsimp only [invP, MState.setHead, MState.write]; exact ite_eq_right hTrD
        have hhdTr : (invP p).heads T.tTransA = a * (P.qASize * P.qASize) + p * P.qASize := by
          dsimp only [invP, MState.setHead]; exact ite_eq_left rfl
        have hspecR := hokR.2; rw [htpTr, hhdTr] at hspecR
        have hspecC := (countAtMostOne_spec (fun q => decide (Not (s5.tapes T.tTransA
            (a * (P.qASize * P.qASize) + p * P.qASize + q) = omegaBarSym hA .negInf))) P.qASize).2
        have hiff : okR = true <-> rowOk a p = true := Iff.trans hspecR (Iff.symm (Iff.trans hspecC (Iff.intro
          (fun h j1 j2 h1 h2 hn1 hn2 => h j1 j2 h1 h2 (decide_eq_true hn1) (decide_eq_true hn2))
          (fun h j1 j2 h1 h2 hp1 hp2 => h j1 j2 h1 h2 (of_decide_eq_true hp1) (of_decide_eq_true hp2)))))
        cases h1 : okR <;> cases h2 : rowOk a p
        . rfl
        . exact absurd (hiff.mpr h2) (by rw [h1]; decide)
        . exact absurd (hiff.mp h1) (by rw [h2]; decide)
        . rfl
      refine Exists.intro _ (And.intro hokR.1 (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [MState.setHead, MState.write, invP]
        rw [ite_eq_right hQATr, ite_eq_right hQATr, ite_eq_left rfl]
      . dsimp only [MState.setHead, MState.write, invP, invA]
        rw [ite_eq_right hQAD, ite_eq_right hQAD, ite_eq_right hQAD]
      . rw [hokEq, Bool.and_assoc]
        dsimp only [invP, rowsOk, allNat, MState.move, MState.setHead, MState.write, applyMove]
        rw [ite_eq_left rfl]; congr 1
        . funext t'; by_cases hq : t' = T.tQA
          . subst hq; simp only [ite_true, ite_eq_right hQATr]
          . by_cases htr : t' = T.tTransA
            . subst htr; simp only [ite_true, ite_eq_right hq]; rw [Nat.succ_mul]; omega
            . by_cases hs : t' = T.tSig
              . subst hs; simp only [ite_true, ite_eq_right hq, ite_eq_right htr]
              . simp only [ite_eq_right hq, ite_eq_right htr, ite_eq_right hs]
        . funext t'; by_cases hd : t' = tDet
          . subst hd; simp only [ite_true, ite_eq_right (ne_symm hTrD),
              ite_eq_right (ne_symm hQAD), ite_eq_right (ne_symm hSigD)]
            funext j; by_cases hj : j = s5.heads t'
            . rw [hj, writeTape_self, writeTape_self]; dsimp only [bPrev]
              rw [Bool.and_assoc, Bool.and_assoc, Bool.and_assoc]
            . rw [writeTape_ne _ _ hj, writeTape_ne _ _ hj, writeTape_ne _ _ hj]
          . simp only [ite_eq_right hd]
    rw [hinvP0] at hforP
    refine Exists.intro _ (And.intro hforP (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [invP, MState.setHead]
      rw [ite_eq_right hSigQA, ite_eq_right hSigTr, ite_eq_right hSigQA, ite_eq_left rfl]
    . dsimp only [invP, invA, MState.setHead, MState.write]; rw [ite_eq_right hSigD, ite_eq_right hSigD]
    . dsimp only [invP, invA, bPrev, letsOk, allNat, MState.move, MState.setHead, applyMove]
      rw [Bool.and_assoc]; congr 1; funext t'
      by_cases hs : t' = T.tSig
      . subst hs; simp only [ite_true, ite_eq_right hSigQA, ite_eq_right hSigTr]
      . by_cases htr : t' = T.tTransA
        . subst htr; simp only [ite_true, ite_eq_right hs, ite_eq_right (ne_symm hQATr)]; rw [Nat.succ_mul]
        . by_cases hq : t' = T.tQA
          . subst hq; simp only [ite_true, ite_eq_right hs, ite_eq_right htr]; exact hhQA.symm
          . simp only [ite_eq_right hs, ite_eq_right htr, ite_eq_right hq]
  rw [hinvA0] at hforA
  have hrewTr := rewind_eval (t := T.tTransA) (evalMProg_inSpace hforA).2
  let stEnd := s5.write tDet (boolSym h3 (bInit && letsOk P.sigmaSize))
  have hendEq : ((invA P.sigmaSize).setHead T.tSig 0).setHead T.tTransA 0 = stEnd := by
    dsimp only [invA, stEnd, MState.setHead]; congr 1; funext t'
    by_cases htr : t' = T.tTransA
    . subst htr; rw [ite_eq_left rfl]; exact hhTransA.symm
    . by_cases hs : t' = T.tSig
      . subst hs; rw [ite_eq_right htr, ite_eq_left rfl]; exact hhSig.symm
      . simp only [ite_eq_right htr, ite_eq_right hs]; rfl
  rw [hendEq] at hrewTr
  have hFull : EvalMProg S (checkDetAProg hA T tSeen tDet) st stEnd :=
    EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq hbInit.1 (EvalMProg.seq h4
      (EvalMProg.seq h5 (EvalMProg.seq hforA hrewTr)))))
  have hReadEnd : stEnd.read tDet = boolSym h3 (bInit && letsOk P.sigmaSize) := by
    dsimp only [stEnd, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  have hDetIff : (bInit && letsOk P.sigmaSize) = true <-> P.autA.IsDeterministic := by
    rw [Bool.and_eq_true]
    have hInitIff : bInit = true <->
        forall p1 p2 : Fin P.qASize, Not (P.autA.init p1 = NMax.negInf) ->
          Not (P.autA.init p2 = NMax.negInf) -> p1 = p2 := by
      have hspecI := hbInit.2
      have htpI : s2.tapes T.tInitA = st.tapes T.tInitA := hs2_tp T.tInitA (neS 5) (neD 5)
      have hhdI : s2.heads T.tInitA = 0 := hhInitA
      rw [htpI, hhdI] at hspecI
      rw [hspecI]
      constructor
      . intro h p1 p2 hp1 hp2
        refine Fin.ext (h p1.val p2.val p1.isLt p2.isLt ?_ ?_)
        . rw [Nat.zero_add, hP.hInitA p1]; exact fun heq => hp1 ((omegaBarSym_negInf_iff hA _).mp heq)
        . rw [Nat.zero_add, hP.hInitA p2]; exact fun heq => hp2 ((omegaBarSym_negInf_iff hA _).mp heq)
      . intro h j1 j2 hj1 hj2 h1' h2'
        rw [Nat.zero_add] at h1' h2'
        have hp1 : Not (P.autA.init (Fin.mk j1 hj1) = NMax.negInf) := fun heq =>
          h1' (by rw [hP.hInitA (Fin.mk j1 hj1)]; exact (omegaBarSym_negInf_iff hA _).mpr heq)
        have hp2 : Not (P.autA.init (Fin.mk j2 hj2) = NMax.negInf) := fun heq =>
          h2' (by rw [hP.hInitA (Fin.mk j2 hj2)]; exact (omegaBarSym_negInf_iff hA _).mpr heq)
        exact congrArg Fin.val (h (Fin.mk j1 hj1) (Fin.mk j2 hj2) hp1 hp2)
    have hTrIff : letsOk P.sigmaSize = true <->
        forall (a : Fin P.sigmaSize) (p q1 q2 : Fin P.qASize),
          Not (P.autA.trans a p q1 = NMax.negInf) -> Not (P.autA.trans a p q2 = NMax.negInf) -> q1 = q2 := by
      have htpT : s5.tapes T.tTransA = st.tapes T.tTransA := hs5_tp T.tTransA (ne 7 4) (neS 7) (neD 7)
      dsimp only [letsOk, rowsOk]; rw [allNat_eq_true_iff]
      constructor
      . intro h a p q1 q2 hq1 hq2
        have h1' := (allNat_eq_true_iff _ P.qASize).mp (h a.val a.isLt) p.val p.isLt
        have h2' := (countAtMostOne_spec _ P.qASize).2.mp h1'
        have hidx1 : a.val * (P.qASize * P.qASize) + p.val * P.qASize + q1.val =
            (a.val * P.qASize + p.val) * P.qASize + q1.val := by rw [Nat.add_mul, Nat.mul_assoc]
        have hidx2 : a.val * (P.qASize * P.qASize) + p.val * P.qASize + q2.val =
            (a.val * P.qASize + p.val) * P.qASize + q2.val := by rw [Nat.add_mul, Nat.mul_assoc]
        refine Fin.ext (h2' q1.val q2.val q1.isLt q2.isLt ?_ ?_)
        . rw [decide_eq_true_iff, htpT, hidx1, hP.hTransA a p q1]
          exact fun heq => hq1 ((omegaBarSym_negInf_iff hA _).mp heq)
        . rw [decide_eq_true_iff, htpT, hidx2, hP.hTransA a p q2]
          exact fun heq => hq2 ((omegaBarSym_negInf_iff hA _).mp heq)
      . intro h a ha; rw [allNat_eq_true_iff]; intro p hp; rw [(countAtMostOne_spec _ P.qASize).2]
        intro q1 q2 hq1 hq2 hn1 hn2
        have hidx1 : a * (P.qASize * P.qASize) + p * P.qASize + q1 = (a * P.qASize + p) * P.qASize + q1 := by
          rw [Nat.add_mul, Nat.mul_assoc]
        have hidx2 : a * (P.qASize * P.qASize) + p * P.qASize + q2 = (a * P.qASize + p) * P.qASize + q2 := by
          rw [Nat.add_mul, Nat.mul_assoc]
        have ht1 : Not (P.autA.trans (Fin.mk a ha) (Fin.mk p hp) (Fin.mk q1 hq1) = NMax.negInf) := fun heq =>
          of_decide_eq_true hn1 (by rw [htpT, hidx1, hP.hTransA (Fin.mk a ha) (Fin.mk p hp) (Fin.mk q1 hq1)]
                                    exact (omegaBarSym_negInf_iff hA _).mpr heq)
        have ht2 : Not (P.autA.trans (Fin.mk a ha) (Fin.mk p hp) (Fin.mk q2 hq2) = NMax.negInf) := fun heq =>
          of_decide_eq_true hn2 (by rw [htpT, hidx2, hP.hTransA (Fin.mk a ha) (Fin.mk p hp) (Fin.mk q2 hq2)]
                                    exact (omegaBarSym_negInf_iff hA _).mpr heq)
        exact congrArg Fin.val (h (Fin.mk a ha) (Fin.mk p hp) (Fin.mk q1 hq1) (Fin.mk q2 hq2) ht1 ht2)
    exact Iff.trans (and_congr hInitIff hTrIff) Iff.rfl
  refine Exists.intro stEnd (And.intro hFull (And.intro ?_
    (And.intro ?_ (And.intro hhQ2 (And.intro (fun _ => rfl) ?_)))))
  . rw [hReadEnd]; exact Iff.trans (Iff.intro (boolSym_inj h3) (fun h => by rw [h])) hDetIff
  . rw [hReadEnd]; cases bInit && letsOk P.sigmaSize
    . exact Or.inr rfl
    . exact Or.inl rfl
  . intro t hQ hS hD'; dsimp only [stEnd, MState.write]; rw [ite_eq_right hD']; exact hs5_tp t hQ hS hD'

/-- Syntactic validity together with determinism of the first automaton `A` lies in `PSPACE`. -/
theorem validDetPairLang_inPSPACE : InPSPACE ValidDetPairLang := by
  let T := stdParserTapes (k := 14) (by omega)
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let tSeen : Fin 14 := Fin.mk 12 (by omega)
  let tDet : Fin 14 := Fin.mk 13 (by omega)
  let prog : MProg 14 5 :=
    .seq (parsePairProg h5 T)
      (.cond T.tOk (fun a => decide (a = boolSym h3 true))
        (checkDetAProg h5 T tSeen tDet)
        (.write tDet (boolSym h3 false)))
  have hDetProg : prog.isDet = true := by
    dsimp only [prog, MProg.isDet]
    rw [parsePairProg_isDet, MProg.cond_isDet (checkDetAProg_isDet h5 T tSeen tDet) rfl]; rfl
  refine inPSPACE_of_MProg (k := 14) (alpha := 5) (c := 2) (d := 1) (by omega) h3
    prog hDetProg tDet (fun a => decide (a = boolSym h3 true)) ValidDetPairLang ?_
  intro x
  have hSx : x.length < polyBound 2 1 x.length := by dsimp only [polyBound]; rw [Nat.pow_one]; omega
  cases parsePairProg_eval (S := polyBound 2 1 x.length) h5 T (stdParserTapes_distinct (by omega)) x
      (initMState_inSpace (by omega) h3 x (by omega) (by omega)) rfl hSx (fun _ => rfl) with
  | intro s1 hs1 =>
  have hsp1 := (evalMProg_inSpace hs1.1).2
  have hspec := hs1.2.2.2.2.2.2
  cases hd : decodeMaxPlusPair x with
  | none =>
    rw [hd] at hspec
    have hc : EvalMProg (polyBound 2 1 x.length)
        (.cond T.tOk (fun a => decide (a = boolSym h3 true))
          (checkDetAProg h5 T tSeen tDet) (.write tDet (boolSym h3 false)))
        s1 (s1.write tDet (boolSym h3 false)) :=
      EvalMProg.condFalse hsp1 (by rw [hspec]; exact decide_eq_false (boolSym_false_ne_true h3))
        (EvalMProg.write hsp1)
    refine Exists.intro (s1.write tDet (boolSym h3 false)) (And.intro (EvalMProg.seq hs1.1 hc) ?_)
    have hrd : (s1.write tDet (boolSym h3 false)).read tDet = boolSym h3 false := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    rw [hrd, decide_eq_false (boolSym_false_ne_true h3)]
    refine Iff.intro (fun h => by cases h) (fun hVal => ?_)
    cases hVal with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3' =>
    cases h3' with | intro A h4 => cases h4 with | intro B h5' =>
    rw [h5'.1, decodeMaxPlusPair_encodeMaxPlusPair] at hd; cases hd
  | some P =>
    rw [hd] at hspec
    have hxEq : x = encodeMaxPlusPair P.autA P.autB := encodeMaxPlusPair_of_decodeMaxPlusPair hd
    have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB
    rw [<- hxEq] at hBnds
    cases checkDetAProg_eval h5 T (tSeen := tSeen) (tDet := tDet) (P := P) (st := s1)
        (stdParserTapes_distinct (by omega))
        (stdParserTapes_ne_of_ge (by omega) (by decide))
        (stdParserTapes_ne_of_ge (by omega) (by decide))
        (fin_ne_of_val_ne (by decide)) hsp1 hspec.2 hs1.2.2.2.1
        (by omega) (by omega) (by omega) with | intro s2 hs2 =>
    have hc : EvalMProg (polyBound 2 1 x.length)
        (.cond T.tOk (fun a => decide (a = boolSym h3 true))
          (checkDetAProg h5 T tSeen tDet) (.write tDet (boolSym h3 false))) s1 s2 :=
      EvalMProg.condTrue hsp1 (by rw [hspec.1]; exact decide_eq_true rfl) hs2.1
    refine Exists.intro s2 (And.intro (EvalMProg.seq hs1.1 hc) ?_)
    rw [decide_eq_true_iff, hs2.2.1]
    constructor
    . intro hDet
      exact Exists.intro P.sigmaSize (Exists.intro P.qASize (Exists.intro P.qBSize
        (Exists.intro P.autA (Exists.intro P.autB (And.intro hxEq hDet)))))
    . intro hVal
      cases hVal with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3' =>
      cases h3' with | intro A h4 => cases h4 with | intro B h5' =>
      have heq := encodeMaxPlusPair_inj (hxEq.symm.trans h5'.1); cases heq; exact h5'.2

/-! ## Section 2: Subset-Reachability Semantics and Short Witness Bounds -/

/-- Computable boolean disjunction over `Fin n`. -/
def finAny (n : Nat) (p : Fin n -> Bool) : Bool :=
  finFold n false (fun i acc => p i || acc)

private theorem finAnyAux_eq_true_iff {n : Nat} (p : Fin n -> Bool) :
    forall (k : Nat) (hk : k <= n),
      finFoldAux false (fun i acc => p i || acc) k hk = true <->
        exists i : Fin n, i.val < k /\ p i = true := by
  intro k; induction k with
  | zero =>
    intro hk; dsimp only [finFoldAux]
    exact Iff.intro (fun h => by cases h) (fun h => by cases h with | intro i hi => omega)
  | succ k ih =>
    intro hk; dsimp only [finFoldAux]; rw [Bool.or_eq_true, ih (Nat.le_of_succ_le hk)]
    constructor
    . intro h; cases h with
      | inl hcur => exact Exists.intro (Fin.mk k hk) (And.intro (Nat.lt_succ_self k) hcur)
      | inr hex => cases hex with | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)
    . intro h; cases h with | intro i hi =>
      by_cases hik : i.val = k
      . left; have heq : i = Fin.mk k hk := Fin.ext hik; rw [<- heq]; exact hi.2
      . right; exact Exists.intro i (And.intro (by omega) hi.2)

/-- `finAny n p = true` iff some `i : Fin n` satisfies `p i = true`. -/
theorem finAny_eq_true_iff {n : Nat} (p : Fin n -> Bool) :
    finAny n p = true <-> exists i : Fin n, p i = true := by
  dsimp only [finAny, finFold]; rw [finAnyAux_eq_true_iff]
  exact Iff.intro (fun h => by cases h with | intro i hi => exact Exists.intro i hi.2)
    (fun h => by cases h with | intro i hi => exact Exists.intro i (And.intro i.isLt hi))

private theorem finMaxNMax_eq_negInf_iff {n : Nat} (f : Fin n -> NMax) :
    finMax n NMax.negInf NMax.max f = NMax.negInf <-> forall i : Fin n, f i = NMax.negInf := by
  constructor
  . intro h i
    have hle : NMax.le (f i) (finMax n NMax.negInf NMax.max f) := le_finMax srNMax f i
    rw [h] at hle; cases hf : f i with | negInf => rfl | fin m => rw [hf] at hle; cases hle
  . intro hf
    exact NMax.le_antisymm (finMax_le srNMax f NMax.negInf (fun i => by rw [hf i]; trivial)) trivial

private theorem finMaxNMax_ne_negInf_iff {n : Nat} (f : Fin n -> NMax) :
    Not (finMax n NMax.negInf NMax.max f = NMax.negInf) <-> exists i : Fin n, Not (f i = NMax.negInf) := by
  have haux : forall (k : Nat) (hk : k <= n),
      Not (finFoldAux NMax.negInf (fun i acc => NMax.max acc (f i)) k hk = NMax.negInf) ->
        exists i : Fin n, i.val < k /\ Not (f i = NMax.negInf) := by
    intro k; induction k with
    | zero => intro _ h; exact absurd rfl h
    | succ k ih =>
      intro hk h; dsimp only [finFoldAux] at h
      cases hfk : f (Fin.mk k hk) with
      | fin m => exact Exists.intro (Fin.mk k hk) (And.intro (Nat.lt_succ_self k) (by rw [hfk]; intro e; cases e))
      | negInf =>
        rw [hfk] at h
        have hmax : NMax.max (finFoldAux NMax.negInf (fun i acc => NMax.max acc (f i)) k (Nat.le_of_succ_le hk))
            NMax.negInf = finFoldAux NMax.negInf (fun i acc => NMax.max acc (f i)) k (Nat.le_of_succ_le hk) := by
          cases finFoldAux NMax.negInf (fun i acc => NMax.max acc (f i)) k (Nat.le_of_succ_le hk) <;> rfl
        rw [hmax] at h
        cases ih (Nat.le_of_succ_le hk) h with | intro i hi =>
        exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)
  constructor
  . intro h; cases haux n (Nat.le_refl n) h with | intro i hi => exact Exists.intro i hi.2
  . intro hex h0; cases hex with | intro i hi => exact hi ((finMaxNMax_eq_negInf_iff f).mp h0 i)

private theorem nmax_add_ne_negInf_iff (a b : NMax) :
    Not (NMax.add a b = NMax.negInf) <-> Not (a = NMax.negInf) /\ Not (b = NMax.negInf) := by
  cases a <;> cases b <;> simp [NMax.add]

/-- Initial reachable state indicator vector of `A` (`true` iff `A.init p != -infty`). -/
def reachInit {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) : Fin qSize -> Bool :=
  fun p => decide (Not (A.init p = NMax.negInf))

/-- One-letter forward subset-reachability step under letter `a` from state subset `S`. -/
def reachStep {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (a : Fin sigmaSize) (S : Fin qSize -> Bool) : Fin qSize -> Bool :=
  fun j => finAny qSize (fun i => S i && decide (Not (A.trans a i j = NMax.negInf)))

/-- Iterated forward subset-reachability vector starting from subset `S` along word `w`. -/
def reachVecFrom {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    (Fin qSize -> Bool) -> List (Fin sigmaSize) -> (Fin qSize -> Bool)
  | S, [] => S
  | S, a :: w => reachVecFrom A (reachStep A a S) w

/-- Forward subset-reachability vector of `A` after reading `w` from initial states. -/
def reachVec {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) : Fin qSize -> Bool :=
  reachVecFrom A (reachInit A) w

/-- Word concatenation composes `reachVecFrom` sequentially from left to right. -/
theorem reachVecFrom_append {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (S : Fin qSize -> Bool) (u v : List (Fin sigmaSize)) :
    reachVecFrom A S (u ++ v) = reachVecFrom A (reachVecFrom A S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih (reachStep A a S)

/-- Characterization of `reachVecFrom`: state `j` is reachable along `w` from `S` iff some
    `p` in `S` has a finite `w`-path to `j`. -/
theorem reachVecFrom_eq_true_iff {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) :
    forall (S : Fin qSize -> Bool) (j : Fin qSize),
      reachVecFrom A S w j = true <->
        exists p : Fin qSize, S p = true /\ Not (A.evalMat w p j = NMax.negInf) := by
  induction w with
  | nil =>
    intro S j; dsimp only [reachVecFrom, MaxPlusAutomaton.evalMat, Mat.idMat, srNMax]
    constructor
    . intro hS; exact Exists.intro j (And.intro hS (by rw [ite_eq_left rfl]; intro e; cases e))
    . intro hex; cases hex with | intro p hp =>
      by_cases hpj : p = j
      . subst hpj; exact hp.1
      . rw [ite_eq_right hpj] at hp; exact absurd rfl hp.2
  | cons a w ih =>
    intro S j; dsimp only [reachVecFrom]; rw [ih (reachStep A a S) j]
    constructor
    . intro hex; cases hex with | intro k hk =>
      dsimp only [reachStep] at hk
      cases (finAny_eq_true_iff _).mp hk.1 with | intro p hp =>
      rw [Bool.and_eq_true, decide_eq_true_iff] at hp
      refine Exists.intro p (And.intro hp.1 ?_)
      change Not (finMax qSize NMax.negInf NMax.max
        (fun r => NMax.add (A.trans a p r) (A.evalMat w r j)) = NMax.negInf)
      rw [finMaxNMax_ne_negInf_iff]
      exact Exists.intro k ((nmax_add_ne_negInf_iff _ _).mpr (And.intro hp.2 hk.2))
    . intro hex; cases hex with | intro p hp =>
      have hne := hp.2
      change Not (finMax qSize NMax.negInf NMax.max
        (fun r => NMax.add (A.trans a p r) (A.evalMat w r j)) = NMax.negInf) at hne
      cases (finMaxNMax_ne_negInf_iff _).mp hne with | intro k hk =>
      have hboth := (nmax_add_ne_negInf_iff _ _).mp hk
      refine Exists.intro k (And.intro ?_ hboth.2)
      dsimp only [reachStep]; rw [finAny_eq_true_iff]
      exact Exists.intro p (by rw [Bool.and_eq_true, decide_eq_true_iff]; exact And.intro hp.1 hboth.1)

/-- `A.eval w = -infty` iff no state reachable along `w` has a finite final weight. -/
theorem eval_eq_negInf_iff_reachVec {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) :
    A.eval w = NMax.negInf <-> forall j : Fin qSize, reachVec A w j = true -> A.final j = NMax.negInf := by
  dsimp only [MaxPlusAutomaton.eval, reachVec]; rw [finMaxNMax_eq_negInf_iff]
  constructor
  . intro h j hj
    cases (reachVecFrom_eq_true_iff A w (reachInit A) j).mp hj with | intro p hp =>
    have h0 := (finMaxNMax_eq_negInf_iff _).mp (h p) j
    have hpInit : Not (A.init p = NMax.negInf) := of_decide_eq_true hp.1
    cases hi : A.init p with
    | negInf => exact absurd hi hpInit
    | fin _ =>
      cases hm : A.evalMat w p j with
      | negInf => exact absurd hm hp.2
      | fin _ => cases hf : A.final j with | negInf => rfl | fin _ => rw [hi, hm, hf] at h0; cases h0
  . intro h p; rw [finMaxNMax_eq_negInf_iff]; intro j
    cases hi : A.init p with
    | negInf => rfl
    | fin _ =>
      cases hm : A.evalMat w p j with
      | negInf => rfl
      | fin _ =>
        have hreach : reachVecFrom A (reachInit A) w j = true := by
          rw [reachVecFrom_eq_true_iff]
          exact Exists.intro p (And.intro (decide_eq_true (by rw [hi]; intro e; cases e))
            (by rw [hm]; intro e; cases e))
        rw [h j hreach]; rfl

/-- Bijective binary ranking of boolean vectors `Fin q -> Bool` into `Fin (2 ^ q)`. -/
def boolVecRank : (q : Nat) -> (Fin q -> Bool) -> Fin (2 ^ q)
  | 0, _ => Fin.mk 0 (by decide)
  | q + 1, v =>
    let r := boolVecRank q (fun i => v i.castSucc)
    Fin.mk (2 * r.val + (v (Fin.last q)).toNat) (by
      have hr := r.isLt
      have hb : (v (Fin.last q)).toNat <= 1 := by cases v (Fin.last q) <;> decide
      rw [Nat.pow_succ]; omega)

/-- Injectivity of `boolVecRank`. -/
theorem boolVecRank_inj : forall (q : Nat) {v1 v2 : Fin q -> Bool},
    boolVecRank q v1 = boolVecRank q v2 -> v1 = v2 := by
  intro q; induction q with
  | zero => intro _ _ _; funext i; exact Fin.elim0 i
  | succ q ih =>
    intro v1 v2 heq
    have hv := congrArg Fin.val heq; dsimp only [boolVecRank] at hv
    have hb1 : (v1 (Fin.last q)).toNat <= 1 := by cases v1 (Fin.last q) <;> decide
    have hb2 : (v2 (Fin.last q)).toNat <= 1 := by cases v2 (Fin.last q) <;> decide
    have hpre := ih (Fin.ext (by omega) :
      boolVecRank q (fun i => v1 i.castSucc) = boolVecRank q (fun i => v2 i.castSucc))
    have hlast : v1 (Fin.last q) = v2 (Fin.last q) := by
      have hbe : (v1 (Fin.last q)).toNat = (v2 (Fin.last q)).toNat := by omega
      cases h1 : v1 (Fin.last q) <;> cases h2 : v2 (Fin.last q) <;> simp [h1, h2] at hbe |-
    funext i; cases i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact congrFun hpre j

private def boolVecPairRank (qA qB : Nat) (p : Prod (Fin qA -> Bool) (Fin qB -> Bool)) :
    Fin (2 ^ (qA + qB)) :=
  boolVecRank (qA + qB) (fun i =>
    if h : i.val < qA then p.1 (Fin.mk i.val h) else p.2 (Fin.mk (i.val - qA) (by omega)))

private theorem boolVecPairRank_inj (qA qB : Nat) {p1 p2 : Prod (Fin qA -> Bool) (Fin qB -> Bool)}
    (h : boolVecPairRank qA qB p1 = boolVecPairRank qA qB p2) : p1 = p2 := by
  have hf := boolVecRank_inj (qA + qB) h
  cases p1 with | mk u1 v1 => cases p2 with | mk u2 v2 =>
  congr 1
  . funext i
    have hi := congrFun hf (Fin.mk i.val (by omega))
    dsimp only [] at hi; rw [dite_left i.isLt, dite_left i.isLt] at hi; exact hi
  . funext j
    have hj := congrFun hf (Fin.mk (qA + j.val) (by omega))
    have hnot : Not (qA + j.val < qA) := by omega
    dsimp only [] at hj; rw [dite_right hnot, dite_right hnot] at hj
    have hsub : qA + j.val - qA = j.val := by omega
    simpa only [hsub] using hj

/-- Short-witness theorem for non-totality: `B` fails to be total iff some word of length at
    most `2 ^ qBSize` evaluates to `-infty`. -/
theorem not_isTotal_short_witness {sigmaSize qBSize : Nat} (B : MaxPlusAutomaton sigmaSize qBSize) :
    Not B.IsTotal <->
      exists w : List (Fin sigmaSize), w.length <= 2 ^ qBSize /\ B.eval w = NMax.negInf := by
  let RB : (Fin qBSize -> Bool) -> (Fin qBSize -> Bool) -> Prop :=
    fun S1 S2 => exists a : Fin sigmaSize, reachStep B a S1 = S2
  have hWordToRel : forall (w : List (Fin sigmaSize)) (S : Fin qBSize -> Bool),
      RelPow RB w.length S (reachVecFrom B S w) := by
    intro w; induction w with
    | nil => intro S; exact RelPow.zero S
    | cons a w ih => intro S; rw [List.length_cons]; exact RelPow.succ (Exists.intro a rfl) (ih (reachStep B a S))
  have hRelToWord : forall (k : Nat) (S1 S2 : Fin qBSize -> Bool),
      RelPow RB k S1 S2 -> exists w : List (Fin sigmaSize), w.length = k /\ reachVecFrom B S1 w = S2 := by
    intro k S1 S2 hrel; induction hrel with
    | zero u => exact Exists.intro [] (And.intro rfl rfl)
    | succ hr _ ih =>
      cases hr with | intro a ha => cases ih with | intro w hw =>
      exact Exists.intro (a :: w) (And.intro (by rw [List.length_cons, hw.1])
        (by dsimp only [reachVecFrom]; rw [ha, hw.2]))
  constructor
  . intro hNotTot
    have hex : exists w : List (Fin sigmaSize), B.eval w = NMax.negInf :=
      Classical.byContradiction (fun hno => hNotTot (fun w hw => hno (Exists.intro w hw)))
    cases hex with | intro w hw =>
    cases relPow_short_path (boolVecRank qBSize) (fun _ _ h => boolVecRank_inj qBSize h)
        (hWordToRel w (reachInit B)) with | intro k' hk' =>
    cases hRelToWord k' (reachInit B) (reachVec B w) hk'.2 with | intro w' hw' =>
    refine Exists.intro w' (And.intro (by rw [hw'.1]; exact hk'.1) ?_)
    rw [eval_eq_negInf_iff_reachVec]; dsimp only [reachVec]; rw [hw'.2]
    exact (eval_eq_negInf_iff_reachVec B w).mp hw
  . intro hex hTot; cases hex with | intro w hw => exact hTot w hw.2

/-- Short-witness theorem for support inclusion: `DomSub A B` fails iff some word of length at
    most `2 ^ (qASize + qBSize)` has finite weight in `A` and `-infty` in `B`. -/
theorem not_domSub_short_witness {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    Not (MaxPlusAutomaton.DomSub A B) <->
      exists w : List (Fin sigmaSize), w.length <= 2 ^ (qASize + qBSize) /\
        Not (A.eval w = NMax.negInf) /\ B.eval w = NMax.negInf := by
  let RAB : Prod (Fin qASize -> Bool) (Fin qBSize -> Bool) ->
      Prod (Fin qASize -> Bool) (Fin qBSize -> Bool) -> Prop :=
    fun p1 p2 => exists a : Fin sigmaSize, reachStep A a p1.1 = p2.1 /\ reachStep B a p1.2 = p2.2
  have hWordToRel : forall (w : List (Fin sigmaSize)) (SA : Fin qASize -> Bool) (SB : Fin qBSize -> Bool),
      RelPow RAB w.length (SA, SB) (reachVecFrom A SA w, reachVecFrom B SB w) := by
    intro w; induction w with
    | nil => intro SA SB; exact RelPow.zero (SA, SB)
    | cons a w ih =>
      intro SA SB; rw [List.length_cons]
      exact RelPow.succ (Exists.intro a (And.intro rfl rfl)) (ih (reachStep A a SA) (reachStep B a SB))
  have hRelToWord : forall (k : Nat) (p1 p2 : Prod (Fin qASize -> Bool) (Fin qBSize -> Bool)),
      RelPow RAB k p1 p2 -> exists w : List (Fin sigmaSize), w.length = k /\
        reachVecFrom A p1.1 w = p2.1 /\ reachVecFrom B p1.2 w = p2.2 := by
    intro k p1 p2 hrel; induction hrel with
    | zero u => exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
    | succ hr _ ih =>
      cases hr with | intro a ha => cases ih with | intro w hw =>
      exact Exists.intro (a :: w) (And.intro (by rw [List.length_cons, hw.1])
        (And.intro (by dsimp only [reachVecFrom]; rw [ha.1, hw.2.1])
          (by dsimp only [reachVecFrom]; rw [ha.2, hw.2.2])))
  constructor
  . intro hNotDom
    have hex : exists w : List (Fin sigmaSize), Not (A.eval w = NMax.negInf) /\ B.eval w = NMax.negInf :=
      Classical.byContradiction (fun hno => hNotDom (fun w hA hB => hno (Exists.intro w (And.intro hA hB))))
    cases hex with | intro w hw =>
    cases relPow_short_path (boolVecPairRank qASize qBSize)
        (fun _ _ h => boolVecPairRank_inj qASize qBSize h)
        (hWordToRel w (reachInit A) (reachInit B)) with | intro k' hk' =>
    cases hRelToWord k' (reachInit A, reachInit B) (reachVec A w, reachVec B w) hk'.2 with | intro w' hw' =>
    refine Exists.intro w' (And.intro (by rw [hw'.1]; exact hk'.1) (And.intro ?_ ?_))
    . intro hA0
      have h1 := (eval_eq_negInf_iff_reachVec A w').mp hA0
      dsimp only [reachVec] at h1; rw [hw'.2.1] at h1
      exact hw.1 ((eval_eq_negInf_iff_reachVec A w).mpr h1)
    . rw [eval_eq_negInf_iff_reachVec]; dsimp only [reachVec]; rw [hw'.2.2]
      exact (eval_eq_negInf_iff_reachVec B w).mp hw.2
  . intro hex hDom; cases hex with | intro w hw => exact hDom w hw.2.1 hw.2.2

/-! ## Section 3: Shared Linear-Space Subset-Reachability `MProg`s and `PSPACE` Deciders -/

/-- Predicate stating that cells `0 .. q - 1` of `f` hold `boolSym h3 (V i)` for each `i : Fin q`. -/
def IsBoolVecTape {alpha q : Nat} (h3 : 3 <= alpha) (f : Nat -> Fin alpha) (V : Fin q -> Bool) : Prop :=
  forall i : Fin q, f i.val = boolSym h3 (V i)

/-- Deterministic `MProg` initializing `tCur[0 .. q - 1]` to `reachInit` from `tInit`, guided
    by unary `tQ`, rewinding `tInit` and `tCur` to `0`. -/
def initReachProg {k alpha : Nat} (hA : 5 <= alpha) (tQ tInit tCur : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (forUnary tQ
          (.seq (.cond tInit (fun a => decide (a = omegaBarSym hA .negInf))
                  (.write tCur (boolSym h3 false))
                  (.write tCur (boolSym h3 true)))
                (.seq (.move tInit .right) (.move tCur .right))))
       (.seq (rewind tInit) (rewind tCur))

/-- `initReachProg` is deterministic. -/
theorem initReachProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (tQ tInit tCur : Fin k) :
    (initReachProg hA tQ tInit tCur).isDet = true := by
  dsimp only [initReachProg, MProg.isDet]
  rw [forUnary_isDet (by dsimp only [MProg.isDet, MProg.move]; rw [MProg.cond_isDet rfl rfl]; rfl),
      rewind_isDet, rewind_isDet]; rfl

/-- Exact big-step specification of `initReachProg`. -/
theorem initReachProg_eval {k alpha S sigmaSize qSize : Nat} (hA : 5 <= alpha)
    {tQ tInit tCur : Fin k} {A : MaxPlusAutomaton sigmaSize qSize} {st : MState k alpha}
    (hQI : Not (tQ = tInit)) (hQC : Not (tQ = tCur)) (hIC : Not (tInit = tCur))
    (hsp : st.InSpace S) (hhQ : st.heads tQ = 0) (hhI : st.heads tInit = 0) (hhC : st.heads tCur = 0)
    (hq : qSize < S) (huQ : IsUnaryLen (st.tapes tQ) qSize)
    (hInit : forall p : Fin qSize, st.tapes tInit p.val = omegaBarSym hA (NMax.bar (A.init p))) :
    let h3 : 3 <= alpha := by omega
    EvalMProg S (initReachProg hA tQ tInit tCur) st
      (st.setTape tCur (fun j => if hj : j < qSize then boolSym h3 (reachInit A (Fin.mk j hj))
                                 else st.tapes tCur j)) := by
  have h3 : 3 <= alpha := by omega
  let inv (i : Nat) : MState k alpha :=
    (((st.setHead tQ i).setHead tInit i).setHead tCur i).setTape tCur
      (fun j => if j < i then
          if hjq : j < qSize then boolSym h3 (reachInit A (Fin.mk j hjq)) else st.tapes tCur j
        else st.tapes tCur j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]
    have hf : (fun j : Nat => if j < 0 then
        if hjq : j < qSize then boolSym h3 (reachInit A (Fin.mk j hjq)) else st.tapes tCur j
      else st.tapes tCur j) = st.tapes tCur := funext (fun j => ite_eq_right (Nat.not_lt_zero j))
    have h1 : st.setHead tQ 0 = st := by rw [<- hhQ, st.setHead_same tQ]
    have h2 : st.setHead tInit 0 = st := by rw [<- hhI, st.setHead_same tInit]
    rw [hf, h1, h2, <- hhC, st.setHead_same tCur, st.setTape_same tCur]
  have hfor : EvalMProg S (forUnary tQ
      (.seq (.cond tInit (fun a => decide (a = omegaBarSym hA .negInf))
              (.write tCur (boolSym h3 false))
              (.write tCur (boolSym h3 true)))
            (.seq (.move tInit .right) (.move tCur .right)))) (inv 0) ((inv qSize).setHead tQ 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhQ)
      hq (by rw [hinv0]; exact huQ) ?_
    intro i hi hspi hhdi htpi
    have hrI : (inv i).read tInit = omegaBarSym hA (NMax.bar (A.init (Fin.mk i hi))) := by
      dsimp only [MState.read, inv, MState.setTape, MState.setHead]
      rw [ite_eq_right hIC, ite_eq_right hIC, ite_eq_left rfl]; exact hInit (Fin.mk i hi)
    have hwr : EvalMProg S (.cond tInit (fun a => decide (a = omegaBarSym hA .negInf))
        (.write tCur (boolSym h3 false)) (.write tCur (boolSym h3 true)))
        (inv i) ((inv i).write tCur (boolSym h3 (reachInit A (Fin.mk i hi)))) := by
      dsimp only [reachInit]
      by_cases hn : A.init (Fin.mk i hi) = NMax.negInf
      . rw [decide_eq_false (fun h => h hn)]
        exact EvalMProg.condTrue hspi
          (by rw [hrI]; exact decide_eq_true ((omegaBarSym_negInf_iff hA _).mpr hn)) (EvalMProg.write hspi)
      . rw [decide_eq_true hn]
        exact EvalMProg.condFalse hspi
          (by rw [hrI]; exact decide_eq_false (fun heq => hn ((omegaBarSym_negInf_iff hA _).mp heq)))
          (EvalMProg.write hspi)
    have hm1 := EvalMProg.move (t := tInit) (mv := .right) (evalMProg_inSpace hwr).2 (by
      dsimp only [MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right hIC, ite_eq_left rfl]; omega)
    have hm2 := EvalMProg.move (t := tCur) (mv := .right) (evalMProg_inSpace hm1).2 (by
      dsimp only [MState.move, MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => hIC h.symm), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hwr (EvalMProg.seq hm1 hm2)) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hQC, ite_eq_right hQI]; exact hhdi
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hQC]; exact htpi
    . dsimp only [inv, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases hq' : t' = tQ
        . subst hq'; simp only [ite_true, ite_eq_right hQI, ite_eq_right hQC]
        . by_cases hi' : t' = tInit
          . subst hi'; simp only [ite_true, ite_eq_right hq', ite_eq_right hIC]
          . by_cases hc' : t' = tCur
            . subst hc'; simp only [ite_true, ite_eq_right hq', ite_eq_right hi']
            . simp only [ite_eq_right hq', ite_eq_right hi', ite_eq_right hc']
      . funext t'; by_cases hc' : t' = tCur
        . subst hc'; simp only [ite_true]; funext j; by_cases hji : j = i
          . subst hji; rw [writeTape_self, ite_eq_left (Nat.lt_succ_self j), dite_left hi]
          . rw [writeTape_ne _ _ hji]; by_cases hlt : j < i
            . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hc']
  rw [hinv0] at hfor
  have hr1 := rewind_eval (t := tInit) (evalMProg_inSpace hfor).2
  have hr2 := rewind_eval (t := tCur) (evalMProg_inSpace hr1).2
  have hend : (((inv qSize).setHead tQ 0).setHead tInit 0).setHead tCur 0 =
      st.setTape tCur (fun j => if hj : j < qSize then boolSym h3 (reachInit A (Fin.mk j hj))
                                else st.tapes tCur j) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hc' : t' = tCur
      . subst hc'; rw [ite_eq_left rfl, hhC]
      . by_cases hi' : t' = tInit
        . subst hi'; rw [ite_eq_right hc', ite_eq_left rfl, hhI]
        . by_cases hq' : t' = tQ
          . subst hq'; rw [ite_eq_right hc', ite_eq_right hi', ite_eq_left rfl, hhQ]
          . simp only [ite_eq_right hc', ite_eq_right hi', ite_eq_right hq']
    . funext t'; by_cases hc' : t' = tCur
      . subst hc'; simp only [ite_true]; funext j; by_cases hj : j < qSize
        . rw [ite_eq_left hj, dite_left hj]
        . rw [ite_eq_right hj, dite_right hj]
      . simp only [ite_eq_right hc']
  rw [hend] at hr2; exact EvalMProg.seq hfor (EvalMProg.seq hr1 hr2)

/-- Deterministic `MProg` advancing `tTrans` right by `a * (q * q)` guided by unary `tLet`,
    `tQ`, and duplicate `tQ2`, rewinding `tLet`, `tQ`, and `tQ2` to `0`. -/
def seekMatOffset {k alpha : Nat} (tLet tQ tQ2 tTrans : Fin k) : MProg k alpha :=
  forUnary tLet (forUnary tQ (seek1D tQ2 tTrans))

/-- `seekMatOffset` is deterministic. -/
theorem seekMatOffset_isDet {k alpha : Nat} (tLet tQ tQ2 tTrans : Fin k) :
    (seekMatOffset (alpha := alpha) tLet tQ tQ2 tTrans).isDet = true :=
  forUnary_isDet (forUnary_isDet (seek1D_isDet tQ2 tTrans))

/-- Exact big-step specification of `seekMatOffset`. -/
theorem seekMatOffset_eval {k alpha S a q : Nat} {tLet tQ tQ2 tTrans : Fin k} {st : MState k alpha}
    (hLQ : Not (tLet = tQ)) (hLQ2 : Not (tLet = tQ2)) (hLT : Not (tLet = tTrans))
    (hQQ2 : Not (tQ = tQ2)) (hQT : Not (tQ = tTrans)) (hQ2T : Not (tQ2 = tTrans))
    (hsp : st.InSpace S) (hhL : st.heads tLet = 0) (hhQ : st.heads tQ = 0) (hhQ2 : st.heads tQ2 = 0)
    (ha : a < S) (hq : q < S)
    (huL : IsUnaryLen (st.tapes tLet) a) (huQ : IsUnaryLen (st.tapes tQ) q) (huQ2 : IsUnaryLen (st.tapes tQ2) q)
    (hBnd : st.heads tTrans + a * (q * q) < S) :
    EvalMProg S (seekMatOffset tLet tQ tQ2 tTrans) st
      (st.setHead tTrans (st.heads tTrans + a * (q * q))) := by
  let invA (idx : Nat) : MState k alpha :=
    (st.setHead tLet idx).setHead tTrans (st.heads tTrans + idx * (q * q))
  have hinvA0 : invA 0 = st := by
    dsimp only [invA]; rw [Nat.zero_mul, Nat.add_zero, <- hhL, st.setHead_same tLet, st.setHead_same tTrans]
  have hforA : EvalMProg S (seekMatOffset tLet tQ tQ2 tTrans) (invA 0) ((invA a).setHead tLet 0) := by
    refine forUnary_eval (inv := invA) (by rw [hinvA0]; exact hsp) (by rw [hinvA0]; exact hhL)
      ha (by rw [hinvA0]; exact huL) ?_
    intro idx hidx hspA hhda htpa
    let invP (p : Nat) : MState k alpha :=
      ((st.setHead tLet idx).setHead tQ p).setHead tTrans (st.heads tTrans + idx * (q * q) + p * q)
    have hinvP0 : invP 0 = invA idx := by
      dsimp only [invP, invA]; rw [Nat.zero_mul, Nat.add_zero]
      have h1 : (st.setHead tLet idx).setHead tQ 0 = st.setHead tLet idx := by
        have : (st.setHead tLet idx).heads tQ = 0 := by
          dsimp only [MState.setHead]; rw [ite_eq_right (fun h => hLQ h.symm)]; exact hhQ
        rw [<- this, MState.setHead_same]
      rw [h1]
    have hforP : EvalMProg S (forUnary tQ (seek1D tQ2 tTrans)) (invP 0) ((invP q).setHead tQ 0) := by
      refine forUnary_eval (inv := invP) (by rw [hinvP0]; exact hspA)
        (by rw [hinvP0]; dsimp only [invA, MState.setHead]
            rw [ite_eq_right hQT, ite_eq_right (fun h => hLQ h.symm)]; exact hhQ)
        hq (by rw [hinvP0]; exact huQ) ?_
      intro p hp hspP hhdp htpp
      have hBndP : st.heads tTrans + idx * (q * q) + p * q + q < S := by
        have h1 : p * q + q = (p + 1) * q := by rw [Nat.succ_mul]
        have h2 : (p + 1) * q <= q * q := Nat.mul_le_mul_right q hp
        have h3 : idx * (q * q) + q * q = (idx + 1) * (q * q) := by rw [Nat.succ_mul]
        have h4 : (idx + 1) * (q * q) <= a * (q * q) := Nat.mul_le_mul_right _ hidx
        omega
      have hsk := seek1D_eval (tIdx := tQ2) (tDst := tTrans) hQ2T hspP
        (by dsimp only [invP, MState.setHead]
            rw [ite_eq_right hQ2T, ite_eq_right (fun h => hQQ2 h.symm),
                ite_eq_right (fun h => hLQ2 h.symm)]; exact hhQ2)
        hq huQ2 (by dsimp only [invP, MState.setHead]; rw [ite_eq_left rfl]; exact hBndP)
      refine Exists.intro _ (And.intro hsk (And.intro ?_ (And.intro rfl ?_)))
      . dsimp only [MState.setHead, invP]; rw [ite_eq_right hQT, ite_eq_right hQT, ite_eq_left rfl]
      . dsimp only [invP, MState.move, MState.setHead, applyMove]; rw [ite_eq_left rfl]; congr 1; funext t'
        by_cases hq' : t' = tQ
        . subst hq'; simp only [ite_true, ite_eq_right hQT]
        . by_cases ht' : t' = tTrans
          . subst ht'; simp only [ite_true, ite_eq_right hq']; rw [Nat.succ_mul]; omega
          . by_cases hl' : t' = tLet
            . subst hl'; simp only [ite_true, ite_eq_right hq', ite_eq_right ht']
            . simp only [ite_eq_right hq', ite_eq_right ht', ite_eq_right hl']
    rw [hinvP0] at hforP
    refine Exists.intro _ (And.intro hforP (And.intro ?_ (And.intro rfl ?_)))
    . dsimp only [invP, MState.setHead]; rw [ite_eq_right hLQ, ite_eq_right hLT, ite_eq_right hLQ, ite_eq_left rfl]
    . dsimp only [invP, invA, MState.move, MState.setHead, applyMove]; congr 1; funext t'
      by_cases hl' : t' = tLet
      . subst hl'; simp only [ite_true, ite_eq_right hLQ, ite_eq_right hLT]
      . by_cases ht' : t' = tTrans
        . subst ht'; simp only [ite_true, ite_eq_right hl', ite_eq_right (ne_symm hQT)]
          rw [Nat.succ_mul]; omega
        . by_cases hq' : t' = tQ
          . subst hq'; simp only [ite_true, ite_eq_right hl', ite_eq_right ht']; exact hhQ.symm
          . simp only [ite_eq_right hl', ite_eq_right ht', ite_eq_right hq']
  rw [hinvA0] at hforA
  have hend : (invA a).setHead tLet 0 = st.setHead tTrans (st.heads tTrans + a * (q * q)) := by
    dsimp only [invA, MState.setHead]; congr 1; funext t'
    by_cases hl' : t' = tLet
    . subst hl'; rw [ite_eq_left rfl, ite_eq_right hLT, hhL]
    . rw [ite_eq_right hl']; by_cases ht' : t' = tTrans
      . subst ht'; simp only [ite_true]
      . simp only [ite_eq_right ht', ite_eq_right hl']
  rw [hend] at hforA; exact hforA

private def reachPartial {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (a : Fin sigmaSize) (V : Fin qSize -> Bool) (i : Nat) (hi : i <= qSize) (j : Fin qSize) : Bool :=
  finFoldAux false (fun r acc => (V r && decide (Not (A.trans a r j = NMax.negInf))) || acc) i hi

/-- Deterministic `MProg` performing one forward subset-reachability step under the unary letter
    stored on `tLet`, updating `tCur` in place using scratch tape `tNxt` and duplicate size `tQ2`. -/
def stepReachProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ tQ2 tTrans tLet tCur tNxt : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (writeBaseZero h3 tQ tNxt)
    (.seq (seekMatOffset tLet tQ tQ2 tTrans)
      (.seq (forUnary tQ
              (.seq (.cond tCur (fun c => decide (c = boolSym h3 true))
                      (.seq (forUnary tQ2
                              (.seq (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
                                      .skip
                                      (.write tNxt (boolSym h3 true)))
                                    (.seq (.move tTrans .right) (.move tNxt .right))))
                            (rewind tNxt))
                      (seek1D tQ2 tTrans))
                    (.move tCur .right)))
        (.seq (.seq (rewind tCur) (rewind tTrans))
              (copyBounded tQ tNxt tCur))))

/-- `stepReachProg` is deterministic. -/
theorem stepReachProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ tQ2 tTrans tLet tCur tNxt : Fin k) :
    (stepReachProg hA tQ tQ2 tTrans tLet tCur tNxt).isDet = true := by
  dsimp only [stepReachProg, MProg.isDet]
  have hinner : (forUnary tQ2
      (.seq (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
              .skip (.write tNxt (boolSym (by omega) true)))
            (.seq (.move tTrans .right) (.move tNxt .right)))).isDet = true :=
    forUnary_isDet (by dsimp only [MProg.isDet]; rw [MProg.cond_isDet rfl rfl]; rfl)
  rw [writeBaseZero_isDet, seekMatOffset_isDet,
      forUnary_isDet (by dsimp only [MProg.isDet]
                         rw [MProg.cond_isDet (by dsimp only [MProg.isDet]; rw [hinner, rewind_isDet]; rfl)
                                              (seek1D_isDet tQ2 tTrans)]; rfl),
      rewind_isDet, rewind_isDet, copyBounded_isDet]; rfl

/-- Exact big-step specification of `stepReachProg`. -/
theorem stepReachProg_eval {k alpha S sigmaSize qSize : Nat} (hA : 5 <= alpha)
    {tQ tQ2 tTrans tLet tCur tNxt : Fin k}
    {A : MaxPlusAutomaton sigmaSize qSize} {a : Fin sigmaSize} {V : Fin qSize -> Bool}
    {st : MState k alpha}
    (hQQ2 : Not (tQ = tQ2)) (hQTr : Not (tQ = tTrans)) (hQL : Not (tQ = tLet))
    (hQC : Not (tQ = tCur)) (hQN : Not (tQ = tNxt))
    (hQ2Tr : Not (tQ2 = tTrans)) (hQ2L : Not (tQ2 = tLet)) (hQ2C : Not (tQ2 = tCur)) (hQ2N : Not (tQ2 = tNxt))
    (hTrL : Not (tTrans = tLet)) (hTrC : Not (tTrans = tCur)) (hTrN : Not (tTrans = tNxt))
    (hLC : Not (tLet = tCur)) (hLN : Not (tLet = tNxt)) (hCN : Not (tCur = tNxt))
    (hsp : st.InSpace S)
    (hhQ : st.heads tQ = 0) (hhQ2 : st.heads tQ2 = 0) (hhTr : st.heads tTrans = 0)
    (hhL : st.heads tLet = 0) (hhC : st.heads tCur = 0) (hhN : st.heads tNxt = 0)
    (haS : a.val < S) (hqS : qSize < S) (hBnd : (a.val + 1) * (qSize * qSize) < S)
    (huQ : IsUnaryLen (st.tapes tQ) qSize) (huQ2 : IsUnaryLen (st.tapes tQ2) qSize)
    (huL : IsUnaryLen (st.tapes tLet) a.val)
    (hTr : forall (c : Fin sigmaSize) (p q : Fin qSize),
      st.tapes tTrans ((c.val * qSize + p.val) * qSize + q.val) = omegaBarSym hA (NMax.bar (A.trans c p q)))
    (hCur : IsBoolVecTape (by omega) (st.tapes tCur) V) :
    let h3 : 3 <= alpha := by omega
    exists fNxt : Nat -> Fin alpha,
      EvalMProg S (stepReachProg hA tQ tQ2 tTrans tLet tCur tNxt) st
        ((st.setTape tNxt fNxt).setTape tCur
          (fun j => if hj : j < qSize then boolSym h3 (reachStep A a V (Fin.mk j hj))
                    else st.tapes tCur j)) := by
  have h3 : 3 <= alpha := by omega
  have hClear := writeBaseZero_eval (w := qSize) (tLen := tQ) (tDst := tNxt) h3 hQN hsp hhQ hhN hqS huQ
  let fTail : Nat -> Fin alpha := fun j => if j = qSize then Fin.mk 0 (by omega) else st.tapes tNxt j
  let s1 := st.setTape tNxt (fun j => if j < qSize then Fin.mk 1 (by omega) else fTail j)
  have hSeek := seekMatOffset_eval (a := a.val) (q := qSize) (tLet := tLet) (tQ := tQ) (tQ2 := tQ2) (tTrans := tTrans)
    (fun h => hQL h.symm) (fun h => hQ2L h.symm) (fun h => hTrL h.symm) hQQ2 hQTr hQ2Tr
    (evalMProg_inSpace hClear).2 hhL hhQ hhQ2 haS hqS
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right hLN]; exact huL)
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right hQN]; exact huQ)
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right hQ2N]; exact huQ2)
    (by dsimp only [s1, MState.setTape]; rw [hhTr, Nat.zero_add]
        have hle : a.val * (qSize * qSize) <= (a.val + 1) * (qSize * qSize) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega)
  let s2 := s1.setHead tTrans (a.val * (qSize * qSize))
  have hs2Eq : s1.setHead tTrans (s1.heads tTrans + a.val * (qSize * qSize)) = s2 := by
    dsimp only [s2, s1, MState.setTape]; rw [hhTr, Nat.zero_add]
  rw [hs2Eq] at hSeek
  let fRow (i : Nat) (hi : i <= qSize) : Nat -> Fin alpha := fun j =>
    if hj : j < qSize then boolSym h3 (reachPartial A a V i hi (Fin.mk j hj)) else fTail j
  let invI (i : Nat) : MState k alpha :=
    if hi : i <= qSize then
      (((st.setHead tQ i).setHead tCur i).setHead tTrans (a.val * (qSize * qSize) + i * qSize)).setTape tNxt (fRow i hi)
    else st
  have hinvI0 : invI 0 = s2 := by
    dsimp only [invI]; rw [dite_left (Nat.zero_le qSize), Nat.zero_mul, Nat.add_zero]
    dsimp only [s2, s1, fRow, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases htr : t' = tTrans
    . subst htr; simp only [ite_true]
    . by_cases hc : t' = tCur
      . subst hc; rw [ite_eq_right htr, ite_eq_left rfl, ite_eq_right htr, hhC]
      . by_cases hq' : t' = tQ
        . subst hq'; rw [ite_eq_right htr, ite_eq_right hc, ite_eq_left rfl, ite_eq_right htr, hhQ]
        . simp only [ite_eq_right htr, ite_eq_right hc, ite_eq_right hq']
  have hforI : EvalMProg S (forUnary tQ
      (.seq (.cond tCur (fun c => decide (c = boolSym h3 true))
              (.seq (forUnary tQ2
                      (.seq (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
                              .skip (.write tNxt (boolSym h3 true)))
                            (.seq (.move tTrans .right) (.move tNxt .right))))
                    (rewind tNxt))
              (seek1D tQ2 tTrans))
            (.move tCur .right))) (invI 0) ((invI qSize).setHead tQ 0) := by
    refine forUnary_eval (inv := invI) (by rw [hinvI0]; exact (evalMProg_inSpace hSeek).2)
      (by rw [hinvI0]; dsimp only [s2, s1, MState.setHead, MState.setTape]; rw [ite_eq_right hQTr]; exact hhQ)
      hqS (by rw [hinvI0]; dsimp only [s2, s1, MState.setHead, MState.setTape]; rw [ite_eq_right hQN]; exact huQ) ?_
    intro i hi hspi hhdi htpi
    have hile : i <= qSize := Nat.le_of_lt hi
    have hi1le : i + 1 <= qSize := hi
    have hinvIeq : invI i =
        (((st.setHead tQ i).setHead tCur i).setHead tTrans (a.val * (qSize * qSize) + i * qSize)).setTape tNxt
          (fRow i hile) := by dsimp only [invI]; exact dite_left hile
    have hrCur : (invI i).read tCur = boolSym h3 (V (Fin.mk i hi)) := by
      rw [hinvIeq]; dsimp only [MState.read, MState.setTape, MState.setHead]
      rw [ite_eq_right hCN, ite_eq_right (fun h => hTrC h.symm), ite_eq_left rfl]; exact hCur (Fin.mk i hi)
    have hBndRow : a.val * (qSize * qSize) + i * qSize + qSize < S := by
      have h1 : i * qSize + qSize = (i + 1) * qSize := by rw [Nat.succ_mul]
      have h2 : (i + 1) * qSize <= qSize * qSize := Nat.mul_le_mul_right qSize hi
      have h3' : a.val * (qSize * qSize) + qSize * qSize = (a.val + 1) * (qSize * qSize) := by rw [Nat.succ_mul]
      omega
    let sRow : MState k alpha :=
      (((st.setHead tQ i).setHead tCur i).setHead tTrans (a.val * (qSize * qSize) + (i + 1) * qSize)).setTape tNxt
        (fRow (i + 1) hi1le)
    have hBranch : EvalMProg S (.cond tCur (fun c => decide (c = boolSym h3 true))
        (.seq (forUnary tQ2
                (.seq (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
                        .skip (.write tNxt (boolSym h3 true)))
                      (.seq (.move tTrans .right) (.move tNxt .right))))
              (rewind tNxt))
        (seek1D tQ2 tTrans)) (invI i) sRow := by
      cases hVi : V (Fin.mk i hi)
      . have hfEq : fRow (i + 1) hi1le = fRow i hile := by
          funext j; dsimp only [fRow]; by_cases hj : j < qSize
          . rw [dite_left hj, dite_left hj]; dsimp only [reachPartial, finFoldAux]; rw [hVi]; rfl
          . rw [dite_right hj, dite_right hj]
        have hsk := seek1D_eval (tIdx := tQ2) (tDst := tTrans) hQ2Tr hspi
          (by rw [hinvIeq]; dsimp only [MState.setTape, MState.setHead]
              rw [ite_eq_right hQ2Tr, ite_eq_right hQ2C, ite_eq_right (fun h => hQQ2 h.symm)]; exact hhQ2)
          hqS (by rw [hinvIeq]; dsimp only [MState.setTape]; rw [ite_eq_right hQ2N]; exact huQ2)
          (by rw [hinvIeq]; dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl]; exact hBndRow)
        have hsEq : (invI i).setHead tTrans ((invI i).heads tTrans + qSize) = sRow := by
          rw [hinvIeq]; dsimp only [sRow]; rw [hfEq]
          dsimp only [MState.setHead, MState.setTape]; congr 1; funext t'
          by_cases htr : t' = tTrans
          . subst htr; simp only [ite_true]; rw [Nat.succ_mul]; omega
          . simp only [ite_eq_right htr]
        rw [hsEq] at hsk
        exact EvalMProg.condFalse hspi (by rw [hrCur, hVi]; exact decide_eq_false (boolSym_false_ne_true h3)) hsk
      . let invJ (j : Nat) : MState k alpha :=
          (((((st.setHead tQ i).setHead tCur i).setHead tQ2 j).setHead tNxt j).setHead
            tTrans (a.val * (qSize * qSize) + i * qSize + j)).setTape tNxt
              (fun r => if hr : r < qSize then
                if r < j then boolSym h3 (reachPartial A a V (i + 1) hi1le (Fin.mk r hr))
                else boolSym h3 (reachPartial A a V i hile (Fin.mk r hr))
                else fTail r)
        have hinvJ0 : invJ 0 = invI i := by
          rw [hinvIeq]; dsimp only [invJ, fRow]; rw [Nat.add_zero]
          dsimp only [MState.setHead, MState.setTape]; congr 1
          funext t'; by_cases htr : t' = tTrans
          . subst htr; simp only [ite_true]
          . by_cases hn' : t' = tNxt
            . subst hn'; rw [ite_eq_right htr, ite_eq_left rfl, ite_eq_right (ne_symm hTrN),
                ite_eq_right (ne_symm hCN), ite_eq_right (ne_symm hQN), hhN]
            . by_cases hq2' : t' = tQ2
              . subst hq2'; rw [ite_eq_right htr, ite_eq_right hn', ite_eq_left rfl,
                  ite_eq_right hQ2Tr, ite_eq_right hQ2C, ite_eq_right (ne_symm hQQ2), hhQ2]
              . simp only [ite_eq_right htr, ite_eq_right hn', ite_eq_right hq2']
        have hforJ : EvalMProg S (forUnary tQ2
            (.seq (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
                    .skip (.write tNxt (boolSym h3 true)))
                  (.seq (.move tTrans .right) (.move tNxt .right)))) (invJ 0) ((invJ qSize).setHead tQ2 0) := by
          refine forUnary_eval (inv := invJ) (by rw [hinvJ0]; exact hspi)
            (by rw [hinvJ0, hinvIeq]; dsimp only [MState.setTape, MState.setHead]
                rw [ite_eq_right hQ2Tr, ite_eq_right hQ2C, ite_eq_right (fun h => hQQ2 h.symm)]; exact hhQ2)
            hqS (by rw [hinvJ0, hinvIeq]; dsimp only [MState.setTape]; rw [ite_eq_right hQ2N]; exact huQ2) ?_
          intro j hj hspJ hhdJ htpJ
          have hrTr : (invJ j).read tTrans = omegaBarSym hA (NMax.bar (A.trans a (Fin.mk i hi) (Fin.mk j hj))) := by
            dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
            rw [ite_eq_right hTrN, ite_eq_left rfl]
            have hidx : a.val * (qSize * qSize) + i * qSize + j = (a.val * qSize + i) * qSize + j := by
              rw [Nat.add_mul, Nat.mul_assoc]
            rw [hidx]; exact hTr a (Fin.mk i hi) (Fin.mk j hj)
          have hstepJ : EvalMProg S (.cond tTrans (fun v => decide (v = omegaBarSym hA .negInf))
              .skip (.write tNxt (boolSym h3 true))) (invJ j)
              ((invJ j).write tNxt (boolSym h3 (reachPartial A a V (i + 1) hi1le (Fin.mk j hj)))) := by
            by_cases hneg : A.trans a (Fin.mk i hi) (Fin.mk j hj) = NMax.negInf
            . have hrpEq : reachPartial A a V (i + 1) hi1le (Fin.mk j hj) =
                  reachPartial A a V i hile (Fin.mk j hj) := by
                dsimp only [reachPartial, finFoldAux]; rw [hVi, decide_eq_false (fun h => h hneg)]; rfl
              have hsame : (invJ j).write tNxt (boolSym h3 (reachPartial A a V (i + 1) hi1le (Fin.mk j hj))) =
                  invJ j := by
                refine write_same_of_read _ tNxt _ ?_
                rw [hrpEq]; dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
                rw [ite_eq_left rfl, ite_eq_right (ne_symm hTrN), ite_eq_left rfl,
                    dite_left hj, ite_eq_right (Nat.lt_irrefl j)]
              rw [hsame]
              exact EvalMProg.condTrue hspJ
                (by rw [hrTr]; exact decide_eq_true ((omegaBarSym_negInf_iff hA _).mpr hneg)) (EvalMProg.skip hspJ)
            . have hrpT : reachPartial A a V (i + 1) hi1le (Fin.mk j hj) = true := by
                dsimp only [reachPartial, finFoldAux]; rw [hVi, decide_eq_true hneg]; rfl
              rw [hrpT]
              exact EvalMProg.condFalse hspJ
                (by rw [hrTr]; exact decide_eq_false (fun heq => hneg ((omegaBarSym_negInf_iff hA _).mp heq)))
                (EvalMProg.write hspJ)
          have hmT := EvalMProg.move (t := tTrans) (mv := .right) (evalMProg_inSpace hstepJ).2 (by
            dsimp only [MState.write, invJ, MState.setTape, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
          have hmN := EvalMProg.move (t := tNxt) (mv := .right) (evalMProg_inSpace hmT).2 (by
            dsimp only [MState.move, MState.write, invJ, MState.setTape, MState.setHead, applyMove]
            rw [ite_eq_right (fun h => hTrN h.symm), ite_eq_right (fun h => hTrN h.symm), ite_eq_left rfl]; omega)
          refine Exists.intro _ (And.intro (EvalMProg.seq hstepJ (EvalMProg.seq hmT hmN))
            (And.intro ?_ (And.intro ?_ ?_)))
          . dsimp only [MState.move, MState.write]; rw [ite_eq_right hQ2N, ite_eq_right hQ2Tr]; exact hhdJ
          . dsimp only [MState.move, MState.write]; rw [ite_eq_right hQ2N]; exact htpJ
          . dsimp only [invJ, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
            . funext t'; by_cases hq2' : t' = tQ2
              . subst hq2'; simp only [ite_true, ite_eq_right hQ2Tr, ite_eq_right hQ2N]
              . by_cases htr' : t' = tTrans
                . subst htr'; simp only [ite_true, ite_eq_right hq2', ite_eq_right hTrN]; omega
                . by_cases hn' : t' = tNxt
                  . subst hn'; simp only [ite_true, ite_eq_right hq2', ite_eq_right htr']
                  . by_cases hc' : t' = tCur
                    . subst hc'; simp only [ite_true, ite_eq_right hq2', ite_eq_right htr', ite_eq_right hn']
                    . by_cases hq' : t' = tQ
                      . subst hq'; simp only [ite_true, ite_eq_right hq2', ite_eq_right htr',
                          ite_eq_right hn', ite_eq_right hc']
                      . simp only [ite_eq_right hq2', ite_eq_right htr', ite_eq_right hn',
                          ite_eq_right hc', ite_eq_right hq']
            . funext t'; by_cases hn' : t' = tNxt
              . subst hn'; simp only [ite_true, ite_eq_right (ne_symm hTrN)]
                funext r; by_cases hrj : r = j
                . subst hrj; rw [writeTape_self, dite_left hj, ite_eq_left (Nat.lt_succ_self r)]
                . rw [writeTape_ne _ _ hrj]; by_cases hr : r < qSize
                  . rw [dite_left hr, dite_left hr]
                    by_cases hlt : r < j
                    . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
                    . rw [ite_eq_right hlt, ite_eq_right (by omega)]
                  . rw [dite_right hr, dite_right hr]
              . simp only [ite_eq_right hn']
        rw [hinvJ0] at hforJ
        have hrewN := rewind_eval (t := tNxt) (evalMProg_inSpace hforJ).2
        have hsRowEq : ((invJ qSize).setHead tQ2 0).setHead tNxt 0 = sRow := by
          dsimp only [invJ, sRow, fRow, MState.setHead, MState.setTape]; congr 1
          . funext t'; by_cases hn' : t' = tNxt
            . subst hn'; rw [ite_eq_left rfl, ite_eq_right (ne_symm hTrN),
                ite_eq_right (ne_symm hCN), ite_eq_right (ne_symm hQN), hhN]
            . by_cases hq2' : t' = tQ2
              . subst hq2'; rw [ite_eq_right hn', ite_eq_left rfl, ite_eq_right hQ2Tr,
                  ite_eq_right hQ2C, ite_eq_right (ne_symm hQQ2), hhQ2]
              . by_cases htr' : t' = tTrans
                . subst htr'; simp only [ite_true, ite_eq_right hn', ite_eq_right hq2']; rw [Nat.succ_mul]; omega
                . simp only [ite_eq_right hn', ite_eq_right hq2', ite_eq_right htr']
          . funext t'; by_cases hn' : t' = tNxt
            . subst hn'; simp only [ite_true]; funext r; by_cases hr : r < qSize
              . rw [dite_left hr, dite_left hr, ite_eq_left hr]
              . rw [dite_right hr, dite_right hr]
            . simp only [ite_eq_right hn']
        rw [hsRowEq] at hrewN
        exact EvalMProg.condTrue hspi (by rw [hrCur, hVi]; exact decide_eq_true rfl) (EvalMProg.seq hforJ hrewN)
    have hmC := EvalMProg.move (t := tCur) (mv := .right) (evalMProg_inSpace hBranch).2 (by
      dsimp only [sRow, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right (ne_symm hTrC), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hBranch hmC) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, sRow, MState.setTape, MState.setHead]
      rw [ite_eq_right hQC, ite_eq_right hQTr, ite_eq_right hQC, ite_eq_left rfl]
    . dsimp only [MState.move, sRow, MState.setTape]; rw [hinvI0]
      dsimp only [s2, s1, MState.setHead, MState.setTape]; rw [ite_eq_right hQN, ite_eq_right hQN]
    . dsimp only [invI]; rw [dite_left hi1le]
      dsimp only [sRow, MState.move, MState.setHead, MState.setTape, applyMove]; congr 1; funext t'
      by_cases hq' : t' = tQ
      . subst hq'; simp only [ite_true, ite_eq_right hQC, ite_eq_right hQTr]
      . by_cases hc' : t' = tCur
        . subst hc'; simp only [ite_true, ite_eq_right hq', ite_eq_right (ne_symm hTrC)]
        . by_cases htr' : t' = tTrans
          . subst htr'; simp only [ite_true, ite_eq_right hq', ite_eq_right hc']
          . simp only [ite_eq_right hq', ite_eq_right hc', ite_eq_right htr']
  rw [hinvI0] at hforI
  have hrewC := rewind_eval (t := tCur) (evalMProg_inSpace hforI).2
  have hrewT := rewind_eval (t := tTrans) (evalMProg_inSpace hrewC).2
  let fStep : Nat -> Fin alpha := fun j =>
    if hj : j < qSize then boolSym h3 (reachStep A a V (Fin.mk j hj)) else fTail j
  have hsAfterRew : (((invI qSize).setHead tQ 0).setHead tCur 0).setHead tTrans 0 = st.setTape tNxt fStep := by
    dsimp only [invI]; rw [dite_left (Nat.le_refl qSize)]
    dsimp only [fRow, fStep, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases htr' : t' = tTrans
    . subst htr'; rw [ite_eq_left rfl, hhTr]
    . by_cases hc' : t' = tCur
      . subst hc'; rw [ite_eq_right htr', ite_eq_left rfl, hhC]
      . by_cases hq' : t' = tQ
        . subst hq'; rw [ite_eq_right htr', ite_eq_right hc', ite_eq_left rfl, hhQ]
        . simp only [ite_eq_right htr', ite_eq_right hc', ite_eq_right hq']
  rw [hsAfterRew] at hrewT
  have hcp := copyBounded_eval (n := qSize) (tLim := tQ) (src := tNxt) (dst := tCur)
    hQN hQC (ne_symm hCN) (evalMProg_inSpace hrewT).2 hhQ hhN hhC hqS
    (by dsimp only [MState.setTape]; rw [ite_eq_right hQN]; exact huQ)
  have hEndEq : (st.setTape tNxt fStep).setTape tCur
      (fun i => if i < qSize then (st.setTape tNxt fStep).tapes tNxt i else (st.setTape tNxt fStep).tapes tCur i) =
      (st.setTape tNxt fStep).setTape tCur
        (fun j => if hj : j < qSize then boolSym h3 (reachStep A a V (Fin.mk j hj)) else st.tapes tCur j) := by
    congr 1; funext j; by_cases hj : j < qSize
    . rw [ite_eq_left hj, dite_left hj, MState.setTape_tapes_self]; dsimp only [fStep]; exact dite_left hj
    . rw [ite_eq_right hj, dite_right hj, MState.setTape_tapes_ne _ _ hCN]
  rw [hEndEq] at hcp
  exact Exists.intro fStep (EvalMProg.seq hClear (EvalMProg.seq hSeek (EvalMProg.seq hforI
    (EvalMProg.seq (EvalMProg.seq hrewC hrewT) hcp))))

private def noFinalAux {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (V : Fin qSize -> Bool) (k : Nat) (hk : k <= qSize) : Bool :=
  finFoldAux true (fun j acc => (if V j then decide (A.final j = NMax.negInf) else true) && acc) k hk

private theorem noFinalAux_eq_true_iff {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (V : Fin qSize -> Bool) :
    forall (k : Nat) (hk : k <= qSize),
      noFinalAux A V k hk = true <-> forall j : Fin qSize, j.val < k -> V j = true -> A.final j = NMax.negInf := by
  intro k; induction k with
  | zero =>
    intro hk; dsimp only [noFinalAux, finFoldAux]
    exact Iff.intro (fun _ _ hj => by omega) (fun _ => rfl)
  | succ k ih =>
    intro hk; dsimp only [noFinalAux, finFoldAux]; dsimp only [noFinalAux] at ih
    rw [Bool.and_eq_true, ih (Nat.le_of_succ_le hk)]
    constructor
    . intro h j hj hVj
      by_cases hjk : j.val = k
      . have heq : j = Fin.mk k hk := Fin.ext hjk
        rw [<- heq, hVj, ite_eq_left rfl, decide_eq_true_iff] at h; exact h.1
      . exact h.2 j (by omega) hVj
    . intro h; refine And.intro ?_ (fun j hj hVj => h j (Nat.lt_succ_of_lt hj) hVj)
      cases hVk : V (Fin.mk k hk)
      . rfl
      . rw [ite_eq_left rfl, decide_eq_true_iff]; exact h (Fin.mk k hk) (Nat.lt_succ_self k) hVk

/-- Deterministic `MProg` checking whether every state `j < q` marked `true` on `tCur` has
    `tFinal[j] = omegaBarSym hA .negInf`, writing the boolean result to `tRes` and rewinding
    `tCur` and `tFinal` to `0`. -/
def checkNoFinalProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ tCur tFinal tRes : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write tRes (boolSym h3 true))
    (.seq (forUnary tQ
            (.seq (.cond tCur (fun c => decide (c = boolSym h3 true))
                    (.cond tFinal (fun v => decide (v = omegaBarSym hA .negInf))
                      .skip
                      (.write tRes (boolSym h3 false)))
                    .skip)
                  (.seq (.move tCur .right) (.move tFinal .right))))
          (.seq (rewind tCur) (rewind tFinal)))

/-- `checkNoFinalProg` is deterministic. -/
theorem checkNoFinalProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ tCur tFinal tRes : Fin k) : (checkNoFinalProg hA tQ tCur tFinal tRes).isDet = true := by
  dsimp only [checkNoFinalProg, MProg.isDet]
  have hB : (MProg.seq (.cond tCur (fun c => decide (c = boolSym (by omega) true))
      (.cond tFinal (fun v => decide (v = omegaBarSym hA .negInf))
        .skip (.write tRes (boolSym (by omega) false)))
      .skip) (.seq (.move tCur .right) (.move tFinal .right))).isDet = true := by
    dsimp only [MProg.isDet]; rw [MProg.cond_isDet (MProg.cond_isDet rfl rfl) rfl]; rfl
  rw [forUnary_isDet hB, rewind_isDet, rewind_isDet]; rfl

/-- Exact big-step specification of `checkNoFinalProg`. -/
theorem checkNoFinalProg_eval {k alpha S sigmaSize qSize : Nat} (hA : 5 <= alpha)
    {tQ tCur tFinal tRes : Fin k} {A : MaxPlusAutomaton sigmaSize qSize} {V : Fin qSize -> Bool}
    {st : MState k alpha}
    (hQC : Not (tQ = tCur)) (hQF : Not (tQ = tFinal)) (hQR : Not (tQ = tRes))
    (hCF : Not (tCur = tFinal)) (hCR : Not (tCur = tRes)) (hFR : Not (tFinal = tRes))
    (hsp : st.InSpace S) (hhQ : st.heads tQ = 0) (hhC : st.heads tCur = 0) (hhF : st.heads tFinal = 0)
    (hq : qSize < S) (huQ : IsUnaryLen (st.tapes tQ) qSize)
    (hCur : IsBoolVecTape (by omega) (st.tapes tCur) V)
    (hFin : forall j : Fin qSize, st.tapes tFinal j.val = omegaBarSym hA (NMax.bar (A.final j))) :
    let h3 : 3 <= alpha := by omega
    exists b : Bool,
      EvalMProg S (checkNoFinalProg hA tQ tCur tFinal tRes) st (st.write tRes (boolSym h3 b)) /\
      (b = true <-> forall j : Fin qSize, V j = true -> A.final j = NMax.negInf) := by
  have h3 : 3 <= alpha := by omega
  let bAt (i : Nat) : Bool := if hi : i <= qSize then noFinalAux A V i hi else false
  let inv (i : Nat) : MState k alpha :=
    (((st.write tRes (boolSym h3 (bAt i))).setHead tQ i).setHead tCur i).setHead tFinal i
  have hInit : EvalMProg S (.write tRes (boolSym h3 true)) st (inv 0) := by
    have heq : inv 0 = st.write tRes (boolSym h3 true) := by
      dsimp only [inv, bAt]; rw [dite_left (Nat.zero_le qSize)]
      dsimp only [noFinalAux, finFoldAux]
      have h1 : (st.write tRes (boolSym h3 true)).setHead tQ 0 = st.write tRes (boolSym h3 true) := by
        have : (st.write tRes (boolSym h3 true)).heads tQ = 0 := hhQ; rw [<- this, MState.setHead_same]
      have h2 : (st.write tRes (boolSym h3 true)).setHead tCur 0 = st.write tRes (boolSym h3 true) := by
        have : (st.write tRes (boolSym h3 true)).heads tCur = 0 := hhC; rw [<- this, MState.setHead_same]
      have h3' : (st.write tRes (boolSym h3 true)).setHead tFinal 0 = st.write tRes (boolSym h3 true) := by
        have : (st.write tRes (boolSym h3 true)).heads tFinal = 0 := hhF; rw [<- this, MState.setHead_same]
      rw [h1, h2, h3']
    rw [heq]; exact EvalMProg.write hsp
  have hfor : EvalMProg S (forUnary tQ
      (.seq (.cond tCur (fun c => decide (c = boolSym h3 true))
              (.cond tFinal (fun v => decide (v = omegaBarSym hA .negInf))
                .skip (.write tRes (boolSym h3 false)))
              .skip)
            (.seq (.move tCur .right) (.move tFinal .right)))) (inv 0) ((inv qSize).setHead tQ 0) := by
    refine forUnary_eval (inv := inv) (evalMProg_inSpace hInit).2
      (by dsimp only [inv, MState.setHead]; rw [ite_eq_right hQF, ite_eq_right hQC, ite_eq_left rfl])
      hq (by dsimp only [inv, MState.setHead, MState.write]; rw [ite_eq_right hQR]; exact huQ) ?_
    intro i hi hspi hhdi htpi
    have hile : i <= qSize := Nat.le_of_lt hi
    have hi1le : i + 1 <= qSize := hi
    have hrC : (inv i).read tCur = boolSym h3 (V (Fin.mk i hi)) := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_right hCF, ite_eq_left rfl, ite_eq_right hCR]; exact hCur (Fin.mk i hi)
    have hrF : (inv i).read tFinal = omegaBarSym hA (NMax.bar (A.final (Fin.mk i hi))) := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_left rfl, ite_eq_right hFR]; exact hFin (Fin.mk i hi)
    let sMid := (((st.write tRes (boolSym h3 (bAt (i + 1)))).setHead tQ i).setHead tCur i).setHead tFinal i
    have hcond : EvalMProg S (.cond tCur (fun c => decide (c = boolSym h3 true))
        (.cond tFinal (fun v => decide (v = omegaBarSym hA .negInf)) .skip (.write tRes (boolSym h3 false)))
        .skip) (inv i) sMid := by
      cases hVi : V (Fin.mk i hi)
      . have hbEq : bAt (i + 1) = bAt i := by
          dsimp only [bAt]; rw [dite_left hi1le, dite_left hile]; dsimp only [noFinalAux, finFoldAux]; rw [hVi]; rfl
        have heq : sMid = inv i := by dsimp only [sMid, inv]; rw [hbEq]
        rw [heq]; exact EvalMProg.condFalse hspi
          (by rw [hrC, hVi]; exact decide_eq_false (boolSym_false_ne_true h3)) (EvalMProg.skip hspi)
      . refine EvalMProg.condTrue hspi (by rw [hrC, hVi]; exact decide_eq_true rfl) ?_
        by_cases hneg : A.final (Fin.mk i hi) = NMax.negInf
        . have hbEq : bAt (i + 1) = bAt i := by
            dsimp only [bAt]; rw [dite_left hi1le, dite_left hile]
            dsimp only [noFinalAux, finFoldAux]; rw [hVi, ite_eq_left rfl, decide_eq_true hneg]; rfl
          have heq : sMid = inv i := by dsimp only [sMid, inv]; rw [hbEq]
          rw [heq]; exact EvalMProg.condTrue hspi
            (by rw [hrF]; exact decide_eq_true ((omegaBarSym_negInf_iff hA _).mpr hneg)) (EvalMProg.skip hspi)
        . have hbF : bAt (i + 1) = false := by
            dsimp only [bAt]; rw [dite_left hi1le]
            dsimp only [noFinalAux, finFoldAux]; rw [hVi, ite_eq_left rfl, decide_eq_false hneg]; rfl
          have heq : (inv i).write tRes (boolSym h3 false) = sMid := by
            dsimp only [inv, sMid]; rw [hbF, setHead_write_ne_local _ hFR, setHead_write_ne_local _ hCR,
              setHead_write_ne_local _ hQR, write_write_self_local]
          rw [<- heq]
          exact EvalMProg.condFalse hspi
            (by rw [hrF]; exact decide_eq_false (fun heq' => hneg ((omegaBarSym_negInf_iff hA _).mp heq')))
            (EvalMProg.write hspi)
    have hm1 := EvalMProg.move (t := tCur) (mv := .right) (evalMProg_inSpace hcond).2 (by
      dsimp only [sMid, MState.setHead, applyMove]; rw [ite_eq_right hCF, ite_eq_left rfl]; omega)
    have hm2 := EvalMProg.move (t := tFinal) (mv := .right) (evalMProg_inSpace hm1).2 (by
      dsimp only [MState.move, sMid, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => hCF h.symm), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hcond (EvalMProg.seq hm1 hm2)) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, sMid, MState.setHead]
      rw [ite_eq_right hQF, ite_eq_right hQC, ite_eq_right hQF, ite_eq_right hQC, ite_eq_left rfl]
    . dsimp only [MState.move, sMid, inv, MState.setHead, MState.write]; rw [ite_eq_right hQR, ite_eq_right hQR]
    . dsimp only [sMid, inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
      by_cases hq' : t' = tQ
      . subst hq'; simp only [ite_true, ite_eq_right hQC, ite_eq_right hQF]
      . by_cases hc' : t' = tCur
        . subst hc'; simp only [ite_true, ite_eq_right hq', ite_eq_right hCF]
        . by_cases hf' : t' = tFinal
          . subst hf'; simp only [ite_true, ite_eq_right hq', ite_eq_right hc']
          . simp only [ite_eq_right hq', ite_eq_right hc', ite_eq_right hf']
  have hr1 := rewind_eval (t := tCur) (evalMProg_inSpace hfor).2
  have hr2 := rewind_eval (t := tFinal) (evalMProg_inSpace hr1).2
  have hend : (((inv qSize).setHead tQ 0).setHead tCur 0).setHead tFinal 0 =
      st.write tRes (boolSym h3 (bAt qSize)) := by
    dsimp only [inv, MState.setHead]; congr 1; funext t'
    by_cases hf' : t' = tFinal
    . subst hf'; rw [ite_eq_left rfl]; exact hhF.symm
    . by_cases hc' : t' = tCur
      . subst hc'; rw [ite_eq_right hf', ite_eq_left rfl]; exact hhC.symm
      . by_cases hq' : t' = tQ
        . subst hq'; rw [ite_eq_right hf', ite_eq_right hc', ite_eq_left rfl]; exact hhQ.symm
        . simp only [ite_eq_right hf', ite_eq_right hc', ite_eq_right hq']; rfl
  rw [hend] at hr2
  refine Exists.intro (bAt qSize) (And.intro (EvalMProg.seq hInit (EvalMProg.seq hfor (EvalMProg.seq hr1 hr2))) ?_)
  dsimp only [bAt]; rw [dite_left (Nat.le_refl qSize), noFinalAux_eq_true_iff]
  exact Iff.intro (fun h j => h j j.isLt) (fun h j _ => h j)

private theorem list_take_succ_append {alpha : Type} :
    forall (w : List alpha) (i : Nat) (hi : i < w.length),
      w.take (i + 1) = w.take i ++ [w[i]'hi] := by
  intro w; induction w with
  | nil => intro i hi; cases hi
  | cons a tl ih =>
    intro i hi; cases i with
    | zero => rfl
    | succ i =>
      dsimp only [List.take, List.getElem_cons_succ]
      rw [ih i (by simp only [List.length_cons] at hi; omega)]; rfl

private abbrev trackT : PairParserTapes 22 := stdParserTapes (k := 22) (by omega)
private abbrev trCnt : Fin 22 := Fin.mk 12 (by omega)
private abbrev trStop : Fin 22 := Fin.mk 13 (by omega)
private abbrev trLet : Fin 22 := Fin.mk 14 (by omega)
private abbrev trQB2 : Fin 22 := Fin.mk 15 (by omega)
private abbrev trCurA : Fin 22 := Fin.mk 16 (by omega)
private abbrev trNxtA : Fin 22 := Fin.mk 17 (by omega)
private abbrev trCurB : Fin 22 := Fin.mk 18 (by omega)
private abbrev trNxtB : Fin 22 := Fin.mk 19 (by omega)
private abbrev trResA : Fin 22 := Fin.mk 20 (by omega)
private abbrev trAcc : Fin 22 := Fin.mk 21 (by omega)

private def trackStepBody : MProg 22 5 :=
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  .cond trackT.tOk (fun a => decide (a = boolSym h3 true))
    (.seq (nondetChooseIdx h3 trackT.tSig trLet trackT.tOk)
      (.cond trackT.tOk (fun a => decide (a = boolSym h3 true))
        (.seq (stepReachProg h5 trackT.tQA trackT.tQ2 trackT.tTransA trLet trCurA trNxtA)
              (stepReachProg h5 trackT.tQB trQB2 trackT.tTransB trLet trCurB trNxtB))
        .skip))
    .skip

private def trackSetupProg : MProg 22 5 :=
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  .seq (writeBaseZero h3 trackT.tQA trackT.tQ2)
    (.seq (writeBaseZero h3 trackT.tQB trQB2)
      (.seq (writeBaseZero h3 trackT.tIn trCnt)
        (.seq (initReachProg h5 trackT.tQA trackT.tInitA trCurA)
              (initReachProg h5 trackT.tQB trackT.tInitB trCurB))))

private theorem trackSetupProg_isDet : trackSetupProg.isDet = true := by
  dsimp only [trackSetupProg, MProg.isDet]
  rw [writeBaseZero_isDet, writeBaseZero_isDet, writeBaseZero_isDet,
      initReachProg_isDet, initReachProg_isDet]; rfl

private def trackPairProg : MProg 22 5 :=
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  .seq (parsePairProg h5 trackT)
    (.cond trackT.tOk (fun a => decide (a = boolSym h3 true))
      (.seq trackSetupProg (nondetRepeatBounded h3 trCnt trStop trackStepBody))
      .skip)

private def TrackInv (P : MaxPlusPair) (s : MState 22 5) : Prop :=
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  ParsedPairTapes h5 trackT.tSig trackT.tQA trackT.tQB trackT.tInitA trackT.tFinalA trackT.tTransA
    trackT.tInitB trackT.tFinalB trackT.tTransB P s /\
  s.heads trackT.tQ2 = 0 /\ IsUnaryLen (s.tapes trackT.tQ2) P.qASize /\
  s.heads trQB2 = 0 /\ IsUnaryLen (s.tapes trQB2) P.qBSize /\
  s.heads trackT.tOk = 0 /\ s.heads trLet = 0 /\ s.heads trCurA = 0 /\ s.heads trNxtA = 0 /\
  s.heads trCurB = 0 /\ s.heads trNxtB = 0 /\ s.heads trResA = 0 /\ s.heads trAcc = 0

private theorem trackInv_of_cntStop {P : MaxPlusPair} {sA sB : MState 22 5}
    (hEq : forall t : Fin 22, Not (t = trCnt) -> Not (t = trStop) ->
      sA.heads t = sB.heads t /\ sA.tapes t = sB.tapes t)
    (hB : TrackInv P sA) : TrackInv P sB := by
  have hP := parsedPairTapes_of_val (hk := (by omega : 12 <= 22)) hB.1
    (fun t hlt _ _ => (hEq t (fin_ne_of_val_ne (by change Not (t.val = 12); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 13); omega))).1.symm)
    (fun t hlt _ _ => (hEq t (fin_ne_of_val_ne (by change Not (t.val = 12); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 13); omega))).2.symm)
  exact And.intro hP
    (And.intro ((hEq trackT.tQ2 (by decide) (by decide)).1.symm.trans hB.2.1)
    (And.intro (by rw [<- (hEq trackT.tQ2 (by decide) (by decide)).2]; exact hB.2.2.1)
    (And.intro ((hEq trQB2 (by decide) (by decide)).1.symm.trans hB.2.2.2.1)
    (And.intro (by rw [<- (hEq trQB2 (by decide) (by decide)).2]; exact hB.2.2.2.2.1)
    (And.intro ((hEq trackT.tOk (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.1)
    (And.intro ((hEq trLet (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.1)
    (And.intro ((hEq trCurA (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.1)
    (And.intro ((hEq trNxtA (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.2.1)
    (And.intro ((hEq trCurB (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.2.2.1)
    (And.intro ((hEq trNxtB (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.2.2.2.1)
    (And.intro ((hEq trResA (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.2.2.2.2.1)
      ((hEq trAcc (by decide) (by decide)).1.symm.trans hB.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))

private theorem trackInv_of_step {P : MaxPlusPair} {sA sB : MState 22 5}
    (hhd : forall t : Fin 22, Not (t = trackT.tSig) -> Not (t = trLet) -> sB.heads t = sA.heads t)
    (hSig0 : sB.heads trackT.tSig = 0) (hLet0 : sB.heads trLet = 0)
    (htp : forall t : Fin 22, Not (t = trLet) -> Not (t = trackT.tOk) -> Not (t = trCurA) ->
      Not (t = trNxtA) -> Not (t = trCurB) -> Not (t = trNxtB) -> sB.tapes t = sA.tapes t)
    (hB : TrackInv P sA) : TrackInv P sB := by
  have hP := parsedPairTapes_of_val (hk := (by omega : 12 <= 22)) hB.1
    (fun t hlt _ _ => by
      by_cases h1 : t = trackT.tSig
      . rw [h1]; exact hSig0.trans hB.1.hHeads.1.symm
      . exact hhd t h1 (fin_ne_of_val_ne (by change Not (t.val = 14); omega)))
    (fun t hlt _ _ => htp t
      (fin_ne_of_val_ne (by change Not (t.val = 14); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 11); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 16); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 17); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 18); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 19); omega)))
  exact And.intro hP
    (And.intro ((hhd trackT.tQ2 (by decide) (by decide)).trans hB.2.1)
    (And.intro (by
      rw [htp trackT.tQ2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hB.2.2.1)
    (And.intro ((hhd trQB2 (by decide) (by decide)).trans hB.2.2.2.1)
    (And.intro (by
      rw [htp trQB2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hB.2.2.2.2.1)
    (And.intro ((hhd trackT.tOk (by decide) (by decide)).trans hB.2.2.2.2.2.1)
    (And.intro hLet0
    (And.intro ((hhd trCurA (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.1)
    (And.intro ((hhd trNxtA (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.1)
    (And.intro ((hhd trCurB (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.1)
    (And.intro ((hhd trNxtB (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.1)
    (And.intro ((hhd trResA (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.2.1)
      ((hhd trAcc (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))

private theorem trackSetup_eval (x : List Bool) {s1 : MState 22 5} {P : MaxPlusPair}
    (hsp1 : s1.InSpace (polyBound 2 1 x.length))
    (hhIn : s1.heads trackT.tIn = 0) (htIn : s1.tapes trackT.tIn = initTape 5 (by omega) x)
    (hhQ2 : s1.heads trackT.tQ2 = 0) (hhOk : s1.heads trackT.tOk = 0)
    (hFrame : forall t : Fin 22, 12 <= t.val -> s1.heads t = 0)
    (hOkT : s1.read trackT.tOk = boolSym (by omega) true)
    (hP : ParsedPairTapes (Nat.le_refl 5) trackT.tSig trackT.tQA trackT.tQB trackT.tInitA trackT.tFinalA
      trackT.tTransA trackT.tInitB trackT.tFinalB trackT.tTransB P s1)
    (hxEq : x = encodeMaxPlusPair P.autA P.autB) :
    have h3 : (3 : Nat) <= 5 := by omega
    exists s6 : MState 22 5,
      EvalMProg (polyBound 2 1 x.length) trackSetupProg s1 s6 /\
      TrackInv P s6 /\ s6.read trackT.tOk = boolSym h3 true /\
      s6.heads trCnt = 0 /\ IsBaseNum 2 (s6.tapes trCnt) x.length /\ baseVal 2 (s6.tapes trCnt) x.length = 0 /\
      IsBoolVecTape h3 (s6.tapes trCurA) (reachVec P.autA []) /\
      IsBoolVecTape h3 (s6.tapes trCurB) (reachVec P.autB []) := by
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let S := polyBound 2 1 x.length
  have hSx : x.length < S := by dsimp only [S, polyBound]; rw [Nat.pow_one]; omega
  have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB; rw [<- hxEq] at hBnds
  have hW1 := writeBaseZero_eval (w := P.qASize) (tLen := trackT.tQA) (tDst := trackT.tQ2) h3 (by decide)
    hsp1 hP.hHeads.2.1 hhQ2 (by omega) hP.hQA
  let s2 := s1.setTape trackT.tQ2 (fun i =>
    if i < P.qASize then Fin.mk 1 (by omega) else if i = P.qASize then Fin.mk 0 (by omega) else s1.tapes trackT.tQ2 i)
  have hW2 := writeBaseZero_eval (w := P.qBSize) (tLen := trackT.tQB) (tDst := trQB2) h3 (by decide)
    (evalMProg_inSpace hW1).2 hP.hHeads.2.2.1 (hFrame trQB2 (by decide)) (by omega)
    (by dsimp only [s2, MState.setTape]; rw [ite_eq_right (by decide)]; exact hP.hQB)
  let s3 := s2.setTape trQB2 (fun i =>
    if i < P.qBSize then Fin.mk 1 (by omega) else if i = P.qBSize then Fin.mk 0 (by omega) else s2.tapes trQB2 i)
  have hW3 := writeBaseZero_eval (w := x.length) (tLen := trackT.tIn) (tDst := trCnt) h3 (by decide)
    (evalMProg_inSpace hW2).2 hhIn (hFrame trCnt (by decide)) hSx
    (by dsimp only [s3, s2, MState.setTape]; rw [ite_eq_right (by decide), ite_eq_right (by decide), htIn]
        exact isUnaryLen_initTape h3 x)
  let s4 := s3.setTape trCnt (fun i =>
    if i < x.length then Fin.mk 1 (by omega) else if i = x.length then Fin.mk 0 (by omega) else s3.tapes trCnt i)
  have htp4 : forall t : Fin 22, Not (t = trackT.tQ2) -> Not (t = trQB2) -> Not (t = trCnt) ->
      s4.tapes t = s1.tapes t := fun t h1 h2 h3' => by
    dsimp only [s4, s3, s2, MState.setTape]; rw [ite_eq_right h3', ite_eq_right h2, ite_eq_right h1]
  have hIA := initReachProg_eval (A := P.autA) (tQ := trackT.tQA) (tInit := trackT.tInitA) (tCur := trCurA) h5
    (by decide) (by decide) (by decide) (evalMProg_inSpace hW3).2
    hP.hHeads.2.1 hP.hHeads.2.2.2.1 (hFrame trCurA (by decide)) (by omega)
    (by rw [htp4 trackT.tQA (by decide) (by decide) (by decide)]; exact hP.hQA)
    (fun p => by rw [htp4 trackT.tInitA (by decide) (by decide) (by decide)]; exact hP.hInitA p)
  let s5 := s4.setTape trCurA (fun j => if hj : j < P.qASize then boolSym h3 (reachInit P.autA (Fin.mk j hj))
                                        else s4.tapes trCurA j)
  have hIB := initReachProg_eval (A := P.autB) (tQ := trackT.tQB) (tInit := trackT.tInitB) (tCur := trCurB)
    (st := s5) h5 (by decide) (by decide) (by decide) (evalMProg_inSpace hIA).2
    hP.hHeads.2.2.1 hP.hHeads.2.2.2.2.2.2.1 (hFrame trCurB (by decide)) (by omega)
    (by dsimp only [s5, MState.setTape]
        rw [ite_eq_right (by decide), htp4 trackT.tQB (by decide) (by decide) (by decide)]; exact hP.hQB)
    (fun p => by
      dsimp only [s5, MState.setTape]
      rw [ite_eq_right (by decide), htp4 trackT.tInitB (by decide) (by decide) (by decide)]; exact hP.hInitB p)
  let s6 := s5.setTape trCurB (fun j => if hj : j < P.qBSize then boolSym h3 (reachInit P.autB (Fin.mk j hj))
                                        else s5.tapes trCurB j)
  have htp6 : forall t : Fin 22, Not (t = trackT.tQ2) -> Not (t = trQB2) -> Not (t = trCnt) ->
      Not (t = trCurA) -> Not (t = trCurB) -> s6.tapes t = s1.tapes t := fun t h1 h2 h3' h4 h5' => by
    dsimp only [s6, s5, MState.setTape]; rw [ite_eq_right h5', ite_eq_right h4]; exact htp4 t h1 h2 h3'
  have hCntNum : IsBaseNum 2 (s6.tapes trCnt) x.length /\ baseVal 2 (s6.tapes trCnt) x.length = 0 := by
    dsimp only [s6, s5, s4, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s3.tapes trCnt)
  have hP6 := parsedPairTapes_of_val (hk := (by omega : 12 <= 22)) (s2 := s6) hP (fun _ _ _ _ => rfl)
    (fun t hlt _ h4 => htp6 t
      (fin_ne_of_val_ne (by change Not (t.val = 4); exact h4))
      (fin_ne_of_val_ne (by change Not (t.val = 15); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 12); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 16); omega))
      (fin_ne_of_val_ne (by change Not (t.val = 18); omega)))
  refine Exists.intro s6 (And.intro (EvalMProg.seq hW1 (EvalMProg.seq hW2 (EvalMProg.seq hW3 (EvalMProg.seq hIA hIB))))
    (And.intro (And.intro hP6 (And.intro hhQ2 (And.intro ?_ (And.intro (hFrame trQB2 (by decide)) (And.intro ?_
      (And.intro hhOk (And.intro (hFrame trLet (by decide)) (And.intro (hFrame trCurA (by decide))
      (And.intro (hFrame trNxtA (by decide)) (And.intro (hFrame trCurB (by decide))
      (And.intro (hFrame trNxtB (by decide)) (And.intro (hFrame trResA (by decide))
        (hFrame trAcc (by decide))))))))))))))
      (And.intro ?_ (And.intro (hFrame trCnt (by decide))
        (And.intro hCntNum.1 (And.intro hCntNum.2 (And.intro ?_ ?_)))))))
  . dsimp only [s6, s5, s4, s3, s2, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
    exact (isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s1.tapes trackT.tQ2)).1.toUnaryLen
  . dsimp only [s6, s5, s4, s3, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    exact (isBaseNum_writeBaseZero h3 (B := 2) (by omega) (s2.tapes trQB2)).1.toUnaryLen
  . dsimp only [MState.read]
    rw [htp6 trackT.tOk (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hOkT
  . intro j; dsimp only [s6, s5, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_left rfl, dite_left j.isLt]; rfl
  . intro j; dsimp only [s6, MState.setTape]; rw [ite_eq_left rfl, dite_left j.isLt]; rfl

private theorem trackStepAB_eval {S : Nat} {P : MaxPlusPair} {a : Fin P.sigmaSize}
    {VA : Fin P.qASize -> Bool} {VB : Fin P.qBSize -> Bool} {sM : MState 22 5}
    (hspM : sM.InSpace S)
    (hTr : TrackInv P sM) (haS : a.val < S) (hqAS : P.qASize < S) (hqBS : P.qBSize < S)
    (hBndA : (a.val + 1) * (P.qASize * P.qASize) < S)
    (hBndB : (a.val + 1) * (P.qBSize * P.qBSize) < S)
    (huLet : IsUnaryLen (sM.tapes trLet) a.val)
    (hCurA : IsBoolVecTape (by omega) (sM.tapes trCurA) VA)
    (hCurB : IsBoolVecTape (by omega) (sM.tapes trCurB) VB) :
    have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
    have h3 : (3 : Nat) <= 5 := by omega
    exists sN : MState 22 5,
      EvalMProg S (.seq (stepReachProg h5 trackT.tQA trackT.tQ2 trackT.tTransA trLet trCurA trNxtA)
                        (stepReachProg h5 trackT.tQB trQB2 trackT.tTransB trLet trCurB trNxtB)) sM sN /\
      (forall t : Fin 22, sN.heads t = sM.heads t) /\
      (forall t : Fin 22, Not (t = trCurA) -> Not (t = trNxtA) -> Not (t = trCurB) -> Not (t = trNxtB) ->
        sN.tapes t = sM.tapes t) /\
      IsBoolVecTape h3 (sN.tapes trCurA) (reachStep P.autA a VA) /\
      IsBoolVecTape h3 (sN.tapes trCurB) (reachStep P.autB a VB) := by
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  cases stepReachProg_eval (A := P.autA) (a := a) (V := VA)
      (tQ := trackT.tQA) (tQ2 := trackT.tQ2) (tTrans := trackT.tTransA) (tLet := trLet)
      (tCur := trCurA) (tNxt := trNxtA) h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hspM hTr.1.hHeads.2.1 hTr.2.1 hTr.1.hHeads.2.2.2.2.2.1 hTr.2.2.2.2.2.2.1
      hTr.2.2.2.2.2.2.2.1 hTr.2.2.2.2.2.2.2.2.1 haS hqAS hBndA hTr.1.hQA hTr.2.2.1 huLet hTr.1.hTransA hCurA with
  | intro fNA hStepA =>
  let sMA := (sM.setTape trNxtA fNA).setTape trCurA
    (fun j => if hj : j < P.qASize then boolSym h3 (reachStep P.autA a VA (Fin.mk j hj)) else sM.tapes trCurA j)
  have htpA : forall t : Fin 22, Not (t = trCurA) -> Not (t = trNxtA) -> sMA.tapes t = sM.tapes t := fun t h1 h2 => by
    dsimp only [sMA, MState.setTape]; rw [ite_eq_right h1, ite_eq_right h2]
  cases stepReachProg_eval (A := P.autB) (a := a) (V := VB)
      (tQ := trackT.tQB) (tQ2 := trQB2) (tTrans := trackT.tTransB) (tLet := trLet)
      (tCur := trCurB) (tNxt := trNxtB) h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace hStepA).2 hTr.1.hHeads.2.2.1 hTr.2.2.2.1 hTr.1.hHeads.2.2.2.2.2.2.2.2
      hTr.2.2.2.2.2.2.1 hTr.2.2.2.2.2.2.2.2.2.1 hTr.2.2.2.2.2.2.2.2.2.2.1 haS hqBS hBndB
      (by rw [htpA trackT.tQB (by decide) (by decide)]; exact hTr.1.hQB)
      (by rw [htpA trQB2 (by decide) (by decide)]; exact hTr.2.2.2.2.1)
      (by rw [htpA trLet (by decide) (by decide)]; exact huLet)
      (fun c p q => by rw [htpA trackT.tTransB (by decide) (by decide)]; exact hTr.1.hTransB c p q)
      (by rw [htpA trCurB (by decide) (by decide)]; exact hCurB) with | intro fNB hStepB =>
  let sN := (sMA.setTape trNxtB fNB).setTape trCurB
    (fun j => if hj : j < P.qBSize then boolSym h3 (reachStep P.autB a VB (Fin.mk j hj)) else sMA.tapes trCurB j)
  refine Exists.intro sN (And.intro (EvalMProg.seq hStepA hStepB) (And.intro (fun _ => rfl)
    (And.intro (fun t h1 h2 h3' h4 => by
        dsimp only [sN, MState.setTape]; rw [ite_eq_right h3', ite_eq_right h4]; exact htpA t h1 h2)
      (And.intro (fun j => by
          dsimp only [sN, sMA, MState.setTape]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, dite_left j.isLt])
        (fun j => by dsimp only [sN, MState.setTape]; rw [ite_eq_left rfl, dite_left j.isLt])))))

private theorem trackPairProg_complete {sig qA qB : Nat}
    (A : MaxPlusAutomaton sig qA) (B : MaxPlusAutomaton sig qB) (w : List (Fin sig))
    (hwLen : w.length <= 2 ^ (encodeMaxPlusPair A B).length) :
    let x := encodeMaxPlusPair A B
    have h3 : (3 : Nat) <= 5 := by omega
    exists stMid : MState 22 5,
      EvalMProg (polyBound 2 1 x.length) trackPairProg (initMState (by omega) h3 x) stMid /\
      TrackInv (MaxPlusPair.mk sig qA qB A B) stMid /\
      stMid.read trackT.tOk = boolSym h3 true /\
      IsBoolVecTape h3 (stMid.tapes trCurA) (reachVec A w) /\
      IsBoolVecTape h3 (stMid.tapes trCurB) (reachVec B w) := by
  let x := encodeMaxPlusPair A B
  let P := MaxPlusPair.mk sig qA qB A B
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let S := polyBound 2 1 x.length
  have hSx : x.length < S := by dsimp only [S, polyBound]; rw [Nat.pow_one]; omega
  have hBnds : sig + qA + qB + 3 +
      2 * (2 * qA + sig * (qA * qA) + 2 * qB + sig * (qB * qB)) <= x.length :=
    encodeMaxPlusPair_length_bounds A B
  cases parsePairProg_eval (S := S) h5 trackT (stdParserTapes_distinct (by omega)) x
      (initMState_inSpace (by omega) h3 x (by omega) (by omega)) rfl hSx (fun _ => rfl) with
  | intro s1 hs1 =>
  have hspec := hs1.2.2.2.2.2.2; rw [decodeMaxPlusPair_encodeMaxPlusPair A B] at hspec
  have hFr1 : forall t : Fin 22, 12 <= t.val -> s1.heads t = 0 := fun t ht =>
    (hs1.2.2.2.2.2.1 t (stdParserTapes_ne_of_ge (by omega) ht)).1
  cases trackSetup_eval x (P := P) (evalMProg_inSpace hs1.1).2 hs1.2.1 hs1.2.2.1
      hs1.2.2.2.1 hs1.2.2.2.2.1 hFr1 hspec.1 hspec.2 rfl with | intro s6 hs6 =>
  let R (i : Nat) (s : MState 22 5) : Prop :=
    TrackInv P s /\ s.read trackT.tOk = boolSym h3 true /\
    IsBoolVecTape h3 (s.tapes trCurA) (reachVec A (w.take i)) /\
    IsBoolVecTape h3 (s.tapes trCurB) (reachVec B (w.take i))
  cases nondetRepeatBounded_complete (w := x.length) (m := w.length) (tCnt := trCnt) (tStop := trStop)
      (body := trackStepBody) (R := R) h3 (by decide) (evalMProg_inSpace hs6.1).2 hs6.2.2.2.1 hSx
      hs6.2.2.2.2.1 (by rw [hs6.2.2.2.2.2.1, Nat.sub_zero]; exact hwLen)
      (And.intro hs6.2.1 (And.intro hs6.2.2.1 (And.intro hs6.2.2.2.2.2.2.1 hs6.2.2.2.2.2.2.2)))
      (fun i sA sB hEq hR => And.intro (trackInv_of_cntStop hEq hR.1) (And.intro
        (by dsimp only [MState.read]; rw [<- (hEq trackT.tOk (by decide) (by decide)).1,
            <- (hEq trackT.tOk (by decide) (by decide)).2]; exact hR.2.1)
        (And.intro (by rw [<- (hEq trCurA (by decide) (by decide)).2]; exact hR.2.2.1)
          (by rw [<- (hEq trCurB (by decide) (by decide)).2]; exact hR.2.2.2))))
      (fun i s hi hspI hRi => by
        let a : Fin sig := w[i]'hi
        cases nondetChooseIdx_complete (n := sig) (i := a.val) (tLim := trackT.tSig) (tDst := trLet)
            (tOk := trackT.tOk) h3 (by decide) (by decide) (by decide) hspI hRi.1.1.hHeads.1
            hRi.1.2.2.2.2.2.2.1 (by omega) hRi.1.1.hSig a.isLt with | intro sM hsM =>
        have hTrM : TrackInv P sM := trackInv_of_step hsM.2.2.2.2.2.1 hsM.2.2.2.1 hsM.2.2.2.2.1
          (fun t h1 h2 _ _ _ _ => hsM.2.2.2.2.2.2 t h1 h2) hRi.1
        cases trackStepAB_eval (S := S) (P := P) (a := a) (VA := reachVec A (w.take i))
            (VB := reachVec B (w.take i)) (evalMProg_inSpace hsM.1).2 hTrM (by have := a.isLt; omega)
            (show qA < S by omega) (show qB < S by omega)
            (show (a.val + 1) * (qA * qA) < S by
              have hle : (a.val + 1) * (qA * qA) <= sig * (qA * qA) := Nat.mul_le_mul_right _ a.isLt; omega)
            (show (a.val + 1) * (qB * qB) < S by
              have hle : (a.val + 1) * (qB * qB) <= sig * (qB * qB) := Nat.mul_le_mul_right _ a.isLt; omega) hsM.2.2.1
            (by rw [hsM.2.2.2.2.2.2 trCurA (by decide) (by decide)]; exact hRi.2.2.1)
            (by rw [hsM.2.2.2.2.2.2 trCurB (by decide) (by decide)]; exact hRi.2.2.2) with | intro sN hsN =>
        have htpN : forall t : Fin 22, Not (t = trLet) -> Not (t = trackT.tOk) -> Not (t = trCurA) ->
            Not (t = trNxtA) -> Not (t = trCurB) -> Not (t = trNxtB) -> sN.tapes t = s.tapes t :=
          fun t h1 h2 h3' h4 h5' h6 => (hsN.2.2.1 t h3' h4 h5' h6).trans (hsM.2.2.2.2.2.2 t h1 h2)
        refine Exists.intro sN (And.intro
          (EvalMProg.condTrue hspI (by rw [hRi.2.1]; exact decide_eq_true rfl)
            (EvalMProg.seq hsM.1 (EvalMProg.condTrue (evalMProg_inSpace hsM.1).2
              (by rw [hsM.2.1]; exact decide_eq_true rfl) hsN.1)))
          (And.intro (And.intro
            (trackInv_of_step (fun t h1 h2 => (hsN.2.1 t).trans (hsM.2.2.2.2.2.1 t h1 h2))
              ((hsN.2.1 trackT.tSig).trans hsM.2.2.2.1) ((hsN.2.1 trLet).trans hsM.2.2.2.2.1) htpN hRi.1)
            (And.intro (by
                dsimp only [MState.read]
                rw [hsN.2.1 trackT.tOk,
                    hsN.2.2.1 trackT.tOk (by decide) (by decide) (by decide) (by decide)]
                exact hsM.2.1)
              (And.intro (fun j => by
                  rw [hsN.2.2.2.1 j, list_take_succ_append w i hi]
                  dsimp only [reachVec]; rw [reachVecFrom_append]; rfl)
                (fun j => by
                  rw [hsN.2.2.2.2 j, list_take_succ_append w i hi]
                  dsimp only [reachVec]; rw [reachVecFrom_append]; rfl))))
            (And.intro ((hsN.2.1 trCnt).trans (hsM.2.2.2.2.2.1 trCnt (by decide) (by decide)))
            (And.intro (htpN trCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (And.intro ((hsN.2.1 trStop).trans (hsM.2.2.2.2.2.1 trStop (by decide) (by decide)))
              (htpN trStop (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))) with
  | intro stMid hMid =>
  have htake : w.take w.length = w := List.take_length
  refine Exists.intro stMid (And.intro
    (EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2
      (by rw [hspec.1]; exact decide_eq_true rfl) (EvalMProg.seq hs6.1 hMid.1)))
    (And.intro hMid.2.1.1 (And.intro hMid.2.1.2.1
      (And.intro (by rw [<- htake]; exact hMid.2.1.2.2.1) (by rw [<- htake]; exact hMid.2.1.2.2.2)))))

private theorem trackPairProg_sound (x : List Bool) {stMid : MState 22 5}
    (hev : EvalMProg (polyBound 2 1 x.length) trackPairProg (initMState (by omega) (by omega) x) stMid)
    (hok : stMid.read trackT.tOk = boolSym (by omega) true) :
    have h3 : (3 : Nat) <= 5 := by omega
    exists (P : MaxPlusPair) (w : List (Fin P.sigmaSize)),
      x = encodeMaxPlusPair P.autA P.autB /\ TrackInv P stMid /\
      IsBoolVecTape h3 (stMid.tapes trCurA) (reachVec P.autA w) /\
      IsBoolVecTape h3 (stMid.tapes trCurB) (reachVec P.autB w) := by
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let S := polyBound 2 1 x.length
  have hSx : x.length < S := by dsimp only [S, polyBound]; rw [Nat.pow_one]; omega
  cases parsePairProg_eval (S := S) h5 trackT (stdParserTapes_distinct (by omega)) x
      (initMState_inSpace (by omega) h3 x (by omega) (by omega)) rfl hSx (fun _ => rfl) with
  | intro s1 hs1 =>
  cases hev with | @seq _ _ _ s1' _ hP1 hRest =>
  have hEq1 := evalMProg_det (parsePairProg_isDet h5 trackT) hs1.1 hP1; subst hEq1
  have hspec := hs1.2.2.2.2.2.2
  cases hd : decodeMaxPlusPair x with
  | none =>
    rw [hd] at hspec
    cases eval_cond_inv hRest with
    | inl hT => rw [hspec] at hT; exact False.elim (boolSym_false_ne_true h3 (of_decide_eq_true hT.1))
    | inr hF => cases hF.2; rw [hspec] at hok; exact False.elim (boolSym_false_ne_true h3 hok)
  | some P =>
    rw [hd] at hspec
    have hxEq : x = encodeMaxPlusPair P.autA P.autB := encodeMaxPlusPair_of_decodeMaxPlusPair hd
    have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB; rw [<- hxEq] at hBnds
    cases eval_cond_inv hRest with
    | inr hF => rw [hspec.1] at hF; exact False.elim (of_decide_eq_false hF.1 rfl)
    | inl hT =>
    cases hT.2 with | @seq _ _ _ s6' _ hSet' hRep =>
    have hFr1 : forall t : Fin 22, 12 <= t.val -> s1.heads t = 0 := fun t ht =>
      (hs1.2.2.2.2.2.1 t (stdParserTapes_ne_of_ge (by omega) ht)).1
    cases trackSetup_eval x (P := P) (evalMProg_inSpace hs1.1).2 hs1.2.1 hs1.2.2.1
        hs1.2.2.2.1 hs1.2.2.2.2.1 hFr1 hspec.1 hspec.2 hxEq with | intro s6 hs6 =>
    have hEq6 := evalMProg_det trackSetupProg_isDet hSet' hs6.1; subst hEq6
    let Inv (_ : Nat) (s : MState 22 5) : Prop :=
      TrackInv P s /\
      (s.read trackT.tOk = boolSym h3 true -> exists w : List (Fin P.sigmaSize),
        IsBoolVecTape h3 (s.tapes trCurA) (reachVec P.autA w) /\
        IsBoolVecTape h3 (s.tapes trCurB) (reachVec P.autB w))
    have hSeqDet : (MProg.seq (stepReachProg h5 trackT.tQA trackT.tQ2 trackT.tTransA trLet trCurA trNxtA)
        (stepReachProg h5 trackT.tQB trQB2 trackT.tTransB trLet trCurB trNxtB)).isDet = true := by
      dsimp only [MProg.isDet]; rw [stepReachProg_isDet, stepReachProg_isDet]; rfl
    cases nondetRepeatBounded_sound (w := x.length) (m0 := 0) (tCnt := trCnt) (tStop := trStop)
        (body := trackStepBody) (Inv := Inv) h3 (by decide) hs6.2.2.2.1 hSx hs6.2.2.2.2.1
        (And.intro hs6.2.1 (fun _ => Exists.intro [] (And.intro hs6.2.2.2.2.2.2.1 hs6.2.2.2.2.2.2.2)))
        (fun m sA sB hEq hI => And.intro (trackInv_of_cntStop hEq hI.1) (fun hokB => by
          have hokA : sA.read trackT.tOk = boolSym h3 true := by
            dsimp only [MState.read]; rw [(hEq trackT.tOk (by decide) (by decide)).1,
              (hEq trackT.tOk (by decide) (by decide)).2]; exact hokB
          cases hI.2 hokA with | intro w hw =>
          exact Exists.intro w (And.intro (by rw [<- (hEq trCurA (by decide) (by decide)).2]; exact hw.1)
            (by rw [<- (hEq trCurB (by decide) (by decide)).2]; exact hw.2))))
        (fun m sA sB hIA hEv => by
          cases eval_cond_inv hEv with
          | inr hF => cases hF.2; exact And.intro hIA (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
          | inl hT1 =>
            cases hIA.2 (of_decide_eq_true hT1.1) with | intro w hw =>
            cases hT1.2 with | @seq _ _ _ sM _ hCh hC2 =>
            have hChS := nondetChooseIdx_sound (n := P.sigmaSize) (tLim := trackT.tSig) (tDst := trLet)
              (tOk := trackT.tOk) h3 (by decide) (by decide) (by decide)
              hIA.1.1.hHeads.1 hIA.1.2.2.2.2.2.2.1 (by omega) hIA.1.1.hSig hCh
            have hTrM : TrackInv P sM := trackInv_of_step hChS.2.2.1 hChS.1 hChS.2.1
              (fun t h1 h2 _ _ _ _ => hChS.2.2.2.1 t h1 h2) hIA.1
            cases eval_cond_inv hC2 with
            | inr hF2 =>
              cases hF2.2
              exact And.intro (And.intro hTrM (fun hokM => False.elim (of_decide_eq_false hF2.1 hokM)))
                (And.intro (hChS.2.2.1 trCnt (by decide) (by decide))
                (And.intro (hChS.2.2.2.1 trCnt (by decide) (by decide))
                (And.intro (hChS.2.2.1 trStop (by decide) (by decide))
                  (hChS.2.2.2.1 trStop (by decide) (by decide)))))
            | inl hT2 =>
              cases hChS.2.2.2.2 (of_decide_eq_true hT2.1) with | intro aVal ha =>
              let a : Fin P.sigmaSize := Fin.mk aVal ha.1
              cases trackStepAB_eval (S := S) (P := P) (a := a) (VA := reachVec P.autA w)
                  (VB := reachVec P.autB w) (evalMProg_inSpace hCh).2 hTrM (by omega) (by omega) (by omega)
                  (by have hle : (a.val + 1) * (P.qASize * P.qASize) <= P.sigmaSize * (P.qASize * P.qASize) :=
                        Nat.mul_le_mul_right _ ha.1; omega)
                  (by have hle : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
                        Nat.mul_le_mul_right _ ha.1; omega) ha.2
                  (by rw [hChS.2.2.2.1 trCurA (by decide) (by decide)]; exact hw.1)
                  (by rw [hChS.2.2.2.1 trCurB (by decide) (by decide)]; exact hw.2) with | intro sN hsN =>
              have hEqN := evalMProg_det hSeqDet hsN.1 hT2.2; subst hEqN
              have htpN : forall t : Fin 22, Not (t = trLet) -> Not (t = trackT.tOk) -> Not (t = trCurA) ->
                  Not (t = trNxtA) -> Not (t = trCurB) -> Not (t = trNxtB) -> sN.tapes t = sA.tapes t :=
                fun t h1 h2 h3' h4 h5' h6 => (hsN.2.2.1 t h3' h4 h5' h6).trans (hChS.2.2.2.1 t h1 h2)
              refine And.intro (And.intro
                (trackInv_of_step (fun t h1 h2 => (hsN.2.1 t).trans (hChS.2.2.1 t h1 h2))
                  ((hsN.2.1 trackT.tSig).trans hChS.1) ((hsN.2.1 trLet).trans hChS.2.1) htpN hIA.1)
                (fun _ => Exists.intro (w ++ [a])
                  (And.intro (fun j => by rw [hsN.2.2.2.1 j]; dsimp only [reachVec]; rw [reachVecFrom_append]; rfl)
                    (fun j => by rw [hsN.2.2.2.2 j]; dsimp only [reachVec]; rw [reachVecFrom_append]; rfl))))
                (And.intro ((hsN.2.1 trCnt).trans (hChS.2.2.1 trCnt (by decide) (by decide)))
                (And.intro (htpN trCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (And.intro ((hsN.2.1 trStop).trans (hChS.2.2.1 trStop (by decide) (by decide)))
                  (htpN trStop (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))) hRep with
    | intro _ hm =>
    cases hm.2.1.2 hok with | intro w hw =>
    exact Exists.intro P (Exists.intro w (And.intro hxEq (And.intro hm.2.1.1 hw)))

private def NonTotalBLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ Not B.IsTotal

private theorem nonTotalBLang_inNPSPACE : InNPSPACE NonTotalBLang := by
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let prog : MProg 22 5 :=
    .seq trackPairProg
      (.cond trackT.tOk (fun a => decide (a = boolSym h3 true))
        (checkNoFinalProg h5 trackT.tQB trCurB trackT.tFinalB trAcc)
        (.write trAcc (boolSym h3 false)))
  refine inNPSPACE_of_MProg (k := 22) (alpha := 5) (c := 2) (d := 1) (by omega) h3 (by omega) (by omega)
    prog trAcc (fun a => decide (a = boolSym h3 true)) NonTotalBLang ?_
  intro x
  let S := polyBound 2 1 x.length
  have hSx : x.length < S := by dsimp only [S, polyBound]; rw [Nat.pow_one]; omega
  constructor
  . intro hNT
    cases hNT with | intro sig h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3' =>
    cases h3' with | intro A h4 => cases h4 with | intro B h5' =>
    cases (not_isTotal_short_witness B).mp h5'.2 with | intro w hw =>
    have hBnds := encodeMaxPlusPair_length_bounds A B
    have hwBnd : w.length <= 2 ^ (encodeMaxPlusPair A B).length :=
      Nat.le_trans hw.1 (nat_pow_le_pow_right (by omega) (by omega))
    cases trackPairProg_complete A B w hwBnd with | intro stMid hMid =>
    rw [<- h5'.1] at hMid hBnds
    cases checkNoFinalProg_eval (A := B) (V := reachVec B w) (tQ := trackT.tQB) (tCur := trCurB)
        (tFinal := trackT.tFinalB) (tRes := trAcc) h5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (evalMProg_inSpace hMid.1).2 hMid.2.1.1.hHeads.2.2.1
        hMid.2.1.2.2.2.2.2.2.2.2.2.1 hMid.2.1.1.hHeads.2.2.2.2.2.2.2.1 (by omega)
        hMid.2.1.1.hQB hMid.2.2.2.2 hMid.2.1.1.hFinalB with | intro bF hbF =>
    have hbTrue : bF = true := hbF.2.mpr ((eval_eq_negInf_iff_reachVec B w).mp hw.2)
    refine Exists.intro (stMid.write trAcc (boolSym h3 bF)) (And.intro
      (EvalMProg.seq hMid.1 (EvalMProg.condTrue (evalMProg_inSpace hMid.1).2
        (by rw [hMid.2.2.1]; exact decide_eq_true rfl) hbF.1)) ?_)
    have hrd : (stMid.write trAcc (boolSym h3 bF)).read trAcc = boolSym h3 true := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self, hbTrue]
    rw [hrd]; rfl
  . intro hex; cases hex with | intro stEnd hEnd =>
    dsimp only [prog] at hEnd
    cases hEnd.1 with | @seq _ _ _ stMid _ hTr hChk =>
    cases eval_cond_inv hChk with
    | inr hF =>
      have hEqW := evalMProg_det (p := .write trAcc (boolSym h3 false)) rfl hF.2
        (EvalMProg.write (evalMProg_inSpace hTr).2)
      subst hEqW
      have hrd : (stMid.write trAcc (boolSym h3 false)).read trAcc = boolSym h3 false := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      rw [hrd] at hEnd; exact False.elim (boolSym_false_ne_true h3 (of_decide_eq_true hEnd.2))
    | inl hT =>
      cases trackPairProg_sound x hTr (of_decide_eq_true hT.1) with | intro P hP =>
      cases hP with | intro w hw =>
      have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB; rw [<- hw.1] at hBnds
      cases checkNoFinalProg_eval (A := P.autB) (V := reachVec P.autB w) (tQ := trackT.tQB) (tCur := trCurB)
          (tFinal := trackT.tFinalB) (tRes := trAcc) h5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (evalMProg_inSpace hTr).2 hw.2.1.1.hHeads.2.2.1
          hw.2.1.2.2.2.2.2.2.2.2.2.1 hw.2.1.1.hHeads.2.2.2.2.2.2.2.1 (by omega)
          hw.2.1.1.hQB hw.2.2.2 hw.2.1.1.hFinalB with | intro bF hbF =>
      have hEqEnd := evalMProg_det (checkNoFinalProg_isDet h5 _ _ _ _) hT.2 hbF.1; subst hEqEnd
      have hrd : (stMid.write trAcc (boolSym h3 bF)).read trAcc = boolSym h3 bF := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      rw [hrd] at hEnd
      have hbTrue : bF = true := boolSym_inj h3 (of_decide_eq_true hEnd.2)
      have hBneg : P.autB.eval w = NMax.negInf := (eval_eq_negInf_iff_reachVec P.autB w).mpr (hbF.2.mp hbTrue)
      exact Exists.intro P.sigmaSize (Exists.intro P.qASize (Exists.intro P.qBSize
        (Exists.intro P.autA (Exists.intro P.autB (And.intro hw.1 (fun hTot => hTot w hBneg))))))

/-- Totality of the second automaton `B` in a valid pair encoding is decidable in `PSPACE`. -/
theorem totalBLang_inPSPACE : InPSPACE TotalBLang := by
  have h1 : InPSPACE (fun x => ValidPairLang x /\ Not (NonTotalBLang x)) :=
    inPSPACE_inter validPairLang_inPSPACE (inPSPACE_compl (npspace_subset_pspace nonTotalBLang_inNPSPACE))
  have hEq : (fun x => ValidPairLang x /\ Not (NonTotalBLang x)) = TotalBLang := by
    funext x; apply propext; constructor
    . intro h
      cases h.1 with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      have hTot : B.IsTotal := Classical.byContradiction (fun hNT =>
        h.2 (Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B (And.intro h5 hNT)))))))
      exact Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B (And.intro h5 hTot)))))
    . intro h
      cases h with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      refine And.intro (Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B h5.1))))) ?_
      intro hNT
      cases hNT with | intro s' h1'' => cases h1'' with | intro qA' h2' => cases h2' with | intro qB' h3' =>
      cases h3' with | intro A' h4' => cases h4' with | intro B' h5' =>
      have heq := encodeMaxPlusPair_inj (h5.1.symm.trans h5'.1); cases heq; exact h5'.2 h5.2
  rw [<- hEq]; exact h1

private def NotDomSubLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\ Not (MaxPlusAutomaton.DomSub A B)

private theorem notDomSubLang_inNPSPACE : InNPSPACE NotDomSubLang := by
  have h5 : (5 : Nat) <= 5 := Nat.le_refl 5
  have h3 : (3 : Nat) <= 5 := by omega
  let prog : MProg 22 5 :=
    .seq trackPairProg
      (.cond trackT.tOk (fun a => decide (a = boolSym h3 true))
        (.seq (checkNoFinalProg h5 trackT.tQA trCurA trackT.tFinalA trResA)
          (.cond trResA (fun a => decide (a = boolSym h3 false))
            (checkNoFinalProg h5 trackT.tQB trCurB trackT.tFinalB trAcc)
            (.write trAcc (boolSym h3 false))))
        (.write trAcc (boolSym h3 false)))
  refine inNPSPACE_of_MProg (k := 22) (alpha := 5) (c := 2) (d := 1) (by omega) h3 (by omega) (by omega)
    prog trAcc (fun a => decide (a = boolSym h3 true)) NotDomSubLang ?_
  intro x
  let S := polyBound 2 1 x.length
  have hSx : x.length < S := by dsimp only [S, polyBound]; rw [Nat.pow_one]; omega
  constructor
  . intro hND
    cases hND with | intro sig h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3' =>
    cases h3' with | intro A h4 => cases h4 with | intro B h5' =>
    cases (not_domSub_short_witness A B).mp h5'.2 with | intro w hw =>
    have hBnds := encodeMaxPlusPair_length_bounds A B
    have hwBnd : w.length <= 2 ^ (encodeMaxPlusPair A B).length :=
      Nat.le_trans hw.1 (nat_pow_le_pow_right (by omega) (by omega))
    cases trackPairProg_complete A B w hwBnd with | intro stMid hMid =>
    rw [<- h5'.1] at hMid hBnds
    cases checkNoFinalProg_eval (A := A) (V := reachVec A w) (tQ := trackT.tQA) (tCur := trCurA)
        (tFinal := trackT.tFinalA) (tRes := trResA) h5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (evalMProg_inSpace hMid.1).2 hMid.2.1.1.hHeads.2.1
        hMid.2.1.2.2.2.2.2.2.2.1 hMid.2.1.1.hHeads.2.2.2.2.1 (by omega)
        hMid.2.1.1.hQA hMid.2.2.2.1 hMid.2.1.1.hFinalA with | intro bA hbA =>
    have hbAFalse : bA = false := by
      cases hba : bA
      . rfl
      . exact absurd ((eval_eq_negInf_iff_reachVec A w).mpr (hbA.2.mp hba)) hw.2.1
    let s8 := stMid.write trResA (boolSym h3 bA)
    cases checkNoFinalProg_eval (A := B) (V := reachVec B w) (tQ := trackT.tQB) (tCur := trCurB)
        (tFinal := trackT.tFinalB) (tRes := trAcc) h5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (evalMProg_inSpace hbA.1).2 hMid.2.1.1.hHeads.2.2.1
        hMid.2.1.2.2.2.2.2.2.2.2.2.1 hMid.2.1.1.hHeads.2.2.2.2.2.2.2.1 (by omega)
        (by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hMid.2.1.1.hQB)
        (by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hMid.2.2.2.2)
        (fun j => by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hMid.2.1.1.hFinalB j) with
    | intro bB hbB =>
    have hbBTrue : bB = true := hbB.2.mpr ((eval_eq_negInf_iff_reachVec B w).mp hw.2.2)
    refine Exists.intro (s8.write trAcc (boolSym h3 bB)) (And.intro
      (EvalMProg.seq hMid.1 (EvalMProg.condTrue (evalMProg_inSpace hMid.1).2
        (by rw [hMid.2.2.1]; exact decide_eq_true rfl)
        (EvalMProg.seq hbA.1 (EvalMProg.condTrue (evalMProg_inSpace hbA.1).2
          (by have hrdA : s8.read trResA = boolSym h3 false := by
                dsimp only [s8, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self, hbAFalse]
              rw [hrdA]; rfl)
          hbB.1)))) ?_)
    have hrd : (s8.write trAcc (boolSym h3 bB)).read trAcc = boolSym h3 true := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self, hbBTrue]
    rw [hrd]; rfl
  . intro hex; cases hex with | intro stEnd hEnd =>
    dsimp only [prog] at hEnd
    cases hEnd.1 with | @seq _ _ _ stMid _ hTr hChk =>
    cases eval_cond_inv hChk with
    | inr hF =>
      have hEqW := evalMProg_det (p := .write trAcc (boolSym h3 false)) rfl hF.2
        (EvalMProg.write (evalMProg_inSpace hTr).2)
      subst hEqW
      have hrd : (stMid.write trAcc (boolSym h3 false)).read trAcc = boolSym h3 false := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      rw [hrd] at hEnd; exact False.elim (boolSym_false_ne_true h3 (of_decide_eq_true hEnd.2))
    | inl hT =>
      cases trackPairProg_sound x hTr (of_decide_eq_true hT.1) with | intro P hP =>
      cases hP with | intro w hw =>
      have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB; rw [<- hw.1] at hBnds
      cases hT.2 with | @seq _ _ _ s8' _ hChkA hC8 =>
      cases checkNoFinalProg_eval (A := P.autA) (V := reachVec P.autA w) (tQ := trackT.tQA) (tCur := trCurA)
          (tFinal := trackT.tFinalA) (tRes := trResA) h5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (evalMProg_inSpace hTr).2 hw.2.1.1.hHeads.2.1
          hw.2.1.2.2.2.2.2.2.2.1 hw.2.1.1.hHeads.2.2.2.2.1 (by omega)
          hw.2.1.1.hQA hw.2.2.1 hw.2.1.1.hFinalA with | intro bA hbA =>
      have hEq8 := evalMProg_det (checkNoFinalProg_isDet h5 _ _ _ _) hChkA hbA.1; subst hEq8
      let s8 := stMid.write trResA (boolSym h3 bA)
      cases eval_cond_inv hC8 with
      | inr hF8 =>
        have hEqW := evalMProg_det (p := .write trAcc (boolSym h3 false)) rfl hF8.2
          (EvalMProg.write (evalMProg_inSpace hbA.1).2)
        subst hEqW
        have hrd : (s8.write trAcc (boolSym h3 false)).read trAcc = boolSym h3 false := by
          dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
        rw [hrd] at hEnd; exact False.elim (boolSym_false_ne_true h3 (of_decide_eq_true hEnd.2))
      | inl hT8 =>
        have hbAFalse : bA = false := by
          have hrdA : s8.read trResA = boolSym h3 bA := by
            dsimp only [s8, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
          have h1' := of_decide_eq_true hT8.1; rw [hrdA] at h1'; exact boolSym_inj h3 h1'
        cases checkNoFinalProg_eval (A := P.autB) (V := reachVec P.autB w) (tQ := trackT.tQB) (tCur := trCurB)
            (tFinal := trackT.tFinalB) (tRes := trAcc) h5 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (evalMProg_inSpace hbA.1).2 hw.2.1.1.hHeads.2.2.1
            hw.2.1.2.2.2.2.2.2.2.2.2.1 hw.2.1.1.hHeads.2.2.2.2.2.2.2.1 (by omega)
            (by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hw.2.1.1.hQB)
            (by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hw.2.2.2)
            (fun j => by dsimp only [s8, MState.write]; rw [ite_eq_right (by decide)]; exact hw.2.1.1.hFinalB j) with
        | intro bB hbB =>
        have hEqEnd := evalMProg_det (checkNoFinalProg_isDet h5 _ _ _ _) hT8.2 hbB.1; subst hEqEnd
        have hrd : (s8.write trAcc (boolSym h3 bB)).read trAcc = boolSym h3 bB := by
          dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
        rw [hrd] at hEnd
        have hbBTrue : bB = true := boolSym_inj h3 (of_decide_eq_true hEnd.2)
        have hAne : Not (P.autA.eval w = NMax.negInf) := fun hA0 => by
          have h1' := hbA.2.mpr ((eval_eq_negInf_iff_reachVec P.autA w).mp hA0)
          rw [hbAFalse] at h1'; cases h1'
        have hBneg : P.autB.eval w = NMax.negInf := (eval_eq_negInf_iff_reachVec P.autB w).mpr (hbB.2.mp hbBTrue)
        exact Exists.intro P.sigmaSize (Exists.intro P.qASize (Exists.intro P.qBSize
          (Exists.intro P.autA (Exists.intro P.autB (And.intro hw.1 (fun hDom => hDom w hAne hBneg))))))

/-- Support inclusion `dom(A) subseteq dom(B)` for valid encoded automaton pairs lies in `PSPACE`. -/
theorem domSubLang_inPSPACE : InPSPACE DomSubLang := by
  have h1 : InPSPACE (fun x => ValidPairLang x /\ Not (NotDomSubLang x)) :=
    inPSPACE_inter validPairLang_inPSPACE (inPSPACE_compl (npspace_subset_pspace notDomSubLang_inNPSPACE))
  have hEq : (fun x => ValidPairLang x /\ Not (NotDomSubLang x)) = DomSubLang := by
    funext x; apply propext; constructor
    . intro h
      cases h.1 with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      have hDom : MaxPlusAutomaton.DomSub A B := Classical.byContradiction (fun hND =>
        h.2 (Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B (And.intro h5 hND)))))))
      exact Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B (And.intro h5 hDom)))))
    . intro h
      cases h with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      refine And.intro (Exists.intro s (Exists.intro qA (Exists.intro qB (Exists.intro A (Exists.intro B h5.1))))) ?_
      intro hND
      cases hND with | intro s' h1'' => cases h1'' with | intro qA' h2' => cases h2' with | intro qB' h3' =>
      cases h3' with | intro A' h4' => cases h4' with | intro B' h5' =>
      have heq := encodeMaxPlusPair_inj (h5.1.symm.trans h5'.1); cases heq; exact h5'.2 h5.2
  rw [<- hEq]; exact h1

end PNP.DaviaudPT25
