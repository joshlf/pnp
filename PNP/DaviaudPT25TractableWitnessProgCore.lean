/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25OmegaMatrixProgCore

/-!
# Tractable-Witness `MProg` and `PSPACE` Decider for Simplified Big-O (`Theorem 3.2`)

This module builds on `PNP.DaviaudPT25OmegaMatrixProgCore` to construct the middle-out tractable
witness `MProg` and prove `Theorem 3.2` of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (`arXiv:2304.05229v4`).

## Main Results

1. **Generator Initialization and Left/Right Multiplication Subroutines (`Sections 1-2`):**
   - `initGenProg`, `mulRightGenProg`, and `mulLeftGenProg` on `33` tapes over alphabet `5`
     within quadratic space `polyBound 5 2 x.length`.
2. **Bounded Chains, Path-Idempotency, Stabilisation, and Flattening (`Section 3`):**
   - Short-chain completeness via `inMBarAB_short_gen_chain`, `mul_ofBar_prodBar_eq_foldl`,
     `ofBar_prodBar_mul_eq_foldl_reverse`, and `nondetRepeatBounded_complete`.
3. **Witness Checker, Tractable Witness `MProg`, and `Theorem 3.2` (`Section 4`):**
   - `checkWitnessProg` (`checkWitnessProg_isDet`), `tractableWitnessProg`, soundness via
     `thm5_1_witness_iff`, and completeness via `thm5_3_tractable_iff`.
   - Combined with Savitch's theorem (`npspace_subset_pspace`), `inPSPACE_compl`, `inPSPACE_inter`,
     `validDetPairLang_inPSPACE`, and `totalBLang_inPSPACE` to establish
     `thm3_2_simplified_bigO_inPSPACE : InPSPACE SimplifiedBigOLang`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Local Utilities and Algebraic Chain Lemmas -/

private theorem boolSym_true_ne_false_loc {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

private theorem boolSym_false_ne_true_loc {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA false = boolSym hA true) :=
  fun h => boolSym_true_ne_false_loc hA h.symm

private theorem boolSym_inj_loc {alpha : Nat} (hA : 3 <= alpha) {b1 b2 : Bool}
    (h : boolSym hA b1 = boolSym hA b2) : b1 = b2 := by
  cases b1 <;> cases b2
  . rfl
  . exact False.elim (boolSym_false_ne_true_loc hA h)
  . exact False.elim (boolSym_true_ne_false_loc hA h)
  . rfl

private theorem eval_cond_inv_loc {k alpha S : Nat} {t : Fin k} {pred : Fin alpha -> Bool}
    {pT pF : MProg k alpha} {s1 s2 : MState k alpha}
    (h : EvalMProg S (.cond t pred pT pF) s1 s2) :
    (pred (s1.read t) = true /\ EvalMProg S pT s1 s2) \/
    (pred (s1.read t) = false /\ EvalMProg S pF s1 s2) := by
  cases h with | branchSym _ hb =>
  dsimp only [] at hb
  cases hp : pred (s1.read t)
  . rw [hp, ite_eq_right (by decide)] at hb; exact Or.inr (And.intro rfl hb)
  . rw [hp, ite_eq_left rfl] at hb; exact Or.inl (And.intro rfl hb)

private theorem stdParserTapes_val_loc {k : Nat} (hk : 12 <= k) (i : Fin 12) :
    ((stdParserTapes hk).idx i).val = i.val := by
  cases i with | mk v hv =>
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | n + 12 => omega

private theorem stdParserTapes_ne_of_ge_loc {k : Nat} (hk : 12 <= k) {t : Fin k} (ht : 12 <= t.val) :
    forall i : Fin 12, Not (t = (stdParserTapes hk).idx i) := fun i heq => by
  have hv := congrArg Fin.val heq; rw [stdParserTapes_val_loc hk i] at hv; omega

private theorem fin_ne_of_lt_ge {k m : Nat} {a b : Fin k} (ha : a.val < m) (hb : m <= b.val) :
    Not (a = b) := fun h => by
  have hv := congrArg Fin.val h; omega

private theorem fin_ne_of_ge_lt {k m : Nat} {a b : Fin k} (ha : m <= a.val) (hb : b.val < m) :
    Not (a = b) := fun h => by
  have hv := congrArg Fin.val h; omega

private theorem omegaBarSym_negInf_iff_loc {alpha : Nat} (hA : 5 <= alpha) (v : NMax) :
    omegaBarSym hA (NMax.bar v) = omegaSym hA .negInf <-> v = NMax.negInf := by
  change omegaSym hA (Omega.ofBar (NMax.bar v)) = omegaSym hA (Omega.ofBar .negInf) <-> v = NMax.negInf
  exact Iff.trans (Iff.intro (omegaBarSym_inj hA) (fun h => by rw [h])) (nmax_bar_eq_negInf_iff v)

private theorem omega_le_one_iff_ne_infty (x : Omega) : Omega.le x .one <-> Not (x = .infty) := by
  cases x with
  | negInf => exact Iff.intro (fun _ h => by cases h) (fun _ => trivial)
  | zero => exact Iff.intro (fun _ h => by cases h) (fun _ => trivial)
  | one => exact Iff.intro (fun _ h => by cases h) (fun _ => trivial)
  | infty => exact Iff.intro (fun h _ => h) (fun h => h rfl)

private theorem genStepBar_ofBar_eq {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (a : Fin sigmaSize) (p q : Fin qASize) (hne : Not (A.trans a p q = NMax.negInf)) :
    (genStepBar A B a p q).ofBar =
      .elem p (Omega.ofBar (NMax.bar (A.trans a p q))) q (Mat.ofBar (Mat.barNMax (B.trans a))) := by
  dsimp only [genStepBar, genStepNMax]
  cases h : A.trans a p q with
  | negInf => exact absurd h hne
  | fin n => rfl

private theorem genStepBar_eq_bot_of_negInf {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (a : Fin sigmaSize) (p q : Fin qASize) (h : A.trans a p q = NMax.negInf) :
    genStepBar A B a p q = .bot := by
  dsimp only [genStepBar, genStepNMax]; rw [h]; rfl

private theorem ofBar_prodBar_eq_foldl {qASize qBSize : Nat}
    (g0 : SemigroupElem qASize qBSize OmegaBar)
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    (prodBar g0 gs).ofBar =
      List.foldl (fun acc g => acc.mul srOmega g.ofBar) g0.ofBar gs := by
  induction gs generalizing g0 with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [prodBar, List.foldl]
    rw [ih (g0.mul srOmegaBar g), SemigroupElem.ofBar_mul]

private theorem foldl_mulR_bot {qASize qBSize : Nat}
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    List.foldl (fun acc g => acc.mul srOmega g.ofBar) (.bot : SemigroupElem qASize qBSize Omega) gs = .bot := by
  induction gs with
  | nil => rfl
  | cons g gs ih => dsimp only [List.foldl, SemigroupElem.mul]; exact ih

private theorem foldl_mulL_bot {qASize qBSize : Nat}
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    List.foldl (fun acc g => g.ofBar.mul srOmega acc) (.bot : SemigroupElem qASize qBSize Omega) gs = .bot := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [List.foldl]
    have hmul : g.ofBar.mul srOmega (.bot : SemigroupElem qASize qBSize Omega) = .bot := by
      cases g <;> rfl
    rw [hmul]; exact ih

private theorem list_take_succ_append {alpha : Type} :
    forall (xs : List alpha) (i : Nat) (hi : i < xs.length),
      xs.take (i + 1) = xs.take i ++ [xs[i]'hi]
  | [], _, hi => by cases hi
  | x :: xs, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (List.cons x) (list_take_succ_append xs i (Nat.lt_of_succ_lt_succ hi))

private theorem list_take_append_drop_loc {alpha : Type} :
    forall (n : Nat) (xs : List alpha), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (List.cons x) (list_take_append_drop_loc n xs)

private theorem list_mem_getElem {alpha : Type} :
    forall (xs : List alpha) (i : Nat) (hi : i < xs.length), MemL (xs[i]'hi) xs
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => List.mem_cons_self
  | x :: xs, i + 1, hi =>
    List.mem_cons_of_mem x (list_mem_getElem xs i (Nat.lt_of_succ_lt_succ hi))

private theorem foldl_mulR_take_ne_bot {qASize qBSize : Nat}
    {cur : SemigroupElem qASize qBSize Omega}
    {gs : List (SemigroupElem qASize qBSize OmegaBar)}
    (hnb : Not (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur gs = .bot))
    (i : Nat) :
    Not (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (gs.take i) = .bot) := by
  intro heq
  have h1 : gs = gs.take i ++ gs.drop i := (list_take_append_drop_loc i gs).symm
  rw [h1, List.foldl_append, heq, foldl_mulR_bot] at hnb
  exact hnb rfl

private theorem foldl_mulL_take_ne_bot {qASize qBSize : Nat}
    {cur : SemigroupElem qASize qBSize Omega}
    {gs : List (SemigroupElem qASize qBSize OmegaBar)}
    (hnb : Not (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur gs = .bot))
    (i : Nat) :
    Not (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (gs.take i) = .bot) := by
  intro heq
  have h1 : gs = gs.take i ++ gs.drop i := (list_take_append_drop_loc i gs).symm
  rw [h1, List.foldl_append, heq, foldl_mulL_bot] at hnb
  exact hnb rfl

private theorem tractableCore_chain {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} (ht : TractableCore A B k g) :
    exists seq : Nat -> SemigroupElem qASize qBSize Omega,
      (exists e : SemigroupElem qASize qBSize OmegaBar,
        InMBarAB A B e /\ e.IsIdempotent /\ Not (e = .bot) /\ seq 0 = e.ofBar.stab) /\
      seq k = g /\
      (forall i, i < k ->
        exists l r : Option (SemigroupElem qASize qBSize OmegaBar),
          (forall x, l = some x -> InMBarAB A B x) /\
          (forall x, r = some x -> InMBarAB A B x) /\
          (optMulBarL l (optMulBarR (seq i) r)).IsPathIdempotent /\
          seq (i + 1) = (optMulBarL l (optMulBarR (seq i) r)).flat) := by
  induction ht with
  | base e he hid hnb =>
    exact Exists.intro (fun _ => e.ofBar.stab)
      (And.intro (Exists.intro e (And.intro he (And.intro hid (And.intro hnb rfl))))
        (And.intro rfl (fun _ hi => by omega)))
  | @flatStep k0 cur0 l r _ hl hr hpid ih =>
    cases ih with | intro seq hseq =>
    let seq' : Nat -> SemigroupElem qASize qBSize Omega :=
      fun i => if i <= k0 then seq i else (optMulBarL l (optMulBarR cur0 r)).flat
    refine Exists.intro seq' (And.intro ?_ (And.intro ?_ ?_))
    . cases hseq.1 with | intro e he =>
      exact Exists.intro e (And.intro he.1 (And.intro he.2.1 (And.intro he.2.2.1
        (by dsimp only [seq']; rw [ite_eq_left (Nat.zero_le k0)]; exact he.2.2.2))))
    . dsimp only [seq']; rw [ite_eq_right (by omega)]
    . intro i hi
      by_cases hlt : i < k0
      . cases hseq.2.2 i hlt with | intro li hli => cases hli with | intro ri hri =>
        refine Exists.intro li (Exists.intro ri (And.intro hri.1 (And.intro hri.2.1 ?_)))
        dsimp only [seq']
        rw [ite_eq_left (Nat.le_of_lt hlt), ite_eq_left (by omega : i + 1 <= k0)]
        exact hri.2.2
      . have heqi : i = k0 := by omega
        subst heqi
        refine Exists.intro l (Exists.intro r (And.intro hl (And.intro hr ?_)))
        dsimp only [seq']
        rw [ite_eq_left (Nat.le_refl i), ite_eq_right (by omega), hseq.2.1]
        exact And.intro hpid rfl

private theorem polyBound_4_2_lt_5_2 (n : Nat) : polyBound 4 2 n < polyBound 5 2 n := by
  dsimp only [polyBound]
  have h1 : 1 <= (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  omega

private theorem pair_sizes_lt_S {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    (encodeMaxPlusPair A B).length < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    sigmaSize < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    qASize < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    qBSize < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    sigmaSize * (qASize * qASize) < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    sigmaSize * (qBSize * qBSize) < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    qBSize * qBSize < polyBound 5 2 (encodeMaxPlusPair A B).length /\
    qBSize * (qBSize + 1) < polyBound 5 2 (encodeMaxPlusPair A B).length := by
  have hB := encodeMaxPlusPair_length_bounds A B
  have hSdef : polyBound 5 2 (encodeMaxPlusPair A B).length =
      5 * (((encodeMaxPlusPair A B).length + 1) * ((encodeMaxPlusPair A B).length + 1)) + 5 := by
    dsimp only [polyBound]; rw [Nat.pow_succ, Nat.pow_one]
  have hsq : ((encodeMaxPlusPair A B).length + 1) * ((encodeMaxPlusPair A B).length + 1) =
      (encodeMaxPlusPair A B).length * (encodeMaxPlusPair A B).length + 2 * (encodeMaxPlusPair A B).length + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  have hqB1 : qBSize <= (encodeMaxPlusPair A B).length := by omega
  have hqB2 : qBSize * (qBSize + 1) <= (encodeMaxPlusPair A B).length * ((encodeMaxPlusPair A B).length + 1) :=
    Nat.mul_le_mul hqB1 (Nat.add_le_add_right hqB1 1)
  have hnn1 : (encodeMaxPlusPair A B).length * ((encodeMaxPlusPair A B).length + 1) <=
      ((encodeMaxPlusPair A B).length + 1) * ((encodeMaxPlusPair A B).length + 1) :=
    Nat.mul_le_mul_right ((encodeMaxPlusPair A B).length + 1) (Nat.le_succ _)
  have hqBsq : qBSize * qBSize <= qBSize * (qBSize + 1) := Nat.mul_le_mul_left qBSize (Nat.le_succ qBSize)
  rw [hSdef, hsq] at *
  refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
    (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by omega)))))))

/-! ## Section 2: `33`-Tape Tractable Witness Layout and Elementary Subroutines -/

private theorem wtH5 : 5 <= 5 := Nat.le_refl 5
private theorem wtH3 : 3 <= 5 := by omega

private def wtT : PairParserTapes 33 := stdParserTapes (k := 33) (by omega)
private def wtQA2 : Fin 33 := Fin.mk 12 (by omega)
private def wtQB2 : Fin 33 := Fin.mk 13 (by omega)
private def wtQB3 : Fin 33 := Fin.mk 14 (by omega)
private def wtW : Fin 33 := Fin.mk 15 (by omega)
private def wtCntOuter : Fin 33 := Fin.mk 16 (by omega)
private def wtStopOuter : Fin 33 := Fin.mk 17 (by omega)
private def wtCntInner : Fin 33 := Fin.mk 18 (by omega)
private def wtStopInner : Fin 33 := Fin.mk 19 (by omega)
private def wtP : Fin 33 := Fin.mk 20 (by omega)
private def wtX : Fin 33 := Fin.mk 21 (by omega)
private def wtQ : Fin 33 := Fin.mk 22 (by omega)
private def wtCurM : Fin 33 := Fin.mk 23 (by omega)
private def wtLet : Fin 33 := Fin.mk 24 (by omega)
private def wtSt : Fin 33 := Fin.mk 25 (by omega)
private def wtStepOk : Fin 33 := Fin.mk 26 (by omega)
private def wtTmp1 : Fin 33 := Fin.mk 27 (by omega)
private def wtTmp2 : Fin 33 := Fin.mk 28 (by omega)
private def wtTmp3 : Fin 33 := Fin.mk 29 (by omega)
private def wtDst : Fin 33 := Fin.mk 30 (by omega)
private def wtAlive : Fin 33 := Fin.mk 31 (by omega)
private def wtAcc : Fin 33 := Fin.mk 32 (by omega)

private structure WTBaseInv (P : MaxPlusPair) (w : Nat) (st : MState 33 5) : Prop where
  -- Parsed automaton pair representation on the parser output tapes.
  hParsed : ParsedPairTapes wtH5 wtT.tSig wtT.tQA wtT.tQB wtT.tInitA wtT.tFinalA wtT.tTransA
    wtT.tInitB wtT.tFinalB wtT.tTransB P st
  -- All non-counter tape heads (`< 16` or `>= 20`) are rewound to `0`.
  hHeadsRaw : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> st.heads t = 0
  -- Duplicate unary `qASize` tape.
  hQA2 : IsUnaryLen (st.tapes wtQA2) P.qASize
  -- First duplicate unary `qBSize` tape.
  hQB2 : IsUnaryLen (st.tapes wtQB2) P.qBSize
  -- Second duplicate unary `qBSize` tape.
  hQB3 : IsUnaryLen (st.tapes wtQB3) P.qBSize
  -- Unary counter bit-width `w = polyBound 4 2 |(A, B)|`.
  hW : IsUnaryLen (st.tapes wtW) w

private theorem WTBaseInv.hHeads {P : MaxPlusPair} {w : Nat} {st : MState 33 5}
    (hb : WTBaseInv P w st) (t : Fin 33) (ht : t.val < 16 \/ 20 <= t.val := by decide) :
    st.heads t = 0 := hb.hHeadsRaw t ht

private theorem WTBaseInv.of_pres {P : MaxPlusPair} {w : Nat} {s1 s2 : MState 33 5}
    (hb : WTBaseInv P w s1)
    (hh : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0)
    (htp : forall t : Fin 33, t.val < 16 -> s2.tapes t = s1.tapes t) :
    WTBaseInv P w s2 := by
  refine { hParsed := ?_, hHeadsRaw := hh, hQA2 := ?_, hQB2 := ?_, hQB3 := ?_, hW := ?_ }
  . refine {
      hHeads := And.intro (hh _ (by decide)) (And.intro (hh _ (by decide)) (And.intro (hh _ (by decide))
        (And.intro (hh _ (by decide)) (And.intro (hh _ (by decide)) (And.intro (hh _ (by decide))
          (And.intro (hh _ (by decide)) (And.intro (hh _ (by decide)) (hh _ (by decide))))))))),
      hSig := (by rw [htp wtT.tSig (by decide)]; exact hb.hParsed.hSig),
      hQA := (by rw [htp wtT.tQA (by decide)]; exact hb.hParsed.hQA),
      hQB := (by rw [htp wtT.tQB (by decide)]; exact hb.hParsed.hQB),
      hInitA := (fun p => by rw [htp wtT.tInitA (by decide)]; exact hb.hParsed.hInitA p),
      hFinalA := (fun q => by rw [htp wtT.tFinalA (by decide)]; exact hb.hParsed.hFinalA q),
      hTransA := (fun a p q => by rw [htp wtT.tTransA (by decide)]; exact hb.hParsed.hTransA a p q),
      hInitB := (fun i => by rw [htp wtT.tInitB (by decide)]; exact hb.hParsed.hInitB i),
      hFinalB := (fun j => by rw [htp wtT.tFinalB (by decide)]; exact hb.hParsed.hFinalB j),
      hTransB := (fun a i j => by rw [htp wtT.tTransB (by decide)]; exact hb.hParsed.hTransB a i j) }
  . rw [htp wtQA2 (by decide)]; exact hb.hQA2
  . rw [htp wtQB2 (by decide)]; exact hb.hQB2
  . rw [htp wtQB3 (by decide)]; exact hb.hQB3
  . rw [htp wtW (by decide)]; exact hb.hW

private def HasElem (P : MaxPlusPair) (st : MState 33 5)
    (g : SemigroupElem P.qASize P.qBSize Omega) : Prop :=
  match g with
  | .bot => False
  | .elem p x q M =>
      IsUnaryLen (st.tapes wtP) p.val /\
      st.read wtX = omegaSym wtH5 x /\
      IsUnaryLen (st.tapes wtQ) q.val /\
      IsOmegaMatTape wtH5 (st.tapes wtCurM) M

private theorem HasElem.of_eq {P : MaxPlusPair} {s1 s2 : MState 33 5}
    {g : SemigroupElem P.qASize P.qBSize Omega}
    (he : HasElem P s1 g)
    (hP : s2.tapes wtP = s1.tapes wtP)
    (hXh : s2.heads wtX = s1.heads wtX) (hXt : s2.tapes wtX = s1.tapes wtX)
    (hQ : s2.tapes wtQ = s1.tapes wtQ)
    (hM : s2.tapes wtCurM = s1.tapes wtCurM) :
    HasElem P s2 g := by
  cases g with
  | bot => exact he
  | elem p x q M =>
    refine And.intro (by rw [hP]; exact he.1)
      (And.intro (by dsimp only [MState.read]; rw [hXh, hXt]; exact he.2.1)
      (And.intro (by rw [hQ]; exact he.2.2.1) (by rw [hM]; exact he.2.2.2)))

private def WTValidInv (P : MaxPlusPair) (w : Nat) (st : MState 33 5) : Prop :=
  WTBaseInv P w st /\
  (st.read wtAlive = boolSym wtH3 true ->
    exists g : SemigroupElem P.qASize P.qBSize Omega,
      InMAsymAB P.autA P.autB g /\ HasElem P st g)

private theorem WTValidInv.of_indep {P : MaxPlusPair} {w : Nat} {s1 s2 : MState 33 5}
    (h : WTValidInv P w s1)
    (hh : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0)
    (htp : forall t : Fin 33, t.val < 16 \/ t = wtP \/ t = wtX \/ t = wtQ \/ t = wtCurM \/ t = wtAlive ->
      s2.tapes t = s1.tapes t) :
    WTValidInv P w s2 := by
  refine And.intro (h.1.of_pres hh (fun t ht => htp t (Or.inl ht))) (fun hal => ?_)
  have hal1 : s1.read wtAlive = boolSym wtH3 true := by
    dsimp only [MState.read] at hal |-
    rw [h.1.hHeads wtAlive, <- hh wtAlive (by decide),
        <- htp wtAlive (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    exact hal
  cases h.2 hal1 with | intro g hg =>
  exact Exists.intro g (And.intro hg.1 (hg.2.of_eq
    (htp wtP (Or.inr (Or.inl rfl)))
    ((hh wtX (by decide)).trans (h.1.hHeads wtX).symm)
    (htp wtX (Or.inr (Or.inr (Or.inl rfl))))
    (htp wtQ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (htp wtCurM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))

private def lookupTransAProg (tLet tRow tCol tVal : Fin 33) : MProg 33 5 :=
  .seq (seek3D tLet wtT.tQA tRow wtQA2 tCol wtT.tTransA)
    (.seq (copyCell wtT.tTransA tVal) (rewind wtT.tTransA))

private theorem lookupTransAProg_isDet (tLet tRow tCol tVal : Fin 33) :
    (lookupTransAProg tLet tRow tCol tVal).isDet = true := by
  dsimp only [lookupTransAProg, MProg.isDet]
  rw [seek3D_isDet, copyCell_isDet, rewind_isDet]; rfl

private theorem lookupTransAProg_eval {S w : Nat} {P : MaxPlusPair}
    {tLet tRow tCol tVal : Fin 33} {a : Fin P.sigmaSize} {p q : Fin P.qASize} {st : MState 33 5}
    (hL : 20 <= tLet.val) (hR : 20 <= tRow.val) (hC : 20 <= tCol.val) (hV : 20 <= tVal.val)
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTrS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (huL : IsUnaryLen (st.tapes tLet) a.val)
    (huR : IsUnaryLen (st.tapes tRow) p.val)
    (huC : IsUnaryLen (st.tapes tCol) q.val) :
    EvalMProg S (lookupTransAProg tLet tRow tCol tVal) st
      (st.write tVal (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))) := by
  have hIdxLt : (a.val * P.qASize + p.val) * P.qASize + q.val < P.sigmaSize * (P.qASize * P.qASize) := by
    have h1 : a.val * P.qASize + p.val < P.sigmaSize * P.qASize := by
      have h2 : (a.val + 1) * P.qASize <= P.sigmaSize * P.qASize := Nat.mul_le_mul_right P.qASize a.isLt
      rw [Nat.succ_mul] at h2; omega
    have h3 : (a.val * P.qASize + p.val + 1) * P.qASize <= (P.sigmaSize * P.qASize) * P.qASize :=
      Nat.mul_le_mul_right P.qASize h1
    rw [Nat.succ_mul, Nat.mul_assoc] at h3; omega
  have hSeek := seek3D_eval (S := S) (a := a.val) (bStride := P.qASize) (b := p.val) (cStride := P.qASize) (c := q.val)
    (tA := tLet) (tBStride := wtT.tQA) (tB := tRow) (tCStride := wtQA2) (tC := tCol) (tDst := wtT.tTransA)
    (fin_ne_of_ge_lt hL (by decide : wtT.tQA.val < 20))
    (fin_ne_of_ge_lt hL (by decide : wtQA2.val < 20))
    (fin_ne_of_ge_lt hL (by decide : wtT.tTransA.val < 20))
    (by decide) (by decide)
    (fin_ne_of_ge_lt hR (by decide : wtQA2.val < 20))
    (fin_ne_of_ge_lt hR (by decide : wtT.tTransA.val < 20))
    (by decide)
    (fin_ne_of_ge_lt hC (by decide : wtT.tTransA.val < 20))
    hsp (hb.hHeadsRaw tLet (Or.inr hL)) (hb.hHeads wtT.tQA) (hb.hHeadsRaw tRow (Or.inr hR))
    (hb.hHeads wtQA2) (hb.hHeadsRaw tCol (Or.inr hC))
    (Nat.lt_trans a.isLt hSigS) hQAS (Nat.lt_trans p.isLt hQAS) hQAS (Nat.lt_trans q.isLt hQAS)
    huL hb.hParsed.hQA huR hb.hQA2 huC
    (by rw [hb.hHeads wtT.tTransA, Nat.zero_add]; omega)
  have hCp := copyCell_eval (src := wtT.tTransA) (dst := tVal) (evalMProg_inSpace hSeek).2
  have hRew := rewind_eval (t := wtT.tTransA) (evalMProg_inSpace hCp).2
  have hRead : (st.setHead wtT.tTransA (st.heads wtT.tTransA + ((a.val * P.qASize + p.val) * P.qASize + q.val))).read
      wtT.tTransA = omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)) := by
    dsimp only [MState.read, MState.setHead]
    rw [ite_eq_left rfl, hb.hHeads wtT.tTransA, Nat.zero_add]
    exact hb.hParsed.hTransA a p q
  rw [hRead] at hCp hRew
  have hEnd : ((st.setHead wtT.tTransA (st.heads wtT.tTransA + ((a.val * P.qASize + p.val) * P.qASize + q.val))).write
      tVal (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))).setHead wtT.tTransA 0 =
      st.write tVal (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q))) := by
    have hneTV : Not (wtT.tTransA = tVal) := fin_ne_of_lt_ge (by decide : wtT.tTransA.val < 20) hV
    dsimp only [MState.setHead, MState.write]; congr 1
    . funext t'; by_cases h : t' = wtT.tTransA
      . subst h; rw [ite_eq_left rfl, hb.hHeads wtT.tTransA]
      . rw [ite_eq_right h, ite_eq_right h]
    . funext t'; by_cases h : t' = tVal
      . subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => hneTV e.symm)]
      . rw [ite_eq_right h, ite_eq_right h]
  rw [hEnd] at hRew
  exact EvalMProg.seq hSeek (EvalMProg.seq hCp hRew)

/-- Nondeterministic `MProg` initializing the current semigroup element `(p, x, q, M)` from a
    valid single-letter transition generator `genStepBar A B a p q`, setting `wtAlive = true`
    iff the chosen transition is finite. -/
def initGenProg : MProg 33 5 :=
  .seq (nondetChooseIdx wtH3 wtT.tSig wtLet wtAlive)
    (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
      (.seq (nondetChooseIdx wtH3 wtT.tQA wtP wtAlive)
        (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
          (.seq (nondetChooseIdx wtH3 wtT.tQA wtQ wtAlive)
            (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
              (.seq (lookupTransAProg wtLet wtP wtQ wtX)
                (.cond wtX (fun s => decide (Not (s = omegaSym wtH5 .negInf)))
                  (extractBTransProg wtLet wtT.tQB wtQB2 wtT.tTransB wtCurM)
                  (.write wtAlive (boolSym wtH3 false))))
              .skip))
          .skip))
      .skip)

private theorem initGenProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hb : WTBaseInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S initGenProg st stEnd) :
    WTValidInv P w stEnd /\
    (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases hev with | @seq _ _ _ s1 _ hCh1 hC1 =>
  have hS1 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
    (hb.hHeads wtT.tSig) (hb.hHeads wtLet) hSigS hb.hParsed.hSig hCh1
  have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
    by_cases h1 : t = wtT.tSig
    . subst h1; exact hS1.1
    . by_cases h2 : t = wtLet
      . subst h2; exact hS1.2.1
      . exact (hS1.2.2.1 t h1 h2).trans (hb.hHeadsRaw t ht)
  have hb1 : WTBaseInv P w s1 := hb.of_pres hh1 (fun t ht =>
    hS1.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  have h16_1 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s1.heads t = st.heads t /\ s1.tapes t = st.tapes t :=
    fun t hlo hhi => And.intro
      (hS1.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
      (hS1.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
  cases eval_cond_inv_loc hC1 with
  | inr hF1 =>
    cases hF1.2
    exact And.intro (And.intro hb1 (fun hal => False.elim (of_decide_eq_false hF1.1 hal))) h16_1
  | inl hT1 =>
    cases hS1.2.2.2.2 (of_decide_eq_true hT1.1) with | intro aVal ha =>
    let a : Fin P.sigmaSize := Fin.mk aVal ha.1
    cases hT1.2 with | @seq _ _ _ s2 _ hCh2 hC2 =>
    have hS2 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
      (hb1.hHeads wtT.tQA) (hb1.hHeads wtP) hQAS hb1.hParsed.hQA hCh2
    have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
      by_cases h1 : t = wtT.tQA
      . subst h1; exact hS2.1
      . by_cases h2 : t = wtP
        . subst h2; exact hS2.2.1
        . exact (hS2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
    have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
      hS2.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
    have h16_2 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s2.heads t = st.heads t /\ s2.tapes t = st.tapes t :=
      fun t hlo hhi => And.intro
        ((hS2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).1)
        ((hS2.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).2)
    cases eval_cond_inv_loc hC2 with
    | inr hF2 =>
      cases hF2.2
      exact And.intro (And.intro hb2 (fun hal => False.elim (of_decide_eq_false hF2.1 hal))) h16_2
    | inl hT2 =>
      cases hS2.2.2.2.2 (of_decide_eq_true hT2.1) with | intro pVal hp =>
      let p : Fin P.qASize := Fin.mk pVal hp.1
      cases hT2.2 with | @seq _ _ _ s3 _ hCh3 hC3 =>
      have hS3 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
        (hb2.hHeads wtT.tQA) (hb2.hHeads wtQ) hQAS hb2.hParsed.hQA hCh3
      have hh3 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s3.heads t = 0 := fun t ht => by
        by_cases h1 : t = wtT.tQA
        . subst h1; exact hS3.1
        . by_cases h2 : t = wtQ
          . subst h2; exact hS3.2.1
          . exact (hS3.2.2.1 t h1 h2).trans (hb2.hHeadsRaw t ht)
      have hb3 : WTBaseInv P w s3 := hb2.of_pres hh3 (fun t ht =>
        hS3.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
      have h16_3 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s3.heads t = st.heads t /\ s3.tapes t = st.tapes t :=
        fun t hlo hhi => And.intro
          ((hS3.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans (h16_2 t hlo hhi).1)
          ((hS3.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide))
            (fin_ne_of_lt_ge hhi (by decide))).trans (h16_2 t hlo hhi).2)
      cases eval_cond_inv_loc hC3 with
      | inr hF3 =>
        cases hF3.2
        exact And.intro (And.intro hb3 (fun hal => False.elim (of_decide_eq_false hF3.1 hal))) h16_3
      | inl hT3 =>
        cases hS3.2.2.2.2 (of_decide_eq_true hT3.1) with | intro qVal hq =>
        let q : Fin P.qASize := Fin.mk qVal hq.1
        cases hT3.2 with | @seq _ _ _ s4 _ hLkp hC4 =>
        have huL3 : IsUnaryLen (s3.tapes wtLet) a.val := by
          rw [hS3.2.2.2.1 wtLet (by decide) (by decide), hS2.2.2.2.1 wtLet (by decide) (by decide)]; exact ha.2
        have huP3 : IsUnaryLen (s3.tapes wtP) p.val := by
          rw [hS3.2.2.2.1 wtP (by decide) (by decide)]; exact hp.2
        have hLkpEv := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtP) (tCol := wtQ) (tVal := wtX)
          (a := a) (p := p) (q := q)
          (by decide) (by decide) (by decide) (by decide) (evalMProg_inSpace hLkp).1 hb3 hSigS hQAS hTrAS
          huL3 huP3 hq.2
        have hEq4 := evalMProg_det (lookupTransAProg_isDet _ _ _ _) hLkp hLkpEv
        subst hEq4
        have hb4 : WTBaseInv P w (s3.write wtX (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))) :=
          hb3.of_pres hb3.hHeadsRaw (fun t ht => by
            dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
        have h16_4 : forall t : Fin 33, 16 <= t.val -> t.val < 20 ->
            (s3.write wtX (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))).heads t = st.heads t /\
            (s3.write wtX (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))).tapes t = st.tapes t := fun t hlo hhi =>
          And.intro (h16_3 t hlo hhi).1 (by
            dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_3 t hlo hhi).2)
        cases eval_cond_inv_loc hC4 with
        | inr hF4 =>
          have hEqEnd := evalMProg_det (p := .write wtAlive (boolSym wtH3 false)) rfl hF4.2
            (EvalMProg.write (evalMProg_inSpace hLkp).2)
          subst hEqEnd
          refine And.intro (And.intro (hb4.of_pres hb4.hHeadsRaw (fun t ht => by
            dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))) (fun hal => ?_))
            (fun t hlo hhi => And.intro (h16_4 t hlo hhi).1 (by
              dsimp only [MState.write]
              rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_4 t hlo hhi).2))
          dsimp only [MState.read, MState.write] at hal
          rw [ite_eq_left rfl, writeTape_self] at hal
          exact False.elim (boolSym_false_ne_true_loc wtH3 hal)
        | inl hT4 =>
          have hneA : Not (P.autA.trans a p q = NMax.negInf) := by
            have h1 := of_decide_eq_true hT4.1
            dsimp only [MState.read, MState.write] at h1
            rw [ite_eq_left rfl, writeTape_self] at h1
            intro heq; exact h1 ((omegaBarSym_negInf_iff_loc wtH5 _).mpr heq)
          have hBndB : (a.val + 1) * (P.qBSize * P.qBSize) < S := by
            have hle : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
              Nat.mul_le_mul_right _ a.isLt
            omega
          cases extractBTransProg_eval (S := S) (B := P.autB) (a := a) wtH5 (by rfl)
              (evalMProg_inSpace hLkp).2 (hb4.hHeads wtLet) (hb4.hHeads wtT.tQB) (hb4.hHeads wtQB2)
              (hb4.hHeads wtT.tTransB) (hb4.hHeads wtCurM) (Nat.lt_trans a.isLt hSigS) hQBS hBndB
              (by dsimp only [MState.write]; rw [ite_eq_right (by decide)]; exact huL3)
              hb4.hParsed.hQB hb4.hQB2 hb4.hParsed.hTransB with | intro fM hfM =>
          have hEqEnd := evalMProg_det (extractBTransProg_isDet _ _ _ _ _) hT4.2 hfM.1
          subst hEqEnd
          refine And.intro (And.intro (hb4.of_pres hb4.hHeadsRaw (fun t ht => by
            dsimp only [MState.setTape]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))) (fun _ => ?_))
            (fun t hlo hhi => And.intro (h16_4 t hlo hhi).1 (by
              dsimp only [MState.setTape]
              rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_4 t hlo hhi).2))
          refine Exists.intro (genStepBar P.autA P.autB a p q).ofBar (And.intro (InMAsymAB.gen a p q) ?_)
          rw [genStepBar_ofBar_eq P.autA P.autB a p q hneA]
          refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
          . dsimp only [MState.setTape, MState.write]
            rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact huP3
          . dsimp only [MState.read, MState.setTape, MState.write]
            rw [ite_eq_right (by decide), ite_eq_left rfl, writeTape_self]; rfl
          . dsimp only [MState.setTape, MState.write]
            rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hq.2
          . dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2

private theorem initGenProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (a : Fin P.sigmaSize) (p q : Fin P.qASize) (hne : Not (P.autA.trans a p q = NMax.negInf)) :
    exists stEnd : MState 33 5,
      EvalMProg S initGenProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (genStepBar P.autA P.autB a p q).ofBar /\
      (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases nondetChooseIdx_complete (S := S) (tLim := wtT.tSig) (tDst := wtLet) (tOk := wtAlive) (i := a.val)
      wtH3 (by decide) (by decide) (by decide)
      hsp (hb.hHeads wtT.tSig) (hb.hHeads wtLet) hSigS hb.hParsed.hSig a.isLt with | intro s1 hs1 =>
  have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
    by_cases h1 : t = wtT.tSig
    . subst h1; exact hs1.2.2.2.1
    . by_cases h2 : t = wtLet
      . subst h2; exact hs1.2.2.2.2.1
      . exact (hs1.2.2.2.2.2.1 t h1 h2).trans (hb.hHeadsRaw t ht)
  have hb1 : WTBaseInv P w s1 := hb.of_pres hh1 (fun t ht =>
    hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  cases nondetChooseIdx_complete (S := S) (tLim := wtT.tQA) (tDst := wtP) (tOk := wtAlive) (i := p.val)
      wtH3 (by decide) (by decide) (by decide)
      (evalMProg_inSpace hs1.1).2 (hb1.hHeads wtT.tQA) (hb1.hHeads wtP)
      hQAS hb1.hParsed.hQA p.isLt with | intro s2 hs2 =>
  have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
    by_cases h1 : t = wtT.tQA
    . subst h1; exact hs2.2.2.2.1
    . by_cases h2 : t = wtP
      . subst h2; exact hs2.2.2.2.2.1
      . exact (hs2.2.2.2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
  have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
    hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  cases nondetChooseIdx_complete (S := S) (tLim := wtT.tQA) (tDst := wtQ) (tOk := wtAlive) (i := q.val)
      wtH3 (by decide) (by decide) (by decide)
      (evalMProg_inSpace hs2.1).2 (hb2.hHeads wtT.tQA) (hb2.hHeads wtQ)
      hQAS hb2.hParsed.hQA q.isLt with | intro s3 hs3 =>
  have hh3 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s3.heads t = 0 := fun t ht => by
    by_cases h1 : t = wtT.tQA
    . subst h1; exact hs3.2.2.2.1
    . by_cases h2 : t = wtQ
      . subst h2; exact hs3.2.2.2.2.1
      . exact (hs3.2.2.2.2.2.1 t h1 h2).trans (hb2.hHeadsRaw t ht)
  have hb3 : WTBaseInv P w s3 := hb2.of_pres hh3 (fun t ht =>
    hs3.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  have huL3 : IsUnaryLen (s3.tapes wtLet) a.val := by
    rw [hs3.2.2.2.2.2.2 wtLet (by decide) (by decide), hs2.2.2.2.2.2.2 wtLet (by decide) (by decide)]; exact hs1.2.2.1
  have huP3 : IsUnaryLen (s3.tapes wtP) p.val := by
    rw [hs3.2.2.2.2.2.2 wtP (by decide) (by decide)]; exact hs2.2.2.1
  have hLkp := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtP) (tCol := wtQ) (tVal := wtX)
    (a := a) (p := p) (q := q)
    (by decide) (by decide) (by decide) (by decide) (evalMProg_inSpace hs3.1).2 hb3 hSigS hQAS hTrAS
    huL3 huP3 hs3.2.2.1
  let s4 := s3.write wtX (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p q)))
  have hb4 : WTBaseInv P w s4 := hb3.of_pres hb3.hHeadsRaw (fun t ht => by
    dsimp only [s4, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
  have hBndB : (a.val + 1) * (P.qBSize * P.qBSize) < S := by
    have hle : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
      Nat.mul_le_mul_right _ a.isLt
    omega
  cases extractBTransProg_eval (S := S) (B := P.autB) (a := a) wtH5 (by rfl)
      (evalMProg_inSpace hLkp).2 (hb4.hHeads wtLet) (hb4.hHeads wtT.tQB) (hb4.hHeads wtQB2)
      (hb4.hHeads wtT.tTransB) (hb4.hHeads wtCurM) (Nat.lt_trans a.isLt hSigS) hQBS hBndB
      (by dsimp only [s4, MState.write]; rw [ite_eq_right (by decide)]; exact huL3)
      hb4.hParsed.hQB hb4.hQB2 hb4.hParsed.hTransB with | intro fM hfM =>
  have hneSym : Not (s4.read wtX = omegaSym wtH5 .negInf) := by
    dsimp only [s4, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    intro heq; exact hne ((omegaBarSym_negInf_iff_loc wtH5 _).mp heq)
  have hFull : EvalMProg S initGenProg st (s4.setTape wtCurM fM) :=
    EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2 (by rw [hs1.2.1]; rfl)
      (EvalMProg.seq hs2.1 (EvalMProg.condTrue (evalMProg_inSpace hs2.1).2 (by rw [hs2.2.1]; rfl)
        (EvalMProg.seq hs3.1 (EvalMProg.condTrue (evalMProg_inSpace hs3.1).2 (by rw [hs3.2.1]; rfl)
          (EvalMProg.seq hLkp (EvalMProg.condTrue (evalMProg_inSpace hLkp).2 (decide_eq_true hneSym) hfM.1)))))))
  refine Exists.intro (s4.setTape wtCurM fM) (And.intro hFull (And.intro
    (hb4.of_pres hb4.hHeadsRaw (fun t ht => by
      dsimp only [MState.setTape]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
    (And.intro ?_ (And.intro ?_ ?_))))
  . dsimp only [MState.read, MState.setTape, s4, MState.write]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hs3.2.1
  . rw [genStepBar_ofBar_eq P.autA P.autB a p q hne]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . dsimp only [MState.setTape, s4, MState.write]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact huP3
    . dsimp only [MState.read, MState.setTape, s4, MState.write]
      rw [ite_eq_right (by decide), ite_eq_left rfl, writeTape_self]; rfl
    . dsimp only [MState.setTape, s4, MState.write]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hs3.2.2.1
    . dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2
  . intro t hlo hhi
    refine And.intro ?_ ?_
    . dsimp only [MState.setTape, s4, MState.write]
      exact (hs3.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans
        ((hs2.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans
          (hs1.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))))
    . dsimp only [MState.setTape, s4, MState.write]
      rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide)), ite_eq_right (fin_ne_of_lt_ge hhi (by decide)),
          hs3.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)),
          hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)),
          hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]

private def mulRightUpdateProg : MProg 33 5 :=
  .seq (combineCell wtStepOk wtX (fun y x => omegaAddSym wtH5 x y))
    (.seq (writeBaseZero wtH3 wtSt wtQ)
      (.seq (extractBTransProg wtLet wtT.tQB wtQB2 wtT.tTransB wtTmp1)
        (.seq (matMulOmegaProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtDst)
              (copyMatProg wtT.tQB wtQB2 wtDst wtCurM))))

private theorem mulRightUpdateProg_isDet : mulRightUpdateProg.isDet = true := by
  dsimp only [mulRightUpdateProg, MProg.isDet]
  rw [combineCell_isDet, writeBaseZero_isDet, extractBTransProg_isDet, matMulOmegaProg_isDet, copyMatProg_isDet]; rfl

private theorem mulRightUpdateProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p q r : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize} {a : Fin P.sigmaSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S) (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hHas : HasElem P st (.elem p x q M))
    (huL : IsUnaryLen (st.tapes wtLet) a.val) (huR : IsUnaryLen (st.tapes wtSt) r.val)
    (hStOk : st.read wtStepOk = omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r)))
    (hneA : Not (P.autA.trans a q r = NMax.negInf)) :
    exists stEnd : MState 33 5,
      EvalMProg S mulRightUpdateProg st stEnd /\
      WTBaseInv P w stEnd /\
      HasElem P stEnd ((SemigroupElem.elem p x q M).mul srOmega (genStepBar P.autA P.autB a q r).ofBar) /\
      stEnd.heads = st.heads /\
      (forall t : Fin 33, Not (t = wtX) -> Not (t = wtQ) -> Not (t = wtCurM) ->
        Not (t = wtTmp1) -> Not (t = wtDst) -> stEnd.tapes t = st.tapes t) := by
  have h1 := combineCell_eval (src := wtStepOk) (dst := wtX) (f := fun y x => omegaAddSym wtH5 x y) hsp
  let yOm : Omega := Omega.ofBar (NMax.bar (P.autA.trans a q r))
  have hX1 : omegaAddSym wtH5 (st.read wtX) (st.read wtStepOk) = omegaSym wtH5 (Omega.add x yOm) := by
    rw [hHas.2.1, hStOk]; exact omegaAddSym_spec wtH5 x yOm
  rw [hX1] at h1
  let s1 := st.write wtX (omegaSym wtH5 (Omega.add x yOm))
  have h2 := writeBaseZero_eval wtH3 (tLen := wtSt) (tDst := wtQ) (by decide)
    (evalMProg_inSpace h1).2 (hb.hHeads wtSt) (hb.hHeads wtQ) (Nat.lt_trans r.isLt hQAS)
    (by dsimp only [s1, MState.write]; rw [ite_eq_right (by decide)]; exact huR)
  let fQ : Nat -> Fin 5 := fun i =>
    if i < r.val then Fin.mk 1 (by omega) else if i = r.val then Fin.mk 0 (by omega) else s1.tapes wtQ i
  let s2 := s1.setTape wtQ fQ
  have huQ2 : IsUnaryLen fQ r.val := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (s1.tapes wtQ)).1.toUnaryLen
  have hBndB : (a.val + 1) * (P.qBSize * P.qBSize) < S := by
    have hle : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
      Nat.mul_le_mul_right _ a.isLt
    omega
  cases extractBTransProg_eval (S := S) (B := P.autB) (a := a) wtH5 (by rfl)
      (evalMProg_inSpace h2).2 (hb.hHeads wtLet) (hb.hHeads wtT.tQB) (hb.hHeads wtQB2)
      (hb.hHeads wtT.tTransB) (hb.hHeads wtTmp1) (Nat.lt_trans a.isLt hSigS) hQBS hBndB
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact huL)
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hParsed.hQB)
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB2)
      (fun c i j => by
        dsimp only [s2, s1, MState.setTape, MState.write]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact hb.hParsed.hTransB c i j) with | intro fT1 hfT1 =>
  let s3 := s2.setTape wtTmp1 fT1
  cases matMulOmegaProg_eval (S := S) (A := M) (B := Mat.ofBar (Mat.barNMax (P.autB.trans a))) wtH5 (by rfl)
      (evalMProg_inSpace hfT1.1).2 (hb.hHeads wtT.tQB) (hb.hHeads wtQB2) (hb.hHeads wtQB3)
      (hb.hHeads wtCurM) (hb.hHeads wtTmp1) (hb.hHeads wtDst) hQBS hQB2S
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hParsed.hQB)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB2)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB3)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hHas.2.2.2)
      (by dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hfT1.2) with | intro fD hfD =>
  let s4 := s3.setTape wtDst fD
  cases copyMatProg_eval_mat wtH5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace hfD.1).2 (hb.hHeads wtT.tQB) (hb.hHeads wtQB2) (hb.hHeads wtDst) (hb.hHeads wtCurM)
      hQBS hQB2S
      (by dsimp only [s4, s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
          exact hb.hParsed.hQB)
      (by dsimp only [s4, s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
          exact hb.hQB2)
      (by dsimp only [s4, MState.setTape]; rw [ite_eq_left rfl]; exact hfD.2) with | intro fM hfM =>
  let s5 := s4.setTape wtCurM fM
  have htp5 : forall t : Fin 33, Not (t = wtX) -> Not (t = wtQ) -> Not (t = wtCurM) ->
      Not (t = wtTmp1) -> Not (t = wtDst) -> s5.tapes t = st.tapes t := fun t hX hQ hM hT hD => by
    dsimp only [s5, s4, s3, s2, s1, MState.setTape, MState.write]
    rw [ite_eq_right hM, ite_eq_right hD, ite_eq_right hT, ite_eq_right hQ, ite_eq_right hX]
  refine Exists.intro s5 (And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq hfT1.1
    (EvalMProg.seq hfD.1 hfM.1)))) (And.intro
    (hb.of_pres hb.hHeadsRaw (fun t ht => htp5 t (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))))
    (And.intro ?_ (And.intro rfl htp5))))
  rw [genStepBar_ofBar_eq P.autA P.autB a q r hneA]
  dsimp only [SemigroupElem.mul]; rw [ite_eq_left rfl]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [htp5 wtP (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hHas.1
  . dsimp only [MState.read, s5, s4, s3, s2, s1, MState.setTape, MState.write]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl, writeTape_self]; rfl
  . dsimp only [s5, s4, s3, s2, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact huQ2
  . dsimp only [s5, MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2

/-- Nondeterministic `MProg` right-multiplying the current semigroup element `(p, x, q, M)` by a
    chosen single-letter generator `genStepBar A B a q r`, clearing `wtAlive` on failure. -/
def mulRightGenProg : MProg 33 5 :=
  .cond wtAlive (fun s => decide (s = boolSym wtH3 true))
    (.seq (nondetChooseIdx wtH3 wtT.tSig wtLet wtAlive)
      (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
        (.seq (nondetChooseIdx wtH3 wtT.tQA wtSt wtAlive)
          (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
            (.seq (lookupTransAProg wtLet wtQ wtSt wtStepOk)
              (.cond wtStepOk (fun s => decide (Not (s = omegaSym wtH5 .negInf)))
                mulRightUpdateProg
                (.write wtAlive (boolSym wtH3 false))))
            .skip))
        .skip))
    .skip

private theorem mulRightGenProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S mulRightGenProg st stEnd) :
    WTValidInv P w stEnd /\
    (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases eval_cond_inv_loc hev with
  | inr hF0 =>
    cases hF0.2
    exact And.intro hv (fun _ _ _ => And.intro rfl rfl)
  | inl hT0 =>
    cases hv.2 (of_decide_eq_true hT0.1) with | intro cur hCur =>
    cases cur with
    | bot => cases hCur.2
    | elem p x q M =>
      cases hT0.2 with | @seq _ _ _ s1 _ hCh1 hC1 =>
      have hS1 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
        (hv.1.hHeads wtT.tSig) (hv.1.hHeads wtLet) hSigS hv.1.hParsed.hSig hCh1
      have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
        by_cases h1 : t = wtT.tSig
        . subst h1; exact hS1.1
        . by_cases h2 : t = wtLet
          . subst h2; exact hS1.2.1
          . exact (hS1.2.2.1 t h1 h2).trans (hv.1.hHeadsRaw t ht)
      have hb1 : WTBaseInv P w s1 := hv.1.of_pres hh1 (fun t ht =>
        hS1.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
      have h16_1 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s1.heads t = st.heads t /\ s1.tapes t = st.tapes t :=
        fun t hlo hhi => And.intro
          (hS1.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
          (hS1.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
      cases eval_cond_inv_loc hC1 with
      | inr hF1 =>
        cases hF1.2
        exact And.intro (And.intro hb1 (fun hal => False.elim (of_decide_eq_false hF1.1 hal))) h16_1
      | inl hT1 =>
        cases hS1.2.2.2.2 (of_decide_eq_true hT1.1) with | intro aVal ha =>
        let a : Fin P.sigmaSize := Fin.mk aVal ha.1
        cases hT1.2 with | @seq _ _ _ s2 _ hCh2 hC2 =>
        have hS2 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
          (hb1.hHeads wtT.tQA) (hb1.hHeads wtSt) hQAS hb1.hParsed.hQA hCh2
        have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
          by_cases h1 : t = wtT.tQA
          . subst h1; exact hS2.1
          . by_cases h2 : t = wtSt
            . subst h2; exact hS2.2.1
            . exact (hS2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
        have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
          hS2.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
        have h16_2 : forall t : Fin 33, 16 <= t.val -> t.val < 20 ->
            s2.heads t = st.heads t /\ s2.tapes t = st.tapes t :=
          fun t hlo hhi => And.intro
            ((hS2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide))
              (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).1)
            ((hS2.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).2)
        cases eval_cond_inv_loc hC2 with
        | inr hF2 =>
          cases hF2.2
          exact And.intro (And.intro hb2 (fun hal => False.elim (of_decide_eq_false hF2.1 hal))) h16_2
        | inl hT2 =>
          cases hS2.2.2.2.2 (of_decide_eq_true hT2.1) with | intro rVal hr =>
          let r : Fin P.qASize := Fin.mk rVal hr.1
          cases hT2.2 with | @seq _ _ _ s3 _ hLkp hC3 =>
          have huL2 : IsUnaryLen (s2.tapes wtLet) a.val := by
            rw [hS2.2.2.2.1 wtLet (by decide) (by decide)]; exact ha.2
          have hHas2 : HasElem P s2 (.elem p x q M) := hCur.2.of_eq
            ((hS2.2.2.2.1 wtP (by decide) (by decide)).trans (hS1.2.2.2.1 wtP (by decide) (by decide)))
            ((hb2.hHeads wtX).trans (hv.1.hHeads wtX).symm)
            ((hS2.2.2.2.1 wtX (by decide) (by decide)).trans (hS1.2.2.2.1 wtX (by decide) (by decide)))
            ((hS2.2.2.2.1 wtQ (by decide) (by decide)).trans (hS1.2.2.2.1 wtQ (by decide) (by decide)))
            ((hS2.2.2.2.1 wtCurM (by decide) (by decide)).trans (hS1.2.2.2.1 wtCurM (by decide) (by decide)))
          have hLkpEv := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtQ) (tCol := wtSt)
            (tVal := wtStepOk) (a := a) (p := q) (q := r) (by decide) (by decide) (by decide) (by decide)
            (evalMProg_inSpace hLkp).1 hb2 hSigS hQAS hTrAS huL2 hHas2.2.2.1 hr.2
          have hEq3 := evalMProg_det (lookupTransAProg_isDet _ _ _ _) hLkp hLkpEv
          subst hEq3
          have hb3 : WTBaseInv P w (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r)))) :=
            hb2.of_pres hb2.hHeadsRaw (fun t ht => by
              dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
          have h16_3 : forall t : Fin 33, 16 <= t.val -> t.val < 20 ->
              (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r)))).heads t = st.heads t /\
              (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r)))).tapes t = st.tapes t :=
            fun t hlo hhi => And.intro (h16_2 t hlo hhi).1 (by
              dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_2 t hlo hhi).2)
          cases eval_cond_inv_loc hC3 with
          | inr hF3 =>
            have hEqEnd := evalMProg_det (p := .write wtAlive (boolSym wtH3 false)) rfl hF3.2
              (EvalMProg.write (evalMProg_inSpace hLkp).2)
            subst hEqEnd
            refine And.intro (And.intro (hb3.of_pres hb3.hHeadsRaw (fun t ht => by
              dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))) (fun hal => ?_))
              (fun t hlo hhi => And.intro (h16_3 t hlo hhi).1 (by
                dsimp only [MState.write]
                rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_3 t hlo hhi).2))
            dsimp only [MState.read, MState.write] at hal
            rw [ite_eq_left rfl, writeTape_self] at hal
            exact False.elim (boolSym_false_ne_true_loc wtH3 hal)
          | inl hT3 =>
            have hneA : Not (P.autA.trans a q r = NMax.negInf) := by
              have h1 := of_decide_eq_true hT3.1
              dsimp only [MState.read, MState.write] at h1
              rw [ite_eq_left rfl, writeTape_self] at h1
              intro heq; exact h1 ((omegaBarSym_negInf_iff_loc wtH5 _).mpr heq)
            have hHas3 : HasElem P (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r))))
                (.elem p x q M) := hHas2.of_eq
              (by dsimp only [MState.write]; exact ite_eq_right (by decide)) rfl
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
            cases mulRightUpdateProg_eval (S := S) (a := a) (r := r) (evalMProg_inSpace hLkp).2 hb3
                hSigS hQAS hQBS hQB2S hTrBS hHas3
                (by dsimp only [MState.write]; rw [ite_eq_right (by decide)]; exact huL2)
                (by dsimp only [MState.write]; rw [ite_eq_right (by decide)]; exact hr.2)
                (by dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self])
                hneA with | intro sEnd hsEnd =>
            have hEqEnd := evalMProg_det mulRightUpdateProg_isDet hT3.2 hsEnd.1
            subst hEqEnd
            refine And.intro (And.intro hsEnd.2.1 (fun _ =>
              Exists.intro _ (And.intro (InMAsymAB.mul hCur.1 (InMAsymAB.gen a q r)) hsEnd.2.2.1)))
              (fun t hlo hhi => And.intro ((congrFun hsEnd.2.2.2.1 t).trans (h16_3 t hlo hhi).1)
                ((hsEnd.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide))
                  (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
                  (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans (h16_3 t hlo hhi).2))

private theorem mulRightGenProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega} {g : SemigroupElem P.qASize P.qBSize OmegaBar}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hg : IsGenBar P.autA P.autB g) (hnb : Not (cur.mul srOmega g.ofBar = .bot))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulRightGenProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (cur.mul srOmega g.ofBar) /\
      (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases cur with
  | bot => cases hHas
  | elem p x q M =>
    cases hg with | intro a h1 => cases h1 with | intro p' h2 => cases h2 with | intro r hEq =>
    subst hEq
    have hneA : Not (P.autA.trans a p' r = NMax.negInf) := by
      intro h0; rw [genStepBar_eq_bot_of_negInf P.autA P.autB a p' r h0] at hnb; exact hnb rfl
    have hqp : q = p' := by
      rw [genStepBar_ofBar_eq P.autA P.autB a p' r hneA] at hnb
      dsimp only [SemigroupElem.mul] at hnb
      by_cases h : q = p'
      . exact h
      . rw [ite_eq_right h] at hnb; exact absurd rfl hnb
    subst hqp
    cases nondetChooseIdx_complete (S := S) (tLim := wtT.tSig) (tDst := wtLet) (tOk := wtAlive) (i := a.val)
        wtH3 (by decide) (by decide) (by decide) hsp (hb.hHeads wtT.tSig) (hb.hHeads wtLet)
        hSigS hb.hParsed.hSig a.isLt with | intro s1 hs1 =>
    have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
      by_cases h1 : t = wtT.tSig
      . subst h1; exact hs1.2.2.2.1
      . by_cases h2 : t = wtLet
        . subst h2; exact hs1.2.2.2.2.1
        . exact (hs1.2.2.2.2.2.1 t h1 h2).trans (hb.hHeadsRaw t ht)
    have hb1 : WTBaseInv P w s1 := hb.of_pres hh1 (fun t ht =>
      hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
    cases nondetChooseIdx_complete (S := S) (tLim := wtT.tQA) (tDst := wtSt) (tOk := wtAlive) (i := r.val)
        wtH3 (by decide) (by decide) (by decide) (evalMProg_inSpace hs1.1).2 (hb1.hHeads wtT.tQA) (hb1.hHeads wtSt)
        hQAS hb1.hParsed.hQA r.isLt with | intro s2 hs2 =>
    have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
      by_cases h1 : t = wtT.tQA
      . subst h1; exact hs2.2.2.2.1
      . by_cases h2 : t = wtSt
        . subst h2; exact hs2.2.2.2.2.1
        . exact (hs2.2.2.2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
    have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
      hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
    have huL2 : IsUnaryLen (s2.tapes wtLet) a.val := by
      rw [hs2.2.2.2.2.2.2 wtLet (by decide) (by decide)]; exact hs1.2.2.1
    have hHas2 : HasElem P s2 (.elem p x q M) := hHas.of_eq
      ((hs2.2.2.2.2.2.2 wtP (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtP (by decide) (by decide)))
      ((hb2.hHeads wtX).trans (hb.hHeads wtX).symm)
      ((hs2.2.2.2.2.2.2 wtX (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtX (by decide) (by decide)))
      ((hs2.2.2.2.2.2.2 wtQ (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtQ (by decide) (by decide)))
      ((hs2.2.2.2.2.2.2 wtCurM (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtCurM (by decide) (by decide)))
    have hLkp := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtQ) (tCol := wtSt) (tVal := wtStepOk)
      (a := a) (p := q) (q := r) (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace hs2.1).2 hb2 hSigS hQAS hTrAS huL2 hHas2.2.2.1 hs2.2.2.1
    let s3 := s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a q r)))
    have hb3 : WTBaseInv P w s3 := hb2.of_pres hb2.hHeadsRaw (fun t ht => by
      dsimp only [s3, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
    have hHas3 : HasElem P s3 (.elem p x q M) := hHas2.of_eq
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide)) rfl
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
    have hneSym : Not (s3.read wtStepOk = omegaSym wtH5 .negInf) := by
      dsimp only [s3, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      intro heq; exact hneA ((omegaBarSym_negInf_iff_loc wtH5 _).mp heq)
    cases mulRightUpdateProg_eval (S := S) (a := a) (r := r) (evalMProg_inSpace hLkp).2 hb3
        hSigS hQAS hQBS hQB2S hTrBS hHas3
        (by dsimp only [s3, MState.write]; rw [ite_eq_right (by decide)]; exact huL2)
        (by dsimp only [s3, MState.write]; rw [ite_eq_right (by decide)]; exact hs2.2.2.1)
        (by dsimp only [s3, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self])
        hneA with | intro sEnd hsEnd =>
    have hFull : EvalMProg S mulRightGenProg st sEnd :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2 (by rw [hs1.2.1]; rfl)
          (EvalMProg.seq hs2.1 (EvalMProg.condTrue (evalMProg_inSpace hs2.1).2 (by rw [hs2.2.1]; rfl)
            (EvalMProg.seq hLkp (EvalMProg.condTrue (evalMProg_inSpace hLkp).2
              (decide_eq_true hneSym) hsEnd.1))))))
    refine Exists.intro sEnd (And.intro hFull (And.intro hsEnd.2.1 (And.intro ?_ (And.intro hsEnd.2.2.1 ?_))))
    . dsimp only [MState.read]
      rw [hsEnd.2.1.hHeads wtAlive, hsEnd.2.2.2.2 wtAlive (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [s3, MState.write]; rw [ite_eq_right (by decide), <- hb2.hHeads wtAlive]; exact hs2.2.1
    . intro t hlo hhi
      refine And.intro ?_ ?_
      . rw [congrFun hsEnd.2.2.2.1 t]
        exact (hs2.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans
          (hs1.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
      . rw [hsEnd.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]
        dsimp only [s3, MState.write]
        rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide)),
            hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)),
            hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]

private def mulLeftUpdateProg : MProg 33 5 :=
  .seq (combineCell wtStepOk wtX (fun y x => omegaAddSym wtH5 y x))
    (.seq (writeBaseZero wtH3 wtSt wtP)
      (.seq (extractBTransProg wtLet wtT.tQB wtQB2 wtT.tTransB wtTmp1)
        (.seq (matMulOmegaProg wtH5 wtT.tQB wtQB2 wtQB3 wtTmp1 wtCurM wtDst)
              (copyMatProg wtT.tQB wtQB2 wtDst wtCurM))))

private theorem mulLeftUpdateProg_isDet : mulLeftUpdateProg.isDet = true := by
  dsimp only [mulLeftUpdateProg, MProg.isDet]
  rw [combineCell_isDet, writeBaseZero_isDet, extractBTransProg_isDet, matMulOmegaProg_isDet, copyMatProg_isDet]; rfl

private theorem mulLeftUpdateProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p' p q : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize} {a : Fin P.sigmaSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S) (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hHas : HasElem P st (.elem p x q M))
    (huL : IsUnaryLen (st.tapes wtLet) a.val) (huP' : IsUnaryLen (st.tapes wtSt) p'.val)
    (hStOk : st.read wtStepOk = omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p)))
    (hneA : Not (P.autA.trans a p' p = NMax.negInf)) :
    exists stEnd : MState 33 5,
      EvalMProg S mulLeftUpdateProg st stEnd /\
      WTBaseInv P w stEnd /\
      HasElem P stEnd ((genStepBar P.autA P.autB a p' p).ofBar.mul srOmega (.elem p x q M)) /\
      stEnd.heads = st.heads /\
      (forall t : Fin 33, Not (t = wtX) -> Not (t = wtP) -> Not (t = wtCurM) ->
        Not (t = wtTmp1) -> Not (t = wtDst) -> stEnd.tapes t = st.tapes t) := by
  have h1 := combineCell_eval (src := wtStepOk) (dst := wtX) (f := fun y x => omegaAddSym wtH5 y x) hsp
  let yOm : Omega := Omega.ofBar (NMax.bar (P.autA.trans a p' p))
  have hX1 : omegaAddSym wtH5 (st.read wtStepOk) (st.read wtX) = omegaSym wtH5 (Omega.add yOm x) := by
    rw [hHas.2.1, hStOk]; exact omegaAddSym_spec wtH5 yOm x
  rw [hX1] at h1
  let s1 := st.write wtX (omegaSym wtH5 (Omega.add yOm x))
  have h2 := writeBaseZero_eval wtH3 (tLen := wtSt) (tDst := wtP) (by decide)
    (evalMProg_inSpace h1).2 (hb.hHeads wtSt) (hb.hHeads wtP) (Nat.lt_trans p'.isLt hQAS)
    (by dsimp only [s1, MState.write]; rw [ite_eq_right (by decide)]; exact huP')
  let fP : Nat -> Fin 5 := fun i =>
    if i < p'.val then Fin.mk 1 (by omega) else if i = p'.val then Fin.mk 0 (by omega) else s1.tapes wtP i
  let s2 := s1.setTape wtP fP
  have huP2 : IsUnaryLen fP p'.val := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (s1.tapes wtP)).1.toUnaryLen
  have hBndB : (a.val + 1) * (P.qBSize * P.qBSize) < S := by
    have hle : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
      Nat.mul_le_mul_right _ a.isLt
    omega
  cases extractBTransProg_eval (S := S) (B := P.autB) (a := a) wtH5 (by rfl)
      (evalMProg_inSpace h2).2 (hb.hHeads wtLet) (hb.hHeads wtT.tQB) (hb.hHeads wtQB2)
      (hb.hHeads wtT.tTransB) (hb.hHeads wtTmp1) (Nat.lt_trans a.isLt hSigS) hQBS hBndB
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact huL)
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hParsed.hQB)
      (by dsimp only [s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB2)
      (fun c i j => by
        dsimp only [s2, s1, MState.setTape, MState.write]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact hb.hParsed.hTransB c i j) with | intro fT1 hfT1 =>
  let s3 := s2.setTape wtTmp1 fT1
  cases matMulOmegaProg_eval (S := S) (A := Mat.ofBar (Mat.barNMax (P.autB.trans a))) (B := M) wtH5 (by rfl)
      (evalMProg_inSpace hfT1.1).2 (hb.hHeads wtT.tQB) (hb.hHeads wtQB2) (hb.hHeads wtQB3)
      (hb.hHeads wtTmp1) (hb.hHeads wtCurM) (hb.hHeads wtDst) hQBS hQB2S
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hParsed.hQB)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB2)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB3)
      (by dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hfT1.2)
      (by dsimp only [s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hHas.2.2.2) with
  | intro fD hfD =>
  let s4 := s3.setTape wtDst fD
  cases copyMatProg_eval_mat wtH5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace hfD.1).2 (hb.hHeads wtT.tQB) (hb.hHeads wtQB2) (hb.hHeads wtDst) (hb.hHeads wtCurM)
      hQBS hQB2S
      (by dsimp only [s4, s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
          exact hb.hParsed.hQB)
      (by dsimp only [s4, s3, s2, s1, MState.setTape, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
          exact hb.hQB2)
      (by dsimp only [s4, MState.setTape]; rw [ite_eq_left rfl]; exact hfD.2) with | intro fM hfM =>
  let s5 := s4.setTape wtCurM fM
  have htp5 : forall t : Fin 33, Not (t = wtX) -> Not (t = wtP) -> Not (t = wtCurM) ->
      Not (t = wtTmp1) -> Not (t = wtDst) -> s5.tapes t = st.tapes t := fun t hX hP hM hT hD => by
    dsimp only [s5, s4, s3, s2, s1, MState.setTape, MState.write]
    rw [ite_eq_right hM, ite_eq_right hD, ite_eq_right hT, ite_eq_right hP, ite_eq_right hX]
  refine Exists.intro s5 (And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq hfT1.1
    (EvalMProg.seq hfD.1 hfM.1)))) (And.intro
    (hb.of_pres hb.hHeadsRaw (fun t ht => htp5 t (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))))
    (And.intro ?_ (And.intro rfl htp5))))
  rw [genStepBar_ofBar_eq P.autA P.autB a p' p hneA]
  dsimp only [SemigroupElem.mul]; rw [ite_eq_left rfl]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . dsimp only [s5, s4, s3, s2, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact huP2
  . dsimp only [MState.read, s5, s4, s3, s2, s1, MState.setTape, MState.write]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl, writeTape_self]; rfl
  . rw [htp5 wtQ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hHas.2.2.1
  . dsimp only [s5, MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2

/-- Nondeterministic `MProg` left-multiplying the current semigroup element `(p, x, q, M)` by a
    chosen single-letter generator `genStepBar A B a p' p`, clearing `wtAlive` on failure. -/
def mulLeftGenProg : MProg 33 5 :=
  .cond wtAlive (fun s => decide (s = boolSym wtH3 true))
    (.seq (nondetChooseIdx wtH3 wtT.tSig wtLet wtAlive)
      (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
        (.seq (nondetChooseIdx wtH3 wtT.tQA wtSt wtAlive)
          (.cond wtAlive (fun s => decide (s = boolSym wtH3 true))
            (.seq (lookupTransAProg wtLet wtSt wtP wtStepOk)
              (.cond wtStepOk (fun s => decide (Not (s = omegaSym wtH5 .negInf)))
                mulLeftUpdateProg
                (.write wtAlive (boolSym wtH3 false))))
            .skip))
        .skip))
    .skip

private theorem mulLeftGenProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S mulLeftGenProg st stEnd) :
    WTValidInv P w stEnd /\
    (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases eval_cond_inv_loc hev with
  | inr hF0 =>
    cases hF0.2
    exact And.intro hv (fun _ _ _ => And.intro rfl rfl)
  | inl hT0 =>
    cases hv.2 (of_decide_eq_true hT0.1) with | intro cur hCur =>
    cases cur with
    | bot => cases hCur.2
    | elem p x q M =>
      cases hT0.2 with | @seq _ _ _ s1 _ hCh1 hC1 =>
      have hS1 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
        (hv.1.hHeads wtT.tSig) (hv.1.hHeads wtLet) hSigS hv.1.hParsed.hSig hCh1
      have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
        by_cases h1 : t = wtT.tSig
        . subst h1; exact hS1.1
        . by_cases h2 : t = wtLet
          . subst h2; exact hS1.2.1
          . exact (hS1.2.2.1 t h1 h2).trans (hv.1.hHeadsRaw t ht)
      have hb1 : WTBaseInv P w s1 := hv.1.of_pres hh1 (fun t ht =>
        hS1.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
      have h16_1 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s1.heads t = st.heads t /\ s1.tapes t = st.tapes t :=
        fun t hlo hhi => And.intro
          (hS1.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
          (hS1.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
      cases eval_cond_inv_loc hC1 with
      | inr hF1 =>
        cases hF1.2
        exact And.intro (And.intro hb1 (fun hal => False.elim (of_decide_eq_false hF1.1 hal))) h16_1
      | inl hT1 =>
        cases hS1.2.2.2.2 (of_decide_eq_true hT1.1) with | intro aVal ha =>
        let a : Fin P.sigmaSize := Fin.mk aVal ha.1
        cases hT1.2 with | @seq _ _ _ s2 _ hCh2 hC2 =>
        have hS2 := nondetChooseIdx_sound wtH3 (by decide) (by decide) (by decide)
          (hb1.hHeads wtT.tQA) (hb1.hHeads wtSt) hQAS hb1.hParsed.hQA hCh2
        have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
          by_cases h1 : t = wtT.tQA
          . subst h1; exact hS2.1
          . by_cases h2 : t = wtSt
            . subst h2; exact hS2.2.1
            . exact (hS2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
        have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
          hS2.2.2.2.1 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
        have h16_2 : forall t : Fin 33, 16 <= t.val -> t.val < 20 ->
            s2.heads t = st.heads t /\ s2.tapes t = st.tapes t :=
          fun t hlo hhi => And.intro
            ((hS2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide))
              (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).1)
            ((hS2.2.2.2.1 t (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide))).trans (h16_1 t hlo hhi).2)
        cases eval_cond_inv_loc hC2 with
        | inr hF2 =>
          cases hF2.2
          exact And.intro (And.intro hb2 (fun hal => False.elim (of_decide_eq_false hF2.1 hal))) h16_2
        | inl hT2 =>
          cases hS2.2.2.2.2 (of_decide_eq_true hT2.1) with | intro p'Val hp' =>
          let p' : Fin P.qASize := Fin.mk p'Val hp'.1
          cases hT2.2 with | @seq _ _ _ s3 _ hLkp hC3 =>
          have huL2 : IsUnaryLen (s2.tapes wtLet) a.val := by
            rw [hS2.2.2.2.1 wtLet (by decide) (by decide)]; exact ha.2
          have hHas2 : HasElem P s2 (.elem p x q M) := hCur.2.of_eq
            ((hS2.2.2.2.1 wtP (by decide) (by decide)).trans (hS1.2.2.2.1 wtP (by decide) (by decide)))
            ((hb2.hHeads wtX).trans (hv.1.hHeads wtX).symm)
            ((hS2.2.2.2.1 wtX (by decide) (by decide)).trans (hS1.2.2.2.1 wtX (by decide) (by decide)))
            ((hS2.2.2.2.1 wtQ (by decide) (by decide)).trans (hS1.2.2.2.1 wtQ (by decide) (by decide)))
            ((hS2.2.2.2.1 wtCurM (by decide) (by decide)).trans (hS1.2.2.2.1 wtCurM (by decide) (by decide)))
          have hLkpEv := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtSt) (tCol := wtP)
            (tVal := wtStepOk) (a := a) (p := p') (q := p) (by decide) (by decide) (by decide) (by decide)
            (evalMProg_inSpace hLkp).1 hb2 hSigS hQAS hTrAS huL2 hp'.2 hHas2.1
          have hEq3 := evalMProg_det (lookupTransAProg_isDet _ _ _ _) hLkp hLkpEv
          subst hEq3
          have hb3 : WTBaseInv P w (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p)))) :=
            hb2.of_pres hb2.hHeadsRaw (fun t ht => by
              dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
          have h16_3 : forall t : Fin 33, 16 <= t.val -> t.val < 20 ->
              (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p)))).heads t = st.heads t /\
              (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p)))).tapes t = st.tapes t :=
            fun t hlo hhi => And.intro (h16_2 t hlo hhi).1 (by
              dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_2 t hlo hhi).2)
          cases eval_cond_inv_loc hC3 with
          | inr hF3 =>
            have hEqEnd := evalMProg_det (p := .write wtAlive (boolSym wtH3 false)) rfl hF3.2
              (EvalMProg.write (evalMProg_inSpace hLkp).2)
            subst hEqEnd
            refine And.intro (And.intro (hb3.of_pres hb3.hHeadsRaw (fun t ht => by
              dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))) (fun hal => ?_))
              (fun t hlo hhi => And.intro (h16_3 t hlo hhi).1 (by
                dsimp only [MState.write]
                rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact (h16_3 t hlo hhi).2))
            dsimp only [MState.read, MState.write] at hal
            rw [ite_eq_left rfl, writeTape_self] at hal
            exact False.elim (boolSym_false_ne_true_loc wtH3 hal)
          | inl hT3 =>
            have hneA : Not (P.autA.trans a p' p = NMax.negInf) := by
              have h1 := of_decide_eq_true hT3.1
              dsimp only [MState.read, MState.write] at h1
              rw [ite_eq_left rfl, writeTape_self] at h1
              intro heq; exact h1 ((omegaBarSym_negInf_iff_loc wtH5 _).mpr heq)
            have hHas3 : HasElem P (s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p))))
                (.elem p x q M) := hHas2.of_eq
              (by dsimp only [MState.write]; exact ite_eq_right (by decide)) rfl
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
              (by dsimp only [MState.write]; exact ite_eq_right (by decide))
            cases mulLeftUpdateProg_eval (S := S) (a := a) (p' := p') (evalMProg_inSpace hLkp).2 hb3
                hSigS hQAS hQBS hQB2S hTrBS hHas3
                (by dsimp only [MState.write]; rw [ite_eq_right (by decide)]; exact huL2)
                (by dsimp only [MState.write]; rw [ite_eq_right (by decide)]; exact hp'.2)
                (by dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self])
                hneA with | intro sEnd hsEnd =>
            have hEqEnd := evalMProg_det mulLeftUpdateProg_isDet hT3.2 hsEnd.1
            subst hEqEnd
            refine And.intro (And.intro hsEnd.2.1 (fun _ =>
              Exists.intro _ (And.intro (InMAsymAB.mul (InMAsymAB.gen a p' p) hCur.1) hsEnd.2.2.1)))
              (fun t hlo hhi => And.intro ((congrFun hsEnd.2.2.2.1 t).trans (h16_3 t hlo hhi).1)
                ((hsEnd.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide))
                  (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
                  (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans (h16_3 t hlo hhi).2))

private theorem mulLeftGenProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega} {g : SemigroupElem P.qASize P.qBSize OmegaBar}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hg : IsGenBar P.autA P.autB g) (hnb : Not (g.ofBar.mul srOmega cur = .bot))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulLeftGenProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (g.ofBar.mul srOmega cur) /\
      (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.heads t = st.heads t /\ stEnd.tapes t = st.tapes t) := by
  cases cur with
  | bot => cases hHas
  | elem p x q M =>
    cases hg with | intro a h1 => cases h1 with | intro p' h2 => cases h2 with | intro q' hEq =>
    subst hEq
    have hneA : Not (P.autA.trans a p' q' = NMax.negInf) := by
      intro h0; rw [genStepBar_eq_bot_of_negInf P.autA P.autB a p' q' h0] at hnb; exact hnb rfl
    have hqp : q' = p := by
      rw [genStepBar_ofBar_eq P.autA P.autB a p' q' hneA] at hnb
      dsimp only [SemigroupElem.mul] at hnb
      by_cases h : q' = p
      . exact h
      . rw [ite_eq_right h] at hnb; exact absurd rfl hnb
    subst q'
    cases nondetChooseIdx_complete (S := S) (tLim := wtT.tSig) (tDst := wtLet) (tOk := wtAlive) (i := a.val)
        wtH3 (by decide) (by decide) (by decide) hsp (hb.hHeads wtT.tSig) (hb.hHeads wtLet)
        hSigS hb.hParsed.hSig a.isLt with | intro s1 hs1 =>
    have hh1 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s1.heads t = 0 := fun t ht => by
      by_cases h1 : t = wtT.tSig
      . subst h1; exact hs1.2.2.2.1
      . by_cases h2 : t = wtLet
        . subst h2; exact hs1.2.2.2.2.1
        . exact (hs1.2.2.2.2.2.1 t h1 h2).trans (hb.hHeadsRaw t ht)
    have hb1 : WTBaseInv P w s1 := hb.of_pres hh1 (fun t ht =>
      hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
    cases nondetChooseIdx_complete (S := S) (tLim := wtT.tQA) (tDst := wtSt) (tOk := wtAlive) (i := p'.val)
        wtH3 (by decide) (by decide) (by decide) (evalMProg_inSpace hs1.1).2 (hb1.hHeads wtT.tQA) (hb1.hHeads wtSt)
        hQAS hb1.hParsed.hQA p'.isLt with | intro s2 hs2 =>
    have hh2 : forall t : Fin 33, t.val < 16 \/ 20 <= t.val -> s2.heads t = 0 := fun t ht => by
      by_cases h1 : t = wtT.tQA
      . subst h1; exact hs2.2.2.2.1
      . by_cases h2 : t = wtSt
        . subst h2; exact hs2.2.2.2.2.1
        . exact (hs2.2.2.2.2.2.1 t h1 h2).trans (hb1.hHeadsRaw t ht)
    have hb2 : WTBaseInv P w s2 := hb1.of_pres hh2 (fun t ht =>
      hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
    have huL2 : IsUnaryLen (s2.tapes wtLet) a.val := by
      rw [hs2.2.2.2.2.2.2 wtLet (by decide) (by decide)]; exact hs1.2.2.1
    have hHas2 : HasElem P s2 (.elem p x q M) := hHas.of_eq
      ((hs2.2.2.2.2.2.2 wtP (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtP (by decide) (by decide)))
      ((hb2.hHeads wtX).trans (hb.hHeads wtX).symm)
      ((hs2.2.2.2.2.2.2 wtX (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtX (by decide) (by decide)))
      ((hs2.2.2.2.2.2.2 wtQ (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtQ (by decide) (by decide)))
      ((hs2.2.2.2.2.2.2 wtCurM (by decide) (by decide)).trans (hs1.2.2.2.2.2.2 wtCurM (by decide) (by decide)))
    have hLkp := lookupTransAProg_eval (S := S) (tLet := wtLet) (tRow := wtSt) (tCol := wtP) (tVal := wtStepOk)
      (a := a) (p := p') (q := p) (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace hs2.1).2 hb2 hSigS hQAS hTrAS huL2 hs2.2.2.1 hHas2.1
    let s3 := s2.write wtStepOk (omegaBarSym wtH5 (NMax.bar (P.autA.trans a p' p)))
    have hb3 : WTBaseInv P w s3 := hb2.of_pres hb2.hHeadsRaw (fun t ht => by
      dsimp only [s3, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
    have hHas3 : HasElem P s3 (.elem p x q M) := hHas2.of_eq
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide)) rfl
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
      (by dsimp only [s3, MState.write]; exact ite_eq_right (by decide))
    have hneSym : Not (s3.read wtStepOk = omegaSym wtH5 .negInf) := by
      dsimp only [s3, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      intro heq; exact hneA ((omegaBarSym_negInf_iff_loc wtH5 _).mp heq)
    cases mulLeftUpdateProg_eval (S := S) (a := a) (p' := p') (evalMProg_inSpace hLkp).2 hb3
        hSigS hQAS hQBS hQB2S hTrBS hHas3
        (by dsimp only [s3, MState.write]; rw [ite_eq_right (by decide)]; exact huL2)
        (by dsimp only [s3, MState.write]; rw [ite_eq_right (by decide)]; exact hs2.2.2.1)
        (by dsimp only [s3, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self])
        hneA with | intro sEnd hsEnd =>
    have hFull : EvalMProg S mulLeftGenProg st sEnd :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2 (by rw [hs1.2.1]; rfl)
          (EvalMProg.seq hs2.1 (EvalMProg.condTrue (evalMProg_inSpace hs2.1).2 (by rw [hs2.2.1]; rfl)
            (EvalMProg.seq hLkp (EvalMProg.condTrue (evalMProg_inSpace hLkp).2
              (decide_eq_true hneSym) hsEnd.1))))))
    refine Exists.intro sEnd (And.intro hFull (And.intro hsEnd.2.1 (And.intro ?_ (And.intro hsEnd.2.2.1 ?_))))
    . dsimp only [MState.read]
      rw [hsEnd.2.1.hHeads wtAlive, hsEnd.2.2.2.2 wtAlive (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [s3, MState.write]; rw [ite_eq_right (by decide), <- hb2.hHeads wtAlive]; exact hs2.2.1
    . intro t hlo hhi
      refine And.intro ?_ ?_
      . rw [congrFun hsEnd.2.2.2.1 t]
        exact (hs2.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide))).trans
          (hs1.2.2.2.2.2.1 t (fin_ne_of_ge_lt hlo (by decide)) (fin_ne_of_lt_ge hhi (by decide)))
      . rw [hsEnd.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]
        dsimp only [s3, MState.write]
        rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide)),
            hs2.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide)),
            hs1.2.2.2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]

/-! ## Section 3: Bounded Generator Chains, Path-Idempotency, Stabilisation, and Flattening -/

private def mulRightChainProg : MProg 33 5 :=
  .seq (writeBaseZero wtH3 wtW wtCntInner)
       (nondetRepeatBounded wtH3 wtCntInner wtStopInner mulRightGenProg)

private theorem wt_active_ne_inner {t : Fin 33} (ht : t.val < 16 \/ 20 <= t.val) :
    Not (t = wtCntInner) /\ Not (t = wtStopInner) := by
  cases ht with
  | inl h => exact And.intro (fin_ne_of_lt_ge h (by decide)) (fin_ne_of_lt_ge h (by decide))
  | inr h => exact And.intro (fin_ne_of_ge_lt h (by decide)) (fin_ne_of_ge_lt h (by decide))

private theorem wt_active_ne_outer {t : Fin 33} (ht : t.val < 16 \/ 20 <= t.val) :
    Not (t = wtCntOuter) /\ Not (t = wtStopOuter) := by
  cases ht with
  | inl h => exact And.intro (fin_ne_of_lt_ge h (by decide)) (fin_ne_of_lt_ge h (by decide))
  | inr h => exact And.intro (fin_ne_of_ge_lt h (by decide)) (fin_ne_of_ge_lt h (by decide))

private theorem wt_core_active {t : Fin 33}
    (ht : t.val < 16 \/ t = wtP \/ t = wtX \/ t = wtQ \/ t = wtCurM \/ t = wtAlive) :
    t.val < 16 \/ 20 <= t.val := by
  rcases ht with hlt | rfl | rfl | rfl | rfl | rfl
  . exact Or.inl hlt
  . exact Or.inr (by decide)
  . exact Or.inr (by decide)
  . exact Or.inr (by decide)
  . exact Or.inr (by decide)
  . exact Or.inr (by decide)

private theorem mulRightChainProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S mulRightChainProg st stEnd) :
    WTValidInv P w stEnd /\
    stEnd.heads wtCntInner = 0 /\
    stEnd.heads wtCntOuter = st.heads wtCntOuter /\
    stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
    stEnd.heads wtStopOuter = st.heads wtStopOuter /\
    stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  cases hev with | @seq _ _ _ s1 _ hZ hRep =>
  have hZEv := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntInner) (by decide)
    (evalMProg_inSpace hZ).1 (hv.1.hHeads wtW) hhCI hwS hv.1.hW
  have hEq1 := evalMProg_det (writeBaseZero_isDet wtH3 _ _) hZ hZEv
  subst hEq1
  let f0 : Nat -> Fin 5 := fun i =>
    if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes wtCntInner i
  have hnum := (isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (st.tapes wtCntInner)).1
  let Inv : Nat -> MState 33 5 -> Prop := fun _ s =>
    WTValidInv P w s /\
    s.heads wtCntOuter = st.heads wtCntOuter /\ s.tapes wtCntOuter = st.tapes wtCntOuter /\
    s.heads wtStopOuter = st.heads wtStopOuter /\ s.tapes wtStopOuter = st.tapes wtStopOuter
  have hInv0 : Inv 0 (st.setTape wtCntInner f0) := And.intro
    (hv.of_indep hv.1.hHeadsRaw (fun t ht => by
      dsimp only [MState.setTape]; exact ite_eq_right (wt_active_ne_inner (wt_core_active ht)).1))
    (And.intro rfl (And.intro (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
      (And.intro rfl (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))))
  cases nondetRepeatBounded_sound (tCnt := wtCntInner) (tStop := wtStopInner)
      (st := st.setTape wtCntInner f0) (m0 := 0) (w := w) (Inv := Inv)
      wtH3 (by decide) hhCI hwS (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hnum) hInv0
      (fun _ sA sB heq hIA => And.intro
        (hIA.1.of_indep (fun t ht => (heq t (wt_active_ne_inner ht).1 (wt_active_ne_inner ht).2).1.symm.trans
          (hIA.1.1.hHeadsRaw t ht))
          (fun t ht => (heq t (wt_active_ne_inner (wt_core_active ht)).1
            (wt_active_ne_inner (wt_core_active ht)).2).2.symm))
        (And.intro ((heq wtCntOuter (by decide) (by decide)).1.symm.trans hIA.2.1)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).2.symm.trans hIA.2.2.1)
        (And.intro ((heq wtStopOuter (by decide) (by decide)).1.symm.trans hIA.2.2.2.1)
                   ((heq wtStopOuter (by decide) (by decide)).2.symm.trans hIA.2.2.2.2)))))
      (fun _ sA sB hIA hB => by
        have hS := mulRightGenProg_sound hIA.1 hSigS hQAS hQBS hQB2S hTrAS hTrBS hB
        exact And.intro (And.intro hS.1
          (And.intro ((hS.2 wtCntOuter (by decide) (by decide)).1.trans hIA.2.1)
          (And.intro ((hS.2 wtCntOuter (by decide) (by decide)).2.trans hIA.2.2.1)
          (And.intro ((hS.2 wtStopOuter (by decide) (by decide)).1.trans hIA.2.2.2.1)
                     ((hS.2 wtStopOuter (by decide) (by decide)).2.trans hIA.2.2.2.2)))))
          (And.intro (hS.2 wtCntInner (by decide) (by decide)).1
          (And.intro (hS.2 wtCntInner (by decide) (by decide)).2
          (And.intro (hS.2 wtStopInner (by decide) (by decide)).1
                     (hS.2 wtStopInner (by decide) (by decide)).2)))) hRep with | intro _ hm =>
  exact And.intro hm.2.1.1 (And.intro hm.2.2.1 hm.2.1.2)

private theorem mulRightChainProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega}
    (chain : List (SemigroupElem P.qASize P.qBSize OmegaBar))
    (hsp : st.InSpace S) (hb : WTBaseInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hGen : forall g, MemL g chain -> IsGenBar P.autA P.autB g)
    (hLen : chain.length <= 2 ^ w)
    (hnb : Not (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur chain = .bot))
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulRightChainProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur chain) /\
      stEnd.heads wtCntInner = 0 /\
      stEnd.heads wtCntOuter = st.heads wtCntOuter /\
      stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
      stEnd.heads wtStopOuter = st.heads wtStopOuter /\
      stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  have hZ := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntInner) (by decide)
    hsp (hb.hHeads wtW) hhCI hwS hb.hW
  let f0 : Nat -> Fin 5 := fun i =>
    if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes wtCntInner i
  have hBase0 := isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (st.tapes wtCntInner)
  let R : Nat -> MState 33 5 -> Prop := fun i s =>
    WTBaseInv P w s /\
    s.read wtAlive = boolSym wtH3 true /\
    HasElem P s (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (chain.take i)) /\
    s.heads wtCntOuter = st.heads wtCntOuter /\ s.tapes wtCntOuter = st.tapes wtCntOuter /\
    s.heads wtStopOuter = st.heads wtStopOuter /\ s.tapes wtStopOuter = st.tapes wtStopOuter
  have hR0 : R 0 (st.setTape wtCntInner f0) := by
    refine And.intro (hb.of_pres hb.hHeadsRaw (fun t ht => by
      dsimp only [MState.setTape]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro (by dsimp only [MState.read, MState.setTape]; rw [ite_eq_right (by decide)]; exact hal)
      (And.intro (hHas.of_eq (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)) rfl
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))
      (And.intro rfl (And.intro (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (And.intro rfl (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))))))
  cases nondetRepeatBounded_complete (tCnt := wtCntInner) (tStop := wtStopInner) (w := w) (m := chain.length)
      (R := R) wtH3 (by decide) (evalMProg_inSpace hZ).2 hhCI hwS
      (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hBase0.1)
      (by dsimp only [MState.setTape]; rw [ite_eq_left rfl, hBase0.2]; omega) hR0
      (fun _ sA sB heq hRA => And.intro
        (hRA.1.of_pres (fun t ht => (heq t (wt_active_ne_inner ht).1 (wt_active_ne_inner ht).2).1.symm.trans
          (hRA.1.hHeadsRaw t ht))
          (fun t ht => (heq t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))).2.symm))
        (And.intro (by
          dsimp only [MState.read]
          rw [(heq wtAlive (by decide) (by decide)).1.symm, (heq wtAlive (by decide) (by decide)).2.symm]
          exact hRA.2.1)
        (And.intro (hRA.2.2.1.of_eq (heq wtP (by decide) (by decide)).2.symm
          (heq wtX (by decide) (by decide)).1.symm (heq wtX (by decide) (by decide)).2.symm
          (heq wtQ (by decide) (by decide)).2.symm (heq wtCurM (by decide) (by decide)).2.symm)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).1.symm.trans hRA.2.2.2.1)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).2.symm.trans hRA.2.2.2.2.1)
        (And.intro ((heq wtStopOuter (by decide) (by decide)).1.symm.trans hRA.2.2.2.2.2.1)
                   ((heq wtStopOuter (by decide) (by decide)).2.symm.trans hRA.2.2.2.2.2.2)))))))
      (fun i s hi hspI hRi => by
        have hStepEq : List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (chain.take (i + 1)) =
            (List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (chain.take i)).mul srOmega (chain[i]'hi).ofBar := by
          rw [list_take_succ_append chain i hi, List.foldl_append]; rfl
        have hnb1 : Not ((List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (chain.take i)).mul srOmega
            (chain[i]'hi).ofBar = .bot) := by
          rw [<- hStepEq]; exact foldl_mulR_take_ne_bot hnb (i + 1)
        cases mulRightGenProg_complete hspI hRi.1 hRi.2.1 hRi.2.2.1 (hGen _ (list_mem_getElem chain i hi)) hnb1
            hSigS hQAS hQBS hQB2S hTrAS hTrBS with | intro s' hs' =>
        refine Exists.intro s' (And.intro hs'.1 (And.intro
          (And.intro hs'.2.1 (And.intro hs'.2.2.1 (And.intro (by rw [hStepEq]; exact hs'.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtCntOuter (by decide) (by decide)).1.trans hRi.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtCntOuter (by decide) (by decide)).2.trans hRi.2.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtStopOuter (by decide) (by decide)).1.trans hRi.2.2.2.2.2.1)
                       ((hs'.2.2.2.2 wtStopOuter (by decide) (by decide)).2.trans hRi.2.2.2.2.2.2)))))))
          (And.intro (hs'.2.2.2.2 wtCntInner (by decide) (by decide)).1
          (And.intro (hs'.2.2.2.2 wtCntInner (by decide) (by decide)).2
          (And.intro (hs'.2.2.2.2 wtStopInner (by decide) (by decide)).1
                     (hs'.2.2.2.2 wtStopInner (by decide) (by decide)).2)))))) with | intro stEnd hEnd =>
  have hTakeAll : chain.take chain.length = chain := List.take_length
  refine Exists.intro stEnd (And.intro (EvalMProg.seq hZ hEnd.1)
    (And.intro hEnd.2.1.1 (And.intro hEnd.2.1.2.1
      (And.intro (by have hElem := hEnd.2.1.2.2.1; rw [hTakeAll] at hElem; exact hElem)
        (And.intro hEnd.2.2.1 hEnd.2.1.2.2.2)))))

private theorem mulRightChainProg_opt_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega}
    (optR : Option (SemigroupElem P.qASize P.qBSize OmegaBar))
    (hsp : st.InSpace S) (hb : WTBaseInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hr : forall g, optR = some g -> InMBarAB P.autA P.autB g)
    (hCardW : mBarABCard P.autA P.autB <= 2 ^ w)
    (hnb : Not (optMulBarR cur optR = .bot))
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulRightChainProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (optMulBarR cur optR) /\
      stEnd.heads wtCntInner = 0 /\
      stEnd.heads wtCntOuter = st.heads wtCntOuter /\
      stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
      stEnd.heads wtStopOuter = st.heads wtStopOuter /\
      stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  cases optR with
  | none =>
    exact mulRightChainProg_complete [] hsp hb hhCI hal hHas (fun _ h => by cases h) (Nat.zero_le _) hnb
      hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS
  | some e =>
    cases inMBarAB_short_gen_chain P.autA P.autB (hr e rfl) with | intro g0 h1 =>
    cases h1 with | intro gs h2 =>
    have hEqFold : optMulBarR cur (some e) =
        List.foldl (fun acc g => acc.mul srOmega g.ofBar) cur (g0 :: gs) := by
      dsimp only [optMulBarR, Option.elim, List.foldl]
      rw [<- h2.2.2.2, mul_ofBar_prodBar_eq_foldl]
    have hGen : forall g, MemL g (g0 :: gs) -> IsGenBar P.autA P.autB g := fun g hg => by
      cases List.mem_cons.mp hg with | inl he => rw [he]; exact h2.1 | inr hm => exact h2.2.1 g hm
    have hLen : (g0 :: gs).length <= 2 ^ w := by simp only [List.length_cons]; omega
    rw [hEqFold] at hnb |-
    exact mulRightChainProg_complete (g0 :: gs) hsp hb hhCI hal hHas hGen hLen hnb
      hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS

private def mulLeftChainProg : MProg 33 5 :=
  .seq (writeBaseZero wtH3 wtW wtCntInner)
       (nondetRepeatBounded wtH3 wtCntInner wtStopInner mulLeftGenProg)

private theorem mulLeftChainProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S mulLeftChainProg st stEnd) :
    WTValidInv P w stEnd /\
    stEnd.heads wtCntInner = 0 /\
    stEnd.heads wtCntOuter = st.heads wtCntOuter /\
    stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
    stEnd.heads wtStopOuter = st.heads wtStopOuter /\
    stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  cases hev with | @seq _ _ _ s1 _ hZ hRep =>
  have hZEv := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntInner) (by decide)
    (evalMProg_inSpace hZ).1 (hv.1.hHeads wtW) hhCI hwS hv.1.hW
  have hEq1 := evalMProg_det (writeBaseZero_isDet wtH3 _ _) hZ hZEv
  subst hEq1
  let f0 : Nat -> Fin 5 := fun i =>
    if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes wtCntInner i
  have hnum := (isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (st.tapes wtCntInner)).1
  let Inv : Nat -> MState 33 5 -> Prop := fun _ s =>
    WTValidInv P w s /\
    s.heads wtCntOuter = st.heads wtCntOuter /\ s.tapes wtCntOuter = st.tapes wtCntOuter /\
    s.heads wtStopOuter = st.heads wtStopOuter /\ s.tapes wtStopOuter = st.tapes wtStopOuter
  have hInv0 : Inv 0 (st.setTape wtCntInner f0) := And.intro
    (hv.of_indep hv.1.hHeadsRaw (fun t ht => by
      dsimp only [MState.setTape]; exact ite_eq_right (wt_active_ne_inner (wt_core_active ht)).1))
    (And.intro rfl (And.intro (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
      (And.intro rfl (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))))
  cases nondetRepeatBounded_sound (tCnt := wtCntInner) (tStop := wtStopInner)
      (st := st.setTape wtCntInner f0) (m0 := 0) (w := w) (Inv := Inv)
      wtH3 (by decide) hhCI hwS (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hnum) hInv0
      (fun _ sA sB heq hIA => And.intro
        (hIA.1.of_indep (fun t ht => (heq t (wt_active_ne_inner ht).1 (wt_active_ne_inner ht).2).1.symm.trans
          (hIA.1.1.hHeadsRaw t ht))
          (fun t ht => (heq t (wt_active_ne_inner (wt_core_active ht)).1
            (wt_active_ne_inner (wt_core_active ht)).2).2.symm))
        (And.intro ((heq wtCntOuter (by decide) (by decide)).1.symm.trans hIA.2.1)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).2.symm.trans hIA.2.2.1)
        (And.intro ((heq wtStopOuter (by decide) (by decide)).1.symm.trans hIA.2.2.2.1)
                   ((heq wtStopOuter (by decide) (by decide)).2.symm.trans hIA.2.2.2.2)))))
      (fun _ sA sB hIA hB => by
        have hS := mulLeftGenProg_sound hIA.1 hSigS hQAS hQBS hQB2S hTrAS hTrBS hB
        exact And.intro (And.intro hS.1
          (And.intro ((hS.2 wtCntOuter (by decide) (by decide)).1.trans hIA.2.1)
          (And.intro ((hS.2 wtCntOuter (by decide) (by decide)).2.trans hIA.2.2.1)
          (And.intro ((hS.2 wtStopOuter (by decide) (by decide)).1.trans hIA.2.2.2.1)
                     ((hS.2 wtStopOuter (by decide) (by decide)).2.trans hIA.2.2.2.2)))))
          (And.intro (hS.2 wtCntInner (by decide) (by decide)).1
          (And.intro (hS.2 wtCntInner (by decide) (by decide)).2
          (And.intro (hS.2 wtStopInner (by decide) (by decide)).1
                     (hS.2 wtStopInner (by decide) (by decide)).2)))) hRep with | intro _ hm =>
  exact And.intro hm.2.1.1 (And.intro hm.2.2.1 hm.2.1.2)

private theorem mulLeftChainProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega}
    (chain : List (SemigroupElem P.qASize P.qBSize OmegaBar))
    (hsp : st.InSpace S) (hb : WTBaseInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hGen : forall g, MemL g chain -> IsGenBar P.autA P.autB g)
    (hLen : chain.length <= 2 ^ w)
    (hnb : Not (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur chain = .bot))
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulLeftChainProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur chain) /\
      stEnd.heads wtCntInner = 0 /\
      stEnd.heads wtCntOuter = st.heads wtCntOuter /\
      stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
      stEnd.heads wtStopOuter = st.heads wtStopOuter /\
      stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  have hZ := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntInner) (by decide)
    hsp (hb.hHeads wtW) hhCI hwS hb.hW
  let f0 : Nat -> Fin 5 := fun i =>
    if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes wtCntInner i
  have hBase0 := isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (st.tapes wtCntInner)
  let R : Nat -> MState 33 5 -> Prop := fun i s =>
    WTBaseInv P w s /\
    s.read wtAlive = boolSym wtH3 true /\
    HasElem P s (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (chain.take i)) /\
    s.heads wtCntOuter = st.heads wtCntOuter /\ s.tapes wtCntOuter = st.tapes wtCntOuter /\
    s.heads wtStopOuter = st.heads wtStopOuter /\ s.tapes wtStopOuter = st.tapes wtStopOuter
  have hR0 : R 0 (st.setTape wtCntInner f0) := by
    refine And.intro (hb.of_pres hb.hHeadsRaw (fun t ht => by
      dsimp only [MState.setTape]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro (by dsimp only [MState.read, MState.setTape]; rw [ite_eq_right (by decide)]; exact hal)
      (And.intro (hHas.of_eq (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)) rfl
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))
      (And.intro rfl (And.intro (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (And.intro rfl (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)))))))
  cases nondetRepeatBounded_complete (tCnt := wtCntInner) (tStop := wtStopInner) (w := w) (m := chain.length)
      (R := R) wtH3 (by decide) (evalMProg_inSpace hZ).2 hhCI hwS
      (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hBase0.1)
      (by dsimp only [MState.setTape]; rw [ite_eq_left rfl, hBase0.2]; omega) hR0
      (fun _ sA sB heq hRA => And.intro
        (hRA.1.of_pres (fun t ht => (heq t (wt_active_ne_inner ht).1 (wt_active_ne_inner ht).2).1.symm.trans
          (hRA.1.hHeadsRaw t ht))
          (fun t ht => (heq t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))).2.symm))
        (And.intro (by
          dsimp only [MState.read]
          rw [(heq wtAlive (by decide) (by decide)).1.symm, (heq wtAlive (by decide) (by decide)).2.symm]
          exact hRA.2.1)
        (And.intro (hRA.2.2.1.of_eq (heq wtP (by decide) (by decide)).2.symm
          (heq wtX (by decide) (by decide)).1.symm (heq wtX (by decide) (by decide)).2.symm
          (heq wtQ (by decide) (by decide)).2.symm (heq wtCurM (by decide) (by decide)).2.symm)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).1.symm.trans hRA.2.2.2.1)
        (And.intro ((heq wtCntOuter (by decide) (by decide)).2.symm.trans hRA.2.2.2.2.1)
        (And.intro ((heq wtStopOuter (by decide) (by decide)).1.symm.trans hRA.2.2.2.2.2.1)
                   ((heq wtStopOuter (by decide) (by decide)).2.symm.trans hRA.2.2.2.2.2.2)))))))
      (fun i s hi hspI hRi => by
        have hStepEq : List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (chain.take (i + 1)) =
            (chain[i]'hi).ofBar.mul srOmega (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (chain.take i)) := by
          rw [list_take_succ_append chain i hi, List.foldl_append]; rfl
        have hnb1 : Not ((chain[i]'hi).ofBar.mul srOmega
            (List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (chain.take i)) = .bot) := by
          rw [<- hStepEq]; exact foldl_mulL_take_ne_bot hnb (i + 1)
        cases mulLeftGenProg_complete hspI hRi.1 hRi.2.1 hRi.2.2.1 (hGen _ (list_mem_getElem chain i hi)) hnb1
            hSigS hQAS hQBS hQB2S hTrAS hTrBS with | intro s' hs' =>
        refine Exists.intro s' (And.intro hs'.1 (And.intro
          (And.intro hs'.2.1 (And.intro hs'.2.2.1 (And.intro (by rw [hStepEq]; exact hs'.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtCntOuter (by decide) (by decide)).1.trans hRi.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtCntOuter (by decide) (by decide)).2.trans hRi.2.2.2.2.1)
            (And.intro ((hs'.2.2.2.2 wtStopOuter (by decide) (by decide)).1.trans hRi.2.2.2.2.2.1)
                       ((hs'.2.2.2.2 wtStopOuter (by decide) (by decide)).2.trans hRi.2.2.2.2.2.2)))))))
          (And.intro (hs'.2.2.2.2 wtCntInner (by decide) (by decide)).1
          (And.intro (hs'.2.2.2.2 wtCntInner (by decide) (by decide)).2
          (And.intro (hs'.2.2.2.2 wtStopInner (by decide) (by decide)).1
                     (hs'.2.2.2.2 wtStopInner (by decide) (by decide)).2)))))) with | intro stEnd hEnd =>
  have hTakeAll : chain.take chain.length = chain := List.take_length
  refine Exists.intro stEnd (And.intro (EvalMProg.seq hZ hEnd.1)
    (And.intro hEnd.2.1.1 (And.intro hEnd.2.1.2.1
      (And.intro (by have hElem := hEnd.2.1.2.2.1; rw [hTakeAll] at hElem; exact hElem)
        (And.intro hEnd.2.2.1 hEnd.2.1.2.2.2)))))

private theorem mulLeftChainProg_opt_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega}
    (optL : Option (SemigroupElem P.qASize P.qBSize OmegaBar))
    (hsp : st.InSpace S) (hb : WTBaseInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hl : forall g, optL = some g -> InMBarAB P.autA P.autB g)
    (hCardW : mBarABCard P.autA P.autB <= 2 ^ w)
    (hnb : Not (optMulBarL optL cur = .bot))
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQB2S : P.qBSize * P.qBSize < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S mulLeftChainProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (optMulBarL optL cur) /\
      stEnd.heads wtCntInner = 0 /\
      stEnd.heads wtCntOuter = st.heads wtCntOuter /\
      stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
      stEnd.heads wtStopOuter = st.heads wtStopOuter /\
      stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  cases optL with
  | none =>
    exact mulLeftChainProg_complete [] hsp hb hhCI hal hHas (fun _ h => by cases h) (Nat.zero_le _) hnb
      hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS
  | some e =>
    cases inMBarAB_short_gen_chain P.autA P.autB (hl e rfl) with | intro g0 h1 =>
    cases h1 with | intro gs h2 =>
    have hEqFold : optMulBarL (some e) cur =
        List.foldl (fun acc g => g.ofBar.mul srOmega acc) cur (g0 :: gs).reverse := by
      dsimp only [optMulBarL, Option.elim]
      rw [<- h2.2.2.2, ofBar_prodBar_mul_eq_foldl_reverse]
    have hGen : forall g, MemL g (g0 :: gs).reverse -> IsGenBar P.autA P.autB g := fun g hg => by
      have hg' : MemL g (g0 :: gs) := List.mem_reverse.mp hg
      cases List.mem_cons.mp hg' with | inl he => rw [he]; exact h2.1 | inr hm => exact h2.2.1 g hm
    have hLen : (g0 :: gs).reverse.length <= 2 ^ w := by
      rw [List.length_reverse]; simp only [List.length_cons]; omega
    rw [hEqFold] at hnb |-
    exact mulLeftChainProg_complete (g0 :: gs).reverse hsp hb hhCI hal hHas hGen hLen hnb
      hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS

private def checkPathIdemProg : MProg 33 5 :=
  .seq (writeBaseZero wtH3 wtP wtTmp1)
    (.seq (writeBaseZero wtH3 wtQ wtTmp2)
      (.seq (eqTape wtH3 wtTmp1 wtTmp2 wtStepOk)
        (.cond wtStepOk (fun s => decide (s = boolSym wtH3 true))
          (matIsPathIdemProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtTmp2 wtTmp3 wtStepOk)
          .skip)))

private theorem checkPathIdemProg_isDet : checkPathIdemProg.isDet = true := by
  dsimp only [checkPathIdemProg, MProg.isDet]
  rw [writeBaseZero_isDet, writeBaseZero_isDet, eqTape_isDet,
      MProg.cond_isDet (matIsPathIdemProg_isDet wtH5 _ _ _ _ _ _ _ _) rfl]; rfl

private theorem checkPathIdemProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p q : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQB2S : P.qBSize * P.qBSize < S)
    (hHas : HasElem P st (.elem p x q M)) :
    exists stEnd : MState 33 5,
      EvalMProg S checkPathIdemProg st stEnd /\
      stEnd.read wtStepOk = boolSym wtH3 (decide ((SemigroupElem.elem p x q M).IsPathIdempotent)) /\
      stEnd.heads = st.heads /\
      (forall t : Fin 33, Not (t = wtStepOk) -> Not (t = wtTmp1) -> Not (t = wtTmp2) -> Not (t = wtTmp3) ->
        stEnd.tapes t = st.tapes t) := by
  have h1 := writeBaseZero_eval wtH3 (tLen := wtP) (tDst := wtTmp1) (by decide)
    hsp (hb.hHeads wtP) (hb.hHeads wtTmp1) (Nat.lt_trans p.isLt hQAS) hHas.1
  let f1 : Nat -> Fin 5 := fun i =>
    if i < p.val then Fin.mk 1 (by omega) else if i = p.val then Fin.mk 0 (by omega) else st.tapes wtTmp1 i
  let s1 := st.setTape wtTmp1 f1
  have hu1 : IsUnaryLen f1 p.val := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (st.tapes wtTmp1)).1.toUnaryLen
  have h2 := writeBaseZero_eval wtH3 (tLen := wtQ) (tDst := wtTmp2) (by decide)
    (evalMProg_inSpace h1).2 (hb.hHeads wtQ) (hb.hHeads wtTmp2) (Nat.lt_trans q.isLt hQAS)
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right (by decide)]; exact hHas.2.2.1)
  let f2 : Nat -> Fin 5 := fun i =>
    if i < q.val then Fin.mk 1 (by omega) else if i = q.val then Fin.mk 0 (by omega) else s1.tapes wtTmp2 i
  let s2 := s1.setTape wtTmp2 f2
  have hu2 : IsUnaryLen f2 q.val := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (s1.tapes wtTmp2)).1.toUnaryLen
  have h3 := eqTape_eval (S := S) (n1 := p.val) (n2 := q.val) wtH3 (t1 := wtTmp1) (t2 := wtTmp2) (tRes := wtStepOk)
    (by decide) (by decide) (by decide) (evalMProg_inSpace h2).2 (hb.hHeads wtTmp1) (hb.hHeads wtTmp2)
    (Nat.lt_trans p.isLt hQAS)
    (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact hu1)
    (by dsimp only [s2, MState.setTape]; rw [ite_eq_left rfl]; exact hu2)
  have hEqPQ : decide (p.val = q.val /\ forall i, i < p.val -> s2.tapes wtTmp1 i = s2.tapes wtTmp2 i) =
      decide (p = q) := by
    by_cases hpq : p = q
    . subst hpq; rw [decide_eq_true rfl, decide_eq_true]
      refine And.intro rfl (fun i hi => ?_)
      dsimp only [s2, s1, MState.setTape, f1, f2]
      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi, ite_eq_left hi]
    . rw [decide_eq_false hpq, decide_eq_false (fun h => hpq (Fin.ext h.1))]
  rw [hEqPQ] at h3
  let s3 := s2.write wtStepOk (boolSym wtH3 (decide (p = q)))
  by_cases hpq : p = q
  . have hRd3 : s3.read wtStepOk = boolSym wtH3 true := by
      dsimp only [MState.read, s3, MState.write]; rw [ite_eq_left rfl, writeTape_self, decide_eq_true hpq]
    cases matIsPathIdemProg_eval (S := S) (tRes := wtStepOk) (M := M) wtH5 (by rfl) (evalMProg_inSpace h3).2
        (hb.hHeads wtT.tQB) (hb.hHeads wtQB2) (hb.hHeads wtQB3) (hb.hHeads wtCurM)
        (hb.hHeads wtTmp1) (hb.hHeads wtTmp2) (hb.hHeads wtTmp3) hQBS hQB2S
        (by dsimp only [s3, s2, s1, MState.write, MState.setTape]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hParsed.hQB)
        (by dsimp only [s3, s2, s1, MState.write, MState.setTape]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB2)
        (by dsimp only [s3, s2, s1, MState.write, MState.setTape]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hQB3)
        (by dsimp only [s3, s2, s1, MState.write, MState.setTape]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hHas.2.2.2) with
    | intro s4 hs4 =>
    have hDec : decide (Mat.IsPathIdempotent M) = decide ((SemigroupElem.elem p x q M).IsPathIdempotent) := by
      by_cases hm : Mat.IsPathIdempotent M
      . rw [decide_eq_true hm,
            decide_eq_true (show (SemigroupElem.elem p x q M).IsPathIdempotent from And.intro hpq hm)]
      . rw [decide_eq_false hm, decide_eq_false (fun (h : (SemigroupElem.elem p x q M).IsPathIdempotent) => hm h.2)]
    refine Exists.intro s4 (And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq h3
      (EvalMProg.condTrue (evalMProg_inSpace h3).2 (by rw [hRd3]; rfl) hs4.1))))
      (And.intro (by rw [<- hDec]; exact hs4.2.1) (And.intro hs4.2.2.1 (fun t hOk hT1 hT2 hT3 => by
        rw [hs4.2.2.2 t hT1 hT2 hT3 hOk]
        dsimp only [s3, s2, s1, MState.write, MState.setTape]
        rw [ite_eq_right hOk, ite_eq_right hT2, ite_eq_right hT1]))))
  . have hRd3 : s3.read wtStepOk = boolSym wtH3 false := by
      dsimp only [MState.read, s3, MState.write]; rw [ite_eq_left rfl, writeTape_self, decide_eq_false hpq]
    have hDecF : decide ((SemigroupElem.elem p x q M).IsPathIdempotent) = false :=
      decide_eq_false (fun h => hpq h.1)
    refine Exists.intro s3 (And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq h3
      (EvalMProg.condFalse (evalMProg_inSpace h3).2
        (by rw [hRd3]; exact decide_eq_false (boolSym_false_ne_true_loc wtH3))
        (EvalMProg.skip (evalMProg_inSpace h3).2)))))
      (And.intro (by rw [hDecF]; exact hRd3) (And.intro rfl (fun t hOk hT1 hT2 _ => by
        dsimp only [s3, s2, s1, MState.write, MState.setTape]
        rw [ite_eq_right hOk, ite_eq_right hT2, ite_eq_right hT1]))))

private def stabElemProg : MProg 33 5 :=
  .cond wtAlive (fun s => decide (s = boolSym wtH3 true))
    (.seq checkPathIdemProg
      (.cond wtStepOk (fun s => decide (s = boolSym wtH3 true))
        (.seq (mapCell wtX (omegaStabSym wtH5))
          (.seq (matStabProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtTmp2 wtDst)
                (copyMatProg wtT.tQB wtQB2 wtDst wtCurM)))
        (.write wtAlive (boolSym wtH3 false))))
    .skip

private theorem stabElemProg_isDet : stabElemProg.isDet = true := by
  dsimp only [stabElemProg, MProg.isDet]
  refine MProg.cond_isDet ?_ rfl
  change (checkPathIdemProg.isDet &&
    (MProg.cond wtStepOk _ (.seq (mapCell wtX _) (.seq (matStabProg _ _ _ _ _ _ _ _) (copyMatProg _ _ _ _)))
      (.write wtAlive _)).isDet) = true
  rw [checkPathIdemProg_isDet, MProg.cond_isDet (by
    change ((mapCell wtX (omegaStabSym wtH5)).isDet &&
      ((matStabProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtTmp2 wtDst).isDet &&
        (copyMatProg wtT.tQB wtQB2 wtDst wtCurM).isDet)) = true
    rw [mapCell_isDet, matStabProg_isDet, copyMatProg_isDet]; rfl) rfl]; rfl

private theorem stabElemProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p q : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hal : st.read wtAlive = boolSym wtH3 true)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hHas : HasElem P st (.elem p x q M)) :
    exists stEnd : MState 33 5,
      EvalMProg S stabElemProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.heads = st.heads /\
      (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.tapes t = st.tapes t) /\
      (if (SemigroupElem.elem p x q M).IsPathIdempotent then
         stEnd.read wtAlive = boolSym wtH3 true /\ HasElem P stEnd (SemigroupElem.elem p x q M).stab
       else stEnd.read wtAlive = boolSym wtH3 false) := by
  have hQB2S : P.qBSize * P.qBSize < S := by rw [Nat.mul_succ] at hQBDiagS; omega
  cases checkPathIdemProg_eval hsp hb hQAS hQBS hQB2S hHas with | intro s1 hs1 =>
  have hb1 : WTBaseInv P w s1 := hb.of_pres (fun t ht => (congrFun hs1.2.2.1 t).trans (hb.hHeadsRaw t ht))
    (fun t ht => hs1.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  have h16_1 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s1.tapes t = st.tapes t := fun t _ hhi =>
    hs1.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
      (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
  by_cases hpid : (SemigroupElem.elem p x q M).IsPathIdempotent
  . have hOk1 : s1.read wtStepOk = boolSym wtH3 true := by rw [hs1.2.1, decide_eq_true hpid]
    have hHas1 : HasElem P s1 (.elem p x q M) := hHas.of_eq
      (hs1.2.2.2 wtP (by decide) (by decide) (by decide) (by decide))
      (congrFun hs1.2.2.1 wtX)
      (hs1.2.2.2 wtX (by decide) (by decide) (by decide) (by decide))
      (hs1.2.2.2 wtQ (by decide) (by decide) (by decide) (by decide))
      (hs1.2.2.2 wtCurM (by decide) (by decide) (by decide) (by decide))
    have hMap := mapCell_eval (t := wtX) (f := omegaStabSym wtH5) (evalMProg_inSpace hs1.1).2
    rw [hHas1.2.1, omegaStabSym_spec wtH5 x] at hMap
    let s2 := s1.write wtX (omegaSym wtH5 (Omega.stab x))
    cases matStabProg_eval (S := S) (M := M) wtH5 (by rfl) (evalMProg_inSpace hMap).2
        (hb1.hHeads wtT.tQB) (hb1.hHeads wtQB2) (hb1.hHeads wtQB3) (hb1.hHeads wtCurM)
        (hb1.hHeads wtTmp1) (hb1.hHeads wtTmp2) (hb1.hHeads wtDst) hQBS hQBDiagS
        (by dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hb1.hParsed.hQB)
        (by dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hb1.hQB2)
        (by dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hb1.hQB3)
        (by dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hHas1.2.2.2) with | intro s3 hs3 =>
    have hh3 : s3.heads = st.heads := hs3.2.2.1.trans hs1.2.2.1
    cases copyMatProg_eval_mat wtH5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (evalMProg_inSpace hs3.1).2
        ((congrFun hh3 wtT.tQB).trans (hb.hHeads wtT.tQB))
        ((congrFun hh3 wtQB2).trans (hb.hHeads wtQB2))
        ((congrFun hh3 wtDst).trans (hb.hHeads wtDst))
        ((congrFun hh3 wtCurM).trans (hb.hHeads wtCurM))
        hQBS hQB2S
        (by rw [hs3.2.2.2 wtT.tQB (by decide) (by decide) (by decide)]; dsimp only [s2, MState.write]
            rw [ite_eq_right (by decide)]; exact hb1.hParsed.hQB)
        (by rw [hs3.2.2.2 wtQB2 (by decide) (by decide) (by decide)]; dsimp only [s2, MState.write]
            rw [ite_eq_right (by decide)]; exact hb1.hQB2)
        hs3.2.1 with | intro fM hfM =>
    let s4 := s3.setTape wtCurM fM
    have hFull : EvalMProg S stabElemProg st s4 :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2 (by rw [hOk1]; rfl)
          (EvalMProg.seq hMap (EvalMProg.seq hs3.1 hfM.1))))
    refine Exists.intro s4 (And.intro hFull (And.intro
      (hb1.of_pres (fun t ht => (congrFun hh3 t).trans (hb.hHeadsRaw t ht)) (fun t ht => by
        dsimp only [s4, MState.setTape]
        rw [ite_eq_right (fin_ne_of_lt_ge ht (by decide)),
            hs3.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
              (fin_ne_of_lt_ge ht (by decide))]
        dsimp only [s2, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro hh3 (And.intro (fun t hlo hhi => by
        dsimp only [s4, MState.setTape]
        rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide)),
            hs3.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide))]
        dsimp only [s2, MState.write]
        rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact h16_1 t hlo hhi) ?_))))
    rw [ite_eq_left hpid]
    refine And.intro ?_ ?_
    . dsimp only [MState.read, s4, MState.setTape]
      rw [ite_eq_right (by decide), congrFun hh3 wtAlive,
          hs3.2.2.2 wtAlive (by decide) (by decide) (by decide)]
      dsimp only [s2, MState.write]
      rw [ite_eq_right (by decide), hs1.2.2.2 wtAlive (by decide) (by decide) (by decide) (by decide)]; exact hal
    . dsimp only [SemigroupElem.stab]; rw [ite_eq_left hpid.1]
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . dsimp only [s4, MState.setTape]
        rw [ite_eq_right (by decide), hs3.2.2.2 wtP (by decide) (by decide) (by decide)]
        dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hHas1.1
      . dsimp only [MState.read, s4, MState.setTape]
        rw [ite_eq_right (by decide), congrFun hh3 wtX, hs3.2.2.2 wtX (by decide) (by decide) (by decide)]
        dsimp only [s2, MState.write]; rw [ite_eq_left rfl, congrFun hs1.2.2.1 wtX, writeTape_self]
      . dsimp only [s4, MState.setTape]
        rw [ite_eq_right (by decide), hs3.2.2.2 wtQ (by decide) (by decide) (by decide)]
        dsimp only [s2, MState.write]; rw [ite_eq_right (by decide)]; exact hHas1.2.2.1
      . dsimp only [s4, MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2
  . have hOk1 : s1.read wtStepOk = boolSym wtH3 false := by rw [hs1.2.1, decide_eq_false hpid]
    have hWr := EvalMProg.write (t := wtAlive) (v := boolSym wtH3 false) (evalMProg_inSpace hs1.1).2
    have hFull : EvalMProg S stabElemProg st (s1.write wtAlive (boolSym wtH3 false)) :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condFalse (evalMProg_inSpace hs1.1).2
          (by rw [hOk1]; exact decide_eq_false (boolSym_false_ne_true_loc wtH3)) hWr))
    refine Exists.intro _ (And.intro hFull (And.intro
      (hb1.of_pres hb1.hHeadsRaw (fun t ht => by
        dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro hs1.2.2.1 (And.intro (fun t hlo hhi => by
        dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact h16_1 t hlo hhi) ?_))))
    rw [ite_eq_right hpid]
    dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]

private theorem stabElemProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hev : EvalMProg S stabElemProg st stEnd) :
    WTValidInv P w stEnd /\
    stEnd.heads = st.heads /\
    (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.tapes t = st.tapes t) := by
  cases eval_cond_inv_loc hev with
  | inr hF => cases hF.2; exact And.intro hv (And.intro rfl (fun _ _ _ => rfl))
  | inl hT =>
    cases hv.2 (of_decide_eq_true hT.1) with | intro cur hCur =>
    cases cur with
    | bot => cases hCur.2
    | elem p x q M =>
      cases stabElemProg_eval (evalMProg_inSpace hev).1 hv.1 (of_decide_eq_true hT.1) hQAS hQBS hQBDiagS hCur.2 with
      | intro sE hsE =>
      have hEq := evalMProg_det stabElemProg_isDet hev hsE.1; subst hEq
      refine And.intro (And.intro hsE.2.1 (fun hal => ?_)) (And.intro hsE.2.2.1 hsE.2.2.2.1)
      have hRes := hsE.2.2.2.2
      by_cases hpid : (SemigroupElem.elem p x q M).IsPathIdempotent
      . rw [ite_eq_left hpid] at hRes
        exact Exists.intro _ (And.intro (InMAsymAB.stab hCur.1 hpid) hRes.2)
      . rw [ite_eq_right hpid] at hRes
        rw [hRes] at hal; exact False.elim (boolSym_false_ne_true_loc wtH3 hal)

private def flatElemProg : MProg 33 5 :=
  .cond wtAlive (fun s => decide (s = boolSym wtH3 true))
    (.seq checkPathIdemProg
      (.cond wtStepOk (fun s => decide (s = boolSym wtH3 true))
        (.seq (matFlatProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtTmp2 wtTmp3 wtDst)
              (copyMatProg wtT.tQB wtQB2 wtDst wtCurM))
        (.write wtAlive (boolSym wtH3 false))))
    .skip

private theorem flatElemProg_isDet : flatElemProg.isDet = true := by
  dsimp only [flatElemProg, MProg.isDet]
  refine MProg.cond_isDet ?_ rfl
  change (checkPathIdemProg.isDet &&
    (MProg.cond wtStepOk _ (.seq (matFlatProg _ _ _ _ _ _ _ _ _) (copyMatProg _ _ _ _))
      (.write wtAlive _)).isDet) = true
  rw [checkPathIdemProg_isDet, MProg.cond_isDet (by
    change ((matFlatProg wtH5 wtT.tQB wtQB2 wtQB3 wtCurM wtTmp1 wtTmp2 wtTmp3 wtDst).isDet &&
      (copyMatProg wtT.tQB wtQB2 wtDst wtCurM).isDet) = true
    rw [matFlatProg_isDet, copyMatProg_isDet]; rfl) rfl]; rfl

private theorem flatElemProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p q : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hal : st.read wtAlive = boolSym wtH3 true)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hHas : HasElem P st (.elem p x q M)) :
    exists stEnd : MState 33 5,
      EvalMProg S flatElemProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.heads = st.heads /\
      (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.tapes t = st.tapes t) /\
      (if (SemigroupElem.elem p x q M).IsPathIdempotent then
         stEnd.read wtAlive = boolSym wtH3 true /\ HasElem P stEnd (SemigroupElem.elem p x q M).flat
       else stEnd.read wtAlive = boolSym wtH3 false) := by
  have hQB2S : P.qBSize * P.qBSize < S := by rw [Nat.mul_succ] at hQBDiagS; omega
  cases checkPathIdemProg_eval hsp hb hQAS hQBS hQB2S hHas with | intro s1 hs1 =>
  have hb1 : WTBaseInv P w s1 := hb.of_pres (fun t ht => (congrFun hs1.2.2.1 t).trans (hb.hHeadsRaw t ht))
    (fun t ht => hs1.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
      (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)))
  have h16_1 : forall t : Fin 33, 16 <= t.val -> t.val < 20 -> s1.tapes t = st.tapes t := fun t _ hhi =>
    hs1.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
      (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
  by_cases hpid : (SemigroupElem.elem p x q M).IsPathIdempotent
  . have hOk1 : s1.read wtStepOk = boolSym wtH3 true := by rw [hs1.2.1, decide_eq_true hpid]
    have hHas1 : HasElem P s1 (.elem p x q M) := hHas.of_eq
      (hs1.2.2.2 wtP (by decide) (by decide) (by decide) (by decide))
      (congrFun hs1.2.2.1 wtX)
      (hs1.2.2.2 wtX (by decide) (by decide) (by decide) (by decide))
      (hs1.2.2.2 wtQ (by decide) (by decide) (by decide) (by decide))
      (hs1.2.2.2 wtCurM (by decide) (by decide) (by decide) (by decide))
    cases matFlatProg_eval (S := S) (M := M) wtH5 (by rfl) (evalMProg_inSpace hs1.1).2
        (hb1.hHeads wtT.tQB) (hb1.hHeads wtQB2) (hb1.hHeads wtQB3) (hb1.hHeads wtCurM)
        (hb1.hHeads wtTmp1) (hb1.hHeads wtTmp2) (hb1.hHeads wtTmp3) (hb1.hHeads wtDst)
        hQBS hQBDiagS hb1.hParsed.hQB hb1.hQB2 hb1.hQB3 hHas1.2.2.2 with | intro s2 hs2 =>
    have hh2 : s2.heads = st.heads := hs2.2.2.1.trans hs1.2.2.1
    cases copyMatProg_eval_mat wtH5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (evalMProg_inSpace hs2.1).2
        ((congrFun hh2 wtT.tQB).trans (hb.hHeads wtT.tQB))
        ((congrFun hh2 wtQB2).trans (hb.hHeads wtQB2))
        ((congrFun hh2 wtDst).trans (hb.hHeads wtDst))
        ((congrFun hh2 wtCurM).trans (hb.hHeads wtCurM))
        hQBS hQB2S
        (by rw [hs2.2.2.2 wtT.tQB (by decide) (by decide) (by decide) (by decide)]; exact hb1.hParsed.hQB)
        (by rw [hs2.2.2.2 wtQB2 (by decide) (by decide) (by decide) (by decide)]; exact hb1.hQB2)
        hs2.2.1 with | intro fM hfM =>
    let s3 := s2.setTape wtCurM fM
    have hFull : EvalMProg S flatElemProg st s3 :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condTrue (evalMProg_inSpace hs1.1).2 (by rw [hOk1]; rfl)
          (EvalMProg.seq hs2.1 hfM.1)))
    refine Exists.intro s3 (And.intro hFull (And.intro
      (hb1.of_pres (fun t ht => (congrFun hh2 t).trans (hb.hHeadsRaw t ht)) (fun t ht => by
        dsimp only [s3, MState.setTape]
        rw [ite_eq_right (fin_ne_of_lt_ge ht (by decide)),
            hs2.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))
              (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))]))
      (And.intro hh2 (And.intro (fun t hlo hhi => by
        dsimp only [s3, MState.setTape]
        rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide)),
            hs2.2.2.2 t (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))
              (fin_ne_of_lt_ge hhi (by decide)) (fin_ne_of_lt_ge hhi (by decide))]; exact h16_1 t hlo hhi) ?_))))
    rw [ite_eq_left hpid]
    refine And.intro ?_ ?_
    . dsimp only [MState.read, s3, MState.setTape]
      rw [ite_eq_right (by decide), congrFun hh2 wtAlive,
          hs2.2.2.2 wtAlive (by decide) (by decide) (by decide) (by decide),
          hs1.2.2.2 wtAlive (by decide) (by decide) (by decide) (by decide)]; exact hal
    . dsimp only [SemigroupElem.flat]; rw [ite_eq_left hpid.1]
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . dsimp only [s3, MState.setTape]
        rw [ite_eq_right (by decide), hs2.2.2.2 wtP (by decide) (by decide) (by decide) (by decide)]; exact hHas1.1
      . dsimp only [MState.read, s3, MState.setTape]
        rw [ite_eq_right (by decide), congrFun hs2.2.2.1 wtX,
            hs2.2.2.2 wtX (by decide) (by decide) (by decide) (by decide)]; exact hHas1.2.1
      . dsimp only [s3, MState.setTape]
        rw [ite_eq_right (by decide), hs2.2.2.2 wtQ (by decide) (by decide) (by decide) (by decide)]; exact hHas1.2.2.1
      . dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hfM.2
  . have hOk1 : s1.read wtStepOk = boolSym wtH3 false := by rw [hs1.2.1, decide_eq_false hpid]
    have hWr := EvalMProg.write (t := wtAlive) (v := boolSym wtH3 false) (evalMProg_inSpace hs1.1).2
    have hFull : EvalMProg S flatElemProg st (s1.write wtAlive (boolSym wtH3 false)) :=
      EvalMProg.condTrue hsp (by rw [hal]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.condFalse (evalMProg_inSpace hs1.1).2
          (by rw [hOk1]; exact decide_eq_false (boolSym_false_ne_true_loc wtH3)) hWr))
    refine Exists.intro _ (And.intro hFull (And.intro
      (hb1.of_pres hb1.hHeadsRaw (fun t ht => by
        dsimp only [MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro hs1.2.2.1 (And.intro (fun t hlo hhi => by
        dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge hhi (by decide))]; exact h16_1 t hlo hhi) ?_))))
    rw [ite_eq_right hpid]
    dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]

private theorem flatElemProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hev : EvalMProg S flatElemProg st stEnd) :
    WTValidInv P w stEnd /\
    stEnd.heads = st.heads /\
    (forall t : Fin 33, 16 <= t.val -> t.val < 20 -> stEnd.tapes t = st.tapes t) := by
  cases eval_cond_inv_loc hev with
  | inr hF => cases hF.2; exact And.intro hv (And.intro rfl (fun _ _ _ => rfl))
  | inl hT =>
    cases hv.2 (of_decide_eq_true hT.1) with | intro cur hCur =>
    cases cur with
    | bot => cases hCur.2
    | elem p x q M =>
      cases flatElemProg_eval (evalMProg_inSpace hev).1 hv.1 (of_decide_eq_true hT.1) hQAS hQBS hQBDiagS hCur.2 with
      | intro sE hsE =>
      have hEq := evalMProg_det flatElemProg_isDet hev hsE.1; subst hEq
      refine And.intro (And.intro hsE.2.1 (fun hal => ?_)) (And.intro hsE.2.2.1 hsE.2.2.2.1)
      have hRes := hsE.2.2.2.2
      by_cases hpid : (SemigroupElem.elem p x q M).IsPathIdempotent
      . rw [ite_eq_left hpid] at hRes
        exact Exists.intro _ (And.intro (InMAsymAB.flat hCur.1 hpid) hRes.2)
      . rw [ite_eq_right hpid] at hRes
        rw [hRes] at hal; exact False.elim (boolSym_false_ne_true_loc wtH3 hal)

private def flatStepProg : MProg 33 5 :=
  .seq mulRightChainProg (.seq mulLeftChainProg flatElemProg)

private theorem flatStepProg_sound {S w : Nat} {P : MaxPlusPair} {st stEnd : MState 33 5}
    (hv : WTValidInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hev : EvalMProg S flatStepProg st stEnd) :
    WTValidInv P w stEnd /\
    stEnd.heads wtCntInner = 0 /\
    stEnd.heads wtCntOuter = st.heads wtCntOuter /\
    stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
    stEnd.heads wtStopOuter = st.heads wtStopOuter /\
    stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  have hQB2S : P.qBSize * P.qBSize < S := by rw [Nat.mul_succ] at hQBDiagS; omega
  cases hev with | @seq _ _ _ s1 _ hR hRest =>
  cases hRest with | @seq _ _ _ s2 _ hL hFl =>
  have h1 := mulRightChainProg_sound hv hhCI hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS hR
  have h2 := mulLeftChainProg_sound h1.1 h1.2.1 hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS hL
  have h3 := flatElemProg_sound h2.1 hQAS hQBS hQBDiagS hFl
  exact And.intro h3.1
    (And.intro ((congrFun h3.2.1 wtCntInner).trans h2.2.1)
    (And.intro ((congrFun h3.2.1 wtCntOuter).trans (h2.2.2.1.trans h1.2.2.1))
    (And.intro ((h3.2.2 wtCntOuter (by decide) (by decide)).trans (h2.2.2.2.1.trans h1.2.2.2.1))
    (And.intro ((congrFun h3.2.1 wtStopOuter).trans (h2.2.2.2.2.1.trans h1.2.2.2.2.1))
               ((h3.2.2 wtStopOuter (by decide) (by decide)).trans (h2.2.2.2.2.2.trans h1.2.2.2.2.2))))))

private theorem flatStepProg_complete {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {cur : SemigroupElem P.qASize P.qBSize Omega}
    (l r : Option (SemigroupElem P.qASize P.qBSize OmegaBar))
    (hsp : st.InSpace S) (hb : WTBaseInv P w st) (hhCI : st.heads wtCntInner = 0)
    (hal : st.read wtAlive = boolSym wtH3 true) (hHas : HasElem P st cur)
    (hl : forall g, l = some g -> InMBarAB P.autA P.autB g)
    (hr : forall g, r = some g -> InMBarAB P.autA P.autB g)
    (hpid : (optMulBarL l (optMulBarR cur r)).IsPathIdempotent)
    (hCardW : mBarABCard P.autA P.autB <= 2 ^ w)
    (hwS : w < S) (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hQBDiagS : P.qBSize * (P.qBSize + 1) < S)
    (hTrAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTrBS : P.sigmaSize * (P.qBSize * P.qBSize) < S) :
    exists stEnd : MState 33 5,
      EvalMProg S flatStepProg st stEnd /\
      WTBaseInv P w stEnd /\
      stEnd.read wtAlive = boolSym wtH3 true /\
      HasElem P stEnd (optMulBarL l (optMulBarR cur r)).flat /\
      stEnd.heads wtCntInner = 0 /\
      stEnd.heads wtCntOuter = st.heads wtCntOuter /\
      stEnd.tapes wtCntOuter = st.tapes wtCntOuter /\
      stEnd.heads wtStopOuter = st.heads wtStopOuter /\
      stEnd.tapes wtStopOuter = st.tapes wtStopOuter := by
  have hQB2S : P.qBSize * P.qBSize < S := by rw [Nat.mul_succ] at hQBDiagS; omega
  have hnbLR : Not (optMulBarL l (optMulBarR cur r) = .bot) := fun h0 => by rw [h0] at hpid; exact hpid
  have hnbR : Not (optMulBarR cur r = .bot) := fun h0 => by
    rw [h0] at hnbLR
    cases l with
    | none => exact hnbLR rfl
    | some g => cases g <;> exact hnbLR rfl
  cases mulRightChainProg_opt_complete r hsp hb hhCI hal hHas hr hCardW hnbR
      hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS with | intro s1 hs1 =>
  cases mulLeftChainProg_opt_complete l (evalMProg_inSpace hs1.1).2 hs1.2.1 hs1.2.2.2.2.1 hs1.2.2.1 hs1.2.2.2.1
      hl hCardW hnbLR hwS hSigS hQAS hQBS hQB2S hTrAS hTrBS with | intro s2 hs2 =>
  cases hLR : optMulBarL l (optMulBarR cur r) with
  | bot => exact absurd hLR hnbLR
  | elem p x q M =>
    have hHas2 : HasElem P s2 (.elem p x q M) := by rw [<- hLR]; exact hs2.2.2.2.1
    have hpid2 : (SemigroupElem.elem p x q M).IsPathIdempotent := by rw [<- hLR]; exact hpid
    cases flatElemProg_eval (evalMProg_inSpace hs2.1).2 hs2.2.1 hs2.2.2.1 hQAS hQBS hQBDiagS hHas2 with
    | intro s3 hs3 =>
    have hRes := hs3.2.2.2.2; rw [ite_eq_left hpid2] at hRes
    refine Exists.intro s3 (And.intro (EvalMProg.seq hs1.1 (EvalMProg.seq hs2.1 hs3.1))
      (And.intro hs3.2.1 (And.intro hRes.1 (And.intro hRes.2
        (And.intro ((congrFun hs3.2.2.1 wtCntInner).trans hs2.2.2.2.2.1)
        (And.intro ((congrFun hs3.2.2.1 wtCntOuter).trans (hs2.2.2.2.2.2.1.trans hs1.2.2.2.2.2.1))
        (And.intro ((hs3.2.2.2.1 wtCntOuter (by decide) (by decide)).trans (hs2.2.2.2.2.2.2.1.trans hs1.2.2.2.2.2.2.1))
        (And.intro ((congrFun hs3.2.2.1 wtStopOuter).trans (hs2.2.2.2.2.2.2.2.1.trans hs1.2.2.2.2.2.2.2.1))
                   ((hs3.2.2.2.1 wtStopOuter (by decide) (by decide)).trans
                     (hs2.2.2.2.2.2.2.2.2.trans hs1.2.2.2.2.2.2.2.2))))))))))

/-! ## Section 4: Witness Checker, Full Tractable Witness `MProg`, and `Theorem 3.2` -/

private theorem write_write_self_wt {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v1 v2 : Fin alpha) :
    (st.write t v1).write t v2 = st.write t v2 := by
  dsimp only [MState.write]; congr 1; funext t'; by_cases h : t' = t
  . subst h; simp only [ite_true]; funext i; by_cases hi : i = st.heads t'
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
  . simp only [ite_eq_right h]

private theorem setHead_write_ne_wt {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (p : Nat) (v : Fin alpha) :
    (st.setHead t1 p).write t2 v = (st.write t2 v).setHead t1 p := by
  dsimp only [MState.setHead, MState.write]; congr 1; funext t'; by_cases h : t' = t2
  . subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => hne e.symm)]
  . rw [ite_eq_right h, ite_eq_right h]

private def checkMatBProg : MProg 33 5 :=
  .seq (forUnary wtT.tQB
          (.seq (forUnary wtQB2
                  (.seq (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
                          (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
                            (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
                              (.write wtAcc (boolSym wtH3 false)) .skip)
                            .skip)
                          .skip)
                        (.seq (.move wtT.tFinalB .right) (.move wtCurM .right))))
                (.seq (rewind wtT.tFinalB) (.move wtT.tInitB .right))))
       (.seq (rewind wtT.tInitB) (rewind wtCurM))

private theorem checkMatBProg_isDet : checkMatBProg.isDet = true := by
  dsimp only [checkMatBProg, MProg.isDet]
  have hCond : (MProg.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip).isDet = true :=
    MProg.cond_isDet (MProg.cond_isDet (MProg.cond_isDet rfl rfl) rfl) rfl
  have hIn : (forUnary wtQB2 (.seq (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip)
      (.seq (.move wtT.tFinalB .right) (.move wtCurM .right)))).isDet = true := by
    refine forUnary_isDet ?_
    change ((MProg.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip).isDet && true) = true
    rw [hCond]; rfl
  have hOut : (forUnary wtT.tQB (.seq (forUnary wtQB2 (.seq (.cond wtT.tInitB
      (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip)
      (.seq (.move wtT.tFinalB .right) (.move wtCurM .right))))
      (.seq (rewind wtT.tFinalB) (.move wtT.tInitB .right)))).isDet = true := by
    refine forUnary_isDet ?_
    change ((forUnary wtQB2 (.seq (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip)
      (.seq (.move wtT.tFinalB .right) (.move wtCurM .right)))).isDet &&
      ((rewind wtT.tFinalB).isDet && true)) = true
    rw [hIn, rewind_isDet]; rfl
  rw [hOut, rewind_isDet, rewind_isDet]; rfl

private theorem checkMatBProg_eval {S w : Nat} {P : MaxPlusPair} {M : Mat Omega P.qBSize P.qBSize}
    {st : MState 33 5} {b0 : Bool}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hQBS : P.qBSize < S) (hQB2S : P.qBSize * P.qBSize < S)
    (hM : IsOmegaMatTape wtH5 (st.tapes wtCurM) M)
    (hAcc0 : st.read wtAcc = boolSym wtH3 b0) :
    EvalMProg S checkMatBProg st
      (st.write wtAcc (boolSym wtH3 (b0 && decide (forall i j : Fin P.qBSize,
        Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one)))) := by
  let okUp (iL jL : Nat) : Bool :=
    b0 && decide (forall i j : Fin P.qBSize, (i.val < iL \/ (i.val = iL /\ j.val < jL)) ->
      Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one)
  have hOk0 : okUp 0 0 = b0 := by
    dsimp only [okUp]
    rw [decide_eq_true (fun _ _ h => by omega), Bool.and_true]
  have hOkRow : forall i, okUp i P.qBSize = okUp (i + 1) 0 := by
    intro i; dsimp only [okUp]; congr 1
    by_cases hp : forall i' j' : Fin P.qBSize, (i'.val < i \/ (i'.val = i /\ j'.val < P.qBSize)) ->
        Not (P.autB.init i' = NMax.negInf) -> Not (P.autB.final j' = NMax.negInf) -> Omega.le (M i' j') .one
    . rw [decide_eq_true hp, decide_eq_true (fun i' j' h => hp i' j' (by
        cases h with
        | inl hlt =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
          | inl he => exact Or.inr (And.intro he j'.isLt)
          | inr hl => exact Or.inl hl
        | inr hr => omega))]
    . rw [decide_eq_false hp, decide_eq_false (fun hq => hp (fun i' j' h => hq i' j' (by
        cases h with | inl hl => exact Or.inl (by omega) | inr hr => exact Or.inl (by omega))))]
  have hOkAll : okUp P.qBSize 0 = (b0 && decide (forall i j : Fin P.qBSize,
      Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one)) := by
    dsimp only [okUp]; congr 1
    by_cases hp : forall i j : Fin P.qBSize, Not (P.autB.init i = NMax.negInf) ->
        Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one
    . rw [decide_eq_true hp, decide_eq_true (fun i j _ => hp i j)]
    . rw [decide_eq_false hp, decide_eq_false (fun hq => hp (fun i j => hq i j (Or.inl i.isLt)))]
  let invI (i : Nat) : MState 33 5 :=
    (((st.write wtAcc (boolSym wtH3 (okUp i 0))).setHead wtT.tQB i).setHead wtT.tInitB i).setHead wtCurM (i * P.qBSize)
  have hInvI0 : invI 0 = st := by
    dsimp only [invI]; rw [hOk0, Nat.zero_mul]
    have hws : st.write wtAcc (boolSym wtH3 b0) = st := by
      cases st with | mk hds tps =>
      dsimp only [MState.write, MState.read] at hAcc0 |-; congr 1; funext t'
      by_cases ht : t' = wtAcc
      . subst ht; rw [ite_eq_left rfl, <- hAcc0, writeTape_same]
      . exact ite_eq_right ht
    rw [hws]
    have h1 : st.setHead wtT.tQB 0 = st := by rw [<- hb.hHeads wtT.tQB, st.setHead_same wtT.tQB]
    have h2 : st.setHead wtT.tInitB 0 = st := by rw [<- hb.hHeads wtT.tInitB, st.setHead_same wtT.tInitB]
    have h3 : st.setHead wtCurM 0 = st := by rw [<- hb.hHeads wtCurM, st.setHead_same wtCurM]
    rw [h1, h2, h3]
  have hForI : EvalMProg S (forUnary wtT.tQB
      (.seq (forUnary wtQB2
              (.seq (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
                      (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
                        (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
                          (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip)
                    (.seq (.move wtT.tFinalB .right) (.move wtCurM .right))))
            (.seq (rewind wtT.tFinalB) (.move wtT.tInitB .right))))
      (invI 0) ((invI P.qBSize).setHead wtT.tQB 0) := by
    refine forUnary_eval (inv := invI) (by rw [hInvI0]; exact hsp)
      (by rw [hInvI0]; exact hb.hHeads wtT.tQB) hQBS (by rw [hInvI0]; exact hb.hParsed.hQB) ?_
    intro i hi hspi _ _
    let fi : Fin P.qBSize := Fin.mk i hi
    let invJ (j : Nat) : MState 33 5 :=
      (((((st.write wtAcc (boolSym wtH3 (okUp i j))).setHead wtT.tQB i).setHead wtT.tInitB i).setHead wtQB2 j).setHead
        wtT.tFinalB j).setHead wtCurM (i * P.qBSize + j)
    have hInvJ0 : invJ 0 = invI i := by
      dsimp only [invJ, invI, MState.setHead]; rw [Nat.add_zero]; congr 1
      funext t'; by_cases hC : t' = wtCurM
      . subst hC; simp only [ite_true]
      . by_cases hF : t' = wtT.tFinalB
        . subst hF; simp only [ite_true, ite_eq_right hC, ite_eq_right (by decide : Not (wtT.tFinalB = wtT.tInitB)),
            ite_eq_right (by decide : Not (wtT.tFinalB = wtT.tQB))]; exact (hb.hHeads wtT.tFinalB).symm
        . by_cases hQ2 : t' = wtQB2
          . subst hQ2; simp only [ite_true, ite_eq_right hC, ite_eq_right hF,
              ite_eq_right (by decide : Not (wtQB2 = wtT.tInitB)),
              ite_eq_right (by decide : Not (wtQB2 = wtT.tQB))]; exact (hb.hHeads wtQB2).symm
          . simp only [ite_eq_right hC, ite_eq_right hF, ite_eq_right hQ2]
    have hForJ : EvalMProg S (forUnary wtQB2
        (.seq (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
                (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
                  (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
                    (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip)
              (.seq (.move wtT.tFinalB .right) (.move wtCurM .right))))
        (invJ 0) ((invJ P.qBSize).setHead wtQB2 0) := by
      refine forUnary_eval (inv := invJ) (by rw [hInvJ0]; exact hspi)
        (by rw [hInvJ0]; dsimp only [invI, MState.setHead, MState.write]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hb.hHeads wtQB2)
        hQBS (by rw [hInvJ0]; dsimp only [invI, MState.setHead, MState.write]
                 rw [ite_eq_right (by decide)]; exact hb.hQB2) ?_
      intro j hj hspj _ _
      let fj : Fin P.qBSize := Fin.mk j hj
      have hRdIB : (invJ j).read wtT.tInitB = omegaBarSym wtH5 (NMax.bar (P.autB.init fi)) := by
        dsimp only [MState.read, invJ, MState.setHead, MState.write]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, ite_eq_right (by decide)]
        exact hb.hParsed.hInitB fi
      have hRdFB : (invJ j).read wtT.tFinalB = omegaBarSym wtH5 (NMax.bar (P.autB.final fj)) := by
        dsimp only [MState.read, invJ, MState.setHead, MState.write]
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
        exact hb.hParsed.hFinalB fj
      have hRdM : (invJ j).read wtCurM = omegaSym wtH5 (M fi fj) := by
        dsimp only [MState.read, invJ, MState.setHead, MState.write]
        rw [ite_eq_left rfl, ite_eq_right (by decide)]; exact hM fi fj
      have hIdxBnd : i * P.qBSize + j + 1 < S := by
        have h1 : (i + 1) * P.qBSize <= P.qBSize * P.qBSize := Nat.mul_le_mul_right P.qBSize hi
        rw [Nat.succ_mul] at h1; omega
      let sPostCond : MState 33 5 :=
        (((((st.write wtAcc (boolSym wtH3 (okUp i (j + 1)))).setHead wtT.tQB i).setHead wtT.tInitB i).setHead
          wtQB2 j).setHead wtT.tFinalB j).setHead wtCurM (i * P.qBSize + j)
      have hSameOfOk : okUp i (j + 1) = okUp i j -> sPostCond = invJ j := fun h => by
        dsimp only [sPostCond, invJ]; rw [h]
      have hFalseWrite : okUp i (j + 1) = false -> (invJ j).write wtAcc (boolSym wtH3 false) = sPostCond := fun h => by
        dsimp only [invJ, sPostCond]; rw [h]
        rw [setHead_write_ne_wt _ (by decide), setHead_write_ne_wt _ (by decide), setHead_write_ne_wt _ (by decide),
            setHead_write_ne_wt _ (by decide), setHead_write_ne_wt _ (by decide), write_write_self_wt]
      have hCondEv : EvalMProg S
          (.cond wtT.tInitB (fun a => decide (Not (a = omegaSym wtH5 .negInf)))
            (.cond wtT.tFinalB (fun b => decide (Not (b = omegaSym wtH5 .negInf)))
              (.cond wtCurM (fun m => decide (m = omegaSym wtH5 .infty))
                (.write wtAcc (boolSym wtH3 false)) .skip) .skip) .skip) (invJ j) sPostCond := by
        by_cases hI : P.autB.init fi = NMax.negInf
        . have hOkEq : okUp i (j + 1) = okUp i j := by
            dsimp only [okUp]; congr 1
            by_cases hp : forall i' j' : Fin P.qBSize, (i'.val < i \/ (i'.val = i /\ j'.val < j)) ->
                Not (P.autB.init i' = NMax.negInf) -> Not (P.autB.final j' = NMax.negInf) -> Omega.le (M i' j') .one
            . rw [decide_eq_true hp, decide_eq_true (fun i' j' h hni hnf => by
                cases h with
                | inl hlt => exact hp i' j' (Or.inl hlt) hni hnf
                | inr hr =>
                  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr.2) with
                  | inl hje =>
                    have hiEq : i' = fi := Fin.ext hr.1
                    rw [hiEq] at hni; exact absurd hI hni
                  | inr hjl => exact hp i' j' (Or.inr (And.intro hr.1 hjl)) hni hnf)]
            . rw [decide_eq_false hp, decide_eq_false (fun hq => hp (fun i' j' h => hq i' j' (by
                cases h with | inl hl => exact Or.inl hl | inr hr => exact Or.inr (And.intro hr.1 (by omega)))))]
          rw [hSameOfOk hOkEq]
          exact EvalMProg.condFalse hspj
            (by rw [hRdIB, (omegaBarSym_negInf_iff_loc wtH5 _).mpr hI]; decide) (EvalMProg.skip hspj)
        . refine EvalMProg.condTrue hspj
            (by rw [hRdIB]; exact decide_eq_true (fun h => hI ((omegaBarSym_negInf_iff_loc wtH5 _).mp h))) ?_
          by_cases hF : P.autB.final fj = NMax.negInf
          . have hOkEq : okUp i (j + 1) = okUp i j := by
              dsimp only [okUp]; congr 1
              by_cases hp : forall i' j' : Fin P.qBSize, (i'.val < i \/ (i'.val = i /\ j'.val < j)) ->
                  Not (P.autB.init i' = NMax.negInf) -> Not (P.autB.final j' = NMax.negInf) -> Omega.le (M i' j') .one
              . rw [decide_eq_true hp, decide_eq_true (fun i' j' h hni hnf => by
                  cases h with
                  | inl hlt => exact hp i' j' (Or.inl hlt) hni hnf
                  | inr hr =>
                    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr.2) with
                    | inl hje =>
                      have hjEq : j' = fj := Fin.ext hje
                      rw [hjEq] at hnf; exact absurd hF hnf
                    | inr hjl => exact hp i' j' (Or.inr (And.intro hr.1 hjl)) hni hnf)]
              . rw [decide_eq_false hp, decide_eq_false (fun hq => hp (fun i' j' h => hq i' j' (by
                  cases h with | inl hl => exact Or.inl hl | inr hr => exact Or.inr (And.intro hr.1 (by omega)))))]
            rw [hSameOfOk hOkEq]
            exact EvalMProg.condFalse hspj
              (by rw [hRdFB, (omegaBarSym_negInf_iff_loc wtH5 _).mpr hF]; decide) (EvalMProg.skip hspj)
          . refine EvalMProg.condTrue hspj
              (by rw [hRdFB]; exact decide_eq_true (fun h => hF ((omegaBarSym_negInf_iff_loc wtH5 _).mp h))) ?_
            by_cases hInf : M fi fj = .infty
            . have hOkF : okUp i (j + 1) = false := by
                dsimp only [okUp]
                rw [decide_eq_false (fun hq => by
                  have hle := hq fi fj (Or.inr (And.intro rfl (Nat.lt_succ_self j))) hI hF
                  exact (omega_le_one_iff_ne_infty (M fi fj)).mp hle hInf), Bool.and_false]
              rw [<- hFalseWrite hOkF]
              exact EvalMProg.condTrue hspj (by rw [hRdM, hInf]; rfl) (EvalMProg.write hspj)
            . have hOkEq : okUp i (j + 1) = okUp i j := by
                dsimp only [okUp]; congr 1
                by_cases hp : forall i' j' : Fin P.qBSize, (i'.val < i \/ (i'.val = i /\ j'.val < j)) ->
                    Not (P.autB.init i' = NMax.negInf) -> Not (P.autB.final j' = NMax.negInf) -> Omega.le (M i' j') .one
                . rw [decide_eq_true hp, decide_eq_true (fun i' j' h hni hnf => by
                    cases h with
                    | inl hlt => exact hp i' j' (Or.inl hlt) hni hnf
                    | inr hr =>
                      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr.2) with
                      | inl hje =>
                        have hiEq : i' = fi := Fin.ext hr.1
                        have hjEq : j' = fj := Fin.ext hje
                        rw [hiEq, hjEq]; exact (omega_le_one_iff_ne_infty _).mpr hInf
                      | inr hjl => exact hp i' j' (Or.inr (And.intro hr.1 hjl)) hni hnf)]
                . rw [decide_eq_false hp, decide_eq_false (fun hq => hp (fun i' j' h => hq i' j' (by
                    cases h with | inl hl => exact Or.inl hl | inr hr => exact Or.inr (And.intro hr.1 (by omega)))))]
              rw [hSameOfOk hOkEq]
              exact EvalMProg.condFalse hspj
                (by rw [hRdM]; exact decide_eq_false (fun h => hInf (omegaSym_inj wtH5 h))) (EvalMProg.skip hspj)
      have hm1 := EvalMProg.move (t := wtT.tFinalB) (mv := .right) (evalMProg_inSpace hCondEv).2 (by
        dsimp only [sPostCond, MState.setHead, MState.write, applyMove]
        rw [ite_eq_right (by decide), ite_eq_left rfl]; omega)
      have hm2 := EvalMProg.move (t := wtCurM) (mv := .right) (evalMProg_inSpace hm1).2 (by
        dsimp only [MState.move, sPostCond, MState.setHead, MState.write, applyMove]
        rw [ite_eq_right (by decide), ite_eq_left rfl]; omega)
      refine Exists.intro _ (And.intro (EvalMProg.seq hCondEv (EvalMProg.seq hm1 hm2))
        (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [MState.move, sPostCond, MState.setHead, MState.write]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl]
      . dsimp only [MState.move, sPostCond, MState.setHead, MState.write]
        rw [ite_eq_right (by decide)]; rw [hInvJ0]; dsimp only [invI, MState.setHead, MState.write]
        rw [ite_eq_right (by decide)]
      . dsimp only [invJ, MState.move, sPostCond, MState.setHead, MState.write, applyMove]; congr 1
        funext t'; by_cases hC : t' = wtCurM
        . subst hC; simp only [ite_true, ite_eq_right (by decide : Not (wtCurM = wtQB2)),
            ite_eq_right (by decide : Not (wtCurM = wtT.tFinalB))]; omega
        . by_cases hF : t' = wtT.tFinalB
          . subst hF; simp only [ite_true, ite_eq_right hC, ite_eq_right (by decide : Not (wtT.tFinalB = wtQB2))]
          . by_cases hQ2 : t' = wtQB2
            . subst hQ2; simp only [ite_true, ite_eq_right hC, ite_eq_right hF]
            . by_cases hIB : t' = wtT.tInitB
              . subst hIB; simp only [ite_true, ite_eq_right hC, ite_eq_right hF, ite_eq_right hQ2]
              . by_cases hQ1 : t' = wtT.tQB
                . subst hQ1; simp only [ite_true, ite_eq_right hC, ite_eq_right hF, ite_eq_right hQ2, ite_eq_right hIB]
                . simp only [ite_eq_right hC, ite_eq_right hF, ite_eq_right hQ2, ite_eq_right hIB, ite_eq_right hQ1]
    rw [hInvJ0] at hForJ
    have hRewFB := rewind_eval (t := wtT.tFinalB) (evalMProg_inSpace hForJ).2
    have hMvIB := EvalMProg.move (t := wtT.tInitB) (mv := .right) (evalMProg_inSpace hRewFB).2 (by
      dsimp only [invJ, MState.setHead, MState.write, applyMove]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hForJ (EvalMProg.seq hRewFB hMvIB))
      (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, invJ, MState.setHead, MState.write]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl]
    . dsimp only [MState.move, invJ, MState.setHead, MState.write]
      rw [ite_eq_right (by decide), hInvI0]
    . dsimp only [invI, invJ, MState.move, MState.setHead, MState.write, applyMove]
      rw [hOkRow i]; congr 1
      funext t'; by_cases hC : t' = wtCurM
      . subst hC; simp only [ite_true, ite_eq_right (by decide : Not (wtCurM = wtT.tQB)),
          ite_eq_right (by decide : Not (wtCurM = wtT.tInitB)),
          ite_eq_right (by decide : Not (wtCurM = wtT.tFinalB)),
          ite_eq_right (by decide : Not (wtCurM = wtQB2))]; rw [Nat.succ_mul]
      . by_cases hIB : t' = wtT.tInitB
        . subst hIB; simp only [ite_true, ite_eq_right hC,
            ite_eq_right (by decide : Not (wtT.tInitB = wtT.tFinalB)),
            ite_eq_right (by decide : Not (wtT.tInitB = wtQB2)),
            ite_eq_right (by decide : Not (wtT.tInitB = wtT.tQB))]
        . by_cases hQ1 : t' = wtT.tQB
          . subst hQ1; simp only [ite_true, ite_eq_right hC, ite_eq_right hIB,
              ite_eq_right (by decide : Not (wtT.tQB = wtT.tFinalB)),
              ite_eq_right (by decide : Not (wtT.tQB = wtQB2))]
          . by_cases hF : t' = wtT.tFinalB
            . subst hF; simp only [ite_true, ite_eq_right hC, ite_eq_right hIB, ite_eq_right hQ1]
              exact (hb.hHeads wtT.tFinalB).symm
            . by_cases hQ2 : t' = wtQB2
              . subst hQ2; simp only [ite_true, ite_eq_right hC, ite_eq_right hIB, ite_eq_right hQ1, ite_eq_right hF]
                exact (hb.hHeads wtQB2).symm
              . simp only [ite_eq_right hC, ite_eq_right hIB, ite_eq_right hQ1, ite_eq_right hF, ite_eq_right hQ2]
  rw [hInvI0] at hForI
  have hRew1 := rewind_eval (t := wtT.tInitB) (evalMProg_inSpace hForI).2
  have hRew2 := rewind_eval (t := wtCurM) (evalMProg_inSpace hRew1).2
  have hEnd : (((invI P.qBSize).setHead wtT.tQB 0).setHead wtT.tInitB 0).setHead wtCurM 0 =
      st.write wtAcc (boolSym wtH3 (b0 && decide (forall i j : Fin P.qBSize,
        Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one))) := by
    dsimp only [invI, MState.setHead]; rw [hOkAll]; congr 1
    funext t'; by_cases hC : t' = wtCurM
    . subst hC; simp only [ite_true]; exact (hb.hHeads wtCurM).symm
    . by_cases hIB : t' = wtT.tInitB
      . subst hIB; simp only [ite_true, ite_eq_right hC]; exact (hb.hHeads wtT.tInitB).symm
      . by_cases hQ1 : t' = wtT.tQB
        . subst hQ1; simp only [ite_true, ite_eq_right hC, ite_eq_right hIB]; exact (hb.hHeads wtT.tQB).symm
        . simp only [ite_eq_right hC, ite_eq_right hIB, ite_eq_right hQ1]; rfl
  rw [hEnd] at hRew2
  exact EvalMProg.seq hForI (EvalMProg.seq hRew1 hRew2)

/-- Deterministic `MProg` checking whether the active semigroup element `(p, x, q, M)` satisfies
    all witness conditions of `Definition 5.1`, storing the boolean outcome in `wtAcc`. -/
def checkWitnessProg : MProg 33 5 :=
  .cond wtAlive (fun s => decide (s = boolSym wtH3 true))
    (.seq (.write wtAcc (boolSym wtH3 true))
      (.seq (seek1D wtP wtT.tInitA)
        (.seq (.cond wtT.tInitA (fun s => decide (s = omegaSym wtH5 .negInf))
                (.write wtAcc (boolSym wtH3 false)) .skip)
          (.seq (rewind wtT.tInitA)
            (.seq (seek1D wtQ wtT.tFinalA)
              (.seq (.cond wtT.tFinalA (fun s => decide (s = omegaSym wtH5 .negInf))
                      (.write wtAcc (boolSym wtH3 false)) .skip)
                (.seq (rewind wtT.tFinalA)
                  (.seq (.cond wtX (fun s => decide (s = omegaSym wtH5 .infty))
                          .skip (.write wtAcc (boolSym wtH3 false)))
                        checkMatBProg))))))))
    (.write wtAcc (boolSym wtH3 false))

/-- `checkWitnessProg` is deterministic. -/
theorem checkWitnessProg_isDet : checkWitnessProg.isDet = true := by
  dsimp only [checkWitnessProg, MProg.isDet]
  refine MProg.cond_isDet ?_ rfl
  change (true && ((seek1D wtP wtT.tInitA).isDet &&
    ((MProg.cond wtT.tInitA _ (.write wtAcc _) .skip).isDet &&
      ((rewind wtT.tInitA).isDet && ((seek1D wtQ wtT.tFinalA).isDet &&
        ((MProg.cond wtT.tFinalA _ (.write wtAcc _) .skip).isDet &&
          ((rewind wtT.tFinalA).isDet &&
            ((MProg.cond wtX _ .skip (.write wtAcc _)).isDet && checkMatBProg.isDet)))))))) = true
  rw [seek1D_isDet, MProg.cond_isDet rfl rfl, rewind_isDet, seek1D_isDet, MProg.cond_isDet rfl rfl,
      rewind_isDet, MProg.cond_isDet rfl rfl, checkMatBProg_isDet]; rfl

private theorem checkWitnessProg_eval {S w : Nat} {P : MaxPlusPair} {st : MState 33 5}
    {p q : Fin P.qASize} {x : Omega} {M : Mat Omega P.qBSize P.qBSize}
    (hsp : st.InSpace S) (hb : WTBaseInv P w st)
    (hal : st.read wtAlive = boolSym wtH3 true)
    (hQAS : P.qASize < S) (hQBS : P.qBSize < S) (hQB2S : P.qBSize * P.qBSize < S)
    (hHas : HasElem P st (.elem p x q M)) :
    EvalMProg S checkWitnessProg st
      (st.write wtAcc (boolSym wtH3 (decide (Not (P.autA.init p = NMax.negInf) /\
        Not (P.autA.final q = NMax.negInf) /\ x = Omega.infty /\
        forall i j : Fin P.qBSize,
          Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one)))) := by
  have hW0 := EvalMProg.write (t := wtAcc) (v := boolSym wtH3 true) hsp
  let s0 := st.write wtAcc (boolSym wtH3 true)
  have hSk1 := seek1D_eval (S := S) (n := p.val) (tIdx := wtP) (tDst := wtT.tInitA) (by decide)
    (evalMProg_inSpace hW0).2 (hb.hHeads wtP) (Nat.lt_trans p.isLt hQAS)
    (by dsimp only [s0, MState.write]; rw [ite_eq_right (by decide)]; exact hHas.1)
    (by dsimp only [s0, MState.write]; rw [hb.hHeads wtT.tInitA, Nat.zero_add]; exact Nat.lt_trans p.isLt hQAS)
  let b1 : Bool := decide (Not (P.autA.init p = NMax.negInf))
  have hRdIA : (s0.setHead wtT.tInitA (s0.heads wtT.tInitA + p.val)).read wtT.tInitA =
      omegaBarSym wtH5 (NMax.bar (P.autA.init p)) := by
    dsimp only [MState.read, MState.setHead, s0, MState.write]
    rw [ite_eq_left rfl, hb.hHeads wtT.tInitA, Nat.zero_add, ite_eq_right (by decide)]
    exact hb.hParsed.hInitA p
  let s1 := (st.write wtAcc (boolSym wtH3 b1)).setHead wtT.tInitA (s0.heads wtT.tInitA + p.val)
  have hC1 : EvalMProg S (.cond wtT.tInitA (fun s => decide (s = omegaSym wtH5 .negInf))
      (.write wtAcc (boolSym wtH3 false)) .skip)
      (s0.setHead wtT.tInitA (s0.heads wtT.tInitA + p.val)) s1 := by
    by_cases hp : P.autA.init p = NMax.negInf
    . have hb1F : b1 = false := decide_eq_false (fun h => h hp)
      have heq : (s0.setHead wtT.tInitA (s0.heads wtT.tInitA + p.val)).write wtAcc (boolSym wtH3 false) = s1 := by
        dsimp only [s0, s1]; rw [hb1F, setHead_write_ne_wt _ (by decide), write_write_self_wt]
      rw [<- heq]
      exact EvalMProg.condTrue (evalMProg_inSpace hSk1).2
        (by rw [hRdIA, (omegaBarSym_negInf_iff_loc wtH5 _).mpr hp]; rfl)
        (EvalMProg.write (evalMProg_inSpace hSk1).2)
    . have hb1T : b1 = true := decide_eq_true hp
      have heq : s1 = s0.setHead wtT.tInitA (s0.heads wtT.tInitA + p.val) := by
        dsimp only [s1, s0]; rw [hb1T]
      rw [heq]
      exact EvalMProg.condFalse (evalMProg_inSpace hSk1).2
        (by rw [hRdIA]; exact decide_eq_false (fun h => hp ((omegaBarSym_negInf_iff_loc wtH5 _).mp h)))
        (EvalMProg.skip (evalMProg_inSpace hSk1).2)
  have hRew1 := rewind_eval (t := wtT.tInitA) (evalMProg_inSpace hC1).2
  have hS1Rew : s1.setHead wtT.tInitA 0 = st.write wtAcc (boolSym wtH3 b1) := by
    dsimp only [s1]; rw [MState.setHead_setHead]
    have hhd : (st.write wtAcc (boolSym wtH3 b1)).heads wtT.tInitA = 0 := hb.hHeads wtT.tInitA
    rw [<- hhd, MState.setHead_same]
  rw [hS1Rew] at hRew1
  let s1' := st.write wtAcc (boolSym wtH3 b1)
  have hSk2 := seek1D_eval (S := S) (n := q.val) (tIdx := wtQ) (tDst := wtT.tFinalA) (by decide)
    (evalMProg_inSpace hRew1).2 (hb.hHeads wtQ) (Nat.lt_trans q.isLt hQAS)
    (by dsimp only [s1', MState.write]; rw [ite_eq_right (by decide)]; exact hHas.2.2.1)
    (by dsimp only [s1', MState.write]; rw [hb.hHeads wtT.tFinalA, Nat.zero_add]; exact Nat.lt_trans q.isLt hQAS)
  let b2 : Bool := b1 && decide (Not (P.autA.final q = NMax.negInf))
  have hRdFA : (s1'.setHead wtT.tFinalA (s1'.heads wtT.tFinalA + q.val)).read wtT.tFinalA =
      omegaBarSym wtH5 (NMax.bar (P.autA.final q)) := by
    dsimp only [MState.read, MState.setHead, s1', MState.write]
    rw [ite_eq_left rfl, hb.hHeads wtT.tFinalA, Nat.zero_add, ite_eq_right (by decide)]
    exact hb.hParsed.hFinalA q
  let s2 := (st.write wtAcc (boolSym wtH3 b2)).setHead wtT.tFinalA (s1'.heads wtT.tFinalA + q.val)
  have hC2 : EvalMProg S (.cond wtT.tFinalA (fun s => decide (s = omegaSym wtH5 .negInf))
      (.write wtAcc (boolSym wtH3 false)) .skip)
      (s1'.setHead wtT.tFinalA (s1'.heads wtT.tFinalA + q.val)) s2 := by
    by_cases hq : P.autA.final q = NMax.negInf
    . have hb2F : b2 = false := by dsimp only [b2]; rw [decide_eq_false (fun h => h hq), Bool.and_false]
      have heq : (s1'.setHead wtT.tFinalA (s1'.heads wtT.tFinalA + q.val)).write wtAcc (boolSym wtH3 false) = s2 := by
        dsimp only [s1', s2]; rw [hb2F, setHead_write_ne_wt _ (by decide), write_write_self_wt]
      rw [<- heq]
      exact EvalMProg.condTrue (evalMProg_inSpace hSk2).2
        (by rw [hRdFA, (omegaBarSym_negInf_iff_loc wtH5 _).mpr hq]; rfl)
        (EvalMProg.write (evalMProg_inSpace hSk2).2)
    . have hb2Eq : b2 = b1 := by dsimp only [b2]; rw [decide_eq_true hq, Bool.and_true]
      have heq : s2 = s1'.setHead wtT.tFinalA (s1'.heads wtT.tFinalA + q.val) := by
        dsimp only [s2, s1']; rw [hb2Eq]
      rw [heq]
      exact EvalMProg.condFalse (evalMProg_inSpace hSk2).2
        (by rw [hRdFA]; exact decide_eq_false (fun h => hq ((omegaBarSym_negInf_iff_loc wtH5 _).mp h)))
        (EvalMProg.skip (evalMProg_inSpace hSk2).2)
  have hRew2 := rewind_eval (t := wtT.tFinalA) (evalMProg_inSpace hC2).2
  have hS2Rew : s2.setHead wtT.tFinalA 0 = st.write wtAcc (boolSym wtH3 b2) := by
    dsimp only [s2]; rw [MState.setHead_setHead]
    have hhd : (st.write wtAcc (boolSym wtH3 b2)).heads wtT.tFinalA = 0 := hb.hHeads wtT.tFinalA
    rw [<- hhd, MState.setHead_same]
  rw [hS2Rew] at hRew2
  let s2' := st.write wtAcc (boolSym wtH3 b2)
  let b3 : Bool := b2 && decide (x = Omega.infty)
  have hRdX : s2'.read wtX = omegaSym wtH5 x := by
    dsimp only [MState.read, s2', MState.write]; rw [ite_eq_right (by decide)]; exact hHas.2.1
  have hC3 : EvalMProg S (.cond wtX (fun s => decide (s = omegaSym wtH5 .infty))
      .skip (.write wtAcc (boolSym wtH3 false))) s2' (st.write wtAcc (boolSym wtH3 b3)) := by
    by_cases hx : x = Omega.infty
    . have hb3Eq : b3 = b2 := by dsimp only [b3]; rw [decide_eq_true hx, Bool.and_true]
      rw [hb3Eq]
      exact EvalMProg.condTrue (evalMProg_inSpace hRew2).2 (by rw [hRdX, hx]; rfl)
        (EvalMProg.skip (evalMProg_inSpace hRew2).2)
    . have hb3F : b3 = false := by dsimp only [b3]; rw [decide_eq_false hx, Bool.and_false]
      rw [hb3F, <- write_write_self_wt st wtAcc (boolSym wtH3 b2) (boolSym wtH3 false)]
      exact EvalMProg.condFalse (evalMProg_inSpace hRew2).2
        (by rw [hRdX]; exact decide_eq_false (fun h => hx (omegaSym_inj wtH5 h)))
        (EvalMProg.write (evalMProg_inSpace hRew2).2)
  let s3 := st.write wtAcc (boolSym wtH3 b3)
  have hb3 : WTBaseInv P w s3 := hb.of_pres hb.hHeadsRaw (fun t ht => by
    dsimp only [s3, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide)))
  have hMat := checkMatBProg_eval (S := S) (M := M) (b0 := b3) (evalMProg_inSpace hC3).2 hb3 hQBS hQB2S
    (by dsimp only [s3, MState.write]; rw [ite_eq_right (by decide)]; exact hHas.2.2.2)
    (by dsimp only [MState.read, s3, MState.write]; rw [ite_eq_left rfl, writeTape_self])
  rw [write_write_self_wt] at hMat
  have hBoolEq : (b3 && decide (forall i j : Fin P.qBSize,
      Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one)) =
      decide (Not (P.autA.init p = NMax.negInf) /\ Not (P.autA.final q = NMax.negInf) /\ x = Omega.infty /\
        forall i j : Fin P.qBSize,
          Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one) := by
    dsimp only [b3, b2, b1]
    by_cases h1 : Not (P.autA.init p = NMax.negInf) <;>
    by_cases h2 : Not (P.autA.final q = NMax.negInf) <;>
    by_cases h3 : x = Omega.infty <;>
    by_cases h4 : forall i j : Fin P.qBSize,
        Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) -> Omega.le (M i j) .one
    . rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4,
          decide_eq_true (And.intro h1 (And.intro h2 (And.intro h3 h4)))]; rfl
    . rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_false h4,
          decide_eq_false (fun h => h4 h.2.2.2)]; rfl
    . rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3, decide_eq_true h4,
          decide_eq_false (fun h => h3 h.2.2.1)]; rfl
    . rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3, decide_eq_false h4,
          decide_eq_false (fun h => h3 h.2.2.1)]; rfl
    . rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3, decide_eq_true h4,
          decide_eq_false (fun h => h2 h.2.1)]; rfl
    . rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3, decide_eq_false h4,
          decide_eq_false (fun h => h2 h.2.1)]; rfl
    . rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3, decide_eq_true h4,
          decide_eq_false (fun h => h2 h.2.1)]; rfl
    . rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3, decide_eq_false h4,
          decide_eq_false (fun h => h2 h.2.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, decide_eq_false h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false h3, decide_eq_true h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false h3, decide_eq_false h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3, decide_eq_true h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3, decide_eq_false h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_true h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
    . rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_false h4,
          decide_eq_false (fun h => h1 h.1)]; rfl
  rw [hBoolEq] at hMat
  exact EvalMProg.condTrue hsp (by rw [hal]; rfl)
    (EvalMProg.seq hW0 (EvalMProg.seq hSk1 (EvalMProg.seq hC1 (EvalMProg.seq hRew1
      (EvalMProg.seq hSk2 (EvalMProg.seq hC2 (EvalMProg.seq hRew2 (EvalMProg.seq hC3 hMat))))))))

private def wtSetupProg : MProg 33 5 :=
  .seq (writeBaseZero wtH3 wtT.tQA wtQA2)
    (.seq (writeBaseZero wtH3 wtT.tQB wtQB2)
      (.seq (writeBaseZero wtH3 wtT.tQB wtQB3)
            (computePolyUnary 4 2 wtH3 wtT.tIn wtW wtTmp1 wtTmp2)))

private theorem wtSetupProg_isDet : wtSetupProg.isDet = true := by
  dsimp only [wtSetupProg, MProg.isDet]
  rw [writeBaseZero_isDet, writeBaseZero_isDet, writeBaseZero_isDet, computePolyUnary_isDet]; rfl

private theorem wtSetupProg_eval {P : MaxPlusPair} {x : List Bool} {st : MState 33 5}
    (hxEq : x = encodeMaxPlusPair P.autA P.autB)
    (hsp : st.InSpace (polyBound 5 2 x.length))
    (hParsed : ParsedPairTapes wtH5 wtT.tSig wtT.tQA wtT.tQB wtT.tInitA wtT.tFinalA wtT.tTransA
      wtT.tInitB wtT.tFinalB wtT.tTransB P st)
    (hIn : st.tapes wtT.tIn = initTape 5 wtH3 x)
    (hAllH : forall t : Fin 33, st.heads t = 0) :
    exists stEnd : MState 33 5,
      EvalMProg (polyBound 5 2 x.length) wtSetupProg st stEnd /\
      WTBaseInv P (polyBound 4 2 x.length) stEnd /\
      stEnd.heads wtCntOuter = 0 /\ stEnd.heads wtCntInner = 0 := by
  let S := polyBound 5 2 x.length
  have hSz := pair_sizes_lt_S P.autA P.autB; rw [<- hxEq] at hSz
  have h1 := writeBaseZero_eval wtH3 (S := S) (tLen := wtT.tQA) (tDst := wtQA2) (by decide)
    hsp (hAllH wtT.tQA) (hAllH wtQA2) hSz.2.2.1 hParsed.hQA
  let f1 : Nat -> Fin 5 := fun i =>
    if i < P.qASize then Fin.mk 1 (by omega) else if i = P.qASize then Fin.mk 0 (by omega) else st.tapes wtQA2 i
  let s1 := st.setTape wtQA2 f1
  have hu1 : IsUnaryLen f1 P.qASize := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (st.tapes wtQA2)).1.toUnaryLen
  have h2 := writeBaseZero_eval wtH3 (S := S) (tLen := wtT.tQB) (tDst := wtQB2) (by decide)
    (evalMProg_inSpace h1).2 (hAllH wtT.tQB) (hAllH wtQB2) hSz.2.2.2.1
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right (by decide)]; exact hParsed.hQB)
  let f2 : Nat -> Fin 5 := fun i =>
    if i < P.qBSize then Fin.mk 1 (by omega) else if i = P.qBSize then Fin.mk 0 (by omega) else s1.tapes wtQB2 i
  let s2 := s1.setTape wtQB2 f2
  have hu2 : IsUnaryLen f2 P.qBSize := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (s1.tapes wtQB2)).1.toUnaryLen
  have h3 := writeBaseZero_eval wtH3 (S := S) (tLen := wtT.tQB) (tDst := wtQB3) (by decide)
    (evalMProg_inSpace h2).2 (hAllH wtT.tQB) (hAllH wtQB3) hSz.2.2.2.1
    (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hParsed.hQB)
  let f3 : Nat -> Fin 5 := fun i =>
    if i < P.qBSize then Fin.mk 1 (by omega) else if i = P.qBSize then Fin.mk 0 (by omega) else s2.tapes wtQB3 i
  let s3 := s2.setTape wtQB3 f3
  have hu3 : IsUnaryLen f3 P.qBSize := (isBaseNum_writeBaseZero wtH3 (B := 2) (by omega) (s2.tapes wtQB3)).1.toUnaryLen
  cases computePolyUnary_eval (S := S) (c := 4) (d := 2) (n := x.length) wtH3
      (tIn := wtT.tIn) (tOut := wtW) (tBase := wtTmp1) (tTmp := wtTmp2)
      (by decide) (by decide) (by decide) (by decide)
      (evalMProg_inSpace h3).2 (hAllH wtT.tIn) (hAllH wtW) (hAllH wtTmp1) (hAllH wtTmp2)
      (by dsimp only [s3, s2, s1, MState.setTape]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hIn]
          exact isUnaryLen_initTape wtH3 x) (polyBound_4_2_lt_5_2 x.length) with | intro s4 hs4 =>
  have hh4 : forall t : Fin 33, s4.heads t = 0 := fun t => (hs4.2.2.1 t).trans (hAllH t)
  have htpParsed : forall t : Fin 33, t.val < 12 -> s4.tapes t = st.tapes t := fun t ht => by
    rw [hs4.2.2.2 t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))]
    dsimp only [s3, s2, s1, MState.setTape]
    rw [ite_eq_right (fin_ne_of_lt_ge ht (by decide)), ite_eq_right (fin_ne_of_lt_ge ht (by decide)),
        ite_eq_right (fin_ne_of_lt_ge ht (by decide))]
  refine Exists.intro s4 (And.intro (EvalMProg.seq h1 (EvalMProg.seq h2 (EvalMProg.seq h3 hs4.1)))
    (And.intro ?_ (And.intro (hh4 wtCntOuter) (hh4 wtCntInner))))
  refine { hParsed := ?_, hHeadsRaw := fun t _ => hh4 t, hQA2 := ?_, hQB2 := ?_, hQB3 := ?_, hW := hs4.2.1 }
  . refine {
      hHeads := And.intro (hh4 _) (And.intro (hh4 _) (And.intro (hh4 _) (And.intro (hh4 _)
        (And.intro (hh4 _) (And.intro (hh4 _) (And.intro (hh4 _) (And.intro (hh4 _) (hh4 _)))))))),
      hSig := (by rw [htpParsed wtT.tSig (by decide)]; exact hParsed.hSig),
      hQA := (by rw [htpParsed wtT.tQA (by decide)]; exact hParsed.hQA),
      hQB := (by rw [htpParsed wtT.tQB (by decide)]; exact hParsed.hQB),
      hInitA := (fun p => by rw [htpParsed wtT.tInitA (by decide)]; exact hParsed.hInitA p),
      hFinalA := (fun q => by rw [htpParsed wtT.tFinalA (by decide)]; exact hParsed.hFinalA q),
      hTransA := (fun a p q => by rw [htpParsed wtT.tTransA (by decide)]; exact hParsed.hTransA a p q),
      hInitB := (fun i => by rw [htpParsed wtT.tInitB (by decide)]; exact hParsed.hInitB i),
      hFinalB := (fun j => by rw [htpParsed wtT.tFinalB (by decide)]; exact hParsed.hFinalB j),
      hTransB := (fun a i j => by rw [htpParsed wtT.tTransB (by decide)]; exact hParsed.hTransB a i j) }
  . rw [hs4.2.2.2 wtQA2 (by decide) (by decide) (by decide)]
    dsimp only [s3, s2, s1, MState.setTape]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact hu1
  . rw [hs4.2.2.2 wtQB2 (by decide) (by decide) (by decide)]
    dsimp only [s3, s2, MState.setTape]; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact hu2
  . rw [hs4.2.2.2 wtQB3 (by decide) (by decide) (by decide)]
    dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hu3

/-- Nondeterministic quadratic-space `MProg` searching middle-out for a tractable witness
    (`Theorem 5.3` / `Section 5.3`) of non-domination for an encoded max-plus automaton pair. -/
def tractableWitnessProg : MProg 33 5 :=
  .seq (parsePairProg wtH5 wtT)
    (.cond wtT.tOk (fun a => decide (a = boolSym wtH3 true))
      (.seq wtSetupProg
        (.seq initGenProg
          (.seq mulRightChainProg
            (.seq stabElemProg
              (.seq (writeBaseZero wtH3 wtW wtCntOuter)
                (.seq (nondetRepeatBounded wtH3 wtCntOuter wtStopOuter flatStepProg)
                  (.seq mulRightChainProg
                    (.seq mulLeftChainProg
                      checkWitnessProg))))))))
      (.write wtAcc (boolSym wtH3 false)))

private def WitnessProgLang : Lang := fun x =>
  exists stEnd : MState 33 5,
    EvalMProg (polyBound 5 2 x.length) tractableWitnessProg
      (initMState (k := 33) (alpha := 5) (by omega) wtH3 x) stEnd /\
    decide (stEnd.read wtAcc = boolSym wtH3 true) = true

private theorem witnessProgLang_inNPSPACE : InNPSPACE WitnessProgLang :=
  inNPSPACE_of_MProg (k := 33) (alpha := 5) (c := 5) (d := 2) (by omega) wtH3 (by omega) (by omega)
    tractableWitnessProg wtAcc (fun a => decide (a = boolSym wtH3 true)) WitnessProgLang (fun _ => Iff.rfl)

private theorem tractableWitnessProg_sound (x : List Bool) (hAcc : WitnessProgLang x) :
    exists P : MaxPlusPair, x = encodeMaxPlusPair P.autA P.autB /\
      exists g : SemigroupElem P.qASize P.qBSize Omega, IsWitness P.autA P.autB g := by
  let S := polyBound 5 2 x.length
  let w := polyBound 4 2 x.length
  have hSx : x.length < S := by
    dsimp only [S, polyBound]; rw [Nat.pow_succ, Nat.pow_one]
    have hsq : (x.length + 1) * (x.length + 1) = x.length * x.length + 2 * x.length + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [hsq]; omega
  cases hAcc with | intro stEnd hEnd =>
  cases hEnd.1 with | @seq _ _ _ s0 _ hParse hC0 =>
  cases parsePairProg_eval (S := S) wtH5 wtT (stdParserTapes_distinct (by omega)) x
      (initMState_inSpace (by omega) wtH3 x (by omega) (by omega)) rfl hSx (fun _ => rfl) with
  | intro s0' hs0' =>
  have hEq0 := evalMProg_det (parsePairProg_isDet wtH5 wtT) hParse hs0'.1; subst hEq0
  cases eval_cond_inv_loc hC0 with
  | inr hF0 =>
    have hEqE := evalMProg_det (p := .write wtAcc (boolSym wtH3 false)) rfl hF0.2
      (EvalMProg.write (evalMProg_inSpace hParse).2)
    subst hEqE
    have hrd : (s0.write wtAcc (boolSym wtH3 false)).read wtAcc = boolSym wtH3 false := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    rw [hrd] at hEnd; exact False.elim (boolSym_false_ne_true_loc wtH3 (of_decide_eq_true hEnd.2))
  | inl hT0 =>
    have hspec := hs0'.2.2.2.2.2.2
    cases hd : decodeMaxPlusPair x with
    | none =>
      rw [hd] at hspec; rw [hspec] at hT0
      exact False.elim (boolSym_false_ne_true_loc wtH3 (of_decide_eq_true hT0.1))
    | some P =>
      rw [hd] at hspec
      have hxEq : x = encodeMaxPlusPair P.autA P.autB := encodeMaxPlusPair_of_decodeMaxPlusPair hd
      have hSz := pair_sizes_lt_S P.autA P.autB; rw [<- hxEq] at hSz
      have hwS : w < S := polyBound_4_2_lt_5_2 x.length
      have hAllH0 : forall t : Fin 33, s0.heads t = 0 := fun t => by
        by_cases hlt : t.val < 12
        . match hv : t.val with
          | 0 => rw [show t = wtT.tIn from Fin.ext hv]; exact hs0'.2.1
          | 1 => rw [show t = wtT.tSig from Fin.ext hv]; exact hspec.2.hHeads.1
          | 2 => rw [show t = wtT.tQA from Fin.ext hv]; exact hspec.2.hHeads.2.1
          | 3 => rw [show t = wtT.tQB from Fin.ext hv]; exact hspec.2.hHeads.2.2.1
          | 4 => rw [show t = wtT.tQ2 from Fin.ext hv]; exact hs0'.2.2.2.1
          | 5 => rw [show t = wtT.tInitA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.1
          | 6 => rw [show t = wtT.tFinalA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.1
          | 7 => rw [show t = wtT.tTransA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.1
          | 8 => rw [show t = wtT.tInitB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.1
          | 9 => rw [show t = wtT.tFinalB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.2.1
          | 10 => rw [show t = wtT.tTransB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.2.2
          | 11 => rw [show t = wtT.tOk from Fin.ext hv]; exact hs0'.2.2.2.2.1
          | _ + 12 => omega
        . exact (hs0'.2.2.2.2.2.1 t (stdParserTapes_ne_of_ge_loc (by omega) (by omega))).1
      cases hT0.2 with | @seq _ _ _ s1 _ hSet hR1 =>
      cases wtSetupProg_eval hxEq (evalMProg_inSpace hParse).2 hspec.2 hs0'.2.2.1 hAllH0 with | intro s1' hs1' =>
      have hEq1 := evalMProg_det wtSetupProg_isDet hSet hs1'.1; subst hEq1
      cases hR1 with | @seq _ _ _ s2 _ hInit hR2 =>
      have hS2 := initGenProg_sound hs1'.2.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 hInit
      cases hR2 with | @seq _ _ _ s3 _ hMR1 hR3 =>
      have hS3 := mulRightChainProg_sound hS2.1 ((hS2.2 wtCntInner (by decide) (by decide)).1.trans hs1'.2.2.2)
        hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 hMR1
      cases hR3 with | @seq _ _ _ s4 _ hStab hR4 =>
      have hS4 := stabElemProg_sound hS3.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.2 hStab
      cases hR4 with | @seq _ _ _ s5 _ hZOut hR5 =>
      have hhCO4 : s4.heads wtCntOuter = 0 := (congrFun hS4.2.1 wtCntOuter).trans
        (hS3.2.2.1.trans ((hS2.2 wtCntOuter (by decide) (by decide)).1.trans hs1'.2.2.1))
      have hhCI4 : s4.heads wtCntInner = 0 := (congrFun hS4.2.1 wtCntInner).trans hS3.2.1
      have hZEv := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntOuter) (by decide)
        (evalMProg_inSpace hZOut).1 (hS4.1.1.hHeads wtW) hhCO4 hwS hS4.1.1.hW
      have hEq5 := evalMProg_det (writeBaseZero_isDet wtH3 _ _) hZOut hZEv; subst hEq5
      let fO0 : Nat -> Fin 5 := fun i =>
        if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else s4.tapes wtCntOuter i
      have hnumO := (isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (s4.tapes wtCntOuter)).1
      cases hR5 with | @seq _ _ _ s6 _ hLoop hR6 =>
      let InvO : Nat -> MState 33 5 -> Prop := fun _ s => WTValidInv P w s /\ s.heads wtCntInner = 0
      have hInvO0 : InvO 0 (s4.setTape wtCntOuter fO0) := And.intro
        (hS4.1.of_indep hS4.1.1.hHeadsRaw (fun t ht => by
          dsimp only [MState.setTape]; exact ite_eq_right (wt_active_ne_outer (wt_core_active ht)).1)) hhCI4
      cases nondetRepeatBounded_sound (tCnt := wtCntOuter) (tStop := wtStopOuter)
          (st := s4.setTape wtCntOuter fO0) (m0 := 0) (w := w) (Inv := InvO)
          wtH3 (by decide) hhCO4 hwS (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hnumO) hInvO0
          (fun _ sA sB heq hIA => And.intro
            (hIA.1.of_indep (fun t ht => (heq t (wt_active_ne_outer ht).1 (wt_active_ne_outer ht).2).1.symm.trans
              (hIA.1.1.hHeadsRaw t ht))
              (fun t ht => (heq t (wt_active_ne_outer (wt_core_active ht)).1
                (wt_active_ne_outer (wt_core_active ht)).2).2.symm))
            ((heq wtCntInner (by decide) (by decide)).1.symm.trans hIA.2))
          (fun _ sA sB hIA hB => by
            have hFl := flatStepProg_sound hIA.1 hIA.2 hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
              hSz.2.2.2.2.2.2.2 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 hB
            exact And.intro (And.intro hFl.1 hFl.2.1) hFl.2.2) hLoop with | intro _ hmO =>
      cases hR6 with | @seq _ _ _ s7 _ hMR2 hR7 =>
      have hS7 := mulRightChainProg_sound hmO.2.1.1 hmO.2.1.2 hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 hMR2
      cases hR7 with | @seq _ _ _ s8 _ hML2 hChk =>
      have hS8 := mulLeftChainProg_sound hS7.1 hS7.2.1 hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 hML2
      cases eval_cond_inv_loc hChk with
      | inr hFChk =>
        have hEqE := evalMProg_det (p := .write wtAcc (boolSym wtH3 false)) rfl hFChk.2
          (EvalMProg.write (evalMProg_inSpace hML2).2)
        subst hEqE
        have hrd : (s8.write wtAcc (boolSym wtH3 false)).read wtAcc = boolSym wtH3 false := by
          dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
        rw [hrd] at hEnd; exact False.elim (boolSym_false_ne_true_loc wtH3 (of_decide_eq_true hEnd.2))
      | inl hTChk =>
        cases hS8.1.2 (of_decide_eq_true hTChk.1) with | intro g hg =>
        cases g with
        | bot => cases hg.2
        | elem p gx q M =>
          have hChkEv := checkWitnessProg_eval (evalMProg_inSpace hML2).2 hS8.1.1 (of_decide_eq_true hTChk.1)
            hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1 hg.2
          have hEqE := evalMProg_det checkWitnessProg_isDet hChk hChkEv; subst hEqE
          have hrd : (s8.write wtAcc (boolSym wtH3 (decide (Not (P.autA.init p = NMax.negInf) /\
              Not (P.autA.final q = NMax.negInf) /\ gx = Omega.infty /\
              forall i j : Fin P.qBSize,
                Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) ->
                Omega.le (M i j) .one)))).read wtAcc = boolSym wtH3 (decide (Not (P.autA.init p = NMax.negInf) /\
              Not (P.autA.final q = NMax.negInf) /\ gx = Omega.infty /\
              forall i j : Fin P.qBSize,
                Not (P.autB.init i = NMax.negInf) -> Not (P.autB.final j = NMax.negInf) ->
                Omega.le (M i j) .one)) := by
            dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
          rw [hrd] at hEnd
          have hProp := of_decide_eq_true (boolSym_inj_loc wtH3 (of_decide_eq_true hEnd.2))
          refine Exists.intro P (And.intro hxEq (Exists.intro (.elem p gx q M) ?_))
          rw [hProp.2.2.1] at hg |-
          exact (isWitness_iff P.autA P.autB _).mpr (And.intro hg.1
            (Exists.intro p (Exists.intro q (Exists.intro M
              (And.intro rfl (And.intro hProp.1 (And.intro hProp.2.1 hProp.2.2.2)))))))

private theorem tractableWitnessProg_complete {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {g : SemigroupElem qASize qBSize Omega} (hTW : IsTractableWitness A B g) :
    WitnessProgLang (encodeMaxPlusPair A B) := by
  let x := encodeMaxPlusPair A B
  let S := polyBound 5 2 x.length
  let w := polyBound 4 2 x.length
  let P : MaxPlusPair := { sigmaSize := sigmaSize, qASize := qASize, qBSize := qBSize, autA := A, autB := B }
  have hSz := pair_sizes_lt_S A B
  have hwS : w < S := polyBound_4_2_lt_5_2 x.length
  have hCardBound : 3 * mBarABCard A B < 2 ^ w := mBarABCard_poly_bound A B
  have hCardLe : mBarABCard A B <= 2 ^ w := by omega
  cases hTW with | intro k h1 => cases h1 with | intro hkBnd h2 =>
  cases h2 with | intro hShape hWit =>
  cases hShape with | intro curFin h3 => cases h3 with | intro lOut h4 => cases h4 with | intro rOut h5 =>
  cases h5 with | intro hCore h6 => cases h6 with | intro hlOut h7 => cases h7 with | intro hrOut hgEq =>
  cases tractableCore_chain hCore with | intro seq hSeq =>
  cases hSeq.1 with | intro e0 he0 =>
  cases inMBarAB_short_gen_chain A B he0.1 with | intro g0 hCh0 => cases hCh0 with | intro gs0 hCh0 =>
  cases hCh0.1 with | intro a0 ha0 => cases ha0 with | intro p0 hp0 => cases hp0 with | intro q0 hq0 =>
  have hneA0 : Not (A.trans a0 p0 q0 = NMax.negInf) := by
    intro h0
    have hg0Bot : g0 = .bot := by rw [hq0]; exact genStepBar_eq_bot_of_negInf A B a0 p0 q0 h0
    have he0Bot : e0 = .bot := by
      rw [<- hCh0.2.2.2, hg0Bot]
      have hpr : forall gs : List (SemigroupElem qASize qBSize OmegaBar), prodBar .bot gs = .bot := fun gs => by
        induction gs with | nil => rfl | cons _ _ ih => exact ih
      exact hpr gs0
    exact he0.2.2.1 he0Bot
  have hSx : x.length < S := hSz.1
  cases parsePairProg_eval (S := S) wtH5 wtT (stdParserTapes_distinct (by omega)) x
      (initMState_inSpace (by omega) wtH3 x (by omega) (Nat.le_of_lt hSx)) rfl hSx (fun _ => rfl) with
  | intro s0 hs0 =>
  have hDec : decodeMaxPlusPair x = some P := decodeMaxPlusPair_encodeMaxPlusPair A B
  have hspec := hs0.2.2.2.2.2.2; rw [hDec] at hspec
  have hAllH0 : forall t : Fin 33, s0.heads t = 0 := fun t => by
    by_cases hlt : t.val < 12
    . match hv : t.val with
      | 0 => rw [show t = wtT.tIn from Fin.ext hv]; exact hs0.2.1
      | 1 => rw [show t = wtT.tSig from Fin.ext hv]; exact hspec.2.hHeads.1
      | 2 => rw [show t = wtT.tQA from Fin.ext hv]; exact hspec.2.hHeads.2.1
      | 3 => rw [show t = wtT.tQB from Fin.ext hv]; exact hspec.2.hHeads.2.2.1
      | 4 => rw [show t = wtT.tQ2 from Fin.ext hv]; exact hs0.2.2.2.1
      | 5 => rw [show t = wtT.tInitA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.1
      | 6 => rw [show t = wtT.tFinalA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.1
      | 7 => rw [show t = wtT.tTransA from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.1
      | 8 => rw [show t = wtT.tInitB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.1
      | 9 => rw [show t = wtT.tFinalB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.2.1
      | 10 => rw [show t = wtT.tTransB from Fin.ext hv]; exact hspec.2.hHeads.2.2.2.2.2.2.2.2
      | 11 => rw [show t = wtT.tOk from Fin.ext hv]; exact hs0.2.2.2.2.1
      | _ + 12 => omega
    . exact (hs0.2.2.2.2.2.1 t (stdParserTapes_ne_of_ge_loc (by omega) (by omega))).1
  cases wtSetupProg_eval (P := P) rfl (evalMProg_inSpace hs0.1).2 hspec.2 hs0.2.2.1 hAllH0 with | intro s1 hs1 =>
  cases initGenProg_complete (P := P) (evalMProg_inSpace hs1.1).2 hs1.2.1
      hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 a0 p0 q0 hneA0 with | intro s2 hs2 =>
  have hFoldE0 : List.foldl (fun acc g => acc.mul srOmega g.ofBar) g0.ofBar gs0 = e0.ofBar := by
    rw [<- ofBar_prodBar_eq_foldl, hCh0.2.2.2]
  have he0OfBarNb : Not (e0.ofBar = .bot) := fun h => by
    cases e0 with | bot => exact he0.2.2.1 rfl | elem _ _ _ _ => cases h
  have hGs0Len : gs0.length <= 2 ^ w := by have := hCh0.2.2.1; omega
  cases mulRightChainProg_complete (P := P) (w := w) (cur := g0.ofBar) gs0 (evalMProg_inSpace hs2.1).2 hs2.2.1
      ((hs2.2.2.2.2 wtCntInner (by decide) (by decide)).1.trans hs1.2.2.2)
      hs2.2.2.1 (by rw [hq0]; exact hs2.2.2.2.1) hCh0.2.1 hGs0Len (by rw [hFoldE0]; exact he0OfBarNb)
      hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1 hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 with | intro s3 hs3 =>
  have hHasE0 : HasElem P s3 e0.ofBar := by rw [<- hFoldE0]; exact hs3.2.2.2.1
  have hPidE0 : e0.ofBar.IsPathIdempotent := (SemigroupElem.isPathIdem_ofBar_iff e0).mpr (And.intro he0.2.1 he0.2.2.1)
  cases he0Eq : e0 with
  | bot => exact absurd he0Eq he0.2.2.1
  | elem pE xE qE ME =>
    have hHasE0' : HasElem P s3 (.elem pE (Omega.ofBar xE) qE (Mat.ofBar ME)) := by rw [he0Eq] at hHasE0; exact hHasE0
    have hPidE0' : (SemigroupElem.elem pE (Omega.ofBar xE) qE (Mat.ofBar ME)).IsPathIdempotent := by
      rw [he0Eq] at hPidE0; exact hPidE0
    cases stabElemProg_eval (evalMProg_inSpace hs3.1).2 hs3.2.1 hs3.2.2.1
        hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.2 hHasE0' with | intro s4 hs4 =>
    have hStabRes := hs4.2.2.2.2; rw [ite_eq_left hPidE0'] at hStabRes
    have hHasSeq0 : HasElem P s4 (seq 0) := by
      rw [he0.2.2.2, he0Eq]; exact hStabRes.2
    have hhCO4 : s4.heads wtCntOuter = 0 := (congrFun hs4.2.2.1 wtCntOuter).trans
      (hs3.2.2.2.2.2.1.trans ((hs2.2.2.2.2 wtCntOuter (by decide) (by decide)).1.trans hs1.2.2.1))
    have hhCI4 : s4.heads wtCntInner = 0 := (congrFun hs4.2.2.1 wtCntInner).trans hs3.2.2.2.2.1
    have hZO := writeBaseZero_eval wtH3 (tLen := wtW) (tDst := wtCntOuter) (by decide)
      (evalMProg_inSpace hs4.1).2 (hs4.2.1.hHeads wtW) hhCO4 hwS hs4.2.1.hW
    let fO0 : Nat -> Fin 5 := fun i =>
      if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else s4.tapes wtCntOuter i
    have hBaseO := isBaseNum_writeBaseZero (B := 2) (w := w) wtH3 (by omega) (s4.tapes wtCntOuter)
    let RO : Nat -> MState 33 5 -> Prop := fun i s =>
      WTBaseInv P w s /\ s.read wtAlive = boolSym wtH3 true /\ HasElem P s (seq i) /\ s.heads wtCntInner = 0
    have hRO0 : RO 0 (s4.setTape wtCntOuter fO0) := And.intro
      (hs4.2.1.of_pres hs4.2.1.hHeadsRaw (fun t ht => by
        dsimp only [MState.setTape]; exact ite_eq_right (fin_ne_of_lt_ge ht (by decide))))
      (And.intro (by dsimp only [MState.read, MState.setTape]; rw [ite_eq_right (by decide)]; exact hStabRes.1)
      (And.intro (hHasSeq0.of_eq (by dsimp only [MState.setTape]; exact ite_eq_right (by decide)) rfl
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))
        (by dsimp only [MState.setTape]; exact ite_eq_right (by decide))) hhCI4))
    cases nondetRepeatBounded_complete (tCnt := wtCntOuter) (tStop := wtStopOuter) (w := w) (m := k) (R := RO)
        wtH3 (by decide) (evalMProg_inSpace hZO).2 hhCO4 hwS
        (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hBaseO.1)
        (by dsimp only [MState.setTape]; rw [ite_eq_left rfl, hBaseO.2]; omega) hRO0
        (fun _ sA sB heq hRA => And.intro
          (hRA.1.of_pres (fun t ht => (heq t (wt_active_ne_outer ht).1 (wt_active_ne_outer ht).2).1.symm.trans
            (hRA.1.hHeadsRaw t ht))
            (fun t ht => (heq t (fin_ne_of_lt_ge ht (by decide)) (fin_ne_of_lt_ge ht (by decide))).2.symm))
          (And.intro (by
            dsimp only [MState.read]
            rw [(heq wtAlive (by decide) (by decide)).1.symm, (heq wtAlive (by decide) (by decide)).2.symm]
            exact hRA.2.1)
          (And.intro (hRA.2.2.1.of_eq (heq wtP (by decide) (by decide)).2.symm
            (heq wtX (by decide) (by decide)).1.symm (heq wtX (by decide) (by decide)).2.symm
            (heq wtQ (by decide) (by decide)).2.symm (heq wtCurM (by decide) (by decide)).2.symm)
            ((heq wtCntInner (by decide) (by decide)).1.symm.trans hRA.2.2.2))))
        (fun i s hi hspI hRi => by
          cases hSeq.2.2 i hi with | intro li hli => cases hli with | intro ri hri =>
          cases flatStepProg_complete (P := P) li ri hspI hRi.1 hRi.2.2.2 hRi.2.1 hRi.2.2.1
              hri.1 hri.2.1 hri.2.2.1 hCardLe hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.2
              hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 with | intro s' hs' =>
          exact Exists.intro s' (And.intro hs'.1 (And.intro
            (And.intro hs'.2.1 (And.intro hs'.2.2.1 (And.intro (by rw [hri.2.2.2]; exact hs'.2.2.2.1)
              hs'.2.2.2.2.1))) hs'.2.2.2.2.2))) with | intro s5 hs5 =>
    have hHasCurFin : HasElem P s5 curFin := by rw [<- hSeq.2.1]; exact hs5.2.1.2.2.1
    have hWitC := (isWitness_iff A B g).mp hWit
    cases hWitC.2 with | intro pW hpW => cases hpW with | intro qW hqW => cases hqW with | intro MW hMW =>
    have hnbG : Not (g = .bot) := fun h => by rw [hMW.1] at h; cases h
    have hnbLR : Not (optMulBarL lOut (optMulBarR curFin rOut) = .bot) := by rw [<- hgEq]; exact hnbG
    have hnbR : Not (optMulBarR curFin rOut = .bot) := fun h0 => by
      rw [h0] at hnbLR
      cases lOut with | none => exact hnbLR rfl | some e => cases e <;> exact hnbLR rfl
    cases mulRightChainProg_opt_complete (P := P) rOut (evalMProg_inSpace hs5.1).2 hs5.2.1.1 hs5.2.1.2.2.2
        hs5.2.1.2.1 hHasCurFin hrOut hCardLe hnbR hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1
        hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 with | intro s6 hs6 =>
    cases mulLeftChainProg_opt_complete (P := P) lOut (evalMProg_inSpace hs6.1).2 hs6.2.1 hs6.2.2.2.2.1
        hs6.2.2.1 hs6.2.2.2.1 hlOut hCardLe hnbLR hwS hSz.2.1 hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1
        hSz.2.2.2.2.1 hSz.2.2.2.2.2.1 with | intro s7 hs7 =>
    have hHasW : HasElem P s7 (.elem pW .infty qW MW) := by rw [<- hMW.1, hgEq]; exact hs7.2.2.2.1
    have hChk := checkWitnessProg_eval (evalMProg_inSpace hs7.1).2 hs7.2.1 hs7.2.2.1
      hSz.2.2.1 hSz.2.2.2.1 hSz.2.2.2.2.2.2.1 hHasW
    have hFull : EvalMProg S tractableWitnessProg (initMState (k := 33) (alpha := 5) (by omega) wtH3 x)
        (s7.write wtAcc (boolSym wtH3 (decide (Not (A.init pW = NMax.negInf) /\
          Not (A.final qW = NMax.negInf) /\ Omega.infty = Omega.infty /\
          forall i j : Fin qBSize,
            Not (B.init i = NMax.negInf) -> Not (B.final j = NMax.negInf) -> Omega.le (MW i j) .one)))) :=
      EvalMProg.seq hs0.1 (EvalMProg.condTrue (evalMProg_inSpace hs0.1).2 (by rw [hspec.1]; rfl)
        (EvalMProg.seq hs1.1 (EvalMProg.seq hs2.1 (EvalMProg.seq hs3.1 (EvalMProg.seq hs4.1
          (EvalMProg.seq hZO (EvalMProg.seq hs5.1 (EvalMProg.seq hs6.1 (EvalMProg.seq hs7.1 hChk)))))))))
    refine Exists.intro _ (And.intro hFull ?_)
    have hDecT : decide (Not (A.init pW = NMax.negInf) /\ Not (A.final qW = NMax.negInf) /\
        Omega.infty = Omega.infty /\ forall i j : Fin qBSize,
          Not (B.init i = NMax.negInf) -> Not (B.final j = NMax.negInf) -> Omega.le (MW i j) .one) = true :=
      decide_eq_true (And.intro hMW.2.1 (And.intro hMW.2.2.1 (And.intro rfl hMW.2.2.2)))
    have hrd : (s7.write wtAcc (boolSym wtH3 true)).read wtAcc = boolSym wtH3 true := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    rw [hDecT, hrd]; rfl

/-- Theorem 3.2: the simplified Big-O problem (`A` deterministic, `B` total) lies in `PSPACE`. -/
theorem thm3_2_simplified_bigO_inPSPACE : InPSPACE SimplifiedBigOLang := by
  have h1 : InPSPACE (fun x => (ValidDetPairLang x /\ TotalBLang x) /\ Not (WitnessProgLang x)) :=
    inPSPACE_inter (inPSPACE_inter validDetPairLang_inPSPACE totalBLang_inPSPACE)
      (inPSPACE_compl (npspace_subset_pspace witnessProgLang_inNPSPACE))
  have hEq : (fun x => (ValidDetPairLang x /\ TotalBLang x) /\ Not (WitnessProgLang x)) = SimplifiedBigOLang := by
    funext x; apply propext; constructor
    . intro h
      cases h.1.1 with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      cases h.1.2 with | intro s' h1'' => cases h1'' with | intro qA' h2' => cases h2' with | intro qB' h3' =>
      cases h3' with | intro A' h4' => cases h4' with | intro B' h5' =>
      have heq := encodeMaxPlusPair_inj (h5.1.symm.trans h5'.1); cases heq
      have hBigO : MaxPlusAutomaton.BigO A B := (thm5_3_tractable_iff h5.2 h5'.2).2.mpr (fun hex => by
        cases hex with | intro g hg =>
        exact h.2 (by rw [h5.1]; exact tractableWitnessProg_complete A B hg))
      exact Exists.intro s (Exists.intro qA (Exists.intro qB
        (Exists.intro A (Exists.intro B (And.intro h5.1 (And.intro h5.2 (And.intro h5'.2 hBigO)))))))
    . intro h
      cases h with | intro s h1' => cases h1' with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      refine And.intro (And.intro
        (Exists.intro s (Exists.intro qA (Exists.intro qB
          (Exists.intro A (Exists.intro B (And.intro h5.1 h5.2.1))))))
        (Exists.intro s (Exists.intro qA (Exists.intro qB
          (Exists.intro A (Exists.intro B (And.intro h5.1 h5.2.2.1))))))) ?_
      intro hW
      cases tractableWitnessProg_sound x hW with | intro P hP =>
      have heq := encodeMaxPlusPair_inj (h5.1.symm.trans hP.1); cases heq
      exact (thm5_1_witness_iff h5.2.1 h5.2.2.1).mp h5.2.2.2 hP.2
  rw [<- hEq]; exact h1

end PNP.DaviaudPT25
