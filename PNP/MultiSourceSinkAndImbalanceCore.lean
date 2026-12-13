/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiSourceEndOfLineCore
/-!
# Multi-Source `Sink` (`PPADS`), `Imbalance`, & Directed Chessplayer Splitting (`HG18 §3.4 & §4.1`)

Formalizes Sections 3.4 and 4.1 (and the `k = m` non-totality counterexample of Section 3.3) of
Alexandros Hollender and Paul W. Goldberg, *The Complexity of Multi-source Variants of the
End-of-Line Problem, and the Concise Mutilated Chessboard*, ECCC TR18-120
(`https://eccc.weizmann.ac.il/report/2018/120/`):

1. **Pure `PV₁` Sequence Extensions & Counting (`§1`):**
   - `seqTakeTerm`, `seqNthTerm`, `seqIndexOfTerm`, and `seqSubrangePairTerm` over `encSeq` lists.
   - Choice-free `#sources = #sinks` identity (`eol_sources_length_eq_sinks_length`) and double-sum
     transposition (`list_sum_swap`).
2. **`PPADS` (`Sink`), `k-Sink`, `MS-Sink`, & `k = m` Counterexample (`§2`):**
   - Syntactic `PV1SinkInstance` (`PPADS`), `PV1KSourceOneSinkInstance` (`kS-Sink`),
     `PV1KSinkInstance` (`k-Sink`, `1 ≤ k`), and `PV1MultiSourceSinkInstance` (`MS-Sink`).
   - Choice-free totality and `PPAD ⊆ PPADS` (`eol_reduces_to_sink`).
   - **`Theorem 2`** (`k-Sink ≡_m Sink`), **`Remark 2`** (`MS-Sink ≡_m Sink`), `kS-Sink ≡_m Sink`,
     and explicit `k = m` non-total counterexample (`k_eq_m_source_sink_nontotal`).
3. **`§3.4` Directed Chessplayer Splitting (`Imbalance ≡_m EoL`, `Excess ≡_m Sink`):**
   - Syntactic `PV1ImbalanceInstance` and `PV1ExcessInstance` with poly-bounded degree `D` and
     symmetric normalization (`normSuccs`/`normPreds`).
   - Directed chessplayer splitting (`chessplayerGraph`) reducing `Imbalance ≤_m MS-EoL ≤_m EoL`
     and `Excess ≤_m MS-Sink ≤_m Sink`, plus reverse embeddings `EoL ≤_m Imbalance` and
     `Sink ≤_m Excess`.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace PNP.MultiSourceSinkAndImbalanceCore
open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS PNP.TFNPBoundedArithLattice
open PNP.MultiSourceEndOfLineCore

/-! ## Section 1: Pure `PV₁` Sequence Extensions & Choice-Free Counting Lemmas -/

/-- Pure `PV₁` prefix-take `xs.take (eval nTerm)` via bounded fold with `(count, revAcc)`. -/
def seqTakeTerm {ctx : Nat} (s nTerm : PV1Term false ctx) : PV1Term false ctx :=
  let bd := pairBoundTerm (seqLenTerm s) (onesLenTerm s)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let n2 : PV1Term false (ctx + 2) := nTerm.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let cnt := seqHeadTerm stVar
  let revAcc := seqTailTerm stVar
  let nextRev := minTerm (seqConsTerm (.var 0) revAcc) (onesLenTerm (s.rename (fun i => i.succ.succ)))
  let nextSt := minTerm (seqConsTerm (succTerm cnt) nextRev) bd2
  let step := condSharp (.neg (.le n2 cnt)) nextSt stVar
  let init := seqConsTerm zeroTerm zeroTerm
  seqRevTerm (seqTailTerm (seqFoldTerm s init step bd))

/-- Pure `Nat` helper tracking `(count, revAcc)` fold for `seqTakeTerm`. -/
theorem list_take_fold_spec : ∀ (ys acc : List Nat) (n : Nat),
    ys.foldl (fun (st : Nat × List Nat) a => if st.1 < n then (st.1 + 1, a :: st.2) else st)
      (acc.length, acc) =
      (acc.length + min (n - acc.length) ys.length, (ys.take (n - acc.length)).reverse ++ acc)
  | [], acc, n => by simp [Nat.min_zero]
  | a :: rest, acc, n => by
      simp only [List.foldl_cons, List.length_cons]
      by_cases hlt : acc.length < n
      · simp only [hlt, ↓reduceIte]
        have hrec := list_take_fold_spec rest (a :: acc) n
        simp only [List.length_cons] at hrec
        have hsub : n - acc.length = (n - (acc.length + 1)) + 1 := by omega
        rw [hrec, hsub, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact Prod.ext (by omega) rfl
      · have heq0 : n - acc.length = 0 := by omega
        simp only [hlt, ↓reduceIte, heq0, Nat.min_zero, Nat.add_zero, List.take_zero, List.reverse_nil,
          List.nil_append]
        have hnoop : ∀ (zs : List Nat) (st : Nat × List Nat), ¬ st.1 < n →
            zs.foldl (fun (s' : Nat × List Nat) b => if s'.1 < n then (s'.1 + 1, b :: s'.2) else s') st = st := by
          intro zs st hno; induction zs with
          | nil => rfl | cons _ _ ihz => simp only [List.foldl_cons, hno, ↓reduceIte]; exact ihz
        exact hnoop rest (acc.length, acc) hlt

/-- Evaluation of `seqTakeTerm s nTerm` on `encSeq xs` equals `encSeq (xs.take (eval nTerm))`. -/
@[simp] theorem evalTermPure_seqTakeTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (s nTerm : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalTermPure ρ (seqTakeTerm s nTerm) = encSeq (xs.take (evalTermPure ρ nTerm)) := by
  let bd := pairBoundTerm (seqLenTerm s) (onesLenTerm s)
  let bdVal := evalTermPure ρ bd
  let nVal := evalTermPure ρ nTerm
  let maxBits := bitLen (encSeq xs)
  let extVal := onesWord maxBits
  let n2 : PV1Term false (ctx + 2) := nTerm.rename (fun i => i.succ.succ)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let cnt := seqHeadTerm stVar
  let revAcc := seqTailTerm stVar
  let nextRev := minTerm (seqConsTerm (.var 0) revAcc) (onesLenTerm (s.rename (fun i => i.succ.succ)))
  let nextSt := minTerm (seqConsTerm (succTerm cnt) nextRev) bd2
  let step := condSharp (.neg (.le n2 cnt)) nextSt stVar
  have hlen : evalTermPure ρ (seqLenTerm s) = xs.length := evalTermPure_seqLenTerm ρ s xs hxs
  have hones : evalTermPure ρ (onesLenTerm s) = extVal := by rw [evalTermPure_onesLenTerm, hxs]
  have hstep : ∀ a p : Nat, evalTermPure (consEnv a (consEnv p ρ)) step =
      if fstNat p < nVal then
        Nat.min (seqConsNat (fstNat p + 1) (Nat.min (seqConsNat a (sndEncNat p)) extVal)) bdVal
      else p := fun a p => by
    have hn2 : evalTermPure (consEnv a (consEnv p ρ)) n2 = nVal := by rw [evalTermPure_rename]; rfl
    have hbd2 : evalTermPure (consEnv a (consEnv p ρ)) bd2 = bdVal := by rw [evalTermPure_rename]; rfl
    have hones2 : evalTermPure (consEnv a (consEnv p ρ)) (onesLenTerm (s.rename (fun i => i.succ.succ))) =
        extVal := by rw [evalTermPure_onesLenTerm, evalTermPure_rename_succ2, hxs]
    have h0 : evalTermPure (consEnv a (consEnv p ρ)) (.var 0) = a := rfl
    have h1 : evalTermPure (consEnv a (consEnv p ρ)) stVar = p := rfl
    simp only [step, nextSt, nextRev, cnt, revAcc, evalTermPure_condSharp, evalSharp, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_le, evalTermPure_minTerm, evalTermPure_seqConsTerm,
      evalTermPure_succTerm, evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, h0, h1, hn2, hbd2, hones2]
  have hinit_bd : evalTermPure ρ (seqConsTerm zeroTerm zeroTerm) ≤ bdVal := by
    rw [evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    exact seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ (seqLenTerm s) (onesLenTerm s)
      (Nat.zero_le _) (Nat.zero_le _)
  have hstep_bd : ∀ a p : Nat, p ≤ bdVal → evalTermPure (consEnv a (consEnv p ρ)) step ≤ bdVal := fun a p hp => by
    rw [hstep]; split_ifs; exact Nat.min_le_right _ _; exact hp
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs (seqConsTerm zeroTerm zeroTerm)
    step bd bdVal rfl hinit_bd hstep_bd
  have hrun : ∀ (ys acc : List Nat),
      bitLen (encSeq ys) + bitLen (encSeq acc) ≤ maxBits → acc.length + ys.length ≤ xs.length →
      ys.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
        (seqConsNat acc.length (encSeq acc)) =
      let r := ys.foldl (fun (st : Nat × List Nat) a =>
        if st.1 < nVal then (st.1 + 1, a :: st.2) else st) (acc.length, acc)
      seqConsNat r.1 (encSeq r.2) := fun ys => by
    induction ys with
    | nil => intro _ _ _; rfl
    | cons a rest ih =>
        intro acc hbits hlen_sub
        simp only [List.foldl_cons]; rw [hstep, fstNat_seqConsNat, sndEncNat_seqConsNat]
        simp only [encSeq, bitLen_seqConsNat] at hbits
        simp only [List.length_cons] at hlen_sub
        by_cases hlt : acc.length < nVal
        · simp only [hlt, ↓reduceIte]
          have hmin1 : Nat.min (seqConsNat a (encSeq acc)) extVal = seqConsNat a (encSeq acc) :=
            Nat.min_eq_left (encSeq_le_onesWord_of_bitLen_le (a :: acc) maxBits
              (by simp only [encSeq, bitLen_seqConsNat]; omega))
          rw [hmin1, ← show encSeq (a :: acc) = seqConsNat a (encSeq acc) from rfl]
          have hmin2 : Nat.min (seqConsNat (acc.length + 1) (encSeq (a :: acc))) bdVal =
              seqConsNat (acc.length + 1) (encSeq (a :: acc)) := by
            refine Nat.min_eq_left (seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ (seqLenTerm s)
              (onesLenTerm s) ?_ ?_)
            · change acc.length + 1 ≤ evalTermPure ρ (seqLenTerm s); rw [hlen]; omega
            · change encSeq (a :: acc) ≤ evalTermPure ρ (onesLenTerm s); rw [hones]
              exact encSeq_le_onesWord_of_bitLen_le (a :: acc) maxBits (by simp only [encSeq, bitLen_seqConsNat]; omega)
          rw [hmin2]
          exact ih (a :: acc) (by simp only [encSeq, bitLen_seqConsNat, List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)
        · simp only [hlt, ↓reduceIte]
          have hrest := ih acc (by omega) (by omega)
          have hnoop : ∀ (zs : List Nat) (st : Nat × List Nat), ¬ st.1 < nVal →
              zs.foldl (fun (s' : Nat × List Nat) x => if s'.1 < nVal then (s'.1 + 1, x :: s'.2) else s') st = st :=
            fun zs st hno => by
              induction zs with
              | nil => rfl
              | cons _ _ ihz => simp only [List.foldl_cons, hno, ↓reduceIte]; exact ihz
          rw [hnoop rest (acc.length, acc) hlt] at hrest ⊢
          exact hrest
  have heq : evalTermPure ρ (seqTailTerm (seqFoldTerm s (seqConsTerm zeroTerm zeroTerm) step bd)) =
      encSeq (xs.take nVal).reverse := by
    rw [evalTermPure_seqTailTerm, hfold, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    change sndEncNat (xs.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
      (seqConsNat ([] : List Nat).length (encSeq []))) = _
    rw [hrun xs [] (by simp [encSeq, bitLen_zero, maxBits]) (by simp)]
    rw [list_take_fold_spec xs [] nVal]; simp [sndEncNat_seqConsNat]
  dsimp only [seqTakeTerm]
  rw [evalTermPure_seqRevTerm ρ _ (xs.take nVal).reverse heq, List.reverse_reverse]

/-- Pure `PV₁` element lookup `xs[idx]?.getD dflt` over an encoded list `s`. -/
def seqNthTerm {ctx : Nat} (s idxTerm dfltTerm : PV1Term false ctx) : PV1Term false ctx :=
  let maxVal := maxTerm s dfltTerm
  let bd := pairBoundTerm (seqLenTerm s) (pairBoundTerm oneTerm maxVal)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let idx2 : PV1Term false (ctx + 2) := idxTerm.rename (fun i => i.succ.succ)
  let dflt2 : PV1Term false (ctx + 2) := dfltTerm.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let pos := seqHeadTerm stVar
  let tail1 := seqTailTerm stVar
  let found := seqHeadTerm tail1
  let step := condSharp (.eq found oneTerm) stVar
    (minTerm (seqConsTerm (succTerm pos)
      (condSharp (.eq pos idx2) (seqConsTerm oneTerm (.var 0)) (seqConsTerm zeroTerm dflt2))) bd2)
  let init := seqConsTerm zeroTerm (seqConsTerm zeroTerm dfltTerm)
  seqTailTerm (seqTailTerm (seqFoldTerm s init step bd))

/-- `seqNthTerm s idx dflt` evaluates to `xs[eval idx]?.getD (eval dflt)` when `eval s = encSeq xs`. -/
@[simp] theorem evalTermPure_seqNthTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (s idxTerm dfltTerm : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalTermPure ρ (seqNthTerm s idxTerm dfltTerm) =
      (xs[evalTermPure ρ idxTerm]?).getD (evalTermPure ρ dfltTerm) := by
  let bd := pairBoundTerm (seqLenTerm s) (pairBoundTerm oneTerm (maxTerm s dfltTerm))
  let bdVal := evalTermPure ρ bd
  let idxVal := evalTermPure ρ idxTerm
  let dfltVal := evalTermPure ρ dfltTerm
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let idx2 : PV1Term false (ctx + 2) := idxTerm.rename (fun i => i.succ.succ)
  let dflt2 : PV1Term false (ctx + 2) := dfltTerm.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let pos := seqHeadTerm stVar
  let tail1 := seqTailTerm stVar
  let found := seqHeadTerm tail1
  let step := condSharp (.eq found oneTerm) stVar
    (minTerm (seqConsTerm (succTerm pos)
      (condSharp (.eq pos idx2) (seqConsTerm oneTerm (.var 0)) (seqConsTerm zeroTerm dflt2))) bd2)
  have hlen : evalTermPure ρ (seqLenTerm s) = xs.length := evalTermPure_seqLenTerm ρ s xs hxs
  have hmax : evalTermPure ρ (maxTerm s dfltTerm) = Nat.max (encSeq xs) dfltVal := by
    have hm0 : evalTermPure ρ (maxTerm s dfltTerm) = max (evalTermPure ρ s) dfltVal :=
      evalTerm_maxTerm defaultOracleFamily ρ s dfltTerm
    rw [hm0, hxs]
  have hstep : ∀ a p : Nat, evalTermPure (consEnv a (consEnv p ρ)) step =
      if fstNat (sndEncNat p) = 1 then p
      else Nat.min (seqConsNat (fstNat p + 1)
        (if fstNat p = idxVal then seqConsNat 1 a else seqConsNat 0 dfltVal)) bdVal := fun a p => by
    have hi2 : evalTermPure (consEnv a (consEnv p ρ)) idx2 = idxVal := by rw [evalTermPure_rename]; rfl
    have hd2 : evalTermPure (consEnv a (consEnv p ρ)) dflt2 = dfltVal := by rw [evalTermPure_rename]; rfl
    have hbd2 : evalTermPure (consEnv a (consEnv p ρ)) bd2 = bdVal := by rw [evalTermPure_rename]; rfl
    have h0 : evalTermPure (consEnv a (consEnv p ρ)) (.var 0) = a := rfl
    have h1 : evalTermPure (consEnv a (consEnv p ρ)) stVar = p := rfl
    simp only [step, found, tail1, pos, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
      evalTermPure_oneTerm, evalTermPure_zeroTerm, evalTermPure_minTerm, evalTermPure_seqConsTerm,
      evalTermPure_succTerm, evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, h0, h1, hi2, hd2, hbd2]
  have hinit_bd : evalTermPure ρ (seqConsTerm zeroTerm (seqConsTerm zeroTerm dfltTerm)) ≤ bdVal := by
    rw [evalTermPure_seqConsTerm, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    refine seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (Nat.zero_le _) ?_
    refine seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (Nat.zero_le _) ?_
    change dfltVal ≤ evalTermPure ρ (maxTerm s dfltTerm); rw [hmax]; exact Nat.le_max_right _ _
  have hstep_bd : ∀ a p : Nat, p ≤ bdVal → evalTermPure (consEnv a (consEnv p ρ)) step ≤ bdVal := fun a p hp => by
    rw [hstep]; split_ifs <;> first | exact hp | exact Nat.min_le_right _ _
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs (seqConsTerm zeroTerm (seqConsTerm zeroTerm dfltTerm))
    step bd bdVal rfl hinit_bd hstep_bd
  have hrun : ∀ (ys : List Nat) (posV : Nat) (fl : Bool) (val : Nat),
      (∀ a ∈ ys, a ≤ encSeq xs) → posV + ys.length ≤ xs.length → val ≤ Nat.max (encSeq xs) dfltVal →
      ys.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
        (if fl then seqConsNat posV (seqConsNat 1 val) else seqConsNat posV (seqConsNat 0 dfltVal)) =
      if fl then seqConsNat posV (seqConsNat 1 val)
      else if posV ≤ idxVal ∧ idxVal < posV + ys.length then
        seqConsNat (idxVal + 1) (seqConsNat 1 (ys[idxVal - posV]?.getD dfltVal))
      else seqConsNat (posV + ys.length) (seqConsNat 0 dfltVal) := fun ys => by
    induction ys with
    | nil =>
        intro posV fl val _ _ _; cases fl <;> simp
    | cons a rest ih =>
        intro posV fl val hys hlen_sub hval
        cases fl
        · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          rw [hstep, fstNat_seqConsNat, sndEncNat_seqConsNat, fstNat_seqConsNat]
          simp only [show (0 : Nat) ≠ 1 from by omega, ↓reduceIte]
          have ha_le : a ≤ encSeq xs := hys a List.mem_cons_self
          have hpos_le : posV + 1 ≤ xs.length := by simp only [List.length_cons] at hlen_sub; omega
          have hrest_ys : ∀ z ∈ rest, z ≤ encSeq xs := fun z hz => hys z (List.mem_cons_of_mem a hz)
          have hrest_len : (posV + 1) + rest.length ≤ xs.length := by simp only [List.length_cons] at hlen_sub; omega
          by_cases heq : posV = idxVal
          · simp only [heq, ↓reduceIte]
            have hmin1 : Nat.min (seqConsNat (idxVal + 1) (seqConsNat 1 a)) bdVal =
                seqConsNat (idxVal + 1) (seqConsNat 1 a) := by
              refine Nat.min_eq_left (seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ ?_ ?_)
              · change idxVal + 1 ≤ evalTermPure ρ (seqLenTerm s); rw [hlen, ← heq]; exact hpos_le
              · refine seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (by simp) ?_
                have : a ≤ evalTermPure ρ (maxTerm s dfltTerm) := by
                  rw [hmax]; exact le_trans ha_le (Nat.le_max_left _ _)
                exact this
            rw [hmin1]
            have hrec := ih (idxVal + 1) true a hrest_ys (by rw [← heq]; exact hrest_len)
              (le_trans ha_le (Nat.le_max_left _ _))
            simp only [↓reduceIte] at hrec
            rw [hrec]; simp only [List.length_cons, Nat.sub_self]
            split_ifs with hlt
            · rfl
            · exfalso; omega
          · have hmin0 : Nat.min (seqConsNat (posV + 1) (seqConsNat 0 dfltVal)) bdVal =
                seqConsNat (posV + 1) (seqConsNat 0 dfltVal) := by
              refine Nat.min_eq_left (seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ ?_ ?_)
              · change posV + 1 ≤ evalTermPure ρ (seqLenTerm s); rw [hlen]; exact hpos_le
              · refine seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (Nat.zero_le _) ?_
                have : dfltVal ≤ evalTermPure ρ (maxTerm s dfltTerm) := by
                  rw [hmax]; exact Nat.le_max_right _ _
                exact this
            simp only [heq, ↓reduceIte, hmin0]
            have hrec := ih (posV + 1) false dfltVal hrest_ys hrest_len (Nat.le_max_right _ _)
            simp only [Bool.false_eq_true, ↓reduceIte] at hrec
            rw [hrec]; simp only [List.length_cons]; split_ifs with h1 h2 h3
            · obtain ⟨m, hm⟩ : ∃ m, idxVal - posV = m + 1 := ⟨idxVal - posV - 1, by omega⟩
              have hm2 : idxVal - (posV + 1) = m := by omega
              rw [hm, hm2]; rfl
            · exfalso; omega
            · exfalso; omega
            · rw [show posV + 1 + rest.length = posV + (rest.length + 1) by omega]
        · simp only [↓reduceIte, List.foldl_cons]
          rw [hstep, fstNat_seqConsNat, sndEncNat_seqConsNat, fstNat_seqConsNat]
          simp only [↓reduceIte]
          have hrec := ih posV true val (fun z hz => hys z (List.mem_cons_of_mem a hz))
            (by simp only [List.length_cons] at hlen_sub; omega) hval
          simpa using hrec
  dsimp only [seqNthTerm]
  rw [evalTermPure_seqTailTerm, evalTermPure_seqTailTerm, hfold, evalTermPure_seqConsTerm,
    evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
  change sndEncNat (sndEncNat (xs.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
    (if false then seqConsNat 0 (seqConsNat 1 dfltVal) else seqConsNat 0 (seqConsNat 0 dfltVal)))) = _
  rw [hrun xs 0 false dfltVal (fun a ha => mem_le_encSeq xs ha) (by simp) (Nat.le_max_right _ _)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, Nat.zero_add, true_and, Nat.sub_zero]
  split_ifs with hlt
  · simp only [sndEncNat_seqConsNat]; rfl
  · simp only [sndEncNat_seqConsNat]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl

/-- Pure `Nat` 0-based first index of `x` in `xs` (returns `xs.length` when absent). -/
def listIdxOf (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => if a = x then 0 else listIdxOf x as + 1

/-- Index bound `listIdxOf x xs < xs.length` whenever `x ∈ xs`, and exact `xs[listIdxOf x xs]? = some x`. -/
theorem listIdxOf_mem_spec {x : Nat} : ∀ {xs : List Nat}, x ∈ xs →
    listIdxOf x xs < xs.length ∧ xs[listIdxOf x xs]? = some x
  | [], h => nomatch h
  | a :: as, h => by
      simp only [listIdxOf, List.length_cons]
      by_cases hax : a = x
      · subst hax; simp only [↓reduceIte]; exact ⟨Nat.zero_lt_succ _, rfl⟩
      · rcases List.mem_cons.mp h with rfl | has
        · exact absurd rfl hax
        · have ih := listIdxOf_mem_spec has
          simp only [hax, ↓reduceIte]
          exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

/-- On a duplicate-free list, `listIdxOf (xs[i]) xs = i` for every `i < xs.length`. -/
theorem listIdxOf_getElem_of_nodup : ∀ {xs : List Nat} {i : Nat}, xs.Nodup → ∀ hi : i < xs.length,
    listIdxOf xs[i] xs = i
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => by simp [listIdxOf]
  | a :: as, i + 1, hnd, hi => by
      rw [List.nodup_cons] at hnd
      have hi' : i < as.length := by simp at hi; omega
      have hmem : as[i]'hi' ∈ as := List.getElem_mem hi'
      have hne : a ≠ as[i]'hi' := fun heq => hnd.1 (heq ▸ hmem)
      simp only [List.getElem_cons_succ, listIdxOf, hne, ↓reduceIte]
      exact congrArg (· + 1) (listIdxOf_getElem_of_nodup hnd.2 hi')

/-- When `xv ∉ xs`, `listIdxOf xv xs = xs.length`. -/
theorem listIdxOf_not_mem {xv : Nat} : ∀ {xs : List Nat}, xv ∉ xs → listIdxOf xv xs = xs.length
  | [], _ => rfl
  | a :: rest, hmem => by
      simp only [List.mem_cons, not_or] at hmem
      simp only [listIdxOf, Ne.symm hmem.1, ↓reduceIte, List.length_cons, listIdxOf_not_mem hmem.2]

/-- Pure `PV₁` 0-based index finder `listIdxOf (eval x) xs` over `s = encSeq xs`. -/
def seqIndexOfTerm {ctx : Nat} (x s : PV1Term false ctx) : PV1Term false ctx :=
  let bd := pairBoundTerm oneTerm (seqLenTerm s)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let x2 : PV1Term false (ctx + 2) := x.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let found := seqHeadTerm stVar
  let pos := seqTailTerm stVar
  let step := condSharp (.eq found oneTerm) stVar
    (condSharp (.eq (.var 0) x2) (minTerm (seqConsTerm oneTerm pos) bd2)
      (minTerm (seqConsTerm zeroTerm (succTerm pos)) bd2))
  seqTailTerm (seqFoldTerm s (seqConsTerm zeroTerm zeroTerm) step bd)

/-- `seqIndexOfTerm x s` evaluates to `listIdxOf (eval x) xs` when `eval s = encSeq xs`. -/
@[simp] theorem evalTermPure_seqIndexOfTerm {ctx : Nat} (ρ : Fin ctx → Nat) (x s : PV1Term false ctx)
    (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalTermPure ρ (seqIndexOfTerm x s) = listIdxOf (evalTermPure ρ x) xs := by
  let bd := pairBoundTerm oneTerm (seqLenTerm s)
  let bdVal := evalTermPure ρ bd
  let xv := evalTermPure ρ x
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let x2 : PV1Term false (ctx + 2) := x.rename (fun i => i.succ.succ)
  let stVar : PV1Term false (ctx + 2) := .var 1
  let found := seqHeadTerm stVar
  let pos := seqTailTerm stVar
  let step := condSharp (.eq found oneTerm) stVar
    (condSharp (.eq (.var 0) x2) (minTerm (seqConsTerm oneTerm pos) bd2)
      (minTerm (seqConsTerm zeroTerm (succTerm pos)) bd2))
  have hlen : evalTermPure ρ (seqLenTerm s) = xs.length := evalTermPure_seqLenTerm ρ s xs hxs
  have hstep : ∀ a p : Nat, evalTermPure (consEnv a (consEnv p ρ)) step =
      if fstNat p = 1 then p
      else if a = xv then Nat.min (seqConsNat 1 (sndEncNat p)) bdVal
      else Nat.min (seqConsNat 0 (sndEncNat p + 1)) bdVal := fun a p => by
    have hx2 : evalTermPure (consEnv a (consEnv p ρ)) x2 = xv := by rw [evalTermPure_rename]; rfl
    have hbd2 : evalTermPure (consEnv a (consEnv p ρ)) bd2 = bdVal := by rw [evalTermPure_rename]; rfl
    have h0 : evalTermPure (consEnv a (consEnv p ρ)) (.var 0) = a := rfl
    have h1 : evalTermPure (consEnv a (consEnv p ρ)) stVar = p := rfl
    simp only [step, found, pos, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
      evalTermPure_oneTerm, evalTermPure_zeroTerm, evalTermPure_minTerm, evalTermPure_seqConsTerm,
      evalTermPure_succTerm, evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, h0, h1, hx2, hbd2]
  have hinit_bd : evalTermPure ρ (seqConsTerm zeroTerm zeroTerm) ≤ bdVal := by
    rw [evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    exact seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (Nat.zero_le _) (Nat.zero_le _)
  have hstep_bd : ∀ a p : Nat, p ≤ bdVal → evalTermPure (consEnv a (consEnv p ρ)) step ≤ bdVal := fun a p hp => by
    rw [hstep]; split_ifs; exact hp; exact Nat.min_le_right _ _; exact Nat.min_le_right _ _
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs (seqConsTerm zeroTerm zeroTerm)
    step bd bdVal rfl hinit_bd hstep_bd
  have hrun : ∀ (ys : List Nat) (fl : Bool) (posV : Nat), posV + ys.length ≤ xs.length →
      ys.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
        (seqConsNat (if fl then 1 else 0) posV) =
      if fl then seqConsNat 1 posV
      else if xv ∈ ys then seqConsNat 1 (posV + listIdxOf xv ys)
      else seqConsNat 0 (posV + ys.length) := fun ys => by
    induction ys with
    | nil => intro fl posV _; cases fl <;> simp [listIdxOf]
    | cons a rest ih =>
        intro fl posV hlen_sub
        simp only [List.foldl_cons]; rw [hstep, fstNat_seqConsNat, sndEncNat_seqConsNat]
        cases fl
        · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) ≠ 1 from by omega]
          by_cases hax : a = xv
          · subst hax
            have hmin1 : Nat.min (seqConsNat 1 posV) bdVal = seqConsNat 1 posV := by
              refine Nat.min_eq_left (seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (by simp) ?_)
              change posV ≤ evalTermPure ρ (seqLenTerm s); rw [hlen]; simp only [List.length_cons] at hlen_sub; omega
            simp only [↓reduceIte, hmin1]
            have hrec := ih true posV (by simp only [List.length_cons] at hlen_sub; omega)
            simp only [↓reduceIte, List.mem_cons, true_or, listIdxOf, Nat.add_zero] at hrec ⊢
            exact hrec
          · have hmin0 : Nat.min (seqConsNat 0 (posV + 1)) bdVal = seqConsNat 0 (posV + 1) := by
              refine Nat.min_eq_left (seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ (Nat.zero_le _) ?_)
              change posV + 1 ≤ evalTermPure ρ (seqLenTerm s)
              rw [hlen]; simp only [List.length_cons] at hlen_sub; omega
            simp only [hax, ↓reduceIte, hmin0]
            have hrec := ih false (posV + 1) (by simp only [List.length_cons] at hlen_sub; omega)
            simp only [Bool.false_eq_true, ↓reduceIte] at hrec
            rw [hrec]
            by_cases hmem : xv ∈ rest
            · simp only [hmem, ↓reduceIte, List.mem_cons, or_true, listIdxOf, hax]; congr 1; omega
            · simp only [hmem, ↓reduceIte, List.mem_cons, or_false, Ne.symm hax, List.length_cons]
              congr 1; omega
        · simp only [↓reduceIte]
          have hrec := ih true posV (by simp only [List.length_cons] at hlen_sub; omega)
          simpa using hrec
  dsimp only [seqIndexOfTerm]
  rw [evalTermPure_seqTailTerm, hfold, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
  change sndEncNat (xs.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
    (seqConsNat (if false then 1 else 0) 0)) = _
  rw [hrun xs false 0 (by simp)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sndEncNat_seqConsNat]
  split_ifs with hmem
  · simp only [sndEncNat_seqConsNat, xv]
  · simp only [sndEncNat_seqConsNat, xv]; exact (listIdxOf_not_mem hmem).symm

/-- Upper bound `bitLen (pairNat a b) ≤ 2 * bitLen a + 2 * bitLen b + 4`. -/
theorem bitLen_pairNat_le (a b : Nat) : bitLen (pairNat a b) ≤ 2 * bitLen a + 2 * bitLen b + 4 := by
  unfold pairNat
  have ha : encBitsNat a < 2 ^ (2 * bitLen a + 1) := by rw [← bitLen_encBitsNat]; exact lt_two_pow_bitLen _
  have hb : encBitsNat b < 2 ^ (2 * bitLen b + 1) := by rw [← bitLen_encBitsNat]; exact lt_two_pow_bitLen _
  have hbLen : bitLen (encBitsNat b) = 2 * bitLen b + 1 := bitLen_encBitsNat b
  rw [hbLen]
  have h4a : 4 * encBitsNat a + 1 ≤ 2 ^ (2 * bitLen a + 3) := by
    rw [show 2 * bitLen a + 3 = (2 * bitLen a + 1) + 2 by omega, Nat.pow_add]; omega
  have hmul := Nat.mul_le_mul_right (2 ^ (2 * bitLen b + 1)) h4a
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hmul
  exact bitLen_le_iff_lt_two_pow.mpr (by
    rw [show 2 * bitLen a + 2 * bitLen b + 4 = (2 * bitLen a + 3) + (2 * bitLen b + 1) by omega]
    omega)

/-- Pure `PV₁` term building `[pairNat base j | lo ≤ j < hi]` across `0 ≤ j < bitLen drive`
in a single `rangeFoldTerm` pass. -/
def seqSubrangePairTerm {ctx : Nat} (base lo hi drive : PV1Term false ctx) : PV1Term false ctx :=
  let pairBd := smashTerm (constTerm 15) (s1Term (seqConsTerm base drive))
  let bd := onesLenTerm (smashTerm (s1Term drive) pairBd)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let lo2 : PV1Term false (ctx + 2) := lo.rename (fun i => i.succ.succ)
  let hi2 : PV1Term false (ctx + 2) := hi.rename (fun i => i.succ.succ)
  let base2 : PV1Term false (ctx + 2) := base.rename (fun i => i.succ.succ)
  let inRng : PV1SharpFormula (ctx + 2) := .conj (.le lo2 (.var 0)) (.neg (.le hi2 (.var 0)))
  let push := minTerm (seqConsTerm (pairTerm base2 (.var 0)) (.var 1)) bd2
  let step := condSharp inRng push (.var 1)
  seqRevTerm (rangeFoldTerm zeroTerm step (bd.rename Fin.succ) drive)

/-- Exact evaluation of `seqSubrangePairTerm`. -/
theorem evalTermPure_seqSubrangePairTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (base lo hi drive : PV1Term false ctx) :
    evalTermPure ρ (seqSubrangePairTerm base lo hi drive) =
      encSeq (((List.range (bitLen (evalTermPure ρ drive))).filter
        (fun j => decide (evalTermPure ρ lo ≤ j ∧ j < evalTermPure ρ hi))).map
          (fun j => pairNat (evalTermPure ρ base) j)) := by
  let drV := evalTermPure ρ drive
  let bV := evalTermPure ρ base
  let loV := evalTermPure ρ lo
  let hiV := evalTermPure ρ hi
  let pairBd := smashTerm (constTerm 15) (s1Term (seqConsTerm base drive))
  let bd := onesLenTerm (smashTerm (s1Term drive) pairBd)
  let B := bitLen (smash (2 * drV + 1) (smash 15 (2 * seqConsNat bV drV + 1)))
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let lo2 : PV1Term false (ctx + 2) := lo.rename (fun i => i.succ.succ)
  let hi2 : PV1Term false (ctx + 2) := hi.rename (fun i => i.succ.succ)
  let base2 : PV1Term false (ctx + 2) := base.rename (fun i => i.succ.succ)
  let inRng : PV1SharpFormula (ctx + 2) := .conj (.le lo2 (.var 0)) (.neg (.le hi2 (.var 0)))
  let push := minTerm (seqConsTerm (pairTerm base2 (.var 0)) (.var 1)) bd2
  let step := condSharp inRng push (.var 1)
  have hbdVal : evalTermPure ρ bd = onesWord B := by
    simp only [bd, pairBd, evalTermPure_onesLenTerm, evalTermPure_smashTerm, evalTermPure_s1Term,
      evalTermPure_constTerm, evalTermPure_seqConsTerm, B, bV, drV]
  have hbd_succ : evalTermPure (consEnv drV ρ) (bd.rename Fin.succ) = onesWord B := by
    rw [evalTermPure_weaken, hbdVal]
  have hstep : ∀ i p : Nat, evalTermPure (consEnv i (consEnv p ρ)) step =
      if loV ≤ i ∧ i < hiV then Nat.min (seqConsNat (pairNat bV i) p) (onesWord B) else p := fun i p => by
    have hlo : evalTermPure (consEnv i (consEnv p ρ)) lo2 = loV := by rw [evalTermPure_rename]; rfl
    have hhi : evalTermPure (consEnv i (consEnv p ρ)) hi2 = hiV := by rw [evalTermPure_rename]; rfl
    have hba : evalTermPure (consEnv i (consEnv p ρ)) base2 = bV := by rw [evalTermPure_rename]; rfl
    have hbd2 : evalTermPure (consEnv i (consEnv p ρ)) bd2 = onesWord B := by
      rw [evalTermPure_rename]; exact hbdVal
    have h0 : evalTermPure (consEnv i (consEnv p ρ)) (.var 0) = i := rfl
    have h1 : evalTermPure (consEnv i (consEnv p ρ)) (.var 1) = p := rfl
    simp only [step, inRng, push, evalTermPure_condSharp, evalSharp, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le, evalTermPure_minTerm, evalTermPure_seqConsTerm,
      evalTermPure_pairTerm, hlo, hhi, hba, hbd2, h0, h1]
  have hfold := evalTermPure_rangeFoldTerm ρ zeroTerm step (bd.rename Fin.succ) drive (onesWord B)
    hbd_succ (by rw [evalTermPure_zeroTerm]; exact Nat.zero_le _)
    (fun i p hp => by rw [hstep]; split_ifs; exact Nat.min_le_right _ _; exact hp)
  have h15 : bitLen 15 = 4 := by
    rw [bitLen_pos (by omega), show (15 : Nat) / 2 = 7 from rfl, bitLen_seven]
  have hB_ge : bitLen drV * (4 * bitLen bV + 4 * bitLen drV + 11) ≤ B := by
    dsimp only [B]
    rw [smash, bitLen_two_pow_eq, bitLen_s1, smash, bitLen_two_pow_eq, h15, bitLen_s1, bitLen_seqConsNat]
    have hle : 4 * bitLen bV + 4 * bitLen drV + 11 ≤ 4 * (2 * bitLen bV + 3 + bitLen drV + 1) + 1 := by omega
    have h1 := Nat.mul_le_mul_left (bitLen drV) hle
    have h2 : bitLen drV * (4 * (2 * bitLen bV + 3 + bitLen drV + 1) + 1) ≤
        (bitLen drV + 1) * (4 * (2 * bitLen bV + 3 + bitLen drV + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have hstep_bits : ∀ i, i < bitLen drV →
      2 * bitLen (pairNat bV i) + 3 ≤ 4 * bitLen bV + 4 * bitLen drV + 11 := by
    intro i hi
    have hi_dr : i ≤ drV := Nat.le_trans (Nat.le_of_lt hi) (bitLen_le_self drV)
    have hbl_i : bitLen i ≤ bitLen drV := bitLen_mono hi_dr
    have hbl_p := bitLen_pairNat_le bV i
    omega
  have hsum_bd : ∀ (L : List Nat),
      (∀ x ∈ L, 2 * bitLen x + 3 ≤ 4 * bitLen bV + 4 * bitLen drV + 11) →
      bitLen (encSeq L) ≤ L.length * (4 * bitLen bV + 4 * bitLen drV + 11) := fun L => by
    induction L with
    | nil => intro _; simp [encSeq, bitLen_zero]
    | cons z zs ihL =>
        intro hz
        have hz0 := hz z List.mem_cons_self
        have hz1 := ihL (fun w hw => hz w (List.mem_cons_of_mem z hw))
        simp only [encSeq, bitLen_seqConsNat, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have hrun : ∀ k : Nat, k ≤ bitLen drV →
      (List.range k).foldl (fun p i => evalTermPure (consEnv i (consEnv p ρ)) step) 0 =
        encSeq (((List.range k).filter (fun j => decide (loV ≤ j ∧ j < hiV))).map
          (fun j => pairNat bV j)).reverse := fun k => by
    induction k with
    | zero => intro _; simp [encSeq]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.filter_append, List.filter_singleton, List.map_append,
          List.reverse_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), hstep]
        set revK := (((List.range k).filter (fun j => decide (loV ≤ j ∧ j < hiV))).map
          (fun j => pairNat bV j)).reverse
        by_cases hc : loV ≤ k ∧ k < hiV
        · simp only [hc, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.singleton_append]
          have hrev_len : revK.length ≤ k := by
            dsimp only [revK]; rw [List.length_reverse, List.length_map]
            exact le_trans (List.length_filter_le _ _) (by simp)
          have hbound_el : ∀ x ∈ revK, 2 * bitLen x + 3 ≤ 4 * bitLen bV + 4 * bitLen drV + 11 := by
            intro x hx
            dsimp only [revK] at hx; rw [List.mem_reverse, List.mem_map] at hx
            rcases hx with ⟨j, hj, rfl⟩
            exact hstep_bits j (by have := List.mem_range.mp (List.mem_filter.mp hj).1; omega)
          have hpref : bitLen (encSeq revK) ≤ k * (4 * bitLen bV + 4 * bitLen drV + 11) :=
            le_trans (hsum_bd revK hbound_el) (Nat.mul_le_mul_right _ hrev_len)
          have hk_bits := hstep_bits k (by omega)
          have hnew_bits : bitLen (encSeq (pairNat bV k :: revK)) ≤ B := by
            simp only [encSeq, bitLen_seqConsNat]
            have hmul : (k + 1) * (4 * bitLen bV + 4 * bitLen drV + 11) ≤
                bitLen drV * (4 * bitLen bV + 4 * bitLen drV + 11) := Nat.mul_le_mul_right _ hk
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          exact Nat.min_eq_left (encSeq_le_onesWord_of_bitLen_le (pairNat bV k :: revK) B hnew_bits)
        · simp only [hc, decide_false, Bool.cond_false, List.map_nil, List.reverse_nil, List.append_nil,
            ↓reduceIte, List.nil_append]
  dsimp only [seqSubrangePairTerm]
  have heq : evalTermPure ρ (rangeFoldTerm zeroTerm step (bd.rename Fin.succ) drive) =
      encSeq (((List.range (bitLen drV)).filter (fun j => decide (loV ≤ j ∧ j < hiV))).map
        (fun j => pairNat bV j)).reverse := by
    rw [hfold, evalTermPure_zeroTerm]
    exact hrun (bitLen drV) (Nat.le_refl _)
  rw [evalTermPure_seqRevTerm ρ _ _ heq, List.reverse_reverse]

/-- Choice-free `#sources = #sinks` identity on any finite list `L` for Boolean predicates `P, Q`
having equal count `(L.filter P).length = (L.filter Q).length`. -/
theorem filter_diff_length_eq {L : List Nat} (P Q : Nat → Bool)
    (hbij : (L.filter P).length = (L.filter Q).length) :
    (L.filter (fun u => P u && !Q u)).length = (L.filter (fun u => !P u && Q u)).length := by
  have hP := list_filter_partition_length Q (L.filter P)
  have hQ := list_filter_partition_length P (L.filter Q)
  rw [List.filter_filter, List.filter_filter] at hP hQ
  have hPQ1 : L.filter (fun x => Q x && P x) = L.filter (fun x => P x && Q x) :=
    list_filter_congr_mem fun x _ => Bool.and_comm _ _
  have hPQ2 : L.filter (fun x => !Q x && P x) = L.filter (fun x => P x && !Q x) :=
    list_filter_congr_mem fun x _ => Bool.and_comm _ _
  rw [hPQ1, hPQ2] at hP
  rw [list_filter_congr_mem (L := L) (Q := fun x => !P x && Q x) (fun x _ => rfl)] at hQ
  omega

/-- On every `PV1EndOfLineInstance`, the number of sources (`HasOut ∧ ¬ HasIn`) equals the number
of sinks (`¬ HasOut ∧ HasIn`) on `[0, B]`. -/
theorem eol_sources_length_eq_sinks_length {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    ((List.range (evalTermPure ρ G.bound + 1)).filter
      (fun u => evalSharp (consEnv u ρ) (eolIsSourceForm G))).length =
    ((List.range (evalTermPure ρ G.bound + 1)).filter
      (fun u => evalSharp (consEnv u ρ) (eolIsSinkForm G))).length := by
  let L := List.range (evalTermPure ρ G.bound + 1)
  have hdiff := filter_diff_length_eq (L := L)
    (fun u => evalSharp (consEnv u ρ) G.hasOutForm)
    (fun u => evalSharp (consEnv u ρ) G.hasInForm)
    (eol_hasOut_hasIn_bijection G ρ)
  have hS : L.filter (fun u => evalSharp (consEnv u ρ) (eolIsSourceForm G)) =
      L.filter (fun u => evalSharp (consEnv u ρ) G.hasOutForm &&
        !(evalSharp (consEnv u ρ) G.hasInForm)) :=
    list_filter_congr_mem fun u hu => by
      have huB : u ≤ evalTermPure ρ G.bound := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
      simp only [eolIsSourceForm, evalSharp, evalTermPure_var, consEnv_zero, evalTermPure_weaken,
        decide_eq_true huB, Bool.true_and, Bool.and_comm]
  have hT : L.filter (fun u => evalSharp (consEnv u ρ) (eolIsSinkForm G)) =
      L.filter (fun u => !(evalSharp (consEnv u ρ) G.hasOutForm) &&
        evalSharp (consEnv u ρ) G.hasInForm) :=
    list_filter_congr_mem fun u hu => by
      have huB : u ≤ evalTermPure ρ G.bound := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
      simp only [eolIsSinkForm, evalSharp, evalTermPure_var, consEnv_zero, evalTermPure_weaken,
        decide_eq_true huB, Bool.true_and, Bool.and_comm]
  rw [hS, hT]; exact hdiff

/-- Double-sum transposition over two lists `L₁, L₂ : List Nat`. -/
theorem list_sum_swap (L₁ L₂ : List Nat) (f : Nat → Nat → Nat) :
    (L₁.map (fun u => (L₂.map (fun v => f u v)).sum)).sum =
    (L₂.map (fun v => (L₁.map (fun u => f u v)).sum)).sum := by
  induction L₁ with
  | nil => simp
  | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction L₂ with
      | nil => simp
      | cons v vs ihv =>
          simp only [List.map_cons, List.sum_cons] at ihv ⊢
          omega

/-- Filtered length equals sum of `{0, 1}` indicators. -/
theorem list_filter_length_eq_sum (L : List Nat) (P : Nat → Bool) :
    (L.filter P).length = (L.map (fun x => if P x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P x <;> (simp [ih]; try omega)

/-- For `Nodup` lists `S ⊆ L`, `S.length` equals `∑_{v ∈ L} (if S.elem v then 1 else 0)`. -/
theorem nodup_length_eq_sum_indicator {S L : List Nat} (hndS : S.Nodup) (hndL : L.Nodup)
    (hsub : ∀ x ∈ S, x ∈ L) :
    S.length = (L.map (fun v => if S.elem v then 1 else 0)).sum := by
  rw [← list_filter_length_eq_sum]
  refine Nat.le_antisymm
    (nodup_length_le_of_subset hndS fun x hx => List.mem_filter.mpr ⟨hsub x hx, by simp [hx]⟩)
    (nodup_length_le_of_subset (nodup_filter_nat hndL) fun x hx => by
      simpa using (List.mem_filter.mp hx).2)

/-! ## Section 2: `PPADS` (`Sink`), `k-Sink`, `MS-Sink`, & `k = m` Non-Total Guard -/

/-- Syntactic `PV₁`-encoded `Sink` (`PPADS`, `HG18` Definition 4) instance in context `ctx`:
same directed graph syntax on `[0, bound(ρ)]` as `PV1EndOfLineInstance`, accepting only `0` if
`0` is not a proper source, or a sink `u ≠ 0` (`HasIn u ∧ ¬ HasOut u`). -/
structure PV1SinkInstance (ctx : Nat) where
  -- Polynomial upper bound `B(ρ)` on vertices `[0, B(ρ)]`.
  bound : PV1Term false ctx
  -- Raw predecessor pointer term (slot `0` is vertex `u`).
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term (slot `0` is vertex `u`).
  succRaw : PV1Term false (ctx + 1)

/-- Underlying `PV1EndOfLineInstance` graph of a `PV1SinkInstance`. -/
def PV1SinkInstance.toGraph {ctx : Nat} (I : PV1SinkInstance ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩

/-- Semantic `Sink` (`PPADS`) solution predicate at vertex `u`. -/
def PV1SinkInstance.IsSolution {ctx : Nat} (I : PV1SinkInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧
    ((u = 0 ∧ (¬ I.toGraph.HasOut ρ 0 ∨ I.toGraph.HasIn ρ 0)) ∨
      (u ≠ 0 ∧ I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u))

/-- Sharply bounded `Sink` solution formula at vertex `u` (slot `0`). -/
def PV1SinkInstance.isSolutionForm {ctx : Nat} (I : PV1SinkInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .disj
    (.conj (.eq (.var 0) zeroTerm) (.disj (.neg I.toGraph.hasOutForm) I.toGraph.hasInForm))
    (.conj (.neg (.eq (.var 0) zeroTerm)) (.conj I.toGraph.hasInForm (.neg I.toGraph.hasOutForm)))

/-- `isSolutionForm` evaluates to `true` iff the witness condition of `PV1SinkInstance.IsSolution` holds. -/
theorem PV1SinkInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1SinkInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔
      ((u = 0 ∧ (¬ I.toGraph.HasOut ρ 0 ∨ I.toGraph.HasIn ρ 0)) ∨
        (u ≠ 0 ∧ I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u)) := by
  simp only [PV1SinkInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq]
  simp only [evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero,
    I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff]
  exact ⟨fun h => h.elim (fun ⟨he, h0⟩ => Or.inl ⟨he, he ▸ h0⟩) Or.inr,
    fun h => h.elim (fun ⟨he, h0⟩ => Or.inl ⟨he, he ▸ h0⟩) Or.inr⟩

/-- Helper: constructive extraction of `k` distinct sinks on any `PV1EndOfLineInstance` given a
duplicate-free list `ss` of valid sources (`∀ s ∈ ss, eolIsSource G ρ s`). -/
theorem exists_k_sinks_of_sources {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ss : List Nat) (hnd : ss.Nodup) (hsrc : ∀ s ∈ ss, eolIsSource G ρ s) :
    ∃ ts : List Nat, ts.length = ss.length ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, eolIsSink G ρ t := by
  let L := List.range (evalTermPure ρ G.bound + 1)
  let S := L.filter (fun u => evalSharp (consEnv u ρ) (eolIsSourceForm G))
  let T := L.filter (fun u => evalSharp (consEnv u ρ) (eolIsSinkForm G))
  have hle_S : ss.length ≤ S.length := nodup_length_le_of_subset hnd fun s hs => by
    have hse := hsrc s hs
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hse.1),
      (evalSharp_eolClass_iff G ρ s).1.mpr hse⟩
  have hST : S.length = T.length := eol_sources_length_eq_sinks_length G ρ
  refine ⟨T.take ss.length, by rw [List.length_take, Nat.min_eq_left (by omega)], ?_, ?_⟩
  · have hpw : T.Pairwise (· < ·) := (range_pairwise_lt _).filter _
    exact hpw.take
  · intro t ht
    have htT := List.mem_of_mem_take ht
    exact (evalSharp_eolClass_iff G ρ t).2.1.mp (List.mem_filter.mp htT).2

/-- **Choice-Free `PPADS` / `Sink` Totality (`sink_total`, `[propext, Quot.sound]`):**
Every `PV1SinkInstance` admits a valid solution `u ≤ I.bound(ρ)` on every input `ρ`. -/
theorem sink_total {ctx : Nat} (I : PV1SinkInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  cases h0 : evalSharp (consEnv 0 ρ) (eolIsSourceForm I.toGraph) with
  | false =>
      refine ⟨0, Nat.zero_le _, Or.inl ⟨rfl, ?_⟩⟩
      have hns : ¬ eolIsSource I.toGraph ρ 0 := fun h => by
        rw [(evalSharp_eolClass_iff I.toGraph ρ 0).1.mpr h] at h0; cases h0
      by_cases hI : I.toGraph.HasIn ρ 0
      · exact Or.inr hI
      · exact Or.inl fun hO => hns ⟨Nat.zero_le _, hI, hO⟩
  | true =>
      have hs0 := (evalSharp_eolClass_iff I.toGraph ρ 0).1.mp h0
      obtain ⟨ts, hlen, _, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ [0] (List.nodup_singleton 0)
        (fun s hs => (List.mem_singleton.mp hs) ▸ hs0)
      cases ts with
      | nil => simp at hlen
      | cons t _ =>
          have ht := hts t List.mem_cons_self
          have hne : t ≠ 0 := fun h => hs0.2.1 (h ▸ ht.2.1)
          exact ⟨t, ht.1, Or.inr ⟨hne, ht.2.1, ht.2.2⟩⟩

/-- Package any `PV1SinkInstance` as a uniform `PV1SearchProblem`. -/
def PV1SinkInstance.toSearchProblem {ctx : Nat} (I : PV1SinkInstance ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨u, hu, h⟩ := sink_total I r; ⟨u, hu, (I.eval_isSolutionForm_iff r u).mpr h⟩)

/-- `I.toSearchProblem.IsSolution ρ u` equals `I.IsSolution ρ u`. -/
theorem PV1SinkInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1SinkInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ u

/-- **Syntactic Inclusion (`eol_reduces_to_sink`, `PPAD ⊆ PPADS`):**
Every `Sink` solution of a graph is immediately an `EndOfLine` solution. -/
def eol_reduces_to_sink {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (PV1SinkInstance.mk I.bound I.predRaw I.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1SinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff]
    exact ⟨hz.1, hz.2.elim Or.inl fun ⟨hne, hi, ho⟩ => Or.inr ⟨hne, Or.inl ⟨hi, ho⟩⟩⟩

/-- Syntactic `k`-source single-sink instance (`kS-Sink`, `HG18 §4.1 p. 11`, `1 ≤ k`):
given `k` known sources `[0, ..., k - 1]`, find a faulty known source or a sink `u ≥ k`. -/
structure PV1KSourceOneSinkInstance (k ctx : Nat) where
  -- At least one known source (`1 ≤ k`).
  hk : 1 ≤ k
  -- Raw polynomial upper bound term `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- Vertex upper bound `max(rawBound(ρ), k - 1)`. -/
def PV1KSourceOneSinkInstance.bound {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) :
    PV1Term false ctx :=
  maxTerm I.rawBound (constTerm (k - 1))

/-- Every given source index `< k` satisfies `u ≤ eval bound`. -/
theorem PV1KSourceOneSinkInstance.lt_k_le_bound {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx)
    (ρ : Fin ctx → Nat) {u : Nat} (hu : u < k) : u ≤ evalTermPure ρ I.bound := by
  simp only [PV1KSourceOneSinkInstance.bound, evalTermPure, evalTerm_maxTerm, evalTerm_constTerm]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- Underlying `PV1EndOfLineInstance` graph of `kS-Sink`. -/
def PV1KSourceOneSinkInstance.toGraph {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) :
    PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩

/-- Solution predicate for `kS-Sink`. -/
def PV1KSourceOneSinkInstance.IsSolution {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧
    ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
      (k ≤ u ∧ I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u))

/-- Sharply bounded solution formula for `kS-Sink`. -/
def PV1KSourceOneSinkInstance.isSolutionForm {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) :
    PV1SharpFormula (ctx + 1) :=
  let isK : PV1SharpFormula (ctx + 1) := .neg (.le (constTerm k) (.var 0))
  .disj (.conj isK (.disj (.neg I.toGraph.hasOutForm) I.toGraph.hasInForm))
    (.conj (.neg isK) (.conj I.toGraph.hasInForm (.neg I.toGraph.hasOutForm)))

/-- Evaluation bridge for `PV1KSourceOneSinkInstance.isSolutionForm`. -/
theorem PV1KSourceOneSinkInstance.eval_isSolutionForm_iff {k ctx : Nat}
    (I : PV1KSourceOneSinkInstance k ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔
      ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
        (k ≤ u ∧ I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u)) := by
  simp only [PV1KSourceOneSinkInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, evalTermPure, evalTerm_constTerm,
    evalTerm_var, consEnv_zero, I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff,
    Bool.not_eq_false', Nat.not_le, Nat.not_lt]

/-- Choice-free totality of `kS-Sink`. -/
theorem kSourceOneSink_total {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  let bad := (List.range k).filter (fun s => !evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph))
  cases hbad : bad with
  | cons s _ =>
      have hmb : s ∈ bad := by rw [hbad]; exact List.mem_cons_self
      have hm := List.mem_filter.mp hmb
      have hsk := List.mem_range.mp hm.1
      have hns : ¬ eolIsSource I.toGraph ρ s := fun hs => by
        have ht := (evalSharp_eolClass_iff I.toGraph ρ s).1.mpr hs
        have hbf : (!evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)) = true := hm.2
        rw [ht] at hbf; cases hbf
      refine ⟨s, I.lt_k_le_bound ρ hsk, Or.inl ⟨hsk, ?_⟩⟩
      by_cases hI : I.toGraph.HasIn ρ s
      · exact Or.inr hI
      · exact Or.inl fun hO => hns ⟨I.lt_k_le_bound ρ hsk, hI, hO⟩
  | nil =>
      have hsrc : ∀ s ∈ List.range k, eolIsSource I.toGraph ρ s := fun s hs => by
        cases hst : evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)
        · have hm : s ∈ bad := List.mem_filter.mpr ⟨hs, by simp [hst]⟩
          rw [hbad] at hm; cases hm
        · exact (evalSharp_eolClass_iff I.toGraph ρ s).1.mp hst
      obtain ⟨ts, hlen, _, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ (List.range k)
        List.nodup_range hsrc
      cases ts with
      | nil => have := I.hk; simp at hlen; omega
      | cons t _ =>
          have ht := hts t List.mem_cons_self
          have hge : k ≤ t := by
            by_contra hlt
            exact (hsrc t (List.mem_range.mpr (by omega))).2.1 ht.2.1
          exact ⟨t, ht.1, Or.inr ⟨hge, ht.2.1, ht.2.2⟩⟩

/-- Package `PV1KSourceOneSinkInstance` as a `PV1SearchProblem`. -/
def PV1KSourceOneSinkInstance.toSearchProblem {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨u, hu, h⟩ := kSourceOneSink_total I r; ⟨u, hu, (I.eval_isSolutionForm_iff r u).mpr h⟩)

/-- `I.toSearchProblem.IsSolution ρ u` equals `I.IsSolution ρ u`. -/
theorem PV1KSourceOneSinkInstance.toSearchProblem_isSolution_iff {k ctx : Nat}
    (I : PV1KSourceOneSinkInstance k ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ u

/-- **`kS-Sink ≤_m Sink` (`HG18 §4.1 p. 11`):** simply ignore extra known sources `1..k-1`. -/
def kSourceOneSink_reduces_to_sink {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx) :
    ManyOneReduces I.toSearchProblem (PV1SinkInstance.mk I.bound I.predRaw I.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1SinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KSourceOneSinkInstance.toSearchProblem_isSolution_iff]
    rcases hz with ⟨hzB, ⟨rfl, h0⟩ | ⟨_, hi, ho⟩⟩
    · exact ⟨hzB, Or.inl ⟨I.hk, h0⟩⟩
    · by_cases hzk : z < k
      · exact ⟨hzB, Or.inl ⟨hzk, Or.inr hi⟩⟩
      · exact ⟨hzB, Or.inr ⟨Nat.le_of_not_lt hzk, hi, ho⟩⟩

/-- **`Sink ≤_m kS-Sink` (`HG18 §4.1 p. 11`):** embeds `Sink` via `k` disjoint copies. -/
def sink_reduces_to_kSourceOneSink {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1SinkInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let K := eolToKSource k hk I.toGraph
       PV1KSourceOneSinkInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (iterHalfTerm (bitLen k) (.var 0)).toFunc
  sound ρ z hz := by
    let K := eolToKSource k hk I.toGraph
    let K1 : PV1KSourceOneSinkInstance k ctx := ⟨hk, K.rawBound, K.predRaw, K.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hz
    change K1.toSearchProblem.IsSolution ρ z at hz
    rw [PV1KSourceOneSinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_iterHalfTerm,
      evalTermPure_var, consEnv_zero]
    obtain ⟨hB, hsem⟩ := eolToKSource_sem k hk I.toGraph ρ
    have hK_eq : K1.toGraph = K.toGraph := rfl
    have hKB_eq : evalTermPure ρ K1.bound = evalTermPure ρ K.bound := rfl
    rcases hz with ⟨hzB, hcase⟩
    rw [hKB_eq] at hzB; rw [hK_eq] at hcase
    have hz_lt : z % 2 ^ bitLen k < k := if h : z % 2 ^ bitLen k < k then h else by
      have hn := (hsem z hzB).2 (Nat.le_of_not_lt h)
      rcases hcase with ⟨hlt, _⟩ | ⟨_, hi, _⟩
      · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt h) (Nat.mod_le z _)))
      · exact absurd hi hn.2
    have hP : 0 < 2 ^ bitLen k := Nat.pow_pos (by omega); have hk_lt := lt_two_pow_bitLen k
    have hvB := div_le_of_mul_add_lt hP
      (le_trans (hB ▸ hzB) (Nat.add_le_add_left (by omega : k - 1 ≤ 2 ^ bitLen k - 1) _))
    have hio := (hsem z hzB).1 hz_lt
    refine ⟨hvB, ?_⟩
    rcases hcase with ⟨hz_lt_k, hbad⟩ | ⟨_, hi, ho⟩
    · have hv0 : z / 2 ^ bitLen k = 0 := Nat.div_eq_of_lt (Nat.lt_trans hz_lt_k hk_lt)
      exact Or.inl ⟨hv0, hbad.elim (fun hno => Or.inl fun h => hno (hio.1.mpr (hv0 ▸ h)))
        (fun hni => Or.inr (hv0 ▸ hio.2.mp hni))⟩
    · by_cases hv0 : z / 2 ^ bitLen k = 0
      · exact Or.inl ⟨hv0, Or.inr (hv0 ▸ hio.2.mp hi)⟩
      · exact Or.inr ⟨hv0, hio.2.mp hi, fun h => ho (hio.1.mpr h)⟩

/-- Syntactic `PV₁`-encoded `k`-source `k`-Sink (`k-Sink`, `HG18` Definition 5, `1 ≤ k`):
given `k` known sources `0, ..., k - 1`, output either a faulty known source `[s]` (`s < k`)
or `encSeq xs` listing `k` strictly ascending (hence distinct) sinks `x₁ < ... < x_k`. -/
structure PV1KSinkInstance (k ctx : Nat) where
  -- At least one known source and target sink (`1 ≤ k`).
  hk : 1 ≤ k
  -- Raw polynomial upper bound term `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- Vertex upper bound `max(rawBound(ρ), k - 1)`. -/
def PV1KSinkInstance.bound {k ctx : Nat} (I : PV1KSinkInstance k ctx) : PV1Term false ctx :=
  maxTerm I.rawBound (constTerm (k - 1))

/-- Every given source index `< k` satisfies `u ≤ eval bound`. -/
theorem PV1KSinkInstance.lt_k_le_bound {k ctx : Nat} (I : PV1KSinkInstance k ctx)
    (ρ : Fin ctx → Nat) {u : Nat} (hu : u < k) : u ≤ evalTermPure ρ I.bound := by
  simp only [PV1KSinkInstance.bound, evalTermPure, evalTerm_maxTerm, evalTerm_constTerm]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- Underlying `PV1EndOfLineInstance` graph of `k-Sink`. -/
def PV1KSinkInstance.toGraph {k ctx : Nat} (I : PV1KSinkInstance k ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩

/-- Polynomial witness upper bound `glBoundTerm (encSeqConstTerm (List.range k)) I.bound` for `k-Sink`. -/
def PV1KSinkInstance.witBound {k ctx : Nat} (I : PV1KSinkInstance k ctx) : PV1Term false ctx :=
  glBoundTerm (encSeqConstTerm (List.range k)) I.bound

/-- Semantic `k-Sink` solution predicate for encoded witness `w`. -/
def PV1KSinkInstance.IsSolution {k ctx : Nat} (I : PV1KSinkInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  ∃ xs : List Nat, w = encSeq xs ∧
    ((∃ s : Nat, xs = [s] ∧ s < k ∧ (¬ I.toGraph.HasOut ρ s ∨ I.toGraph.HasIn ρ s)) ∨
      (xs.length = k ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I.toGraph ρ x))

/-- Every valid witness list of `k-Sink` is bounded by `I.witBound(ρ)`. -/
theorem PV1KSinkInstance.wit_le_witBound {k ctx : Nat} (I : PV1KSinkInstance k ctx) (ρ : Fin ctx → Nat)
    (xs : List Nat) (hlen : xs.length ≤ k) (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ I.bound) :
    encSeq xs ≤ evalTermPure ρ I.witBound := by
  dsimp only [PV1KSinkInstance.witBound]
  rw [evalTermPure_glBoundTerm, evalTermPure_encSeqConstTerm]
  apply encSeq_le_onesWord_of_bitLen_le
  have h1 := bitLen_encSeq_le_of_all_le (evalTermPure ρ I.bound) xs hbd
  have h2 := three_mul_length_le_bitLen_encSeq (List.range k)
  rw [List.length_range] at h2
  set b := bitLen (evalTermPure ρ I.bound)
  have h3 : xs.length * (2 * b + 3) ≤ k * (3 * (b + 1) + 1) := by
    calc xs.length * (2 * b + 3) ≤ k * (2 * b + 3) := Nat.mul_le_mul_right _ hlen
      _ ≤ k * (3 * (b + 1) + 1) := Nat.mul_le_mul_left k (by omega)
  have h4 : k * (3 * (b + 1) + 1) ≤ (3 * k) * (3 * (b + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans h1 (le_trans h3 (le_trans h4 (Nat.mul_le_mul_right _ h2)))

/-- Sharply bounded solution predicate for `k-Sink` at encoded sequence `w` (slot `0`). -/
def PV1KSinkInstance.isSolutionForm {k ctx : Nat} (I : PV1KSinkInstance k ctx) :
    PV1SharpFormula (ctx + 1) :=
  let s := seqHeadTerm (.var 0)
  let badSrc : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) oneTerm)
      (.conj (.neg (.le (constTerm k) s))
        (.disj (.neg (I.toGraph.hasOutForm.subst (substZeroInPlace s)))
          (I.toGraph.hasInForm.subst (substZeroInPlace s))))
  let goodSinks : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (constTerm k))
      (.conj (seqIsStrictSortedForm (.var 0)) (seqAllForm (eolIsSinkForm (eolWeaken I.toGraph)) (.var 0)))
  .conj (isEncSeqForm (.var 0)) (.disj badSrc goodSinks)

/-- Evaluation of `PV1KSinkInstance.isSolutionForm` matches `PV1KSinkInstance.IsSolution`. -/
theorem PV1KSinkInstance.eval_isSolutionForm_iff {k ctx : Nat} (I : PV1KSinkInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔ I.IsSolution ρ w := by
  constructor
  · intro h
    dsimp only [PV1KSinkInstance.isSolutionForm] at h
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨hEnc, hDisj⟩
    obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff (consEnv w ρ) (.var 0)).mp hEnc
    have hxs' : w = encSeq xs := hxs
    refine ⟨xs, hxs', ?_⟩
    rcases hDisj with ⟨hLen1, hSk, hBad⟩ | ⟨hLenK, hSort, hAll⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq] at hLen1 hSk hBad
      simp only [evalTermPure_oneTerm, evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var,
        consEnv_zero, evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff,
        I.toGraph.eval_hasInForm_iff] at hLen1 hSk hBad
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLen1
      cases xs with
      | nil => simp at hLen1
      | cons s rest =>
          cases rest with
          | cons _ _ => simp at hLen1
          | nil =>
              rw [hxs'] at hSk hBad
              simp only [encSeq, fstNat_seqConsNat] at hSk hBad
              exact ⟨s, rfl, Nat.not_le.mp hSk, hBad⟩
    · right
      simp only [evalSharp, evalTermPure_constTerm, decide_eq_true_eq] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      exact ⟨hLenK, hpw, fun x hx => by
        have hx' := hall x hx
        rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.2.1] at hx'
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mp hx'⟩
  · rintro ⟨xs, rfl, hcase⟩
    dsimp only [PV1KSinkInstance.isSolutionForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(evalSharp_isEncSeqForm_iff (consEnv (encSeq xs) ρ) (.var 0)).mpr ⟨xs, rfl⟩, ?_⟩
    rcases hcase with ⟨s, rfl, hsk, hbad⟩ | ⟨hlen, hpw, hall⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq]
      simp only [evalTermPure_oneTerm, evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var,
        consEnv_zero, evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff,
        I.toGraph.eval_hasInForm_iff, encSeq, fstNat_seqConsNat]
      rw [evalTermPure_seqLenTerm _ (.var 0) [s] rfl]
      exact ⟨rfl, Nat.not_le.mpr hsk, hbad⟩
    · right
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl, evalTermPure_constTerm]; exact hlen
      · rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.2.1]
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mpr (hall x hx)

/-- **Choice-Free `k-Sink` Totality (`kSink_total`, `[propext, Quot.sound]`):**
Every `PV1KSinkInstance` admits a bounded valid solution `w ≤ witBound(ρ)`. -/
theorem kSink_total {k ctx : Nat} (I : PV1KSinkInstance k ctx) (ρ : Fin ctx → Nat) :
    ∃ w ≤ evalTermPure ρ I.witBound, I.IsSolution ρ w := by
  let bad := (List.range k).filter (fun s => !evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph))
  cases hbad : bad with
  | cons s _ =>
      have hmb : s ∈ bad := by rw [hbad]; exact List.mem_cons_self
      have hm := List.mem_filter.mp hmb
      have hsk := List.mem_range.mp hm.1
      have hns : ¬ eolIsSource I.toGraph ρ s := fun hs => by
        have ht := (evalSharp_eolClass_iff I.toGraph ρ s).1.mpr hs
        have hbf : (!evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)) = true := hm.2
        rw [ht] at hbf; cases hbf
      refine ⟨encSeq [s], I.wit_le_witBound ρ [s] I.hk
        (fun x hx => (List.mem_singleton.mp hx) ▸ I.lt_k_le_bound ρ hsk),
        ⟨[s], rfl, Or.inl ⟨s, rfl, hsk, ?_⟩⟩⟩
      by_cases hI : I.toGraph.HasIn ρ s
      · exact Or.inr hI
      · exact Or.inl fun hO => hns ⟨I.lt_k_le_bound ρ hsk, hI, hO⟩
  | nil =>
      have hsrc : ∀ s ∈ List.range k, eolIsSource I.toGraph ρ s := fun s hs => by
        cases hst : evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)
        · have hm : s ∈ bad := List.mem_filter.mpr ⟨hs, by simp [hst]⟩
          rw [hbad] at hm; cases hm
        · exact (evalSharp_eolClass_iff I.toGraph ρ s).1.mp hst
      obtain ⟨ts, hlen, hpw, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ (List.range k)
        List.nodup_range hsrc
      rw [List.length_range] at hlen
      exact ⟨encSeq ts, I.wit_le_witBound ρ ts (by omega) (fun t ht => (hts t ht).1),
        ⟨ts, rfl, Or.inr ⟨hlen, hpw, hts⟩⟩⟩

/-- Package any `PV1KSinkInstance` as a uniform `PV1SearchProblem`. -/
def PV1KSinkInstance.toSearchProblem {k ctx : Nat} (I : PV1KSinkInstance k ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.witBound I.isSolutionForm
    (fun r => let ⟨w, hwB, hw⟩ := kSink_total I r; ⟨w, hwB, (I.eval_isSolutionForm_iff r w).mpr hw⟩)

/-- `I.toSearchProblem.IsSolution ρ w` equals `w ≤ I.witBound(ρ) ∧ I.IsSolution ρ w`. -/
theorem PV1KSinkInstance.toSearchProblem_isSolution_iff {k ctx : Nat} (I : PV1KSinkInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ (w ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ w) :=
  searchProblem_isSolution_of_sharp I.witBound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ w

/-- Pure `PV₁` witness extractor mapping a `Sink` solution on `glEoL ssTerm I` to either `[s]`
(a faulty source `s ∈ ss`) or `xs` (a strictly sorted `ss.length`-tuple of sinks of `I`). -/
def glSinkWitExtract {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) :
    PV1Term false (ctx + 1) :=
  let ssRen := ssTerm.rename Fin.succ
  let Iw := eolWeaken I
  let allSrc := seqAllForm (eolIsSourceForm Iw) ssRen
  let xs := seqHeadTerm (swapZeroTerm (.var 0) (seqSingletonTerm ssRen))
  condSharp allSrc xs (seqSingletonTerm (seqHeadTerm (seqFilterTerm (.neg (eolIsSourceForm Iw)) ssRen)))

/-- Soundness (`glEoL_sink_extract_all`): any `Sink` solution `z` on `glEoL ssTerm I` extracts an
encoded list `xs` via `glSinkWitExtract` witnessing either a faulty source `[s]` (`s ∈ ss`) or
`|ss|` strictly ascending sinks of `I`. -/
theorem glEoL_sink_extract_all {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    (hpw : ss.Pairwise (· < ·)) (hne : ss ≠ []) (hbd : ∀ s ∈ ss, s ≤ evalTermPure ρ I.bound)
    (z : Nat) (hz : (PV1SinkInstance.mk (glEoL ssTerm I).bound (glEoL ssTerm I).predRaw
      (glEoL ssTerm I).succRaw).IsSolution ρ z) :
    ∃ xs : List Nat, evalTermPure (consEnv z ρ) (glSinkWitExtract ssTerm I) = encSeq xs ∧
      ((∃ s ∈ ss, xs = [s] ∧ (¬ I.HasOut ρ s ∨ I.HasIn ρ s)) ∨
        (xs.length = ss.length ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I ρ x)) := by
  let In := eolNormalize I; let G := glEoL ssTerm I; have hmc := eolNormalize_mutuallyConsistent I ρ
  let ss1 := encSeq [encSeq ss]
  have hstack_le : ∀ v : HG18Vertex, v.Valid In ρ ss.length →
      encSeq ((hg18ToStack v).map encSeq) ≤ evalTermPure ρ G.bound := fun v hv => by
    obtain ⟨_, hpw_s, hbot, hpath, hsum⟩ := hg18ToStack_props hv
    refine encSeq_stack_le_glBound ρ ssTerm In.bound ss hss _ (fun q hq =>
      ⟨Nat.pos_of_ne_zero fun h => (hpw_s q hq).2 (List.length_eq_zero_iff.mp h), fun x hx => by
        rcases hr : (hg18ToStack v).reverse with _ | ⟨hd, tl⟩
        · have hqr := List.mem_reverse.mpr hq; rw [hr] at hqr; cases hqr
        · rcases List.mem_cons.mp (by rw [← hr]; exact List.mem_reverse.mpr hq) with rfl | htl
          exact (hbot x (by simpa [hr])).1; exact (hpath q (by rw [hr]; exact htl) x hx).1⟩) hsum
  let phi : Nat → Nat := fun a => if a = 0 then ss1 else if a = ss1 then 0 else a
  have hphi_inv : ∀ a, phi (phi a) = a := fun a => by dsimp only [phi]; split_ifs <;> simp_all
  have hphi_inj : ∀ a b, phi a = phi b → a = b := fun a b h => by rw [← hphi_inv a, ← hphi_inv b, h]
  let ssRen := ssTerm.rename Fin.succ; let ss1T := seqSingletonTerm ssRen
  let phiT := swapZeroTerm (.var 0) ss1T
  have hss_w : ∀ a, evalTermPure (consEnv a ρ) ssRen = encSeq ss := fun a => (evalTermPure_weaken a ρ ssTerm).trans hss
  have hphi_eval : ∀ a, evalTermPure (consEnv a ρ) phiT = phi a := fun a => by simp [phiT, ss1T, hss_w, ss1, phi]
  have hstep_pred_succ : ∀ (dirS : Bool) (a : Nat), evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
      Nat.min (phi (evalTermPure (consEnv a ρ) (glStackStepRawTerm dirS phiT ssRen (eolWeaken In))))
        (evalTermPure ρ G.bound) := fun dirS a => by
    dsimp only [G]; rw [evalTermPure_glEoL_step ssTerm I ρ dirS a]
    simp only [phi, phiT, ss1T, ssRen, In, ss1, evalTermPure_seqSingletonTerm,
      show evalTermPure (consEnv a ρ) (ssTerm.rename Fin.succ) = encSeq ss from hss_w a]
  have hall_eq : ∀ (J : PV1EndOfLineInstance ctx) (a : Nat),
      (∀ s, evalSharp (consEnv s ρ) (eolIsSourceForm J) = evalSharp (consEnv s ρ) (eolIsSourceForm I)) →
      evalSharp (consEnv a ρ) (seqAllForm (eolIsSourceForm (eolWeaken J)) ssRen) =
        ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I)) := fun J a hJI => by
    apply Bool.eq_iff_iff.mpr; rw [evalSharp_seqAllForm_iff _ _ _ ss (hss_w a), List.all_eq_true]
    exact ⟨fun h s hs => by have h' := h s hs; rwa [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI] at h',
      fun h s hs => by rw [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI]; exact h s hs⟩
  cases hsrc_ok : ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I))
  · let bad := ss.filter (fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I)))
    have hbad_ne : bad ≠ [] := fun he => by
      rw [List.all_eq_true.mpr fun s hs => Bool.eq_true_of_not_eq_false fun hc =>
        absurd (List.mem_filter.mpr ⟨hs, by simp [hc]⟩) (he ▸ List.not_mem_nil)] at hsrc_ok; cases hsrc_ok
    have hwit : evalTermPure (consEnv z ρ) (glSinkWitExtract ssTerm I) = encSeq [bad.head!] := by
      dsimp only [glSinkWitExtract]; rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_seqSingletonTerm, evalTermPure_seqHeadTerm]
      rw [evalTermPure_seqFilterTerm _ _ _ ss (hss_w z), list_filter_congr_mem
        (Q := fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I))) fun s _ => by
          dsimp only [evalSharp]; rw [(eolWeaken_sem_iff I ρ z s).2.2.1]]
      change encSeq [fstNat (encSeq bad)] = encSeq [bad.head!]
      cases hL : bad with | nil => exact absurd hL hbad_ne | cons _ _ => simp [encSeq]
    obtain ⟨hms, hns⟩ := List.mem_filter.mp (List.head!_mem_self hbad_ne)
    simp only [Bool.not_eq_true'] at hns
    refine ⟨[bad.head!], hwit, Or.inl ⟨bad.head!, hms, rfl, ?_⟩⟩
    have decI : Decidable (I.HasIn ρ bad.head!) := by dsimp only [PV1EndOfLineInstance.HasIn]; exact inferInstance
    exact decI.byCases Or.inr fun hni => Or.inl fun hO =>
      by rw [(evalSharp_eolClass_iff I ρ _).1.mpr ⟨hbd _ hms, hni, hO⟩] at hns; cases hns
  · have hsrc_all : ∀ s ∈ ss, eolIsSource In ρ s := fun s hs => (evalSharp_eolClass_iff In ρ s).1.mp
      ((evalSharp_eolNormalize_forms I ρ s).1.trans (List.all_eq_true.mp hsrc_ok s hs))
    have hv0_val : (HG18Vertex.subset ss).Valid In ρ ss.length := ⟨rfl, Nat.pos_of_ne_zero fun h =>
      hne (List.length_eq_zero_iff.mp h), hpw, fun s hs => ⟨(hsrc_all s hs).1, Or.inr (hsrc_all s hs).2.2⟩⟩
    have hss1_le : ss1 ≤ evalTermPure ρ G.bound := by simpa [ss1, hg18ToStack] using hstack_le (.subset ss) hv0_val
    have hstep_valid : ∀ (dirS : Bool) (a : Nat) (v : HG18Vertex), phi a = encSeq ((hg18ToStack v).map encSeq) →
        v.Valid In ρ ss.length → evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
          phi (encSeq ((hg18ToStack (glStepRec false dirS In ρ v)).map encSeq)) := fun dirS a v hpa hv => by
      have hstep := (evalTermPure_glStackStepRawTerm dirS phiT ssRen (eolWeaken In) (consEnv a ρ) ss (hss_w a)).2
        v (hall_eq In a (fun s => (evalSharp_eolNormalize_forms I ρ s).1) ▸ hsrc_ok) (by rw [hphi_eval, hpa])
        ((hg18Vertex_valid_weaken (I := In) (ρ := ρ) a).mpr hv)
      rw [glStackStep_weaken, ← glStackStep_equiv_hg18 hmc dirS hv] at hstep; rw [hstep_pred_succ dirS a, hstep]
      exact Nat.min_eq_left (by have ha := hstack_le _ (glStepRec_valid_pres hmc dirS hv)
                                dsimp only [phi]; split_ifs <;> [exact hss1_le; exact Nat.zero_le _; exact ha])
    have hss1_ne0 : ss1 ≠ 0 := by simp only [ss1, encSeq]; have := four_le_seqConsNat (encSeq ss) 0; omega
    have h0_end := (glStepRec_subset_endpoint_iff hmc hv0_val).1.mpr
      fun s hs => (evalSharp_eolClass_iff In ρ s).1.mpr (hsrc_all s hs)
    have h0_out : G.HasOut ρ 0 := by
      let v1 := glStepRec false true In ρ (.subset ss)
      have hs0 := hstep_valid true 0 (.subset ss) (by simp [phi, ss1, hg18ToStack]) hv0_val
      have hp1 := hstep_valid false (phi (encSeq ((hg18ToStack v1).map encSeq))) v1 (hphi_inv _)
        (glStepRec_valid_pres hmc true hv0_val)
      have hmc1 : glStepRec false false In ρ v1 = .subset ss := by
        simpa using glStepRec_mutuallyConsistent hmc true hv0_val h0_end.2
      simp only [↓reduceIte] at hs0; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
      refine ⟨fun heq => h0_end.2 (hg18ToStack_enc_inj (by
        have he1 : encSeq ((hg18ToStack v1).map encSeq) = ss1 := hphi_inj _ _ (by rw [← hs0, heq]; simp [phi, hss1_ne0])
        simpa [ss1, hg18ToStack] using he1)), by rw [hs0, hp1, hmc1]; simp [hg18ToStack, ss1, phi, hss1_ne0]⟩
    have hz_ne0 : z ≠ 0 := by
      rintro rfl; rcases hz.2 with ⟨_, hno | hi⟩ | ⟨hn, _⟩; exact hno h0_out; swap; exact hn rfl
      change G.HasIn ρ 0 at hi
      exact hi.1 (by have hp0 := hstep_valid false 0 (.subset ss) (by simp [phi, ss1, hg18ToStack]) hv0_val
                     simp only [Bool.false_eq_true, ↓reduceIte] at hp0; rw [hp0, h0_end.1]
                     simp [hg18ToStack, ss1, phi, hss1_ne0])
    have hz_io : G.HasIn ρ z ∧ ¬ G.HasOut ρ z := hz.2.elim (fun h => absurd h.1 hz_ne0) (·.2)
    have hst_val : evalSharp (consEnv z ρ) (seqStackValidForm phiT ssRen (eolWeaken In)) = true := by
      cases hs : evalSharp (consEnv z ρ) (seqStackValidForm phiT ssRen (eolWeaken In)); swap; rfl
      exfalso; have hf : ∀ d : Bool, evalTermPure (consEnv z ρ) (if d then G.succ else G.pred) = z := fun d => by
        have h1 := (evalTermPure_glStackStepRawTerm d phiT ssRen (eolWeaken In) (consEnv z ρ) ss (hss_w z)).1
          (by simp [evalSharp, hs]); have hps := hstep_pred_succ d z
        rw [h1, hphi_eval, hphi_inv] at hps; exact hps.trans (Nat.min_eq_left hz.1)
      exact hz_io.1.1 (hf false)
    obtain ⟨v, hv_enc, hvw⟩ := (evalSharp_seqStackValidForm_iff (consEnv z ρ) phiT ssRen
      (eolWeaken In) ss (hss_w z)).mp hst_val
    have hv : v.Valid In ρ ss.length := (hg18Vertex_valid_weaken z).mp hvw; rw [hphi_eval] at hv_enc
    have hdir_iff : ∀ dirS : Bool, glStepRec false dirS In ρ v ≠ v ↔ (if dirS then G.HasOut ρ z else G.HasIn ρ z) :=
      fun dirS => ⟨fun hne => by
        let v' := glStepRec false dirS In ρ v; have ha' := hstep_valid dirS z v hv_enc hv
        have hne_z : evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred) ≠ z := fun heq =>
          hne (hg18ToStack_enc_inj (hphi_inj _ _ (by rw [← ha', heq, ← hv_enc, hphi_inv])))
        have hback := hstep_valid (!dirS) (evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred)) v'
          (by rw [ha', hphi_inv]) (glStepRec_valid_pres hmc dirS hv)
        rw [glStepRec_mutuallyConsistent hmc dirS hv hne, ← hv_enc, hphi_inv] at hback
        cases dirS <;> exact ⟨hne_z, hback⟩,
      fun hIO heq => by
        have hstep := hstep_valid dirS z v hv_enc hv; rw [heq, ← hv_enc, hphi_inv] at hstep
        cases dirS <;> exact hIO.1 hstep⟩
    have hgl_end : glStepRec false false In ρ v ≠ v ∧ glStepRec false true In ρ v = v :=
      ⟨(hdir_iff false).mpr hz_io.1,
       if h : glStepRec false true In ρ v = v then h else absurd ((hdir_iff true).mp h) hz_io.2⟩
    obtain ⟨xs, rfl⟩ : ∃ xs, v = .subset xs :=
      glStepRec_endpoint_exists_subset In ρ true hgl_end.2 (by simpa using hgl_end.1)
    have hwit : evalTermPure (consEnv z ρ) (glSinkWitExtract ssTerm I) = encSeq xs := by
      dsimp only [glSinkWitExtract]; rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
      simp only [↓reduceIte, evalTermPure_seqHeadTerm]
      rw [(hphi_eval z).trans (by simpa [hg18ToStack] using hv_enc)]; simp [encSeq]
    refine ⟨xs, hwit, Or.inr ⟨hv.1, hv.2.2.1, fun x hx => ?_⟩⟩
    have hsn := (evalSharp_eolClass_iff In ρ x).2.1.mp
      ((glStepRec_subset_endpoint_iff hmc hv).2.mp ⟨hgl_end.2, hgl_end.1⟩ x hx)
    exact ⟨hsn.1, (eolNormalize_hasIn_iff I ρ x).mp hsn.2.1,
      fun h => hsn.2.2 ((eolNormalize_hasOut_iff I ρ x).mpr h)⟩

/-- **Hollender–Goldberg Theorem 2 (`k-Sink ≤_m Sink`, `kSink_reduces_to_sink`):**
Reduces `PV1KSinkInstance k ctx` (`1 ≤ k`) in `PV₁` to `Sink` via `glEoL` on `k` known sources. -/
def kSink_reduces_to_sink {k ctx : Nat} (I : PV1KSinkInstance k ctx) :
    ManyOneReduces I.toSearchProblem
      (let G := glEoL (encSeqConstTerm (List.range k)) I.toGraph
       PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (glSinkWitExtract (encSeqConstTerm (List.range k)) I.toGraph).toFunc
  sound ρ z hz := by
    let G := glEoL (encSeqConstTerm (List.range k)) I.toGraph
    let S : PV1SinkInstance ctx := ⟨G.bound, G.predRaw, G.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hz
    change S.toSearchProblem.IsSolution ρ z at hz
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KSinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    have hne : List.range k ≠ [] := fun h => by
      have := congrArg List.length h; simp [List.length_range] at this; have := I.hk; omega
    obtain ⟨xs, hxs, hcase⟩ := glEoL_sink_extract_all (encSeqConstTerm (List.range k)) I.toGraph ρ
      (List.range k) (evalTermPure_encSeqConstTerm ρ _) (range_pairwise_lt k) hne
      (fun s hs => I.lt_k_le_bound ρ (List.mem_range.mp hs)) z hz
    rw [hxs]
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpw, hts⟩
    · have hsk := List.mem_range.mp hs
      exact ⟨I.wit_le_witBound ρ [s] I.hk (fun x hx => (List.mem_singleton.mp hx) ▸ I.lt_k_le_bound ρ hsk),
        ⟨[s], rfl, Or.inl ⟨s, rfl, hsk, hbad⟩⟩⟩
    · rw [List.length_range] at hlen
      exact ⟨I.wit_le_witBound ρ xs (by omega) (fun t ht => (hts t ht).1),
        ⟨xs, rfl, Or.inr ⟨hlen, hpw, hts⟩⟩⟩

/-- **Hollender–Goldberg Theorem 2 (`Sink ≤_m k-Sink`, `sink_reduces_to_kSink`):**
Embeds `Sink` into `k-Sink` (`1 ≤ k`) via `k` disjoint bit-tagged copies (`eolToKSource`). -/
def sink_reduces_to_kSink {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1SinkInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let K := eolToKSource k hk I.toGraph
       PV1KSinkInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (iterHalfTerm (bitLen k) (seqHeadTerm (.var 0))).toFunc
  sound ρ w hw := by
    let K := eolToKSource k hk I.toGraph
    let KS : PV1KSinkInstance k ctx := ⟨hk, K.rawBound, K.predRaw, K.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hw
    change KS.toSearchProblem.IsSolution ρ w at hw
    rw [PV1KSinkInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_iterHalfTerm,
      evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero]
    obtain ⟨hB, hsem⟩ := eolToKSource_sem k hk I.toGraph ρ
    rcases hw with ⟨_, xs, rfl, hcase⟩
    have hP : 0 < 2 ^ bitLen k := Nat.pow_pos (by omega); have hk_lt := lt_two_pow_bitLen k
    rcases hcase with ⟨s, rfl, hsk, hbad⟩ | ⟨hlen, _, hts⟩
    · simp only [encSeq, fstNat_seqConsNat]
      have hs0 : s / 2 ^ bitLen k = 0 := Nat.div_eq_of_lt (Nat.lt_trans hsk hk_lt)
      have hio := (hsem s (K.lt_k_le_bound ρ hsk)).1 (by rw [Nat.mod_eq_of_lt (Nat.lt_trans hsk hk_lt)]; exact hsk)
      have hbad' : ¬ K.toGraph.HasOut ρ s ∨ K.toGraph.HasIn ρ s := hbad
      refine ⟨hs0 ▸ Nat.zero_le _, Or.inl ⟨hs0, hbad'.elim
        (fun hno => Or.inl fun h => hno (hio.1.mpr (hs0 ▸ h)))
        (fun hi => Or.inr (hs0 ▸ hio.2.mp hi))⟩⟩
    · cases xs with
      | nil => have := hk; simp at hlen; omega
      | cons z rest =>
          simp only [encSeq, fstNat_seqConsNat]
          have hz := hts z List.mem_cons_self
          have hzB : z ≤ evalTermPure ρ K.bound := hz.1
          have hz_lt : z % 2 ^ bitLen k < k := if h : z % 2 ^ bitLen k < k then h else by
            exact absurd hz.2.1 ((hsem z hzB).2 (Nat.le_of_not_lt h)).2
          have hvB := div_le_of_mul_add_lt hP
            (le_trans (hB ▸ hzB) (Nat.add_le_add_left (by omega : k - 1 ≤ 2 ^ bitLen k - 1) _))
          have hio := (hsem z hzB).1 hz_lt
          refine ⟨hvB, ?_⟩
          by_cases hv0 : z / 2 ^ bitLen k = 0
          · exact Or.inl ⟨hv0, Or.inr (hv0 ▸ hio.2.mp hz.2.1)⟩
          · exact Or.inr ⟨hv0, hio.2.mp hz.2.1, fun h => hz.2.2 (hio.1.mpr h)⟩

/-- Syntactic `PV₁`-encoded Multiple-Source `k`-Sink (`MS-Sink`, `HG18` Remark 2):
given an explicit list `ss` of `m = ss.length ≥ 1` known sources (`sourcesSeq`), output `[s]` for a
faulty source `s ∈ ss` or `m` strictly ascending sinks `x₁ < ... < x_m`. -/
structure PV1MultiSourceSinkInstance (ctx : Nat) where
  -- Polynomial vertex upper bound `B(ρ)`.
  bound : PV1Term false ctx
  -- Guaranteed first source term (clamped via `min` to `≤ bound`).
  defaultSourceRaw : PV1Term false ctx
  -- Additional polynomial-size encoded source sequence `encSeq [...]`.
  extraSourcesSeq : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- Convert a `PV1MultiSourceSinkInstance` to its underlying `PV1MultiSourceEoLInstance`. -/
def PV1MultiSourceSinkInstance.toMSEoL {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1MultiSourceEoLInstance ctx :=
  ⟨I.bound, I.defaultSourceRaw, I.extraSourcesSeq, I.predRaw, I.succRaw⟩

/-- Underlying `PV1EndOfLineInstance` graph of `MS-Sink`. -/
def PV1MultiSourceSinkInstance.toGraph {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩

/-- Canonical sorted non-empty known source sequence `sourcesSeq` of `MS-Sink`. -/
def PV1MultiSourceSinkInstance.sourcesSeq {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1Term false ctx :=
  I.toMSEoL.sourcesSeq

/-- Witness upper bound `glBoundTerm I.sourcesSeq I.bound` for `MS-Sink`. -/
def PV1MultiSourceSinkInstance.witBound {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1Term false ctx :=
  glBoundTerm I.sourcesSeq I.bound

/-- Semantic `MS-Sink` solution predicate (`HG18` Remark 2). -/
def PV1MultiSourceSinkInstance.IsSolution {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  ∃ ss xs : List Nat, evalTermPure ρ I.sourcesSeq = encSeq ss ∧ w = encSeq xs ∧
    ((∃ s ∈ ss, xs = [s] ∧ (¬ I.toGraph.HasOut ρ s ∨ I.toGraph.HasIn ρ s)) ∨
      (xs.length = ss.length ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I.toGraph ρ x))

/-- Every valid witness list of `MS-Sink` is bounded by `I.witBound(ρ)`. -/
theorem PV1MultiSourceSinkInstance.wit_le_witBound {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx)
    (ρ : Fin ctx → Nat) (ss xs : List Nat) (hss : evalTermPure ρ I.sourcesSeq = encSeq ss)
    (hne : ss ≠ []) (hlen : xs.length ≤ ss.length) (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ I.bound) :
    encSeq xs ≤ evalTermPure ρ I.witBound := by
  dsimp only [PV1MultiSourceSinkInstance.witBound]
  rw [evalTermPure_glBoundTerm, hss]
  apply encSeq_le_onesWord_of_bitLen_le
  have h1 := bitLen_encSeq_le_of_all_le (evalTermPure ρ I.bound) xs hbd
  have h2 := three_mul_length_le_bitLen_encSeq ss
  have hpos : 1 ≤ ss.length := Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
  set b := bitLen (evalTermPure ρ I.bound)
  have h3 : xs.length * (2 * b + 3) ≤ ss.length * (3 * (b + 1) + 1) := by
    calc xs.length * (2 * b + 3) ≤ ss.length * (2 * b + 3) := Nat.mul_le_mul_right _ hlen
      _ ≤ ss.length * (3 * (b + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : ss.length * (3 * (b + 1) + 1) ≤ (3 * ss.length) * (3 * (b + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans h1 (le_trans h3 (le_trans h4 (Nat.mul_le_mul_right _ h2)))

/-- Sharply bounded solution formula for `MS-Sink` (`HG18` Remark 2). -/
def PV1MultiSourceSinkInstance.isSolutionForm {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let s := seqHeadTerm (.var 0)
  let ss1 := I.sourcesSeq.rename Fin.succ
  let badSrc : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) oneTerm)
      (.conj (seqMemForm s ss1)
        (.disj (.neg (I.toGraph.hasOutForm.subst (substZeroInPlace s)))
          (I.toGraph.hasInForm.subst (substZeroInPlace s))))
  let goodSinks : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (seqLenTerm ss1))
      (.conj (seqIsStrictSortedForm (.var 0)) (seqAllForm (eolIsSinkForm (eolWeaken I.toGraph)) (.var 0)))
  .conj (isEncSeqForm (.var 0)) (.disj badSrc goodSinks)

/-- Evaluation of `PV1MultiSourceSinkInstance.isSolutionForm` matches `IsSolution`. -/
theorem PV1MultiSourceSinkInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔ I.IsSolution ρ w := by
  obtain ⟨ss, hss, _, _, _, _⟩ := I.toMSEoL.sourcesSeq_spec ρ
  have hssW : evalTermPure (consEnv w ρ) (I.sourcesSeq.rename Fin.succ) = encSeq ss := by
    rw [evalTermPure_weaken]; exact hss
  constructor
  · intro h
    dsimp only [PV1MultiSourceSinkInstance.isSolutionForm] at h
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨hEnc, hDisj⟩
    obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff (consEnv w ρ) (.var 0)).mp hEnc
    have hxs' : w = encSeq xs := hxs
    refine ⟨ss, xs, hss, hxs', ?_⟩
    rcases hDisj with ⟨hLen1, hMem, hBad⟩ | ⟨hLenK, hSort, hAll⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq] at hLen1 hBad
      simp only [evalTermPure_oneTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
        evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff] at hLen1 hBad
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLen1
      have hMem' := (evalSharp_seqMemForm_iff (consEnv w ρ) _ _ ss hssW).mp hMem
      simp only [evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero, hxs'] at hMem'
      cases xs with
      | nil => simp at hLen1
      | cons s rest =>
          cases rest with
          | cons _ _ => simp at hLen1
          | nil =>
              rw [hxs'] at hBad
              simp only [encSeq, fstNat_seqConsNat] at hMem' hBad
              exact ⟨s, hMem', rfl, hBad⟩
    · right
      simp only [evalSharp, decide_eq_true_eq] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs,
        evalTermPure_seqLenTerm _ (I.sourcesSeq.rename Fin.succ) ss hssW] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      exact ⟨hLenK, hpw, fun x hx => by
        have hx' := hall x hx
        rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.2.1] at hx'
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mp hx'⟩
  · rintro ⟨ss', xs, hss', rfl, hcase⟩
    have heqSS : ss' = ss := encSeq_injective (hss'.symm.trans hss)
    rw [heqSS] at hss' hcase
    dsimp only [PV1MultiSourceSinkInstance.isSolutionForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(evalSharp_isEncSeqForm_iff _ (.var 0)).mpr ⟨xs, rfl⟩, ?_⟩
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpw, hall⟩
    · left
      have hmem := (evalSharp_seqMemForm_iff (consEnv (encSeq [s]) ρ)
        (seqHeadTerm (.var 0)) (I.sourcesSeq.rename Fin.succ) ss
        (by rw [evalTermPure_weaken]; exact hss)).mpr (by simpa [encSeq] using hs)
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq]
      simp only [evalTermPure_oneTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
        evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff,
        encSeq, fstNat_seqConsNat]
      rw [evalTermPure_seqLenTerm _ (.var 0) [s] rfl]
      exact ⟨rfl, hmem, hbad⟩
    · right
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl,
          evalTermPure_seqLenTerm _ (I.sourcesSeq.rename Fin.succ) ss
            (by rw [evalTermPure_weaken]; exact hss), hlen]
      · rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.2.1]
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mpr (hall x hx)

/-- **Choice-Free `MS-Sink` Totality (`multiSourceSink_total`, `[propext, Quot.sound]`):**
Every `PV1MultiSourceSinkInstance` admits a bounded valid solution `w ≤ I.witBound(ρ)`. -/
theorem multiSourceSink_total {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w ≤ evalTermPure ρ I.witBound, I.IsSolution ρ w := by
  obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.toMSEoL.sourcesSeq_spec ρ
  have hpos : 1 ≤ ss.length := Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
  let bad := ss.filter (fun s => !evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph))
  cases hbad : bad with
  | cons s _ =>
      have hmb : s ∈ bad := by rw [hbad]; exact List.mem_cons_self
      have hm := List.mem_filter.mp hmb
      have hns : ¬ eolIsSource I.toGraph ρ s := fun hs => by
        have ht := (evalSharp_eolClass_iff I.toGraph ρ s).1.mpr hs
        have hbf : (!evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)) = true := hm.2
        rw [ht] at hbf; cases hbf
      refine ⟨encSeq [s], I.wit_le_witBound ρ ss [s] hss hne hpos
        (fun x hx => (List.mem_singleton.mp hx) ▸ hbd s hm.1),
        ⟨ss, [s], hss, rfl, Or.inl ⟨s, hm.1, rfl, ?_⟩⟩⟩
      by_cases hI : I.toGraph.HasIn ρ s
      · exact Or.inr hI
      · exact Or.inl fun hO => hns ⟨hbd s hm.1, hI, hO⟩
  | nil =>
      have hsrc : ∀ s ∈ ss, eolIsSource I.toGraph ρ s := fun s hs => by
        cases hst : evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)
        · have hm : s ∈ bad := List.mem_filter.mpr ⟨hs, by simp [hst]⟩
          rw [hbad] at hm; cases hm
        · exact (evalSharp_eolClass_iff I.toGraph ρ s).1.mp hst
      obtain ⟨ts, hlen, hpwT, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ ss
        (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw) hsrc
      exact ⟨encSeq ts, I.wit_le_witBound ρ ss ts hss hne (by omega) (fun t ht => (hts t ht).1),
        ⟨ss, ts, hss, rfl, Or.inr ⟨hlen, hpwT, hts⟩⟩⟩

/-- Package any `PV1MultiSourceSinkInstance` as a uniform `PV1SearchProblem`. -/
def PV1MultiSourceSinkInstance.toSearchProblem {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.witBound I.isSolutionForm
    (fun r => let ⟨w, hwB, hw⟩ := multiSourceSink_total I r; ⟨w, hwB, (I.eval_isSolutionForm_iff r w).mpr hw⟩)

/-- `I.toSearchProblem.IsSolution ρ w` equals `w ≤ I.witBound(ρ) ∧ I.IsSolution ρ w`. -/
theorem PV1MultiSourceSinkInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1MultiSourceSinkInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ (w ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ w) :=
  searchProblem_isSolution_of_sharp I.witBound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ w

/-- **Hollender–Goldberg Remark 2 (`MS-Sink ≤_m Sink`, `multiSourceSink_reduces_to_sink`):**
Reduces arbitrary polynomial-length-source `MS-Sink` to single-sink `Sink`. -/
def multiSourceSink_reduces_to_sink {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let G := glEoL I.sourcesSeq I.toGraph
       PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (glSinkWitExtract I.sourcesSeq I.toGraph).toFunc
  sound ρ z hz := by
    let G := glEoL I.sourcesSeq I.toGraph
    let S : PV1SinkInstance ctx := ⟨G.bound, G.predRaw, G.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hz
    change S.toSearchProblem.IsSolution ρ z at hz
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1MultiSourceSinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.toMSEoL.sourcesSeq_spec ρ
    obtain ⟨xs, hxs, hcase⟩ := glEoL_sink_extract_all I.sourcesSeq I.toGraph ρ ss hss hpw hne hbd z hz
    rw [hxs]
    have hpos : 1 ≤ ss.length := Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpwT, hts⟩
    · exact ⟨I.wit_le_witBound ρ ss [s] hss hne hpos (fun x hx => (List.mem_singleton.mp hx) ▸ hbd s hs),
        ⟨ss, [s], hss, rfl, Or.inl ⟨s, hs, rfl, hbad⟩⟩⟩
    · exact ⟨I.wit_le_witBound ρ ss xs hss hne (by omega) (fun t ht => (hts t ht).1),
        ⟨ss, xs, hss, rfl, Or.inr ⟨hlen, hpwT, hts⟩⟩⟩

/-- **Hollender–Goldberg Remark 2 (`Sink ≤_m MS-Sink`, `sink_reduces_to_multiSourceSink`):**
Embeds `Sink` directly into `[0]`-source `MS-Sink`. -/
def sink_reduces_to_multiSourceSink {ctx : Nat} (I : PV1SinkInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1MultiSourceSinkInstance.mk I.bound zeroTerm zeroTerm I.predRaw I.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (seqHeadTerm (.var 0)).toFunc
  sound ρ w hw := by
    let M : PV1MultiSourceSinkInstance ctx := ⟨I.bound, zeroTerm, zeroTerm, I.predRaw, I.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hw
    change M.toSearchProblem.IsSolution ρ w at hw
    rw [PV1MultiSourceSinkInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_seqHeadTerm,
      evalTermPure_var, consEnv_zero]
    rcases hw with ⟨_, ss, xs, hss, rfl, hcase⟩
    have hcons : evalTermPure ρ (seqConsTerm (minTerm zeroTerm I.bound)
        (seqFilterTerm (.le (.var 0) (I.bound.rename Fin.succ)) zeroTerm)) = encSeq [0] := by
      rw [evalTermPure_seqConsTerm, evalTermPure_minTerm, evalTermPure_zeroTerm,
        show Nat.min 0 (evalTermPure ρ I.bound) = 0 from by unfold Nat.min; simp,
        evalTermPure_seqFilterTerm ρ _ zeroTerm [] rfl]; rfl
    have hss0 : evalTermPure ρ M.sourcesSeq = encSeq [0] := by
      dsimp only [PV1MultiSourceSinkInstance.sourcesSeq, PV1MultiSourceEoLInstance.sourcesSeq,
        PV1MultiSourceEoLInstance.defaultSource, PV1MultiSourceSinkInstance.toMSEoL]
      rw [evalTermPure_condSharp, (evalSharp_isEncSeqForm_iff ρ zeroTerm).mpr ⟨[], rfl⟩]; simp only [↓reduceIte]
      exact evalTermPure_seqSortTerm ρ _ _ hcons
    have heq : ss = [0] := encSeq_injective (hss.symm.trans hss0)
    subst heq
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, _, hts⟩
    · have hs0 : s = 0 := List.mem_singleton.mp hs
      subst hs0
      simp only [encSeq, fstNat_seqConsNat]
      exact ⟨Nat.zero_le _, Or.inl ⟨rfl, hbad⟩⟩
    · cases xs with
      | nil => simp at hlen
      | cons z _ =>
          have hz := hts z List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          by_cases hz0 : z = 0
          · exact ⟨hz.1, Or.inl ⟨hz0, Or.inr (hz0 ▸ hz.2.1)⟩⟩
          · exact ⟨hz.1, Or.inr ⟨hz0, hz.2.1, hz.2.2⟩⟩

/-- **Non-Total Counterexample Guard (`k = m`, `HG18 §3.3`):**
For any `k ≥ 1`, `kEqMNonTotalGraph k` has `k` sources `[0, k)` paired 1-to-1 with `k` sinks
`[k, 2 * k)` (`i → i + k`), leaving ZERO valid `(k, k)-Source-Sink` solutions on `[0, 2 * k - 1]`. -/
def kEqMNonTotalGraph (k : Nat) : PV1EndOfLineInstance 0 where
  bound := constTerm (2 * k - 1)
  predRaw := condSharp (.conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (2 * k)) (.var 0))))
    (natSubConstTerm k (.var 0)) (.var 0)
  succRaw := condSharp (.neg (.le (constTerm k) (.var 0))) (natAddConstTerm k (.var 0)) (.var 0)

/-- Proof that `kEqMNonTotalGraph k` (`1 ≤ k`) violates the `(k, k)-Source-Sink` solution
condition at EVERY vertex `u : Nat` (establishing why `k ≠ m` is essential for `TFNP` totality). -/
theorem k_eq_m_source_sink_nontotal (k : Nat) (hk : 1 ≤ k) :
    ∀ u : Nat, ¬ (u ≤ evalTermPure Fin.elim0 (kEqMNonTotalGraph k).bound ∧
      ((u < k ∧ (¬ (kEqMNonTotalGraph k).HasOut Fin.elim0 u ∨ (kEqMNonTotalGraph k).HasIn Fin.elim0 u)) ∨
        (k ≤ u ∧ u < 2 * k ∧
          (¬ (kEqMNonTotalGraph k).HasIn Fin.elim0 u ∨ (kEqMNonTotalGraph k).HasOut Fin.elim0 u)) ∨
        (2 * k ≤ u ∧
          (((kEqMNonTotalGraph k).HasIn Fin.elim0 u ∧ ¬ (kEqMNonTotalGraph k).HasOut Fin.elim0 u) ∨
            ((kEqMNonTotalGraph k).HasOut Fin.elim0 u ∧ ¬ (kEqMNonTotalGraph k).HasIn Fin.elim0 u))))) := by
  let G := kEqMNonTotalGraph k
  have hB : evalTermPure Fin.elim0 G.bound = 2 * k - 1 := by
    simp only [G, kEqMNonTotalGraph, evalTermPure, evalTerm_constTerm]
  have hS : ∀ x : Nat, evalTermPure (consEnv x Fin.elim0) G.succ =
      if x < k then x + k else Nat.min x (2 * k - 1) := fun x => by
    rw [eolGraph_succ_eval, hB]
    have hvar : evalTermPure (consEnv x Fin.elim0) (.var 0) = x := rfl
    simp only [G, kEqMNonTotalGraph, evalTermPure_condSharp, evalSharp_ltConst, hvar, decide_eq_true_eq]
    split_ifs with hxk
    · rw [evalTermPure_natAddConstTerm, hvar]; exact Nat.min_eq_left (by omega)
    · rfl
  have hP : ∀ x : Nat, evalTermPure (consEnv x Fin.elim0) G.pred =
      if k ≤ x ∧ x < 2 * k then x - k else Nat.min x (2 * k - 1) := fun x => by
    rw [eolGraph_pred_eval, hB]
    have hvar : evalTermPure (consEnv x Fin.elim0) (.var 0) = x := rfl
    simp only [G, kEqMNonTotalGraph, evalTermPure_condSharp, evalSharp_inRange, hvar, decide_eq_true_eq]
    split_ifs with hxk
    · rw [evalTermPure_natSubConstTerm, hvar]; exact Nat.min_eq_left (by omega)
    · rfl
  intro u ⟨huB, hcase⟩
  rw [hB] at huB
  rcases hcase with ⟨huk, hbad⟩ | ⟨hku, hu2k, hbad⟩ | ⟨hge, _⟩
  · have hO : G.HasOut Fin.elim0 u := by
      rw [eolHasOut_iff_raw, hS u]
      simp only [huk, ↓reduceIte]
      rw [hP (u + k)]
      simp only [show k ≤ u + k ∧ u + k < 2 * k by omega, and_self, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    have hI : ¬ G.HasIn Fin.elim0 u := by
      rw [eolHasIn_iff_raw, hP u]
      simp only [show ¬(k ≤ u ∧ u < 2 * k) by omega, ↓reduceIte]
      exact fun ⟨hne, _⟩ => hne (Nat.min_eq_left huB)
    exact hbad.elim (fun hno => hno hO) hI
  · have hI : G.HasIn Fin.elim0 u := by
      rw [eolHasIn_iff_raw, hP u]
      simp only [show k ≤ u ∧ u < 2 * k by omega, and_self, ↓reduceIte]
      rw [hS (u - k)]
      simp only [show u - k < k by omega, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    have hO : ¬ G.HasOut Fin.elim0 u := by
      rw [eolHasOut_iff_raw, hS u]
      simp only [show ¬(u < k) by omega, ↓reduceIte]
      exact fun ⟨hne, _⟩ => hne (Nat.min_eq_left huB)
    exact hbad.elim (fun hni => hni hI) hO
  · omega

/-! ## Section 3: `§3.4` Higher-Degree Graphs (`Imbalance ≡_m EoL`, `Excess ≡_m Sink`) -/

/-- Pure `PV₁` neighbor-list normalizer over `[0, B]`: validates `encSeq`, filters `v ≤ B ∧ v ≠ self`,
strictly sorts and deduplicates (`sortDedupNat`), and truncates to `D = bitLen(degCap) + 1`. -/
def rawAdjTerm {ctx : Nat} (B degCap : PV1Term false ctx) (raw : PV1Term false (ctx + 1)) :
    PV1Term false (ctx + 1) :=
  let safeRaw := condSharp (isEncSeqForm raw) raw zeroTerm
  let validEl : PV1SharpFormula (ctx + 2) :=
    .conj (.le (.var 0) (B.rename (fun i => i.succ.succ))) (.neg (.eq (.var 0) (.var 1)))
  seqTakeTerm (seqSortTerm (seqFilterTerm validEl safeRaw))
    (bitLenTerm (s1Term (degCap.rename Fin.succ)))

/-- Decoded normalized raw neighbor list of `rawAdjTerm B degCap raw` at vertex `u`. -/
def rawAdjList {ctx : Nat} (B degCap : PV1Term false ctx) (raw : PV1Term false (ctx + 1))
    (ρ : Fin ctx → Nat) (u : Nat) : List Nat :=
  let xs := if evalSharp (consEnv u ρ) (isEncSeqForm raw) then decSeq (evalTermPure (consEnv u ρ) raw) else []
  let filt := xs.filter (fun v => decide (v ≤ evalTermPure ρ B) && !decide (v = u))
  (sortDedupNat filt).take (bitLen (evalTermPure ρ degCap) + 1)

/-- Exact specification of `rawAdjTerm`: evaluates to `encSeq (rawAdjList ...)`, is strictly sorted,
has length `≤ bitLen(degCap) + 1`, and contains only vertices `v ≤ B ∧ v ≠ u`. -/
theorem rawAdjTerm_spec {ctx : Nat} (B degCap : PV1Term false ctx) (raw : PV1Term false (ctx + 1))
    (ρ : Fin ctx → Nat) (u : Nat) :
    let L := rawAdjList B degCap raw ρ u
    evalTermPure (consEnv u ρ) (rawAdjTerm B degCap raw) = encSeq L ∧
      L.Pairwise (· < ·) ∧ L.length ≤ bitLen (evalTermPure ρ degCap) + 1 ∧
      ∀ v ∈ L, v ≤ evalTermPure ρ B ∧ v ≠ u := by
  let safeRaw := condSharp (isEncSeqForm raw) raw zeroTerm
  let validEl : PV1SharpFormula (ctx + 2) :=
    .conj (.le (.var 0) (B.rename (fun i => i.succ.succ))) (.neg (.eq (.var 0) (.var 1)))
  let xs := if evalSharp (consEnv u ρ) (isEncSeqForm raw) then decSeq (evalTermPure (consEnv u ρ) raw) else []
  have hsafe : evalTermPure (consEnv u ρ) safeRaw = encSeq xs := by
    dsimp only [safeRaw, xs]; rw [evalTermPure_condSharp]
    cases hc : evalSharp (consEnv u ρ) (isEncSeqForm raw)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_zeroTerm]; rfl
    · simp only [↓reduceIte]
      obtain ⟨ys, hys⟩ := (evalSharp_isEncSeqForm_iff (consEnv u ρ) raw).mp hc
      rw [hys, decSeq_encSeq]
  have hpred : ∀ v : Nat, evalSharp (consEnv v (consEnv u ρ)) validEl =
      (decide (v ≤ evalTermPure ρ B) && !decide (v = u)) := fun v => by
    have hB : evalTermPure (consEnv v (consEnv u ρ)) (B.rename (fun i => i.succ.succ)) =
        evalTermPure ρ B := by rw [evalTermPure_rename]; rfl
    simp only [validEl, evalSharp, evalTermPure_var, hB]; rfl
  have hfilt : evalTermPure (consEnv u ρ) (seqFilterTerm validEl safeRaw) =
      encSeq (xs.filter (fun v => decide (v ≤ evalTermPure ρ B) && !decide (v = u))) := by
    rw [evalTermPure_seqFilterTerm (consEnv u ρ) validEl safeRaw xs hsafe]
    exact congrArg encSeq (list_filter_congr_mem fun v _ => hpred v)
  have hsort : evalTermPure (consEnv u ρ) (seqSortTerm (seqFilterTerm validEl safeRaw)) =
      encSeq (sortDedupNat (xs.filter (fun v => decide (v ≤ evalTermPure ρ B) && !decide (v = u)))) :=
    evalTermPure_seqSortTerm (consEnv u ρ) _ _ hfilt
  have hlenD : evalTermPure (consEnv u ρ) (bitLenTerm (s1Term (degCap.rename Fin.succ))) =
      bitLen (evalTermPure ρ degCap) + 1 := by
    simp only [evalTermPure, evalTerm_bitLenTerm, evalTerm_s1Term, evalTerm_weaken, bitLen_s1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [rawAdjTerm, rawAdjList]
    rw [evalTermPure_seqTakeTerm (consEnv u ρ) _ _ _ hsort, hlenD]
  · exact (pairwise_sortDedupNat _).take
  · dsimp only [rawAdjList]; rw [List.length_take]; exact Nat.min_le_left _ _
  · intro v hv
    have hm := (List.mem_filter.mp (mem_sortDedupNat.mp (List.mem_of_mem_take hv))).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hm
    exact hm

/-- Syntactic `PV₁`-encoded `Imbalance` (`HG18 §3.4`, Beame et al. [4]) instance on `[0, bound(ρ)]`
with polynomially bounded degree cap `bitLen(degCap(ρ)) + 1`. -/
structure PV1ImbalanceInstance (ctx : Nat) where
  -- Vertex upper bound `B(ρ)` on `[0, B(ρ)]`.
  bound : PV1Term false ctx
  -- Polynomial degree-cap driver `degCap(ρ)` giving cap `D(ρ) = bitLen (degCap(ρ)) + 1`.
  degCap : PV1Term false ctx
  -- Candidate incoming neighbor `encSeq` list at vertex `u = .var 0`.
  predsRaw : PV1Term false (ctx + 1)
  -- Candidate outgoing neighbor `encSeq` list at vertex `u = .var 0`.
  succsRaw : PV1Term false (ctx + 1)

/-- Normalized raw outgoing list term before mutual predecessor verification. -/
def PV1ImbalanceInstance.rawSuccs {ctx : Nat} (I : PV1ImbalanceInstance ctx) : PV1Term false (ctx + 1) :=
  rawAdjTerm I.bound I.degCap I.succsRaw

/-- Normalized raw incoming list term before mutual successor verification. -/
def PV1ImbalanceInstance.rawPreds {ctx : Nat} (I : PV1ImbalanceInstance ctx) : PV1Term false (ctx + 1) :=
  rawAdjTerm I.bound I.degCap I.predsRaw

/-- Symmetrized outgoing adjacency list term `normSuccs(u)` keeping `v ∈ rawSuccs u` iff `u ∈ rawPreds v`. -/
def PV1ImbalanceInstance.normSuccs {ctx : Nat} (I : PV1ImbalanceInstance ctx) : PV1Term false (ctx + 1) :=
  seqFilterTerm (seqMemForm (.var 1) (I.rawPreds.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))))
    I.rawSuccs

/-- Symmetrized incoming adjacency list term `normPreds(v)` keeping `u ∈ rawPreds v` iff `v ∈ rawSuccs u`. -/
def PV1ImbalanceInstance.normPreds {ctx : Nat} (I : PV1ImbalanceInstance ctx) : PV1Term false (ctx + 1) :=
  seqFilterTerm (seqMemForm (.var 1) (I.rawSuccs.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))))
    I.rawPreds

/-- Decoded normalized outgoing neighbor list of `I` at vertex `u`. -/
def PV1ImbalanceInstance.normSuccsList {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : List Nat :=
  let rS := rawAdjList I.bound I.degCap I.succsRaw ρ u
  rS.filter (fun v => decide (u ∈ rawAdjList I.bound I.degCap I.predsRaw ρ v))

/-- Decoded normalized incoming neighbor list of `I` at vertex `v`. -/
def PV1ImbalanceInstance.normPredsList {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) : List Nat :=
  let rP := rawAdjList I.bound I.degCap I.predsRaw ρ v
  rP.filter (fun u => decide (v ∈ rawAdjList I.bound I.degCap I.succsRaw ρ u))

/-- Exact evaluation and mutual-consistency invariants for `normSuccs` and `normPreds`. -/
theorem PV1ImbalanceInstance.normAdj_props {ctx : Nat} (I : PV1ImbalanceInstance ctx) (ρ : Fin ctx → Nat) :
    ∀ u : Nat,
      evalTermPure (consEnv u ρ) I.normSuccs = encSeq (I.normSuccsList ρ u) ∧
      evalTermPure (consEnv u ρ) I.normPreds = encSeq (I.normPredsList ρ u) ∧
      (I.normSuccsList ρ u).Pairwise (· < ·) ∧ (I.normPredsList ρ u).Pairwise (· < ·) ∧
      (I.normSuccsList ρ u).length ≤ bitLen (evalTermPure ρ I.degCap) + 1 ∧
      (I.normPredsList ρ u).length ≤ bitLen (evalTermPure ρ I.degCap) + 1 ∧
      (∀ v ∈ I.normSuccsList ρ u, v ≤ evalTermPure ρ I.bound ∧ v ≠ u) ∧
      (∀ v ∈ I.normPredsList ρ u, v ≤ evalTermPure ρ I.bound ∧ v ≠ u) ∧
      (∀ v : Nat, v ∈ I.normSuccsList ρ u ↔ u ∈ I.normPredsList ρ v) := by
  intro u
  obtain ⟨hs_eval, hs_pw, hs_len, hs_bd⟩ := rawAdjTerm_spec I.bound I.degCap I.succsRaw ρ u
  obtain ⟨hp_eval, hp_pw, hp_len, hp_bd⟩ := rawAdjTerm_spec I.bound I.degCap I.predsRaw ρ u
  have hs_mem : ∀ v : Nat,
      evalSharp (consEnv v (consEnv u ρ))
        (seqMemForm (.var 1) (I.rawPreds.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)))) =
      decide (u ∈ rawAdjList I.bound I.degCap I.predsRaw ρ v) := fun v => by
    obtain ⟨hpv, _, _, _⟩ := rawAdjTerm_spec I.bound I.degCap I.predsRaw ρ v
    have hsub : evalTermPure (consEnv v (consEnv u ρ))
        (I.rawPreds.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))) =
        encSeq (rawAdjList I.bound I.degCap I.predsRaw ρ v) := by
      rw [evalTermPure_subst, ← hpv]; congr 1; funext i; cases i using Fin.cases <;> rfl
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    exact evalSharp_seqMemForm_iff (consEnv v (consEnv u ρ)) (.var 1) _ _ hsub
  have hp_mem : ∀ v : Nat,
      evalSharp (consEnv v (consEnv u ρ))
        (seqMemForm (.var 1) (I.rawSuccs.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)))) =
      decide (u ∈ rawAdjList I.bound I.degCap I.succsRaw ρ v) := fun v => by
    obtain ⟨hsv, _, _, _⟩ := rawAdjTerm_spec I.bound I.degCap I.succsRaw ρ v
    have hsub : evalTermPure (consEnv v (consEnv u ρ))
        (I.rawSuccs.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))) =
        encSeq (rawAdjList I.bound I.degCap I.succsRaw ρ v) := by
      rw [evalTermPure_subst, ← hsv]; congr 1; funext i; cases i using Fin.cases <;> rfl
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    exact evalSharp_seqMemForm_iff (consEnv v (consEnv u ρ)) (.var 1) _ _ hsub
  refine ⟨?_, ?_, hs_pw.filter _, hp_pw.filter _,
    le_trans (List.length_filter_le _ _) hs_len, le_trans (List.length_filter_le _ _) hp_len,
    fun v hv => hs_bd v (List.mem_filter.mp hv).1, fun v hv => hp_bd v (List.mem_filter.mp hv).1,
    fun v => ?_⟩
  · dsimp only [PV1ImbalanceInstance.normSuccs, PV1ImbalanceInstance.rawSuccs] at *
    rw [evalTermPure_seqFilterTerm (consEnv u ρ) _ (rawAdjTerm I.bound I.degCap I.succsRaw) _ hs_eval]
    exact congrArg encSeq (list_filter_congr_mem fun v _ => hs_mem v)
  · dsimp only [PV1ImbalanceInstance.normPreds, PV1ImbalanceInstance.rawPreds] at *
    rw [evalTermPure_seqFilterTerm (consEnv u ρ) _ (rawAdjTerm I.bound I.degCap I.predsRaw) _ hp_eval]
    exact congrArg encSeq (list_filter_congr_mem fun v _ => hp_mem v)
  · simp only [PV1ImbalanceInstance.normSuccsList, PV1ImbalanceInstance.normPredsList,
      List.mem_filter, decide_eq_true_eq]
    exact and_comm

/-- Helper: splitting `List.range (B + 1)` into `0` and `(List.range B).map (· + 1)`. -/
theorem range_succ_eq_cons_map : ∀ B : Nat, List.range (B + 1) = 0 :: (List.range B).map (· + 1)
  | 0 => rfl
  | B + 1 => by
      conv_lhs => rw [List.range_succ, range_succ_eq_cons_map B]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
      rfl

/-- Helper: map-sum equality under pointwise agreement on `L`. -/
theorem list_map_sum_eq_of_eq {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

/-- Helper: map-sum inequality under pointwise inequality on `L`. -/
theorem list_map_sum_le_of_le {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a List.mem_cons_self
      have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

/-- Choice-free handshaking / degree-balance lemma for any `PV1ImbalanceInstance`:
`∑_{u ≤ B} outDeg(u) = ∑_{v ≤ B} inDeg(v)`. -/
theorem imbalance_degree_balance {ctx : Nat} (I : PV1ImbalanceInstance ctx) (ρ : Fin ctx → Nat) :
    let L := List.range (evalTermPure ρ I.bound + 1)
    (L.map (fun u => (I.normSuccsList ρ u).length)).sum =
      (L.map (fun v => (I.normPredsList ρ v).length)).sum := by
  let L := List.range (evalTermPure ρ I.bound + 1)
  have hndL : L.Nodup := List.nodup_range
  have hS : (L.map (fun u => (I.normSuccsList ρ u).length)).sum =
      (L.map (fun u => (L.map (fun v =>
        if (I.normSuccsList ρ u).elem v then 1 else 0)).sum)).sum :=
    list_map_sum_eq_of_eq fun u _ => by
      obtain ⟨_, _, hpwS, _, _, _, hbdS, _, _⟩ := I.normAdj_props ρ u
      exact nodup_length_eq_sum_indicator (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpwS) hndL
        (fun v hv => List.mem_range.mpr (Nat.lt_succ_of_le (hbdS v hv).1))
  have hP : (L.map (fun v => (I.normPredsList ρ v).length)).sum =
      (L.map (fun v => (L.map (fun u =>
        if (I.normPredsList ρ v).elem u then 1 else 0)).sum)).sum :=
    list_map_sum_eq_of_eq fun v _ => by
      obtain ⟨_, _, _, hpwP, _, _, _, hbdP, _⟩ := I.normAdj_props ρ v
      exact nodup_length_eq_sum_indicator (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpwP) hndL
        (fun u hu => List.mem_range.mpr (Nat.lt_succ_of_le (hbdP u hu).1))
  dsimp only; change (L.map _).sum = (L.map _).sum
  rw [hS, hP, list_sum_swap]
  exact list_map_sum_eq_of_eq fun v _ => list_map_sum_eq_of_eq fun u _ => by
    have hsym := (I.normAdj_props ρ u).2.2.2.2.2.2.2.2 v
    by_cases hm : v ∈ I.normSuccsList ρ u
    · simp only [List.elem_eq_mem, decide_eq_true hm, decide_eq_true (hsym.mp hm)]
    · simp only [List.elem_eq_mem, decide_eq_false hm, decide_eq_false (fun h => hm (hsym.mpr h))]

/-- Semantic `Imbalance` solution predicate (`HG18 §3.4`): either vertex `0` is balanced
(`inDeg(0) = outDeg(0)`), or `v ≠ 0` (`v ≤ B`) is unbalanced (`inDeg(v) ≠ outDeg(v)`). -/
def PV1ImbalanceInstance.IsSolution {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) : Prop :=
  let p := (I.normPredsList ρ v).length
  let q := (I.normSuccsList ρ v).length
  v ≤ evalTermPure ρ I.bound ∧ ((v = 0 ∧ p = q) ∨ (v ≠ 0 ∧ p ≠ q))

/-- Sharply bounded solution formula for `Imbalance` at vertex `v` (`var 0`). -/
def PV1ImbalanceInstance.isSolutionForm {ctx : Nat} (I : PV1ImbalanceInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let pLen := seqLenTerm I.normPreds
  let qLen := seqLenTerm I.normSuccs
  .disj (.conj (.eq (.var 0) zeroTerm) (.eq pLen qLen))
    (.conj (.neg (.eq (.var 0) zeroTerm)) (.neg (.eq pLen qLen)))

/-- Evaluation of `PV1ImbalanceInstance.isSolutionForm` matches the witness condition. -/
theorem PV1ImbalanceInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) :
    evalSharp (consEnv v ρ) I.isSolutionForm = true ↔
      let p := (I.normPredsList ρ v).length
      let q := (I.normSuccsList ρ v).length
      ((v = 0 ∧ p = q) ∨ (v ≠ 0 ∧ p ≠ q)) := by
  have hadj := I.normAdj_props ρ v
  simp only [PV1ImbalanceInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq]
  rw [evalTermPure_seqLenTerm (consEnv v ρ) I.normPreds _ hadj.2.1,
    evalTermPure_seqLenTerm (consEnv v ρ) I.normSuccs _ hadj.1, evalTermPure_var,
    evalTermPure_zeroTerm, consEnv_zero]

/-- **Choice-Free `Imbalance` Totality (`imbalance_total`, `[propext, Quot.sound]`):**
Every `PV1ImbalanceInstance` admits a valid solution `v ≤ bound(ρ)` on every input `ρ`. -/
theorem imbalance_total {ctx : Nat} (I : PV1ImbalanceInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ v : Nat, I.IsSolution ρ v := by
  by_cases h0 : (I.normPredsList ρ 0).length = (I.normSuccsList ρ 0).length
  · exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, h0⟩⟩
  · have hbal := imbalance_degree_balance I ρ
    rw [range_succ_eq_cons_map] at hbal
    simp only [List.map_cons, List.sum_cons] at hbal
    let rest := (List.range (evalTermPure ρ I.bound)).map (· + 1)
    let bad := rest.filter (fun v => !decide ((I.normPredsList ρ v).length = (I.normSuccsList ρ v).length))
    cases hbad : bad with
    | nil =>
        exfalso
        have heq : (rest.map (fun v => (I.normPredsList ρ v).length)).sum =
            (rest.map (fun u => (I.normSuccsList ρ u).length)).sum :=
          list_map_sum_eq_of_eq fun v hv => by
            by_contra hne
            have hm : v ∈ bad := List.mem_filter.mpr ⟨hv, by simp [hne]⟩
            rw [hbad] at hm; cases hm
        dsimp only [rest] at heq; omega
    | cons v _ =>
        have hmb : v ∈ bad := by rw [hbad]; exact List.mem_cons_self
        obtain ⟨hvr, hvn⟩ := List.mem_filter.mp hmb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hvr
        have hjB := List.mem_range.mp hj
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hvn
        exact ⟨j + 1, hjB, Or.inr ⟨by omega, hvn⟩⟩

/-- Package any `PV1ImbalanceInstance` as a uniform `PV1SearchProblem`. -/
def PV1ImbalanceInstance.toSearchProblem {ctx : Nat} (I : PV1ImbalanceInstance ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨v, hv, h⟩ := imbalance_total I r; ⟨v, hv, (I.eval_isSolutionForm_iff r v).mpr h⟩)

/-- `I.toSearchProblem.IsSolution ρ v` equals `I.IsSolution ρ v`. -/
theorem PV1ImbalanceInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) : I.toSearchProblem.IsSolution ρ v ↔ I.IsSolution ρ v :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ v

/-- Syntactic `PV₁`-encoded `Excess` (`HG18 §3.4`, Papadimitriou `PQS`) instance on `[0, bound(ρ)]`:
given vertex `0`, return `0` if `outDeg(0) ≤ inDeg(0)` or `v ≠ 0` in excess (`outDeg(v) < inDeg(v)`). -/
structure PV1ExcessInstance (ctx : Nat) where
  -- Vertex upper bound `B(ρ)` on `[0, B(ρ)]`.
  bound : PV1Term false ctx
  -- Polynomial degree-cap driver `degCap(ρ)` giving cap `D(ρ) = bitLen (degCap(ρ)) + 1`.
  degCap : PV1Term false ctx
  -- Candidate incoming neighbor `encSeq` list at vertex `u = .var 0`.
  predsRaw : PV1Term false (ctx + 1)
  -- Candidate outgoing neighbor `encSeq` list at vertex `u = .var 0`.
  succsRaw : PV1Term false (ctx + 1)

/-- View a `PV1ExcessInstance` as its underlying `PV1ImbalanceInstance`. -/
def PV1ExcessInstance.toImbalance {ctx : Nat} (I : PV1ExcessInstance ctx) : PV1ImbalanceInstance ctx :=
  ⟨I.bound, I.degCap, I.predsRaw, I.succsRaw⟩

/-- Semantic `Excess` solution predicate at vertex `v`. -/
def PV1ExcessInstance.IsSolution {ctx : Nat} (I : PV1ExcessInstance ctx) (ρ : Fin ctx → Nat) (v : Nat) : Prop :=
  let p := (I.toImbalance.normPredsList ρ v).length
  let q := (I.toImbalance.normSuccsList ρ v).length
  v ≤ evalTermPure ρ I.bound ∧ ((v = 0 ∧ q ≤ p) ∨ (v ≠ 0 ∧ q < p))

/-- Sharply bounded solution formula for `Excess` at vertex `v` (`var 0`). -/
def PV1ExcessInstance.isSolutionForm {ctx : Nat} (I : PV1ExcessInstance ctx) : PV1SharpFormula (ctx + 1) :=
  let pLen := seqLenTerm I.toImbalance.normPreds
  let qLen := seqLenTerm I.toImbalance.normSuccs
  .disj (.conj (.eq (.var 0) zeroTerm) (.le qLen pLen))
    (.conj (.neg (.eq (.var 0) zeroTerm)) (.neg (.le pLen qLen)))

/-- Evaluation of `PV1ExcessInstance.isSolutionForm` matches the witness condition. -/
theorem PV1ExcessInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1ExcessInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) :
    evalSharp (consEnv v ρ) I.isSolutionForm = true ↔
      let p := (I.toImbalance.normPredsList ρ v).length
      let q := (I.toImbalance.normSuccsList ρ v).length
      ((v = 0 ∧ q ≤ p) ∨ (v ≠ 0 ∧ q < p)) := by
  have hadj := I.toImbalance.normAdj_props ρ v
  simp only [PV1ExcessInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, Nat.not_le]
  rw [evalTermPure_seqLenTerm (consEnv v ρ) I.toImbalance.normPreds _ hadj.2.1,
    evalTermPure_seqLenTerm (consEnv v ρ) I.toImbalance.normSuccs _ hadj.1, evalTermPure_var,
    evalTermPure_zeroTerm, consEnv_zero]

/-- **Choice-Free `Excess` Totality (`excess_total`, `[propext, Quot.sound]`):**
Every `PV1ExcessInstance` admits a valid solution `v ≤ bound(ρ)` on every input `ρ`. -/
theorem excess_total {ctx : Nat} (I : PV1ExcessInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ v : Nat, I.IsSolution ρ v := by
  by_cases h0 : (I.toImbalance.normSuccsList ρ 0).length ≤ (I.toImbalance.normPredsList ρ 0).length
  · exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, h0⟩⟩
  · have hbal := imbalance_degree_balance I.toImbalance ρ
    rw [range_succ_eq_cons_map] at hbal
    simp only [List.map_cons, List.sum_cons] at hbal
    let rest := (List.range (evalTermPure ρ I.bound)).map (· + 1)
    let bad := rest.filter (fun v => decide
      ((I.toImbalance.normSuccsList ρ v).length < (I.toImbalance.normPredsList ρ v).length))
    cases hbad : bad with
    | nil =>
        exfalso
        have hle : (rest.map (fun v => (I.toImbalance.normPredsList ρ v).length)).sum ≤
            (rest.map (fun u => (I.toImbalance.normSuccsList ρ u).length)).sum :=
          list_map_sum_le_of_le fun v hv => by
            by_contra hlt
            have hgt : (I.toImbalance.normSuccsList ρ v).length <
                (I.toImbalance.normPredsList ρ v).length := Nat.lt_of_not_le hlt
            have hm : v ∈ bad := List.mem_filter.mpr ⟨hv, by simp [hgt]⟩
            rw [hbad] at hm; cases hm
        dsimp only [PV1ExcessInstance.toImbalance] at h0
        dsimp only [rest, PV1ExcessInstance.toImbalance] at hle
        dsimp only [PV1ExcessInstance.toImbalance] at hbal
        omega
    | cons v _ =>
        have hmb : v ∈ bad := by rw [hbad]; exact List.mem_cons_self
        obtain ⟨hvr, hvn⟩ := List.mem_filter.mp hmb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hvr
        have hjB := List.mem_range.mp hj
        simp only [decide_eq_true_eq] at hvn
        exact ⟨j + 1, hjB, Or.inr ⟨by omega, hvn⟩⟩

/-- Package any `PV1ExcessInstance` as a uniform `PV1SearchProblem`. -/
def PV1ExcessInstance.toSearchProblem {ctx : Nat} (I : PV1ExcessInstance ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨v, hv, h⟩ := excess_total I r; ⟨v, hv, (I.eval_isSolutionForm_iff r v).mpr h⟩)

/-- `I.toSearchProblem.IsSolution ρ v` equals `I.IsSolution ρ v`. -/
theorem PV1ExcessInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1ExcessInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) : I.toSearchProblem.IsSolution ρ v ↔ I.IsSolution ρ v :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ v

/-- Polynomial vertex upper bound `cpBoundTerm` dominating `pairNat v j` for `v ≤ B, j ≤ D`. -/
def cpBoundTerm {ctx : Nat} (B degCap : PV1Term false ctx) : PV1Term false ctx :=
  onesLenTerm (smashTerm (constTerm 15) (seqConsTerm B (s1Term degCap)))

/-- Every chessplayer node `(v, j)` with `v ≤ eval B` and `j ≤ bitLen(eval degCap) + 1` fits
inside `evalTermPure ρ (cpBoundTerm B degCap)`. -/
theorem pairNat_le_eval_cpBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (B degCap : PV1Term false ctx)
    {v j : Nat} (hv : v ≤ evalTermPure ρ B) (hj : j ≤ bitLen (evalTermPure ρ degCap) + 1) :
    pairNat v j ≤ evalTermPure ρ (cpBoundTerm B degCap) := by
  have h15 : bitLen 15 = 4 := by
    rw [bitLen_pos (by omega), show (15 : Nat) / 2 = 7 from rfl, bitLen_seven]
  have hbv : bitLen v ≤ bitLen (evalTermPure ρ B) := bitLen_mono hv
  have hbj : bitLen j ≤ bitLen (bitLen (evalTermPure ρ degCap) + 1) := bitLen_mono hj
  have hbj2 := bitLen_le_self (bitLen (evalTermPure ρ degCap) + 1)
  have hbp := bitLen_pairNat_le v j
  have hM : bitLen (smash 15 (seqConsNat (evalTermPure ρ B) (2 * evalTermPure ρ degCap + 1))) =
      4 * (2 * bitLen (evalTermPure ρ B) + 3 + (bitLen (evalTermPure ρ degCap) + 1)) + 1 := by
    unfold smash; rw [bitLen_two_pow_eq, h15, bitLen_seqConsNat, bitLen_s1]
  have hle : bitLen (pairNat v j) ≤
      bitLen (smash 15 (seqConsNat (evalTermPure ρ B) (2 * evalTermPure ρ degCap + 1))) := by
    rw [hM]; omega
  have hpow : 2 ^ bitLen (pairNat v j) ≤
      2 ^ bitLen (smash 15 (seqConsNat (evalTermPure ρ B) (2 * evalTermPure ρ degCap + 1))) :=
    Nat.pow_le_pow_right (Nat.le_succ 1) hle
  have hlt := lt_two_pow_bitLen (pairNat v j)
  have hcp : evalTermPure ρ (cpBoundTerm B degCap) =
      onesWord (bitLen (smash 15 (seqConsNat (evalTermPure ρ B) (2 * evalTermPure ρ degCap + 1)))) := by
    simp only [cpBoundTerm, evalTermPure_onesLenTerm, evalTermPure_smashTerm, evalTermPure_constTerm,
      evalTermPure_seqConsTerm, evalTermPure_s1Term]
  rw [hcp]; unfold onesWord; omega

/-- Excess-at-`0` reversal trigger formula `outDeg(0) < inDeg(0)` for `Imbalance`. -/
def PV1ImbalanceInstance.needFlipForm {ctx : Nat} (I : PV1ImbalanceInstance ctx) : PV1SharpFormula ctx :=
  .neg (.le (seqLenTerm (I.normPreds.subst (substOne zeroTerm)))
    (seqLenTerm (I.normSuccs.subst (substOne zeroTerm))))

/-- Exact evaluation of `I.needFlipForm`. -/
theorem PV1ImbalanceInstance.eval_needFlipForm_iff {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalSharp ρ I.needFlipForm = true ↔
      (I.normSuccsList ρ 0).length < (I.normPredsList ρ 0).length := by
  have hadj := I.normAdj_props ρ 0
  have hS : evalTermPure ρ (I.normSuccs.subst (substOne zeroTerm)) = encSeq (I.normSuccsList ρ 0) := by
    rw [evalTermPure_substOne, evalTermPure_zeroTerm]; exact hadj.1
  have hP : evalTermPure ρ (I.normPreds.subst (substOne zeroTerm)) = encSeq (I.normPredsList ρ 0) := by
    rw [evalTermPure_substOne, evalTermPure_zeroTerm]; exact hadj.2.1
  simp only [PV1ImbalanceInstance.needFlipForm, evalSharp, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_le]
  rw [evalTermPure_seqLenTerm ρ _ _ hP, evalTermPure_seqLenTerm ρ _ _ hS]

/-- Oriented outgoing neighbor list term controlled by `doFlip`. -/
def PV1ImbalanceInstance.effSuccs {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) : PV1Term false (ctx + 1) :=
  condSharp (doFlip.rename Fin.succ) I.normPreds I.normSuccs

/-- Oriented incoming neighbor list term controlled by `doFlip`. -/
def PV1ImbalanceInstance.effPreds {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) : PV1Term false (ctx + 1) :=
  condSharp (doFlip.rename Fin.succ) I.normSuccs I.normPreds

/-- Decoded oriented outgoing neighbor list of `I` at `u` under `doFlip`. -/
def PV1ImbalanceInstance.effSuccsList {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) (ρ : Fin ctx → Nat) (u : Nat) : List Nat :=
  if evalSharp ρ doFlip then I.normPredsList ρ u else I.normSuccsList ρ u

/-- Decoded oriented incoming neighbor list of `I` at `v` under `doFlip`. -/
def PV1ImbalanceInstance.effPredsList {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) (ρ : Fin ctx → Nat) (v : Nat) : List Nat :=
  if evalSharp ρ doFlip then I.normSuccsList ρ v else I.normPredsList ρ v

/-- Exact evaluation and mutual consistency of oriented lists `effSuccsList` / `effPredsList`. -/
theorem PV1ImbalanceInstance.effAdj_props {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) (ρ : Fin ctx → Nat) :
    ∀ u : Nat,
      evalTermPure (consEnv u ρ) (I.effSuccs doFlip) = encSeq (I.effSuccsList doFlip ρ u) ∧
      evalTermPure (consEnv u ρ) (I.effPreds doFlip) = encSeq (I.effPredsList doFlip ρ u) ∧
      (I.effSuccsList doFlip ρ u).Pairwise (· < ·) ∧
      (I.effPredsList doFlip ρ u).Pairwise (· < ·) ∧
      (I.effSuccsList doFlip ρ u).length ≤ bitLen (evalTermPure ρ I.degCap) + 1 ∧
      (I.effPredsList doFlip ρ u).length ≤ bitLen (evalTermPure ρ I.degCap) + 1 ∧
      (∀ v ∈ I.effSuccsList doFlip ρ u, v ≤ evalTermPure ρ I.bound ∧ v ≠ u) ∧
      (∀ v ∈ I.effPredsList doFlip ρ u, v ≤ evalTermPure ρ I.bound ∧ v ≠ u) ∧
      (∀ v : Nat, v ∈ I.effSuccsList doFlip ρ u ↔ u ∈ I.effPredsList doFlip ρ v) := by
  intro u
  have hadj := I.normAdj_props ρ u
  have hf : evalSharp (consEnv u ρ) (doFlip.rename Fin.succ) = evalSharp ρ doFlip :=
    evalSharp_weaken u ρ doFlip
  dsimp only [PV1ImbalanceInstance.effSuccs, PV1ImbalanceInstance.effPreds,
    PV1ImbalanceInstance.effSuccsList, PV1ImbalanceInstance.effPredsList]
  cases hc : evalSharp ρ doFlip
  · simp only [evalTermPure_condSharp, hf, hc, Bool.false_eq_true, ↓reduceIte]
    exact hadj
  · simp only [evalTermPure_condSharp, hf, hc, ↓reduceIte]
    exact ⟨hadj.2.1, hadj.1, hadj.2.2.2.1, hadj.2.2.1, hadj.2.2.2.2.2.1, hadj.2.2.2.2.1,
      hadj.2.2.2.2.2.2.2.1, hadj.2.2.2.2.2.2.1, fun v => (I.normAdj_props ρ v).2.2.2.2.2.2.2.2 u |>.symm⟩

/-- Directed chessplayer splitting (`HG18 §3.4`, Papadimitriou [28], Beame et al. [4]):
splits every vertex `v ∈ [0, B]` into `D = bitLen(degCap) + 1` degree-1 versions `(v, j)`,
linking `((v, j), (u, #^P_u(v)))` for `u = (effSuccs v)[j]`, with known sources `(0, p₀), ..., (0, q₀ - 1)`. -/
def PV1ImbalanceInstance.chessplayerGraph {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) : PV1MultiSourceEoLInstance ctx :=
  let v := fstTerm (.var 0)
  let j := sndTerm (.var 0)
  let capTerm := succTerm (bitLenTerm (I.degCap.rename Fin.succ))
  let validV : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (pairTerm v j) (.var 0))
      (.conj (.le v (I.bound.rename Fin.succ)) (.neg (.le capTerm j)))
  let eS := (I.effSuccs doFlip).subst (substZeroInPlace v)
  let u := seqNthTerm eS j zeroTerm
  let idx := seqIndexOfTerm v ((I.effPreds doFlip).subst (substZeroInPlace u))
  let eP := (I.effPreds doFlip).subst (substZeroInPlace v)
  let w := seqNthTerm eP j zeroTerm
  let idx' := seqIndexOfTerm v ((I.effSuccs doFlip).subst (substZeroInPlace w))
  let p0Term := seqLenTerm ((I.effPreds doFlip).subst (substOne zeroTerm))
  let q0Term := seqLenTerm ((I.effSuccs doFlip).subst (substOne zeroTerm))
  { bound := cpBoundTerm I.bound I.degCap
    defaultSourceRaw := pairTerm zeroTerm p0Term
    extraSourcesSeq := seqSubrangePairTerm zeroTerm p0Term q0Term (s1Term I.degCap)
    predRaw := condSharp (.conj validV (.neg (.le (seqLenTerm eP) j))) (pairTerm w idx') (.var 0)
    succRaw := condSharp (.conj validV (.neg (.le (seqLenTerm eS) j))) (pairTerm u idx) (.var 0) }

/-- Safe default-0 indexing `xs[i]?.getD 0` for chessplayer pointer evaluation. -/
def listGet0 (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Exact evaluation of `sourcesSeq` and `HasOut`/`HasIn` on `(I.chessplayerGraph doFlip).toGraph`. -/
theorem PV1ImbalanceInstance.chessplayer_sem {ctx : Nat} (I : PV1ImbalanceInstance ctx)
    (doFlip : PV1SharpFormula ctx) (ρ : Fin ctx → Nat) :
    let G := (I.chessplayerGraph doFlip).toGraph
    let p := fun x => (I.effPredsList doFlip ρ x).length
    let q := fun x => (I.effSuccsList doFlip ρ x).length
    (∀ z : Nat, G.HasOut ρ z ↔
      z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ evalTermPure ρ I.bound ∧ sndNat z < q (fstNat z)) ∧
    (∀ z : Nat, G.HasIn ρ z ↔
      z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ evalTermPure ρ I.bound ∧ sndNat z < p (fstNat z)) ∧
    (∀ ss, evalTermPure ρ (I.chessplayerGraph doFlip).sourcesSeq = encSeq ss →
      ∀ s : Nat, s ∈ ss ↔ ∃ j, s = pairNat 0 j ∧ (j = p 0 ∨ (p 0 ≤ j ∧ j < q 0))) := by
  let M := I.chessplayerGraph doFlip
  let G := M.toGraph
  let BV := evalTermPure ρ I.bound
  let D := bitLen (evalTermPure ρ I.degCap) + 1
  let eS := I.effSuccsList doFlip ρ
  let eP := I.effPredsList doFlip ρ
  have heff := I.effAdj_props doFlip ρ
  have hgetD_spec : ∀ {xs : List Nat} {idx : Nat}, xs.Nodup → idx < xs.length →
      listGet0 xs idx ∈ xs ∧ listIdxOf (listGet0 xs idx) xs = idx := fun {xs idx} hnd h => by
    dsimp only [listGet0]; rw [List.getElem?_eq_getElem h]
    exact ⟨List.getElem_mem h, listIdxOf_getElem_of_nodup hnd h⟩
  have hp0 : evalTermPure ρ (seqLenTerm ((I.effPreds doFlip).subst (substOne zeroTerm))) = (eP 0).length := by
    rw [evalTermPure_seqLenTerm ρ _ (eP 0) (by rw [evalTermPure_substOne, evalTermPure_zeroTerm]; exact (heff 0).2.1)]
  have hq0 : evalTermPure ρ (seqLenTerm ((I.effSuccs doFlip).subst (substOne zeroTerm))) = (eS 0).length := by
    rw [evalTermPure_seqLenTerm ρ _ (eS 0) (by rw [evalTermPure_substOne, evalTermPure_zeroTerm]; exact (heff 0).1)]
  have hvalid : ∀ z : Nat,
      evalSharp (consEnv z ρ) (.conj (.eq (pairTerm (fstTerm (.var 0)) (sndTerm (.var 0))) (.var 0))
        (.conj (.le (fstTerm (.var 0)) (I.bound.rename Fin.succ))
          (.neg (.le (succTerm (bitLenTerm (I.degCap.rename Fin.succ))) (sndTerm (.var 0)))))) =
      decide (z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < D) := fun z => by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      Nat.not_le, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
      consEnv_zero, evalTermPure_weaken]
    have hD : evalTermPure (consEnv z ρ) (succTerm (bitLenTerm (I.degCap.rename Fin.succ))) = D := by
      rw [evalTermPure_succTerm, evalTermPure, evalTerm_bitLenTerm]
      change bitLen (evalTermPure (consEnv z ρ) (I.degCap.rename Fin.succ)) + 1 = D
      rw [evalTermPure_weaken]
    rw [hD, eq_comm]
  have hstepS : ∀ z : Nat, evalTermPure (consEnv z ρ) G.succ =
      if z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eS (fstNat z)).length then
        let u := listGet0 (eS (fstNat z)) (sndNat z)
        pairNat u (listIdxOf (fstNat z) (eP u))
      else Nat.min z (evalTermPure ρ M.bound) := fun z => by
    rw [eolGraph_succ_eval]
    have hG_bd : evalTermPure ρ G.bound = evalTermPure ρ M.bound := rfl
    rw [hG_bd]
    dsimp only [G, PV1MultiSourceEoLInstance.toGraph, M, PV1ImbalanceInstance.chessplayerGraph]
    rw [evalTermPure_condSharp]
    simp only [evalSharp_conj, Bool.and_eq_true, hvalid z, decide_eq_true_eq]
    have heSL : evalTermPure (consEnv z ρ)
        (seqLenTerm ((I.effSuccs doFlip).subst (substZeroInPlace (fstTerm (.var 0))))) =
        (eS (fstNat z)).length :=
      evalTermPure_seqLenTerm (consEnv z ρ) _ (eS (fstNat z)) (by
        rw [evalTermPure_substZeroInPlace, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
        exact (heff (fstNat z)).1)
    have hguard : evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effSuccs doFlip).subst
        (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true ↔
        sndNat z < (eS (fstNat z)).length := by
      simp only [evalSharp, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero, heSL]
    by_cases h : z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eS (fstNat z)).length
    · have hD : sndNat z < D := lt_of_lt_of_le h.2.2 (heff (fstNat z)).2.2.2.2.1
      have hc1 : (z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < D) ∧
          evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effSuccs doFlip).subst
            (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true :=
        ⟨⟨h.1, h.2.1, hD⟩, hguard.mpr h.2.2⟩
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc1))]
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      have hu_ev : evalTermPure (consEnv z ρ) (seqNthTerm ((I.effSuccs doFlip).subst
          (substZeroInPlace (fstTerm (.var 0)))) (sndTerm (.var 0)) zeroTerm) =
          listGet0 (eS (fstNat z)) (sndNat z) := by
        rw [evalTermPure_seqNthTerm (consEnv z ρ) _ _ _ (eS (fstNat z)) (by
          rw [evalTermPure_substZeroInPlace, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
          exact (heff (fstNat z)).1), evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm]
        rfl
      have hidx : evalTermPure (consEnv z ρ) (seqIndexOfTerm (fstTerm (.var 0)) ((I.effPreds doFlip).subst
          (substZeroInPlace (seqNthTerm ((I.effSuccs doFlip).subst
            (substZeroInPlace (fstTerm (.var 0)))) (sndTerm (.var 0)) zeroTerm)))) =
          listIdxOf (fstNat z) (eP (listGet0 (eS (fstNat z)) (sndNat z))) := by
        rw [evalTermPure_seqIndexOfTerm (consEnv z ρ) _ _ (eP (listGet0 (eS (fstNat z)) (sndNat z))) (by
          rw [evalTermPure_substZeroInPlace, hu_ev]; exact (heff _).2.1),
          evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
      rw [evalTermPure_pairTerm, hu_ev, hidx]
      have hu_mem : listGet0 (eS (fstNat z)) (sndNat z) ∈ eS (fstNat z) :=
        (hgetD_spec (List.Pairwise.imp (fun h' => Nat.ne_of_lt h') (heff _).2.2.1) h.2.2).1
      have hu_bd := ((heff (fstNat z)).2.2.2.2.2.2.1 _ hu_mem).1
      have hidx_lt : listIdxOf (fstNat z) (eP (listGet0 (eS (fstNat z)) (sndNat z))) <
          (eP (listGet0 (eS (fstNat z)) (sndNat z))).length :=
        (listIdxOf_mem_spec (((heff (fstNat z)).2.2.2.2.2.2.2.2 _).mp hu_mem)).1
      have hidx_D : listIdxOf (fstNat z) (eP (listGet0 (eS (fstNat z)) (sndNat z))) ≤ D :=
        le_of_lt (lt_of_lt_of_le hidx_lt (heff _).2.2.2.2.2.1)
      exact Nat.min_eq_left (pairNat_le_eval_cpBoundTerm ρ I.bound I.degCap hu_bd hidx_D)
    · have hnot : ¬ ((z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < D) ∧
          evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effSuccs doFlip).subst
            (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true) := fun hc =>
        h ⟨hc.1.1, hc.1.2.1, hguard.mp hc.2⟩
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (hnot hc))]
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc))]
      rw [evalTermPure_var, consEnv_zero]
  have hstepP : ∀ z : Nat, evalTermPure (consEnv z ρ) G.pred =
      if z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eP (fstNat z)).length then
        let w := listGet0 (eP (fstNat z)) (sndNat z)
        pairNat w (listIdxOf (fstNat z) (eS w))
      else Nat.min z (evalTermPure ρ M.bound) := fun z => by
    rw [eolGraph_pred_eval]
    have hG_bd : evalTermPure ρ G.bound = evalTermPure ρ M.bound := rfl
    rw [hG_bd]
    dsimp only [G, PV1MultiSourceEoLInstance.toGraph, M, PV1ImbalanceInstance.chessplayerGraph]
    rw [evalTermPure_condSharp]
    simp only [evalSharp_conj, Bool.and_eq_true, hvalid z, decide_eq_true_eq]
    have hePL : evalTermPure (consEnv z ρ)
        (seqLenTerm ((I.effPreds doFlip).subst (substZeroInPlace (fstTerm (.var 0))))) =
        (eP (fstNat z)).length :=
      evalTermPure_seqLenTerm (consEnv z ρ) _ (eP (fstNat z)) (by
        rw [evalTermPure_substZeroInPlace, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
        exact (heff (fstNat z)).2.1)
    have hguard : evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effPreds doFlip).subst
        (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true ↔
        sndNat z < (eP (fstNat z)).length := by
      simp only [evalSharp, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero, hePL]
    by_cases h : z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eP (fstNat z)).length
    · have hD : sndNat z < D := lt_of_lt_of_le h.2.2 (heff (fstNat z)).2.2.2.2.2.1
      have hc1 : (z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < D) ∧
          evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effPreds doFlip).subst
            (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true :=
        ⟨⟨h.1, h.2.1, hD⟩, hguard.mpr h.2.2⟩
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc1))]
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      have hw_ev : evalTermPure (consEnv z ρ) (seqNthTerm ((I.effPreds doFlip).subst
          (substZeroInPlace (fstTerm (.var 0)))) (sndTerm (.var 0)) zeroTerm) =
          listGet0 (eP (fstNat z)) (sndNat z) := by
        rw [evalTermPure_seqNthTerm (consEnv z ρ) _ _ _ (eP (fstNat z)) (by
          rw [evalTermPure_substZeroInPlace, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
          exact (heff (fstNat z)).2.1), evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm]
        rfl
      have hidx : evalTermPure (consEnv z ρ) (seqIndexOfTerm (fstTerm (.var 0)) ((I.effSuccs doFlip).subst
          (substZeroInPlace (seqNthTerm ((I.effPreds doFlip).subst
            (substZeroInPlace (fstTerm (.var 0)))) (sndTerm (.var 0)) zeroTerm)))) =
          listIdxOf (fstNat z) (eS (listGet0 (eP (fstNat z)) (sndNat z))) := by
        rw [evalTermPure_seqIndexOfTerm (consEnv z ρ) _ _ (eS (listGet0 (eP (fstNat z)) (sndNat z))) (by
          rw [evalTermPure_substZeroInPlace, hw_ev]; exact (heff _).1),
          evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
      rw [evalTermPure_pairTerm, hw_ev, hidx]
      have hw_mem : listGet0 (eP (fstNat z)) (sndNat z) ∈ eP (fstNat z) :=
        (hgetD_spec (List.Pairwise.imp (fun h' => Nat.ne_of_lt h') (heff _).2.2.2.1) h.2.2).1
      have hw_bd := ((heff (fstNat z)).2.2.2.2.2.2.2.1 _ hw_mem).1
      have hidx_lt : listIdxOf (fstNat z) (eS (listGet0 (eP (fstNat z)) (sndNat z))) <
          (eS (listGet0 (eP (fstNat z)) (sndNat z))).length :=
        (listIdxOf_mem_spec (((heff _).2.2.2.2.2.2.2.2 (fstNat z)).mpr hw_mem)).1
      have hidx_D : listIdxOf (fstNat z) (eS (listGet0 (eP (fstNat z)) (sndNat z))) ≤ D :=
        le_of_lt (lt_of_lt_of_le hidx_lt (heff _).2.2.2.2.1)
      exact Nat.min_eq_left (pairNat_le_eval_cpBoundTerm ρ I.bound I.degCap hw_bd hidx_D)
    · have hnot : ¬ ((z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < D) ∧
          evalSharp (consEnv z ρ) (.neg (.le (seqLenTerm ((I.effPreds doFlip).subst
            (substZeroInPlace (fstTerm (.var 0))))) (sndTerm (.var 0)))) = true) := fun hc =>
        h ⟨hc.1.1, hc.1.2.1, hguard.mp hc.2⟩
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (hnot hc))]
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc))]
      rw [evalTermPure_var, consEnv_zero]
  refine ⟨fun z => ?_, fun z => ?_, fun ss hss s => ?_⟩
  · constructor
    · intro ho; rw [eolHasOut_iff_raw, hstepS z] at ho
      by_cases h : z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eS (fstNat z)).length
      · exact h
      · rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc))] at ho
        by_cases hm : z ≤ evalTermPure ρ M.bound
        · exact absurd (Nat.min_eq_left hm) ho.1
        · exact absurd (ho.2 ▸ G.eval_pred_le ρ _) hm
    · intro h
      let v := fstNat z; let j := sndNat z; let u := listGet0 (eS v) j
      let idx := listIdxOf v (eP u); let y := pairNat u idx
      have hu_sp := hgetD_spec (List.Pairwise.imp (fun h' => Nat.ne_of_lt h') (heff v).2.2.1) h.2.2
      have hu_p := (heff v).2.2.2.2.2.2.1 u hu_sp.1
      have hv_in : v ∈ eP u := ((heff v).2.2.2.2.2.2.2.2 u).mp hu_sp.1
      have hidx_sp := listIdxOf_mem_spec hv_in
      have hy_ok : y = pairNat (fstNat y) (sndNat y) ∧ fstNat y ≤ BV ∧ sndNat y < (eP (fstNat y)).length := by
        dsimp only [y]; rw [fstNat_pairNat, sndNat_pairNat]; exact ⟨rfl, hu_p.1, hidx_sp.1⟩
      have hsucc_eq : evalTermPure (consEnv z ρ) G.succ = y := by
        rw [hstepS z, ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      have hpred_eq : evalTermPure (consEnv y ρ) G.pred = z := by
        rw [hstepP y, ite_eq_left_iff.mpr (fun hn => False.elim (hn hy_ok))]
        dsimp only [y]; rw [fstNat_pairNat, sndNat_pairNat]
        have heq_w : listGet0 (eP u) (listIdxOf v (eP u)) = v := by
          dsimp only [listGet0]; rw [hidx_sp.2]; rfl
        change pairNat (listGet0 (eP u) idx) (listIdxOf u (eS (listGet0 (eP u) idx))) = z
        dsimp only [idx]; rw [heq_w, hu_sp.2]; exact h.1.symm
      rw [eolHasOut_iff_raw, hsucc_eq, hpred_eq]
      exact ⟨fun he => hu_p.2 (by have := congrArg fstNat he; simpa [y, fstNat_pairNat] using this), rfl⟩
  · constructor
    · intro hi; rw [eolHasIn_iff_raw, hstepP z] at hi
      by_cases h : z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ BV ∧ sndNat z < (eP (fstNat z)).length
      · exact h
      · rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc))] at hi
        by_cases hm : z ≤ evalTermPure ρ M.bound
        · exact absurd (Nat.min_eq_left hm) hi.1
        · exact absurd (hi.2 ▸ G.eval_succ_le ρ _) hm
    · intro h
      let v := fstNat z; let j := sndNat z; let w := listGet0 (eP v) j
      let idx := listIdxOf v (eS w); let y := pairNat w idx
      have hw_sp := hgetD_spec (List.Pairwise.imp (fun h' => Nat.ne_of_lt h') (heff v).2.2.2.1) h.2.2
      have hw_p := (heff v).2.2.2.2.2.2.2.1 w hw_sp.1
      have hv_in : v ∈ eS w := ((heff w).2.2.2.2.2.2.2.2 v).mpr hw_sp.1
      have hidx_sp := listIdxOf_mem_spec hv_in
      have hy_ok : y = pairNat (fstNat y) (sndNat y) ∧ fstNat y ≤ BV ∧ sndNat y < (eS (fstNat y)).length := by
        dsimp only [y]; rw [fstNat_pairNat, sndNat_pairNat]; exact ⟨rfl, hw_p.1, hidx_sp.1⟩
      have hpred_eq : evalTermPure (consEnv z ρ) G.pred = y := by
        rw [hstepP z, ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      have hsucc_eq : evalTermPure (consEnv y ρ) G.succ = z := by
        rw [hstepS y, ite_eq_left_iff.mpr (fun hn => False.elim (hn hy_ok))]
        dsimp only [y]; rw [fstNat_pairNat, sndNat_pairNat]
        have heq_u : listGet0 (eS w) (listIdxOf v (eS w)) = v := by
          dsimp only [listGet0]; rw [hidx_sp.2]; rfl
        change pairNat (listGet0 (eS w) idx) (listIdxOf w (eP (listGet0 (eS w) idx))) = z
        dsimp only [idx]; rw [heq_u, hw_sp.2]; exact h.1.symm
      rw [eolHasIn_iff_raw, hpred_eq, hsucc_eq]
      exact ⟨fun he => hw_p.2 (by have := congrArg fstNat he; simpa [y, fstNat_pairNat] using this), rfl⟩
  · have hdef : evalTermPure ρ M.defaultSource = pairNat 0 (eP 0).length := by
      dsimp only [PV1MultiSourceEoLInstance.defaultSource, M, PV1ImbalanceInstance.chessplayerGraph]
      rw [evalTermPure_minTerm, evalTermPure_pairTerm, evalTermPure_zeroTerm, hp0]
      exact Nat.min_eq_left (pairNat_le_eval_cpBoundTerm ρ I.bound I.degCap (Nat.zero_le _)
        (heff 0).2.2.2.2.2.1)
    have hext : evalTermPure ρ M.extraSourcesSeq = encSeq
        (((List.range D).filter (fun j => decide ((eP 0).length ≤ j ∧ j < (eS 0).length))).map
          (fun j => pairNat 0 j)) := by
      dsimp only [M, PV1ImbalanceInstance.chessplayerGraph]
      rw [evalTermPure_seqSubrangePairTerm, evalTermPure_zeroTerm, hp0, hq0, evalTermPure_s1Term, bitLen_s1]
    have hss_eq : ss = sortDedupNat (evalTermPure ρ M.defaultSource ::
        (((List.range D).filter (fun j => decide ((eP 0).length ≤ j ∧ j < (eS 0).length))).map
          (fun j => pairNat 0 j))) := by
      dsimp only [PV1MultiSourceEoLInstance.sourcesSeq] at hss
      rw [evalTermPure_condSharp, (evalSharp_isEncSeqForm_iff ρ M.extraSourcesSeq).mpr ⟨_, hext⟩] at hss
      simp only [↓reduceIte] at hss
      let ys := ((List.range D).filter (fun j => decide ((eP 0).length ≤ j ∧ j < (eS 0).length))).map
        (fun j => pairNat 0 j)
      have hfil : ∀ x ∈ ys, evalSharp (consEnv x ρ) (.le (.var 0) (M.bound.rename Fin.succ)) = true := fun x hx => by
        rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hjD := List.mem_range.mp (List.mem_filter.mp hj).1
        simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
        exact pairNat_le_eval_cpBoundTerm ρ I.bound I.degCap (Nat.zero_le _) (le_of_lt hjD)
      have hfilt : evalTermPure ρ (seqFilterTerm (.le (.var 0) (M.bound.rename Fin.succ)) M.extraSourcesSeq) =
          encSeq ys := (evalTermPure_seqFilterTerm ρ _ _ ys hext).trans
        (congrArg encSeq (List.filter_eq_self.mpr hfil))
      have hcons : evalTermPure ρ (seqConsTerm M.defaultSource
          (seqFilterTerm (.le (.var 0) (M.bound.rename Fin.succ)) M.extraSourcesSeq)) =
          encSeq (evalTermPure ρ M.defaultSource :: ys) := by
        rw [evalTermPure_seqConsTerm, hfilt]; simp [encSeq]
      rw [evalTermPure_seqSortTerm ρ _ (evalTermPure ρ M.defaultSource :: ys) hcons] at hss
      exact encSeq_injective hss.symm
    rw [hss_eq, mem_sortDedupNat, List.mem_cons]
    constructor
    · rintro (rfl | hm)
      · exact ⟨(eP 0).length, hdef, Or.inl rfl⟩
      · rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
        have hfj := (List.mem_filter.mp hj).2
        simp only [decide_eq_true_eq] at hfj
        exact ⟨j, rfl, Or.inr hfj⟩
    · rintro ⟨j, rfl, rfl | ⟨hge, hlt⟩⟩
      · exact Or.inl hdef.symm
      · right; exact List.mem_map.mpr ⟨j, List.mem_filter.mpr
          ⟨List.mem_range.mpr (lt_of_lt_of_le hlt (heff 0).2.2.2.2.1), decide_eq_true ⟨hge, hlt⟩⟩, rfl⟩

/-- **Hollender–Goldberg `§3.4` (`imbalance_reduces_to_multiSourceEoL`):**
`Imbalance ≤_m MS-EoL` via directed chessplayer splitting with edge orientation when `outDeg(0) < inDeg(0)`. -/
def imbalance_reduces_to_multiSourceEoL {ctx : Nat} (I : PV1ImbalanceInstance ctx) :
    ManyOneReduces I.toSearchProblem (I.chessplayerGraph I.needFlipForm).toSearchProblem where
  instMap i := .proj i
  witMap := (fstTerm (.var 0)).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1MultiSourceEoLInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1ImbalanceInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
    rcases hz with ⟨_, ss, hss, hcase⟩
    obtain ⟨hO, hI, hss_el⟩ := I.chessplayer_sem I.needFlipForm ρ
    have hflip := I.eval_needFlipForm_iff ρ
    have hp0_le_q0 : (I.effPredsList I.needFlipForm ρ 0).length ≤
        (I.effSuccsList I.needFlipForm ρ 0).length := by
      dsimp only [PV1ImbalanceInstance.effPredsList, PV1ImbalanceInstance.effSuccsList]
      cases hfl : evalSharp ρ I.needFlipForm
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hlt; exact Bool.noConfusion (hflip.mpr (Nat.lt_of_not_le hlt) |>.symm.trans hfl)
      · simp only [↓reduceIte]; exact le_of_lt (hflip.mp hfl)
    rcases hcase with ⟨hz_mem, hbad⟩ | ⟨hz_not, hsol⟩
    · obtain ⟨j, rfl, hj⟩ := (hss_el ss hss z).mp hz_mem
      have h0eq : (I.effPredsList I.needFlipForm ρ 0).length =
          (I.effSuccsList I.needFlipForm ρ 0).length := by
        rcases hj with rfl | ⟨hge, hlt⟩
        · by_contra hne
          have hlt : (I.effPredsList I.needFlipForm ρ 0).length <
              (I.effSuccsList I.needFlipForm ρ 0).length := lt_of_le_of_ne hp0_le_q0 hne
          have hOut : (I.chessplayerGraph I.needFlipForm).toGraph.HasOut ρ
              (pairNat 0 (I.effPredsList I.needFlipForm ρ 0).length) :=
            (hO _).mpr (by simpa [fstNat_pairNat, sndNat_pairNat] using hlt)
          have hnIn : ¬ (I.chessplayerGraph I.needFlipForm).toGraph.HasIn ρ
              (pairNat 0 (I.effPredsList I.needFlipForm ρ 0).length) := fun hi => by
            have := ((hI _).mp hi).2.2; simp only [fstNat_pairNat, sndNat_pairNat] at this; omega
          exact absurd (hbad.elim (fun hno => False.elim (hno hOut)) hnIn) id
        · have hOut := (hO (pairNat 0 j)).mpr
            (by simpa [fstNat_pairNat, sndNat_pairNat] using hlt)
          have hnIn : ¬ (I.chessplayerGraph I.needFlipForm).toGraph.HasIn ρ (pairNat 0 j) := fun hi => by
            have := ((hI (pairNat 0 j)).mp hi).2.2; simp only [fstNat_pairNat, sndNat_pairNat] at this
            exact Nat.not_lt.mpr hge this
          exact absurd (hbad.elim (fun hno => False.elim (hno hOut)) hnIn) id
      have hnorm0 : (I.normPredsList ρ 0).length = (I.normSuccsList ρ 0).length := by
        dsimp only [PV1ImbalanceInstance.effPredsList, PV1ImbalanceInstance.effSuccsList] at h0eq
        cases hfl : evalSharp ρ I.needFlipForm <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h0eq
        exact h0eq; exact h0eq.symm
      rw [fstNat_pairNat]
      exact ⟨Nat.zero_le _, Or.inl ⟨rfl, hnorm0⟩⟩
    · have hpair : z = pairNat (fstNat z) (sndNat z) ∧ fstNat z ≤ evalTermPure ρ I.bound ∧
          (I.effPredsList I.needFlipForm ρ (fstNat z)).length ≠
            (I.effSuccsList I.needFlipForm ρ (fstNat z)).length := by
        rcases hsol with ⟨hi, hno⟩ | ⟨ho, hni⟩
        · obtain ⟨he, hb, hp⟩ := (hI z).mp hi
          have hnq : ¬ sndNat z < (I.effSuccsList I.needFlipForm ρ (fstNat z)).length :=
            fun hq => hno ((hO z).mpr ⟨he, hb, hq⟩)
          dsimp only at hp; exact ⟨he, hb, by omega⟩
        · obtain ⟨he, hb, hq⟩ := (hO z).mp ho
          have hnp : ¬ sndNat z < (I.effPredsList I.needFlipForm ρ (fstNat z)).length :=
            fun hp => hni ((hI z).mpr ⟨he, hb, hp⟩)
          dsimp only at hq; exact ⟨he, hb, by omega⟩
      have hnorm_ne : (I.normPredsList ρ (fstNat z)).length ≠ (I.normSuccsList ρ (fstNat z)).length := by
        dsimp only [PV1ImbalanceInstance.effPredsList, PV1ImbalanceInstance.effSuccsList] at hpair
        cases hfl : evalSharp ρ I.needFlipForm <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpair
        exact hpair.2.2; exact hpair.2.2.symm
      by_cases hz0 : fstNat z = 0
      · exfalso
        have hlt0 : (I.effPredsList I.needFlipForm ρ 0).length <
            (I.effSuccsList I.needFlipForm ρ 0).length := lt_of_le_of_ne hp0_le_q0 (hz0 ▸ hpair.2.2)
        rcases hsol with ⟨hi, hno⟩ | ⟨ho, hni⟩
        · obtain ⟨_, _, hp⟩ := (hI z).mp hi; rw [hz0] at hp; dsimp only at hp
          have hq : sndNat z < (I.effSuccsList I.needFlipForm ρ 0).length := by omega
          exact hno ((hO z).mpr ⟨hpair.1, hz0 ▸ Nat.zero_le _, by rw [hz0]; exact hq⟩)
        · obtain ⟨_, _, hq⟩ := (hO z).mp ho; rw [hz0] at hq; dsimp only at hq
          have hge : (I.effPredsList I.needFlipForm ρ 0).length ≤ sndNat z := by
            by_contra hp; exact hni ((hI z).mpr ⟨hpair.1, hz0 ▸ Nat.zero_le _, by rw [hz0]; exact Nat.lt_of_not_le hp⟩)
          exact hz_not ((hss_el ss hss z).mpr ⟨sndNat z, by rw [← hz0]; exact hpair.1, Or.inr ⟨hge, hq⟩⟩)
      · exact ⟨hpair.2.1, Or.inr ⟨hz0, hnorm_ne⟩⟩

/-- **Hollender–Goldberg `§3.4` (`imbalance_reduces_to_eol`):** `Imbalance ≤_m EoL`. -/
def imbalance_reduces_to_eol {ctx : Nat} (I : PV1ImbalanceInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let M := I.chessplayerGraph I.needFlipForm
       glEoL M.sourcesSeq M.toGraph).toSearchProblem :=
  (imbalance_reduces_to_multiSourceEoL I).trans (multiSourceEoL_reduces_to_eol _)

/-- Embed any `PV1EndOfLineInstance` into `PV1ImbalanceInstance` with `degCap := zeroTerm` (`D = 1`). -/
def eolToImbalance {ctx : Nat} (G : PV1EndOfLineInstance ctx) : PV1ImbalanceInstance ctx where
  bound := G.bound
  degCap := zeroTerm
  predsRaw := seqSingletonTerm G.pred
  succsRaw := seqSingletonTerm G.succ

/-- Exact characterization of `eolToImbalance G` neighbor lists: length `1` precisely when
`hasOutForm` / `hasInForm` evaluates to `true` (and `u ≤ G.bound`), and `0` otherwise. -/
theorem eolToImbalance_norm_iff {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    {u : Nat} (huB : u ≤ evalTermPure ρ G.bound) :
    ((eolToImbalance G).normSuccsList ρ u).length =
      (if evalSharp (consEnv u ρ) G.hasOutForm then 1 else 0) ∧
    ((eolToImbalance G).normPredsList ρ u).length =
      (if evalSharp (consEnv u ρ) G.hasInForm then 1 else 0) := by
  have hraw : ∀ (t : PV1Term false (ctx + 1)) (x : Nat),
      rawAdjList G.bound zeroTerm (seqSingletonTerm t) ρ x =
        if evalTermPure (consEnv x ρ) t ≤ evalTermPure ρ G.bound ∧ evalTermPure (consEnv x ρ) t ≠ x then
          [evalTermPure (consEnv x ρ) t] else [] := fun t x => by
    dsimp only [rawAdjList]
    have hsi : evalSharp (consEnv x ρ) (isEncSeqForm (seqSingletonTerm t)) = true :=
      (evalSharp_isEncSeqForm_iff (consEnv x ρ) (seqSingletonTerm t)).mpr
        ⟨[evalTermPure (consEnv x ρ) t], evalTermPure_seqSingletonTerm (consEnv x ρ) t⟩
    simp only [hsi, ↓reduceIte, evalTermPure_seqSingletonTerm, decSeq_encSeq, evalTermPure_zeroTerm, bitLen_zero,
      List.filter_cons, List.filter_nil, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    split_ifs <;> simp [sortDedupNat, insSortedNat]
  have hS : (eolToImbalance G).normSuccsList ρ u =
      if evalSharp (consEnv u ρ) G.hasOutForm then [evalTermPure (consEnv u ρ) G.succ] else [] := by
    dsimp only [PV1ImbalanceInstance.normSuccsList, eolToImbalance]
    rw [hraw G.succ u]
    by_cases h1 : evalTermPure (consEnv u ρ) G.succ ≤ evalTermPure ρ G.bound ∧
        evalTermPure (consEnv u ρ) G.succ ≠ u
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)), List.filter_cons, List.filter_nil]
      rw [hraw G.pred (evalTermPure (consEnv u ρ) G.succ)]
      by_cases h2 : evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.succ) ρ) G.pred = u
      · have hO : evalSharp (consEnv u ρ) G.hasOutForm = true := (G.eval_hasOutForm_iff ρ u).mpr ⟨h1.2, h2⟩
        rw [h2]
        have huMem : u ∈ if u ≤ evalTermPure ρ G.bound ∧ u ≠ evalTermPure (consEnv u ρ) G.succ
            then [u] else [] := by
          split_ifs with hcond
          · exact List.mem_singleton.mpr rfl
          · exact absurd ⟨huB, h1.2.symm⟩ hcond
        simp only [hO, ↓reduceIte, decide_eq_true huMem]
      · have hnO : evalSharp (consEnv u ρ) G.hasOutForm = false :=
          Bool.eq_false_iff.mpr fun ho => h2 ((G.eval_hasOutForm_iff ρ u).mp ho).2
        have hnotMem : ¬ (u ∈ if evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.succ) ρ) G.pred ≤
            evalTermPure ρ G.bound ∧ evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.succ) ρ) G.pred ≠
            evalTermPure (consEnv u ρ) G.succ then
            [evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.succ) ρ) G.pred] else []) := by
          split_ifs
          · exact fun hm => h2 (List.mem_singleton.mp hm).symm
          · exact List.not_mem_nil
        simp only [hnO, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnotMem]
    · have hnO : evalSharp (consEnv u ρ) G.hasOutForm = false :=
        Bool.eq_false_iff.mpr fun ho => h1 ⟨G.eval_succ_le ρ u, ((G.eval_hasOutForm_iff ρ u).mp ho).1⟩
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (h1 hc))]
      simp only [hnO, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  have hP : (eolToImbalance G).normPredsList ρ u =
      if evalSharp (consEnv u ρ) G.hasInForm then [evalTermPure (consEnv u ρ) G.pred] else [] := by
    dsimp only [PV1ImbalanceInstance.normPredsList, eolToImbalance]
    rw [hraw G.pred u]
    by_cases h1 : evalTermPure (consEnv u ρ) G.pred ≤ evalTermPure ρ G.bound ∧
        evalTermPure (consEnv u ρ) G.pred ≠ u
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)), List.filter_cons, List.filter_nil]
      rw [hraw G.succ (evalTermPure (consEnv u ρ) G.pred)]
      by_cases h2 : evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.pred) ρ) G.succ = u
      · have hI : evalSharp (consEnv u ρ) G.hasInForm = true := (G.eval_hasInForm_iff ρ u).mpr ⟨h1.2, h2⟩
        rw [h2]
        have huMem : u ∈ if u ≤ evalTermPure ρ G.bound ∧ u ≠ evalTermPure (consEnv u ρ) G.pred
            then [u] else [] := by
          split_ifs with hcond
          · exact List.mem_singleton.mpr rfl
          · exact absurd ⟨huB, h1.2.symm⟩ hcond
        simp only [hI, ↓reduceIte, decide_eq_true huMem]
      · have hnI : evalSharp (consEnv u ρ) G.hasInForm = false :=
          Bool.eq_false_iff.mpr fun hi => h2 ((G.eval_hasInForm_iff ρ u).mp hi).2
        have hnotMem : ¬ (u ∈ if evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.pred) ρ) G.succ ≤
            evalTermPure ρ G.bound ∧ evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.pred) ρ) G.succ ≠
            evalTermPure (consEnv u ρ) G.pred then
            [evalTermPure (consEnv (evalTermPure (consEnv u ρ) G.pred) ρ) G.succ] else []) := by
          split_ifs
          · exact fun hm => h2 (List.mem_singleton.mp hm).symm
          · exact List.not_mem_nil
        simp only [hnI, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnotMem]
    · have hnI : evalSharp (consEnv u ρ) G.hasInForm = false :=
        Bool.eq_false_iff.mpr fun hi => h1 ⟨G.eval_pred_le ρ u, ((G.eval_hasInForm_iff ρ u).mp hi).1⟩
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (h1 hc))]
      simp only [hnI, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  rw [hS, hP]; constructor <;> split_ifs <;> rfl

/-- **Hollender–Goldberg `§3.4` (`eol_reduces_to_imbalance`):** `EoL ≤_m Imbalance`. -/
def eol_reduces_to_imbalance {ctx : Nat} (G : PV1EndOfLineInstance ctx) :
    ManyOneReduces G.toSearchProblem (eolToImbalance G).toSearchProblem where
  instMap i := .proj i
  witMap := (PV1Term.var (b := false) 0).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1ImbalanceInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_var, consEnv_zero]
    rcases hz with ⟨hzB, ⟨rfl, hpq⟩ | ⟨hz0, hpq⟩⟩
    · obtain ⟨hS, hP⟩ := eolToImbalance_norm_iff G ρ hzB
      rw [hS, hP] at hpq
      refine ⟨hzB, Or.inl ⟨rfl, ?_⟩⟩
      cases ho : evalSharp (consEnv 0 ρ) G.hasOutForm <;> cases hi : evalSharp (consEnv 0 ρ) G.hasInForm
      · exact Or.inl fun h => by rw [(G.eval_hasOutForm_iff ρ 0).mpr h] at ho; cases ho
      · exact Or.inr ((G.eval_hasInForm_iff ρ 0).mp hi)
      · simp [ho, hi] at hpq
      · exact Or.inr ((G.eval_hasInForm_iff ρ 0).mp hi)
    · obtain ⟨hS, hP⟩ := eolToImbalance_norm_iff G ρ hzB
      rw [hS, hP] at hpq
      refine ⟨hzB, Or.inr ⟨hz0, ?_⟩⟩
      cases hi : evalSharp (consEnv z ρ) G.hasInForm <;> cases ho : evalSharp (consEnv z ρ) G.hasOutForm
      · simp [hi, ho] at hpq
      · exact Or.inr ⟨(G.eval_hasOutForm_iff ρ z).mp ho, fun h => by
          rw [(G.eval_hasInForm_iff ρ z).mpr h] at hi; cases hi⟩
      · exact Or.inl ⟨(G.eval_hasInForm_iff ρ z).mp hi, fun h => by
          rw [(G.eval_hasOutForm_iff ρ z).mpr h] at ho; cases ho⟩
      · simp [hi, ho] at hpq

/-- Canonical `MS-Sink` problem attached to a `PV1ExcessInstance` via chessplayer splitting. -/
def PV1ExcessInstance.toChessplayerMSSink {ctx : Nat} (I : PV1ExcessInstance ctx) :
    PV1MultiSourceSinkInstance ctx :=
  let M := I.toImbalance.chessplayerGraph (.neg (.eq zeroTerm zeroTerm))
  ⟨M.bound, M.defaultSourceRaw, M.extraSourcesSeq, M.predRaw, M.succRaw⟩

/-- **Hollender–Goldberg `§3.4` (`excess_reduces_to_multiSourceSink` & `excess_reduces_to_sink`):**
`Excess ≤_m MS-Sink` via unflipped chessplayer splitting (`PQS ≤_m PPADS`). -/
def excess_reduces_to_multiSourceSink {ctx : Nat} (I : PV1ExcessInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toChessplayerMSSink.toSearchProblem where
  instMap i := .proj i
  witMap := (fstTerm (seqHeadTerm (.var 0))).toFunc
  sound ρ w hw := by
    let noFlip : PV1SharpFormula ctx := .neg (.eq zeroTerm zeroTerm)
    have hnf : evalSharp ρ noFlip = false := by simp [noFlip, evalSharp, evalTermPure_zeroTerm]
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1MultiSourceSinkInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1ExcessInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      evalTermPure_fstTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero]
    rcases hw with ⟨_, ss, xs, hss, rfl, hcase⟩
    obtain ⟨hO, hI, hss_el⟩ := I.toImbalance.chessplayer_sem noFlip ρ
    have hss_eq : evalTermPure ρ I.toChessplayerMSSink.sourcesSeq =
        evalTermPure ρ (I.toImbalance.chessplayerGraph noFlip).sourcesSeq := rfl
    rw [hss_eq] at hss
    have hG_eq : I.toChessplayerMSSink.toGraph = (I.toImbalance.chessplayerGraph noFlip).toGraph := rfl
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, _, hts⟩
    · simp only [encSeq, fstNat_seqConsNat]
      obtain ⟨j, rfl, hj⟩ := (hss_el ss hss s).mp hs
      rw [fstNat_pairNat]
      have hq_le_p : (I.toImbalance.normSuccsList ρ 0).length ≤
          (I.toImbalance.normPredsList ρ 0).length := by
        by_contra hlt
        have hlt' : (I.toImbalance.effPredsList noFlip ρ 0).length <
            (I.toImbalance.effSuccsList noFlip ρ 0).length := by
          simpa [PV1ImbalanceInstance.effPredsList, PV1ImbalanceInstance.effSuccsList, hnf] using Nat.lt_of_not_le hlt
        have hj_lt : j < (I.toImbalance.effSuccsList noFlip ρ 0).length := hj.elim (· ▸ hlt') (·.2)
        have hjp_ge : ¬ j < (I.toImbalance.effPredsList noFlip ρ 0).length := by
          rcases hj with rfl | ⟨hge, _⟩
          · exact Nat.lt_irrefl _
          · exact Nat.not_lt.mpr hge
        have hOut : (I.toImbalance.chessplayerGraph noFlip).toGraph.HasOut ρ (pairNat 0 j) :=
          (hO _).mpr (by simpa [fstNat_pairNat, sndNat_pairNat] using hj_lt)
        have hnIn : ¬ (I.toImbalance.chessplayerGraph noFlip).toGraph.HasIn ρ (pairNat 0 j) := fun hi => by
          have := ((hI _).mp hi).2.2; simp only [fstNat_pairNat, sndNat_pairNat] at this; exact hjp_ge this
        rw [hG_eq] at hbad
        exact hbad.elim (fun hno => hno hOut) hnIn
      exact ⟨Nat.zero_le _, Or.inl ⟨rfl, hq_le_p⟩⟩
    · cases xs with
      | nil =>
          obtain ⟨ss', hss', _, hne, _, _⟩ := (I.toImbalance.chessplayerGraph noFlip).sourcesSeq_spec ρ
          have heq := encSeq_injective (hss'.symm.trans hss); subst heq
          cases ss' with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
      | cons t _ =>
          simp only [encSeq, fstNat_seqConsNat]
          have ht := hts t List.mem_cons_self
          have htI : (I.toImbalance.chessplayerGraph noFlip).toGraph.HasIn ρ t := hG_eq ▸ ht.2.1
          have htO : ¬ (I.toImbalance.chessplayerGraph noFlip).toGraph.HasOut ρ t := fun h => ht.2.2 (hG_eq ▸ h)
          obtain ⟨he, hb, hp⟩ := (hI t).mp htI
          have hnq : ¬ sndNat t < (I.toImbalance.effSuccsList noFlip ρ (fstNat t)).length :=
            fun hq => htO ((hO t).mpr ⟨he, hb, hq⟩)
          have hlt : (I.toImbalance.normSuccsList ρ (fstNat t)).length <
              (I.toImbalance.normPredsList ρ (fstNat t)).length := by
            simp only [PV1ImbalanceInstance.effSuccsList, PV1ImbalanceInstance.effPredsList, hnf,
              Bool.false_eq_true, ↓reduceIte] at hp hnq; omega
          by_cases hz0 : fstNat t = 0
          · exact ⟨hb, Or.inl ⟨hz0, le_of_lt hlt⟩⟩
          · exact ⟨hb, Or.inr ⟨hz0, hlt⟩⟩

/-- **Hollender–Goldberg `§3.4` (`excess_reduces_to_sink`):** `Excess ≤_m Sink` (`PQS ⊆ PPADS`). -/
def excess_reduces_to_sink {ctx : Nat} (I : PV1ExcessInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let G := glEoL I.toChessplayerMSSink.sourcesSeq I.toChessplayerMSSink.toGraph
       PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem :=
  (excess_reduces_to_multiSourceSink I).trans (multiSourceSink_reduces_to_sink _)

/-- Canonical `Excess` embedding of a `PV1SinkInstance` via degree-1 `seqSingletonTerm` neighbors. -/
def sinkToExcess {ctx : Nat} (I : PV1SinkInstance ctx) : PV1ExcessInstance ctx where
  bound := I.bound
  degCap := zeroTerm
  predsRaw := seqSingletonTerm I.toGraph.pred
  succsRaw := seqSingletonTerm I.toGraph.succ

/-- **Hollender–Goldberg `§3.4` (`sink_reduces_to_excess`):** `Sink ≤_m Excess` (`PPADS ⊆ PQS`). -/
def sink_reduces_to_excess {ctx : Nat} (I : PV1SinkInstance ctx) :
    ManyOneReduces I.toSearchProblem (sinkToExcess I).toSearchProblem where
  instMap i := .proj i
  witMap := (PV1Term.var (b := false) 0).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1ExcessInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1SinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_var, consEnv_zero]
    have himb : (sinkToExcess I).toImbalance = eolToImbalance I.toGraph := rfl
    rcases hz with ⟨hzB, ⟨rfl, hqp⟩ | ⟨hz0, hqp⟩⟩
    · obtain ⟨hS, hP⟩ := eolToImbalance_norm_iff I.toGraph ρ hzB
      rw [himb, hS, hP] at hqp
      refine ⟨hzB, Or.inl ⟨rfl, ?_⟩⟩
      cases ho : evalSharp (consEnv 0 ρ) I.toGraph.hasOutForm <;> cases hi : evalSharp (consEnv 0 ρ) I.toGraph.hasInForm
      · exact Or.inl fun h => by rw [(I.toGraph.eval_hasOutForm_iff ρ 0).mpr h] at ho; cases ho
      · exact Or.inr ((I.toGraph.eval_hasInForm_iff ρ 0).mp hi)
      · simp [ho, hi] at hqp
      · exact Or.inr ((I.toGraph.eval_hasInForm_iff ρ 0).mp hi)
    · obtain ⟨hS, hP⟩ := eolToImbalance_norm_iff I.toGraph ρ hzB
      rw [himb, hS, hP] at hqp
      refine ⟨hzB, Or.inr ⟨hz0, ?_⟩⟩
      cases hi : evalSharp (consEnv z ρ) I.toGraph.hasInForm <;> cases ho : evalSharp (consEnv z ρ) I.toGraph.hasOutForm
      · simp [hi, ho] at hqp
      · simp [hi, ho] at hqp
      · exact ⟨(I.toGraph.eval_hasInForm_iff ρ z).mp hi, fun h => by
          rw [(I.toGraph.eval_hasOutForm_iff ρ z).mpr h] at ho; cases ho⟩
      · simp [hi, ho] at hqp

end PNP.MultiSourceSinkAndImbalanceCore
