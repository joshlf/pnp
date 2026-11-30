/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BinaryRatPolyWordCore

/-!
# Polynomial-Time Clocked Word Verifiers for Sherali–Adams (`saVerifier`) and Sum-of-Squares (`sosVerifier`)

This module constructs the deterministic polynomial-time (`CorePolyTimeFn` / clocked
`BinaryMachine`) Cook–Reckhow proof verifier over `SATCertificate.satWord` (`ClockedVerifierFor
coSatWord`) for static **Sherali–Adams (`saVerifier`)** atop `PNP.BinaryRatPolyWordCore` (with
the matching Sum-of-Squares verifier `sosVerifier` built atop this module in `PNP/SoSWordVerifier.lean`):

1. **Clocked Sherali–Adams Verifier (`saSystem`, `saVerifier`):**
   - Uses `[false]` on canonical CNFs (`isAlgCanonCNFW`, verifying explicit literal-multiplication
     chains for Sherali–Adams juntas and axiom-juntas) and `[true]` `dagResVerifier` fallback
     strictly off canonical CNFs (matching `CuttingPlanesVerifierCore` and `AlgebraicProofVerifiers`).
   - Establishes `saVerifier_accepts_cnf_sound` (`SAProof` extraction with `termCount ≤ pf.length`),
     bounded-degree `saVerifier_complete_cnf`, sparse negative-literal completeness
     `saVerifier_complete_cnf_negCount` (avoiding `2 ^ D` blowup when juntas have `O(1)` negated
     literals), and `junta_negCount_toMLPoly_bounds` for `SoS` compilation.

## References

- Ryan O'Donnell (2017), *SOS Is Not Obviously Automatizable, Even Approximately*, *ITCS 2017*,
  LIPIcs 67, 59:1–59:10 (`doi:10.4230/LIPIcs.ITCS.2017.59`).
- Susanna F. de Rezende, Mika Göös, Jakob Nordström, Toniann Pitassi, Robert Robere, and
  Dmitry Sokolov (`ECCC TR20-064` Rev #1, Nov 2020; *STOC 2021*).
- `cslib-frontier` (`SumOfSquares/{Basic,Pigeonhole,Positivstellensatz}.lean`, `#9425`
  `refutableInDegree_two_pigeonhole`) for complementary Lean 4 Sum-of-Squares formalization.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SAAndSoSWordVerifiers

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.AlgebraicF2PolyWordCore
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_cons intSum_nil)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.BinaryRatPolyWordCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 3: Clocked Sherali–Adams Verifier (`saSystem` and `saVerifier`) -/

/-- Check whether `ltW` is a canonical binary encoding `encodeLitW l` over `nW = unary n`. -/
def saCheckLitW (nW ltW : BWord) : Bool :=
  (unpairWord ltW).isSome &&
    ((fstWord ltW == [true]) || (fstWord ltW == [false])) &&
    isUnaryWordBool (sndWord ltW) && isUnaryWordBool nW &&
    decide ((sndWord ltW).length < nW.length)

private theorem core_saCheckLitW_of {fn fl : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hl : CorePolyTimeFn fl) :
    CorePolyTimeFn (fun x => [saCheckLitW (fn x) (fl x)]) :=
  (core_andW
    (core_andW
      (core_unpair_isSome_of hl)
      (core_orW (core_eq (core_fst_of hl) (core_const [true]))
        (core_eq (core_fst_of hl) (core_const [false]))))
    (core_unaryLT_of (core_snd_of hl) hn)).of_eq fun _ => by
    dsimp only [saCheckLitW]
    simp only [Bool.and_assoc]

private theorem saCheckLitW_iff {n : Nat} {ltW : BWord} :
    saCheckLitW (unary n) ltW = true ↔ ∃ l : Lit n, ltW = encodeLitW l := by
  constructor
  · intro h
    dsimp only [saCheckLitW] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hu, hsign⟩, hvU⟩, _⟩, hvlt⟩
    obtain ⟨v, hv⟩ := (isUnaryWordBool_iff (sndWord ltW)).mp hvU
    rw [hv, unary_length, unary_length] at hvlt
    have hlt_n : v < n := by omega
    have hpair := sa_pairWord_fst_snd_eq hu
    rcases hsign with ht | hf
    · refine ⟨⟨⟨v, hlt_n⟩, true⟩, ?_⟩
      dsimp only [encodeLitW]
      rw [← ht, ← hv, hpair]
    · refine ⟨⟨⟨v, hlt_n⟩, false⟩, ?_⟩
      dsimp only [encodeLitW]
      rw [← hf, ← hv, hpair]
  · rintro ⟨l, rfl⟩
    dsimp only [saCheckLitW, encodeLitW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, unary_length, l.var.isLt,
      and_true]
    have hl_u : isUnaryWordBool (unary l.var.val) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    have hn_u : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
    cases l.sign <;> simp [hl_u, hn_u]

/-- Check whether `lsW` is a canonical pair-list of `encodeLitW` literals over `nW = unary n`. -/
def saCheckLitListW (nW lsW : BWord) : Bool :=
  pairListAllW (fun ltW nw => saCheckLitW nw ltW) lsW nW

private theorem core_saCheckLitListW_of {fn fls : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hls : CorePolyTimeFn fls) :
    CorePolyTimeFn (fun x => [saCheckLitListW (fn x) (fls x)]) :=
  core_pairListAllW_of hls hn (core_saCheckLitW_of core_snd core_fst)

private theorem saCheckLitListW_iff {n : Nat} {lsW : BWord} :
    saCheckLitListW (unary n) lsW = true ↔
      ∃ ls : List (Lit n), lsW = encodePairList (ls.map encodeLitW) := by
  dsimp only [saCheckLitListW]
  constructor
  · intro h
    have h1 := h
    dsimp only [pairListAllW] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp h1.1
    have henc := decodePairList_sound hws
    rw [henc] at h ⊢
    rw [pairListAllW_encode, List.all_eq_true] at h
    clear h1 hws henc
    induction ws with
    | nil => exact ⟨[], rfl⟩
    | cons w rest ih =>
        obtain ⟨l, rfl⟩ := saCheckLitW_iff.mp (h w List.mem_cons_self)
        obtain ⟨ls, hls⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have hcons : encodePairList (encodeLitW l :: rest) =
            pairWord (encodeLitW l) (encodePairList rest) := rfl
        rw [hcons, hls]
        exact ⟨l :: ls, rfl⟩
  · rintro ⟨ls, rfl⟩
    rw [pairListAllW_encode, List.all_eq_true]
    intro ltW hlt
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
    exact saCheckLitW_iff.mpr ⟨l, rfl⟩

/-- Canonical binary rational word `pairWord (pairWord [false] w) [true]` encoding natural `w`. -/
private def encodeRatOfNatB (w : BWord) : BWord :=
  pairWord (pairWord [false] w) [true]

private theorem isCanonRatB_encodeRatOfNatB {w : BWord} (hw : isCanonNatB w = true) :
    isCanonRatB (encodeRatOfNatB w) = true := by
  dsimp only [isCanonRatB, encodeRatOfNatB, isCanonIntB]
  have h1u : isCanonNatB [true] = true := by decide
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
    hw, h1u, Bool.true_and, List.isEmpty_cons, Bool.not_false, Bool.and_true]
  cases he : w.isEmpty <;> simp [he]

private theorem decodeRatB_encodeRatOfNatB (w : BWord) :
    decodeRatB (encodeRatOfNatB w) = (decodeNatB w : ℚ) := by
  dsimp only [decodeRatB, encodeRatOfNatB, decodeIntB]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have hfalse : ([false] == [true]) = false := rfl
  have h1 : decodeNatB [true] = 1 := rfl
  simp [hfalse, h1]

private theorem sa_decodeNatB_pos_of_canon_ne {w : BWord} (hw : isCanonNatB w = true)
    (hne : w.isEmpty = false) : 0 < decodeNatB w := by
  have hne' : w ≠ [] := List.isEmpty_eq_false_iff.mp hne
  by_contra hle
  have h0 : decodeNatB w = 0 := by omega
  have heq := eq_of_isCanonNatB_decode_eq hw (isCanonNatB_encodeNatB 0)
    (h0.trans (decodeNatB_encodeNatB 0).symm)
  exact hne' (by simpa [encodeNatB] using heq)

private theorem ofMLPoly_listLitPoly_equiv {n : Nat} : ∀ (ls : List (Lit n)),
    (QMLPoly.ofMLPoly (JuntaTerm.mk ls).toMLPoly).Equiv
      (ls.foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n)) := by
  have hfold_gen : ∀ (xs : List (Lit n)),
      (QMLPoly.ofMLPoly ((dedupLits xs).foldr
          (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n))).Equiv
        ((dedupLits xs).foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n)) := by
    intro xs
    induction dedupLits xs with
    | nil =>
        simp only [List.foldr_nil]
        exact QMLPoly.ofMLPoly_one_equiv
    | cons l rest ih =>
        simp only [List.foldr_cons]
        refine (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _)).trans ?_
        refine (QMLPoly.ofMLPoly_mul_equiv _ _).trans ?_
        exact QMLPoly.equiv_mul (QMLPoly.Equiv.refl (QMLPoly.ofLit l)) ih
  have habsorb : ∀ {l : Lit n} {ys : List (Lit n)}, l ∈ ys →
      ((QMLPoly.ofLit l).mul
        (ys.foldr (fun x acc => (QMLPoly.ofLit x).mul acc) (QMLPoly.one n))).Equiv
        (ys.foldr (fun x acc => (QMLPoly.ofLit x).mul acc) (QMLPoly.one n)) := by
    intro l ys hy
    induction ys with
    | nil => cases hy
    | cons x rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hy with rfl | hrest
        · refine (QMLPoly.mul_assoc_equiv (QMLPoly.ofLit l) (QMLPoly.ofLit l) _).symm.trans ?_
          exact QMLPoly.equiv_mul (QMLPoly.ofLit_mul_self_equiv l) (QMLPoly.Equiv.refl _)
        · refine (QMLPoly.mul_assoc_equiv (QMLPoly.ofLit l) (QMLPoly.ofLit x) _).symm.trans ?_
          refine (QMLPoly.equiv_mul (QMLPoly.mul_comm_equiv _ _) (QMLPoly.Equiv.refl _)).trans ?_
          refine (QMLPoly.mul_assoc_equiv (QMLPoly.ofLit x) (QMLPoly.ofLit l) _).trans ?_
          exact QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) (ih hrest)
  have hsub_abs : ∀ {xs ys : List (Lit n)}, (∀ l ∈ xs, l ∈ ys) →
      ((xs.foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n)).mul
        (ys.foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n))).Equiv
        (ys.foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n)) := by
    intro xs ys hsub
    induction xs with
    | nil =>
        simp only [List.foldr_nil]
        exact QMLPoly.one_mul_equiv _
    | cons l rest ih =>
        simp only [List.foldr_cons]
        refine (QMLPoly.mul_assoc_equiv _ _ _).trans ?_
        refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
          (ih fun z hz => hsub z (List.mem_cons_of_mem _ hz))).trans ?_
        exact habsorb (hsub l List.mem_cons_self)
  intro ls
  have hdef : JuntaTerm.toMLPoly (JuntaTerm.mk ls) =
      (dedupLits ls).foldr (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n) := by
    unfold JuntaTerm.toMLPoly
    induction dedupLits ls with
    | nil => rfl
    | cons l rest ih =>
        change ((litPoly l).mul _).compress = ((litPoly l).mul _).compress
        rw [← ih]
  rw [hdef]
  refine (hfold_gen ls).trans ?_
  have h1 := hsub_abs (xs := dedupLits ls) (ys := ls) fun l hl => mem_dedupLits.mp hl
  have h2 := hsub_abs (xs := ls) (ys := dedupLits ls) fun l hl => mem_dedupLits.mpr hl
  exact h2.symm.trans ((QMLPoly.mul_comm_equiv _ _).trans h1)

private theorem foldl_ofLit_equiv_toMLPoly {n : Nat} (ls : List (Lit n)) (init : QMLPoly n) :
    (ls.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) init).Equiv
      (init.mul (QMLPoly.ofMLPoly (JuntaTerm.mk ls).toMLPoly)) := by
  have hfold : ∀ (xs : List (Lit n)) (q : QMLPoly n),
      (xs.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) q).Equiv
        (q.mul (xs.foldr (fun l acc => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n))) := by
    intro xs
    induction xs with
    | nil =>
        intro q
        simp only [List.foldl_nil, List.foldr_nil]
        exact (QMLPoly.mul_one_equiv q).symm
    | cons l rest ih =>
        intro q
        simp only [List.foldl_cons, List.foldr_cons]
        refine (ih ((QMLPoly.ofLit l).mul q)).trans ?_
        refine (QMLPoly.equiv_mul (QMLPoly.mul_comm_equiv _ _) (QMLPoly.Equiv.refl _)).trans ?_
        exact QMLPoly.mul_assoc_equiv _ _ _
  exact (hfold ls init).trans (QMLPoly.equiv_mul (QMLPoly.Equiv.refl init)
    (ofMLPoly_listLitPoly_equiv ls).symm)

private def saChainStepW (ltW st nW : BWord) : BWord :=
  let ok := fstWord st == [true]
  let curQ := fstWord (sndWord st)
  let remQs := sndWord (sndWord st)
  if ok && (unpairWord remQs).isSome then
    let nextQ := fstWord remQs
    let restQs := sndWord remQs
    let ok' := checkQPolyW nW nextQ && qPolyEqW nextQ (mulLitQPolyW ltW curQ)
    pairWord [ok'] (pairWord nextQ restQs)
  else
    pairWord [false] (pairWord [] [])

private theorem core_saChainStepW :
    CorePolyTimeFn (fun q => saChainStepW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have p_lit := core_fst
  have p_st := core_fst_of core_snd
  have p_nW := core_snd_of core_snd
  have p_curQ := core_fst_of (core_snd_of p_st)
  have p_remQs := core_snd_of (core_snd_of p_st)
  have p_nextQ := core_fst_of p_remQs
  have p_restQs := core_snd_of p_remQs
  have p_cond := core_andW
    (core_eq (core_fst_of p_st) (core_const [true]))
    (core_unpair_isSome_of p_remQs)
  have p_ok' := core_andW
    (core_checkQPolyW_of p_nW p_nextQ)
    (core_qPolyEqW_of p_nextQ (core_mulLitQPolyW_of p_lit p_curQ))
  have p_trueB := core_pair p_ok' (core_pair p_nextQ p_restQs)
  have p_falseB := core_const (pairWord [false] (pairWord [] []))
  exact (core_ite p_cond p_trueB p_falseB).of_eq fun q => by
    dsimp only [saChainStepW]
    cases ((fstWord (fstWord (sndWord q)) == [true]) &&
      (unpairWord (sndWord (sndWord (fstWord (sndWord q))))).isSome) <;> rfl

private theorem saChainStepW_stay_false (nW : BWord) :
    ∀ (xs : List BWord) (pl pr : BWord),
      fstWord (xs.foldl (fun st item => saChainStepW item st nW)
        (pairWord [false] (pairWord pl pr))) = [false] := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [fstWord_pairWord]
  | cons x rest ih =>
      intro pl pr
      simp only [List.foldl_cons, saChainStepW, fstWord_pairWord]
      have hf : ([false] == [true]) = false := rfl
      rw [hf, Bool.false_and]
      exact ih [] []

private def evalSAChainW (nW litsW qsW : BWord) : BWord :=
  pairListStateFoldl saChainStepW litsW
    (pairWord [true] (pairWord (constQPolyW (encodeRatB 1)) qsW)) nW

private theorem core_evalSAChainW_of {fn fls fqs : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hls : CorePolyTimeFn fls) (hqs : CorePolyTimeFn fqs) :
    CorePolyTimeFn (fun u => evalSAChainW (fn u) (fls u) (fqs u)) := by
  have p_init := core_pair (core_const [true]) (core_pair (core_const (constQPolyW (encodeRatB 1))) hqs)
  obtain ⟨Cq, Dq, hCq⟩ := core_out_len_bound hqs
  let K1 := (constQPolyW (encodeRatB 1)).length
  have hfold := core_pairListStateFoldl hls p_init
    (itemStep := fun item st u => saChainStepW item st (fn u))
    ((core_comp core_saChainStepW (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hn (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st _ => ∃ (b : Bool) (cQ rQs : BWord),
      st = pairWord [b] (pairWord cQ rQs) ∧
      (pairWord cQ rQs).length ≤ 2 * K1 + (fqs u).length + 2)
    (2 * K1 + Cq + 8) Dq
    (fun u => ⟨true, constQPolyW (encodeRatB 1), fqs u, rfl, by
      rw [pairWord_length]; dsimp only [K1]; omega⟩)
    (fun u st _ _ ⟨b, cQ, rQs, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, List.length_singleton]
      have h1 : 1 ≤ (u.length + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
      have hq_le := hCq u
      have h2K : 2 * K1 ≤ 2 * K1 * (u.length + 1) ^ Dq := Nat.le_mul_of_pos_right _ h1
      have hc : (2 * K1 + Cq + 8) * (u.length + 1) ^ Dq =
          2 * K1 * (u.length + 1) ^ Dq + Cq * (u.length + 1) ^ Dq + 8 * (u.length + 1) ^ Dq := by
        ring
      omega)
    (fun _ _ st _ _ _ _ ⟨b, cQ, rQs, hst, hle⟩ => by
      subst hst
      dsimp only [saChainStepW]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        refine ⟨_, fstWord rQs, sndWord rQs, rfl, ?_⟩
        rw [sa_pairWord_fst_snd_eq hc.2]
        rw [pairWord_length] at hle
        omega
      · exact ⟨false, [], [], rfl, by simp [pairWord_length]⟩)
  exact hfold.of_eq fun _ => pairListStateFoldl_congr fun _ _ => rfl

private theorem evalSAChainW_sound {n : Nat} {litsW qsW : BWord}
    (hls : saCheckLitListW (unary n) litsW = true)
    (hqs : (decodePairList qsW).isSome = true)
    (hok : fstWord (evalSAChainW (unary n) litsW qsW) = [true])
    (hemp : (sndWord (sndWord (evalSAChainW (unary n) litsW qsW))).isEmpty = true) :
    ∃ ls : List (Lit n),
      litsW = encodePairList (ls.map encodeLitW) ∧
      checkQPolyW (unary n) (fstWord (sndWord (evalSAChainW (unary n) litsW qsW))) = true ∧
      (decodeQPoly n (fstWord (sndWord (evalSAChainW (unary n) litsW qsW)))).Equiv
        (QMLPoly.ofMLPoly (JuntaTerm.mk ls).toMLPoly) := by
  obtain ⟨ls, rfl⟩ := saCheckLitListW_iff.mp hls
  obtain ⟨qs, hqs_dec⟩ := Option.isSome_iff_exists.mp hqs
  have hqs_enc := decodePairList_sound hqs_dec
  rw [hqs_enc] at hok hemp ⊢
  dsimp only [evalSAChainW] at hok hemp ⊢
  rw [pairListStateFoldl_encode] at hok hemp ⊢
  have hfold_cong : ∀ (xs : List (Lit n)) {a b : QMLPoly n}, a.Equiv b →
      (xs.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) a).Equiv
      (xs.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) b) := by
    intro xs
    induction xs with
    | nil => exact fun h => h
    | cons x rs ihr =>
        intro a b hab
        exact ihr (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hab)
  have hgen : ∀ (xs : List (Lit n)) (curQ : BWord) (hcQ : checkQPolyW (unary n) curQ = true)
      (remQs : List BWord),
      fstWord ((xs.map encodeLitW).foldl (fun st item => saChainStepW item st (unary n))
        (pairWord [true] (pairWord curQ (encodePairList remQs)))) = [true] →
      (sndWord (sndWord ((xs.map encodeLitW).foldl (fun st item => saChainStepW item st (unary n))
        (pairWord [true] (pairWord curQ (encodePairList remQs)))))).isEmpty = true →
      let outQ := fstWord (sndWord ((xs.map encodeLitW).foldl
        (fun st item => saChainStepW item st (unary n))
        (pairWord [true] (pairWord curQ (encodePairList remQs)))))
      checkQPolyW (unary n) outQ = true ∧
      (decodeQPoly n outQ).Equiv
        (xs.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) (decodeQPoly n curQ)) := by
    intro xs
    induction xs with
    | nil =>
        intro curQ hcQ _ _ _
        simp only [List.map_nil, List.foldl_nil, sndWord_pairWord, fstWord_pairWord]
        exact ⟨hcQ, QMLPoly.Equiv.refl _⟩
    | cons l rest ih =>
        intro curQ hcQ remQs hfold_ok hfold_emp
        simp only [List.map_cons, List.foldl_cons] at hfold_ok hfold_emp ⊢
        cases remQs with
        | nil =>
            have hstep_nil : saChainStepW (encodeLitW l)
                (pairWord [true] (pairWord curQ (encodePairList []))) (unary n) =
                pairWord [false] (pairWord [] []) := by
              simp [saChainStepW, encodePairList, unpairWord, parseUnary,
                fstWord_pairWord, sndWord_pairWord]
            rw [hstep_nil, saChainStepW_stay_false] at hfold_ok
            simp at hfold_ok
        | cons q1 qrest =>
            have hstep_cons : saChainStepW (encodeLitW l)
                (pairWord [true] (pairWord curQ (encodePairList (q1 :: qrest)))) (unary n) =
                pairWord
                  [checkQPolyW (unary n) q1 && qPolyEqW q1 (mulLitQPolyW (encodeLitW l) curQ)]
                  (pairWord q1 (encodePairList qrest)) := by
              simp [saChainStepW, encodePairList, fstWord_pairWord, sndWord_pairWord,
                unpairWord_pairWord]
            rw [hstep_cons] at hfold_ok hfold_emp ⊢
            cases hq1_ok : checkQPolyW (unary n) q1 && qPolyEqW q1 (mulLitQPolyW (encodeLitW l) curQ) with
            | false =>
                rw [hq1_ok] at hfold_ok
                rw [saChainStepW_stay_false] at hfold_ok
                simp at hfold_ok
            | true =>
                rw [hq1_ok] at hfold_ok hfold_emp
                obtain ⟨hq1_chk, hq1_eq⟩ := Bool.and_eq_true_iff.mp hq1_ok
                obtain ⟨hout_chk, hout_dec⟩ := ih q1 hq1_chk qrest hfold_ok hfold_emp
                refine ⟨hout_chk, hout_dec.trans ?_⟩
                have hml := mulLitQPolyW_spec l hcQ
                have hq1_eqv : (decodeQPoly n q1).Equiv ((QMLPoly.ofLit l).mul (decodeQPoly n curQ)) :=
                  ((qPolyEqW_iff hq1_chk hml.1).mp hq1_eq).trans hml.2
                exact hfold_cong rest hq1_eqv
  have hinit_chk : checkQPolyW (unary n) (constQPolyW (encodeRatB 1)) = true :=
    (constQPolyW_spec (n := n) (isCanonRatB_encodeRatB 1)).1
  obtain ⟨hout_chk, hout_dec⟩ := hgen ls (constQPolyW (encodeRatB 1)) hinit_chk qs hok hemp
  refine ⟨ls, rfl, hout_chk, ?_⟩
  refine hout_dec.trans ?_
  have hc1 := (constQPolyW_spec (n := n) (isCanonRatB_encodeRatB 1)).2
  rw [decodeRatB_encodeRatB] at hc1
  have hc1' : (decodeQPoly n (constQPolyW (encodeRatB 1))).Equiv (QMLPoly.one n) := by
    intro m; simpa [QMLPoly.coeff_const, QMLPoly.coeff_one] using hc1 m
  have hstep_init :
      (ls.foldl (fun acc l => (QMLPoly.ofLit l).mul acc)
        (decodeQPoly n (constQPolyW (encodeRatB 1)))).Equiv
      (ls.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) (QMLPoly.one n)) :=
    hfold_cong ls hc1'
  refine hstep_init.trans ((foldl_ofLit_equiv_toMLPoly ls (QMLPoly.one n)).trans ?_)
  exact QMLPoly.one_mul_equiv _

private def saTotalAbsCoeff {n : Nat} (p : MLPoly n) : Nat :=
  (p.terms.map fun mc => mc.2.natAbs).sum

private theorem sa_natAbs_intSum_le {α : Type} (xs : List α) (f : α → Int) :
    (intSum xs f).natAbs ≤ (xs.map fun x => (f x).natAbs).sum := by
  induction xs with
  | nil => simp [intSum]
  | cons x rest ih =>
      rw [intSum_cons, List.map_cons, List.sum_cons]
      have ht := Int.natAbs_add_le (f x) (intSum rest f)
      omega

private theorem sa_sum_ite_nodup {n : Nat} (ms : List (Monomial n)) (hnd : ms.Nodup)
    (a : Monomial n) (c : Nat) :
    (ms.map fun m => if a = m then c else 0).sum ≤ c := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
      obtain ⟨hm, hrest⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons]
      by_cases heq : a = m
      · subst heq
        have hzero : (rest.map fun x => if a = x then c else 0).sum = 0 :=
          List.sum_eq_zero fun z hz => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            have hne : a ≠ x := fun h => hm (h ▸ hx)
            simp [hne]
        simp [hzero]
      · simp [heq, ih hrest]

private theorem saTotalAbsCoeff_compress_le {n : Nat} (p : MLPoly n) :
    saTotalAbsCoeff p.compress ≤ saTotalAbsCoeff p := by
  dsimp only [saTotalAbsCoeff, MLPoly.compress]
  have hgen : ∀ (ms : List (Monomial n)), ms.Nodup →
      ((ms.filterMap fun m => let c := p.coeff m; if c = 0 then none else some (m, c)).map
        fun mc => mc.2.natAbs).sum ≤
      (p.terms.map fun mc => mc.2.natAbs).sum := by
    intro ms hnd
    have hle1 : ((ms.filterMap fun m => let c := p.coeff m; if c = 0 then none else some (m, c)).map
        fun mc => mc.2.natAbs).sum ≤ (ms.map fun m => (p.coeff m).natAbs).sum := by
      clear hnd
      let f : Monomial n → Option (Monomial n × Int) :=
        fun m => let c := p.coeff m; if c = 0 then none else some (m, c)
      change ((ms.filterMap f).map fun mc => mc.2.natAbs).sum ≤ (ms.map fun m => (p.coeff m).natAbs).sum
      induction ms with
      | nil => simp
      | cons m rest ih =>
          rw [List.filterMap_cons, List.map_cons, List.sum_cons]
          dsimp only [f]
          by_cases hc : p.coeff m = 0
          · simp only [hc, ↓reduceIte]
            exact le_trans ih (Nat.le_add_left _ _)
          · simp only [hc, ↓reduceIte, List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left ih _
    have hle2 : (ms.map fun m => (p.coeff m).natAbs).sum ≤
        (ms.map fun m => (p.terms.map fun mc => if mc.1 = m then mc.2.natAbs else 0).sum).sum := by
      have hterm : ∀ m : Monomial n,
          (p.coeff m).natAbs ≤ (p.terms.map fun mc => if mc.1 = m then mc.2.natAbs else 0).sum := by
        intro m
        dsimp only [MLPoly.coeff]
        have h1 := sa_natAbs_intSum_le p.terms (fun mc => if mc.1 = m then mc.2 else 0)
        refine le_trans h1 (le_of_eq ?_)
        congr 1; apply List.map_congr_left; intro mc _
        split_ifs <;> simp
      clear hle1 hnd
      induction ms with
      | nil => simp
      | cons m rest ihm =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm m) ihm
    have hswap : ∀ (ts : List (Monomial n × Int)),
        (ms.map fun m => (ts.map fun mc => if mc.1 = m then mc.2.natAbs else 0).sum).sum ≤
          (ts.map fun mc => mc.2.natAbs).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons mc rest ihr =>
          simp only [List.map_cons, List.sum_cons]
          have hadd : (ms.map fun m => (if mc.1 = m then mc.2.natAbs else 0) +
              (rest.map fun x => if x.1 = m then x.2.natAbs else 0).sum).sum =
              (ms.map fun m => if mc.1 = m then mc.2.natAbs else 0).sum +
              (ms.map fun m => (rest.map fun x => if x.1 = m then x.2.natAbs else 0).sum).sum := by
            clear ihr hnd hle1 hle2
            induction ms with
            | nil => simp
            | cons m rs ihm =>
                simp only [List.map_cons, List.sum_cons]
                rw [ihm]; omega
          rw [hadd]
          exact Nat.add_le_add (sa_sum_ite_nodup ms hnd mc.1 mc.2.natAbs) ihr
    exact le_trans hle1 (le_trans hle2 (hswap p.terms))
  exact hgen _ (nodup_dedupLits _)

private theorem natAbs_le_saTotalAbsCoeff {n : Nat} {p : MLPoly n} {mc : Monomial n × Int}
    (hmc : mc ∈ p.terms) : mc.2.natAbs ≤ saTotalAbsCoeff p := by
  dsimp only [saTotalAbsCoeff]
  have hgen : ∀ ts : List (Monomial n × Int), mc ∈ ts →
      mc.2.natAbs ≤ (ts.map fun x => x.2.natAbs).sum := by
    intro ts h
    induction ts with
    | nil => cases h
    | cons y ys ihy =>
        rcases List.mem_cons.mp h with rfl | hy
        · simp [List.map_cons, List.sum_cons]
        · have := ihy hy; simp [List.map_cons, List.sum_cons]; omega
  exact hgen p.terms hmc

private theorem saTotalAbsCoeff_lit_mul_compress_le {n : Nat} (l : Lit n) (p : MLPoly n) :
    saTotalAbsCoeff (((litPoly l).mul p).compress) ≤ 2 * saTotalAbsCoeff p := by
  refine le_trans (saTotalAbsCoeff_compress_le _) ?_
  dsimp only [saTotalAbsCoeff, MLPoly.mul]
  have hflat : ((litPoly l).terms.flatMap fun mc₁ => p.terms.map fun mc₂ =>
      (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)).map (fun mc => mc.2.natAbs) =
      (litPoly l).terms.flatMap fun mc₁ => p.terms.map fun mc₂ => mc₁.2.natAbs * mc₂.2.natAbs := by
    rw [List.map_flatMap]
    congr 1; funext mc₁
    rw [List.map_map]
    apply List.map_congr_left; intro mc₂ _
    exact Int.natAbs_mul _ _
  have hsum_flat : ∀ (xs : List (Monomial n × Int)) (g : Monomial n × Int → List Nat),
      (xs.flatMap g).sum = (xs.map fun mc => (g mc).sum).sum := by
    intro xs g
    induction xs with
    | nil => simp
    | cons a rs ihr => simp [List.flatMap_cons, List.sum_append, ihr]
  rw [hflat, hsum_flat]
  have hrow : ∀ (c : Nat) (ts : List (Monomial n × Int)),
      (ts.map fun mc₂ => c * mc₂.2.natAbs).sum = c * (ts.map fun mc => mc.2.natAbs).sum := by
    intro c ts
    induction ts with
    | nil => simp
    | cons mc rest ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have h1 : (((litPoly l).terms.map fun mc₁ =>
      (p.terms.map fun mc₂ => mc₁.2.natAbs * mc₂.2.natAbs).sum)).sum =
      ((litPoly l).terms.map fun mc₁ => mc₁.2.natAbs).sum * saTotalAbsCoeff p := by
    have hr : ((litPoly l).terms.map fun mc₁ =>
        (p.terms.map fun mc₂ => mc₁.2.natAbs * mc₂.2.natAbs).sum) =
        (litPoly l).terms.map fun mc₁ => mc₁.2.natAbs * saTotalAbsCoeff p := by
      apply List.map_congr_left; intro mc₁ _; exact hrow _ _
    rw [hr]
    induction (litPoly l).terms with
    | nil => simp
    | cons mc rest ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_mul]
  rw [h1]
  have hlit_abs : ((litPoly l).terms.map fun mc₁ => mc₁.2.natAbs).sum ≤ 2 := by
    rcases l with ⟨v, (_ | _)⟩ <;> simp [litPoly, MLPoly.var]
  exact Nat.mul_le_mul_right _ hlit_abs

private theorem sa_lit_mul_compress_terms_le {n : Nat} (l : Lit n) (p : MLPoly n) :
    (((litPoly l).mul p).compress).terms.length ≤ 2 * p.terms.length := by
  have h1 : (((litPoly l).mul p).compress).terms.length ≤ ((litPoly l).mul p).terms.length := by
    dsimp only [MLPoly.compress]
    let g : Monomial n → Option (Monomial n × Int) :=
      fun m => let c := ((litPoly l).mul p).coeff m; if c = 0 then none else some (m, c)
    have hf : ((dedupLits (((litPoly l).mul p).terms.map Prod.fst)).filterMap g).length ≤
        (dedupLits (((litPoly l).mul p).terms.map Prod.fst)).length := by
      induction dedupLits (((litPoly l).mul p).terms.map Prod.fst) with
      | nil => simp
      | cons m _ ih =>
          rw [List.filterMap_cons]
          dsimp only [g]
          by_cases hc : ((litPoly l).mul p).coeff m = 0
          · simp only [hc, ↓reduceIte]; exact Nat.le_trans ih (Nat.le_succ _)
          · simp only [hc, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
    have hd : (dedupLits (((litPoly l).mul p).terms.map Prod.fst)).length ≤
        (((litPoly l).mul p).terms.map Prod.fst).length := length_dedupLits_le _
    rw [List.length_map] at hd
    exact le_trans hf hd
  have hlit : (litPoly l).terms.length ≤ 2 := by
    rcases l with ⟨v, (_ | _)⟩ <;> simp [litPoly, MLPoly.var]
  have hmul : ((litPoly l).mul p).terms.length = (litPoly l).terms.length * p.terms.length := by
    simp [MLPoly.mul, List.length_flatMap, List.map_const', List.sum_replicate]
  exact le_trans h1 (by rw [hmul]; exact Nat.mul_le_mul_right _ hlit)

private def saBuildChain {n : Nat} : List (Lit n) → MLPoly n → List BWord
  | [], _ => []
  | l :: ls, curP =>
      let nextP := ((litPoly l).mul curP).compress
      encodeQPoly (QMLPoly.ofMLPoly nextP) :: saBuildChain ls nextP

private theorem saBuildChain_spec {n D : Nat} (ls : List (Lit n)) (k : Nat)
    (curP : MLPoly n)
    (hk : ls.length + k ≤ D)
    (hlen : curP.terms.length ≤ 2 ^ k)
    (habs : saTotalAbsCoeff curP ≤ 2 ^ k) :
    let qs := saBuildChain ls curP
    qs.length = ls.length ∧
    (∀ w ∈ qs, w.length ≤ 32 * 2 ^ D * (D + (n + 1) ^ 2 + 8)) ∧
    (ls.map encodeLitW).foldl (fun st item => saChainStepW item st (unary n))
      (pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly curP)) (encodePairList qs))) =
      pairWord [true] (pairWord
        (encodeQPoly (QMLPoly.ofMLPoly (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) curP)))
        (encodePairList [])) := by
  induction ls generalizing k curP with
  | nil =>
      simp only [saBuildChain, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.map_nil, List.foldl_nil, and_self]
  | cons l rest ih =>
      simp only [List.length_cons] at hk
      dsimp only [saBuildChain]
      set nextP := ((litPoly l).mul curP).compress
      have hk1 : k + 1 ≤ D := by omega
      have hpow_next : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlen_next : nextP.terms.length ≤ 2 ^ (k + 1) := by
        rw [← hpow_next]
        exact le_trans (sa_lit_mul_compress_terms_le l curP) (Nat.mul_le_mul_left 2 hlen)
      have habs_next : saTotalAbsCoeff nextP ≤ 2 ^ (k + 1) := by
        rw [← hpow_next]
        exact le_trans (saTotalAbsCoeff_lit_mul_compress_le l curP) (Nat.mul_le_mul_left 2 habs)
      obtain ⟨ih_len, ih_bd, ih_fold⟩ := ih (k + 1) nextP (by omega) hlen_next habs_next
      have hw_next : (encodeQPoly (QMLPoly.ofMLPoly nextP)).length ≤
          32 * 2 ^ D * (D + (n + 1) ^ 2 + 8) := by
        dsimp only [encodeQPoly, QMLPoly.ofMLPoly]
        set ts := (nextP.terms.map fun mc => (mc.1, (mc.2 : ℚ))).map
          fun mc => pairWord (encodeMonoW mc.1) (encodeRatB mc.2)
        have hts_len : ts.length ≤ 2 ^ D := by
          simp only [ts, List.length_map]
          exact le_trans hlen_next (Nat.pow_le_pow_right (by omega) hk1)
        have hlog0 : Nat.log2 0 = 0 := by decide
        have hlog1 : Nat.log2 1 = 0 := by decide
        have hlog2_mono : ∀ x y : Nat, x ≤ y → Nat.log2 x ≤ Nat.log2 y := by
          intro x y hxy
          induction y using Nat.strong_induction_on generalizing x with
          | _ y ihy =>
              by_cases hy2 : y < 2
              · cases x with
                | zero => rw [hlog0]; exact Nat.zero_le _
                | succ x' =>
                    cases x' with
                    | zero => rw [hlog1]; exact Nat.zero_le _
                    | succ _ => omega
              · cases x with
                | zero => rw [hlog0]; exact Nat.zero_le _
                | succ x' =>
                    cases x' with
                    | zero => rw [hlog1]; exact Nat.zero_le _
                    | succ x'' =>
                        rw [show Nat.log2 y = Nat.log2 (y / 2) + 1 by
                          rw [Nat.log2_def]; simp [show 2 ≤ y by omega],
                          show Nat.log2 (x'' + 2) = Nat.log2 ((x'' + 2) / 2) + 1 by
                            rw [Nat.log2_def]; simp [show 2 ≤ x'' + 2 by omega]]
                        exact Nat.succ_le_succ (ihy (y / 2) (Nat.div_lt_self (by omega) (by decide))
                          ((x'' + 2) / 2) (Nat.div_le_div_right hxy))
        have hlog2_pow2 : ∀ r : Nat, Nat.log2 (2 ^ r) ≤ r := by
          intro r
          induction r with
          | zero => simp [hlog1]
          | succ r ihr =>
              have hp2 : 2 ≤ 2 ^ (r + 1) := by
                have := Nat.one_le_pow r 2 (by decide)
                rw [Nat.pow_succ]; omega
              rw [Nat.log2_def]
              simp only [hp2, ↓reduceIte]
              have hdiv : 2 ^ (r + 1) / 2 = 2 ^ r := by rw [Nat.pow_succ]; simp
              rw [hdiv]; omega
        have hall_w : ∀ w ∈ ts, w.length ≤ 2 * (D + 4 * (n + 1) ^ 2 + 12) := by
          intro w hw
          obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hw
          obtain ⟨mc0, hmc0, rfl⟩ := List.mem_map.mp hmc
          have hmem_abs : mc0.2.natAbs ≤ saTotalAbsCoeff nextP := natAbs_le_saTotalAbsCoeff hmc0
          have hnat_le : mc0.2.natAbs ≤ 2 ^ D :=
            le_trans (le_trans hmem_abs habs_next) (Nat.pow_le_pow_right (by omega) hk1)
          have hlog_mc : Nat.log2 mc0.2.natAbs ≤ D :=
            le_trans (hlog2_mono _ _ hnat_le) (hlog2_pow2 D)
          have hmono := encodeMonoW_length_le mc0.1
          have hrat : (encodeRatB (mc0.2 : ℚ)).length ≤ 2 * D + 12 := by
            dsimp only [encodeRatB]
            rw [pairWord_length]
            have hqden : ((mc0.2 : ℚ)).den = 1 := Rat.den_intCast _
            have hqnum : ((mc0.2 : ℚ)).num = mc0.2 := Rat.num_intCast _
            rw [hqden, hqnum]
            have h1 := encodeIntB_length_le_log2 mc0.2
            have h2 : (encodeNatB 1).length ≤ 1 := by
              have hb := encodeNatB_length_le_log2 1; rw [hlog1] at hb; exact hb
            omega
          dsimp only
          rw [pairWord_length]
          omega
        have hsum_ts : (ts.map List.length).sum ≤
            2 ^ D * (2 * D + 8 * (n + 1) ^ 2 + 24) := by
          have hs1 : (ts.map List.length).sum ≤ ts.length * (2 * (D + 4 * (n + 1) ^ 2 + 12)) := by
            rw [← List.length_map List.length]
            exact List.sum_le_length_nsmul _ _ fun _ hw => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw; exact hall_w a ha
          have hts_mul : ts.length * (2 * (D + 4 * (n + 1) ^ 2 + 12)) ≤
              2 ^ D * (2 * (D + 4 * (n + 1) ^ 2 + 12)) := Nat.mul_le_mul_right _ hts_len
          exact (le_trans hs1 hts_mul).trans_eq (by ring)
        have henc := encodePairList_length_le ts
        have hsum3 : 3 * (ts.map List.length).sum + ts.length ≤
            2 ^ D * (6 * D + 24 * (n + 1) ^ 2 + 73) := by
          have hm3 : 3 * (ts.map List.length).sum ≤ 3 * (2 ^ D * (2 * D + 8 * (n + 1) ^ 2 + 24)) :=
            Nat.mul_le_mul_left 3 hsum_ts
          have hfin : 3 * (2 ^ D * (2 * D + 8 * (n + 1) ^ 2 + 24)) + 2 ^ D =
              2 ^ D * (6 * D + 24 * (n + 1) ^ 2 + 73) := by ring
          omega
        have hlin : 6 * D + 24 * (n + 1) ^ 2 + 73 ≤ 32 * (D + (n + 1) ^ 2 + 8) := by omega
        have hlin2 : 2 ^ D * (6 * D + 24 * (n + 1) ^ 2 + 73) ≤
            32 * 2 ^ D * (D + (n + 1) ^ 2 + 8) :=
          (Nat.mul_le_mul_left (2 ^ D) hlin).trans_eq (by ring)
        exact le_trans henc (le_trans hsum3 hlin2)
      refine ⟨by simp [ih_len], fun w hw => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hrest
        · exact hw_next
        · exact ih_bd w hrest
      · simp only [List.map_cons, List.foldl_cons]
        have hcons_enc : encodePairList (encodeQPoly (QMLPoly.ofMLPoly nextP) :: saBuildChain rest nextP) =
            pairWord (encodeQPoly (QMLPoly.ofMLPoly nextP)) (encodePairList (saBuildChain rest nextP)) := rfl
        have hstep1 : saChainStepW (encodeLitW l)
            (pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly curP))
              (encodePairList (encodeQPoly (QMLPoly.ofMLPoly nextP) :: saBuildChain rest nextP))))
            (unary n) =
            pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly nextP))
              (encodePairList (saBuildChain rest nextP))) := by
          rw [hcons_enc]
          dsimp only [saChainStepW]
          simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, unpairWord_pairWord,
            Option.isSome_some, Bool.and_self, ↓reduceIte, checkQPolyW_encodeQPoly, Bool.true_and]
          have hcur_chk := checkQPolyW_encodeQPoly (QMLPoly.ofMLPoly curP)
          have hnext_chk := checkQPolyW_encodeQPoly (QMLPoly.ofMLPoly nextP)
          have hml := mulLitQPolyW_spec l hcur_chk
          have heq : qPolyEqW (encodeQPoly (QMLPoly.ofMLPoly nextP))
              (mulLitQPolyW (encodeLitW l) (encodeQPoly (QMLPoly.ofMLPoly curP))) = true := by
            refine (qPolyEqW_iff hnext_chk hml.1).mpr ?_
            rw [decodeQPoly_encodeQPoly]
            refine (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _)).trans ?_
            refine (QMLPoly.ofMLPoly_mul_equiv _ _).trans ?_
            refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl (QMLPoly.ofLit l)) ?_).trans hml.2.symm
            rw [decodeQPoly_encodeQPoly]
            exact QMLPoly.Equiv.refl _
          rw [heq]
        rw [hstep1]
        exact ih_fold

/-- Evaluate one Sherali–Adams conical term entry against canonical CNF parameters
`(nW, cnfLenW, cnfRev)`. Tag `[false]` encodes a pure junta `(coeffW, litsW, chainW)`; tag `[true]`
encodes an axiom junta `(coeffW, jW, litsW, chainW)`. -/
def evalSAEntryW (nW cnfLenW cnfRev entryW : BWord) : BWord :=
  if !(unpairWord entryW).isSome then pairWord [false] []
  else if fstWord entryW == [false] then
    let body := sndWord entryW
    let coeffW := fstWord body
    let litsW := fstWord (sndWord body)
    let qsW := sndWord (sndWord body)
    if (unpairWord body).isSome && (unpairWord (sndWord body)).isSome &&
        isCanonNatB coeffW && saCheckLitListW nW litsW && decide (decodePairList qsW |>.isSome) then
      let ch := evalSAChainW nW litsW qsW
      if (fstWord ch == [true]) && (sndWord (sndWord ch)).isEmpty then
        pairWord [true] (scaleQPolyW (encodeRatOfNatB coeffW) (fstWord (sndWord ch)))
      else pairWord [false] []
    else pairWord [false] []
  else if fstWord entryW == [true] then
    let body := sndWord entryW
    let coeffW := fstWord body
    let rest := sndWord body
    let jW := fstWord rest
    let litsW := fstWord (sndWord rest)
    let qsW := sndWord (sndWord rest)
    if (unpairWord body).isSome && (unpairWord rest).isSome &&
        (unpairWord (sndWord rest)).isSome && isCanonNatB coeffW &&
        (isUnaryWordBool jW && isUnaryWordBool cnfLenW && decide (jW.length < cnfLenW.length)) &&
        saCheckLitListW nW litsW && decide (decodePairList qsW |>.isSome) then
      let ch := evalSAChainW nW litsW qsW
      if (fstWord ch == [true]) && (sndWord (sndWord ch)).isEmpty then
        let clW := getRevWord cnfLenW cnfRev jW
        pairWord [true]
          (scaleQPolyW (encodeRatOfNatB coeffW) (mulQPolyW (fstWord (sndWord ch)) (clauseQPolyW clW)))
      else pairWord [false] []
    else pairWord [false] []
  else pairWord [false] []

private theorem core_evalSAEntryW_of {fn fclen fcrev fentry : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hclen : CorePolyTimeFn fclen)
    (hcrev : CorePolyTimeFn fcrev) (hentry : CorePolyTimeFn fentry) :
    CorePolyTimeFn (fun u => evalSAEntryW (fn u) (fclen u) (fcrev u) (fentry u)) := by
  let p_body := core_snd_of hentry
  let p_coeff := core_fst_of p_body
  let p_snd := core_snd_of p_body
  let p_lits0 := core_fst_of p_snd
  let p_qs0 := core_snd_of p_snd
  let p_j := core_fst_of p_snd
  let p_lits1 := core_fst_of (core_snd_of p_snd)
  let p_qs1 := core_snd_of (core_snd_of p_snd)
  let p_ch0 := core_evalSAChainW_of hn p_lits0 p_qs0
  let p_ch1 := core_evalSAChainW_of hn p_lits1 p_qs1
  let p_coeffR := core_pair (core_pair (core_const [false]) p_coeff) (core_const [true])
  let p_cond0 := core_andW
    (core_andW (core_andW (core_unpair_isSome_of p_body) (core_unpair_isSome_of p_snd))
      (core_isCanonNatB_of p_coeff))
    (core_andW (core_saCheckLitListW_of hn p_lits0) (core_isPairList_of p_qs0))
  let p_ch0ok := core_andW (core_eq (core_fst_of p_ch0) (core_const [true]))
    (core_isNil_of (core_snd_of (core_snd_of p_ch0)))
  let p_out0 := core_pair (core_const [true])
    (core_scaleQPolyW_of p_coeffR (core_fst_of (core_snd_of p_ch0)))
  let p_cond1 := core_andW
    (core_andW
      (core_andW (core_unpair_isSome_of p_body) (core_unpair_isSome_of p_snd))
      (core_andW (core_unpair_isSome_of (core_snd_of p_snd)) (core_isCanonNatB_of p_coeff)))
    (core_andW (core_unaryLT_of p_j hclen)
      (core_andW (core_saCheckLitListW_of hn p_lits1) (core_isPairList_of p_qs1)))
  let p_ch1ok := core_andW (core_eq (core_fst_of p_ch1) (core_const [true]))
    (core_isNil_of (core_snd_of (core_snd_of p_ch1)))
  let p_cl := core_getRevWord_of hclen hcrev p_j
  let p_out1 := core_pair (core_const [true])
    (core_scaleQPolyW_of p_coeffR
      (core_mulQPolyW_of (core_fst_of (core_snd_of p_ch1)) (core_clauseQPolyW_of p_cl)))
  let p_fail := core_const (pairWord [false] [])
  let b0 := core_iteBool p_cond0 (core_iteBool p_ch0ok p_out0 p_fail) p_fail
  let b1 := core_iteBool p_cond1 (core_iteBool p_ch1ok p_out1 p_fail) p_fail
  let btag1 := core_iteBool (core_eq (core_fst_of hentry) (core_const [true])) b1 p_fail
  let btag0 := core_iteBool (core_eq (core_fst_of hentry) (core_const [false])) b0 btag1
  refine (core_iteBool (core_notW (core_unpair_isSome_of hentry)) p_fail btag0).of_eq fun u => ?_
  dsimp only [evalSAEntryW, encodeRatOfNatB, p_fail, btag0, btag1, b0, b1,
    p_cond0, p_ch0ok, p_out0, p_cond1, p_ch1ok, p_out1, p_cl, p_coeffR, p_ch0, p_ch1,
    p_lits0, p_qs0, p_j, p_lits1, p_qs1, p_snd, p_coeff, p_body]
  simp only [Bool.and_assoc]

private theorem evalSAEntryW_sound {n : Nat} (cnf : CNF n) {entryW : BWord}
    (hok : fstWord (evalSAEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW) = [true]) :
    let qW := sndWord (evalSAEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW)
    checkQPolyW (unary n) qW = true ∧
    ((∃ (h : SAJuntaTerm n),
      (decodeQPoly n qW).Equiv (QMLPoly.ofMLPoly (h.junta.toMLPoly.scale h.coeff))) ∨
    (∃ (t : SAAxiomTerm n), t.clause ∈ cnf ∧
      (decodeQPoly n qW).Equiv
        (QMLPoly.ofMLPoly ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff)))) := by
  dsimp only [evalSAEntryW] at hok ⊢
  cases hu0 : (unpairWord entryW).isSome
  · rw [hu0] at hok; simp [fstWord_pairWord] at hok
  · rw [hu0] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases ht0 : (fstWord entryW == [false])
    · rw [ht0] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases ht1 : (fstWord entryW == [true])
      · rw [ht1] at hok; simp [fstWord_pairWord] at hok
      · rw [ht1] at hok
        simp only [↓reduceIte] at hok ⊢
        cases hc1 : ((unpairWord (sndWord entryW)).isSome &&
            (unpairWord (sndWord (sndWord entryW))).isSome &&
            (unpairWord (sndWord (sndWord (sndWord entryW)))).isSome &&
            isCanonNatB (fstWord (sndWord entryW)) &&
            (isUnaryWordBool (fstWord (sndWord (sndWord entryW))) &&
              isUnaryWordBool (unary cnf.length) &&
              decide ((fstWord (sndWord (sndWord entryW))).length < (unary cnf.length).length)) &&
            saCheckLitListW (unary n) (fstWord (sndWord (sndWord (sndWord entryW)))) &&
            decide ((decodePairList (sndWord (sndWord (sndWord (sndWord entryW))))).isSome))
        · rw [hc1] at hok; simp [fstWord_pairWord] at hok
        · rw [hc1] at hok
          simp only [↓reduceIte] at hok ⊢
          cases hch1 : ((fstWord (evalSAChainW (unary n)
              (fstWord (sndWord (sndWord (sndWord entryW))))
              (sndWord (sndWord (sndWord (sndWord entryW))))) == [true]) &&
              (sndWord (sndWord (evalSAChainW (unary n)
                (fstWord (sndWord (sndWord (sndWord entryW))))
                (sndWord (sndWord (sndWord (sndWord entryW))))))).isEmpty)
          · rw [hch1] at hok; simp [fstWord_pairWord] at hok
          · rw [hch1] at hok
            simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hok ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            simp only [Bool.and_eq_true, beq_iff_eq] at hch1
            have hcoeff : isCanonNatB (fstWord (sndWord entryW)) = true := hc1.1.1.1.2
            have hjU : isUnaryWordBool (fstWord (sndWord (sndWord entryW))) = true := hc1.1.1.2.1.1
            have hjlt : (fstWord (sndWord (sndWord entryW))).length < (unary cnf.length).length :=
              hc1.1.1.2.2
            have hlits : saCheckLitListW (unary n) (fstWord (sndWord (sndWord (sndWord entryW)))) =
                true := hc1.1.2
            have hqs : (decodePairList (sndWord (sndWord (sndWord (sndWord entryW))))).isSome =
                true := hc1.2
            obtain ⟨j, hjW⟩ := (isUnaryWordBool_iff (fstWord (sndWord (sndWord entryW)))).mp hjU
            rw [hjW, unary_length, unary_length] at hjlt
            have hj_lt : j < cnf.length := by omega
            obtain ⟨ls, _, hout_chk, hout_dec⟩ := evalSAChainW_sound hlits hqs hch1.1 hch1.2
            have hget_cl : getRevWord (unary cnf.length)
                (encodePairList (cnf.map encodeClauseW).reverse)
                (fstWord (sndWord (sndWord entryW))) = encodeClauseW cnf[j] := by
              have hlm : cnf.length = (cnf.map encodeClauseW).length := (List.length_map _).symm
              rw [hjW, hlm, getRevWord_eq (by simp [hj_lt]), List.getElem_map]
            have hcl := clauseQPolyW_spec cnf[j]
            have hclW : checkQPolyW (unary n) (clauseQPolyW (getRevWord (unary cnf.length)
                (encodePairList (cnf.map encodeClauseW).reverse)
                (fstWord (sndWord (sndWord entryW))))) = true := by
              rw [hget_cl]; exact hcl.1
            have hmul := mulQPolyW_spec hout_chk hclW
            have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB hcoeff) hmul.1
            refine ⟨hsc.1, Or.inr ⟨⟨decodeNatB (fstWord (sndWord entryW)), JuntaTerm.mk ls, cnf[j]⟩,
              List.getElem_mem hj_lt, ?_⟩⟩
            refine hsc.2.trans ?_
            rw [decodeRatB_encodeRatOfNatB]
            refine (QMLPoly.equiv_scale (decodeNatB (fstWord (sndWord entryW)) : ℚ)
              (hmul.2.trans (QMLPoly.equiv_mul hout_dec (by rw [hget_cl]; exact hcl.2)))).trans ?_
            intro m
            have hofmul := QMLPoly.ofMLPoly_mul_equiv (JuntaTerm.mk ls).toMLPoly (clausePoly cnf[j]) m
            dsimp only [QMLPoly.ofClause]
            simp only [QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_scale,
              Int.cast_mul, Int.cast_natCast] at hofmul ⊢
            rw [← hofmul]
    · rw [ht0] at hok
      simp only [↓reduceIte] at hok ⊢
      cases hc0 : ((unpairWord (sndWord entryW)).isSome &&
          (unpairWord (sndWord (sndWord entryW))).isSome &&
          isCanonNatB (fstWord (sndWord entryW)) &&
          saCheckLitListW (unary n) (fstWord (sndWord (sndWord entryW))) &&
          decide ((decodePairList (sndWord (sndWord (sndWord entryW)))).isSome))
      · rw [hc0] at hok; simp [fstWord_pairWord] at hok
      · rw [hc0] at hok
        simp only [↓reduceIte] at hok ⊢
        cases hch0 : ((fstWord (evalSAChainW (unary n)
            (fstWord (sndWord (sndWord entryW)))
            (sndWord (sndWord (sndWord entryW)))) == [true]) &&
            (sndWord (sndWord (evalSAChainW (unary n)
              (fstWord (sndWord (sndWord entryW)))
              (sndWord (sndWord (sndWord entryW)))))).isEmpty)
        · rw [hch0] at hok; simp [fstWord_pairWord] at hok
        · rw [hch0] at hok
          simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hok ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc0 hch0
          rcases hc0 with ⟨⟨⟨⟨_, _⟩, hcoeff⟩, hlits⟩, hqs⟩
          obtain ⟨ls, _, hout_chk, hout_dec⟩ := evalSAChainW_sound hlits hqs hch0.1 hch0.2
          have hcRat := isCanonRatB_encodeRatOfNatB hcoeff
          have hsc := scaleQPolyW_spec hcRat hout_chk
          refine ⟨hsc.1, Or.inl ⟨⟨decodeNatB (fstWord (sndWord entryW)), JuntaTerm.mk ls⟩, ?_⟩⟩
          refine hsc.2.trans ?_
          rw [decodeRatB_encodeRatOfNatB]
          refine (QMLPoly.equiv_scale _ hout_dec).trans ?_
          intro m
          simp only [QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_scale,
            Int.cast_mul, Int.cast_natCast]

private theorem core_entriesFold_generic
    {fn fcnf fentries : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hentries : CorePolyTimeFn fentries)
    {evalFn : BWord → BWord → BWord → BWord → BWord}
    (heval : CorePolyTimeFn (fun q =>
      evalFn (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (sndWord (sndWord (sndWord q))))) :
    CorePolyTimeFn (fun u =>
      pairListStateFoldl
        (fun entryW st ctx =>
          let res := evalFn (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
          let ok := (fstWord st == [true]) && (fstWord res == [true])
          pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else []))
        (fentries u) (pairWord [true] [])
        (pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u))))) := by
  let foldStep : BWord → BWord → BWord → BWord := fun entryW st ctx =>
    let res := evalFn (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
    let ok := (fstWord st == [true]) && (fstWord res == [true])
    pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else [])
  have hstep : CorePolyTimeFn
      (fun q => foldStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have p_ent := core_fst
    have p_st := core_fst_of core_snd
    have p_ctx := core_snd_of core_snd
    have p_res := core_comp heval
      (core_pair (core_fst_of p_ctx)
        (core_pair (core_fst_of (core_snd_of p_ctx)) (core_pair (core_snd_of (core_snd_of p_ctx)) p_ent)))
    have p_ok := core_andW
      (core_eq (core_fst_of p_st) (core_const [true]))
      (core_eq (core_fst_of p_res) (core_const [true]))
    have p_sum := core_ite p_ok
      (core_pairListConcatW_of (core_snd_of p_st) (core_snd_of p_res))
      (core_const [])
    exact (core_pair p_ok p_sum).of_eq fun q => by
      dsimp only [foldStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases ((fstWord (fstWord (sndWord q)) == [true]) &&
        (fstWord (evalFn (fstWord (sndWord (sndWord q)))
          (fstWord (sndWord (sndWord (sndWord q))))
          (sndWord (sndWord (sndWord (sndWord q)))) (fstWord q)) == [true])) <;> rfl
  let ctxFn : BWord → BWord := fun u =>
    pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)))
  have p_ctx : CorePolyTimeFn ctxFn :=
    core_pair hn (core_pair (core_pairListLenW_of hcnf) (core_pairListReverseW_of hcnf))
  obtain ⟨Ce, De, hCe⟩ := core_out_len_bound heval
  obtain ⟨Cc, Dc, hCc⟩ := core_out_len_bound (core_pair p_ctx hentries)
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hentries
  let Din := max Dc 1
  let Cin := Cc + 1
  let Dw := Din * De + 1
  let Cw := Ce * Cin ^ De + 4
  let Ctot := Cw * Cf + 4
  let Dtot := Dw + Df
  have hw_bound : ∀ u item, item.length ≤ (fentries u).length →
      (evalFn (fn u) (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)) item).length + 4 ≤
        Cw * (u.length + 1) ^ Dw := by
    intro u item hitem
    have h1_u : 1 ≤ (u.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
    have hpc := hCc u
    rw [pairWord_length] at hpc
    have hctx_le : (ctxFn u).length + item.length ≤ Cc * (u.length + 1) ^ Dc := by
      have : (pairWord (ctxFn u) (fentries u)).length =
          2 * (ctxFn u).length + (fentries u).length + 1 := pairWord_length _ _
      omega
    have harg_le : (pairWord (fn u) (pairWord (pairListLenW (fcnf u))
        (pairWord (pairListReverseW (fcnf u)) item))).length + 1 ≤
        Cin * (u.length + 1) ^ Din := by
      have hle_ctx : (ctxFn u).length = 2 * (fn u).length +
          (2 * (pairListLenW (fcnf u)).length + (pairListReverseW (fcnf u)).length + 1) + 1 := by
        dsimp only [ctxFn]; simp [pairWord_length]
      have harg_eq : (pairWord (fn u) (pairWord (pairListLenW (fcnf u))
          (pairWord (pairListReverseW (fcnf u)) item))).length =
          2 * (fn u).length + (2 * (pairListLenW (fcnf u)).length +
            (2 * (pairListReverseW (fcnf u)).length + item.length + 1) + 1) + 1 := by
        simp [pairWord_length]
      have hpc2 : Cc * (u.length + 1) ^ Dc ≤ Cc * (u.length + 1) ^ Din :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dc 1))
      have hring : Cin * (u.length + 1) ^ Din =
          Cc * (u.length + 1) ^ Din + 1 * (u.length + 1) ^ Din := by
        dsimp only [Cin]; rw [Nat.add_mul]
      omega
    have hpow := Nat.pow_le_pow_left harg_le De
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have he_bd := le_trans (hCe (pairWord (fn u) (pairWord (pairListLenW (fcnf u))
      (pairWord (pairListReverseW (fcnf u)) item)))) (Nat.mul_le_mul_left Ce hpow)
    simp only [fstWord_pairWord, sndWord_pairWord] at he_bd
    have h1_w : 1 ≤ (u.length + 1) ^ Dw := Nat.pow_pos (Nat.succ_pos _)
    have hpow_w : (u.length + 1) ^ (Din * De) ≤ (u.length + 1) ^ Dw :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have he_bd' : (evalFn (fn u) (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)) item).length ≤
        Ce * Cin ^ De * (u.length + 1) ^ Dw := by
      have := Nat.mul_le_mul_left (Ce * Cin ^ De) hpow_w
      rw [← Nat.mul_assoc] at he_bd
      exact le_trans he_bd this
    dsimp only [Cw]
    rw [Nat.add_mul]
    omega
  let W : BWord → Nat := fun u => Cw * (u.length + 1) ^ Dw
  have hfold := core_pairListStateFoldl hentries (core_const (pairWord [true] []))
    (itemStep := fun item st u => foldStep item st (ctxFn u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp p_ctx (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st remLen => ∃ (ok : Bool) (sumW : BWord),
      st = pairWord [ok] sumW ∧
      sumW.length + W u * remLen ≤ W u * (fentries u).length)
    Ctot Dtot
    (fun _ => ⟨true, [], rfl, by simp⟩)
    (fun u st remLen _ ⟨ok, sumW, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, List.length_singleton]
      have hf := hCf u
      have h1_d : 1 ≤ (u.length + 1) ^ Dtot := Nat.pow_pos (Nat.succ_pos _)
      have hmul : W u * (fentries u).length ≤ (Cw * Cf) * (u.length + 1) ^ Dtot := by
        dsimp only [W, Dtot]
        calc Cw * (u.length + 1) ^ Dw * (fentries u).length
            ≤ Cw * (u.length + 1) ^ Dw * (Cf * (u.length + 1) ^ Df) :=
              Nat.mul_le_mul_left _ hf
          _ = Cw * Cf * ((u.length + 1) ^ Dw * (u.length + 1) ^ Df) := by ring
          _ = Cw * Cf * (u.length + 1) ^ (Dw + Df) := by rw [← Nat.pow_add]
      dsimp only [Ctot]
      rw [Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt hrem ⟨ok, sumW, hst, hle⟩ => by
      subst hst
      dsimp only [foldStep, ctxFn]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with hok
      · rw [hok]
        refine ⟨true, _, rfl, ?_⟩
        have hc := pairListConcatW_length_le sumW
          (sndWord (evalFn (fn u) (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)) item))
        have hsnd := sndWord_length_le
          (evalFn (fn u) (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)) item)
        have hw := hw_bound u item (by omega)
        have hdiff : 1 ≤ remLen - remNext := by omega
        have hW_mul : W u ≤ W u * (remLen - remNext) := Nat.le_mul_of_pos_right _ hdiff
        have hsplit : W u * remLen = W u * (remLen - remNext) + W u * remNext := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        dsimp only [W] at hle hW_mul hsplit ⊢
        omega
      · have hf : (([ok] == [true]) &&
            (fstWord (evalFn (fn u) (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)) item) == [true])) =
            false := Bool.eq_false_iff.mpr hok
        rw [hf]
        refine ⟨false, [], rfl, ?_⟩
        simp only [List.length_nil, Nat.zero_add]
        exact Nat.mul_le_mul_left _ (by omega))
  exact hfold.of_eq fun _ => pairListStateFoldl_congr fun _ _ => rfl

/-- Check a Sherali–Adams proof body word `pfBodyW = pairWord denomW entriesW` against
`nW = unary n` and `cnfW = encodeCNFW cnf`. -/
def checkSAEntriesW (nW cnfW pfBodyW : BWord) : Bool :=
  let denomW := fstWord pfBodyW
  let entriesW := sndWord pfBodyW
  let ctx := pairWord nW (pairWord (pairListLenW cnfW) (pairListReverseW cnfW))
  let outSt := pairListStateFoldl
    (fun entryW st ctx =>
      let res := evalSAEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
      let ok := (fstWord st == [true]) && (fstWord res == [true])
      pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else []))
    entriesW (pairWord [true] []) ctx
  (unpairWord pfBodyW).isSome && isCanonNatB denomW && !denomW.isEmpty &&
    decide (decodePairList entriesW |>.isSome) && (fstWord outSt == [true]) &&
    qPolyEqW (sndWord outSt) (constQPolyW (negRatB (encodeRatOfNatB denomW)))

private theorem core_checkSAEntriesW {fn fcnf fbody : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hbody : CorePolyTimeFn fbody) :
    CorePolyTimeFn (fun u => [checkSAEntriesW (fn u) (fcnf u) (fbody u)]) := by
  have p_den := core_fst_of hbody
  have p_ent := core_snd_of hbody
  have hev_fn : CorePolyTimeFn (fun q =>
      evalSAEntryW (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (sndWord (sndWord (sndWord q)))) :=
    core_evalSAEntryW_of core_fst (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      (core_snd_of (core_snd_of core_snd))
  have hfold := core_entriesFold_generic hn hcnf p_ent hev_fn
  have p_den_ok := core_andW (core_andW (core_unpair_isSome_of hbody) (core_isCanonNatB_of p_den))
    (core_notW (core_isNil_of p_den))
  have p_ent_ok := core_andW (core_isPairList_of p_ent)
    (core_eq (core_fst_of hfold) (core_const [true]))
  have p_tgt := core_constQPolyW_of (core_negRatB_of
    (core_pair (core_pair (core_const [false]) p_den) (core_const [true])))
  have p_eq := core_qPolyEqW_of (core_snd_of hfold) p_tgt
  exact (core_andW (core_andW p_den_ok p_ent_ok) p_eq).of_eq fun u => by
    dsimp only [checkSAEntriesW, encodeRatOfNatB]
    simp only [Bool.and_assoc]

private theorem checkSAEntriesW_sound {n : Nat} (cnf : CNF n) {pfBodyW : BWord}
    (h : checkSAEntriesW (unary n) (encodeCNFW cnf) pfBodyW = true) :
    ∃ π : SAProof cnf, π.termCount ≤ pfBodyW.length := by
  dsimp only [checkSAEntriesW] at h
  rw [Bool.and_eq_true] at h; rcases h with ⟨h, hpoly_eq⟩
  rw [Bool.and_eq_true] at h; rcases h with ⟨h, hfold_ok⟩
  rw [Bool.and_eq_true] at h; rcases h with ⟨h, hent_ok⟩
  rw [Bool.and_eq_true] at h; rcases h with ⟨h, hden_ne⟩
  rw [Bool.and_eq_true] at h; rcases h with ⟨_, hden_c⟩
  rw [Bool.not_eq_true'] at hden_ne
  rw [decide_eq_true_eq] at hent_ok
  rw [beq_iff_eq] at hfold_ok
  obtain ⟨entries, hent_dec⟩ := Option.isSome_iff_exists.mp hent_ok
  have hent_enc := decodePairList_sound hent_dec
  let ctx := pairWord (unary n)
    (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))
  have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
    simp [encodeCNFW, pairListLenW_encode]
  have hctx_rev : pairListReverseW (encodeCNFW cnf) =
      encodePairList (cnf.map encodeClauseW).reverse := by
    simp [encodeCNFW, pairListReverseW_encode]
  let stepFn : BWord → BWord → BWord → BWord := fun entryW st ctx =>
    let res := evalSAEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
    let ok := (fstWord st == [true]) && (fstWord res == [true])
    pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else [])
  have hstay : ∀ (xs : List BWord) (w : BWord),
      fstWord (xs.foldl (fun st item => stepFn item st ctx) (pairWord [false] w)) = [false] := by
    intro xs
    induction xs with
    | nil => intro w; simp [fstWord_pairWord]
    | cons x rest ih =>
        intro w
        simp only [List.foldl_cons]
        have hf : stepFn x (pairWord [false] w) ctx = pairWord [false] [] := by
          dsimp only [stepFn]; simp [fstWord_pairWord]
        rw [hf]; exact ih []
  have hloop : ∀ (xs : List BWord) (accW : BWord),
      checkQPolyW (unary n) accW = true →
      fstWord (xs.foldl (fun st item => stepFn item st ctx) (pairWord [true] accW)) = [true] →
      ∃ (axT : List (SAAxiomTerm n)) (juT : List (SAJuntaTerm n)) (outW : BWord),
        sndWord (xs.foldl (fun st item => stepFn item st ctx) (pairWord [true] accW)) = outW ∧
        checkQPolyW (unary n) outW = true ∧
        axT.all (fun t => decide (t.clause ∈ cnf)) = true ∧
        axT.length + juT.length ≤ xs.length ∧
        (decodeQPoly n outW).Equiv
          ((decodeQPoly n accW).add (QMLPoly.ofMLPoly (saCombPoly axT juT))) := by
    intro xs
    induction xs with
    | nil =>
        intro accW hcAcc _
        refine ⟨[], [], accW, by simp [sndWord_pairWord], hcAcc, rfl, by simp, ?_⟩
        intro m
        simp [saCombPoly, QMLPoly.coeff_add, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero]
    | cons ent rest ih =>
        intro accW hcAcc hfold
        simp only [List.foldl_cons] at hfold ⊢
        have hstep_def : stepFn ent (pairWord [true] accW) ctx =
            let res := evalSAEntryW (unary n) (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse) ent
            let ok := fstWord res == [true]
            pairWord [ok] (if ok then pairListConcatW accW (sndWord res) else []) := by
          dsimp only [stepFn, ctx]
          simp [fstWord_pairWord, sndWord_pairWord, hctx_len, hctx_rev]
        rw [hstep_def] at hfold ⊢
        set res := evalSAEntryW (unary n) (unary cnf.length)
          (encodePairList (cnf.map encodeClauseW).reverse) ent
        cases hok : (fstWord res == [true]) with
        | false =>
            simp only [hok, Bool.false_eq_true, ↓reduceIte] at hfold
            rw [hstay] at hfold; simp at hfold
        | true =>
            simp only [hok, ↓reduceIte] at hfold ⊢
            have hfst_res : fstWord res = [true] := beq_iff_eq.mp hok
            obtain ⟨hqw_chk, hent_dec_or⟩ := evalSAEntryW_sound cnf hfst_res
            obtain ⟨ts_acc, hts_acc, hacc_ts⟩ := checkQPolyW_iff.mp hcAcc
            obtain ⟨ts_res, hts_res, hres_ts⟩ := checkQPolyW_iff.mp hqw_chk
            have hcat_chk : checkQPolyW (unary n) (pairListConcatW accW (sndWord res)) = true := by
              rw [hts_acc, hts_res, pairListConcatW_encode]
              refine checkQPolyW_iff.mpr ⟨ts_acc ++ ts_res, rfl, fun tw htw => ?_⟩
              rcases List.mem_append.mp htw with hm | hm
              · exact hacc_ts tw hm
              · exact hres_ts tw hm
            have hcat_dec : (decodeQPoly n (pairListConcatW accW (sndWord res))).Equiv
                ((decodeQPoly n accW).add (decodeQPoly n (sndWord res))) := by
              rw [hts_acc, hts_res, decodeQPoly_concat, ← hts_acc, ← hts_res]
              exact QMLPoly.Equiv.refl _
            obtain ⟨axT', juT', outW, hout_eq, hout_chk, hvalid', hlen', hdec'⟩ :=
              ih (pairListConcatW accW (sndWord res)) hcat_chk hfold
            rcases hent_dec_or with ⟨h, hh_dec⟩ | ⟨t, ht_mem, ht_dec⟩
            · refine ⟨axT', h :: juT', outW, hout_eq, hout_chk, hvalid', ?_, ?_⟩
              · simp only [List.length_cons]; omega
              · refine hdec'.trans ?_
                refine (QMLPoly.equiv_add hcat_dec (QMLPoly.Equiv.refl _)).trans ?_
                intro m
                simp only [saCombPoly, List.foldr_cons, QMLPoly.coeff_add,
                  QMLPoly.coeff_ofMLPoly, MLPoly.coeff_add, Int.cast_add]
                rw [hh_dec m, QMLPoly.coeff_ofMLPoly]
                ring
            · refine ⟨t :: axT', juT', outW, hout_eq, hout_chk, ?_, ?_, ?_⟩
              · simp [List.all_cons, ht_mem, hvalid']
              · simp only [List.length_cons]; omega
              · refine hdec'.trans ?_
                refine (QMLPoly.equiv_add hcat_dec (QMLPoly.Equiv.refl _)).trans ?_
                intro m
                simp only [saCombPoly, List.foldr_cons, QMLPoly.coeff_add,
                  QMLPoly.coeff_ofMLPoly, MLPoly.coeff_add, Int.cast_add]
                rw [ht_dec m, QMLPoly.coeff_ofMLPoly]
                ring
  rw [hent_enc, pairListStateFoldl_encode] at hfold_ok hpoly_eq
  have hfold_ok' : fstWord (entries.foldl (fun st item => stepFn item st ctx) (pairWord [true] [])) =
      [true] := hfold_ok
  have hnil_chk : checkQPolyW (unary n) ([] : BWord) = true :=
    checkQPolyW_iff.mpr ⟨[], rfl, fun _ hm => nomatch hm⟩
  obtain ⟨axT, juT, outW, hout_eq, hout_chk, hvalid, hlen, hdec⟩ :=
    hloop entries [] hnil_chk hfold_ok'
  rw [hout_eq] at hpoly_eq
  have hden_pos : 0 < decodeNatB (fstWord pfBodyW) := sa_decodeNatB_pos_of_canon_ne hden_c hden_ne
  have hneg_canon : isCanonRatB (negRatB (encodeRatOfNatB (fstWord pfBodyW))) = true :=
    (negRatB_spec (isCanonRatB_encodeRatOfNatB hden_c)).1
  have hconst_spec := constQPolyW_spec (n := n) hneg_canon
  have hpoly_eqv : (decodeQPoly n outW).Equiv
      (QMLPoly.const n (decodeRatB (negRatB (encodeRatOfNatB (fstWord pfBodyW))))) :=
    ((qPolyEqW_iff hout_chk hconst_spec.1).mp hpoly_eq).trans hconst_spec.2
  have hrefutes : (saCombPoly axT juT).equivBool
      (MLPoly.const n (-(decodeNatB (fstWord pfBodyW) : Int))) = true := by
    rw [MLPoly.equivBool_eq_true_iff]
    intro m
    have hq_m : (QMLPoly.ofMLPoly (saCombPoly axT juT)).coeff m =
        (QMLPoly.const n (-((decodeNatB (fstWord pfBodyW) : Int) : ℚ))).coeff m := by
      have h1 := hdec m
      have h2 := hpoly_eqv m
      have hnil0 : (decodeQPoly n ([] : BWord)).coeff m = 0 := rfl
      rw [QMLPoly.coeff_add, hnil0, zero_add] at h1
      rw [(negRatB_spec (isCanonRatB_encodeRatOfNatB hden_c)).2,
        decodeRatB_encodeRatOfNatB] at h2
      simpa [← h1] using h2
    rw [QMLPoly.coeff_ofMLPoly, QMLPoly.coeff_const] at hq_m
    rw [MLPoly.coeff_const]
    have hcast : ((saCombPoly axT juT).coeff m : ℚ) =
        ((if Monomial.one n = m then -(decodeNatB (fstWord pfBodyW) : Int) else 0 : Int) : ℚ) := by
      by_cases hm : m = Monomial.one n
      · rw [hm] at hq_m ⊢; simp at hq_m ⊢; exact hq_m
      · have hne : Monomial.one n ≠ m := Ne.symm hm
        simp only [hm, hne, ↓reduceIte] at hq_m ⊢
        exact hq_m
    exact Int.cast_injective hcast
  refine ⟨⟨decodeNatB (fstWord pfBodyW), hden_pos, axT, juT, hvalid, hrefutes⟩, ?_⟩
  have htc : (⟨decodeNatB (fstWord pfBodyW), hden_pos, axT, juT, hvalid, hrefutes⟩ : SAProof cnf).termCount =
      axT.length + juT.length := rfl
  have hl_e : entries.length ≤ (encodePairList entries).length := length_le_encodePairList entries
  rw [← hent_enc] at hl_e
  have hs_e := sndWord_length_le pfBodyW
  omega

private theorem sa_foldl_lit_mul_compress_equiv_toMLPoly {n : Nat} : ∀ (ls : List (Lit n))
    (curP : MLPoly n),
    (QMLPoly.ofMLPoly (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) curP)).Equiv
      ((QMLPoly.ofMLPoly curP).mul (QMLPoly.ofMLPoly (JuntaTerm.mk ls).toMLPoly)) := by
  have hnext : ∀ (xs : List (Lit n)) {q₁ q₂ : QMLPoly n}, q₁.Equiv q₂ →
      (xs.foldl (fun acc r => (QMLPoly.ofLit r).mul acc) q₁).Equiv
      (xs.foldl (fun acc r => (QMLPoly.ofLit r).mul acc) q₂) := by
    intro xs
    induction xs with
    | nil => exact fun h => h
    | cons y ys ihy => exact fun {q₁ q₂} hq => ihy (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hq)
  have hgen : ∀ (xs : List (Lit n)) (p : MLPoly n),
      (QMLPoly.ofMLPoly (xs.foldl (fun acc l => ((litPoly l).mul acc).compress) p)).Equiv
        (xs.foldl (fun acc l => (QMLPoly.ofLit l).mul acc) (QMLPoly.ofMLPoly p)) := by
    intro xs
    induction xs with
    | nil => intro p; exact QMLPoly.Equiv.refl _
    | cons l rest ih =>
        intro p
        simp only [List.foldl_cons]
        refine (ih (((litPoly l).mul p).compress)).trans ?_
        have hstep : (QMLPoly.ofMLPoly (((litPoly l).mul p).compress)).Equiv
            ((QMLPoly.ofLit l).mul (QMLPoly.ofMLPoly p)) :=
          (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _)).trans
            (QMLPoly.ofMLPoly_mul_equiv _ _)
        exact hnext rest hstep
  intro ls curP
  exact (hgen ls curP).trans (foldl_ofLit_equiv_toMLPoly ls (QMLPoly.ofMLPoly curP))

private theorem saLitsPairList_length_le {n D : Nat} (ls : List (Lit n)) (hls : ls.length ≤ D) :
    (encodePairList (ls.map encodeLitW)).length ≤ 7 * D * (n + 2) := by
  have he := encodePairList_length_le (ls.map encodeLitW)
  have hs : ((ls.map encodeLitW).map List.length).sum ≤ D * (2 * n + 4) := by
    have hs1 : ((ls.map encodeLitW).map List.length).sum ≤ (ls.map encodeLitW).length * (2 * n + 4) := by
      rw [← List.length_map List.length]
      exact List.sum_le_length_nsmul _ _ fun _ hw => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw0
        dsimp only [encodeLitW]
        rw [pairWord_length, List.length_singleton, unary_length]
        have := l.var.isLt
        omega
    exact le_trans hs1 (by rw [List.length_map]; exact Nat.mul_le_mul_right _ hls)
  simp only [List.length_map] at he
  have hcomb : 3 * ((ls.map encodeLitW).map List.length).sum + ls.length ≤ D * (6 * n + 13) := by
    have hm : 3 * ((ls.map encodeLitW).map List.length).sum ≤ D * (6 * n + 12) := by
      have h3 := Nat.mul_le_mul_left 3 hs
      exact h3.trans_eq (by ring)
    have hD : D * (6 * n + 12) + D = D * (6 * n + 13) := by ring
    omega
  have hlin : D * (6 * n + 13) ≤ 7 * D * (n + 2) := by
    have h1 : 6 * n + 13 ≤ 7 * (n + 2) := by omega
    exact (Nat.mul_le_mul_left D h1).trans_eq (by ring)
  exact le_trans he (le_trans hcomb hlin)

private theorem saChainPairList_length_le {n D : Nat} (ls : List (Lit n)) (hls : ls.length ≤ D)
    (qs : List BWord) (hq_len : qs.length = ls.length)
    (hq_bd : ∀ w ∈ qs, w.length ≤ 32 * 2 ^ D * (D + (n + 1) ^ 2 + 8)) :
    (encodePairList qs).length ≤ 100 * (D + 1) * 2 ^ D * (D + (n + 1) ^ 2 + 8) := by
  have he := encodePairList_length_le qs
  have hs : (qs.map List.length).sum ≤ D * (32 * 2 ^ D * (D + (n + 1) ^ 2 + 8)) := by
    have hs1 : (qs.map List.length).sum ≤ qs.length * (32 * 2 ^ D * (D + (n + 1) ^ 2 + 8)) := by
      rw [← List.length_map List.length]
      exact List.sum_le_length_nsmul _ _ fun _ hw => by
        obtain ⟨w, hw0, rfl⟩ := List.mem_map.mp hw
        exact hq_bd w hw0
    exact le_trans hs1 (by rw [hq_len]; exact Nat.mul_le_mul_right _ hls)
  have h1_p : 1 ≤ 2 ^ D * (D + (n + 1) ^ 2 + 8) :=
    Nat.mul_pos (Nat.one_le_pow D 2 (by decide)) (by omega)
  have hqs_d : qs.length ≤ D * (2 ^ D * (D + (n + 1) ^ 2 + 8)) := by
    rw [hq_len]
    exact le_trans hls (Nat.le_mul_of_pos_right D h1_p)
  have hm3 : 3 * (qs.map List.length).sum + qs.length ≤
      97 * D * (2 ^ D * (D + (n + 1) ^ 2 + 8)) := by
    have h96 : 3 * (D * (32 * 2 ^ D * (D + (n + 1) ^ 2 + 8))) +
        D * (2 ^ D * (D + (n + 1) ^ 2 + 8)) = 97 * D * (2 ^ D * (D + (n + 1) ^ 2 + 8)) := by ring
    omega
  have hd : 97 * D ≤ 100 * (D + 1) := by omega
  have hfin : 97 * D * (2 ^ D * (D + (n + 1) ^ 2 + 8)) ≤
      100 * (D + 1) * 2 ^ D * (D + (n + 1) ^ 2 + 8) :=
    (Nat.mul_le_mul_right _ hd).trans_eq (by ring)
  exact le_trans he (le_trans hm3 hfin)

private theorem foldr_map_attach_subtype {α β : Type} {P : α → Prop} (xs : List α)
    (hP : ∀ x ∈ xs, P x) (f : α → β → β) (z : β) :
    (xs.attach.map fun ⟨x, hx⟩ => (⟨x, hP x hx⟩ : { x : α // P x })).foldr (fun p acc => f p.1 acc) z =
      xs.foldr f z := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.foldr_cons]
      exact congrArg (f a) (ih fun b hb => hP b (List.mem_cons_of_mem _ hb))

private theorem checkSAEntriesW_complete {n D : Nat} (cnf : CNF n) (π : SAProof cnf)
    (hD : π.degree ≤ D) :
    ∃ pfBodyW : BWord,
      pfBodyW.length ≤ 16384 * (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      checkSAEntriesW (unary n) (encodeCNFW cnf) pfBodyW = true := by
  classical
  have hmem_idx : ∀ c ∈ cnf, ∃ j : Fin cnf.length, cnf[j.val] = c := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨j, hj⟩, rfl⟩
  let ctx := pairWord (unary n)
    (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))
  have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
    simp [encodeCNFW, pairListLenW_encode]
  have hctx_rev : pairListReverseW (encodeCNFW cnf) =
      encodePairList (cnf.map encodeClauseW).reverse := by
    simp [encodeCNFW, pairListReverseW_encode]
  let mkJuEntry : SAJuntaTerm n → BWord := fun h =>
    let ls := dedupLits h.junta.lits
    let qs := saBuildChain ls (MLPoly.one n)
    pairWord [false] (pairWord (encodeNatB h.coeff)
      (pairWord (encodePairList (ls.map encodeLitW)) (encodePairList qs)))
  let mkAxEntry : { t : SAAxiomTerm n // t.clause ∈ cnf } → BWord := fun ⟨t, _ht⟩ =>
    let j := (List.finRange cnf.length).find? (fun k => cnf[k.val] == t.clause) |>.getD ⟨0, by
      cases cnf with | nil => cases _ht | cons _ _ => exact Nat.succ_pos _⟩
    let ls := dedupLits t.junta.lits
    let qs := saBuildChain ls (MLPoly.one n)
    pairWord [true] (pairWord (encodeNatB t.coeff)
      (pairWord (unary j.val)
        (pairWord (encodePairList (ls.map encodeLitW)) (encodePairList qs))))
  let juEntries := π.juntaTerms.map mkJuEntry
  let axEntries := (π.axiomTerms.attach).map fun ⟨t, ht⟩ =>
    mkAxEntry ⟨t, (List.all_eq_true.mp π.clauses_valid t ht |> of_decide_eq_true)⟩
  let entries := juEntries ++ axEntries
  let pfBodyW := pairWord (encodeNatB π.denom) (encodePairList entries)
  have hj_find : ∀ (t : SAAxiomTerm n) (ht : t.clause ∈ cnf),
      let j := (List.finRange cnf.length).find? (fun k => cnf[k.val] == t.clause) |>.getD
        ⟨0, by cases cnf with | nil => cases ht | cons _ _ => exact Nat.succ_pos _⟩
      cnf[j.val] = t.clause := by
    intro t ht
    obtain ⟨j₀, hj₀⟩ := hmem_idx t.clause ht
    have hsome : ((List.finRange cnf.length).find? (fun k => cnf[k.val] == t.clause)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨j₀, List.mem_finRange j₀, beq_iff_eq.mpr hj₀⟩
    obtain ⟨jf, hjf⟩ := Option.isSome_iff_exists.mp hsome
    simp only [hjf, Option.getD_some]
    have hp := List.find?_some hjf
    exact beq_iff_eq.mp hp
  have hmkJu_spec : ∀ h ∈ π.juntaTerms,
      (mkJuEntry h).length ≤
        256 * (D + 1) * 2 ^ D * (Nat.log2 h.coeff + D + (n + 1) ^ 2 + 12) ∧
      evalSAEntryW (unary n) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (mkJuEntry h) =
        pairWord [true]
          (scaleQPolyW (encodeRatOfNatB (encodeNatB h.coeff))
            (encodeQPoly (QMLPoly.ofMLPoly
              ((dedupLits h.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
                (MLPoly.one n))))) := by
    intro h hh
    have hdeg_h : h.junta.deg ≤ D := le_trans (π.juntaTerm_deg_le hh) hD
    have hls_len : (dedupLits h.junta.lits).length ≤ D := hdeg_h
    have hone_abs : saTotalAbsCoeff (MLPoly.one n) ≤ 2 ^ 0 := by
      simp [saTotalAbsCoeff, MLPoly.one]
    have hone_len : (MLPoly.one n).terms.length ≤ 2 ^ 0 := by simp [MLPoly.one]
    have hbc := saBuildChain_spec (dedupLits h.junta.lits) 0 (MLPoly.one n)
      (by omega) hone_len hone_abs
    obtain ⟨hq_len, hq_bd, hq_fold⟩ := hbc
    have hfin_eq : (QMLPoly.ofMLPoly (MLPoly.one n)) = QMLPoly.const n 1 := by
      simp [QMLPoly.ofMLPoly, MLPoly.one, QMLPoly.const]
    have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
    have hev : evalSAEntryW (unary n) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (mkJuEntry h) =
        pairWord [true] (scaleQPolyW (encodeRatOfNatB (encodeNatB h.coeff))
          (encodeQPoly (QMLPoly.ofMLPoly
            ((dedupLits h.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
              (MLPoly.one n))))) := by
      dsimp only [evalSAEntryW, mkJuEntry]
      simp only [unpairWord_pairWord, Option.isSome_some, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, isCanonNatB_encodeNatB,
        decodePairList_encode, decide_true, Bool.true_and]
      have hlits_ok : saCheckLitListW (unary n)
          (encodePairList ((dedupLits h.junta.lits).map encodeLitW)) = true :=
        saCheckLitListW_iff.mpr ⟨dedupLits h.junta.lits, rfl⟩
      simp only [hlits_ok, Bool.true_and]
      have hch_eq : evalSAChainW (unary n) (encodePairList ((dedupLits h.junta.lits).map encodeLitW))
          (encodePairList (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            ((dedupLits h.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
              (MLPoly.one n)))) []) := by
        dsimp only [evalSAChainW]
        rw [pairListStateFoldl_encode, ← h1_enc, hq_fold]
        rfl
      simp only [hch_eq, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, List.isEmpty_nil,
        Bool.and_self, ↓reduceIte]
    have hlen_bd : (mkJuEntry h).length ≤
        256 * (D + 1) * 2 ^ D * (Nat.log2 h.coeff + D + (n + 1) ^ 2 + 12) := by
      dsimp only [mkJuEntry]
      have hlits_len := saLitsPairList_length_le (dedupLits h.junta.lits) hls_len
      have hqs_len := saChainPairList_length_le (dedupLits h.junta.lits) hls_len
        (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n)) hq_len hq_bd
      have hc_len := encodeNatB_length_le_log2 h.coeff
      rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      have h1_d : 1 ≤ (D + 1) * 2 ^ D := Nat.mul_pos (Nat.succ_pos D) (Nat.one_le_pow D 2 (by decide))
      have hn2 : n + 2 ≤ (n + 1) ^ 2 + 8 := by nlinarith
      have hd_1 : D ≤ (D + 1) * 2 ^ D := by
        calc D ≤ (D + 1) * 1 := by omega
          _ ≤ (D + 1) * 2 ^ D := Nat.mul_le_mul_left _ (Nat.one_le_pow D 2 (by decide))
      let M := (D + 1) * 2 ^ D
      let B := Nat.log2 h.coeff + D + (n + 1) ^ 2 + 12
      let MB := M * B
      have hb_pos : 1 ≤ B := by omega
      have h1_le : 1 ≤ MB := Nat.mul_pos h1_d hb_pos
      have hc_le : (encodeNatB h.coeff).length ≤ MB :=
        calc (encodeNatB h.coeff).length ≤ Nat.log2 h.coeff + 1 := hc_len
          _ ≤ 1 * (Nat.log2 h.coeff + 1) := by omega
          _ ≤ M * (Nat.log2 h.coeff + 1) := Nat.mul_le_mul_right _ h1_d
          _ ≤ M * B := Nat.mul_le_mul_left M (by omega)
      have hl_le : (encodePairList ((dedupLits h.junta.lits).map encodeLitW)).length ≤ 7 * MB :=
        calc (encodePairList ((dedupLits h.junta.lits).map encodeLitW)).length
            ≤ 7 * D * (n + 2) := hlits_len
          _ = 7 * (D * (n + 2)) := by ring
          _ ≤ 7 * (M * ((n + 1) ^ 2 + 8)) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul hd_1 hn2)
          _ ≤ 7 * (M * B) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left M (by omega))
      have hq_le : (encodePairList (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n))).length ≤
          100 * MB :=
        calc (encodePairList (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n))).length
            ≤ 100 * (D + 1) * 2 ^ D * (D + (n + 1) ^ 2 + 8) := hqs_len
          _ = 100 * (M * (D + (n + 1) ^ 2 + 8)) := by ring
          _ ≤ 100 * (M * B) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left M (by omega))
      change _ ≤ 256 * (D + 1) * 2 ^ D * B
      have h256 : 256 * (D + 1) * 2 ^ D * B = 256 * MB := by ring
      rw [h256]
      omega
    exact ⟨hlen_bd, hev⟩
  have hmkAx_spec : ∀ t (ht : t ∈ π.axiomTerms),
      let htc : t.clause ∈ cnf := of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
      (mkAxEntry ⟨t, htc⟩).length ≤
        256 * (D + 1) * 2 ^ D * (Nat.log2 t.coeff + D + (encodeCNFW cnf).length + (n + 1) ^ 2 + 12) ∧
      evalSAEntryW (unary n) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (mkAxEntry ⟨t, htc⟩) =
        pairWord [true]
          (scaleQPolyW (encodeRatOfNatB (encodeNatB t.coeff))
            (mulQPolyW
              (encodeQPoly (QMLPoly.ofMLPoly
                ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
                  (MLPoly.one n))))
              (clauseQPolyW (encodeClauseW t.clause)))) := by
    intro t ht
    let htc : t.clause ∈ cnf := of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
    have hdeg_t : t.junta.deg ≤ D := by
      have := π.axiomTerm_deg_le ht; omega
    have hls_len : (dedupLits t.junta.lits).length ≤ D := hdeg_t
    have hone_abs : saTotalAbsCoeff (MLPoly.one n) ≤ 2 ^ 0 := by
      simp [saTotalAbsCoeff, MLPoly.one]
    have hone_len : (MLPoly.one n).terms.length ≤ 2 ^ 0 := by simp [MLPoly.one]
    have hbc := saBuildChain_spec (dedupLits t.junta.lits) 0 (MLPoly.one n)
      (by omega) hone_len hone_abs
    obtain ⟨hq_len, hq_bd, hq_fold⟩ := hbc
    have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
    set j := (List.finRange cnf.length).find? (fun k => cnf[k.val] == t.clause) |>.getD
      ⟨0, by cases cnf with | nil => cases htc | cons _ _ => exact Nat.succ_pos _⟩
    have hj_cl : cnf[j.val] = t.clause := hj_find t htc
    have hj_lt : j.val < cnf.length := j.isLt
    have hget_cl : getRevWord (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (unary j.val) = encodeClauseW t.clause := by
      have hrev := getRevWord_eq (xs := cnf.map encodeClauseW) (idx := j.val)
        (by simp [List.length_map, hj_lt])
      rw [List.getElem_map] at hrev
      simp only [List.length_map] at hrev
      exact hrev.trans (congrArg encodeClauseW hj_cl)
    have hmk_eq : mkAxEntry ⟨t, htc⟩ =
        pairWord [true] (pairWord (encodeNatB t.coeff) (pairWord (unary j.val)
          (pairWord (encodePairList ((dedupLits t.junta.lits).map encodeLitW))
            (encodePairList (saBuildChain (dedupLits t.junta.lits) (MLPoly.one n)))))) := rfl
    have hev : evalSAEntryW (unary n) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (mkAxEntry ⟨t, htc⟩) =
        pairWord [true]
          (scaleQPolyW (encodeRatOfNatB (encodeNatB t.coeff))
            (mulQPolyW
              (encodeQPoly (QMLPoly.ofMLPoly
                ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
                  (MLPoly.one n))))
              (clauseQPolyW (encodeClauseW t.clause)))) := by
      rw [hmk_eq]
      dsimp only [evalSAEntryW]
      have htf : (([true] : BWord) == [false]) = false := rfl
      have hjlt_b : decide (j.val + 1 < cnf.length + 1) = true :=
        decide_eq_true (Nat.succ_lt_succ hj_lt)
      simp only [unpairWord_pairWord, Option.isSome_some, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htf, beq_self_eq_true, isCanonNatB_encodeNatB,
        decodePairList_encode, decide_true, Bool.true_and, unary_length, hjlt_b]
      have hlits_ok : saCheckLitListW (unary n)
          (encodePairList ((dedupLits t.junta.lits).map encodeLitW)) = true :=
        saCheckLitListW_iff.mpr ⟨dedupLits t.junta.lits, rfl⟩
      have hj_u : isUnaryWordBool (unary j.val) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
      have hc_u : isUnaryWordBool (unary cnf.length) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
      simp only [hj_u, hc_u, hlits_ok, Bool.true_and, Bool.and_true]
      have hch_eq : evalSAChainW (unary n) (encodePairList ((dedupLits t.junta.lits).map encodeLitW))
          (encodePairList (saBuildChain (dedupLits t.junta.lits) (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
              (MLPoly.one n)))) []) := by
        dsimp only [evalSAChainW]
        rw [pairListStateFoldl_encode, ← h1_enc, hq_fold]
        rfl
      simp only [hch_eq, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, List.isEmpty_nil,
        Bool.and_self, ↓reduceIte, hget_cl]
    have hlen_bd : (mkAxEntry ⟨t, htc⟩).length ≤
        256 * (D + 1) * 2 ^ D * (Nat.log2 t.coeff + D + (encodeCNFW cnf).length + (n + 1) ^ 2 + 12) := by
      rw [hmk_eq]
      have hj_len : (unary j.val).length ≤ (encodeCNFW cnf).length := by
        rw [unary_length]
        have hl : (cnf.map encodeClauseW).length ≤ (encodeCNFW cnf).length :=
          length_le_encodePairList (cnf.map encodeClauseW)
        rw [List.length_map] at hl
        omega
      have hlits_len := saLitsPairList_length_le (dedupLits t.junta.lits) hls_len
      have hqs_len := saChainPairList_length_le (dedupLits t.junta.lits) hls_len
        (saBuildChain (dedupLits t.junta.lits) (MLPoly.one n)) hq_len hq_bd
      have hc_len := encodeNatB_length_le_log2 t.coeff
      rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      have h1_d : 1 ≤ (D + 1) * 2 ^ D := Nat.mul_pos (Nat.succ_pos D) (Nat.one_le_pow D 2 (by decide))
      have hn2 : n + 2 ≤ (n + 1) ^ 2 + 8 := by nlinarith
      have hd_1 : D ≤ (D + 1) * 2 ^ D := by
        calc D ≤ (D + 1) * 1 := by omega
          _ ≤ (D + 1) * 2 ^ D := Nat.mul_le_mul_left _ (Nat.one_le_pow D 2 (by decide))
      let M := (D + 1) * 2 ^ D
      let B := Nat.log2 t.coeff + D + (encodeCNFW cnf).length + (n + 1) ^ 2 + 12
      let MB := M * B
      have hb_pos : 1 ≤ B := by omega
      have h1_le : 1 ≤ MB := Nat.mul_pos h1_d hb_pos
      have hc_le : (encodeNatB t.coeff).length ≤ MB :=
        calc (encodeNatB t.coeff).length ≤ Nat.log2 t.coeff + 1 := hc_len
          _ ≤ 1 * (Nat.log2 t.coeff + 1) := by omega
          _ ≤ M * (Nat.log2 t.coeff + 1) := Nat.mul_le_mul_right _ h1_d
          _ ≤ M * B := Nat.mul_le_mul_left M (by omega)
      have hj_le : (unary j.val).length ≤ MB :=
        calc (unary j.val).length ≤ (encodeCNFW cnf).length := hj_len
          _ ≤ 1 * (encodeCNFW cnf).length := by omega
          _ ≤ M * (encodeCNFW cnf).length := Nat.mul_le_mul_right _ h1_d
          _ ≤ M * B := Nat.mul_le_mul_left M (by omega)
      have hl_le : (encodePairList ((dedupLits t.junta.lits).map encodeLitW)).length ≤ 7 * MB :=
        calc (encodePairList ((dedupLits t.junta.lits).map encodeLitW)).length
            ≤ 7 * D * (n + 2) := hlits_len
          _ = 7 * (D * (n + 2)) := by ring
          _ ≤ 7 * (M * ((n + 1) ^ 2 + 8)) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul hd_1 hn2)
          _ ≤ 7 * (M * B) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left M (by omega))
      have hq_le : (encodePairList (saBuildChain (dedupLits t.junta.lits) (MLPoly.one n))).length ≤
          100 * MB :=
        calc (encodePairList (saBuildChain (dedupLits t.junta.lits) (MLPoly.one n))).length
            ≤ 100 * (D + 1) * 2 ^ D * (D + (n + 1) ^ 2 + 8) := hqs_len
          _ = 100 * (M * (D + (n + 1) ^ 2 + 8)) := by ring
          _ ≤ 100 * (M * B) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left M (by omega))
      change _ ≤ 256 * (D + 1) * 2 ^ D * B
      have h256 : 256 * (D + 1) * 2 ^ D * B = 256 * MB := by ring
      rw [h256]
      omega
    exact ⟨hlen_bd, hev⟩
  have hden_ne : (encodeNatB π.denom).isEmpty = false := by
    cases he : (encodeNatB π.denom).isEmpty
    · rfl
    · exfalso
      have hnil := List.isEmpty_iff.mp he
      have h0 : decodeNatB (encodeNatB π.denom) = 0 := by rw [hnil]; rfl
      rw [decodeNatB_encodeNatB] at h0
      have hp := π.denom_pos; omega
  let Z := π.size + (encodeCNFW cnf).length + n + 2
  have hlen_body : pfBodyW.length ≤ 16384 * (D + 1) ^ 2 * 2 ^ D * Z ^ 3 := by
    have hju_shift : ∀ (xs : List (SAJuntaTerm n)) (a b : Nat),
        xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) (a + b) =
          a + xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) b := by
      intro xs
      induction xs with
      | nil => intro a b; rfl
      | cons y ys ihy =>
          intro a b
          rw [List.foldl_cons, List.foldl_cons]
          rw [show a + b + (Nat.log2 y.coeff + 1) + y.junta.lits.length + 1 =
              a + (b + (Nat.log2 y.coeff + 1) + y.junta.lits.length + 1) by omega]
          exact ihy a _
    have hax_shift : ∀ (xs : List (SAAxiomTerm n)) (a b : Nat),
        xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + x.clause.length + 1) (a + b) =
          a + xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + x.clause.length + 1) b := by
      intro xs
      induction xs with
      | nil => intro a b; rfl
      | cons y ys ihy =>
          intro a b
          rw [List.foldl_cons, List.foldl_cons]
          rw [show a + b + (Nat.log2 y.coeff + 1) + y.junta.lits.length + y.clause.length + 1 =
              a + (b + (Nat.log2 y.coeff + 1) + y.junta.lits.length + y.clause.length + 1) by omega]
          exact ihy a _
    have hlog_ju : ∀ h ∈ π.juntaTerms, Nat.log2 h.coeff + 1 ≤ π.size := by
      intro h hh
      dsimp only [SAProof.size]
      have hf : ∀ (xs : List (SAJuntaTerm n)) (init : Nat),
          h ∈ xs → init + Nat.log2 h.coeff + 1 ≤
            xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) init := by
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons y ys ihy =>
            intro init hm
            rw [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | hys
            · have hle : init + Nat.log2 h.coeff + 1 ≤
                  (init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) +
                    ys.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) 0 := by
                omega
              have heq := hju_shift ys (init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0
              rw [Nat.add_zero] at heq
              omega
            · exact le_trans (by omega) (ihy _ hys)
      have := hf π.juntaTerms 0 hh
      omega
    have hlog_ax : ∀ t ∈ π.axiomTerms, Nat.log2 t.coeff + 1 ≤ π.size := by
      intro t ht
      dsimp only [SAProof.size]
      have hf : ∀ (xs : List (SAAxiomTerm n)) (init : Nat),
          t ∈ xs → init + Nat.log2 t.coeff + 1 ≤
            xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + x.clause.length + 1)
              init := by
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons y ys ihy =>
            intro init hm
            rw [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | hys
            · have hle : init + Nat.log2 t.coeff + 1 ≤
                  (init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) +
                    ys.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length +
                      x.clause.length + 1) 0 := by
                omega
              have heq := hax_shift ys (init + (Nat.log2 t.coeff + 1) + t.junta.lits.length +
                t.clause.length + 1) 0
              rw [Nat.add_zero] at heq
              omega
            · exact le_trans (by omega) (ihy _ hys)
      have := hf π.axiomTerms 0 ht
      omega
    have hlen_ju_ax : π.juntaTerms.length + π.axiomTerms.length ≤ π.size := by
      dsimp only [SAProof.size]
      have h1 : ∀ (xs : List (SAJuntaTerm n)) (init : Nat),
          init + xs.length ≤
            xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) init := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons y ys ihy =>
            intro init; rw [List.foldl_cons, List.length_cons]
            exact le_trans (by omega) (ihy _)
      have h2 : ∀ (xs : List (SAAxiomTerm n)) (init : Nat),
          init + xs.length ≤
            xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + x.clause.length + 1)
              init := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons y ys ihy =>
            intro init; rw [List.foldl_cons, List.length_cons]
            exact le_trans (by omega) (ihy _)
      have := h1 π.juntaTerms 0
      have := h2 π.axiomTerms 0
      omega
    have hall_ent : ∀ w ∈ entries,
        w.length ≤ 256 * (D + 1) * 2 ^ D * (2 * Z ^ 2 + D + 12) := by
      intro w hw
      rcases List.mem_append.mp hw with hju | hax
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hju
        have h1 := (hmkJu_spec h hh).1
        have h2 := hlog_ju h hh
        have hn2 : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by dsimp only [Z]; omega) 2
        have hz2 : Z ≤ Z ^ 2 := (Nat.pow_one Z).symm.trans_le
          (Nat.pow_le_pow_right (by dsimp only [Z]; omega) (by decide))
        exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [Z] at *; omega))
      · obtain ⟨⟨t, htc⟩, _, rfl⟩ := List.mem_map.mp hax
        have h1 := (hmkAx_spec t htc).1
        have h2 := hlog_ax t htc
        have hn2 : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by dsimp only [Z]; omega) 2
        have hz2 : Z ≤ Z ^ 2 := (Nat.pow_one Z).symm.trans_le
          (Nat.pow_le_pow_right (by dsimp only [Z]; omega) (by decide))
        exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [Z] at *; omega))
    have henc_ent : (encodePairList entries).length ≤
        3 * (entries.map List.length).sum + entries.length :=
      encodePairList_length_le entries
    have hent_len : entries.length ≤ Z := by
      simp only [entries, juEntries, axEntries, List.length_append, List.length_map, List.length_attach]
      dsimp only [Z]; omega
    have hsum_ent : (entries.map List.length).sum ≤
        Z * (256 * (D + 1) * 2 ^ D * (2 * Z ^ 2 + D + 12)) := by
      have hs1 : (entries.map List.length).sum ≤
          entries.length * (256 * (D + 1) * 2 ^ D * (2 * Z ^ 2 + D + 12)) := by
        rw [← List.length_map List.length]
        exact List.sum_le_length_nsmul _ _ fun _ hw => by
          obtain ⟨w, hw0, rfl⟩ := List.mem_map.mp hw; exact hall_ent w hw0
      exact le_trans hs1 (Nat.mul_le_mul_right _ hent_len)
    have hden_len : (encodeNatB π.denom).length ≤ Z := by
      have h1 := encodeNatB_length_le_log2 π.denom
      have h2 : Nat.log2 π.denom + 1 ≤ π.size := by dsimp only [SAProof.size]; omega
      dsimp only [Z]; omega
    dsimp only [pfBodyW]
    rw [pairWord_length]
    have hz1 : 1 ≤ Z := by dsimp only [Z]; omega
    have hz_cube : Z ≤ Z ^ 3 := (Nat.pow_one Z).symm.trans_le
      (Nat.pow_le_pow_right hz1 (by decide))
    have hd_sq : (D + 1) * (2 * Z ^ 2 + D + 12) ≤ (D + 1) ^ 2 * (16 * Z ^ 2) := by
      have h1 : 2 * Z ^ 2 + D + 12 ≤ (D + 1) * (16 * Z ^ 2) := by nlinarith
      nlinarith
    have h96 : 3 * (Z * (256 * (D + 1) * 2 ^ D * (2 * Z ^ 2 + D + 12))) ≤
        12288 * (D + 1) ^ 2 * 2 ^ D * Z ^ 3 := by
      have hm := Nat.mul_le_mul_left (768 * Z * 2 ^ D) hd_sq
      calc 3 * (Z * (256 * (D + 1) * 2 ^ D * (2 * Z ^ 2 + D + 12)))
          = (768 * Z * 2 ^ D) * ((D + 1) * (2 * Z ^ 2 + D + 12)) := by ring
        _ ≤ (768 * Z * 2 ^ D) * ((D + 1) ^ 2 * (16 * Z ^ 2)) := hm
        _ = 12288 * (D + 1) ^ 2 * 2 ^ D * Z ^ 3 := by ring
    have hp1 : 1 ≤ (D + 1) ^ 2 * 2 ^ D :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (Nat.one_le_pow D 2 (by decide))
    have hz_mul : Z ≤ (D + 1) ^ 2 * 2 ^ D * Z ^ 3 :=
      le_trans hz_cube (Nat.le_mul_of_pos_left _ hp1)
    have h1_mul : 1 ≤ (D + 1) ^ 2 * 2 ^ D * Z ^ 3 := le_trans hz1 hz_mul
    have hcomb : 2 * (encodeNatB π.denom).length + (encodePairList entries).length + 1 ≤
        (12288 + 4) * ((D + 1) ^ 2 * 2 ^ D * Z ^ 3) := by
      have hm : 3 * (entries.map List.length).sum ≤ 12288 * ((D + 1) ^ 2 * 2 ^ D * Z ^ 3) := by
        refine le_trans (Nat.mul_le_mul_left 3 hsum_ent) ?_
        exact h96.trans_eq (by ring)
      omega
    have h16384 : (12288 + 4) * ((D + 1) ^ 2 * 2 ^ D * Z ^ 3) ≤
        16384 * (D + 1) ^ 2 * 2 ^ D * Z ^ 3 := by
      have heq : 16384 * (D + 1) ^ 2 * 2 ^ D * Z ^ 3 =
          16384 * ((D + 1) ^ 2 * 2 ^ D * Z ^ 3) := by ring
      rw [heq]
      exact Nat.mul_le_mul_right _ (by decide)
    exact le_trans hcomb h16384
  refine ⟨pfBodyW, hlen_body, ?_⟩
  let stepFn : BWord → BWord → BWord → BWord := fun entryW st ctx =>
    let res := evalSAEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
    let ok := (fstWord st == [true]) && (fstWord res == [true])
    pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else [])
  have hfold_ju : ∀ (xs : List (SAJuntaTerm n)) (accW : BWord),
      (∀ h ∈ xs, h ∈ π.juntaTerms) →
      checkQPolyW (unary n) accW = true →
      ∃ outW : BWord,
        (xs.map mkJuEntry).foldl (fun st item => stepFn item st ctx) (pairWord [true] accW) =
          pairWord [true] outW ∧
        checkQPolyW (unary n) outW = true ∧
        (decodeQPoly n outW).Equiv
          ((decodeQPoly n accW).add (QMLPoly.ofMLPoly (xs.foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)))) := by
    intro xs
    induction xs with
    | nil =>
        intro accW _ hcAcc
        refine ⟨accW, rfl, hcAcc, fun m => by
          simp [QMLPoly.coeff_add, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero]⟩
    | cons h rest ih =>
        intro accW hsub hcAcc
        simp only [List.map_cons, List.foldl_cons]
        have hh := hsub h List.mem_cons_self
        have hev := (hmkJu_spec h hh).2
        set qH := scaleQPolyW (encodeRatOfNatB (encodeNatB h.coeff))
          (encodeQPoly (QMLPoly.ofMLPoly
            ((dedupLits h.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
              (MLPoly.one n))))
        have hstep1 : stepFn (mkJuEntry h) (pairWord [true] accW) ctx =
            pairWord [true] (pairListConcatW accW qH) := by
          dsimp only [stepFn, ctx]
          simp only [fstWord_pairWord, sndWord_pairWord, hctx_len, hctx_rev, hev,
            beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [hstep1]
        have hqH_chk : checkQPolyW (unary n) qH = true :=
          (scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB h.coeff))
            (checkQPolyW_encodeQPoly _)).1
        obtain ⟨ts_a, hts_a, ha_ok⟩ := checkQPolyW_iff.mp hcAcc
        obtain ⟨ts_h, hts_h, hh_ok⟩ := checkQPolyW_iff.mp hqH_chk
        have hcat_chk : checkQPolyW (unary n) (pairListConcatW accW qH) = true := by
          rw [hts_a, hts_h, pairListConcatW_encode]
          refine checkQPolyW_iff.mpr ⟨ts_a ++ ts_h, rfl, fun tw htw => ?_⟩
          rcases List.mem_append.mp htw with hm | hm
          · exact ha_ok tw hm
          · exact hh_ok tw hm
        obtain ⟨outW, hout_eq, hout_chk, hout_dec⟩ :=
          ih (pairListConcatW accW qH) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hcat_chk
        refine ⟨outW, hout_eq, hout_chk, hout_dec.trans ?_⟩
        intro m
        rw [QMLPoly.coeff_add]
        have hcat_m : (decodeQPoly n (pairListConcatW accW qH)).coeff m =
            (decodeQPoly n accW).coeff m + (decodeQPoly n qH).coeff m := by
          rw [hts_a, hts_h, decodeQPoly_concat, ← hts_a, ← hts_h, QMLPoly.coeff_add]
        rw [hcat_m]
        have hqH_eqv : (decodeQPoly n qH).Equiv
            (QMLPoly.ofMLPoly (h.junta.toMLPoly.scale h.coeff)) := by
          refine (scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB h.coeff))
            (checkQPolyW_encodeQPoly _)).2.trans ?_
          rw [decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB, decodeQPoly_encodeQPoly]
          have hfl := sa_foldl_lit_mul_compress_equiv_toMLPoly (dedupLits h.junta.lits) (MLPoly.one n)
          have hmem_dl : (QMLPoly.ofMLPoly (JuntaTerm.mk (dedupLits h.junta.lits)).toMLPoly).Equiv
              (QMLPoly.ofMLPoly h.junta.toMLPoly) :=
            QMLPoly.ofMLPoly_equiv_of_equiv
              (JuntaTerm.toMLPoly_equiv_of_mem_iff fun l => mem_dedupLits)
          have hcomb := (QMLPoly.equiv_scale (h.coeff : ℚ)
            (hfl.trans ((QMLPoly.equiv_mul QMLPoly.ofMLPoly_one_equiv hmem_dl).trans
              (QMLPoly.one_mul_equiv _))))
          intro mm
          simpa [QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_scale] using hcomb mm
        simp only [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_ofMLPoly,
          MLPoly.coeff_add, Int.cast_add]
        rw [hqH_eqv m, QMLPoly.coeff_ofMLPoly]
        ring
  have hfold_ax : ∀ (xs : List { t : SAAxiomTerm n // t.clause ∈ cnf }) (accW : BWord),
      (∀ p ∈ xs, p.1 ∈ π.axiomTerms) →
      checkQPolyW (unary n) accW = true →
      ∃ outW : BWord,
        (xs.map mkAxEntry).foldl (fun st item => stepFn item st ctx) (pairWord [true] accW) =
          pairWord [true] outW ∧
        checkQPolyW (unary n) outW = true ∧
        (decodeQPoly n outW).Equiv
          ((decodeQPoly n accW).add (QMLPoly.ofMLPoly (xs.foldr
            (fun p acc => ((p.1.junta.toMLPoly.mul (clausePoly p.1.clause)).scale p.1.coeff).add acc)
            (MLPoly.zero n)))) := by
    intro xs
    induction xs with
    | nil =>
        intro accW _ hcAcc
        refine ⟨accW, rfl, hcAcc, fun m => by
          simp [QMLPoly.coeff_add, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero]⟩
    | cons p rest ih =>
        intro accW hsub hcAcc
        rcases p with ⟨t, htc⟩
        simp only [List.map_cons, List.foldl_cons]
        have ht := hsub ⟨t, htc⟩ List.mem_cons_self
        have hev := (hmkAx_spec t ht).2
        set qT := scaleQPolyW (encodeRatOfNatB (encodeNatB t.coeff))
          (mulQPolyW
            (encodeQPoly (QMLPoly.ofMLPoly
              ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
                (MLPoly.one n))))
            (clauseQPolyW (encodeClauseW t.clause)))
        have hstep1 : stepFn (mkAxEntry ⟨t, htc⟩) (pairWord [true] accW) ctx =
            pairWord [true] (pairListConcatW accW qT) := by
          dsimp only [stepFn, ctx]
          simp only [fstWord_pairWord, sndWord_pairWord, hctx_len, hctx_rev, hev,
            beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [hstep1]
        have hcl := clauseQPolyW_spec t.clause
        have hmul := mulQPolyW_spec
          (checkQPolyW_encodeQPoly (QMLPoly.ofMLPoly
            ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
              (MLPoly.one n))))
          hcl.1
        have hqT_spec := scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB t.coeff))
          hmul.1
        obtain ⟨ts_a, hts_a, ha_ok⟩ := checkQPolyW_iff.mp hcAcc
        obtain ⟨ts_t, hts_t, ht_ok⟩ := checkQPolyW_iff.mp hqT_spec.1
        have hcat_chk : checkQPolyW (unary n) (pairListConcatW accW qT) = true := by
          dsimp only [qT]
          rw [hts_a, hts_t, pairListConcatW_encode]
          refine checkQPolyW_iff.mpr ⟨ts_a ++ ts_t, rfl, fun tw htw => ?_⟩
          rcases List.mem_append.mp htw with hm | hm
          · exact ha_ok tw hm
          · exact ht_ok tw hm
        obtain ⟨outW, hout_eq, hout_chk, hout_dec⟩ :=
          ih (pairListConcatW accW qT) (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hcat_chk
        refine ⟨outW, hout_eq, hout_chk, hout_dec.trans ?_⟩
        intro m
        rw [QMLPoly.coeff_add]
        have hcat_m : (decodeQPoly n (pairListConcatW accW qT)).coeff m =
            (decodeQPoly n accW).coeff m + (decodeQPoly n qT).coeff m := by
          dsimp only [qT]
          rw [hts_a, hts_t, decodeQPoly_concat, ← hts_a, ← hts_t, QMLPoly.coeff_add]
        rw [hcat_m]
        have hqT_eqv : (decodeQPoly n qT).Equiv
            (QMLPoly.ofMLPoly ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff)) := by
          dsimp only [qT]
          refine hqT_spec.2.trans ?_
          rw [decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB]
          have hmul_lhs : (decodeQPoly n
              (encodeQPoly (QMLPoly.ofMLPoly
                ((dedupLits t.junta.lits).foldl (fun acc l => ((litPoly l).mul acc).compress)
                  (MLPoly.one n))))).Equiv (QMLPoly.ofMLPoly t.junta.toMLPoly) := by
            rw [decodeQPoly_encodeQPoly]
            have hfl := sa_foldl_lit_mul_compress_equiv_toMLPoly (dedupLits t.junta.lits) (MLPoly.one n)
            have hmem_dl : (QMLPoly.ofMLPoly (JuntaTerm.mk (dedupLits t.junta.lits)).toMLPoly).Equiv
                (QMLPoly.ofMLPoly t.junta.toMLPoly) :=
              QMLPoly.ofMLPoly_equiv_of_equiv
                (JuntaTerm.toMLPoly_equiv_of_mem_iff fun l => mem_dedupLits)
            exact hfl.trans ((QMLPoly.equiv_mul QMLPoly.ofMLPoly_one_equiv hmem_dl).trans
              (QMLPoly.one_mul_equiv _))
          refine (QMLPoly.equiv_scale (t.coeff : ℚ)
            (hmul.2.trans (QMLPoly.equiv_mul hmul_lhs hcl.2))).trans ?_
          intro mm
          have hm_of := QMLPoly.ofMLPoly_mul_equiv t.junta.toMLPoly (clausePoly t.clause) mm
          dsimp only [QMLPoly.ofClause]
          simp only [QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_scale,
            Int.cast_mul, Int.cast_natCast] at hm_of ⊢
          rw [← hm_of]
        simp only [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_ofMLPoly,
          MLPoly.coeff_add, Int.cast_add]
        rw [hqT_eqv m, QMLPoly.coeff_ofMLPoly]
        ring
  have hnil_chk : checkQPolyW (unary n) ([] : BWord) = true :=
    checkQPolyW_iff.mpr ⟨[], rfl, fun _ hm => nomatch hm⟩
  obtain ⟨out1, hout1_eq, hout1_chk, hout1_dec⟩ :=
    hfold_ju π.juntaTerms [] (fun _ h => h) hnil_chk
  let attAx := (π.axiomTerms.attach).map fun ⟨t, ht⟩ =>
    (⟨t, of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)⟩ :
      { t : SAAxiomTerm n // t.clause ∈ cnf })
  obtain ⟨out2, hout2_eq, hout2_chk, hout2_dec⟩ :=
    hfold_ax attAx out1 (fun p hp => by
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp hp; exact ht) hout1_chk
  have hfold_tot :
      entries.foldl (fun st item => stepFn item st ctx) (pairWord [true] []) =
        pairWord [true] out2 := by
    dsimp only [entries]
    rw [List.foldl_append]
    have h1 : juEntries.foldl (fun st item => stepFn item st ctx) (pairWord [true] []) =
        pairWord [true] out1 := hout1_eq
    rw [h1]
    have hax_eq : axEntries = attAx.map mkAxEntry := by
      simp [axEntries, attAx, List.map_map, Function.comp_def]
    rw [hax_eq]
    exact hout2_eq
  dsimp only [checkSAEntriesW, pfBodyW]
  rw [fstWord_pairWord, sndWord_pairWord, pairListStateFoldl_encode]
  have hstep_ctx_eq :
      entries.foldl (fun st item =>
        (fun entryW st ctx =>
          let res := evalSAEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
          let ok := (fstWord st == [true]) && (fstWord res == [true])
          pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else []))
          item st (pairWord (unary n) (pairWord (pairListLenW (encodeCNFW cnf))
            (pairListReverseW (encodeCNFW cnf)))))
        (pairWord [true] []) = pairWord [true] out2 := hfold_tot
  rw [hstep_ctx_eq]
  simp only [unpairWord_pairWord, Option.isSome_some, isCanonNatB_encodeNatB, hden_ne,
    Bool.not_false, decodePairList_encode, decide_true, fstWord_pairWord, sndWord_pairWord,
    beq_self_eq_true, Bool.true_and]
  have hneg_canon : isCanonRatB (negRatB (encodeRatOfNatB (encodeNatB π.denom))) = true :=
    (negRatB_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB π.denom))).1
  have hconst_spec := constQPolyW_spec (n := n) hneg_canon
  refine (qPolyEqW_iff hout2_chk hconst_spec.1).mpr ?_
  refine hout2_dec.trans ?_
  have hfold_att_eq :
      attAx.foldr (fun p acc => ((p.1.junta.toMLPoly.mul (clausePoly p.1.clause)).scale p.1.coeff).add acc)
        (MLPoly.zero n) =
      π.axiomTerms.foldr
        (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
        (MLPoly.zero n) := by
    dsimp only [attAx]
    exact foldr_map_attach_subtype π.axiomTerms
      (fun t ht => of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht))
      (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
      (MLPoly.zero n)
  have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
  intro m
  have h1 := hout1_dec m
  have hnil0 : (decodeQPoly n ([] : BWord)).coeff m = 0 := rfl
  rw [QMLPoly.coeff_add, hnil0, zero_add] at h1
  rw [QMLPoly.coeff_add, h1, hfold_att_eq, hconst_spec.2 m, QMLPoly.coeff_const,
    (negRatB_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB π.denom))).2,
    decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB]
  have href_m := href m
  dsimp only [saCombPoly] at href_m
  rw [MLPoly.coeff_add, MLPoly.coeff_const] at href_m
  rw [QMLPoly.coeff_ofMLPoly, QMLPoly.coeff_ofMLPoly]
  have hcast : ((π.juntaTerms.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m +
      (π.axiomTerms.foldr (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale
        t.coeff).add acc) (MLPoly.zero n)).coeff m : Int) =
      (if Monomial.one n = m then -(π.denom : Int) else 0) := by omega
  have hcast_q : (((π.juntaTerms.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m : Int) : ℚ) +
      (((π.axiomTerms.foldr (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale
        t.coeff).add acc) (MLPoly.zero n)).coeff m : Int) : ℚ) =
      ((if Monomial.one n = m then -(π.denom : Int) else 0 : Int) : ℚ) := by
    exact_mod_cast hcast
  rw [hcast_q]
  by_cases hm : m = Monomial.one n
  · simp [hm]
  · simp [hm, Ne.symm hm]

/-- Computable `CorePolyTimeFn` proof verifier for static Sherali–Adams (`SA`). On canonical
CNF words (`isAlgCanonCNFW x = true`), enforces tag `[false]` and `checkSAEntriesW`; on
non-canonical well-formed formulas, uses tag `[true]` and `checkDAGProofWord`. -/
def checkSAProofWord (x pf : BWord) : Bool :=
  if isAlgCanonCNFW x then
    let nc := parseCanonCNFW x
    (fstWord pf == [false]) && checkSAEntriesW (fstWord nc) (sndWord nc) (sndWord pf)
  else
    (fstWord pf == [true]) && isWellFormedFormulaW x && checkDAGProofWord x (sndWord pf)

/-- `checkSAProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkSAProofWord :
    CorePolyTimeFn (fun u => [checkSAProofWord (fstWord u) (sndWord u)]) := by
  have p_x := core_fst
  have p_pf := core_snd
  have p_nc := core_comp core_parseCanonCNFW p_x
  have hcan : CorePolyTimeFn (fun u => [isAlgCanonCNFW (fstWord u)]) :=
    core_comp core_isAlgCanonCNFW p_x
  have hbranchC := core_andW (core_eq (core_fst_of p_pf) (core_const [false]))
    (core_checkSAEntriesW (core_fst_of p_nc) (core_snd_of p_nc) (core_snd_of p_pf))
  have hwf : CorePolyTimeFn (fun u => [isWellFormedFormulaW (fstWord u)]) :=
    core_comp core_isWellFormedFormulaW p_x
  have hdag : CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    (core_comp core_checkDAGProofWord (core_pair p_x (core_snd_of p_pf))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hbranchF := core_andW
    (core_andW (core_eq (core_fst_of p_pf) (core_const [true])) hwf) hdag
  exact (core_ite hcan hbranchC hbranchF).of_eq fun u => by
    unfold checkSAProofWord
    cases isAlgCanonCNFW (fstWord u) <;> rfl

private theorem checkSAProofWord_sound {x pf : BWord}
    (h : checkSAProofWord x pf = true) : unSatWord x = true := by
  dsimp only [checkSAProofWord] at h
  split_ifs at h with hcan
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hnW, hcnfW] at h
    obtain ⟨π, _⟩ := checkSAEntriesW_sound cnf h.2
    have hunsat := sa_cnf_sound π
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hc := (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).symm.trans hα
      rw [hunsat α] at hc
      contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hwf⟩, hdag⟩
    rw [isWellFormedFormulaW_eq] at hwf
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [hdec] at hwf; simp at hwf
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      rw [hx_eq] at hdag ⊢
      have hacc := (dagResVerifier_accepts_formula_iff φ (sndWord pf)).mpr hdag
      have hco := dagResVerifier.accepts_sound hacc
      rwa [OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula]

private theorem checkSAProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkSAProofWord x pf = true := by
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula] at hx
    have hunsat : cnf.Unsatisfiable := fun α =>
      Bool.eq_false_iff.mpr fun hα => by
        have hs : FiniteSearch.sat cnf.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr
            ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
        rw [hs] at hx; simp at hx
    let π_dag := truthTableDAGRes cnf hunsat
    let π_sa := dagResToSA π_dag
    obtain ⟨bodyW, _, hbody⟩ := checkSAEntriesW_complete cnf π_sa (le_refl π_sa.degree)
    refine ⟨pairWord [false] bodyW, ?_⟩
    dsimp only [checkSAProofWord]
    simp [hcan, fstWord_pairWord, sndWord_pairWord, hnW, hcnfW, hbody]
  · have hcan_f : isAlgCanonCNFW x = false := Bool.eq_false_iff.mpr hcan
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx; simp at hx
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      have hco : coSatWord (encodeFormula φ) = true := by
        rw [← OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula, ← hx_eq]; exact hx
      obtain ⟨dagPf, hdag_ev⟩ := dagResVerifier.complete (encodeFormula φ) hco
      have hdag_acc : dagResVerifier.accepts (encodeFormula φ) dagPf = true :=
        (ClockedVerifierFor.accepts_eq_true_iff dagResVerifier _ _).mpr hdag_ev
      have hdag_chk := (dagResVerifier_accepts_formula_iff φ dagPf).mp hdag_acc
      refine ⟨pairWord [true] dagPf, ?_⟩
      dsimp only [checkSAProofWord]
      simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, Bool.true_and, isWellFormedFormulaW_eq, hdec, Option.isSome_some]
      rwa [hx_eq]

private theorem core_packCheckSAProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkSAProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkSAProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for static Sherali–Adams (`SA`). -/
noncomputable def saSystem : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckSAProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev] at hacc
      exact checkSAProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkSAProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; dsimp only at hev
      rwa [hpf] at hev }

private theorem saSystem_accepts_iff (x pf : BWord) :
    saSystem.accepts x pf = true ↔ checkSAProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [saSystem]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckSAProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Clocked `BinaryMachine` `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for static
Sherali–Adams (`SA`). -/
noncomputable def saVerifier : CookReckhowVerifier :=
  systemToVerifier saSystem

/-- Exact equivalence between `saVerifier.accepts` and `checkSAProofWord` on any well-formed
formula word `encodeFormula φ`. -/
theorem saVerifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    saVerifier.accepts (encodeFormula φ) pf = true ↔
      checkSAProofWord (encodeFormula φ) pf = true := by
  rw [saVerifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact saSystem_accepts_iff (encodeFormula φ) pf

/-- Canonical CNF soundness of `saVerifier`: every proof word accepted on
`encodeFormula cnf.toFormula` yields an explicit static `SAProof cnf` with
`π.termCount ≤ pf.length`. -/
theorem saVerifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : saVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : SAProof cnf, π.termCount ≤ pf.length := by
  rw [saVerifier_accepts_formula_iff] at h
  dsimp only [checkSAProofWord] at h
  simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
  obtain ⟨π, htc⟩ := checkSAEntriesW_sound cnf h.2
  exact ⟨π, le_trans htc (sndWord_length_le pf)⟩

/-- Bounded-degree canonical CNF completeness of `saVerifier`: any `π : SAProof cnf` with
`π.degree ≤ D` compiles to an accepted proof word `pf` of length
`≤ 32768 * (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`. -/
theorem saVerifier_complete_cnf {n D : Nat} (cnf : CNF n) (π : SAProof cnf) (hD : π.degree ≤ D) :
    ∃ pf : BWord,
      pf.length ≤
        32768 * (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      saVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨bodyW, hlen, hchk⟩ := checkSAEntriesW_complete cnf π hD
  refine ⟨pairWord [false] bodyW, ?_, ?_⟩
  · rw [pairWord_length, List.length_singleton]
    let B := (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3
    have h1 : 1 ≤ B :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (Nat.one_le_pow D 2 (by decide)))
        (Nat.one_le_pow 3 _ (by omega))
    have hlenB : bodyW.length ≤ 16384 * B := hlen.trans_eq (by dsimp only [B]; ring)
    have h32 : 32768 * (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 =
        32768 * B := by dsimp only [B]; ring
    rw [h32]; omega
  · rw [saVerifier_accepts_formula_iff]
    dsimp only [checkSAProofWord]
    simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
    exact hchk

/-! ## Section 3b: Sparse Positive-Junta Completeness for `SA` (`negCount`)

Notice that multiplying a multilinear polynomial `p` by a positive literal `x_v` preserves both the
term count and total absolute coefficient sum of `p` (whereas multiplying by `1 - x_v` at most
doubles them). Consequently, any `SAProof` whose juntas each have at most `Cneg` negated literals
compiles into a `saVerifier` proof word with factor `2 ^ Cneg` instead of `2 ^ D`, even when the
proof degree `D` is `Θ(n)`. -/

private def negLitCount {n : Nat} (ls : List (Lit n)) : Nat :=
  (ls.filter (fun l => !l.sign)).length

private theorem negLitCount_cons {n : Nat} (l : Lit n) (ls : List (Lit n)) :
    negLitCount (l :: ls) = (if l.sign then 0 else 1) + negLitCount ls := by
  dsimp only [negLitCount]
  cases hsign : l.sign
  · simp [List.filter, hsign, Nat.add_comm]
  · simp [List.filter, hsign]

private theorem negLitCount_dedupLits_le {n : Nat} (ls : List (Lit n)) :
    negLitCount (dedupLits ls) ≤ negLitCount ls := by
  dsimp only [negLitCount]
  have hsub_len : ∀ (xs ys : List (Lit n)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro ys hnd hsub
      have hnd' := List.nodup_cons.mp hnd
      obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem (hsub x (by simp))
      have hsub' : ∀ z ∈ xs, z ∈ ys1 ++ ys2 := by
        intro z hz
        have hne : z ≠ x := fun he => hnd'.1 (he ▸ hz)
        have hz_ys := hsub z (by simp [hz])
        simp only [List.mem_append, List.mem_cons] at hz_ys ⊢
        rcases hz_ys with h1 | rfl | h2
        · exact Or.inl h1
        · exact False.elim (hne rfl)
        · exact Or.inr h2
      have hle := ih (ys1 ++ ys2) hnd'.2 hsub'
      simp only [List.length_cons, List.length_append] at hle ⊢
      omega
  refine hsub_len _ _ (List.Nodup.filter _ (nodup_dedupLits ls)) ?_
  intro l hl
  simp only [List.mem_filter] at hl ⊢
  exact ⟨mem_dedupLits.mp hl.1, hl.2⟩

private theorem saTotalAbsCoeff_pos_lit_mul_le {n : Nat} (v : Fin n) (p : MLPoly n) :
    saTotalAbsCoeff ((litPoly ⟨v, true⟩).mul p).compress ≤ saTotalAbsCoeff p := by
  refine Nat.le_trans (saTotalAbsCoeff_compress_le _) ?_
  have hsum : ((litPoly ⟨v, true⟩).mul p).terms.map (fun mc => mc.2.natAbs) =
      p.terms.map (fun mc => mc.2.natAbs) := by
    rcases p with ⟨terms⟩
    dsimp only [litPoly, MLPoly.mul]
    simp only [↓reduceIte, MLPoly.var, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map]
    congr 1
    funext x
    simp
  dsimp only [saTotalAbsCoeff]
  rw [hsum]

private theorem sa_pos_lit_mul_compress_terms_le {n : Nat} (v : Fin n) (p : MLPoly n) :
    ((litPoly ⟨v, true⟩).mul p).compress.terms.length ≤ p.terms.length := by
  have hle : ((litPoly ⟨v, true⟩).mul p).compress.terms.length ≤
      ((litPoly ⟨v, true⟩).mul p).terms.length := by
    dsimp only [MLPoly.compress]
    have hnd : (dedupLits (((litPoly ⟨v, true⟩).mul p).terms.map Prod.fst)).length ≤
        (((litPoly ⟨v, true⟩).mul p).terms.map Prod.fst).length := length_dedupLits_le _
    have hf : ∀ (xs : List (Monomial n)) (f : Monomial n → Option (Monomial n × Int)),
        (xs.filterMap f).length ≤ xs.length := by
      intro xs f
      induction xs with
      | nil => simp
      | cons a as ih =>
        rw [List.filterMap_cons]
        cases f a <;> simp [List.length_cons] <;> omega
    exact Nat.le_trans (hf _ _) (by simpa [List.length_map] using hnd)
  have hlen_eq : ((litPoly ⟨v, true⟩).mul p).terms.length = p.terms.length := by
    rcases p with ⟨terms⟩
    dsimp only [litPoly, MLPoly.mul]
    simp only [↓reduceIte, MLPoly.var, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_map]
  omega

private theorem saBuildChain_spec_neg {n D Cneg : Nat} (ls : List (Lit n)) (k : Nat) (curP : MLPoly n)
    (hls : ls.length ≤ D) (hCD : Cneg ≤ D) (hneg : negLitCount ls + k ≤ Cneg)
    (hlen : curP.terms.length ≤ 2 ^ k) (habs : saTotalAbsCoeff curP ≤ 2 ^ k) :
    have qs := saBuildChain ls curP
    qs.length = ls.length ∧
      (∀ w ∈ qs, w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) ∧
      (ls.map encodeLitW).foldl (fun st item => saChainStepW item st (unary n))
        (pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly curP)) (encodePairList qs))) =
      pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
        (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) curP))) (encodePairList [])) := by
  induction ls generalizing k curP D with
  | nil =>
    refine ⟨rfl, fun _ hw => by simp [saBuildChain] at hw, ?_⟩
    simp [saBuildChain]
  | cons l rest ih =>
    dsimp only
    let nextP := ((litPoly l).mul curP).compress
    have hstep_len : nextP.terms.length ≤ 2 ^ (k + if l.sign then 0 else 1) := by
      dsimp only [nextP]
      cases hsign : l.sign
      · have h0 := sa_lit_mul_compress_terms_le l curP
        simp [hsign, Nat.pow_succ, Nat.mul_comm]; omega
      · have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
        rw [hl_eq]
        have h0 := sa_pos_lit_mul_compress_terms_le l.var curP
        simpa [hsign] using Nat.le_trans h0 hlen
    have hstep_abs : saTotalAbsCoeff nextP ≤ 2 ^ (k + if l.sign then 0 else 1) := by
      dsimp only [nextP]
      cases hsign : l.sign
      · have h0 := saTotalAbsCoeff_lit_mul_compress_le l curP
        simp [hsign, Nat.pow_succ, Nat.mul_comm]; omega
      · have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
        rw [hl_eq]
        have h0 := saTotalAbsCoeff_pos_lit_mul_le l.var curP
        simpa [hsign] using Nat.le_trans h0 habs
    have hneg_cons : negLitCount rest + (k + if l.sign then 0 else 1) ≤ Cneg := by
      rw [negLitCount_cons] at hneg
      cases hsign : l.sign <;> simp [hsign] at hneg ⊢ <;> omega
    have hD_le : rest.length ≤ D := by simp at hls; omega
    obtain ⟨ih_len, ih_bd, ih_fold⟩ :=
      ih (k + if l.sign then 0 else 1) nextP hD_le hCD hneg_cons hstep_len hstep_abs
    have hk_le : k + (if l.sign then 0 else 1) ≤ Cneg := by omega
    have hq_next : (encodeQPoly (QMLPoly.ofMLPoly nextP)).length ≤
        32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := by
      let ts := (QMLPoly.ofMLPoly nextP).terms.map fun mc : Monomial n × ℚ =>
        pairWord (encodeMonoW mc.1) (encodeRatB mc.2)
      have henc : encodeQPoly (QMLPoly.ofMLPoly nextP) = encodePairList ts := rfl
      rw [henc]
      have hts_len : ts.length ≤ 2 ^ Cneg := by
        have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_le
        dsimp only [ts, QMLPoly.ofMLPoly]
        simp only [List.length_map]
        exact Nat.le_trans hstep_len hp
      have hts_each : ∀ w ∈ ts, w.length ≤ 8 * (n + 1) ^ 2 + 2 * Cneg + 13 := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨mcq, hmcq, rfl⟩
        dsimp only [QMLPoly.ofMLPoly] at hmcq
        rcases List.mem_map.mp hmcq with ⟨mc, hmc, rfl⟩
        have hm := encodeMonoW_length_le mc.1
        have hnat : mc.2.natAbs ≤ 2 ^ Cneg := by
          have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_le
          exact Nat.le_trans (natAbs_le_saTotalAbsCoeff hmc) (Nat.le_trans hstep_abs hp)
        have hlog : Nat.log2 mc.2.natAbs ≤ Cneg := by
          rcases Nat.eq_zero_or_pos mc.2.natAbs with hz | hpos
          · simp [hz]
          · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr
              (Nat.lt_of_le_of_lt hnat (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self Cneg))))
        have hrat : (encodeRatB (mc.2 : ℚ)).length ≤ 2 * Cneg + 12 := by
          dsimp only [encodeRatB]
          simp only [Rat.num_intCast, Rat.den_intCast]
          have he := encodeIntB_length_le_log2 mc.2
          have h1 := encodeNatB_length_le_log2 1
          have hl1 : Nat.log2 1 = 0 := rfl
          rw [hl1] at h1
          rw [pairWord_length]
          omega
        rw [pairWord_length]
        dsimp only
        omega
      have hpow : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
      have hpl := encodePairList_length_le ts
      have hsum_gen : ∀ (xs : List BWord),
          (∀ w ∈ xs, w.length ≤ 8 * (n + 1) ^ 2 + 2 * Cneg + 13) →
          (xs.map List.length).sum ≤ xs.length * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hxs x (by simp)
          have h2 := ihx (fun y hy => hxs y (by simp [hy]))
          nlinarith
      have hsum : (ts.map List.length).sum ≤ ts.length * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) :=
        hsum_gen ts hts_each
      have hsum2 : (ts.map List.length).sum ≤ 2 ^ Cneg * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) :=
        Nat.le_trans hsum (Nat.mul_le_mul_right _ hts_len)
      have hts_le2 : ts.length ≤ 2 ^ Cneg := hts_len
      have hstep1 : 3 * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) + 1 ≤ 32 * (D + (n + 1) ^ 2 + 8) := by
        omega
      have hstep2 : 3 * (2 ^ Cneg * (8 * (n + 1) ^ 2 + 2 * Cneg + 13)) + 2 ^ Cneg ≤
          2 ^ Cneg * (3 * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) + 1) := by ring_nf; omega
      have hstep3 : 2 ^ Cneg * (3 * (8 * (n + 1) ^ 2 + 2 * Cneg + 13) + 1) ≤
          2 ^ Cneg * (32 * (D + (n + 1) ^ 2 + 8)) := Nat.mul_le_mul_left _ hstep1
      have htarget : 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) =
          2 ^ Cneg * (32 * (D + (n + 1) ^ 2 + 8)) := by ring
      rw [htarget]
      omega
    refine ⟨?_, ?_, ?_⟩
    · have hilen : (saBuildChain rest ((litPoly l).mul curP).compress).length = rest.length := ih_len
      rw [saBuildChain, List.length_cons, hilen]
      simp
    · intro w hw
      simp only [saBuildChain, List.mem_cons] at hw
      rcases hw with rfl | hrest
      · exact hq_next
      · exact ih_bd w hrest
    · have hcons_enc : encodePairList (encodeQPoly (QMLPoly.ofMLPoly nextP) :: saBuildChain rest nextP) =
          pairWord (encodeQPoly (QMLPoly.ofMLPoly nextP)) (encodePairList (saBuildChain rest nextP)) := rfl
      have hstep : saChainStepW (encodeLitW l)
          (pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly curP))
            (encodePairList (encodeQPoly (QMLPoly.ofMLPoly nextP) :: saBuildChain rest nextP))))
          (unary n) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly nextP))
            (encodePairList (saBuildChain rest nextP))) := by
        rw [hcons_enc]
        dsimp only [saChainStepW]
        have heq_lit : saCheckLitW (unary n) (encodeLitW l) = true := saCheckLitW_iff.mpr ⟨l, rfl⟩
        have hchk_cur : checkQPolyW (unary n) (encodeQPoly (QMLPoly.ofMLPoly curP)) = true :=
          checkQPolyW_encodeQPoly _
        have hchk_next : checkQPolyW (unary n) (encodeQPoly (QMLPoly.ofMLPoly nextP)) = true :=
          checkQPolyW_encodeQPoly _
        have hm_spec := mulLitQPolyW_spec l hchk_cur
        have hlit_eq : (QMLPoly.ofMLPoly (litPoly l)).Equiv (QMLPoly.ofLit l) := by
          dsimp only [litPoly, QMLPoly.ofLit, QMLPoly.ofMLPoly, MLPoly.var, MLPoly.const,
            QMLPoly.var, QMLPoly.one]
          cases l.sign <;> simp [QMLPoly.Equiv.refl]
        have heq_next : (decodeQPoly n (encodeQPoly (QMLPoly.ofMLPoly nextP))).Equiv
            (decodeQPoly n (mulLitQPolyW (encodeLitW l) (encodeQPoly (QMLPoly.ofMLPoly curP)))) := by
          rw [decodeQPoly_encodeQPoly]
          refine QMLPoly.Equiv.trans ?_ hm_spec.2.symm
          rw [decodeQPoly_encodeQPoly]
          exact QMLPoly.Equiv.trans (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _))
            (QMLPoly.ofMLPoly_mul_equiv (litPoly l) curP |>.trans
              (QMLPoly.equiv_mul hlit_eq (QMLPoly.Equiv.refl _)))
        have hqeq : qPolyEqW (encodeQPoly (QMLPoly.ofMLPoly nextP))
            (mulLitQPolyW (encodeLitW l) (encodeQPoly (QMLPoly.ofMLPoly curP))) = true :=
          (qPolyEqW_iff hchk_next hm_spec.1).mpr heq_next
        simp [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, heq_lit, hchk_cur,
          hchk_next, hqeq]
      dsimp only [nextP] at hstep
      simp only [saBuildChain, List.map_cons, List.foldl_cons, hstep]
      exact ih_fold

private theorem saChainPairList_length_le_neg {n D Cneg : Nat} (ls : List (Lit n)) (hls : ls.length ≤ D)
    (qs : List BWord) (hq_len : qs.length = ls.length)
    (hq_bd : ∀ w ∈ qs, w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) :
    (encodePairList qs).length ≤ 100 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := by
  have henc := encodePairList_length_le qs
  have hsum_gen : ∀ (xs : List BWord),
      (∀ w ∈ xs, w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) →
      (xs.map List.length).sum ≤ xs.length * (32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hxs x (by simp)
      have h2 := ih (fun y hy => hxs y (by simp [hy]))
      nlinarith
  have hsum := hsum_gen qs hq_bd
  have h1 : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
  rw [hq_len] at hsum
  have hpos : 1 ≤ 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := Nat.mul_pos h1 (by omega)
  have hle1 : ls.length * (32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) ≤
      (D + 1) * (32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) := Nat.mul_le_mul_right _ (by omega)
  have hle2 : qs.length ≤ (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := by
    rw [hq_len]
    have hm := Nat.mul_le_mul (by omega : ls.length ≤ D + 1) hpos
    simpa [Nat.mul_assoc] using hm
  linarith [henc, hsum, hle1, hle2, show (D + 1) * (32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) =
    32 * ((D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) from by ring,
    show 100 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) =
    100 * ((D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)) from by ring]

private theorem checkSAEntriesW_complete_neg {n D Cneg : Nat} (cnf : CNF n) (π : SAProof cnf)
    (hD : π.degree ≤ D)
    (hnegJ : ∀ h ∈ π.juntaTerms, negLitCount h.junta.lits ≤ Cneg)
    (hnegAx : ∀ t ∈ π.axiomTerms, negLitCount t.junta.lits ≤ Cneg) :
    ∃ pfBodyW : BWord,
      pfBodyW.length ≤ 16384 * (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      checkSAEntriesW (unary n) (encodeCNFW cnf) pfBodyW = true := by
  let cnfRev : BWord := encodePairList (cnf.map encodeClauseW).reverse
  let mkJu : SAJuntaTerm n → List BWord → BWord := fun h qs =>
    pairWord [false] (pairWord (encodeNatB h.coeff)
      (pairWord (encodePairList ((dedupLits h.junta.lits).map encodeLitW)) (encodePairList qs)))
  let mkAx : {t : SAAxiomTerm n // t.clause ∈ cnf} → List BWord → BWord := fun ⟨t, ht⟩ qs =>
    let j : Fin cnf.length := ⟨cnf.idxOf t.clause, List.idxOf_lt_length_of_mem ht⟩
    pairWord [true] (pairWord (encodeNatB t.coeff)
      (pairWord (unary j.val)
        (pairWord (encodePairList ((dedupLits t.junta.lits).map encodeLitW)) (encodePairList qs))))
  have hmkJu_spec : ∀ h ∈ π.juntaTerms,
      let qs := saBuildChain (dedupLits h.junta.lits) (MLPoly.one n)
      (mkJu h qs).length ≤
        256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) + 16 * Nat.log2 h.coeff + 48 ∧
      fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev (mkJu h qs)) = [true] ∧
      (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev (mkJu h qs)))).Equiv
        (QMLPoly.ofMLPoly (MLPoly.scale (h.coeff : Int) h.junta.toMLPoly)) := by
    intro h hh
    let ls := dedupLits h.junta.lits
    have hdeg_le : ls.length ≤ D :=
      Nat.le_trans (SAProof.juntaTerm_deg_le π hh) hD
    have hneg_le : negLitCount ls ≤ min Cneg D := by
      have h1 := Nat.le_trans (negLitCount_dedupLits_le h.junta.lits) (hnegJ h hh)
      have h2 : negLitCount ls ≤ D := by
        dsimp only [negLitCount]
        exact Nat.le_trans (List.length_filter_le _ _) hdeg_le
      exact Nat.le_min.mpr ⟨h1, h2⟩
    obtain ⟨hq_len, hq_bd0, hq_fold⟩ :=
      saBuildChain_spec_neg ls 0 (MLPoly.one n) hdeg_le (Nat.min_le_right Cneg D)
        (by simpa using hneg_le) (by simp [MLPoly.one]) (by simp [saTotalAbsCoeff, MLPoly.one, intSum])
    have hmin_pow : 2 ^ min Cneg D ≤ 2 ^ Cneg := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.min_le_left Cneg D)
    have hq_bd : ∀ w ∈ saBuildChain ls (MLPoly.one n),
        w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := fun w hw =>
      Nat.le_trans (hq_bd0 w hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmin_pow))
    refine ⟨?_, ?_, ?_⟩
    · have hlits := saLitsPairList_length_le ls hdeg_le
      have hqs := saChainPairList_length_le_neg ls hdeg_le _ hq_len hq_bd
      have hcoeff := encodeNatB_length_le_log2 h.coeff
      have hpow : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
      have hn_pos : 1 ≤ D + (n + 1) ^ 2 + 8 := by omega
      let X := (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)
      have hlits2 : (encodePairList (ls.map encodeLitW)).length ≤ 7 * X := by
        have hDn : D * (n + 2) ≤ (D + 1) * (D + (n + 1) ^ 2 + 8) := by nlinarith
        have hX_ge : (D + 1) * (D + (n + 1) ^ 2 + 8) ≤ X := by
          have hm := Nat.mul_le_mul_right (D + (n + 1) ^ 2 + 8) (Nat.mul_le_mul_left (D + 1) hpow)
          dsimp only [X]; linarith
        have hle' : 7 * D * (n + 2) ≤ 7 * X := by
          have := Nat.mul_le_mul_left 7 (Nat.le_trans hDn hX_ge)
          linarith
        exact Nat.le_trans hlits hle'
      have hqs2 : (encodePairList (saBuildChain ls (MLPoly.one n))).length ≤ 100 * X :=
        hqs.trans_eq (by dsimp only [X]; ring)
      have htarget : 256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) = 256 * X := by
        dsimp only [X]; ring
      rw [htarget]
      dsimp only [mkJu]
      change (pairWord [false] (pairWord (encodeNatB h.coeff) (pairWord (encodePairList (ls.map encodeLitW))
        (encodePairList (saBuildChain ls (MLPoly.one n)))))).length ≤ 256 * X + 16 * h.coeff.log2 + 48
      rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      omega
    · have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
      have hchk_lit : saCheckLitListW (unary n) (encodePairList (ls.map encodeLitW)) = true := by
        simp [saCheckLitListW, pairListAllW_encode, saCheckLitW_iff]
      have hfold_eval : evalSAChainW (unary n) (encodePairList (ls.map encodeLitW))
          (encodePairList (saBuildChain ls (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))
            (encodePairList [])) := by
        dsimp only [evalSAChainW]
        rw [← h1_enc]
        simpa [pairListStateFoldl_encode] using hq_fold
      have hdec_t : decide True = true := rfl
      dsimp only [evalSAEntryW, mkJu]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, isCanonNatB_encodeNatB,
        hchk_lit, decodePairList_encode, hfold_eval, encodePairList, List.isEmpty_nil,
        Bool.and_self, Bool.and_true, Bool.true_and, ls, hdec_t]
    · have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
      have hchk_lit : saCheckLitListW (unary n) (encodePairList (ls.map encodeLitW)) = true := by
        simp [saCheckLitListW, pairListAllW_encode, saCheckLitW_iff]
      have hfold_eval : evalSAChainW (unary n) (encodePairList (ls.map encodeLitW))
          (encodePairList (saBuildChain ls (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))
            (encodePairList [])) := by
        dsimp only [evalSAChainW]; rw [← h1_enc]; simpa [pairListStateFoldl_encode] using hq_fold
      have hdec_t : decide True = true := rfl
      dsimp only [evalSAEntryW, mkJu]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, isCanonNatB_encodeNatB,
        hchk_lit, decodePairList_encode, hfold_eval, encodePairList, List.isEmpty_nil,
        Bool.and_self, Bool.and_true, Bool.true_and, ls, hdec_t]
      have hq_ok : checkQPolyW (unary n) (encodeQPoly (QMLPoly.ofMLPoly
          (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n)))) = true :=
        checkQPolyW_encodeQPoly _
      have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB h.coeff)) hq_ok
      refine hsc.2.trans ?_
      rw [decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB, decodeQPoly_encodeQPoly]
      have hml := sa_foldl_lit_mul_compress_equiv_toMLPoly ls (MLPoly.one n)
      have h1ml : (QMLPoly.ofMLPoly (MLPoly.one n)).Equiv (QMLPoly.one n) := QMLPoly.ofMLPoly_one_equiv
      have hjt_eq : (QMLPoly.ofMLPoly ({ lits := ls } : JuntaTerm n).toMLPoly).Equiv
          (QMLPoly.ofMLPoly h.junta.toMLPoly) :=
        QMLPoly.ofMLPoly_equiv_of_equiv (JuntaTerm.toMLPoly_equiv_of_mem_iff fun _ => mem_dedupLits)
      have hmul : (QMLPoly.ofMLPoly (ls.foldl (fun acc l => ((litPoly l).mul acc).compress)
          (MLPoly.one n))).Equiv (QMLPoly.ofMLPoly h.junta.toMLPoly) :=
        hml.trans ((QMLPoly.equiv_mul h1ml (QMLPoly.Equiv.refl _)).trans
          ((QMLPoly.one_mul_equiv _).trans hjt_eq))
      exact (QMLPoly.equiv_scale (h.coeff : ℚ) hmul).trans
        (QMLPoly.ofMLPoly_scale_equiv (h.coeff : Int) h.junta.toMLPoly).symm
  have hmkAx_spec : ∀ t : {x : SAAxiomTerm n // x.clause ∈ cnf}, t.1 ∈ π.axiomTerms →
      let qs := saBuildChain (dedupLits t.1.junta.lits) (MLPoly.one n)
      (mkAx t qs).length ≤
        256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) + 16 * Nat.log2 t.1.coeff +
          16 * (encodeCNFW cnf).length + 48 ∧
      fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev (mkAx t qs)) = [true] ∧
      (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev (mkAx t qs)))).Equiv
        (QMLPoly.ofMLPoly (MLPoly.scale (t.1.coeff : Int) (t.1.junta.toMLPoly.mul (clausePoly t.1.clause)))) := by
    intro ⟨t, ht⟩ htmem
    let ls := dedupLits t.junta.lits
    have hdeg_le : ls.length ≤ D := by
      have ha := SAProof.axiomTerm_deg_le π htmem
      dsimp only [JuntaTerm.deg, ls] at ha ⊢
      omega
    have hneg_le : negLitCount ls ≤ min Cneg D := by
      have h1 := Nat.le_trans (negLitCount_dedupLits_le t.junta.lits) (hnegAx t htmem)
      have h2 : negLitCount ls ≤ D := by
        dsimp only [negLitCount]
        exact Nat.le_trans (List.length_filter_le _ _) hdeg_le
      exact Nat.le_min.mpr ⟨h1, h2⟩
    obtain ⟨hq_len, hq_bd0, hq_fold⟩ :=
      saBuildChain_spec_neg ls 0 (MLPoly.one n) hdeg_le (Nat.min_le_right Cneg D)
        (by simpa using hneg_le) (by simp [MLPoly.one]) (by simp [saTotalAbsCoeff, MLPoly.one, intSum])
    have hmin_pow : 2 ^ min Cneg D ≤ 2 ^ Cneg := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.min_le_left Cneg D)
    have hq_bd : ∀ w ∈ saBuildChain ls (MLPoly.one n),
        w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := fun w hw =>
      Nat.le_trans (hq_bd0 w hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmin_pow))
    let j : Fin cnf.length := ⟨cnf.idxOf t.clause, List.idxOf_lt_length_of_mem ht⟩
    have hj_lt : j.val < cnf.length := j.isLt
    have hj_cl : cnf[j.val] = t.clause := List.getElem_idxOf hj_lt
    have hget_cl : getRevWord (unary cnf.length) cnfRev (unary j.val) = encodeClauseW t.clause := by
      dsimp only [cnfRev]
      have hj_map : j.val < (cnf.map encodeClauseW).length := by simp [hj_lt]
      have hrev := getRevWord_eq (xs := cnf.map encodeClauseW) (idx := j.val) hj_map
      have hmap_len : (cnf.map encodeClauseW).length = cnf.length := List.length_map _
      conv at hrev => lhs; arg 1; rw [hmap_len]
      rw [hrev, List.getElem_map, hj_cl]
    refine ⟨?_, ?_, ?_⟩
    · have hlits := saLitsPairList_length_le ls hdeg_le
      have hqs := saChainPairList_length_le_neg ls hdeg_le _ hq_len hq_bd
      have hcoeff := encodeNatB_length_le_log2 t.coeff
      have hjun : (unary j.val).length ≤ (encodeCNFW cnf).length + 1 := by
        rw [unary_length]
        have hcl_len : cnf.length ≤ (encodeCNFW cnf).length := by
          dsimp only [encodeCNFW]
          have hcl := length_le_encodePairList (cnf.map encodeClauseW)
          rw [List.length_map] at hcl
          exact hcl
        omega
      have hpow : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
      have hn_pos : 1 ≤ D + (n + 1) ^ 2 + 8 := by omega
      let X := (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)
      have hlits2 : (encodePairList (ls.map encodeLitW)).length ≤ 7 * X := by
        have hDn : D * (n + 2) ≤ (D + 1) * (D + (n + 1) ^ 2 + 8) := by nlinarith
        have hX_ge : (D + 1) * (D + (n + 1) ^ 2 + 8) ≤ X := by
          have hm := Nat.mul_le_mul_right (D + (n + 1) ^ 2 + 8) (Nat.mul_le_mul_left (D + 1) hpow)
          dsimp only [X]; linarith
        have hle' : 7 * D * (n + 2) ≤ 7 * X := by
          have := Nat.mul_le_mul_left 7 (Nat.le_trans hDn hX_ge)
          linarith
        exact Nat.le_trans hlits hle'
      have hqs2 : (encodePairList (saBuildChain ls (MLPoly.one n))).length ≤ 100 * X :=
        hqs.trans_eq (by dsimp only [X]; ring)
      have htarget : 256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) = 256 * X := by
        dsimp only [X]; ring
      rw [htarget]
      dsimp only [mkAx]
      change (pairWord [true] (pairWord (encodeNatB t.coeff) (pairWord (unary j.val)
        (pairWord (encodePairList (ls.map encodeLitW)) (encodePairList (saBuildChain ls (MLPoly.one n))))))).length ≤
        256 * X + 16 * t.coeff.log2 + 16 * (encodeCNFW cnf).length + 48
      rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      omega
    · have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
      have hchk_lit : saCheckLitListW (unary n) (encodePairList (ls.map encodeLitW)) = true := by
        simp [saCheckLitListW, pairListAllW_encode, saCheckLitW_iff]
      have hfold_eval : evalSAChainW (unary n) (encodePairList (ls.map encodeLitW))
          (encodePairList (saBuildChain ls (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))
            (encodePairList [])) := by
        dsimp only [evalSAChainW]; rw [← h1_enc]; simpa [pairListStateFoldl_encode] using hq_fold
      have huj : isUnaryWordBool (unary (cnf.idxOf t.clause)) = true :=
        (isUnaryWordBool_iff _).mpr ⟨cnf.idxOf t.clause, rfl⟩
      have huc : isUnaryWordBool (unary cnf.length) = true := (isUnaryWordBool_iff _).mpr ⟨cnf.length, rfl⟩
      have hult : decide ((unary (cnf.idxOf t.clause)).length < (unary cnf.length).length) = true := by
        rw [unary_length, unary_length]
        exact decide_eq_true (Nat.succ_lt_succ hj_lt)
      have hdec_t : decide True = true := rfl
      dsimp only [evalSAEntryW, mkAx]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, isCanonNatB_encodeNatB,
        huj, huc, hult, hchk_lit, decodePairList_encode, hfold_eval, encodePairList,
        List.isEmpty_nil, Bool.and_self, Bool.and_true, Bool.true_and, ls, hdec_t]
      have hft : ([true] == [false]) = false := rfl
      simp only [hft, Bool.false_eq_true, ↓reduceIte]
      exact fstWord_pairWord _ _
    · have h1_enc : encodeQPoly (QMLPoly.ofMLPoly (MLPoly.one n)) = constQPolyW (encodeRatB 1) := rfl
      have hchk_lit : saCheckLitListW (unary n) (encodePairList (ls.map encodeLitW)) = true := by
        simp [saCheckLitListW, pairListAllW_encode, saCheckLitW_iff]
      have hfold_eval : evalSAChainW (unary n) (encodePairList (ls.map encodeLitW))
          (encodePairList (saBuildChain ls (MLPoly.one n))) =
          pairWord [true] (pairWord (encodeQPoly (QMLPoly.ofMLPoly
            (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))
            (encodePairList [])) := by
        dsimp only [evalSAChainW]; rw [← h1_enc]; simpa [pairListStateFoldl_encode] using hq_fold
      have huj : isUnaryWordBool (unary (cnf.idxOf t.clause)) = true :=
        (isUnaryWordBool_iff _).mpr ⟨cnf.idxOf t.clause, rfl⟩
      have huc : isUnaryWordBool (unary cnf.length) = true := (isUnaryWordBool_iff _).mpr ⟨cnf.length, rfl⟩
      have hult : decide ((unary (cnf.idxOf t.clause)).length < (unary cnf.length).length) = true := by
        rw [unary_length, unary_length]
        exact decide_eq_true (Nat.succ_lt_succ hj_lt)
      have hdec_t : decide True = true := rfl
      dsimp only [evalSAEntryW, mkAx]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, isCanonNatB_encodeNatB,
        huj, huc, hult, hchk_lit, decodePairList_encode, hfold_eval, encodePairList,
        List.isEmpty_nil, Bool.and_self, Bool.and_true, Bool.true_and, ls, hdec_t]
      have hft : ([true] == [false]) = false := rfl
      simp only [hft, Bool.false_eq_true, ↓reduceIte]
      rw [sndWord_pairWord, hget_cl]
      have hq_ok : checkQPolyW (unary n) (encodeQPoly (QMLPoly.ofMLPoly
          (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n)))) = true :=
        checkQPolyW_encodeQPoly _
      have hcl := clauseQPolyW_spec t.clause
      have hmul := mulQPolyW_spec hq_ok hcl.1
      have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB t.coeff)) hmul.1
      refine hsc.2.trans ?_
      rw [decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB]
      have hjt_eq : (QMLPoly.ofMLPoly ({ lits := ls } : JuntaTerm n).toMLPoly).Equiv
          (QMLPoly.ofMLPoly t.junta.toMLPoly) :=
        QMLPoly.ofMLPoly_equiv_of_equiv (JuntaTerm.toMLPoly_equiv_of_mem_iff fun _ => mem_dedupLits)
      have hq_eq : (decodeQPoly n (encodeQPoly (QMLPoly.ofMLPoly
          (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))).Equiv
          (QMLPoly.ofMLPoly t.junta.toMLPoly) := by
        rw [decodeQPoly_encodeQPoly]
        refine (sa_foldl_lit_mul_compress_equiv_toMLPoly ls (MLPoly.one n)).trans ?_
        exact (QMLPoly.equiv_mul QMLPoly.ofMLPoly_one_equiv (QMLPoly.Equiv.refl _)).trans
          ((QMLPoly.one_mul_equiv _).trans hjt_eq)
      have hmul_eq : (decodeQPoly n (mulQPolyW (encodeQPoly (QMLPoly.ofMLPoly
          (ls.foldl (fun acc l => ((litPoly l).mul acc).compress) (MLPoly.one n))))
          (clauseQPolyW (encodeClauseW t.clause)))).Equiv
          ((QMLPoly.ofMLPoly t.junta.toMLPoly).mul (QMLPoly.ofClause t.clause)) :=
        hmul.2.trans (QMLPoly.equiv_mul hq_eq hcl.2)
      refine (QMLPoly.equiv_scale (t.coeff : ℚ) hmul_eq).trans ?_
      have hcl_of : QMLPoly.ofClause t.clause = QMLPoly.ofMLPoly (clausePoly t.clause) := rfl
      have hmul_ml : (QMLPoly.ofMLPoly (t.junta.toMLPoly.mul (clausePoly t.clause))).Equiv
          ((QMLPoly.ofMLPoly t.junta.toMLPoly).mul (QMLPoly.ofClause t.clause)) := by
        rw [hcl_of]
        exact QMLPoly.ofMLPoly_mul_equiv t.junta.toMLPoly (clausePoly t.clause)
      exact (QMLPoly.equiv_scale (t.coeff : ℚ) hmul_ml.symm).trans
        (QMLPoly.ofMLPoly_scale_equiv (t.coeff : Int) (t.junta.toMLPoly.mul (clausePoly t.clause))).symm
  have hmem_ax : ∀ t ∈ π.axiomTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true ((List.all_eq_true.mp π.clauses_valid) t ht)
  let juPairs := π.juntaTerms.map fun h =>
    mkJu h (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n))
  let axMem : List {x : SAAxiomTerm n // x ∈ π.axiomTerms} := π.axiomTerms.attach
  let axPairs := axMem.map fun t =>
    mkAx ⟨t.1, hmem_ax t.1 t.2⟩ (saBuildChain (dedupLits t.1.junta.lits) (MLPoly.one n))
  let entries := juPairs ++ axPairs
  let stepFn : BWord → BWord → BWord → BWord := fun entryW st ctx =>
    let res := evalSAEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
    let ok := (fstWord st == [true]) && (fstWord res == [true])
    pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else [])
  let ctx := pairWord (unary n) (pairWord (unary cnf.length) cnfRev)
  have hctx_fst : fstWord ctx = unary n := fstWord_pairWord _ _
  have hctx_sf : fstWord (sndWord ctx) = unary cnf.length := by
    dsimp only [ctx]; rw [sndWord_pairWord, fstWord_pairWord]
  have hctx_ss : sndWord (sndWord ctx) = cnfRev := by
    dsimp only [ctx]; rw [sndWord_pairWord, sndWord_pairWord]
  have hfold_ok : ∀ (ys : List BWord)
      (hspec : ∀ y ∈ ys, fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y) = [true])
      (accW : BWord) (hacc : checkQPolyW (unary n) accW = true),
      let stOut := ys.foldl (fun st y => stepFn y st ctx) (pairWord [true] accW)
      fstWord stOut = [true] ∧ checkQPolyW (unary n) (sndWord stOut) = true ∧
        (decodeQPoly n (sndWord stOut)).Equiv
          ((decodeQPoly n accW).add (ys.foldr (fun y acc =>
            QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
            (QMLPoly.zero n))) := by
    intro ys hspec accW hacc
    induction ys generalizing accW with
    | nil =>
      refine ⟨fstWord_pairWord _ _, ?_, ?_⟩
      · simpa [sndWord_pairWord] using hacc
      · simpa [sndWord_pairWord] using (by dsimp only [QMLPoly.add, QMLPoly.zero]; simp [QMLPoly.Equiv.refl] :
          (decodeQPoly n accW).Equiv ((decodeQPoly n accW).add (QMLPoly.zero n)))
    | cons y rest ih =>
      have hy_ok := hspec y (by simp)
      have hres_chk : checkQPolyW (unary n)
          (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y)) = true :=
        (evalSAEntryW_sound cnf hy_ok).1
      obtain ⟨d, rfl, hd_all⟩ := checkQPolyW_iff.mp hacc
      obtain ⟨ry, hry, hres_all⟩ := checkQPolyW_iff.mp hres_chk
      have hcat_eq : pairListConcatW (encodePairList d)
          (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y)) = encodePairList (d ++ ry) := by
        rw [hry, pairListConcatW_encode]
      have hcat_chk : checkQPolyW (unary n) (pairListConcatW (encodePairList d)
          (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) = true := by
        rw [hcat_eq, checkQPolyW_iff]
        refine ⟨d ++ ry, rfl, ?_⟩
        intro tw htw
        rcases List.mem_append.mp htw with h | h
        · exact hd_all tw h
        · exact hres_all tw h
      have hstep_y : stepFn y (pairWord [true] (encodePairList d)) ctx =
          pairWord [true] (pairListConcatW (encodePairList d)
            (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) := by
        dsimp only [stepFn]
        rw [hctx_fst, hctx_sf, hctx_ss, fstWord_pairWord, sndWord_pairWord, hy_ok]
        simp
      obtain ⟨ih_fst, ih_chk, ih_eq⟩ := ih (fun z hz => hspec z (by simp [hz])) _ hcat_chk
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.foldl_cons, hstep_y] using ih_fst
      · simpa [List.foldl_cons, hstep_y] using ih_chk
      · simp only [List.foldl_cons, List.foldr_cons, hstep_y]
        refine ih_eq.trans ?_
        have hcat_dec : decodeQPoly n (pairListConcatW (encodePairList d)
            (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) =
            (decodeQPoly n (encodePairList d)).add
              (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) := by
          rw [hry, decodeQPoly_concat, ← hry]
        rw [hcat_dec]
        exact QMLPoly.add_assoc_equiv _ _ _
  have hju_ok : ∀ y ∈ juPairs,
      fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y) = [true] := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨h, hh, rfl⟩
    exact (hmkJu_spec h hh).2.1
  have hax_ok : ∀ y ∈ axPairs,
      fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y) = [true] := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨t, _, rfl⟩
    exact (hmkAx_spec ⟨t.1, hmem_ax t.1 t.2⟩ t.2).2.1
  have hent_ok : ∀ y ∈ entries,
      fstWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y) = [true] := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hju_ok y h
    · exact hax_ok y h
  obtain ⟨hfst, hchk, heqv⟩ := hfold_ok entries hent_ok [] (checkQPolyW_encodeQPoly (QMLPoly.zero n))
  have hzero_dec : (decodeQPoly n []).Equiv (QMLPoly.zero n) :=
    decodeQPoly_encodeQPoly (QMLPoly.zero n) ▸ QMLPoly.Equiv.refl _
  have hju_sum : (juPairs.foldr (fun y acc =>
      QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
      (QMLPoly.zero n)).Equiv
      (QMLPoly.ofMLPoly (π.juntaTerms.foldr
        (fun h acc => MLPoly.add (MLPoly.scale (h.coeff : Int) h.junta.toMLPoly) acc) (MLPoly.zero n))) := by
    dsimp only [juPairs]
    have hrec : ∀ (js : List (SAJuntaTerm n)) (hjs : ∀ h ∈ js, h ∈ π.juntaTerms),
        ((js.map fun h => mkJu h (saBuildChain (dedupLits h.junta.lits) (MLPoly.one n))).foldr
          (fun y acc => QMLPoly.add
            (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).Equiv
          (QMLPoly.ofMLPoly (js.foldr
            (fun h acc => MLPoly.add (MLPoly.scale (h.coeff : Int) h.junta.toMLPoly) acc)
            (MLPoly.zero n))) := by
      intro js hjs
      induction js with
      | nil => exact QMLPoly.Equiv.refl _
      | cons h hs ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hspec_h := hmkJu_spec h (hjs h (by simp))
        have ih' := ih (fun h' hh' => hjs h' (by simp [hh']))
        exact (QMLPoly.equiv_add hspec_h.2.2 ih').trans (QMLPoly.ofMLPoly_add_equiv _ _).symm
    exact hrec π.juntaTerms (fun _ hh => hh)
  have hax_sum : (axPairs.foldr (fun y acc =>
      QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
      (QMLPoly.zero n)).Equiv
      (QMLPoly.ofMLPoly (π.axiomTerms.foldr
        (fun t acc => MLPoly.add (MLPoly.scale (t.coeff : Int)
          (t.junta.toMLPoly.mul (clausePoly t.clause))) acc) (MLPoly.zero n))) := by
    dsimp only [axPairs, axMem]
    have hax_gen : ∀ (xs : List {x : SAAxiomTerm n // x ∈ π.axiomTerms}),
        ((xs.map fun t => mkAx ⟨t.1, hmem_ax t.1 t.2⟩
            (saBuildChain (dedupLits t.1.junta.lits) (MLPoly.one n))).foldr
          (fun y acc => QMLPoly.add
            (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).Equiv
          (QMLPoly.ofMLPoly ((xs.map Subtype.val).foldr
            (fun t acc => MLPoly.add (MLPoly.scale (t.coeff : Int)
              (t.junta.toMLPoly.mul (clausePoly t.clause))) acc) (MLPoly.zero n))) := by
      intro xs
      induction xs with
      | nil => exact QMLPoly.Equiv.refl _
      | cons t ts ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hspec_t := hmkAx_spec ⟨t.1, hmem_ax t.1 t.2⟩ t.2
        exact (QMLPoly.equiv_add hspec_t.2.2 ih).trans (QMLPoly.ofMLPoly_add_equiv _ _).symm
    have hval : π.axiomTerms.attach.map Subtype.val = π.axiomTerms := by
      simp [List.attach_map_val]
    have hfin := hax_gen π.axiomTerms.attach
    rw [hval] at hfin
    exact hfin
  have hzero_add : ∀ z : QMLPoly n, ((QMLPoly.zero n).add z).Equiv z := fun z => by
    dsimp only [QMLPoly.zero, QMLPoly.add]
    exact QMLPoly.Equiv.refl _
  have hfoldr_add : ∀ (xs : List BWord) (z : QMLPoly n),
      (xs.foldr (fun y acc =>
        QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc) z).Equiv
        ((xs.foldr (fun y acc =>
          QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).add z) := by
    intro xs z
    induction xs with
    | nil => exact (hzero_add z).symm
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact (QMLPoly.equiv_add (QMLPoly.Equiv.refl _) ih).trans (QMLPoly.add_assoc_equiv _ _ _).symm
  let pfBodyW := pairWord (encodeNatB π.denom) (encodePairList entries)
  have hcomb_eqv : (decodeQPoly n (sndWord (entries.foldl (fun st y => stepFn y st ctx)
      (pairWord [true] [])))).Equiv (QMLPoly.ofMLPoly (MLPoly.const n (-(π.denom : Int)))) := by
    refine heqv.trans ((QMLPoly.equiv_add hzero_dec (QMLPoly.Equiv.refl _)).trans ((hzero_add _).trans ?_))
    have happ : (entries.foldr (fun y acc =>
        QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
        (QMLPoly.zero n)).Equiv
        ((juPairs.foldr (fun y acc =>
          QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).add
          (axPairs.foldr (fun y acc =>
            QMLPoly.add (decodeQPoly n (sndWord (evalSAEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
            (QMLPoly.zero n))) := by
      dsimp only [entries]
      rw [List.foldr_append]
      exact hfoldr_add juPairs _
    refine happ.trans ?_
    refine (QMLPoly.equiv_add hju_sum hax_sum).trans ?_
    refine (QMLPoly.add_comm_equiv _ _).trans ?_
    refine (QMLPoly.ofMLPoly_add_equiv _ _).symm.trans ?_
    have hsa_eqv : (saCombPoly π.axiomTerms π.juntaTerms).Equiv (MLPoly.const n (-(π.denom : Int))) :=
      (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    exact QMLPoly.ofMLPoly_equiv_of_equiv hsa_eqv
  have hchk_body : checkSAEntriesW (unary n) (encodeCNFW cnf) pfBodyW = true := by
    dsimp only [checkSAEntriesW, pfBodyW]
    have hden_ne : (encodeNatB π.denom).isEmpty = false := by
      cases he : (encodeNatB π.denom).isEmpty
      · rfl
      · have hnil := List.isEmpty_iff.mp he
        have hd := decodeNatB_encodeNatB π.denom
        rw [hnil] at hd
        have h0 : decodeNatB [] = 0 := rfl
        have hpos := π.denom_pos
        omega
    have hneg_canon : isCanonRatB (negRatB (encodeRatOfNatB (encodeNatB π.denom))) = true :=
      (negRatB_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB π.denom))).1
    have hconst_spec := constQPolyW_spec (n := n) hneg_canon
    have hqeq : qPolyEqW (sndWord (entries.foldl (fun st y => stepFn y st ctx) (pairWord [true] [])))
        (constQPolyW (negRatB (encodeRatOfNatB (encodeNatB π.denom)))) = true := by
      refine (qPolyEqW_iff hchk hconst_spec.1).mpr ?_
      refine hcomb_eqv.trans ?_
      refine QMLPoly.Equiv.trans ?_ hconst_spec.2.symm
      have hrat_val : decodeRatB (negRatB (encodeRatOfNatB (encodeNatB π.denom))) =
          (-(π.denom : Int) : ℚ) := by
        rw [(negRatB_spec (isCanonRatB_encodeRatOfNatB (isCanonNatB_encodeNatB π.denom))).2,
          decodeRatB_encodeRatOfNatB, decodeNatB_encodeNatB]
        norm_num
      rw [hrat_val]
      exact QMLPoly.ofMLPoly_const_equiv (-(π.denom : Int))
    have hc_rev : pairListReverseW (encodeCNFW cnf) = cnfRev := by
      dsimp only [encodeCNFW, cnfRev]
      exact pairListReverseW_encode _
    have hc_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
      dsimp only [encodeCNFW]
      rw [pairListLenW_encode, List.length_map]
    have hst_eq : pairListStateFoldl
        (fun entryW st ctx' =>
          let res := evalSAEntryW (fstWord ctx') (fstWord (sndWord ctx')) (sndWord (sndWord ctx')) entryW
          let ok := (fstWord st == [true]) && (fstWord res == [true])
          pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else []))
        (encodePairList entries) (pairWord [true] [])
        (pairWord (unary n) (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))) =
        entries.foldl (fun st y => stepFn y st ctx) (pairWord [true] []) := by
      rw [hc_len, hc_rev, pairListStateFoldl_encode]
    have hdec_t : decide True = true := rfl
    simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
      isCanonNatB_encodeNatB, hden_ne, decodePairList_encode, Bool.not_false, Bool.and_true,
      Bool.true_and, ↓reduceIte, hdec_t]
    rw [hst_eq, hfst, hqeq]
    decide
  refine ⟨pfBodyW, ?_, hchk_body⟩
  let Z := π.size + (encodeCNFW cnf).length + n + 2
  have hfold_step_mono : ∀ {α : Type} (xs : List α) (g : α → Nat) (init : Nat),
      init + xs.length ≤ xs.foldl (fun s x => s + g x + 1) init := by
    intro α xs g
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (init + g x + 1)
      omega
  have hfold_step_mem : ∀ {α : Type} (xs : List α) (g : α → Nat) (init : Nat) {x : α},
      x ∈ xs → init + g x + 1 ≤ xs.foldl (fun s y => s + g y + 1) init := by
    intro α xs g
    induction xs with
    | nil => intro _ _ hx; simp at hx
    | cons y ys ih =>
      intro init x hx
      simp only [List.foldl_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hys
      · have h0 := hfold_step_mono ys g (init + g x + 1)
        omega
      · have h1 := ih (init + g y + 1) hys
        omega
  have hfold_ge_init : ∀ {α : Type} (xs : List α) (g : α → Nat) (init : Nat),
      init ≤ xs.foldl (fun s x => s + g x + 1) init := by
    intro α xs g init
    have := hfold_step_mono xs g init
    omega
  have hlog_ju : ∀ h ∈ π.juntaTerms, Nat.log2 h.coeff + 1 ≤ π.size := by
    intro h hh
    dsimp only [SAProof.size]
    have h1 := hfold_step_mem π.juntaTerms (fun h => h.coeff.log2 + 1 + h.junta.lits.length) 0 hh
    have heq : π.juntaTerms.foldl (fun s h => s + (h.coeff.log2 + 1) + h.junta.lits.length + 1) 0 =
        π.juntaTerms.foldl (fun s h => s + (h.coeff.log2 + 1 + h.junta.lits.length) + 1) 0 := by
      congr 1; funext s h; omega
    omega
  have hlog_ax : ∀ t ∈ π.axiomTerms, Nat.log2 t.coeff + 1 ≤ π.size := by
    intro t ht
    dsimp only [SAProof.size]
    have h1 := hfold_step_mem π.axiomTerms
      (fun t => t.coeff.log2 + 1 + t.junta.lits.length + t.clause.length) 0 ht
    have heq : π.axiomTerms.foldl
          (fun s t => s + (t.coeff.log2 + 1) + t.junta.lits.length + t.clause.length + 1) 0 =
        π.axiomTerms.foldl
          (fun s t => s + (t.coeff.log2 + 1 + t.junta.lits.length + t.clause.length) + 1) 0 := by
      congr 1; funext s t; omega
    omega
  have hlen_ju_ax : π.juntaTerms.length + π.axiomTerms.length ≤ π.size := by
    dsimp only [SAProof.size]
    have h1 := hfold_step_mono π.juntaTerms (fun h => h.coeff.log2 + 1 + h.junta.lits.length) 0
    have h2 := hfold_step_mono π.axiomTerms
      (fun t => t.coeff.log2 + 1 + t.junta.lits.length + t.clause.length) 0
    have heq1 : π.juntaTerms.foldl (fun s h => s + (h.coeff.log2 + 1) + h.junta.lits.length + 1) 0 =
        π.juntaTerms.foldl (fun s h => s + (h.coeff.log2 + 1 + h.junta.lits.length) + 1) 0 := by
      congr 1; funext s h; omega
    have heq2 : π.axiomTerms.foldl
          (fun s t => s + (t.coeff.log2 + 1) + t.junta.lits.length + t.clause.length + 1) 0 =
        π.axiomTerms.foldl
          (fun s t => s + (t.coeff.log2 + 1 + t.junta.lits.length + t.clause.length) + 1) 0 := by
      congr 1; funext s t; omega
    omega
  have hden_log : Nat.log2 π.denom + 1 ≤ π.size := by dsimp only [SAProof.size]; omega
  have hpow : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
  have hD_pos : 1 ≤ D + 1 := Nat.succ_pos D
  have hent_each : ∀ y ∈ entries,
      y.length ≤ 256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) + 16 * Z + 48 := by
    intro y hy
    let X := (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8)
    have htargetX : 256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) = 256 * X := by
      dsimp only [X]; ring
    rw [htargetX]
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_map.mp h with ⟨ju, hju, rfl⟩
      let ls := dedupLits ju.junta.lits
      have hdeg_le : ls.length ≤ D := Nat.le_trans (SAProof.juntaTerm_deg_le π hju) hD
      have hneg_le : negLitCount ls ≤ min Cneg D := by
        have h1 := Nat.le_trans (negLitCount_dedupLits_le ju.junta.lits) (hnegJ ju hju)
        have h2 : negLitCount ls ≤ D := by
          dsimp only [negLitCount]
          exact Nat.le_trans (List.length_filter_le _ _) hdeg_le
        exact Nat.le_min.mpr ⟨h1, h2⟩
      obtain ⟨hq_len, hq_bd0, _⟩ :=
        saBuildChain_spec_neg ls 0 (MLPoly.one n) hdeg_le (Nat.min_le_right Cneg D)
          (by simpa using hneg_le) (by simp [MLPoly.one]) (by simp [saTotalAbsCoeff, MLPoly.one, intSum])
      have hmin_pow : 2 ^ min Cneg D ≤ 2 ^ Cneg := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.min_le_left Cneg D)
      have hq_bd : ∀ w ∈ saBuildChain ls (MLPoly.one n),
          w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := fun w hw =>
        Nat.le_trans (hq_bd0 w hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmin_pow))
      have hlits := saLitsPairList_length_le ls hdeg_le
      have hqs := saChainPairList_length_le_neg ls hdeg_le _ hq_len hq_bd
      have hcoeff := encodeNatB_length_le_log2 ju.coeff
      have hlog := hlog_ju ju hju
      have hn_pos : 1 ≤ D + (n + 1) ^ 2 + 8 := by omega
      have hlits2 : (encodePairList (ls.map encodeLitW)).length ≤ 7 * X := by
        have hDn : D * (n + 2) ≤ (D + 1) * (D + (n + 1) ^ 2 + 8) := by nlinarith
        have hX_ge : (D + 1) * (D + (n + 1) ^ 2 + 8) ≤ X := by
          have hm := Nat.mul_le_mul_right (D + (n + 1) ^ 2 + 8) (Nat.mul_le_mul_left (D + 1) hpow)
          dsimp only [X]; linarith
        have hle' : 7 * D * (n + 2) ≤ 7 * X := by
          have := Nat.mul_le_mul_left 7 (Nat.le_trans hDn hX_ge)
          linarith
        exact Nat.le_trans hlits hle'
      have hqs2 : (encodePairList (saBuildChain ls (MLPoly.one n))).length ≤ 100 * X :=
        hqs.trans_eq (by dsimp only [X]; ring)
      dsimp only [mkJu]
      change (pairWord [false] (pairWord (encodeNatB ju.coeff) (pairWord (encodePairList (ls.map encodeLitW))
        (encodePairList (saBuildChain ls (MLPoly.one n)))))).length ≤ 256 * X + 16 * Z + 48
      rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      have hZ_log : Nat.log2 ju.coeff ≤ Z := by omega
      omega
    · rcases List.mem_map.mp h with ⟨t, _, rfl⟩
      have htmem : t.1 ∈ π.axiomTerms := t.2
      let ls := dedupLits t.1.junta.lits
      have hdeg_le : ls.length ≤ D := by
        have ha := SAProof.axiomTerm_deg_le π htmem
        dsimp only [JuntaTerm.deg, ls] at ha ⊢
        omega
      have hneg_le : negLitCount ls ≤ min Cneg D := by
        have h1 := Nat.le_trans (negLitCount_dedupLits_le t.1.junta.lits) (hnegAx t.1 htmem)
        have h2 : negLitCount ls ≤ D := by
          dsimp only [negLitCount]
          exact Nat.le_trans (List.length_filter_le _ _) hdeg_le
        exact Nat.le_min.mpr ⟨h1, h2⟩
      obtain ⟨hq_len, hq_bd0, _⟩ :=
        saBuildChain_spec_neg ls 0 (MLPoly.one n) hdeg_le (Nat.min_le_right Cneg D)
          (by simpa using hneg_le) (by simp [MLPoly.one]) (by simp [saTotalAbsCoeff, MLPoly.one, intSum])
      have hmin_pow : 2 ^ min Cneg D ≤ 2 ^ Cneg := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.min_le_left Cneg D)
      have hq_bd : ∀ w ∈ saBuildChain ls (MLPoly.one n),
          w.length ≤ 32 * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) := fun w hw =>
        Nat.le_trans (hq_bd0 w hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmin_pow))
      have hlits := saLitsPairList_length_le ls hdeg_le
      have hqs := saChainPairList_length_le_neg ls hdeg_le _ hq_len hq_bd
      have hcoeff := encodeNatB_length_le_log2 t.1.coeff
      have hlog := hlog_ax t.1 htmem
      have hjun : (unary (cnf.idxOf t.1.clause)).length ≤ (encodeCNFW cnf).length + 1 := by
        rw [unary_length]
        have hlt : cnf.idxOf t.1.clause < cnf.length :=
          List.idxOf_lt_length_of_mem (hmem_ax t.1 htmem)
        have hcl_len : cnf.length ≤ (encodeCNFW cnf).length := by
          dsimp only [encodeCNFW]
          have hcl := length_le_encodePairList (cnf.map encodeClauseW)
          rw [List.length_map] at hcl
          exact hcl
        omega
      have hn_pos : 1 ≤ D + (n + 1) ^ 2 + 8 := by omega
      have hlits2 : (encodePairList (ls.map encodeLitW)).length ≤ 7 * X := by
        have hDn : D * (n + 2) ≤ (D + 1) * (D + (n + 1) ^ 2 + 8) := by nlinarith
        have hX_ge : (D + 1) * (D + (n + 1) ^ 2 + 8) ≤ X := by
          have hm := Nat.mul_le_mul_right (D + (n + 1) ^ 2 + 8) (Nat.mul_le_mul_left (D + 1) hpow)
          dsimp only [X]; linarith
        have hle' : 7 * D * (n + 2) ≤ 7 * X := by
          have := Nat.mul_le_mul_left 7 (Nat.le_trans hDn hX_ge)
          linarith
        exact Nat.le_trans hlits hle'
      have hqs2 : (encodePairList (saBuildChain ls (MLPoly.one n))).length ≤ 100 * X :=
        hqs.trans_eq (by dsimp only [X]; ring)
      dsimp only [mkAx]
      change (pairWord [true] (pairWord (encodeNatB t.1.coeff) (pairWord (unary (cnf.idxOf t.1.clause))
        (pairWord (encodePairList (ls.map encodeLitW))
          (encodePairList (saBuildChain ls (MLPoly.one n))))))).length ≤ 256 * X + 16 * Z + 48
      rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      have hZ_log : Nat.log2 t.1.coeff ≤ Z := by omega
      have hZ_cnf : (encodeCNFW cnf).length ≤ Z := by omega
      omega
  have hent_len : entries.length ≤ Z := by
    dsimp only [entries, juPairs, axPairs, axMem]
    rw [List.length_append, List.length_map, List.length_map, List.length_attach]
    omega
  have hent_sum : (entries.map List.length).sum ≤
      entries.length * (256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) + 16 * Z + 48) := by
    have hgen : ∀ (xs : List BWord) (M : Nat), (∀ x ∈ xs, x.length ≤ M) →
        (xs.map List.length).sum ≤ xs.length * M := by
      intro xs M hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hxs x (by simp)
        have h2 := ih (fun y hy => hxs y (by simp [hy]))
        nlinarith
    exact hgen entries _ hent_each
  have hpl := encodePairList_length_le entries
  have hden_len : (encodeNatB π.denom).length ≤ Z := by
    have := encodeNatB_length_le_log2 π.denom; omega
  have hZ_pos : 2 ≤ Z := by omega
  have hD_z : D + (n + 1) ^ 2 + 8 ≤ 3 * (D + 1) * Z ^ 2 := by
    have hn2 : n + 1 ≤ Z := by omega
    have hnn : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hn2 2
    have h8 : 8 ≤ 2 * Z ^ 2 := by nlinarith
    have hDZ : D ≤ D * Z ^ 2 := by nlinarith
    nlinarith
  have hbound_each : 256 * (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) + 16 * Z + 48 ≤
      1024 * (D + 1) ^ 2 * 2 ^ Cneg * Z ^ 2 := by
    have h1 : (D + 1) * 2 ^ Cneg * (D + (n + 1) ^ 2 + 8) ≤
        3 * (D + 1) ^ 2 * 2 ^ Cneg * Z ^ 2 := by
      have hDZ := Nat.mul_le_mul_left ((D + 1) * 2 ^ Cneg) hD_z
      nlinarith
    have h16 : 16 * Z + 48 ≤ 32 * Z ^ 2 := by nlinarith
    have hDC_pos : 1 ≤ (D + 1) ^ 2 * 2 ^ Cneg := Nat.mul_pos (Nat.pow_pos hD_pos) hpow
    have hmul32 : 32 * Z ^ 2 ≤ (D + 1) ^ 2 * 2 ^ Cneg * (32 * Z ^ 2) := by
      simpa using Nat.mul_le_mul_right (32 * Z ^ 2) hDC_pos
    nlinarith
  let B := (D + 1) ^ 2 * 2 ^ Cneg * Z ^ 3
  have hsum2 : (entries.map List.length).sum ≤ 1024 * B := by
    have ha := Nat.mul_le_mul hent_len hbound_each
    have hle := Nat.le_trans hent_sum ha
    have hmul_eq : Z * (1024 * (D + 1) ^ 2 * 2 ^ Cneg * Z ^ 2) = 1024 * B := by
      dsimp only [B]; ring
    exact hle.trans_eq hmul_eq
  have hZ3 : 8 ≤ Z ^ 3 := by nlinarith
  have hDC_pos : 1 ≤ (D + 1) ^ 2 * 2 ^ Cneg := Nat.mul_pos (Nat.pow_pos hD_pos) hpow
  have hDZ3 : 8 ≤ B := by
    simpa [B] using Nat.mul_le_mul hDC_pos hZ3
  have hZ_le_DZ3 : Z ≤ B := by
    have hZ_le_Z3 : Z ≤ Z ^ 3 := by nlinarith
    simpa [B] using Nat.mul_le_mul hDC_pos hZ_le_Z3
  have htarget : 16384 * (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 =
      16384 * B := by
    dsimp only [B, Z]; ring
  rw [htarget]
  dsimp only [pfBodyW]
  rw [pairWord_length]
  omega

/-- Sparse negative-literal completeness of `saVerifier`: any `π : SAProof cnf` with `π.degree ≤ D`
and at most `Cneg` negated literals per junta compiles to an accepted proof word of length
`≤ 32768 * (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`, avoiding
exponential blowup in `D` when `Cneg = O(1)` even if `D = Θ(n)`. -/
theorem saVerifier_complete_cnf_negCount {n D Cneg : Nat} (cnf : CNF n) (π : SAProof cnf)
    (hD : π.degree ≤ D)
    (hnegJ : ∀ h ∈ π.juntaTerms, (h.junta.lits.filter (fun l => !l.sign)).length ≤ Cneg)
    (hnegAx : ∀ t ∈ π.axiomTerms, (t.junta.lits.filter (fun l => !l.sign)).length ≤ Cneg) :
    ∃ pf : BWord,
      pf.length ≤
        32768 * (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      saVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨bodyW, hlen, hchk⟩ := checkSAEntriesW_complete_neg cnf π hD hnegJ hnegAx
  refine ⟨pairWord [false] bodyW, ?_, ?_⟩
  · rw [pairWord_length, List.length_singleton]
    let B := (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3
    have h1 : 1 ≤ B :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (Nat.one_le_pow Cneg 2 (by decide)))
        (Nat.one_le_pow 3 _ (by omega))
    have hlenB : bodyW.length ≤ 16384 * B := hlen.trans_eq (by dsimp only [B]; ring)
    have h32 : 32768 * (D + 1) ^ 2 * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 =
        32768 * B := by dsimp only [B]; ring
    rw [h32]; omega
  · rw [saVerifier_accepts_formula_iff]
    dsimp only [checkSAProofWord]
    simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
    exact hchk

/-- Sparse negative-literal polynomial expansion bound for `JuntaTerm.toMLPoly`: if a junta `J`
has at most `Cneg` negated literals, then `J.toMLPoly` has at most `2 ^ Cneg` monomials and every
integer coefficient satisfies `mc.2.natAbs ≤ 2 ^ Cneg`, independent of the total degree `J.deg`. -/
theorem junta_negCount_toMLPoly_bounds {n Cneg : Nat} (J : JuntaTerm n)
    (hneg : (J.lits.filter (fun l => !l.sign)).length ≤ Cneg) :
    J.toMLPoly.terms.length ≤ 2 ^ Cneg ∧ ∀ mc ∈ J.toMLPoly.terms, mc.2.natAbs ≤ 2 ^ Cneg := by
  have hfold : ∀ (ls : List (Lit n)),
      let p := ls.foldr (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n)
      p.terms.length ≤ 2 ^ negLitCount ls ∧ saTotalAbsCoeff p ≤ 2 ^ negLitCount ls := by
    intro ls
    induction ls with
    | nil =>
      simp only [List.foldr_nil, negLitCount, List.filter_nil, List.length_nil, pow_zero]
      exact ⟨by simp [MLPoly.one], by simp [saTotalAbsCoeff, MLPoly.one, intSum]⟩
    | cons l rest ih =>
      rcases ih with ⟨ih_len, ih_abs⟩
      rw [List.foldr_cons, negLitCount_cons]
      cases hsign : l.sign
      · have h1 := sa_lit_mul_compress_terms_le l
          (rest.foldr (fun x acc => ((litPoly x).mul acc).compress) (MLPoly.one n))
        have h2 := saTotalAbsCoeff_lit_mul_compress_le l
          (rest.foldr (fun x acc => ((litPoly x).mul acc).compress) (MLPoly.one n))
        simp only [hsign, ↓reduceIte, Bool.false_eq_true]
        rw [Nat.add_comm 1 (negLitCount rest), Nat.pow_succ]
        omega
      · have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
        rw [hl_eq]
        have h1 := sa_pos_lit_mul_compress_terms_le l.var
          (rest.foldr (fun x acc => ((litPoly x).mul acc).compress) (MLPoly.one n))
        have h2 := saTotalAbsCoeff_pos_lit_mul_le l.var
          (rest.foldr (fun x acc => ((litPoly x).mul acc).compress) (MLPoly.one n))
        simp only [hsign, ↓reduceIte, Nat.zero_add]
        exact ⟨Nat.le_trans h1 ih_len, Nat.le_trans h2 ih_abs⟩
  have hdef : J.toMLPoly = (dedupLits J.lits).foldr
      (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n) := by
    dsimp only [JuntaTerm.toMLPoly]
    induction dedupLits J.lits with
    | nil => rfl
    | cons l rest ih =>
      change ((litPoly l).mul _).compress = ((litPoly l).mul _).compress
      rw [ih]
  rcases hfold (dedupLits J.lits) with ⟨hlen, habs⟩
  have hneg_dd : negLitCount (dedupLits J.lits) ≤ Cneg :=
    Nat.le_trans (negLitCount_dedupLits_le J.lits) hneg
  have hpow : 2 ^ negLitCount (dedupLits J.lits) ≤ 2 ^ Cneg :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hneg_dd
  rw [← hdef] at hlen habs
  exact ⟨Nat.le_trans hlen hpow, fun mc hmc => Nat.le_trans (natAbs_le_saTotalAbsCoeff hmc) (Nat.le_trans habs hpow)⟩
