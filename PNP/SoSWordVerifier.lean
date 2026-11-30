import PNP.SAAndSoSWordVerifiers

/-!
# Clocked Sum-of-Squares Word Verifier (`sosSystem`, `sosVerifier`)

This module constructs the deterministic polynomial-time (`CorePolyTimeFn` / clocked
`BinaryMachine`) Cook–Reckhow proof verifier over `SATCertificate.satWord` (`ClockedVerifierFor
coSatWord`) for static **Sum-of-Squares (`sosVerifier`)** atop `PNP.BinaryRatPolyWordCore` and
`PNP.SAAndSoSWordVerifiers`:

1. **Entry & Proof-Body Verification (`evalSoSEntryW`, `checkSoSEntriesW`):**
   - Verifies `[false]` square terms `c_i * q_i^2` (`0 ≤ c_i` via `nonnegRatB`) and `[true]`
     clause-axiom terms `d_j * r_j^2 * clausePoly(C_j)` (`0 ≤ d_j`, valid clause index `j < |cnf|`)
     against `-1` over canonical `QPolyW` words.
   - Establishes `CorePolyTimeFn` computability (`core_checkSoSProofWord`), `SoSProof` extraction
     (`sosVerifier_accepts_cnf_sound` with `π.monomialSize ≤ π.termCount ≤ pf.length`), rational
     bit-bounded completeness (`sosVerifier_complete_cnf`), and `SA → SoS` sparse negative-literal
     completeness (`sosVerifier_complete_of_saProof_negCount`) avoiding `2 ^ D` blowup when juntas
     contain `O(1)` negated literals.
2. **Cook–Reckhow Packaging (`sosSystem`, `sosVerifier`):**
   - Enforces `[false]` + `checkSoSEntriesW` on canonical CNF instances (`isAlgCanonCNFW x = true`)
     and `[true]` + `dagResVerifier` fallback off canonical CNFs, yielding `ClockedVerifierFor
     coSatWord`.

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

namespace PNP.SoSWordVerifier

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
open PNP.SAAndSoSWordVerifiers
open PNP.HeytingRefutationLattice

/-! ## Section 1: Sum-of-Squares Entry Evaluator (`evalSoSEntryW`) -/

/-- Evaluate one static Sum-of-Squares proof entry `entryW` against `nW = unary n`,
`cnfLenW = unary cnf.length`, and `cnfRev = encodePairList (cnf.map encodeClauseW).reverse`.
Tag `[false]` checks a nonnegative rational square `c_i * q_i^2`; tag `[true]` checks a
nonnegative rational square-multiplied clause axiom `d_j * r_j^2 * clausePoly(C_j)`. Returns
`pairWord [true] qW_out` on success or `pairWord [false] []` on rejection. -/
def evalSoSEntryW (nW cnfLenW cnfRev entryW : BWord) : BWord :=
  if !(unpairWord entryW).isSome then pairWord [false] []
  else if fstWord entryW == [false] then
    let body := sndWord entryW
    let cW := fstWord body
    let qW := sndWord body
    if (unpairWord body).isSome && nonnegRatB cW && checkQPolyW nW qW then
      pairWord [true] (scaleQPolyW cW (mulQPolyW qW qW))
    else pairWord [false] []
  else if fstWord entryW == [true] then
    let body := sndWord entryW
    let dW := fstWord body
    let rest := sndWord body
    let jW := fstWord rest
    let rW := sndWord rest
    if (unpairWord body).isSome && (unpairWord rest).isSome && nonnegRatB dW &&
        (isUnaryWordBool jW && isUnaryWordBool cnfLenW && decide (jW.length < cnfLenW.length)) &&
        checkQPolyW nW rW then
      let clW := getRevWord cnfLenW cnfRev jW
      pairWord [true] (scaleQPolyW dW (mulQPolyW (mulQPolyW rW rW) (clauseQPolyW clW)))
    else pairWord [false] []
  else pairWord [false] []

private theorem sos_core_evalSoSEntryW_of {fn fclen fcrev fentry : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hclen : CorePolyTimeFn fclen)
    (hcrev : CorePolyTimeFn fcrev) (hentry : CorePolyTimeFn fentry) :
    CorePolyTimeFn fun x => evalSoSEntryW (fn x) (fclen x) (fcrev x) (fentry x) := by
  let p_body := core_snd_of hentry
  let p_c0 := core_fst_of p_body
  let p_q0 := core_snd_of p_body
  let p_d1 := core_fst_of p_body
  let p_rest1 := core_snd_of p_body
  let p_j1 := core_fst_of p_rest1
  let p_r1 := core_snd_of p_rest1
  let p_ok0 := core_andW (core_andW (core_unpair_isSome_of p_body) (core_nonnegRatB_of p_c0))
    (core_checkQPolyW_of hn p_q0)
  let p_res0 := core_pair (core_const [true])
    (core_scaleQPolyW_of p_c0 (core_mulQPolyW_of p_q0 p_q0))
  let p_ok1 := core_andW
    (core_andW (core_andW (core_andW (core_unpair_isSome_of p_body) (core_unpair_isSome_of p_rest1))
      (core_nonnegRatB_of p_d1)) (core_unaryLT_of p_j1 hclen))
    (core_checkQPolyW_of hn p_r1)
  let p_cl1 := core_getRevWord_of hclen hcrev p_j1
  let p_res1 := core_pair (core_const [true])
    (core_scaleQPolyW_of p_d1
      (core_mulQPolyW_of (core_mulQPolyW_of p_r1 p_r1) (core_clauseQPolyW_of p_cl1)))
  let p_bad := core_const (pairWord [false] [])
  have h0 := core_iteBool p_ok0 p_res0 p_bad
  have h1 := core_iteBool p_ok1 p_res1 p_bad
  have htag1 := core_iteBool (core_eq (core_fst_of hentry) (core_const [true])) h1 p_bad
  have htag0 := core_iteBool (core_eq (core_fst_of hentry) (core_const [false])) h0 htag1
  have htop := core_iteBool (core_notW (core_unpair_isSome_of hentry)) p_bad htag0
  exact htop.of_eq fun x => by
    dsimp only [evalSoSEntryW]

private theorem sos_evalSoSEntryW_sound {n : Nat} (cnf : CNF n) {entryW : BWord}
    (hok : fstWord (evalSoSEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW) = [true]) :
    let qW_out := sndWord (evalSoSEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW)
    checkQPolyW (unary n) qW_out = true ∧
      ((∃ t : SoSSquareTerm n, t.poly.terms.length ≤ entryW.length ∧
          (decodeQPoly n qW_out).Equiv ((t.poly.mul t.poly).scale t.coeff)) ∨
        (∃ t : SoSAxiomTerm n, t.clause ∈ cnf ∧ t.mult.terms.length ≤ entryW.length ∧
          (decodeQPoly n qW_out).Equiv
            (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff))) := by
  have hbad : fstWord (pairWord [false] []) ≠ [true] := by
    rw [fstWord_pairWord]; decide
  dsimp only [evalSoSEntryW] at hok ⊢
  cases hunp : (unpairWord entryW).isSome
  · simp [hunp] at hok
  · simp only [hunp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases htag0 : (fstWord entryW == [false])
    · cases htag1 : (fstWord entryW == [true])
      · simp [htag0, htag1] at hok
      · simp only [htag0, Bool.false_eq_true, ↓reduceIte, htag1] at hok ⊢
        let body := sndWord entryW
        let dW := fstWord body
        let rest := sndWord body
        let jW := fstWord rest
        let rW := sndWord rest
        cases hcond : ((unpairWord body).isSome && (unpairWord rest).isSome && nonnegRatB dW &&
            (isUnaryWordBool jW && isUnaryWordBool (unary cnf.length) &&
              decide (jW.length < (unary cnf.length).length)) &&
            checkQPolyW (unary n) rW)
        · rw [hcond] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          exact absurd hok hbad
        · simp only [hcond, ↓reduceIte, sndWord_pairWord]
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨⟨⟨_, _⟩, hd⟩, hult⟩, hr⟩
          rw [Bool.and_eq_true, Bool.and_eq_true] at hult
          rcases hult with ⟨⟨hj_un, _⟩, hlt⟩
          obtain ⟨j, hjW⟩ := (isUnaryWordBool_iff jW).mp hj_un
          have hj_lt : j < cnf.length := by
            have hlt' : jW.length < (unary cnf.length).length := of_decide_eq_true hlt
            rw [hjW, unary_length, unary_length] at hlt'
            omega
          have hget_cl : getRevWord (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse) jW = encodeClauseW cnf[j] := by
            have hrev0 := getRevWord_eq (xs := cnf.map encodeClauseW) (idx := j)
              (by simpa [List.length_map] using hj_lt)
            rw [hjW, show cnf.length = (cnf.map encodeClauseW).length from (List.length_map ..).symm]
            exact hrev0.trans (List.getElem_map ..)
          have hd_spec := nonnegRatB_iff.mp hd
          have hcl_spec := clauseQPolyW_spec cnf[j]
          have hrr := mulQPolyW_spec hr hr
          have hprod := mulQPolyW_spec hrr.1 (hget_cl.symm ▸ hcl_spec.1)
          have hsc := scaleQPolyW_spec hd_spec.1 hprod.1
          refine ⟨hsc.1, Or.inr ⟨⟨decodeRatB dW, hd_spec.2, decodeQPoly n rW, cnf[j]⟩,
            List.getElem_mem hj_lt, ?_, ?_⟩⟩
          · have hr_len := decodeQPoly_terms_length_le n rW
            have h1 : rW.length ≤ rest.length := sndWord_length_le rest
            have h2 : rest.length ≤ body.length := sndWord_length_le body
            have h3 : body.length ≤ entryW.length := sndWord_length_le entryW
            exact Nat.le_trans hr_len (Nat.le_trans h1 (Nat.le_trans h2 h3))
          · refine hsc.2.trans (QMLPoly.equiv_scale (decodeRatB dW) ?_)
            refine hprod.2.trans (QMLPoly.equiv_mul hrr.2 ?_)
            rw [hget_cl]
            exact hcl_spec.2
    · simp only [htag0, ↓reduceIte] at hok ⊢
      let body := sndWord entryW
      let cW := fstWord body
      let qW := sndWord body
      cases hcond : ((unpairWord body).isSome && nonnegRatB cW && checkQPolyW (unary n) qW)
      · rw [hcond] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact absurd hok hbad
      · simp only [hcond, ↓reduceIte, sndWord_pairWord]
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨_, hc⟩, hq⟩
        have hc_spec := nonnegRatB_iff.mp hc
        have hqq := mulQPolyW_spec hq hq
        have hsc := scaleQPolyW_spec hc_spec.1 hqq.1
        refine ⟨hsc.1, Or.inl ⟨⟨decodeRatB cW, hc_spec.2, decodeQPoly n qW⟩, ?_, ?_⟩⟩
        · have hq_len := decodeQPoly_terms_length_le n qW
          have h1 : qW.length ≤ body.length := sndWord_length_le body
          have h2 : body.length ≤ entryW.length := sndWord_length_le entryW
          exact Nat.le_trans hq_len (Nat.le_trans h1 h2)
        · exact hsc.2.trans (QMLPoly.equiv_scale (decodeRatB cW) hqq.2)

/-! ## Section 2: Proof-Body Verification (`checkSoSEntriesW`) -/

private def sosEntryStep (entryW st ctx : BWord) : BWord :=
  let res := evalSoSEntryW (fstWord ctx) (fstWord (sndWord ctx)) (sndWord (sndWord ctx)) entryW
  let ok := (fstWord st == [true]) && (fstWord res == [true])
  pairWord [ok] (if ok then pairListConcatW (sndWord st) (sndWord res) else [])

private theorem sos_foldl_add_eq_sum {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun s x => s + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- Check a canonical Sum-of-Squares proof body word `entriesW = encodePairList entries` against
`nW = unary n` and `cnfW = encodeCNFW cnf`. Verifies that every entry produces a valid nonnegative
square or clause-axiom term and that the sum of decoded polynomials equals `-1`. -/
def checkSoSEntriesW (nW cnfW entriesW : BWord) : Bool :=
  if (decodePairList entriesW).isSome then
    let st :=
      pairListStateFoldl sosEntryStep entriesW (pairWord [true] [])
        (pairWord nW (pairWord (pairListLenW cnfW) (pairListReverseW cnfW)))
    (fstWord st == [true]) && qPolyEqW (sndWord st) (constQPolyW (encodeRatB (-1)))
  else false

private theorem sos_core_entriesFold_of {fn fcnf fentries : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hentries : CorePolyTimeFn fentries) :
    CorePolyTimeFn fun u =>
      pairListStateFoldl sosEntryStep (fentries u) (pairWord [true] [])
        (pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)))) := by
  let ctxFn : BWord → BWord := fun u =>
    pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)))
  have hctxFn : CorePolyTimeFn ctxFn :=
    core_pair hn (core_pair (core_pairListLenW_of hcnf) (core_pairListReverseW_of hcnf))
  have hstep : CorePolyTimeFn fun q => sosEntryStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)) := by
    let p_ent := core_fst
    let p_st := core_fst_of core_snd
    let p_ctx := core_snd_of core_snd
    let p_res := sos_core_evalSoSEntryW_of (core_fst_of p_ctx) (core_fst_of (core_snd_of p_ctx))
      (core_snd_of (core_snd_of p_ctx)) p_ent
    let p_ok := core_andW (core_eq (core_fst_of p_st) (core_const [true]))
      (core_eq (core_fst_of p_res) (core_const [true]))
    have p_out := core_pair (core_iteBool p_ok (core_const [true]) (core_const [false]))
      (core_iteBool p_ok (core_pairListConcatW_of (core_snd_of p_st) (core_snd_of p_res)) (core_const []))
    exact p_out.of_eq fun q => by
      dsimp only [sosEntryStep]
      cases (fstWord (fstWord (sndWord q)) == [true] &&
          fstWord (evalSoSEntryW (fstWord (sndWord (sndWord q)))
            (fstWord (sndWord (sndWord (sndWord q))))
            (sndWord (sndWord (sndWord (sndWord q)))) (fstWord q)) == [true]) <;> rfl
  have hev_core : CorePolyTimeFn fun q =>
      evalSoSEntryW (fstWord (fstWord q)) (fstWord (sndWord (fstWord q)))
        (sndWord (sndWord (fstWord q))) (sndWord q) :=
    sos_core_evalSoSEntryW_of (core_fst_of core_fst) (core_fst_of (core_snd_of core_fst))
      (core_snd_of (core_snd_of core_fst)) core_snd
  obtain ⟨Ce, De, hCe⟩ := core_out_len_bound hev_core
  obtain ⟨Cc, Dc, hCc⟩ := core_out_len_bound hctxFn
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hentries
  let pairFn : BWord → BWord → BWord := fun u item =>
    evalSoSEntryW (fstWord (ctxFn u)) (fstWord (sndWord (ctxFn u)))
      (sndWord (sndWord (ctxFn u))) item
  have hpair_bd : ∀ u item : BWord,
      (pairFn u item).length ≤ Ce * (2 * Cc * (u.length + 1) ^ Dc + item.length + 2) ^ De := by
    intro u item
    have h1 := hCe (pairWord (ctxFn u) item)
    have h2 := hCc u
    have hfst : fstWord (pairWord (ctxFn u) item) = ctxFn u := fstWord_pairWord _ _
    have hsnd : sndWord (pairWord (ctxFn u) item) = item := sndWord_pairWord _ _
    rw [hfst, hsnd, pairWord_length] at h1
    dsimp only [pairFn]
    refine h1.trans (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_left ?_ De))
    nlinarith
  let M : BWord → Nat := fun u =>
    Ce * (2 * Cc * (u.length + 1) ^ Dc + Cf * (u.length + 1) ^ Df + 2) ^ De
  have hstep_len : ∀ (u item : BWord), item.length ≤ (fentries u).length →
      (pairFn u item).length ≤ M u := by
    intro u item hitem
    refine (hpair_bd u item).trans (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_left ?_ De))
    have h3 := hCf u
    nlinarith
  let P : BWord → BWord → Nat → Prop := fun u st remLen =>
    ∃ sumW : BWord, (st = pairWord [true] sumW ∨ st = pairWord [false] []) ∧
      sumW.length ≤ ((fentries u).length - remLen) * M u
  have hP0 : ∀ u : BWord, P u (pairWord [true] []) (fentries u).length := fun u =>
    ⟨[], Or.inl rfl, by simp⟩
  have hPstep : ∀ (u item st : BWord) (remLen remNext : Nat),
      2 * item.length + remNext + 1 ≤ remLen → remLen ≤ (fentries u).length →
      P u st remLen → P u (sosEntryStep item st (ctxFn u)) remNext := by
    intro u item st remLen remNext hrem hle hP
    rcases hP with ⟨sumW, hst, hsum_bd⟩
    dsimp only [sosEntryStep]
    have hitem_bd : item.length ≤ (fentries u).length := by omega
    have hres_bd : (sndWord (pairFn u item)).length ≤ M u :=
      Nat.le_trans (sndWord_length_le _) (hstep_len u item hitem_bd)
    cases hok : ((fstWord st == [true]) &&
        (fstWord (evalSoSEntryW (fstWord (ctxFn u)) (fstWord (sndWord (ctxFn u)))
          (sndWord (sndWord (ctxFn u))) item) == [true]))
    · exact ⟨[], Or.inr (by simp [hok]), by simp⟩
    · rcases hst with rfl | rfl
      · have hc := pairListConcatW_length_le sumW (sndWord (pairFn u item))
        have hlt_rem : remNext + 1 ≤ remLen := by omega
        have hdiff : (fentries u).length - remLen + 1 ≤ (fentries u).length - remNext := by omega
        have hmul := Nat.mul_le_mul_right (M u) hdiff
        have hadd : sumW.length + (sndWord (pairFn u item)).length ≤
            ((fentries u).length - remLen) * M u + M u := Nat.add_le_add hsum_bd hres_bd
        refine ⟨pairListConcatW sumW (sndWord (pairFn u item)),
          Or.inl (by simp only [hok, ↓reduceIte, sndWord_pairWord]; rfl), ?_⟩
        calc (pairListConcatW sumW (sndWord (pairFn u item))).length
            ≤ sumW.length + (sndWord (pairFn u item)).length := hc
          _ ≤ ((fentries u).length - remLen) * M u + M u := hadd
          _ = ((fentries u).length - remLen + 1) * M u := by ring
          _ ≤ ((fentries u).length - remNext) * M u := hmul
      · simp [fstWord_pairWord] at hok
  let cB := 2 * (Cf + 1) * Ce * (2 * Cc + Cf + 3) ^ De + 4
  let kB := Df + Df + (Dc + Df) * De + 1
  have hPbound : ∀ (u st : BWord), ∀ remLen ≤ (fentries u).length,
      P u st remLen → st.length ≤ cB * (u.length + 1) ^ kB := by
    intro u st remLen _ hP
    rcases hP with ⟨sumW, rfl | rfl, hsum_bd⟩
    · rw [pairWord_length, List.length_singleton]
      have hfu := hCf u
      have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hdiff : (fentries u).length - remLen ≤ Cf * (u.length + 1) ^ Df := by omega
      have hA : 2 * Cc * (u.length + 1) ^ Dc + Cf * (u.length + 1) ^ Df + 2 ≤
          (2 * Cc + Cf + 3) * (u.length + 1) ^ (Dc + Df) := by
        have h1 : (u.length + 1) ^ Dc ≤ (u.length + 1) ^ (Dc + Df) :=
          Nat.pow_le_pow_right hu1 (Nat.le_add_right Dc Df)
        have h2 : (u.length + 1) ^ Df ≤ (u.length + 1) ^ (Dc + Df) :=
          Nat.pow_le_pow_right hu1 (Nat.le_add_left Df Dc)
        have h3 : 1 ≤ (u.length + 1) ^ (Dc + Df) := Nat.one_le_pow _ _ hu1
        nlinarith
      have hApow : (2 * Cc * (u.length + 1) ^ Dc + Cf * (u.length + 1) ^ Df + 2) ^ De ≤
          (2 * Cc + Cf + 3) ^ De * (u.length + 1) ^ ((Dc + Df) * De) := by
        have hp := Nat.pow_le_pow_left hA De
        rwa [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hM : M u ≤ Ce * (2 * Cc + Cf + 3) ^ De * (u.length + 1) ^ ((Dc + Df) * De) := by
        dsimp only [M]
        have := Nat.mul_le_mul_left Ce hApow
        linarith
      have hprod : ((fentries u).length - remLen) * M u ≤
          (Cf * (u.length + 1) ^ Df) * (Ce * (2 * Cc + Cf + 3) ^ De * (u.length + 1) ^ ((Dc + Df) * De)) :=
        Nat.mul_le_mul hdiff hM
      have hpow_kB : (u.length + 1) ^ (Df + (Dc + Df) * De) ≤ (u.length + 1) ^ kB :=
        Nat.pow_le_pow_right hu1 (by dsimp only [kB]; omega)
      have h1_kB : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ hu1
      have hrhs : (Cf * (u.length + 1) ^ Df) *
          (Ce * (2 * Cc + Cf + 3) ^ De * (u.length + 1) ^ ((Dc + Df) * De)) =
          (Cf * Ce * (2 * Cc + Cf + 3) ^ De) * (u.length + 1) ^ (Df + (Dc + Df) * De) := by
        rw [Nat.pow_add]; ring
      rw [hrhs] at hprod
      have hle_kB : (Cf * Ce * (2 * Cc + Cf + 3) ^ De) * (u.length + 1) ^ (Df + (Dc + Df) * De) ≤
          (Cf * Ce * (2 * Cc + Cf + 3) ^ De) * (u.length + 1) ^ kB :=
        Nat.mul_le_mul_left _ hpow_kB
      have hcB : Cf * Ce * (2 * Cc + Cf + 3) ^ De + 4 ≤ cB := by
        dsimp only [cB]
        have hpos : 0 ≤ Ce * (2 * Cc + Cf + 3) ^ De := Nat.zero_le _
        nlinarith
      have hfin : (Cf * Ce * (2 * Cc + Cf + 3) ^ De) * (u.length + 1) ^ kB + 4 ≤
          cB * (u.length + 1) ^ kB := by
        have hm := Nat.mul_le_mul_right ((u.length + 1) ^ kB) hcB
        nlinarith
      omega
    · rw [pairWord_length, List.length_singleton]
      simp only [List.length_nil]
      have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1_kB : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ hu1
      have hcB : 4 ≤ cB := by dsimp only [cB]; omega
      nlinarith
  have hfold_ctx := core_pairListStateFoldl
    (xsFn := fentries) (initFn := fun _ => pairWord [true] [])
    (itemStep := fun entryW st u => sosEntryStep entryW st (ctxFn u))
    hentries (core_const (pairWord [true] []))
    (by
      let q_ent := core_fst
      let q_st := core_fst_of core_snd
      let q_u := core_snd_of core_snd
      exact (core_comp hstep (core_pair q_ent (core_pair q_st (core_comp hctxFn q_u)))).of_eq fun q => by
        simp [fstWord_pairWord, sndWord_pairWord])
    P cB kB hP0 hPbound hPstep
  exact hfold_ctx.of_eq fun u => by
    dsimp only [ctxFn]
    have hfold_eq : ∀ (xs st0 : BWord),
        pairListStateFoldl (fun entryW st u' => sosEntryStep entryW st (ctxFn u')) xs st0 u =
        pairListStateFoldl sosEntryStep xs st0 (ctxFn u) := by
      intro xs st0
      cases hdec : decodePairList xs with
      | none => simp [pairListStateFoldl, hdec]
      | some ys =>
        have hxs := decodePairList_sound hdec
        subst hxs
        rw [pairListStateFoldl_encode, pairListStateFoldl_encode]
    exact hfold_eq (fentries u) (pairWord [true] [])

private theorem sos_core_checkSoSEntriesW {fn fcnf fentries : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hentries : CorePolyTimeFn fentries) :
    CorePolyTimeFn fun u => [checkSoSEntriesW (fn u) (fcnf u) (fentries u)] := by
  have p_fold := sos_core_entriesFold_of hn hcnf hentries
  have p_pl := core_isPairList_of hentries
  have p_fst := core_eq (core_fst_of p_fold) (core_const [true])
  have p_qeq := core_qPolyEqW_of (core_snd_of p_fold) (core_const (constQPolyW (encodeRatB (-1))))
  have p_all := core_andW p_pl (core_andW p_fst p_qeq)
  exact p_all.of_eq fun u => by
    dsimp only [checkSoSEntriesW]
    cases (decodePairList (fentries u)).isSome <;> simp [Bool.and_assoc]

private theorem sos_encodePairList_sum_le :
    ∀ xs : List BWord, (xs.map List.length).sum ≤ (encodePairList xs).length
  | [] => by simp [encodePairList]
  | x :: xs => by
    have ih := sos_encodePairList_sum_le xs
    simp only [List.map_cons, List.sum_cons, encodePairList, pairWord_length]
    omega

private theorem sos_checkSoSEntriesW_sound {n : Nat} (cnf : CNF n) {entriesW : BWord}
    (h : checkSoSEntriesW (unary n) (encodeCNFW cnf) entriesW = true) :
    ∃ π : SoSProof cnf, π.monomialSize ≤ entriesW.length ∧ π.termCount ≤ entriesW.length := by
  dsimp only [checkSoSEntriesW] at h
  cases hdec : decodePairList entriesW with
  | none => simp [hdec] at h
  | some entries =>
    have hent_eq := decodePairList_sound hdec
    subst hent_eq
    simp only [hdec, Option.isSome_some, ↓reduceIte, Bool.and_eq_true] at h
    rcases h with ⟨hfst, hqeq⟩
    have hc_rev : pairListReverseW (encodeCNFW cnf) =
        encodePairList (cnf.map encodeClauseW).reverse := by
      dsimp only [encodeCNFW]; exact pairListReverseW_encode _
    have hc_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
      dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
    rw [hc_len, hc_rev, pairListStateFoldl_encode] at hfst hqeq
    let cnfRev := encodePairList (cnf.map encodeClauseW).reverse
    let ctx := pairWord (unary n) (pairWord (unary cnf.length) cnfRev)
    have hctx_fst : fstWord ctx = unary n := fstWord_pairWord _ _
    have hctx_sf : fstWord (sndWord ctx) = unary cnf.length := by
      dsimp only [ctx]; rw [sndWord_pairWord, fstWord_pairWord]
    have hctx_ss : sndWord (sndWord ctx) = cnfRev := by
      dsimp only [ctx]; rw [sndWord_pairWord, sndWord_pairWord]
    have hfold_stay_false : ∀ (ys : List BWord) (w : BWord),
        fstWord (ys.foldl (fun st y => sosEntryStep y st ctx) (pairWord [false] w)) = [false] := by
      intro ys w
      induction ys generalizing w with
      | nil => exact fstWord_pairWord _ _
      | cons y ys ih =>
        have hstep_f : sosEntryStep y (pairWord [false] w) ctx = pairWord [false] [] := by
          dsimp only [sosEntryStep]; rw [fstWord_pairWord]; simp
        simp only [List.foldl_cons, hstep_f]
        exact ih []
    have hfold_gen : ∀ (ys : List BWord) (accW : BWord) (hacc : checkQPolyW (unary n) accW = true)
        (sqs0 : List (SoSSquareTerm n)) (axs0 : List (SoSAxiomTerm n))
        (hax0 : ∀ t ∈ axs0, t.clause ∈ cnf)
        (heq0 : (decodeQPoly n accW).Equiv (sosCombPoly sqs0 axs0))
        (hfold : fstWord (ys.foldl (fun st y => sosEntryStep y st ctx) (pairWord [true] accW)) = [true]),
        let outSt := ys.foldl (fun st y => sosEntryStep y st ctx) (pairWord [true] accW)
        checkQPolyW (unary n) (sndWord outSt) = true ∧
          ∃ sqs1 : List (SoSSquareTerm n), ∃ axs1 : List (SoSAxiomTerm n),
            (∀ t ∈ axs1, t.clause ∈ cnf) ∧
            (decodeQPoly n (sndWord outSt)).Equiv (sosCombPoly sqs1 axs1) ∧
            (sqs1.map fun t => t.poly.terms.length).sum +
                (axs1.map fun t => t.mult.terms.length).sum ≤
              (sqs0.map fun t => t.poly.terms.length).sum +
                (axs0.map fun t => t.mult.terms.length).sum + (ys.map List.length).sum := by
      intro ys
      induction ys with
      | nil =>
        intro accW hacc sqs0 axs0 hax0 heq0 _
        rw [List.foldl_nil]
        dsimp only
        rw [sndWord_pairWord]
        exact ⟨hacc, sqs0, axs0, hax0, heq0, by simp⟩
      | cons y ys ih =>
        intro accW hacc sqs0 axs0 hax0 heq0 hfold
        rw [List.foldl_cons] at hfold ⊢
        let res := evalSoSEntryW (unary n) (unary cnf.length) cnfRev y
        have hstep_def : sosEntryStep y (pairWord [true] accW) ctx =
            pairWord [fstWord res == [true]]
              (if (fstWord res == [true]) then pairListConcatW accW (sndWord res) else []) := by
          dsimp only [sosEntryStep]
          rw [hctx_fst, hctx_sf, hctx_ss, fstWord_pairWord, sndWord_pairWord]
          simp [res]
        rw [hstep_def] at hfold ⊢
        cases hres_ok : (fstWord res == [true])
        · simp only [hres_ok, Bool.false_eq_true, ↓reduceIte] at hfold
          have hf := hfold_stay_false ys []
          rw [hf] at hfold
          cases hfold
        · simp only [hres_ok, ↓reduceIte] at hfold ⊢
          have hy_true : fstWord res = [true] := beq_iff_eq.mp hres_ok
          obtain ⟨hres_chk, hres_term⟩ := sos_evalSoSEntryW_sound cnf hy_true
          obtain ⟨d, rfl, hd_all⟩ := checkQPolyW_iff.mp hacc
          obtain ⟨ry, hry, hres_all⟩ := checkQPolyW_iff.mp hres_chk
          have hcat_eq : pairListConcatW (encodePairList d) (sndWord res) = encodePairList (d ++ ry) := by
            rw [hry, pairListConcatW_encode]
          have hcat_chk : checkQPolyW (unary n) (pairListConcatW (encodePairList d) (sndWord res)) = true := by
            rw [hcat_eq, checkQPolyW_iff]
            refine ⟨d ++ ry, rfl, fun tw htw => ?_⟩
            rcases List.mem_append.mp htw with hmem | hmem
            · exact hd_all tw hmem
            · exact hres_all tw hmem
          have hcat_dec : decodeQPoly n (pairListConcatW (encodePairList d) (sndWord res)) =
              (decodeQPoly n (encodePairList d)).add (decodeQPoly n (sndWord res)) := by
            rw [hry, decodeQPoly_concat, ← hry]
          have hadd_sq : ∀ (t : SoSSquareTerm n) (sqs : List (SoSSquareTerm n)) (axs : List (SoSAxiomTerm n)),
              ((sosCombPoly sqs axs).add ((t.poly.mul t.poly).scale t.coeff)).Equiv
                (sosCombPoly (t :: sqs) axs) := by
            intro t sqs axs
            dsimp only [sosCombPoly]
            simp only [List.foldr_cons]
            refine ((QMLPoly.add_assoc_equiv _ _ _).trans
              (QMLPoly.equiv_add (QMLPoly.Equiv.refl _) (QMLPoly.add_comm_equiv _ _))).trans ?_
            exact (QMLPoly.add_assoc_equiv _ _ _).symm.trans
              (QMLPoly.equiv_add (QMLPoly.add_comm_equiv _ _) (QMLPoly.Equiv.refl _))
          have hadd_ax : ∀ (t : SoSAxiomTerm n) (sqs : List (SoSSquareTerm n)) (axs : List (SoSAxiomTerm n)),
              ((sosCombPoly sqs axs).add (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff)).Equiv
                (sosCombPoly sqs (t :: axs)) := by
            intro t sqs axs
            dsimp only [sosCombPoly]
            simp only [List.foldr_cons]
            exact (QMLPoly.add_assoc_equiv _ _ _).trans
              (QMLPoly.equiv_add (QMLPoly.Equiv.refl _) (QMLPoly.add_comm_equiv _ _))
          rcases hres_term with ⟨sq, hsq_len, hsq_eqv⟩ | ⟨ax, hax_mem, hax_len, hax_eqv⟩
          · have hcat_eqv : (decodeQPoly n (pairListConcatW (encodePairList d) (sndWord res))).Equiv
                (sosCombPoly (sq :: sqs0) axs0) := by
              rw [hcat_dec]
              exact (QMLPoly.equiv_add heq0 hsq_eqv).trans (hadd_sq sq sqs0 axs0)
            obtain ⟨ih_chk, sqs1, axs1, hax1, heq1, hsum1⟩ :=
              ih (pairListConcatW (encodePairList d) (sndWord res)) hcat_chk
                (sq :: sqs0) axs0 hax0 hcat_eqv hfold
            refine ⟨ih_chk, sqs1, axs1, hax1, heq1, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hsum1 ⊢
            omega
          · have hcat_eqv : (decodeQPoly n (pairListConcatW (encodePairList d) (sndWord res))).Equiv
                (sosCombPoly sqs0 (ax :: axs0)) := by
              rw [hcat_dec]
              exact (QMLPoly.equiv_add heq0 hax_eqv).trans (hadd_ax ax sqs0 axs0)
            have hax0' : ∀ t ∈ ax :: axs0, t.clause ∈ cnf := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hax_mem
              · exact hax0 t ht'
            obtain ⟨ih_chk, sqs1, axs1, hax1, heq1, hsum1⟩ :=
              ih (pairListConcatW (encodePairList d) (sndWord res)) hcat_chk
                sqs0 (ax :: axs0) hax0' hcat_eqv hfold
            refine ⟨ih_chk, sqs1, axs1, hax1, heq1, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hsum1 ⊢
            omega
    have hinit_chk : checkQPolyW (unary n) [] = true := checkQPolyW_encodeQPoly (QMLPoly.zero n)
    have hinit_eqv : (decodeQPoly n []).Equiv (sosCombPoly ([] : List (SoSSquareTerm n)) []) := by
      have h0 : decodeQPoly n [] = QMLPoly.zero n := decodeQPoly_encodeQPoly (QMLPoly.zero n)
      rw [h0]
      dsimp only [sosCombPoly, QMLPoly.add, QMLPoly.zero]
      exact QMLPoly.Equiv.refl _
    obtain ⟨hout_chk, sqs, axs, haxs, hout_eqv, hterm_sum⟩ :=
      hfold_gen entries [] hinit_chk [] [] (fun _ h => by simp at h) hinit_eqv
        (beq_iff_eq.mp hfst)
    have hm1 := constQPolyW_spec (n := n) (isCanonRatB_encodeRatB (-1))
    rw [decodeRatB_encodeRatB] at hm1
    have hq_eqv := (qPolyEqW_iff hout_chk hm1.1).mp hqeq
    have href : (sosCombPoly sqs axs).equivBool (QMLPoly.const n (-1)) = true :=
      (QMLPoly.equivBool_eq_true_iff _ _).mpr (hout_eqv.symm.trans (hq_eqv.trans hm1.2))
    let π : SoSProof cnf :=
      ⟨sqs, axs, List.all_eq_true.mpr fun t ht => decide_eq_true (haxs t ht), href⟩
    have htc : π.termCount ≤ (encodePairList entries).length := by
      dsimp only [SoSProof.termCount, π]
      rw [sos_foldl_add_eq_sum, sos_foldl_add_eq_sum]
      have hsum_le := sos_encodePairList_sum_le entries
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add] at hterm_sum ⊢
      exact Nat.le_trans hterm_sum hsum_le
    exact ⟨π, Nat.le_trans π.monomialSize_le_termCount htc, htc⟩

/-! ## Section 3: Proof Completeness (`sosVerifier_complete_cnf` & `sosVerifier_complete_of_saProof`) -/

/-- Maximum binary rational encoding bit-length across all square/axiom outer weights and
polynomial coefficients appearing in `π : SoSProof cnf`. -/
def sosCoeffBitBound {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat :=
  let sqMax := π.sqTerms.foldl (fun m t =>
    max m (max (encodeRatB t.coeff).length
      (t.poly.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) 0
  let axMax := π.axTerms.foldl (fun m t =>
    max m (max (encodeRatB t.coeff).length
      (t.mult.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) 0
  max sqMax axMax

private theorem sos_foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem sos_foldl_max_ge_mem {α : Type} (xs : List α) (f : α → Nat) (init : Nat) {x : α}
    (hx : x ∈ xs) : f x ≤ xs.foldl (fun m y => max m (f y)) init := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right _ _) (sos_foldl_max_ge_init ys f _)
    · exact ih _ hy

private theorem sosCoeffBitBound_sq {n R : Nat} {cnf : CNF n} {π : SoSProof cnf}
    (hR : sosCoeffBitBound π ≤ R) {t : SoSSquareTerm n} (ht : t ∈ π.sqTerms) :
    (encodeRatB t.coeff).length ≤ R ∧ ∀ mc ∈ t.poly.terms, (encodeRatB mc.2).length ≤ R := by
  let f : SoSSquareTerm n → Nat := fun u =>
    max (encodeRatB u.coeff).length
      (u.poly.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0)
  have hf : f t ≤ π.sqTerms.foldl (fun m u => max m (f u)) 0 :=
    sos_foldl_max_ge_mem π.sqTerms f 0 ht
  have h1 : f t ≤ sosCoeffBitBound π :=
    Nat.le_trans hf (Nat.le_max_left (π.sqTerms.foldl (fun m u => max m (f u)) 0) _)
  have hc : (encodeRatB t.coeff).length ≤ R := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans h1 hR)
  refine ⟨hc, fun mc hmc => ?_⟩
  let g : Monomial n × ℚ → Nat := fun mc => (encodeRatB mc.2).length
  have hm1 : g mc ≤ t.poly.terms.foldl (fun k y => max k (g y)) 0 :=
    sos_foldl_max_ge_mem t.poly.terms g 0 hmc
  exact Nat.le_trans hm1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans h1 hR))

private theorem sosCoeffBitBound_ax {n R : Nat} {cnf : CNF n} {π : SoSProof cnf}
    (hR : sosCoeffBitBound π ≤ R) {t : SoSAxiomTerm n} (ht : t ∈ π.axTerms) :
    (encodeRatB t.coeff).length ≤ R ∧ ∀ mc ∈ t.mult.terms, (encodeRatB mc.2).length ≤ R := by
  let f : SoSAxiomTerm n → Nat := fun u =>
    max (encodeRatB u.coeff).length
      (u.mult.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0)
  have hf : f t ≤ π.axTerms.foldl (fun m u => max m (f u)) 0 :=
    sos_foldl_max_ge_mem π.axTerms f 0 ht
  have h1 : f t ≤ sosCoeffBitBound π :=
    Nat.le_trans hf (Nat.le_max_right _ (π.axTerms.foldl (fun m u => max m (f u)) 0))
  have hc : (encodeRatB t.coeff).length ≤ R := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans h1 hR)
  refine ⟨hc, fun mc hmc => ?_⟩
  let g : Monomial n × ℚ → Nat := fun mc => (encodeRatB mc.2).length
  have hm1 : g mc ≤ t.mult.terms.foldl (fun k y => max k (g y)) 0 :=
    sos_foldl_max_ge_mem t.mult.terms g 0 hmc
  exact Nat.le_trans hm1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans h1 hR))

private theorem sos_encodeQPoly_length_le {n R : Nat} (p : QMLPoly n)
    (hR : ∀ mc ∈ p.terms, (encodeRatB mc.2).length ≤ R) :
    (encodeQPoly p).length ≤ 3 * p.terms.length * (8 * (n + 1) ^ 2 + R + 1) + p.terms.length := by
  let ts := p.terms.map fun mc : Monomial n × ℚ => pairWord (encodeMonoW mc.1) (encodeRatB mc.2)
  have henc : encodeQPoly p = encodePairList ts := rfl
  have hpl := encodePairList_length_le ts
  have hts_each : ∀ w ∈ ts, w.length ≤ 8 * (n + 1) ^ 2 + R + 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨mc, hmc, rfl⟩
    have hm := encodeMonoW_length_le mc.1
    have hr := hR mc hmc
    rw [pairWord_length]
    omega
  have hgen : ∀ (xs : List BWord) (M : Nat), (∀ w ∈ xs, w.length ≤ M) →
      (xs.map List.length).sum ≤ xs.length * M := by
    intro xs M hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hxs x (by simp)
      have h2 := ih (fun y hy => hxs y (by simp [hy]))
      nlinarith
  have hsum := hgen ts (8 * (n + 1) ^ 2 + R + 1) hts_each
  have hlen : ts.length = p.terms.length := by dsimp only [ts]; simp [List.length_map]
  rw [henc]
  rw [hlen] at hpl hsum
  nlinarith

private theorem sos_checkSoSEntriesW_complete {n R : Nat} (cnf : CNF n) (π : SoSProof cnf)
    (hR : sosCoeffBitBound π ≤ R) :
    ∃ entriesW : BWord,
      entriesW.length ≤
        1024 * (π.termCount + π.sqTerms.length + π.axTerms.length + 1) *
          ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4) ∧
      checkSoSEntriesW (unary n) (encodeCNFW cnf) entriesW = true := by
  let cnfRev := encodePairList (cnf.map encodeClauseW).reverse
  let mkSq : SoSSquareTerm n → BWord := fun t =>
    pairWord [false] (pairWord (encodeRatB t.coeff) (encodeQPoly t.poly))
  let mkAx : SoSAxiomTerm n → BWord := fun t =>
    let j := cnf.idxOf t.clause
    pairWord [true] (pairWord (encodeRatB t.coeff) (pairWord (unary j) (encodeQPoly t.mult)))
  have hsq_R : ∀ t ∈ π.sqTerms, (encodeRatB t.coeff).length ≤ R ∧
      ∀ mc ∈ t.poly.terms, (encodeRatB mc.2).length ≤ R := fun _ ht => sosCoeffBitBound_sq hR ht
  have hax_R : ∀ t ∈ π.axTerms, (encodeRatB t.coeff).length ≤ R ∧
      ∀ mc ∈ t.mult.terms, (encodeRatB mc.2).length ≤ R := fun _ ht => sosCoeffBitBound_ax hR ht
  have hmem_ax : ∀ t ∈ π.axTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true ((List.all_eq_true.mp π.clauses_valid) t ht)
  have hmkSq_spec : ∀ t : SoSSquareTerm n,
      fstWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkSq t)) = [true] ∧
      checkQPolyW (unary n) (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkSq t))) = true ∧
      (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkSq t)))).Equiv
        ((t.poly.mul t.poly).scale t.coeff) := by
    intro t
    have hc_nn : nonnegRatB (encodeRatB t.coeff) = true :=
      nonnegRatB_iff.mpr ⟨isCanonRatB_encodeRatB t.coeff, by rw [decodeRatB_encodeRatB]; exact t.coeff_nonneg⟩
    have hq_ok : checkQPolyW (unary n) (encodeQPoly t.poly) = true := checkQPolyW_encodeQPoly t.poly
    have hqq := mulQPolyW_spec hq_ok hq_ok
    have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatB t.coeff) hqq.1
    have hev : evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkSq t) =
        pairWord [true] (scaleQPolyW (encodeRatB t.coeff)
          (mulQPolyW (encodeQPoly t.poly) (encodeQPoly t.poly))) := by
      dsimp only [evalSoSEntryW, mkSq]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hc_nn, hq_ok,
        Bool.and_self]
    rw [hev, fstWord_pairWord, sndWord_pairWord]
    refine ⟨rfl, hsc.1, hsc.2.trans ?_⟩
    rw [decodeRatB_encodeRatB]
    exact QMLPoly.equiv_scale t.coeff (hqq.2.trans (by rw [decodeQPoly_encodeQPoly]; exact QMLPoly.Equiv.refl _))
  have hmkAx_spec : ∀ t ∈ π.axTerms,
      fstWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkAx t)) = [true] ∧
      checkQPolyW (unary n) (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkAx t))) = true ∧
      (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkAx t)))).Equiv
        (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) := by
    intro t ht
    have ht_mem : t.clause ∈ cnf := hmem_ax t ht
    have hj_lt : cnf.idxOf t.clause < cnf.length := List.idxOf_lt_length_of_mem ht_mem
    have hj_cl : cnf[cnf.idxOf t.clause] = t.clause := List.getElem_idxOf hj_lt
    have hget_cl : getRevWord (unary cnf.length) cnfRev (unary (cnf.idxOf t.clause)) =
        encodeClauseW t.clause := by
      dsimp only [cnfRev]
      have hj_map : cnf.idxOf t.clause < (cnf.map encodeClauseW).length := by simp [hj_lt]
      have hrev := getRevWord_eq (xs := cnf.map encodeClauseW) (idx := cnf.idxOf t.clause) hj_map
      have hmap_len : (cnf.map encodeClauseW).length = cnf.length := List.length_map _
      conv at hrev => lhs; arg 1; rw [hmap_len]
      rw [hrev, List.getElem_map, hj_cl]
    have hd_nn : nonnegRatB (encodeRatB t.coeff) = true :=
      nonnegRatB_iff.mpr ⟨isCanonRatB_encodeRatB t.coeff, by rw [decodeRatB_encodeRatB]; exact t.coeff_nonneg⟩
    have hr_ok : checkQPolyW (unary n) (encodeQPoly t.mult) = true := checkQPolyW_encodeQPoly t.mult
    have huj : isUnaryWordBool (unary (cnf.idxOf t.clause)) = true :=
      (isUnaryWordBool_iff _).mpr ⟨cnf.idxOf t.clause, rfl⟩
    have huc : isUnaryWordBool (unary cnf.length) = true := (isUnaryWordBool_iff _).mpr ⟨cnf.length, rfl⟩
    have hult : decide ((unary (cnf.idxOf t.clause)).length < (unary cnf.length).length) = true := by
      rw [unary_length, unary_length]; exact decide_eq_true (Nat.succ_lt_succ hj_lt)
    have hft : ([true] == [false]) = false := rfl
    have hev : evalSoSEntryW (unary n) (unary cnf.length) cnfRev (mkAx t) =
        pairWord [true] (scaleQPolyW (encodeRatB t.coeff)
          (mulQPolyW (mulQPolyW (encodeQPoly t.mult) (encodeQPoly t.mult))
            (clauseQPolyW (encodeClauseW t.clause)))) := by
      dsimp only [evalSoSEntryW, mkAx]
      simp only [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hft, beq_self_eq_true, hd_nn, huj, huc,
        hult, hr_ok, Bool.and_self, hget_cl]
    have hrr := mulQPolyW_spec hr_ok hr_ok
    have hcl := clauseQPolyW_spec t.clause
    have hprod := mulQPolyW_spec hrr.1 hcl.1
    have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatB t.coeff) hprod.1
    rw [hev, fstWord_pairWord, sndWord_pairWord]
    refine ⟨rfl, hsc.1, hsc.2.trans ?_⟩
    rw [decodeRatB_encodeRatB]
    refine QMLPoly.equiv_scale t.coeff (hprod.2.trans (QMLPoly.equiv_mul ?_ hcl.2))
    exact hrr.2.trans (by rw [decodeQPoly_encodeQPoly]; exact QMLPoly.Equiv.refl _)
  let sqEntries := π.sqTerms.map mkSq
  let axEntries := π.axTerms.map mkAx
  let entries := sqEntries ++ axEntries
  let entriesW := encodePairList entries
  let ctx := pairWord (unary n) (pairWord (unary cnf.length) cnfRev)
  have hctx_fst : fstWord ctx = unary n := fstWord_pairWord _ _
  have hctx_sf : fstWord (sndWord ctx) = unary cnf.length := by
    dsimp only [ctx]; rw [sndWord_pairWord, fstWord_pairWord]
  have hctx_ss : sndWord (sndWord ctx) = cnfRev := by
    dsimp only [ctx]; rw [sndWord_pairWord, sndWord_pairWord]
  have hfold_ok : ∀ (ys : List BWord)
      (hspec : ∀ y ∈ ys,
        fstWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y) = [true] ∧
        checkQPolyW (unary n) (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y)) = true)
      (accW : BWord) (hacc : checkQPolyW (unary n) accW = true),
      let stOut := ys.foldl (fun st y => sosEntryStep y st ctx) (pairWord [true] accW)
      fstWord stOut = [true] ∧ checkQPolyW (unary n) (sndWord stOut) = true ∧
        (decodeQPoly n (sndWord stOut)).Equiv
          ((decodeQPoly n accW).add (ys.foldr (fun y acc =>
            QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
            (QMLPoly.zero n))) := by
    intro ys hspec accW hacc
    induction ys generalizing accW with
    | nil =>
      refine ⟨fstWord_pairWord _ _, ?_, ?_⟩
      · simpa [sndWord_pairWord] using hacc
      · simpa [sndWord_pairWord] using (by dsimp only [QMLPoly.add, QMLPoly.zero]; simp [QMLPoly.Equiv.refl] :
          (decodeQPoly n accW).Equiv ((decodeQPoly n accW).add (QMLPoly.zero n)))
    | cons y rest ih =>
      obtain ⟨hy_ok, hres_chk⟩ := hspec y (by simp)
      obtain ⟨d, rfl, hd_all⟩ := checkQPolyW_iff.mp hacc
      obtain ⟨ry, hry, hres_all⟩ := checkQPolyW_iff.mp hres_chk
      have hcat_eq : pairListConcatW (encodePairList d)
          (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y)) = encodePairList (d ++ ry) := by
        rw [hry, pairListConcatW_encode]
      have hcat_chk : checkQPolyW (unary n) (pairListConcatW (encodePairList d)
          (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) = true := by
        rw [hcat_eq, checkQPolyW_iff]
        refine ⟨d ++ ry, rfl, fun tw htw => ?_⟩
        rcases List.mem_append.mp htw with h | h
        · exact hd_all tw h
        · exact hres_all tw h
      have hstep_y : sosEntryStep y (pairWord [true] (encodePairList d)) ctx =
          pairWord [true] (pairListConcatW (encodePairList d)
            (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) := by
        dsimp only [sosEntryStep]
        rw [hctx_fst, hctx_sf, hctx_ss, fstWord_pairWord, sndWord_pairWord, hy_ok]
        simp
      obtain ⟨ih_fst, ih_chk, ih_eq⟩ := ih (fun z hz => hspec z (by simp [hz])) _ hcat_chk
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.foldl_cons, hstep_y] using ih_fst
      · simpa [List.foldl_cons, hstep_y] using ih_chk
      · simp only [List.foldl_cons, List.foldr_cons, hstep_y]
        refine ih_eq.trans ?_
        have hcat_dec : decodeQPoly n (pairListConcatW (encodePairList d)
            (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) =
            (decodeQPoly n (encodePairList d)).add
              (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) := by
          rw [hry, decodeQPoly_concat, ← hry]
        rw [hcat_dec]
        exact QMLPoly.add_assoc_equiv _ _ _
  have hent_spec : ∀ y ∈ entries,
      fstWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y) = [true] ∧
      checkQPolyW (unary n) (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y)) = true := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_map.mp h with ⟨t, _, rfl⟩
      have hs := hmkSq_spec t
      exact ⟨hs.1, hs.2.1⟩
    · rcases List.mem_map.mp h with ⟨t, ht, rfl⟩
      have hs := hmkAx_spec t ht
      exact ⟨hs.1, hs.2.1⟩
  obtain ⟨hfst, hchk, heqv⟩ := hfold_ok entries hent_spec [] (checkQPolyW_encodeQPoly (QMLPoly.zero n))
  have hsq_sum : (sqEntries.foldr (fun y acc =>
      QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
      (QMLPoly.zero n)).Equiv
      (π.sqTerms.foldr (fun t acc => QMLPoly.add ((t.poly.mul t.poly).scale t.coeff) acc)
        (QMLPoly.zero n)) := by
    dsimp only [sqEntries]
    induction π.sqTerms with
    | nil => exact QMLPoly.Equiv.refl _
    | cons t ts ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact QMLPoly.equiv_add (hmkSq_spec t).2.2 ih
  have hax_sum : (axEntries.foldr (fun y acc =>
      QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
      (QMLPoly.zero n)).Equiv
      (π.axTerms.foldr (fun t acc =>
        QMLPoly.add (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) acc)
        (QMLPoly.zero n)) := by
    dsimp only [axEntries]
    have hrec : ∀ (xs : List (SoSAxiomTerm n)) (hxs : ∀ t ∈ xs, t ∈ π.axTerms),
        ((xs.map mkAx).foldr (fun y acc =>
          QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).Equiv
          (xs.foldr (fun t acc =>
            QMLPoly.add (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) acc)
            (QMLPoly.zero n)) := by
      intro xs hxs
      induction xs with
      | nil => exact QMLPoly.Equiv.refl _
      | cons t ts ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact QMLPoly.equiv_add (hmkAx_spec t (hxs t (by simp))).2.2 (ih fun t' ht' => hxs t' (by simp [ht']))
    exact hrec π.axTerms (fun _ ht => ht)
  have hzero_add : ∀ z : QMLPoly n, ((QMLPoly.zero n).add z).Equiv z := fun z => by
    dsimp only [QMLPoly.zero, QMLPoly.add]; exact QMLPoly.Equiv.refl _
  have hfoldr_add : ∀ (xs : List BWord) (z : QMLPoly n),
      (xs.foldr (fun y acc =>
        QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc) z).Equiv
        ((xs.foldr (fun y acc =>
          QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).add z) := by
    intro xs z
    induction xs with
    | nil => exact (hzero_add z).symm
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact (QMLPoly.equiv_add (QMLPoly.Equiv.refl _) ih).trans (QMLPoly.add_assoc_equiv _ _ _).symm
  have hzero_dec : (decodeQPoly n []).Equiv (QMLPoly.zero n) :=
    decodeQPoly_encodeQPoly (QMLPoly.zero n) ▸ QMLPoly.Equiv.refl _
  have hcomb_eqv : (decodeQPoly n (sndWord (entries.foldl (fun st y => sosEntryStep y st ctx)
      (pairWord [true] [])))).Equiv (QMLPoly.const n (-1)) := by
    refine heqv.trans ((QMLPoly.equiv_add hzero_dec (QMLPoly.Equiv.refl _)).trans ((hzero_add _).trans ?_))
    have happ : (entries.foldr (fun y acc =>
        QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
        (QMLPoly.zero n)).Equiv
        ((sqEntries.foldr (fun y acc =>
          QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
          (QMLPoly.zero n)).add
          (axEntries.foldr (fun y acc =>
            QMLPoly.add (decodeQPoly n (sndWord (evalSoSEntryW (unary n) (unary cnf.length) cnfRev y))) acc)
            (QMLPoly.zero n))) := by
      dsimp only [entries]; rw [List.foldr_append]; exact hfoldr_add sqEntries _
    refine happ.trans ((QMLPoly.equiv_add hsq_sum hax_sum).trans ?_)
    exact (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
  have hchk_entries : checkSoSEntriesW (unary n) (encodeCNFW cnf) entriesW = true := by
    dsimp only [checkSoSEntriesW, entriesW]
    have hm1 := constQPolyW_spec (n := n) (isCanonRatB_encodeRatB (-1))
    rw [decodeRatB_encodeRatB] at hm1
    have hqeq : qPolyEqW (sndWord (entries.foldl (fun st y => sosEntryStep y st ctx) (pairWord [true] [])))
        (constQPolyW (encodeRatB (-1))) = true :=
      (qPolyEqW_iff hchk hm1.1).mpr (hcomb_eqv.trans hm1.2.symm)
    have hc_rev : pairListReverseW (encodeCNFW cnf) = cnfRev := by
      dsimp only [encodeCNFW, cnfRev]; exact pairListReverseW_encode _
    have hc_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
      dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
    have hst_eq : pairListStateFoldl sosEntryStep (encodePairList entries) (pairWord [true] [])
        (pairWord (unary n) (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))) =
        entries.foldl (fun st y => sosEntryStep y st ctx) (pairWord [true] []) := by
      rw [hc_len, hc_rev, pairListStateFoldl_encode]
    simp only [decodePairList_encode, Option.isSome_some, ↓reduceIte, hst_eq, hfst, hqeq]
    rfl
  refine ⟨entriesW, ?_, hchk_entries⟩
  let M := (n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4
  have hsq_sum_bd : (sqEntries.map List.length).sum ≤
      32 * ((π.sqTerms.map fun t => t.poly.terms.length).sum + π.sqTerms.length) * M := by
    have hrec : ∀ (xs : List (SoSSquareTerm n)) (hxs : ∀ t ∈ xs, t ∈ π.sqTerms),
        ((xs.map mkSq).map List.length).sum ≤
          32 * ((xs.map fun t => t.poly.terms.length).sum + xs.length) * M := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons t ts ih =>
        have ht := hxs t (by simp)
        have hR_t := hsq_R t ht
        have hqp := sos_encodeQPoly_length_le t.poly hR_t.2
        have ih' := ih (fun t' ht' => hxs t' (by simp [ht']))
        have h1 : (mkSq t).length ≤ 32 * (t.poly.terms.length + 1) * M := by
          dsimp only [mkSq]
          rw [pairWord_length, pairWord_length, List.length_singleton]
          have h2 : 8 * (n + 1) ^ 2 + R + 1 ≤ 8 * M := by dsimp only [M]; omega
          have h3 : 3 * t.poly.terms.length * (8 * (n + 1) ^ 2 + R + 1) + t.poly.terms.length ≤
              25 * t.poly.terms.length * M := by
            have := Nat.mul_le_mul_left (3 * t.poly.terms.length) h2
            have hM1 : 1 ≤ M := by dsimp only [M]; omega
            nlinarith
          have h4 : 2 * (encodeRatB t.coeff).length + 5 ≤ 2 * M + 5 := by
            have := hR_t.1; dsimp only [M]; omega
          have hM4 : 4 ≤ M := by dsimp only [M]; omega
          nlinarith
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
    exact hrec π.sqTerms (fun _ ht => ht)
  have hax_sum_bd : (axEntries.map List.length).sum ≤
      32 * ((π.axTerms.map fun t => t.mult.terms.length).sum + π.axTerms.length) * M := by
    have hrec : ∀ (xs : List (SoSAxiomTerm n)) (hxs : ∀ t ∈ xs, t ∈ π.axTerms),
        ((xs.map mkAx).map List.length).sum ≤
          32 * ((xs.map fun t => t.mult.terms.length).sum + xs.length) * M := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons t ts ih =>
        have ht := hxs t (by simp)
        have hR_t := hax_R t ht
        have hqp := sos_encodeQPoly_length_le t.mult hR_t.2
        have hj_lt : cnf.idxOf t.clause < cnf.length := List.idxOf_lt_length_of_mem (hmem_ax t ht)
        have hjun : (unary (cnf.idxOf t.clause)).length ≤ (encodeCNFW cnf).length + 1 := by
          rw [unary_length]
          have hcl_len : cnf.length ≤ (encodeCNFW cnf).length := by
            dsimp only [encodeCNFW]
            have hcl := length_le_encodePairList (cnf.map encodeClauseW)
            rw [List.length_map] at hcl
            exact hcl
          omega
        have ih' := ih (fun t' ht' => hxs t' (by simp [ht']))
        have h1 : (mkAx t).length ≤ 32 * (t.mult.terms.length + 1) * M := by
          dsimp only [mkAx]
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
          have h2 : 8 * (n + 1) ^ 2 + R + 1 ≤ 8 * M := by dsimp only [M]; omega
          have h3 : 3 * t.mult.terms.length * (8 * (n + 1) ^ 2 + R + 1) + t.mult.terms.length ≤
              25 * t.mult.terms.length * M := by
            have := Nat.mul_le_mul_left (3 * t.mult.terms.length) h2
            have hM1 : 1 ≤ M := by dsimp only [M]; omega
            nlinarith
          have h4 : 4 * (encodeRatB t.coeff).length + 2 * (unary (cnf.idxOf t.clause)).length + 7 ≤
              6 * M := by
            have := hR_t.1; dsimp only [M]; omega
          have hM4 : 4 ≤ M := by dsimp only [M]; omega
          nlinarith
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
    exact hrec π.axTerms (fun _ ht => ht)
  have hpl := encodePairList_length_le entries
  have hent_len : entries.length = π.sqTerms.length + π.axTerms.length := by
    dsimp only [entries, sqEntries, axEntries]; simp [List.length_append, List.length_map]
  have hsum_all : (entries.map List.length).sum =
      (sqEntries.map List.length).sum + (axEntries.map List.length).sum := by
    dsimp only [entries]; simp [List.map_append, List.sum_append]
  have htc_def : π.termCount =
      (π.sqTerms.map fun t => t.poly.terms.length).sum +
      (π.axTerms.map fun t => t.mult.terms.length).sum := by
    dsimp only [SoSProof.termCount]
    rw [sos_foldl_add_eq_sum, sos_foldl_add_eq_sum]
    simp
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  dsimp only [entriesW]
  have hM_eq : (n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4 = M := rfl
  rw [hM_eq]
  nlinarith

/-! ## Section 4: `checkSoSProofWord`, `sosSystem`, and `sosVerifier` -/

/-- Computable `CorePolyTimeFn` proof verifier for static Sum-of-Squares (`SoS`). On canonical
CNF words (`isAlgCanonCNFW x = true`), enforces tag `[false]` and `checkSoSEntriesW`; on
non-canonical well-formed formulas, uses tag `[true]` and `checkDAGProofWord`. -/
def checkSoSProofWord (x pf : BWord) : Bool :=
  if isAlgCanonCNFW x then
    let p := parseCanonCNFW x
    (fstWord pf == [false]) && checkSoSEntriesW (fstWord p) (sndWord p) (sndWord pf)
  else
    (fstWord pf == [true]) && isWellFormedFormulaW x && checkDAGProofWord x (sndWord pf)

/-- `checkSoSProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkSoSProofWord :
    CorePolyTimeFn fun u => [checkSoSProofWord (fstWord u) (sndWord u)] := by
  let p_x := core_fst
  let p_pf := core_snd
  let p_p := core_comp core_parseCanonCNFW p_x
  have hcan : CorePolyTimeFn (fun u => [isAlgCanonCNFW (fstWord u)]) :=
    core_comp core_isAlgCanonCNFW p_x
  have hsos : CorePolyTimeFn (fun u =>
      [(fstWord (sndWord u) == [false]) &&
        checkSoSEntriesW (fstWord (parseCanonCNFW (fstWord u)))
          (sndWord (parseCanonCNFW (fstWord u))) (sndWord (sndWord u))]) :=
    core_andW (core_eq (core_fst_of p_pf) (core_const [false]))
      (sos_core_checkSoSEntriesW (core_fst_of p_p) (core_snd_of p_p) (core_snd_of p_pf))
  have hwf : CorePolyTimeFn (fun u => [isWellFormedFormulaW (fstWord u)]) :=
    core_comp core_isWellFormedFormulaW p_x
  have hdag : CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    (core_comp core_checkDAGProofWord (core_pair p_x (core_snd_of p_pf))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hother : CorePolyTimeFn (fun u =>
      [(fstWord (sndWord u) == [true]) && isWellFormedFormulaW (fstWord u) &&
        checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    core_andW (core_andW (core_eq (core_fst_of p_pf) (core_const [true])) hwf) hdag
  exact (core_iteBool hcan hsos hother).of_eq fun u => by
    dsimp only [checkSoSProofWord]
    cases isAlgCanonCNFW (fstWord u) <;> rfl

private theorem sos_checkSoSProofWord_sound {x pf : BWord}
    (h : checkSoSProofWord x pf = true) : unSatWord x = true := by
  dsimp only [checkSoSProofWord] at h
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    simp only [hcan, ↓reduceIte, Bool.and_eq_true, hnW, hcnfW] at h
    obtain ⟨π, _, _⟩ := sos_checkSoSEntriesW_sound cnf h.2
    rw [hx_eq]
    exact (CNF.unsat_iff_unSatWord cnf).mp (sos_cnf_sound π)
  · have hcan_f : isAlgCanonCNFW x = false := Bool.eq_false_iff.mpr hcan
    simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases h with ⟨⟨_, hwf⟩, hdag⟩
    rw [isWellFormedFormulaW_eq] at hwf
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [hdec] at hwf; simp at hwf
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      rw [hx_eq] at hdag ⊢
      have hacc := (dagResVerifier_accepts_formula_iff φ (sndWord pf)).mpr hdag
      have hco := dagResVerifier.accepts_sound hacc
      rwa [OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula]

private theorem sos_checkSoSProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkSoSProofWord x pf = true := by
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    have hunsat : cnf.Unsatisfiable := (CNF.unsat_iff_unSatWord cnf).mpr (hx_eq ▸ hx)
    let π_dag := truthTableDAGRes cnf hunsat
    let π_sa := dagResToSA π_dag
    let π_sos := saToSoS π_sa
    obtain ⟨entriesW, _, hentries⟩ :=
      sos_checkSoSEntriesW_complete cnf π_sos (le_refl (sosCoeffBitBound π_sos))
    refine ⟨pairWord [false] entriesW, ?_⟩
    dsimp only [checkSoSProofWord]
    simp [hcan, hnW, hcnfW, fstWord_pairWord, sndWord_pairWord, hentries]
  · have hcan_f : isAlgCanonCNFW x = false := Bool.eq_false_iff.mpr hcan
    rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
    · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx
      simp at hx
    · have hx_eq := SATCertificate.decodeFormula_sound hdec
      have hco : coSatWord (encodeFormula φ) = true := by
        rw [← OptimalProofSystems.unSatWord_eq_coSatWord_of_encodeFormula, ← hx_eq]
        exact hx
      obtain ⟨dagPf, hdag_ev⟩ := dagResVerifier.complete (encodeFormula φ) hco
      have hdag_acc : dagResVerifier.accepts (encodeFormula φ) dagPf = true :=
        (ClockedVerifierFor.accepts_eq_true_iff dagResVerifier _ _).mpr hdag_ev
      have hdag_chk := (dagResVerifier_accepts_formula_iff φ dagPf).mp hdag_acc
      refine ⟨pairWord [true] dagPf, ?_⟩
      dsimp only [checkSoSProofWord]
      simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, Bool.true_and, isWellFormedFormulaW_eq, hdec, Option.isSome_some]
      rwa [hx_eq]

private theorem sos_core_packCheckSoSProofWord :
    CorePolyTimeFn fun pf =>
      [match unpackPairProof pf with
        | some p => checkSoSProofWord p.1 p.2
        | none => false] :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkSoSProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun pf => by
    cases unpackPairProof pf with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for static Sum-of-Squares (`SoS`). -/
noncomputable def sosSystem : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP sos_core_packCheckSoSProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      exact sos_checkSoSProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := sos_checkSoSProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      dsimp only at hev
      rw [hpf] at hev
      exact hev }

private theorem sosSystem_accepts_iff (x pf : BWord) :
    sosSystem.accepts x pf = true ↔ checkSoSProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [sosSystem]
  have hev :=
    (corePolyTimeFn_bool_to_inP sos_core_packCheckSoSProofWord).choose_spec.choose_spec.choose_spec
      (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Clocked `BinaryMachine` `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for static
Sum-of-Squares (`SoS`). -/
noncomputable def sosVerifier : CookReckhowVerifier :=
  systemToVerifier sosSystem

/-- Characterization of `sosVerifier.accepts` on any encoded propositional formula
`encodeFormula φ`. -/
theorem sosVerifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    sosVerifier.accepts (encodeFormula φ) pf = true ↔
      checkSoSProofWord (encodeFormula φ) pf = true := by
  rw [sosVerifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact sosSystem_accepts_iff (encodeFormula φ) pf

/-- Unconditional canonical CNF soundness of `sosVerifier`: any accepted proof `pf` of
`encodeFormula cnf.toFormula` yields an explicit static `SoSProof cnf` with
`π.monomialSize ≤ π.termCount ≤ pf.length`. -/
theorem sosVerifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : SoSProof cnf, π.monomialSize ≤ pf.length ∧ π.termCount ≤ pf.length := by
  rw [sosVerifier_accepts_formula_iff] at h
  dsimp only [checkSoSProofWord] at h
  simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
  obtain ⟨π, hm, htc⟩ := sos_checkSoSEntriesW_sound cnf h.2
  exact ⟨π, le_trans hm (sndWord_length_le pf), le_trans htc (sndWord_length_le pf)⟩

/-- Rational bit-bounded canonical CNF completeness of `sosVerifier`: any `π : SoSProof cnf`
with rational coefficient bit-bound `sosCoeffBitBound π ≤ R` compiles to an accepted proof word
`pf` of length
`≤ 2048 * (π.termCount + π.sqTerms.length + π.axTerms.length + 1) * ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4)`. -/
theorem sosVerifier_complete_cnf {n R : Nat} (cnf : CNF n) (π : SoSProof cnf)
    (hR : sosCoeffBitBound π ≤ R) :
    ∃ pf : BWord,
      pf.length ≤
        2048 * (π.termCount + π.sqTerms.length + π.axTerms.length + 1) *
          ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4) ∧
      sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨entriesW, hlen, hchk⟩ := sos_checkSoSEntriesW_complete cnf π hR
  refine ⟨pairWord [false] entriesW, ?_, ?_⟩
  · rw [pairWord_length, List.length_singleton]
    let B := (π.termCount + π.sqTerms.length + π.axTerms.length + 1) *
      ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4)
    have h1 : 1 ≤ B := Nat.mul_pos (by omega) (by omega)
    have hlenB : entriesW.length ≤ 1024 * B := hlen.trans_eq (by dsimp only [B]; ring)
    have h2048 : 2048 * (π.termCount + π.sqTerms.length + π.axTerms.length + 1) *
        ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4) = 2048 * B := by
      dsimp only [B]; ring
    rw [h2048]; omega
  · rw [sosVerifier_accepts_formula_iff]
    dsimp only [checkSoSProofWord]
    simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
    exact hchk

/-- Sparse negative-literal `SA → SoS` compilation completeness: any `π : SAProof cnf` whose
juntas each have at most `Cneg` negated literals compiles via `saToSoS π` to an accepted
`sosVerifier` proof word of length
`≤ 65536 * (Cneg + 1) * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`, avoiding `2 ^ D`
blowup even when `π.degree = Θ(n)`. -/
theorem sosVerifier_complete_of_saProof_negCount {n Cneg : Nat} (cnf : CNF n) (π : SAProof cnf)
    (hnegJ : ∀ h ∈ π.juntaTerms, (h.junta.lits.filter (fun l => !l.sign)).length ≤ Cneg)
    (hnegAx : ∀ t ∈ π.axiomTerms, (t.junta.lits.filter (fun l => !l.sign)).length ≤ Cneg) :
    ∃ pf : BWord,
      pf.length ≤
        65536 * (Cneg + 1) * 2 ^ Cneg * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  let π_sos := saToSoS π
  let R := 4 * π.size + 4 * Cneg + 16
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
      · exact Nat.le_trans (by omega) (ih (init + g y + 1) hys)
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
  have hj_rat : ∀ (J : JuntaTerm n) (hneg : (J.lits.filter (fun l => !l.sign)).length ≤ Cneg)
      (mc : Monomial n × ℚ), mc ∈ (QMLPoly.ofMLPoly J.toMLPoly).terms →
      (encodeRatB mc.2).length ≤ R := by
    intro J hneg mc hmc
    dsimp only [QMLPoly.ofMLPoly] at hmc
    rcases List.mem_map.mp hmc with ⟨mci, hmci, rfl⟩
    have hnat := (junta_negCount_toMLPoly_bounds J hneg).2 mci hmci
    have hlog : Nat.log2 mci.2.natAbs ≤ Cneg := by
      rcases Nat.eq_zero_or_pos mci.2.natAbs with hz | hpos
      · simp [hz]
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr
          (Nat.lt_of_le_of_lt hnat (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self Cneg))))
    dsimp only [encodeRatB, R]
    simp only [Rat.num_intCast, Rat.den_intCast]
    have he := encodeIntB_length_le_log2 mci.2
    have h1 := encodeNatB_length_le_log2 1
    have hl1 : Nat.log2 1 = 0 := rfl
    rw [hl1] at h1
    rw [pairWord_length]
    omega
  have hR_sos : sosCoeffBitBound π_sos ≤ R := by
    have hsq : π_sos.sqTerms.foldl (fun m t =>
        max m (max (encodeRatB t.coeff).length
          (t.poly.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) 0 ≤ R := by
      have hrec : ∀ (xs : List (SoSSquareTerm n)),
          (∀ t ∈ xs, (encodeRatB t.coeff).length ≤ R ∧
            ∀ mc ∈ t.poly.terms, (encodeRatB mc.2).length ≤ R) →
          ∀ init ≤ R, xs.foldl (fun m t =>
            max m (max (encodeRatB t.coeff).length
              (t.poly.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) init ≤ R := by
        intro xs hxs init hi
        induction xs generalizing init with
        | nil => exact hi
        | cons t ts ih =>
          rcases hxs t (by simp) with ⟨htc, htp⟩
          have htm : t.poly.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0 ≤ R := by
            have hrec2 : ∀ (ys : List (Monomial n × ℚ)),
                (∀ mc ∈ ys, (encodeRatB mc.2).length ≤ R) →
                ∀ k ≤ R, ys.foldl (fun a b => max a (encodeRatB b.2).length) k ≤ R := by
              intro ys hys k hk
              induction ys generalizing k with
              | nil => exact hk
              | cons b bs ihb => exact ihb (fun c hc => hys c (by simp [hc])) _ (max_le hk (hys b (by simp)))
            exact hrec2 t.poly.terms htp 0 (Nat.zero_le R)
          exact ih (fun t' ht' => hxs t' (by simp [ht'])) _ (max_le hi (max_le htc htm))
      refine hrec π_sos.sqTerms (fun t ht => ?_) 0 (Nat.zero_le R)
      dsimp only [π_sos, saToSoS] at ht
      rcases List.mem_map.mp ht with ⟨h, hh, rfl⟩
      have hc := encodeRatB_div_nat_length_le h.coeff π.denom π.denom_pos
      have hlogh := hlog_ju h hh
      refine ⟨by dsimp only [saJuntaToSoSSquare, R]; omega, fun mc hmc => ?_⟩
      exact hj_rat h.junta (hnegJ h hh) mc hmc
    have hax : π_sos.axTerms.foldl (fun m t =>
        max m (max (encodeRatB t.coeff).length
          (t.mult.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) 0 ≤ R := by
      have hrec : ∀ (xs : List (SoSAxiomTerm n)),
          (∀ t ∈ xs, (encodeRatB t.coeff).length ≤ R ∧
            ∀ mc ∈ t.mult.terms, (encodeRatB mc.2).length ≤ R) →
          ∀ init ≤ R, xs.foldl (fun m t =>
            max m (max (encodeRatB t.coeff).length
              (t.mult.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0))) init ≤ R := by
        intro xs hxs init hi
        induction xs generalizing init with
        | nil => exact hi
        | cons t ts ih =>
          rcases hxs t (by simp) with ⟨htc, htp⟩
          have htm : t.mult.terms.foldl (fun k mc => max k (encodeRatB mc.2).length) 0 ≤ R := by
            have hrec2 : ∀ (ys : List (Monomial n × ℚ)),
                (∀ mc ∈ ys, (encodeRatB mc.2).length ≤ R) →
                ∀ k ≤ R, ys.foldl (fun a b => max a (encodeRatB b.2).length) k ≤ R := by
              intro ys hys k hk
              induction ys generalizing k with
              | nil => exact hk
              | cons b bs ihb => exact ihb (fun c hc => hys c (by simp [hc])) _ (max_le hk (hys b (by simp)))
            exact hrec2 t.mult.terms htp 0 (Nat.zero_le R)
          exact ih (fun t' ht' => hxs t' (by simp [ht'])) _ (max_le hi (max_le htc htm))
      refine hrec π_sos.axTerms (fun t ht => ?_) 0 (Nat.zero_le R)
      dsimp only [π_sos, saToSoS] at ht
      rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
      have hc := encodeRatB_div_nat_length_le t0.coeff π.denom π.denom_pos
      have hlogt := hlog_ax t0 ht0
      refine ⟨by dsimp only [saAxiomToSoSAxiom, R]; omega, fun mc hmc => ?_⟩
      exact hj_rat t0.junta (hnegAx t0 ht0) mc hmc
    exact max_le hsq hax
  obtain ⟨pf, hlen, hacc⟩ := sosVerifier_complete_cnf cnf π_sos hR_sos
  refine ⟨pf, Nat.le_trans hlen ?_, hacc⟩
  have hsq_len : π_sos.sqTerms.length = π.juntaTerms.length := by simp [π_sos, saToSoS]
  have hax_len : π_sos.axTerms.length = π.axiomTerms.length := by simp [π_sos, saToSoS]
  have htc_bd : π_sos.termCount ≤ 2 ^ Cneg * (π.juntaTerms.length + π.axiomTerms.length) := by
    have hsq_sum : (π_sos.sqTerms.map fun t => t.poly.terms.length).sum ≤
        π.juntaTerms.length * 2 ^ Cneg := by
      have hrec : ∀ (js : List (SAJuntaTerm n)) (hjs : ∀ h ∈ js, h ∈ π.juntaTerms),
          ((js.map (saJuntaToSoSSquare π.denom)).map fun t => t.poly.terms.length).sum ≤
            js.length * 2 ^ Cneg := by
        intro js hjs
        induction js with
        | nil => simp
        | cons h hs ih =>
          have hb := (junta_negCount_toMLPoly_bounds h.junta (hnegJ h (hjs h (by simp)))).1
          have hlen_of : (QMLPoly.ofMLPoly h.junta.toMLPoly).terms.length = h.junta.toMLPoly.terms.length := by
            dsimp only [QMLPoly.ofMLPoly]; simp [List.length_map]
          have ih' := ih (fun h' hh' => hjs h' (by simp [hh']))
          simp only [List.map_cons, List.sum_cons, List.length_cons, saJuntaToSoSSquare]
          nlinarith
      exact hrec π.juntaTerms (fun _ hh => hh)
    have hax_sum : (π_sos.axTerms.map fun t => t.mult.terms.length).sum ≤
        π.axiomTerms.length * 2 ^ Cneg := by
      have hrec : ∀ (axs : List (SAAxiomTerm n)) (haxs : ∀ t ∈ axs, t ∈ π.axiomTerms),
          ((axs.map (saAxiomToSoSAxiom π.denom)).map fun t => t.mult.terms.length).sum ≤
            axs.length * 2 ^ Cneg := by
        intro axs haxs
        induction axs with
        | nil => simp
        | cons t ts ih =>
          have hb := (junta_negCount_toMLPoly_bounds t.junta (hnegAx t (haxs t (by simp)))).1
          have hlen_of : (QMLPoly.ofMLPoly t.junta.toMLPoly).terms.length = t.junta.toMLPoly.terms.length := by
            dsimp only [QMLPoly.ofMLPoly]; simp [List.length_map]
          have ih' := ih (fun t' ht' => haxs t' (by simp [ht']))
          simp only [List.map_cons, List.sum_cons, List.length_cons, saAxiomToSoSAxiom]
          nlinarith
      exact hrec π.axiomTerms (fun _ ht => ht)
    dsimp only [SoSProof.termCount]
    rw [sos_foldl_add_eq_sum, sos_foldl_add_eq_sum]
    simp only [Nat.zero_add]
    nlinarith
  let Z := π.size + (encodeCNFW cnf).length + n + 2
  have hpow : 1 ≤ 2 ^ Cneg := Nat.one_le_pow Cneg 2 (by decide)
  have hC_pow_aux : ∀ k : Nat, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      have hm : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega
  have hC_pow : Cneg ≤ 2 ^ Cneg := hC_pow_aux Cneg
  have h1 : π_sos.termCount + π_sos.sqTerms.length + π_sos.axTerms.length + 1 ≤
      2 * 2 ^ Cneg * Z := by
    rw [hsq_len, hax_len]
    have : π.juntaTerms.length + π.axiomTerms.length + 1 ≤ Z := by omega
    nlinarith
  have hZ2 : 2 ≤ Z := by omega
  have h2 : (n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4 ≤ 16 * (Cneg + 1) * Z ^ 2 := by
    have hnZ : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hZ_ge : π.size + (encodeCNFW cnf).length + 2 ≤ Z := by dsimp only [Z]; omega
    have hZ_sq : 2 * Z ≤ Z ^ 2 := by nlinarith
    have hcZ : 4 * π.size + (encodeCNFW cnf).length + 20 ≤ 12 * Z ^ 2 := by omega
    have h12 : 12 * Z ^ 2 ≤ 12 * (Cneg + 1) * Z ^ 2 := by nlinarith
    have h4C : 4 * Cneg ≤ 4 * (Cneg + 1) * Z ^ 2 := by
      have hZ2_1 : 1 ≤ Z ^ 2 := by nlinarith
      nlinarith
    have hhn : (n + 1) ^ 2 ≤ (Cneg + 1) * Z ^ 2 := by nlinarith
    dsimp only [R]
    nlinarith
  have hcalc : 2048 * (π_sos.termCount + π_sos.sqTerms.length + π_sos.axTerms.length + 1) *
      ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4) ≤
      65536 * (Cneg + 1) * 2 ^ Cneg * Z ^ 3 := by
    calc
      2048 * (π_sos.termCount + π_sos.sqTerms.length + π_sos.axTerms.length + 1) *
          ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4)
        ≤ 2048 * (2 * 2 ^ Cneg * Z) * (16 * (Cneg + 1) * Z ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2048 h1) h2
      _ = 65536 * (Cneg + 1) * 2 ^ Cneg * Z ^ 3 := by ring
  exact hcalc

/-- Bounded-degree `SA → SoS` compilation completeness: any `π : SAProof cnf` with `π.degree ≤ D`
and deduplicated-junta literals (e.g., `∀ h, h.junta.lits.length ≤ D`) compiles via `saToSoS π` to an
accepted `sosVerifier` proof word of length
`≤ 65536 * (D + 1) * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`. -/
theorem sosVerifier_complete_of_saProof {n D : Nat} (cnf : CNF n) (π : SAProof cnf)
    (hJ : ∀ h ∈ π.juntaTerms, h.junta.lits.length ≤ D)
    (hAx : ∀ t ∈ π.axiomTerms, t.junta.lits.length ≤ D) :
    ∃ pf : BWord,
      pf.length ≤
        65536 * (D + 1) * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true :=
  sosVerifier_complete_of_saProof_negCount cnf π
    (fun h hh => Nat.le_trans (List.length_filter_le _ _) (hJ h hh))
    (fun t ht => Nat.le_trans (List.length_filter_le _ _) (hAx t ht))

end PNP.SoSWordVerifier
