import PNP.AlgebraicPCRVerifier

/-!
# Clocked `BinaryMachine` Verifier for `NS` (`nsF2Verifier`) and Block-Lifting Bridge

This module completes the clocked `BinaryMachine` verifier layer over `PNP.AlgebraicPCRVerifier`,
constructing the concrete Nullstellensatz (`NS`) system `nsF2System` and verifier `nsF2Verifier`
over `𝔽₂`, bidirectional bounded-width soundness (`nsF2Verifier_accepts_cnf_sound`) and
completeness (`nsF2Verifier_complete_cnf`), and the word-level block-lifting upper and exponential
lower-bound transfer theorems (`nsF2_blockLift_poly_witness`, `pcrF2_blockLift_poly_witness`,
`pcrF2_blockLift_exp_lb`, `nsF2_blockLift_exp_lb`) following Susanna F. de Rezende, Mika Göös,
Jakob Nordström, Toniann Pitassi, Robert Robere, and Dmitry Sokolov (*STOC 2021* / `ECCC TR20-064`
Rev 2).

Historical scope note: Revision 1 of `ECCC TR20-064` initially claimed `NP`-hardness of automating
Sherali–Adams (`SA`), which was formally retracted in Revision 2 and the published *STOC 2021*
paper; this formalization strictly targets **Nullstellensatz (`NS`)** and **Polynomial Calculus
with Resolution (`PC` / `PCR`)**.
-/

namespace PNP.AlgebraicProofVerifiers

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
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.AlgebraicF2PolyWordCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 3: `nsF2System` and `nsF2Verifier` (`Nullstellensatz` over `𝔽₂`) -/

private theorem algVerif_pairWord_fst_snd_eq {w : BWord}
    (h : (unpairWord w).isSome = true) :
    pairWord (fstWord w) (sndWord w) = w := by
  rcases hu : unpairWord w with _ | ⟨hd, tl⟩
  · rw [hu] at h; simp at h
  · have hu' := hu
    dsimp only [unpairWord] at hu'
    rcases hp : parseUnary w with _ | ⟨k, rest⟩
    · simp [hp] at hu'
    · simp only [hp] at hu'
      split_ifs at hu' with hkr
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
      rcases hu' with ⟨rfl, rfl⟩
      have hps := parseUnary_sound hp
      simp only [fstWord, sndWord, hu, Option.getD_some, pairWord]
      have htk : (rest.take k).length = k := by simp [Nat.min_eq_left hkr]
      rw [htk, List.append_assoc, List.take_append_drop, ← hps]

private def nsChainStepW (litW st nW : BWord) : BWord :=
  let ok := fstWord st == [true]
  let curQ := fstWord (sndWord st)
  let remQs := sndWord (sndWord st)
  if ok && (unpairWord remQs).isSome then
    let nextQ := fstWord remQs
    let restQs := sndWord remQs
    let ok' := checkPolyW nW nextQ && f2PolyEqW nextQ (mulLitF2PolyW litW curQ)
    pairWord [ok'] (pairWord nextQ restQs)
  else
    pairWord [false] (pairWord [] [])

private theorem core_nsChainStepW :
    CorePolyTimeFn
      (fun q => nsChainStepW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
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
    (core_checkPolyW p_nW p_nextQ)
    (core_f2PolyEqW p_nextQ (core_mulLitF2PolyW_of p_lit p_curQ))
  have p_trueB := core_pair p_ok' (core_pair p_nextQ p_restQs)
  have p_falseB := core_const (pairWord [false] (pairWord [] []))
  exact (core_ite p_cond p_trueB p_falseB).of_eq fun q => by
    dsimp only [nsChainStepW]
    cases ((fstWord (fstWord (sndWord q)) == [true]) &&
      (unpairWord (sndWord (sndWord (fstWord (sndWord q))))).isSome) <;> rfl

/-- Evaluate a single Nullstellensatz literal-chain entry `entryW = pairWord jW (pairWord q0W qsW)`
against canonical CNF parameters `(nW, cnfLenW, cnfRev)`, returning `pairWord [true] qwW` where
`qwW` is the final multilinear product word `Q_w` on success, and `pairWord [false] []` otherwise. -/
def evalNSEntryW (nW cnfLenW cnfRev entryW : BWord) : BWord :=
  if (unpairWord entryW).isSome && (unpairWord (sndWord entryW)).isSome then
    let jW := fstWord entryW
    let q0W := fstWord (sndWord entryW)
    let qsW := sndWord (sndWord entryW)
    if (isUnaryWordBool jW && isUnaryWordBool cnfLenW && decide (jW.length < cnfLenW.length)) &&
        checkPolyW nW q0W && decide (decodePairList qsW |>.isSome) then
      let clauseW := getRevWord cnfLenW cnfRev jW
      let outSt := pairListStateFoldl nsChainStepW clauseW
        (pairWord [true] (pairWord q0W qsW)) nW
      if (fstWord outSt == [true]) && (sndWord (sndWord outSt)).isEmpty then
        pairWord [true] (fstWord (sndWord outSt))
      else
        pairWord [false] []
    else
      pairWord [false] []
  else
    pairWord [false] []

private theorem evalNSEntryW_snd_len_le (nW cnfLenW cnfRev entryW : BWord) :
    (sndWord (evalNSEntryW nW cnfLenW cnfRev entryW)).length ≤ entryW.length := by
  dsimp only [evalNSEntryW]
  split_ifs with h1 h2 h3
  · rw [sndWord_pairWord]
    simp only [Bool.and_eq_true] at h1
    have hpair_snd : pairWord (fstWord (sndWord entryW)) (sndWord (sndWord entryW)) =
        sndWord entryW := algVerif_pairWord_fst_snd_eq h1.2
    dsimp only [pairListStateFoldl]
    have hinv : ∀ (bits rem st : BWord),
        (∃ (b : Bool) (cQ rQs : BWord),
          st = pairWord [b] (pairWord cQ rQs) ∧
          (pairWord cQ rQs).length ≤ (sndWord entryW).length + 1) →
        (fstWord (sndWord (sndWord (bits.foldl (fun acc _ =>
          let r := fstWord acc
          let s := sndWord acc
          if r.isEmpty then acc else pairWord (sndWord r) (nsChainStepW (fstWord r) s nW))
          (pairWord rem st))))).length ≤ entryW.length := by
      intro bits
      induction bits with
      | nil =>
          intro rem st ⟨b, cQ, rQs, hst, hle⟩
          subst hst
          simp only [List.foldl_nil, sndWord_pairWord, fstWord_pairWord]
          rw [pairWord_length] at hle
          have hs := sndWord_length_le entryW
          omega
      | cons _ bs ih =>
          intro rem st ⟨b, cQ, rQs, hst, hle⟩
          simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
          cases rem with
          | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              exact ih [] st ⟨b, cQ, rQs, hst, hle⟩
          | cons bit br =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              refine ih (sndWord (bit :: br)) _ ?_
              subst hst
              dsimp only [nsChainStepW]
              simp only [fstWord_pairWord, sndWord_pairWord]
              split_ifs with hc
              · simp only [Bool.and_eq_true] at hc
                refine ⟨_, fstWord rQs, sndWord rQs, rfl, ?_⟩
                rw [algVerif_pairWord_fst_snd_eq hc.2]
                rw [pairWord_length] at hle
                omega
              · refine ⟨false, [], [], rfl, ?_⟩
                simp [pairWord_length]
    exact hinv _ _ _ ⟨true, _, _, rfl, by rw [hpair_snd]; omega⟩
  · simp [sndWord_pairWord]
  · simp [sndWord_pairWord]
  · simp [sndWord_pairWord]

/-- `evalNSEntryW` preserves `CorePolyTimeFn`. -/
theorem core_evalNSEntryW {fn fclen fcrev fentry : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hclen : CorePolyTimeFn fclen)
    (hcrev : CorePolyTimeFn fcrev) (hentry : CorePolyTimeFn fentry) :
    CorePolyTimeFn (fun u => evalNSEntryW (fn u) (fclen u) (fcrev u) (fentry u)) := by
  have p_jW := core_fst_of hentry
  have p_snd := core_snd_of hentry
  have p_q0 := core_fst_of p_snd
  have p_qs := core_snd_of p_snd
  have p_clause := core_getRevWord_of hclen hcrev p_jW
  have p_init := core_pair (core_const [true]) (core_pair p_q0 p_qs)
  obtain ⟨Ce, De, hCe⟩ := core_out_len_bound hentry
  have hfold := core_pairListStateFoldl p_clause p_init
    (itemStep := fun item st u => nsChainStepW item st (fn u))
    ((core_comp core_nsChainStepW (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hn (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st _ => ∃ (b : Bool) (cQ rQs : BWord),
      st = pairWord [b] (pairWord cQ rQs) ∧
      (pairWord cQ rQs).length ≤ (pairWord (fstWord (sndWord (fentry u)))
        (sndWord (sndWord (fentry u)))).length + 1)
    (4 * Ce + 12) De
    (fun _ => ⟨true, _, _, rfl, by omega⟩)
    (fun u st _ _ ⟨b, cQ, rQs, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, pairWord_length, List.length_singleton]
      have hs1 := fstWord_length_le (sndWord (fentry u))
      have hs2 := sndWord_length_le (sndWord (fentry u))
      have hs0 := sndWord_length_le (fentry u)
      rw [pairWord_length, pairWord_length] at hle
      have h1 : 1 ≤ (u.length + 1) ^ De := Nat.pow_pos (Nat.succ_pos _)
      have hce := hCe u
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
    (fun _ _ st _ _ _ _ ⟨b, cQ, rQs, hst, hle⟩ => by
      subst hst
      dsimp only [nsChainStepW]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        refine ⟨_, fstWord rQs, sndWord rQs, rfl, ?_⟩
        rw [algVerif_pairWord_fst_snd_eq hc.2]
        rw [pairWord_length] at hle
        omega
      · exact ⟨false, [], [], rfl, by simp [pairWord_length]⟩)
  have hfold' : CorePolyTimeFn (fun u =>
      pairListStateFoldl nsChainStepW
        (getRevWord (fclen u) (fcrev u) (fstWord (fentry u)))
        (pairWord [true] (pairWord (fstWord (sndWord (fentry u)))
          (sndWord (sndWord (fentry u))))) (fn u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  have p_c1 := core_andW (core_unpair_isSome_of hentry) (core_unpair_isSome_of p_snd)
  have p_c2 := core_andW
    (core_andW (core_unaryLT_of p_jW hclen) (core_checkPolyW hn p_q0))
    (core_isPairList_of p_qs)
  have p_c3 := core_andW
    (core_eq (core_fst_of hfold') (core_const [true]))
    (core_isNil_of (core_snd_of (core_snd_of hfold')))
  have p_succ := core_pair (core_const [true]) (core_fst_of (core_snd_of hfold'))
  have p_fail := core_const (pairWord [false] [])
  refine (core_ite p_c1 (core_ite p_c2 (core_ite p_c3 p_succ p_fail) p_fail) p_fail).of_eq
    fun u => ?_
  dsimp only [evalNSEntryW]
  cases ((unpairWord (fentry u)).isSome && (unpairWord (sndWord (fentry u))).isSome)
  · rfl
  · simp only [↓reduceIte]
    cases (((isUnaryWordBool (fstWord (fentry u)) && isUnaryWordBool (fclen u) &&
      decide ((fstWord (fentry u)).length < (fclen u).length)) &&
      checkPolyW (fn u) (fstWord (sndWord (fentry u))) &&
      decide (decodePairList (sndWord (sndWord (fentry u))) |>.isSome)))
    · rfl
    · simp only [↓reduceIte]
      cases ((fstWord (pairListStateFoldl nsChainStepW
          (getRevWord (fclen u) (fcrev u) (fstWord (fentry u)))
          (pairWord [true] (pairWord (fstWord (sndWord (fentry u)))
            (sndWord (sndWord (fentry u))))) (fn u)) == [true]) &&
        (sndWord (sndWord (pairListStateFoldl nsChainStepW
          (getRevWord (fclen u) (fcrev u) (fstWord (fentry u)))
          (pairWord [true] (pairWord (fstWord (sndWord (fentry u)))
            (sndWord (sndWord (fentry u))))) (fn u)))).isEmpty) <;> rfl

private def nsEntriesFoldStep (entryW st ctx : BWord) : BWord :=
  let nW := fstWord ctx
  let cnfLenW := fstWord (sndWord ctx)
  let cnfRev := sndWord (sndWord ctx)
  let res := evalNSEntryW nW cnfLenW cnfRev entryW
  let ok := (fstWord st == [true]) && (fstWord res == [true])
  let nextSum := if ok then pairListConcatW (sndWord st) (sndWord res) else []
  pairWord [ok] nextSum

/-- Verify a pair-list `entriesW` of Nullstellensatz literal-chain entries over `𝔽₂` against
`nW = unary n` and `cnfW = encodeCNFW cnf`, checking that every entry is valid and the sum of
all entry product polynomials equals `1` modulo `X v ^ 2 - X v`. -/
def checkNSEntriesW (nW cnfW entriesW : BWord) : Bool :=
  let ctx := pairWord nW (pairWord (pairListLenW cnfW) (pairListReverseW cnfW))
  let outSt := pairListStateFoldl nsEntriesFoldStep entriesW (pairWord [true] []) ctx
  decide (decodePairList entriesW |>.isSome) && (fstWord outSt == [true]) &&
    f2PolyEqW (sndWord outSt) (encodePairList [[]])

/-- `checkNSEntriesW` preserves `CorePolyTimeFn`. -/
theorem core_checkNSEntriesW {fn fcnf fentries : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hcnf : CorePolyTimeFn fcnf) (hentries : CorePolyTimeFn fentries) :
    CorePolyTimeFn (fun u => [checkNSEntriesW (fn u) (fcnf u) (fentries u)]) := by
  have hstep : CorePolyTimeFn
      (fun q => nsEntriesFoldStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have p_ent := core_fst
    have p_st := core_fst_of core_snd
    have p_ctx := core_snd_of core_snd
    have p_res := core_evalNSEntryW (core_fst_of p_ctx)
      (core_fst_of (core_snd_of p_ctx)) (core_snd_of (core_snd_of p_ctx)) p_ent
    have p_ok := core_andW
      (core_eq (core_fst_of p_st) (core_const [true]))
      (core_eq (core_fst_of p_res) (core_const [true]))
    have p_sum := core_ite p_ok
      (core_pairListConcatW_of (core_snd_of p_st) (core_snd_of p_res))
      (core_const [])
    exact (core_pair p_ok p_sum).of_eq fun q => by
      dsimp only [nsEntriesFoldStep]
      cases ((fstWord (fstWord (sndWord q)) == [true]) &&
        (fstWord (evalNSEntryW (fstWord (sndWord (sndWord q)))
          (fstWord (sndWord (sndWord (sndWord q))))
          (sndWord (sndWord (sndWord (sndWord q)))) (fstWord q)) == [true])) <;> rfl
  have p_ctx := core_pair hn
    (core_pair (core_pairListLenW_of hcnf) (core_pairListReverseW_of hcnf))
  obtain ⟨Ce, De, hCe⟩ := core_out_len_bound hentries
  have hfold := core_pairListStateFoldl hentries (core_const (pairWord [true] []))
    (itemStep := fun item st u =>
      nsEntriesFoldStep item st
        (pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u)))))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp p_ctx (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st remLen => ∃ (ok : Bool) (sumW : BWord),
      st = pairWord [ok] sumW ∧
      sumW.length + 2 * remLen ≤ 2 * (fentries u).length)
    (2 * Ce + 6) De
    (fun _ => ⟨true, [], rfl, by simp⟩)
    (fun u st remLen _ ⟨ok, sumW, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, List.length_singleton]
      have h1 : 1 ≤ (u.length + 1) ^ De := Nat.pow_pos (Nat.succ_pos _)
      have hce := hCe u
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
    (fun u item st remLen remNext hlt _ ⟨ok, sumW, hst, hle⟩ => by
      subst hst
      dsimp only [nsEntriesFoldStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with hok
      · rw [hok]
        refine ⟨true, _, rfl, ?_⟩
        have hc := pairListConcatW_length_le sumW
          (sndWord (evalNSEntryW (fn u) (pairListLenW (fcnf u))
            (pairListReverseW (fcnf u)) item))
        have he := evalNSEntryW_snd_len_le (fn u) (pairListLenW (fcnf u))
          (pairListReverseW (fcnf u)) item
        omega
      · have hf : (([ok] == [true]) &&
            (fstWord (evalNSEntryW (fn u) (pairListLenW (fcnf u))
              (pairListReverseW (fcnf u)) item) == [true])) = false :=
          Bool.eq_false_iff.mpr hok
        rw [hf]
        refine ⟨false, [], rfl, ?_⟩
        simp only [List.length_nil]
        omega)
  have hfold' : CorePolyTimeFn (fun u =>
      pairListStateFoldl nsEntriesFoldStep (fentries u) (pairWord [true] [])
        (pairWord (fn u) (pairWord (pairListLenW (fcnf u)) (pairListReverseW (fcnf u))))) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  have p_pl := core_isPairList_of hentries
  have p_ok := core_eq (core_fst_of hfold') (core_const [true])
  have p_one := core_f2PolyEqW (core_snd_of hfold') (core_const (encodePairList [[]]))
  exact (core_andW (core_andW p_pl p_ok) p_one).of_eq fun u => by
    dsimp only [checkNSEntriesW]

/-- Computable `CorePolyTimeFn` proof verifier for Nullstellensatz (`NS`) over `𝔽₂`. On canonical
CNF words (`isAlgCanonCNFW x = true`), requires tag `[false]` and `checkNSEntriesW`; on
non-canonical well-formed formulas, requires tag `[true]` and `checkDAGProofWord`. -/
def checkNSProofWord (x pf : BWord) : Bool :=
  if isAlgCanonCNFW x then
    let nc := parseCanonCNFW x
    (fstWord pf == [false]) && checkNSEntriesW (fstWord nc) (sndWord nc) (sndWord pf)
  else
    (fstWord pf == [true]) && isWellFormedFormulaW x && checkDAGProofWord x (sndWord pf)

/-- `checkNSProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkNSProofWord :
    CorePolyTimeFn (fun u => [checkNSProofWord (fstWord u) (sndWord u)]) := by
  have p_x := core_fst
  have p_pf := core_snd
  have p_nc := core_comp core_parseCanonCNFW p_x
  have hcan : CorePolyTimeFn (fun u => [isAlgCanonCNFW (fstWord u)]) :=
    core_comp core_isAlgCanonCNFW p_x
  have hbranchC := core_andW (core_eq (core_fst_of p_pf) (core_const [false]))
    (core_checkNSEntriesW (core_fst_of p_nc) (core_snd_of p_nc) (core_snd_of p_pf))
  have hwf : CorePolyTimeFn (fun u => [isWellFormedFormulaW (fstWord u)]) :=
    core_comp core_isWellFormedFormulaW p_x
  have hdag : CorePolyTimeFn (fun u => [checkDAGProofWord (fstWord u) (sndWord (sndWord u))]) :=
    (core_comp core_checkDAGProofWord (core_pair p_x (core_snd_of p_pf))).of_eq fun u => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hbranchF := core_andW
    (core_andW (core_eq (core_fst_of p_pf) (core_const [true])) hwf)
    hdag
  exact (core_ite hcan hbranchC hbranchF).of_eq fun u => by
    unfold checkNSProofWord
    cases isAlgCanonCNFW (fstWord u) <;> rfl

/-- Total degree of any multilinearized `𝔽₂` polynomial `mlRep p` over `Fin m` is at most `m`. -/
theorem polyDeg_mlRep_le {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    polyDeg (mlRep p) ≤ m := by
  classical
  dsimp only [polyDeg]
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  obtain ⟨he_eq, _⟩ := mem_support_mlRep he
  rw [he_eq]
  have hsum : (setExp e.support).sum (fun _ k => k) = e.support.card := by
    rw [Finsupp.sum_of_support_subset _ (by rw [support_setExp]) _ (fun _ _ => rfl)]
    calc
      (∑ x ∈ e.support, setExp e.support x) = ∑ _x ∈ e.support, 1 :=
        Finset.sum_congr rfl fun x hx => by simp [setExp_apply, hx]
      _ = e.support.card := by simp
  rw [hsum]
  exact le_trans (Finset.card_le_univ _) (by simp)

private theorem polyDeg_decodeF2Poly_le (m : Nat) (pW : BWord) :
    polyDeg (decodeF2Poly m pW) ≤ m := by
  rw [← mlRep_decodeF2Poly]
  exact polyDeg_mlRep_le _

private theorem nsChainStepW_stay_false (nW : BWord) :
    ∀ (xs : List BWord),
      fstWord (xs.foldl (fun st item => nsChainStepW item st nW)
        (pairWord [false] (pairWord [] []))) = [false] := by
  intro xs
  induction xs with
  | nil => simp [fstWord_pairWord]
  | cons x rest ih =>
      simp only [List.foldl_cons, nsChainStepW, fstWord_pairWord]
      have hf : ([false] == [true]) = false := rfl
      rw [hf, Bool.false_and]
      exact ih

private theorem evalNSEntryW_sound {n : Nat} (cnf : CNF n) {entryW : BWord}
    (hok : fstWord (evalNSEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW) = [true]) :
    let qwW := sndWord (evalNSEntryW (unary n) (unary cnf.length)
      (encodePairList (cnf.map encodeClauseW).reverse) entryW)
    checkPolyW (unary n) qwW = true ∧
    ∃ (j : Fin cnf.length) (P₀ : MvPolynomial (Fin n) (ZMod 2)),
      polySize P₀ ≤ entryW.length ∧
      polyDeg P₀ ≤ n ∧
      decodeF2Poly n qwW = mlRep (clausePoly (ZMod 2) cnf[j.val] * P₀) := by
  have hraw := hok
  dsimp only [evalNSEntryW] at hraw
  split_ifs at hraw with h1 h2 h3
  · have h2_raw := h2
    have h3_raw := h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2 h3
    rcases h2 with ⟨⟨⟨⟨hju, _⟩, hjlen⟩, hq0_chk⟩, hqs_some⟩
    obtain ⟨j, hjW_eq⟩ := (isUnaryWordBool_iff (fstWord entryW)).mp hju
    rw [hjW_eq, unary_length, unary_length] at hjlen
    have hj_lt : j < cnf.length := by omega
    obtain ⟨qs, hqs_dec⟩ := Option.isSome_iff_exists.mp hqs_some
    have hqs_eq := decodePairList_sound hqs_dec
    have hget_cl : getRevWord (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) (fstWord entryW) =
        encodePairList (cnf[j].map encodeLitW) := by
      have hlm : cnf.length = (cnf.map encodeClauseW).length := (List.length_map _).symm
      rw [hjW_eq, hlm, getRevWord_eq (by simp [hj_lt]), List.getElem_map]
      rfl
    have hchain : ∀ (ls : Clause n) (curQ : BWord)
        (_hp : checkPolyW (unary n) curQ = true) (remQs : List BWord),
        fstWord ((ls.map encodeLitW).foldl
          (fun st item => nsChainStepW item st (unary n))
          (pairWord [true] (pairWord curQ (encodePairList remQs)))) = [true] →
        (sndWord (sndWord ((ls.map encodeLitW).foldl
          (fun st item => nsChainStepW item st (unary n))
          (pairWord [true] (pairWord curQ (encodePairList remQs)))))).isEmpty = true →
        let outQ := fstWord (sndWord ((ls.map encodeLitW).foldl
          (fun st item => nsChainStepW item st (unary n))
          (pairWord [true] (pairWord curQ (encodePairList remQs)))))
        checkPolyW (unary n) outQ = true ∧
        decodeF2Poly n outQ = mlRep (clausePoly (ZMod 2) ls * decodeF2Poly n curQ) := by
      intro ls
      induction ls with
      | nil =>
          intro curQ hp remQs _ _
          simp only [List.map_nil, List.foldl_nil, sndWord_pairWord, fstWord_pairWord,
            clausePoly, List.prod_nil, one_mul, mlRep_decodeF2Poly]
          exact ⟨hp, trivial⟩
      | cons l rest ih =>
          intro curQ hp remQs hfold_ok hfold_emp
          simp only [List.map_cons, List.foldl_cons] at hfold_ok hfold_emp ⊢
          cases remQs with
          | nil =>
              have hstep_nil : nsChainStepW (encodeLitW l)
                  (pairWord [true] (pairWord curQ (encodePairList []))) (unary n) =
                  pairWord [false] (pairWord [] []) := by
                simp [nsChainStepW, encodePairList, unpairWord, parseUnary,
                  fstWord_pairWord, sndWord_pairWord]
              rw [hstep_nil, nsChainStepW_stay_false] at hfold_ok
              simp at hfold_ok
          | cons q1 qrest =>
              have hstep_cons : nsChainStepW (encodeLitW l)
                  (pairWord [true] (pairWord curQ (encodePairList (q1 :: qrest)))) (unary n) =
                  pairWord
                    [checkPolyW (unary n) q1 &&
                      f2PolyEqW q1 (mulLitF2PolyW (encodeLitW l) curQ)]
                    (pairWord q1 (encodePairList qrest)) := by
                simp [nsChainStepW, encodePairList, fstWord_pairWord, sndWord_pairWord,
                  unpairWord_pairWord]
              rw [hstep_cons] at hfold_ok hfold_emp ⊢
              cases hq1_ok : checkPolyW (unary n) q1 &&
                  f2PolyEqW q1 (mulLitF2PolyW (encodeLitW l) curQ) with
              | false =>
                  rw [hq1_ok] at hfold_ok
                  have hstay_gen : ∀ (xs : List BWord) (pl pr : BWord),
                      fstWord (xs.foldl (fun st item => nsChainStepW item st (unary n))
                        (pairWord [false] (pairWord pl pr))) = [false] := by
                    intro xs
                    induction xs with
                    | nil => intro _ _; simp [fstWord_pairWord]
                    | cons x rs _ =>
                        intro pl pr
                        simp only [List.foldl_cons, nsChainStepW, fstWord_pairWord]
                        have hf : ([false] == [true]) = false := rfl
                        rw [hf, Bool.false_and]
                        exact nsChainStepW_stay_false (unary n) rs
                  rw [hstay_gen] at hfold_ok
                  simp at hfold_ok
              | true =>
                  rw [hq1_ok] at hfold_ok hfold_emp
                  obtain ⟨hq1_chk, hq1_eq⟩ := Bool.and_eq_true_iff.mp hq1_ok
                  obtain ⟨hout_chk, hout_dec⟩ := ih q1 hq1_chk qrest hfold_ok hfold_emp
                  refine ⟨hout_chk, ?_⟩
                  have hml_chk := checkPolyW_mulLitF2PolyW l hp
                  have hq1_dec : decodeF2Poly n q1 =
                      mlRep (litPoly (ZMod 2) l * decodeF2Poly n curQ) :=
                    ((f2PolyEqW_iff hq1_chk hml_chk).mp hq1_eq).trans
                      (decodeF2Poly_mulLitF2PolyW l hp)
                  rw [hout_dec, hq1_dec]
                  conv_lhs => rw [mlRep_mul, mlRep_idem, ← mlRep_mul]
                  dsimp only [clausePoly]
                  rw [List.map_cons, List.prod_cons]
                  exact congrArg mlRep (by ring)
    have hev_eq : sndWord (evalNSEntryW (unary n) (unary cnf.length)
        (encodePairList (cnf.map encodeClauseW).reverse) entryW) =
        fstWord (sndWord ((cnf[j].map encodeLitW).foldl
          (fun st item => nsChainStepW item st (unary n))
          (pairWord [true] (pairWord (fstWord (sndWord entryW)) (encodePairList qs))))) := by
      dsimp only [evalNSEntryW]
      simp only [h1, h2_raw, ↓reduceIte]
      rw [show (fstWord (pairListStateFoldl nsChainStepW
            (getRevWord (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse) (fstWord entryW))
            (pairWord [true] (pairWord (fstWord (sndWord entryW)) (sndWord (sndWord entryW))))
            (unary n)) == [true] &&
          (sndWord (sndWord (pairListStateFoldl nsChainStepW
            (getRevWord (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse) (fstWord entryW))
            (pairWord [true] (pairWord (fstWord (sndWord entryW)) (sndWord (sndWord entryW))))
            (unary n)))).isEmpty) = true from h3_raw]
      simp only [↓reduceIte, sndWord_pairWord, hget_cl, hqs_eq, pairListStateFoldl_encode]
    rw [hget_cl, hqs_eq, pairListStateFoldl_encode] at h3
    obtain ⟨hout_chk, hout_dec⟩ := hchain cnf[j] (fstWord (sndWord entryW)) hq0_chk qs h3.1 h3.2
    refine ⟨hev_eq.symm ▸ hout_chk, ⟨j, hj_lt⟩, decodeF2Poly n (fstWord (sndWord entryW)),
      ?_, polyDeg_decodeF2Poly_le n _, hev_eq.symm ▸ hout_dec⟩
    exact le_trans (polySize_decodeF2Poly_le n _)
      (le_trans (fstWord_length_le _) (sndWord_length_le entryW))
  · simp [fstWord_pairWord] at hraw
  · simp [fstWord_pairWord] at hraw
  · simp [fstWord_pairWord] at hraw

private theorem checkNSEntriesW_sound_entries {n : Nat} (cnf : CNF n) {entriesW : BWord}
    (h : checkNSEntriesW (unary n) (encodeCNFW cnf) entriesW = true) :
    ∃ items : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
      items.length ≤ entriesW.length ∧
      (∀ jp ∈ items, polySize jp.2 ≤ entriesW.length ∧ polyDeg jp.2 ≤ n) ∧
      (items.map fun jp => mlRep (clausePoly (ZMod 2) cnf[jp.1.val] * jp.2)).sum = 1 := by
  dsimp only [checkNSEntriesW] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hpl, hok_out⟩, hone_eq⟩
  obtain ⟨entries, hent_dec⟩ := Option.isSome_iff_exists.mp hpl
  have hent_eq := decodePairList_sound hent_dec
  let S := entriesW.length
  let ctx := pairWord (unary n)
    (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))
  have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
    simp [encodeCNFW, pairListLenW_encode]
  have hctx_rev : pairListReverseW (encodeCNFW cnf) =
      encodePairList (cnf.map encodeClauseW).reverse := by
    simp [encodeCNFW, pairListReverseW_encode]
  have hstay : ∀ (rest : List BWord) (w : BWord),
      fstWord (rest.foldl (fun st item => nsEntriesFoldStep item st ctx)
        (pairWord [false] w)) = [false] := by
    intro rest
    induction rest with
    | nil => intro _; simp [fstWord_pairWord]
    | cons r rs ihr =>
        intro w
        simp only [List.foldl_cons, nsEntriesFoldStep, fstWord_pairWord]
        have hf : ([false] == [true]) = false := rfl
        rw [hf, Bool.false_and]
        exact ihr _
  have hloop : ∀ (rem : List BWord) (_hremS : ∀ w ∈ rem, w.length ≤ S)
      (accW : BWord) (_hpAcc : checkPolyW (unary n) accW = true),
      fstWord (rem.foldl (fun st item => nsEntriesFoldStep item st ctx)
        (pairWord [true] accW)) = [true] →
      let finalW := sndWord (rem.foldl (fun st item => nsEntriesFoldStep item st ctx)
        (pairWord [true] accW))
      checkPolyW (unary n) finalW = true ∧
      ∃ items : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        items.length = rem.length ∧
        (∀ jp ∈ items, polySize jp.2 ≤ S ∧ polyDeg jp.2 ≤ n) ∧
        decodeF2Poly n finalW =
          decodeF2Poly n accW +
            (items.map fun jp => mlRep (clausePoly (ZMod 2) cnf[jp.1.val] * jp.2)).sum := by
    intro rem
    induction rem with
    | nil =>
        intro _ accW hpAcc _
        simp only [List.foldl_nil, sndWord_pairWord]
        exact ⟨hpAcc, [], rfl, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
    | cons ent rest ih =>
        intro hremS accW hpAcc hfold_ok
        simp only [List.foldl_cons] at hfold_ok ⊢
        have hstep_def : nsEntriesFoldStep ent (pairWord [true] accW) ctx =
            let res := evalNSEntryW (unary n) (unary cnf.length)
              (encodePairList (cnf.map encodeClauseW).reverse) ent
            let ok := fstWord res == [true]
            pairWord [ok] (if ok then pairListConcatW accW (sndWord res) else []) := by
          dsimp only [nsEntriesFoldStep, ctx]
          simp [fstWord_pairWord, sndWord_pairWord, hctx_len, hctx_rev]
        rw [hstep_def] at hfold_ok ⊢
        set res := evalNSEntryW (unary n) (unary cnf.length)
          (encodePairList (cnf.map encodeClauseW).reverse) ent
        cases hres_ok : (fstWord res == [true]) with
        | false =>
            simp only [hres_ok, Bool.false_eq_true, ↓reduceIte] at hfold_ok
            rw [hstay] at hfold_ok
            simp at hfold_ok
        | true =>
            simp only [hres_ok, ↓reduceIte] at hfold_ok ⊢
            have hfst_res : fstWord res = [true] := beq_iff_eq.mp hres_ok
            obtain ⟨hqw_chk, j, P₀, hP₀_sz, hP₀_deg, hqw_dec⟩ := evalNSEntryW_sound cnf hfst_res
            have hent_le : ent.length ≤ S := hremS ent List.mem_cons_self
            have hcat := algVerif_checkPolyW_concat hpAcc hqw_chk
            obtain ⟨hfin_chk, items', hlen', hbd', hfin_dec⟩ :=
              ih (fun w hw => hremS w (List.mem_cons_of_mem _ hw))
                (pairListConcatW accW (sndWord res)) hcat.1 hfold_ok
            refine ⟨hfin_chk, (j, P₀) :: items', by simp [hlen'], ?_, ?_⟩
            · intro jp hjp
              rcases List.mem_cons.mp hjp with rfl | hmem
              · exact ⟨le_trans hP₀_sz hent_le, hP₀_deg⟩
              · exact hbd' jp hmem
            · rw [hfin_dec, hcat.2, hqw_dec, List.map_cons, List.sum_cons, add_assoc]
  rw [hent_eq, pairListStateFoldl_encode] at hok_out hone_eq
  obtain ⟨hfin_chk, items, hitems_len, hitems_bd, hfin_dec⟩ :=
    hloop entries (fun w hw => by
        have hl := algVerif_mem_encodePairList_len_le hw
        rwa [← hent_eq] at hl)
      [] (algVerif_checkPolyW_nil n).1 hok_out
  have hp_one := algVerif_checkPolyW_one n
  have hdec_one : decodeF2Poly n
      (sndWord (entries.foldl (fun st item => nsEntriesFoldStep item st ctx)
        (pairWord [true] []))) = 1 :=
    ((f2PolyEqW_iff hfin_chk hp_one.1).mp hone_eq).trans hp_one.2
  rw [hdec_one, decodeF2Poly_nil, zero_add] at hfin_dec
  have hent_len_le : entries.length ≤ entriesW.length := by
    have hl := length_le_encodePairList entries
    rwa [← hent_eq] at hl
  exact ⟨items, hitems_len ▸ hent_len_le, hitems_bd, hfin_dec.symm⟩

private theorem checkNSEntriesW_unsat {n : Nat} (cnf : CNF n) {entriesW : BWord}
    (h : checkNSEntriesW (unary n) (encodeCNFW cnf) entriesW = true) :
    cnf.Unsatisfiable := by
  obtain ⟨items, _, _, hsum⟩ := checkNSEntriesW_sound_entries cnf h
  intro α
  apply Bool.eq_false_iff.mpr
  intro hα
  have heval_zero : ∀ jp ∈ items,
      MvPolynomial.eval (boolAssign (ZMod 2) α)
        (mlRep (clausePoly (ZMod 2) cnf[jp.1.val] * jp.2)) = 0 := by
    intro jp _
    rw [eval_mlRep, map_mul]
    have hcl_sat : cnf[jp.1.val].eval α = true :=
      (List.all_eq_true.mp hα) _ (List.getElem_mem jp.1.isLt)
    have hcl_zero : MvPolynomial.eval (boolAssign (ZMod 2) α)
        (clausePoly (ZMod 2) cnf[jp.1.val]) = 0 := by
      rw [eval_clausePoly, hcl_sat]
      simp
    rw [hcl_zero, zero_mul]
  have hsum_eval : MvPolynomial.eval (boolAssign (ZMod 2) α)
      ((items.map fun jp => mlRep (clausePoly (ZMod 2) cnf[jp.1.val] * jp.2)).sum) = 0 := by
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨jp, hjp, rfl⟩ := List.mem_map.mp hx
      exact heval_zero jp hjp
  rw [hsum, map_one] at hsum_eval
  exact one_ne_zero hsum_eval

private noncomputable def algVerif_buildNSChain {n : Nat} :
    Clause n → MvPolynomial (Fin n) (ZMod 2) → List BWord
  | [], _ => []
  | l :: ls, curP =>
      let nextP := mlRep (litPoly (ZMod 2) l * curP)
      encodeF2Poly nextP :: algVerif_buildNSChain ls nextP

private theorem algVerif_buildNSChain_spec {n Wc : Nat} (ls : Clause n)
    (hls : ls.length ≤ Wc) (curP : MvPolynomial (Fin n) (ZMod 2))
    (hcur : mlRep curP = curP) :
    let qs := algVerif_buildNSChain ls curP
    qs.length = ls.length ∧
    (∀ w ∈ qs, w.length ≤ 16 * (2 ^ Wc * polySize curP + 1) * (n + 1) ^ 2) ∧
    (ls.map encodeLitW).foldl (fun st item => nsChainStepW item st (unary n))
      (pairWord [true] (pairWord (encodeF2Poly curP) (encodePairList qs))) =
      pairWord [true]
        (pairWord (encodeF2Poly (clausePoly (ZMod 2) ls * curP)) []) := by
  induction ls generalizing Wc curP with
  | nil =>
      refine ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      simp [algVerif_buildNSChain, encodePairList, clausePoly]
  | cons l rest ih =>
      cases Wc with
      | zero => simp at hls
      | succ Wc' =>
          have hrest_le : rest.length ≤ Wc' := by simp at hls; omega
          set nextP := mlRep (litPoly (ZMod 2) l * curP)
          have hnext_ml : mlRep nextP = nextP := mlRep_idem _
          have hnext_sz : polySize nextP ≤ 2 * polySize curP := by
            calc
              polySize nextP ≤ polySize (litPoly (ZMod 2) l * curP) := polySize_mlRep_le _
              _ ≤ polySize (litPoly (ZMod 2) l) * polySize curP := polySize_mul_le _ _
              _ ≤ 2 * polySize curP := Nat.mul_le_mul_right _ (polySize_litPoly_le (ZMod 2) l)
          obtain ⟨hlen, hw_bd, hfold_rest⟩ := ih hrest_le nextP hnext_ml
          refine ⟨by simp [algVerif_buildNSChain]; exact hlen, ?_, ?_⟩
          · intro w hw
            simp only [algVerif_buildNSChain, List.mem_cons] at hw
            rcases hw with rfl | hw_in
            · refine le_trans (encodeF2Poly_length_le nextP) ?_
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_left
              have hpow : 2 ≤ 2 ^ (Wc' + 1) := by
                rw [Nat.pow_succ]
                have h1 : 1 ≤ 2 ^ Wc' := Nat.one_le_pow Wc' 2 (by decide)
                omega
              have hm : 2 * polySize curP ≤ 2 ^ (Wc' + 1) * polySize curP :=
                Nat.mul_le_mul_right _ hpow
              omega
            · refine le_trans (hw_bd w hw_in) ?_
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_left
              have hm : 2 ^ Wc' * (2 * polySize curP) = 2 ^ (Wc' + 1) * polySize curP := by ring
              have hle2 : 2 ^ Wc' * polySize nextP ≤ 2 ^ Wc' * (2 * polySize curP) :=
                Nat.mul_le_mul_left _ hnext_sz
              omega
          · simp only [algVerif_buildNSChain, List.map_cons, List.foldl_cons, encodePairList]
            have hstep1 : nsChainStepW (encodeLitW l)
                (pairWord [true]
                  (pairWord (encodeF2Poly curP)
                    (pairWord (encodeF2Poly nextP)
                      (encodePairList (algVerif_buildNSChain rest nextP)))))
                (unary n) =
                pairWord [true]
                  (pairWord (encodeF2Poly nextP)
                    (encodePairList (algVerif_buildNSChain rest nextP))) := by
              dsimp only [nsChainStepW]
              simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
                unpairWord_pairWord, Option.isSome_some, Bool.and_self, ↓reduceIte,
                checkPolyW_encodeF2Poly, Bool.true_and]
              have heq_w : f2PolyEqW (encodeF2Poly nextP)
                  (mulLitF2PolyW (encodeLitW l) (encodeF2Poly curP)) = true := by
                have hp_cur := checkPolyW_encodeF2Poly curP
                have hp_mul := checkPolyW_mulLitF2PolyW l hp_cur
                refine (f2PolyEqW_iff (checkPolyW_encodeF2Poly nextP) hp_mul).mpr ?_
                rw [decodeF2Poly_encodeF2Poly, hnext_ml,
                  decodeF2Poly_mulLitF2PolyW l hp_cur, decodeF2Poly_encodeF2Poly, hcur]
              rw [heq_w]
            rw [hstep1, hfold_rest]
            have henc_eq : encodeF2Poly (clausePoly (ZMod 2) rest * nextP) =
                encodeF2Poly (clausePoly (ZMod 2) (l :: rest) * curP) := by
              dsimp only [encodeF2Poly, nextP, clausePoly]
              rw [List.map_cons, List.prod_cons]
              have hml : mlRep ((rest.map (litPoly (ZMod 2))).prod *
                  mlRep (litPoly (ZMod 2) l * curP)) =
                  mlRep ((litPoly (ZMod 2) l * (rest.map (litPoly (ZMod 2))).prod) * curP) := by
                conv_lhs => rw [mlRep_mul, mlRep_idem, ← mlRep_mul]
                exact congrArg mlRep (by ring)
              rw [hml]
            rw [henc_eq]

private theorem checkNSEntriesW_complete {n Wc : Nat} (cnf : CNF n)
    (hWc : ∀ c ∈ cnf, c.length ≤ Wc)
    (π : AlgNSRefutation (ZMod 2) (cnf.map (clausePoly (ZMod 2)))) :
    ∃ entriesW : BWord,
      entriesW.length ≤
        1024 * (Wc + 1) * 2 ^ Wc * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      checkNSEntriesW (unary n) (encodeCNFW cnf) entriesW = true := by
  classical
  have hax_len : π.axPolys.length = cnf.length := by simpa using π.axLen
  let mkEntry : Fin cnf.length → Option BWord := fun k =>
    let P_raw := π.axPolys[k.val]'(by omega)
    if mlRep (clausePoly (ZMod 2) cnf[k.val] * P_raw) = 0 then none
    else
      let P₀ := mlRep P_raw
      let qs := algVerif_buildNSChain cnf[k.val] P₀
      some (pairWord (unary k.val) (pairWord (encodeF2Poly P₀) (encodePairList qs)))
  let entries : List BWord := (List.finRange cnf.length).filterMap mkEntry
  let ctx := pairWord (unary n)
    (pairWord (pairListLenW (encodeCNFW cnf)) (pairListReverseW (encodeCNFW cnf)))
  have hctx_len : pairListLenW (encodeCNFW cnf) = unary cnf.length := by
    simp [encodeCNFW, pairListLenW_encode]
  have hctx_rev : pairListReverseW (encodeCNFW cnf) =
      encodePairList (cnf.map encodeClauseW).reverse := by
    simp [encodeCNFW, pairListReverseW_encode]
  have hmk_spec : ∀ k : Fin cnf.length,
      match mkEntry k with
      | none =>
          mlRep (clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega))) = 0
      | some entW =>
          1 ≤ polySize (π.axPolys[k.val]'(by omega)) *
            polySize (clausePoly (ZMod 2) cnf[k.val]) ∧
          polySize (π.axPolys[k.val]'(by omega)) ≤
            polySize (π.axPolys[k.val]'(by omega)) *
              polySize (clausePoly (ZMod 2) cnf[k.val]) ∧
          entW.length ≤ 4 * (encodeCNFW cnf).length + 32 +
            96 * (Wc + 1) * 2 ^ Wc *
              (polySize (π.axPolys[k.val]'(by omega)) *
                polySize (clausePoly (ZMod 2) cnf[k.val]) + 1) * (n + 1) ^ 2 ∧
          evalNSEntryW (unary n) (unary cnf.length)
            (encodePairList (cnf.map encodeClauseW).reverse) entW =
            pairWord [true]
              (encodeF2Poly (clausePoly (ZMod 2) cnf[k.val] *
                mlRep (π.axPolys[k.val]'(by omega)))) := by
    intro k
    dsimp only [mkEntry]
    generalize hP_raw : (π.axPolys[k.val]'(by omega)) = P_raw
    split_ifs with hP0
    · exact hP0
    · dsimp only
      have hraw_nz : P_raw ≠ 0 := fun hz => hP0 (by rw [hz, mul_zero, mlRep_zero])
      have hcl_nz : clausePoly (ZMod 2) cnf[k.val] ≠ 0 :=
        fun hz => hP0 (by rw [hz, zero_mul, mlRep_zero])
      have hraw_pos : 1 ≤ polySize P_raw :=
        (MvPolynomial.support_nonempty.mpr hraw_nz).card_pos
      have hcl_pos : 1 ≤ polySize (clausePoly (ZMod 2) cnf[k.val]) :=
        (MvPolynomial.support_nonempty.mpr hcl_nz).card_pos
      have hprod_pos : 1 ≤ polySize P_raw * polySize (clausePoly (ZMod 2) cnf[k.val]) :=
        Nat.mul_pos hraw_pos hcl_pos
      have hprod_ge : polySize P_raw ≤
          polySize P_raw * polySize (clausePoly (ZMod 2) cnf[k.val]) :=
        (Nat.mul_one (polySize P_raw)).symm.trans_le (Nat.mul_le_mul_left _ hcl_pos)
      have hck_le : cnf[k.val].length ≤ Wc := hWc _ (List.getElem_mem k.isLt)
      obtain ⟨hqs_len, hqs_bd, hqs_fold⟩ :=
        algVerif_buildNSChain_spec cnf[k.val] hck_le (mlRep P_raw) (mlRep_idem P_raw)
      set qs := algVerif_buildNSChain cnf[k.val] (mlRep P_raw)
      refine ⟨hprod_pos, hprod_ge, ?_, ?_⟩
      · have hk_enc : k.val < (encodeCNFW cnf).length := by
          have hcl := length_le_encodePairList (cnf.map encodeClauseW)
          simp only [encodeCNFW, List.length_map] at hcl ⊢; omega
        let wSz := polySize P_raw * polySize (clausePoly (ZMod 2) cnf[k.val])
        let U := 2 ^ Wc * (wSz + 1) * (n + 1) ^ 2
        have h1_pow : 1 ≤ 2 ^ Wc := Nat.one_le_pow Wc 2 (by decide)
        have h1_U : 1 ≤ U := Nat.mul_pos (Nat.mul_pos h1_pow (by omega))
          (Nat.one_le_pow 2 (n + 1) (by omega))
        have hsz_le_w : polySize (mlRep P_raw) ≤ wSz :=
          le_trans (polySize_mlRep_le P_raw) hprod_ge
        have hq0_len : (encodeF2Poly (mlRep P_raw)).length ≤ 16 * U := by
          refine le_trans (encodeF2Poly_length_le _) ?_
          have h1 : polySize (mlRep P_raw) + 1 ≤ 2 ^ Wc * (wSz + 1) := by
            calc polySize (mlRep P_raw) + 1 ≤ 1 * (wSz + 1) := by omega
              _ ≤ 2 ^ Wc * (wSz + 1) := Nat.mul_le_mul_right _ h1_pow
          dsimp only [U]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)).trans_eq (by ring)
        have h4qs : 4 * (qs.map List.length).sum ≤ 64 * (Wc * U) := by
          have hall : ∀ s ∈ qs.map List.length, s ≤ 16 * U := by
            intro s hs
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
            refine le_trans (hqs_bd w hw) ?_
            have h1 : 2 ^ Wc * polySize (mlRep P_raw) + 1 ≤ 2 ^ Wc * (wSz + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              have := Nat.mul_le_mul_left (2 ^ Wc) hsz_le_w
              omega
            dsimp only [U]
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)).trans_eq (by ring)
          have hsum_le : (qs.map List.length).sum ≤ qs.length * (16 * U) := by
            simpa [List.length_map] using List.sum_le_length_nsmul _ _ hall
          have hqs_u := le_trans hsum_le (Nat.mul_le_mul_right _ (hqs_len ▸ hck_le))
          exact (Nat.mul_le_mul_left 4 hqs_u).trans_eq (by ring)
        have hqs_enc := encodePairList_length_le qs
        have hqs_cnt : qs.length ≤ Wc := hqs_len ▸ hck_le
        have hwc_U : Wc ≤ Wc * U := (Nat.mul_one Wc).symm.trans_le (Nat.mul_le_mul_left Wc h1_U)
        have hrhs_U : 96 * (Wc + 1) * 2 ^ Wc * (wSz + 1) * (n + 1) ^ 2 =
            96 * U + 96 * (Wc * U) := by dsimp only [U]; ring
        dsimp only [wSz] at hq0_len h4qs hwc_U hrhs_U ⊢
        simp only [pairWord_length, unary_length]
        omega
      · dsimp only [evalNSEntryW]
        have hku : isUnaryWordBool (unary k.val) = true := (isUnaryWordBool_iff _).mpr ⟨k.val, rfl⟩
        have hcu : isUnaryWordBool (unary cnf.length) = true :=
          (isUnaryWordBool_iff _).mpr ⟨cnf.length, rfl⟩
        have hget_cl : getRevWord (unary cnf.length)
            (encodePairList (cnf.map encodeClauseW).reverse) (unary k.val) =
            encodeClauseW cnf[k.val] := by
          have h1 := getRevWord_eq (xs := cnf.map encodeClauseW) (idx := k.val)
            (by simp [k.isLt])
          simp only [List.length_map, List.getElem_map] at h1
          exact h1
        have hfold_eq : pairListStateFoldl nsChainStepW (encodeClauseW cnf[k.val])
            (pairWord [true] (pairWord (encodeF2Poly (mlRep P_raw)) (encodePairList qs)))
            (unary n) =
            pairWord [true]
              (pairWord (encodeF2Poly (clausePoly (ZMod 2) cnf[k.val] * mlRep P_raw)) []) := by
          dsimp only [encodeClauseW]
          rw [pairListStateFoldl_encode, hqs_fold]
        simp only [unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, fstWord_pairWord,
          Bool.and_self, ↓reduceIte, hku, hcu, unary_length, Nat.add_lt_add_iff_right,
          decide_eq_true k.isLt, checkPolyW_encodeF2Poly, decodePairList_encode, decide_true,
          hget_cl, hfold_eq, beq_self_eq_true, List.isEmpty_nil]
  have hfold_ks : ∀ (ks : List (Fin cnf.length)) (accW : BWord)
      (_hpAcc : checkPolyW (unary n) accW = true),
      let em := ks.filterMap mkEntry
      ∃ outW : BWord,
        checkPolyW (unary n) outW = true ∧
        em.foldl (fun st item => nsEntriesFoldStep item st ctx) (pairWord [true] accW) =
          pairWord [true] outW ∧
        decodeF2Poly n outW =
          decodeF2Poly n accW +
            (ks.map fun k =>
              mlRep (clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega)))).sum ∧
        em.length ≤ (ks.map fun k =>
          polySize (π.axPolys[k.val]'(by omega)) *
            polySize (clausePoly (ZMod 2) cnf[k.val])).sum ∧
        (em.map List.length).sum ≤
          em.length * (4 * (encodeCNFW cnf).length + 32 +
            96 * (Wc + 1) * 2 ^ Wc * (n + 1) ^ 2) +
          96 * (Wc + 1) * 2 ^ Wc *
            (ks.map fun k =>
              polySize (π.axPolys[k.val]'(by omega)) *
                polySize (clausePoly (ZMod 2) cnf[k.val])).sum * (n + 1) ^ 2 := by
    intro ks
    induction ks with
    | nil =>
        intro accW hpAcc
        exact ⟨accW, hpAcc, rfl, by simp, by simp, by simp⟩
    | cons k rest ih =>
        intro accW hpAcc
        have hsp := hmk_spec k
        rcases hmk : mkEntry k with _ | entW
        · rw [hmk] at hsp
          obtain ⟨outW, hpOut, hfold_r, hdec_r, hlen_r, hsum_r⟩ := ih accW hpAcc
          simp only [List.filterMap_cons_none hmk, List.map_cons, List.sum_cons]
          refine ⟨outW, hpOut, hfold_r, ?_, by omega, ?_⟩
          · rw [hdec_r, hsp, zero_add]
          · refine le_trans hsum_r ?_
            apply Nat.add_le_add_left; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
        · rw [hmk] at hsp
          rcases hsp with ⟨hpos_k, _, hent_len, heval_ent⟩
          simp only [List.filterMap_cons_some hmk, List.foldl_cons]
          have hstep_ent : nsEntriesFoldStep entW (pairWord [true] accW) ctx =
              pairWord [true]
                (pairListConcatW accW
                  (encodeF2Poly (clausePoly (ZMod 2) cnf[k.val] *
                    mlRep (π.axPolys[k.val]'(by omega))))) := by
            dsimp only [nsEntriesFoldStep, ctx]
            simp [fstWord_pairWord, sndWord_pairWord, hctx_len, hctx_rev, heval_ent]
          let pTerm := clausePoly (ZMod 2) cnf[k.val] * mlRep (π.axPolys[k.val]'(by omega))
          have hcat := algVerif_checkPolyW_concat hpAcc (checkPolyW_encodeF2Poly pTerm)
          obtain ⟨outW, hpOut, hfold_r, hdec_r, hlen_r, hsum_r⟩ :=
            ih (pairListConcatW accW
              (encodeF2Poly (clausePoly (ZMod 2) cnf[k.val] *
                mlRep (π.axPolys[k.val]'(by omega))))) hcat.1
          rw [hstep_ent]
          refine ⟨outW, hpOut, hfold_r, ?_, ?_, ?_⟩
          · rw [hdec_r, hcat.2, decodeF2Poly_encodeF2Poly, List.map_cons, List.sum_cons]
            have hml_eq : mlRep (clausePoly (ZMod 2) cnf[k.val] *
                mlRep (π.axPolys[k.val]'(by omega))) =
                mlRep (clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega))) := by
              conv_lhs => rw [mlRep_mul, mlRep_idem, ← mlRep_mul]
            rw [hml_eq, add_assoc]
          · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons, List.length_cons]
            exact (Nat.add_le_add hent_len hsum_r).trans_eq (by ring)
  obtain ⟨outW, hpOut, hfold_all, hdec_all, hlen_all, hsum_all⟩ :=
    hfold_ks (List.finRange cnf.length) [] (algVerif_checkPolyW_nil n).1
  let wSum := ((List.finRange cnf.length).map fun k =>
    polySize (π.axPolys[k.val]'(by omega)) *
      polySize (clausePoly (ZMod 2) cnf[k.val])).sum
  have hwSum_le_sz : wSum ≤ π.size := by
    dsimp only [AlgNSRefutation.size, wSum]
    let axL := cnf.map (clausePoly (ZMod 2))
    have heq : ((List.finRange cnf.length).map fun k =>
        polySize (π.axPolys[k.val]'(by omega)) *
          polySize (clausePoly (ZMod 2) cnf[k.val])).sum =
        ∑ j : Fin axL.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
            polySize axL[j.val] := by
      rw [Fin.sum_univ_def]
      apply congrArg List.sum; apply List.ext_getElem <;> simp [axL]
    change _ ≤ (∑ j : Fin axL.length,
      polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axL[j.val]) + _ + 1
    rw [← heq]; omega
  have hml_sum_one : ((List.finRange cnf.length).map fun k =>
      mlRep (clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega)))).sum = 1 := by
    have hid := congrArg mlRep π.sum_eq_one
    rw [mlRep_add, mlRep_one] at hid
    have hbool0 : mlRep (∑ v : Fin n,
        π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
      rw [Fin.sum_univ_def]
      have hgen0 : ∀ xs : List (Fin n),
          mlRep ((xs.map fun v =>
            π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).sum) = 0 := by
        intro xs; induction xs with
        | nil => simp
        | cons v vs ihv =>
            rw [List.map_cons, List.sum_cons, mlRep_add, ihv, add_zero,
              mlRep_mul, mlRep_boolAx, mul_zero, mlRep_zero]
      exact hgen0 _
    rw [hbool0, add_zero] at hid
    let axList := cnf.map (clausePoly (ZMod 2))
    have hfin_eq : (∑ j : Fin axList.length,
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axList[j.val]) =
        ((List.finRange cnf.length).map fun k =>
          clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega))).sum := by
      rw [Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem
      · simp [axList]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, axList]
        exact mul_comm _ _
    change mlRep (∑ j : Fin axList.length,
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axList[j.val]) = 1 at hid
    rw [hfin_eq] at hid
    have hml_list : ∀ xs : List (Fin cnf.length),
        mlRep ((xs.map fun k =>
          clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega))).sum) =
        ((xs.map fun k =>
          mlRep (clausePoly (ZMod 2) cnf[k.val] * (π.axPolys[k.val]'(by omega)))).sum) := by
      intro xs; induction xs with
      | nil => simp
      | cons x rs ihr =>
          rw [List.map_cons, List.sum_cons, mlRep_add, ihr, List.map_cons, List.sum_cons]
    rwa [hml_list] at hid
  refine ⟨encodePairList entries, ?_, ?_⟩
  · let Z := π.size + (encodeCNFW cnf).length + n + 2
    have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
    change entries.length ≤ wSum at hlen_all
    change (entries.map List.length).sum ≤ _ * _ + 96 * (Wc + 1) * 2 ^ Wc * wSum * (n + 1) ^ 2
      at hsum_all
    have hem_Z : entries.length ≤ Z := by dsimp only [Z]; omega
    have hn1_sq : (n + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by dsimp only [Z]; omega) 2
    have hZ_sq : Z ≤ Z ^ 2 := (Nat.pow_one Z).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide))
    have h1_W : 1 ≤ (Wc + 1) * 2 ^ Wc :=
      Nat.mul_pos (by omega) (Nat.one_le_pow Wc 2 (by decide))
    let WZ3 := (Wc + 1) * 2 ^ Wc * Z ^ 3
    have hfac1 : 4 * (encodeCNFW cnf).length + 32 +
        96 * (Wc + 1) * 2 ^ Wc * (n + 1) ^ 2 ≤ 116 * (Wc + 1) * 2 ^ Wc * Z ^ 2 := by
      have hlin : 4 * (encodeCNFW cnf).length + 32 ≤ 20 * Z := by dsimp only [Z]; omega
      have hlin2 : 20 * Z ≤ 20 * (Wc + 1) * 2 ^ Wc * Z ^ 2 := by
        calc 20 * Z ≤ 20 * Z ^ 2 := Nat.mul_le_mul_left 20 hZ_sq
          _ = 20 * 1 * Z ^ 2 := by ring
          _ ≤ 20 * ((Wc + 1) * 2 ^ Wc) * Z ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h1_W)
          _ = 20 * (Wc + 1) * 2 ^ Wc * Z ^ 2 := by ring
      have h96 : 96 * (Wc + 1) * 2 ^ Wc * (n + 1) ^ 2 ≤ 96 * (Wc + 1) * 2 ^ Wc * Z ^ 2 :=
        Nat.mul_le_mul_left _ hn1_sq
      exact (Nat.add_le_add (le_trans hlin hlin2) h96).trans_eq (by ring)
    have hp1 : entries.length * (4 * (encodeCNFW cnf).length + 32 +
        96 * (Wc + 1) * 2 ^ Wc * (n + 1) ^ 2) ≤ 116 * WZ3 :=
      (Nat.mul_le_mul hem_Z hfac1).trans_eq (by dsimp only [WZ3]; ring)
    have hwZ : wSum ≤ Z := by dsimp only [Z]; omega
    have hp2 : 96 * (Wc + 1) * 2 ^ Wc * wSum * (n + 1) ^ 2 ≤ 96 * WZ3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hwZ) hn1_sq).trans_eq (by dsimp only [WZ3]; ring)
    change (entries.map List.length).sum ≤ _ at hsum_all
    have hsum_Z : (entries.map List.length).sum ≤ 212 * WZ3 := by
      have h12 := le_trans hsum_all (Nat.add_le_add hp1 hp2); omega
    have henc_bd := encodePairList_length_le entries
    have hem_WZ3 : entries.length ≤ WZ3 := by
      have hZ_cu : Z ≤ Z ^ 3 := (Nat.pow_one Z).symm.trans_le
        (Nat.pow_le_pow_right (by omega) (by decide))
      calc entries.length ≤ Z := hem_Z
        _ ≤ 1 * Z ^ 3 := by simpa using hZ_cu
        _ ≤ ((Wc + 1) * 2 ^ Wc) * Z ^ 3 := Nat.mul_le_mul_right _ h1_W
    have hrhs_eq : 1024 * (Wc + 1) * 2 ^ Wc * Z ^ 3 = 1024 * WZ3 := by dsimp only [WZ3]; ring
    have hZ_eq : (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 = Z ^ 3 := rfl
    rw [hZ_eq, hrhs_eq]
    omega
  · dsimp only [checkNSEntriesW]
    rw [decodePairList_encode, pairListStateFoldl_encode, hfold_all]
    simp only [Option.isSome_some, decide_true, fstWord_pairWord, sndWord_pairWord,
      beq_self_eq_true, Bool.and_self, Bool.true_and]
    have hp_one := algVerif_checkPolyW_one n
    refine (f2PolyEqW_iff hpOut hp_one.1).mpr ?_
    rw [hdec_all, decodeF2Poly_nil, zero_add, hml_sum_one, hp_one.2]

private theorem checkNSProofWord_sound {x pf : BWord}
    (h : checkNSProofWord x pf = true) : unSatWord x = true := by
  dsimp only [checkNSProofWord] at h
  split_ifs at h with hcan
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hnW, hcnfW] at h
    have hunsat := checkNSEntriesW_unsat cnf h.2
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

private theorem checkNSProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkNSProofWord x pf = true := by
  by_cases hcan : isAlgCanonCNFW x = true
  · obtain ⟨n, cnf, hx_eq, hnW, hcnfW⟩ := isAlgCanonCNFW_sound hcan
    rw [hx_eq, OptimalProofSystems.unSatWord_encodeFormula] at hx
    have hunsat : cnf.Unsatisfiable := fun α =>
      Bool.eq_false_iff.mpr fun hα => by
        have hs : FiniteSearch.sat cnf.toFormula = true :=
          (FiniteSearch.sat_iff_satisfiable _).mpr
            ⟨α, (PigeonholeTreeResolution.CNF.eval_toFormula cnf α).trans hα⟩
        rw [hs] at hx; simp at hx
    obtain ⟨π_ns⟩ := algNS_cnf_complete (R := ZMod 2) hunsat
    let Wc := (cnf.map List.length).sum
    have hWc : ∀ c ∈ cnf, c.length ≤ Wc := fun c hc =>
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    obtain ⟨entriesW, _, hent⟩ := checkNSEntriesW_complete cnf hWc π_ns
    refine ⟨pairWord [false] entriesW, ?_⟩
    dsimp only [checkNSProofWord]
    simp [hcan, fstWord_pairWord, sndWord_pairWord, hnW, hcnfW, hent]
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
      dsimp only [checkNSProofWord]
      simp only [hcan_f, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, Bool.true_and, isWellFormedFormulaW_eq, hdec, Option.isSome_some]
      rwa [hx_eq]

private theorem core_packCheckNSProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkNSProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkNSProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for Nullstellensatz (`NS`) over `𝔽₂`. -/
noncomputable def nsF2System : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckNSProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; rw [hev] at hacc
      exact checkNSProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkNSProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev; rw [unpackPairProof_pairProof] at hev; dsimp only at hev
      rwa [hpf] at hev }

private theorem nsF2System_accepts_iff (x pf : BWord) :
    nsF2System.accepts x pf = true ↔ checkNSProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [nsF2System]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckNSProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Clocked `BinaryMachine` `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for
Nullstellensatz (`NS`) over `𝔽₂`. -/
noncomputable def nsF2Verifier : CookReckhowVerifier :=
  systemToVerifier nsF2System

/-- On any well-formed formula `encodeFormula φ`, `nsF2Verifier.accepts` agrees identically
with `checkNSProofWord`. -/
theorem nsF2Verifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    nsF2Verifier.accepts (encodeFormula φ) pf = true ↔
      checkNSProofWord (encodeFormula φ) pf = true := by
  rw [nsF2Verifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact nsF2System_accepts_iff (encodeFormula φ) pf

/-- Bounded-width canonical CNF completeness of `nsF2Verifier`: when every clause of `cnf` has
width at most `Wc`, any `π : AlgNSRefutation (ZMod 2) (cnf.map (clausePoly (ZMod 2)))` encodes into
an accepted proof word `pf` of length
`≤ 2048 * (Wc + 1) * 2 ^ Wc * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3`. -/
theorem nsF2Verifier_complete_cnf {n Wc : Nat} (cnf : CNF n)
    (hWc : ∀ c ∈ cnf, c.length ≤ Wc)
    (π : AlgNSRefutation (ZMod 2) (cnf.map (clausePoly (ZMod 2)))) :
    ∃ pf : BWord,
      pf.length ≤
        2048 * (Wc + 1) * 2 ^ Wc * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
      nsF2Verifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨entriesW, hlen, hchk⟩ := checkNSEntriesW_complete cnf hWc π
  refine ⟨pairWord [false] entriesW, ?_, ?_⟩
  · rw [pairWord_length, List.length_singleton]
    let B := (Wc + 1) * 2 ^ Wc * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3
    have h1 : 1 ≤ B :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow Wc 2 (by decide)))
        (Nat.one_le_pow 3 _ (by omega))
    have hlenB : entriesW.length ≤ 1024 * B :=
      hlen.trans_eq (by dsimp only [B]; ring)
    have h2048 : 2048 * (Wc + 1) * 2 ^ Wc * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 =
        2048 * B := by dsimp only [B]; ring
    rw [h2048]; omega
  · rw [nsF2Verifier_accepts_formula_iff]
    dsimp only [checkNSProofWord]
    simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
      fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
    exact hchk

/-- Bounded-width canonical CNF soundness of `nsF2Verifier`: when every clause of `cnf` has width
at most `Wc`, any proof word `pf` accepted on `encodeFormula cnf.toFormula` compiles via
`mlPoly_sub_decomp` to a genuine `AlgNSRefutation (ZMod 2) (cnf.map (clausePoly (ZMod 2)))` of size
`≤ 64 * 2 ^ Wc * (pf.length + (encodeCNFW cnf).length + n + 2) ^ 4`. -/
theorem nsF2Verifier_accepts_cnf_sound {n Wc : Nat} {cnf : CNF n}
    (hWc : ∀ c ∈ cnf, c.length ≤ Wc) {pf : BWord}
    (h : nsF2Verifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : AlgNSRefutation (ZMod 2) (cnf.map (clausePoly (ZMod 2))),
      π.size ≤ 64 * 2 ^ Wc * (pf.length + (encodeCNFW cnf).length + n + 2) ^ 4 := by
  classical
  rw [nsF2Verifier_accepts_formula_iff] at h
  dsimp only [checkNSProofWord] at h
  simp only [isAlgCanonCNFW_encodeCanonical, ↓reduceIte, parseCanonCNFW_encode,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
  obtain ⟨items, hitems_len, hitems_bd, hitems_sum⟩ := checkNSEntriesW_sound_entries cnf h.2
  let axOf (xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2))) (k : Fin cnf.length) :
      MvPolynomial (Fin n) (ZMod 2) :=
    ((xs.filter fun jp => jp.1 == k).map Prod.snd).sum
  let axPolys : List (MvPolynomial (Fin n) (ZMod 2)) := (List.finRange cnf.length).map (axOf items)
  let axList : List (MvPolynomial (Fin n) (ZMod 2)) := cnf.map (clausePoly (ZMod 2))
  have hax_len : axPolys.length = axList.length := by simp [axPolys, axList]
  let T : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ j : Fin axList.length, (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * axList[j.val]
  have hT_eq : T = (items.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum := by
    have hfin : T = ∑ k : Fin cnf.length, axOf items k * clausePoly (ZMod 2) cnf[k.val] := by
      dsimp only [T]; rw [Fin.sum_univ_def, Fin.sum_univ_def]
      apply congrArg List.sum; apply List.ext_getElem <;> simp [axPolys, axList]
    rw [hfin]
    have hgen : ∀ xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        (∑ k : Fin cnf.length, axOf xs k * clausePoly (ZMod 2) cnf[k.val]) =
        (xs.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum := by
      intro xs; induction xs with
      | nil => simp [axOf]
      | cons jp rest ih =>
          rw [List.map_cons, List.sum_cons, ← ih]
          have hstep : ∀ k : Fin cnf.length,
              axOf (jp :: rest) k * clausePoly (ZMod 2) cnf[k.val] =
                (if jp.1 = k then jp.2 * clausePoly (ZMod 2) cnf[k.val] else 0) +
                  axOf rest k * clausePoly (ZMod 2) cnf[k.val] := by
            intro k; dsimp only [axOf]; rw [List.filter_cons]
            by_cases hjk : jp.1 = k <;> simp [hjk, add_mul]
          simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hgen items
  have hml_T : mlPoly T = 1 := by
    rw [← mlRep_eq_mlPoly, hT_eq]
    have hgen : ∀ xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        mlRep ((xs.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum) =
        (xs.map fun jp => mlRep (clausePoly (ZMod 2) cnf[jp.1.val] * jp.2)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons jp rs ihr =>
          rw [List.map_cons, List.sum_cons, mlRep_add, ihr, List.map_cons, List.sum_cons, mul_comm]
    rw [hgen items, hitems_sum]
  obtain ⟨q, hq_decomp, hq_bd⟩ := mlPoly_sub_decomp T
  rw [hml_T, zmod2_mvPoly_sub_eq_add] at hq_decomp
  have hident : T + (∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    rw [← hq_decomp, ← add_assoc, zmod2_mvPoly_add_self, zero_add]
  refine ⟨⟨axPolys, hax_len, q, hident⟩, ?_⟩
  let Z := pf.length + (encodeCNFW cnf).length + n + 2
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
  have hsnd_Z : (sndWord pf).length ≤ Z := by
    have hs := sndWord_length_le pf; dsimp only [Z]; omega
  have hax_wsum_le : (∑ j : Fin axList.length,
      polySize (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * polySize axList[j.val]) ≤
      2 ^ Wc * Z ^ 2 := by
    have hstep1 : (∑ j : Fin axList.length,
        polySize (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * polySize axList[j.val]) ≤
        (∑ k : Fin cnf.length, polySize (axOf items k)) * 2 ^ Wc := by
      rw [Finset.sum_mul]
      have hconv : (∑ j : Fin axList.length,
          polySize (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * polySize axList[j.val]) =
          ∑ k : Fin cnf.length,
            polySize (axOf items k) * polySize (clausePoly (ZMod 2) cnf[k.val]) := by
        rw [Fin.sum_univ_def, Fin.sum_univ_def]
        apply congrArg List.sum; apply List.ext_getElem <;> simp [axPolys, axList]
      rw [hconv]
      refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_
      exact le_trans (polySize_clausePoly_le (ZMod 2) _)
        (Nat.pow_le_pow_right (by decide) (hWc _ (List.getElem_mem k.isLt)))
    have hgen : ∀ xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        (∑ k : Fin cnf.length, polySize (axOf xs k)) ≤
          (xs.map fun jp => polySize jp.2).sum := by
      intro xs; induction xs with
      | nil => simp [axOf, polySize]
      | cons jp rs ihr =>
          rw [List.map_cons, List.sum_cons]
          have hpt : ∀ k : Fin cnf.length, polySize (axOf (jp :: rs) k) ≤
              (if jp.1 = k then polySize jp.2 else 0) + polySize (axOf rs k) := by
            intro k; dsimp only [axOf]; rw [List.filter_cons]
            by_cases hjk : jp.1 = k
            · simp only [hjk, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              exact polySize_add_le _ _
            · simp [hjk]
          refine le_trans (Finset.sum_le_sum fun k _ => hpt k) ?_
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact Nat.add_le_add_left ihr _
    have hall : ∀ s ∈ items.map (fun jp => polySize jp.2), s ≤ Z := by
      intro s hs; obtain ⟨jp, hjp, rfl⟩ := List.mem_map.mp hs
      exact le_trans (hitems_bd jp hjp).1 hsnd_Z
    have hsum_Z : (items.map fun jp => polySize jp.2).sum ≤ items.length * Z := by
      simpa [List.length_map] using List.sum_le_length_nsmul _ _ hall
    have hax_Z2 : (∑ k : Fin cnf.length, polySize (axOf items k)) ≤ Z ^ 2 := by
      calc (∑ k : Fin cnf.length, polySize (axOf items k))
          ≤ items.length * Z := le_trans (hgen items) hsum_Z
        _ ≤ Z * Z := Nat.mul_le_mul_right Z (le_trans hitems_len hsnd_Z)
        _ = Z ^ 2 := (sq Z).symm
    exact le_trans hstep1 ((Nat.mul_le_mul_right (2 ^ Wc) hax_Z2).trans_eq (by ring))
  have hT_sz : polySize T ≤ 2 ^ Wc * Z ^ 2 := by
    rw [hT_eq]
    have hgen : ∀ xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        (∀ jp ∈ xs, polySize jp.2 ≤ Z) →
        polySize ((xs.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum) ≤
          xs.length * (Z * 2 ^ Wc) := by
      intro xs hxs; induction xs with
      | nil => simp [polySize]
      | cons jp rs ihr =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
          refine le_trans (polySize_add_le _ _) (Nat.add_le_add ?_ (ihr fun y hy =>
            hxs y (List.mem_cons_of_mem _ hy)))
          have hcl_sz : polySize (clausePoly (ZMod 2) cnf[jp.1.val]) ≤ 2 ^ Wc :=
            le_trans (polySize_clausePoly_le (ZMod 2) _)
              (Nat.pow_le_pow_right (by decide) (hWc _ (List.getElem_mem jp.1.isLt)))
          exact le_trans (polySize_mul_le _ _)
            (Nat.mul_le_mul (hxs jp List.mem_cons_self) hcl_sz)
    calc polySize ((items.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum)
        ≤ items.length * (Z * 2 ^ Wc) :=
          hgen items fun jp hjp => le_trans (hitems_bd jp hjp).1 hsnd_Z
      _ ≤ Z * (Z * 2 ^ Wc) := Nat.mul_le_mul_right _ (le_trans hitems_len hsnd_Z)
      _ = 2 ^ Wc * Z ^ 2 := by ring
  have hT_deg : polyDeg T ≤ 2 * Z := by
    rw [hT_eq]
    have hgen : ∀ xs : List (Fin cnf.length × MvPolynomial (Fin n) (ZMod 2)),
        (∀ jp ∈ xs, polyDeg jp.2 ≤ n) →
        polyDeg ((xs.map fun jp => jp.2 * clausePoly (ZMod 2) cnf[jp.1.val]).sum) ≤ 2 * Z := by
      intro xs hxs; induction xs with
      | nil => simp [polyDeg]
      | cons jp rs ihr =>
          rw [List.map_cons, List.sum_cons]
          dsimp only [polyDeg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (ihr fun y hy =>
            hxs y (List.mem_cons_of_mem _ hy)))
          have hcl_len : cnf[jp.1.val].length ≤ (encodeCNFW cnf).length := by
            have h1 : cnf[jp.1.val].length ≤ (encodeClauseW cnf[jp.1.val]).length := by
              simpa [encodeClauseW] using length_le_encodePairList (cnf[jp.1.val].map encodeLitW)
            have h2 : (encodeClauseW cnf[jp.1.val]).length ≤ (encodeCNFW cnf).length :=
              algVerif_mem_encodePairList_len_le
                (List.mem_map_of_mem (List.getElem_mem jp.1.isLt))
            exact le_trans h1 h2
          have hd1 : jp.2.totalDegree ≤ n := hxs jp List.mem_cons_self
          have hd2 : (clausePoly (ZMod 2) cnf[jp.1.val]).totalDegree ≤ cnf[jp.1.val].length :=
            polyDeg_clausePoly_le (ZMod 2) _
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          dsimp only [Z]; omega
    exact hgen items fun jp hjp => (hitems_bd jp hjp).2
  have hq_sum : (∑ i : Fin n, polySize (q i)) ≤ 2 * 2 ^ Wc * Z ^ 4 := by
    have hpt : ∀ i : Fin n, polySize (q i) ≤ 2 * 2 ^ Wc * Z ^ 3 := fun i =>
      le_trans (hq_bd i).1 ((Nat.mul_le_mul hT_sz hT_deg).trans_eq (by ring))
    calc (∑ i : Fin n, polySize (q i))
        ≤ ∑ _i : Fin n, 2 * 2 ^ Wc * Z ^ 3 := Finset.sum_le_sum fun i _ => hpt i
      _ = n * (2 * 2 ^ Wc * Z ^ 3) := by simp
      _ ≤ Z * (2 * 2 ^ Wc * Z ^ 3) := Nat.mul_le_mul_right _ (by dsimp only [Z]; omega)
      _ = 2 * 2 ^ Wc * Z ^ 4 := by ring
  dsimp only [AlgNSRefutation.size]
  have hq2_sum : (∑ i : Fin n, polySize (q i) * 2) ≤ 4 * (2 ^ Wc * Z ^ 4) := by
    rw [← Finset.sum_mul]
    exact (Nat.mul_le_mul_right 2 hq_sum).trans_eq (by ring)
  have h1_pow : 1 ≤ 2 ^ Wc := Nat.one_le_pow Wc 2 (by decide)
  have h1_Z4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z (by omega)
  have h1_WZ4 : 1 ≤ 2 ^ Wc * Z ^ 4 := Nat.mul_pos h1_pow h1_Z4
  have hax_WZ4 : 2 ^ Wc * Z ^ 2 ≤ 2 ^ Wc * Z ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hrhs64 : 64 * 2 ^ Wc * (pf.length + (encodeCNFW cnf).length + n + 2) ^ 4 =
      64 * (2 ^ Wc * Z ^ 4) := by dsimp only [Z]; ring
  rw [hrhs64]
  change (∑ j : Fin axList.length,
    polySize (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * polySize axList[j.val]) +
    (∑ i : Fin n, polySize (q i) * 2) + 1 ≤ 64 * (2 ^ Wc * Z ^ 4)
  omega

/-! ## Section 4: Word-Level Block-Lifting Upper and Exponential Lower Bounds -/

/-- Every clause in `blockLiftCNF blockOf F₀` has width at most `W + Wc` when `F₀` has
block-width at most `W` and clause width at most `Wc`. -/
theorem blockLiftCNF_clause_length_le {n B W Wc : Nat} {blockOf : Fin n → Fin B} {F₀ : CNF n}
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W) (hWc : ∀ c ∈ F₀, c.length ≤ Wc) :
    ∀ c' ∈ blockLiftCNF blockOf F₀, c'.length ≤ W + Wc := by
  intro c' hc'
  rcases List.mem_flatMap.mp hc' with ⟨c, hc, hc_in⟩
  rw [blockLiftClause_clause_length blockOf c hc_in]
  exact Nat.add_le_add (hW c hc) (hWc c hc)

/-- Low-block-degree `NS` refutations on `F₀` lift to polynomial-length proof words accepted by
`nsF2Verifier` on `blockLiftCNF blockOf F₀`. -/
theorem nsF2_blockLift_poly_witness {n B D W Wc : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W)
    (hWc : ∀ c ∈ F₀, c.length ≤ Wc)
    (π : AlgNSRefutation (ZMod 2) (F₀.map (clausePoly (ZMod 2))))
    (hD_ax : ∀ j : Fin F₀.length,
      polyBdeg blockOf (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) ≤ D)
    (hD_bool : ∀ v : Fin n, polyBdeg blockOf (π.boolPolys v) ≤ D) :
    ∃ pf : BWord,
      pf.length ≤ 2048 * (W + Wc + 1) * 2 ^ (W + Wc) *
        (16 * (D + 1) * 4 ^ W * 3 ^ (D + W + 1) * π.size +
          (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2) ^ 3 ∧
      nsF2Verifier.accepts (encodeFormula (blockLiftCNF blockOf F₀).toFormula) pf = true := by
  obtain ⟨π', hπ'_sz⟩ := ns_blockLift_poly_ub blockOf F₀ hW π hD_ax hD_bool
  obtain ⟨pf, hpf_len, hpf_acc⟩ :=
    nsF2Verifier_complete_cnf (blockLiftCNF blockOf F₀)
      (blockLiftCNF_clause_length_le hW hWc) π'
  refine ⟨pf, le_trans hpf_len ?_, hpf_acc⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

/-- Uniform polynomial-length `pcrF2Verifier` witness bridge for block-lifted low-block-degree
`NS` refutations via `ns_blockLift_poly_ub` and `pcr_p_simulates_algNS`. -/
theorem pcrF2_blockLift_poly_witness :
    ∃ C K : Nat, ∀ {n B D W : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n),
      (∀ c ∈ F₀, blockWidth blockOf c ≤ W) →
      ∀ (π : AlgNSRefutation (ZMod 2) (F₀.map (clausePoly (ZMod 2)))),
        (∀ j : Fin F₀.length,
          polyBdeg blockOf
            (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) ≤ D) →
        (∀ v : Fin n, polyBdeg blockOf (π.boolPolys v) ≤ D) →
        ∃ pf : BWord,
          pf.length ≤ C * (16 * (D + 1) * 4 ^ W * 3 ^ (D + W + 1) * π.size +
            BussFregePHP.cnfSize (blockLiftCNF blockOf F₀) +
            (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2) ^ K ∧
          pcrF2Verifier.accepts (encodeFormula (blockLiftCNF blockOf F₀).toFormula) pf = true := by
  obtain ⟨c_sim, k_sim, hsim⟩ := pcr_p_simulates_algNS (ZMod 2)
  let K' := max k_sim 1
  refine ⟨2048 * (c_sim + 1) ^ 3, 3 * K', ?_⟩
  intro n B D W blockOf F₀ hW π hD_ax hD_bool
  obtain ⟨π_ns, hns_sz⟩ := ns_blockLift_poly_ub blockOf F₀ hW π hD_ax hD_bool
  obtain ⟨π_pcr, hpcr_sz⟩ := hsim π_ns
  obtain ⟨pf, hpf_len, hpf_acc⟩ := pcrF2Verifier_complete_cnf (blockLiftCNF blockOf F₀) π_pcr
  refine ⟨pf, le_trans hpf_len ?_, hpf_acc⟩
  let M := 16 * (D + 1) * 4 ^ W * 3 ^ (D + W + 1) * π.size +
    BussFregePHP.cnfSize (blockLiftCNF blockOf F₀) +
    (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have h1_MK : 1 ≤ M ^ K' := Nat.one_le_pow K' M (by omega)
  have hM_MK : M ≤ M ^ K' := (Nat.pow_one M).symm.trans_le
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpcr_M : π_pcr.size ≤ c_sim * M ^ K' := by
    change π_pcr.size ≤ c_sim * (π_ns.size + BussFregePHP.cnfSize (blockLiftCNF blockOf F₀) +
      (2 * n + B) + 2) ^ k_sim at hpcr_sz
    refine le_trans hpcr_sz (Nat.mul_le_mul_left c_sim ?_)
    exact le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) k_sim)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hin_le : π_pcr.size + (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2 ≤
      (c_sim + 1) * M ^ K' := by
    have hrest : (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2 ≤ M := by
      dsimp only [M]; omega
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc 2048 * (π_pcr.size + (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2) ^ 3
      ≤ 2048 * ((c_sim + 1) * M ^ K') ^ 3 :=
        Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left hin_le 3)
    _ = 2048 * (c_sim + 1) ^ 3 * M ^ (3 * K') := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K' 3, Nat.mul_assoc]

/-- Word-level exponential lower bound for `pcrF2Verifier` on `blockLiftCNF blockOf F₀` from any
base-formula `PCR` block-degree lower bound `≥ L`. -/
theorem pcrF2_blockLift_exp_lb {n B L : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hLB : ∀ π' : PCRProof (ZMod 2) F₀, L ≤ π'.bdeg blockOf) {pf : BWord}
    (h : pcrF2Verifier.accepts (encodeFormula (blockLiftCNF blockOf F₀).toFormula) pf = true) :
    2 ^ (L / 3) ≤
      64 * (pf.length + (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2) ^ 5 := by
  obtain ⟨π, hsz⟩ := pcrF2Verifier_accepts_cnf_sound h
  exact le_trans (pcr_blockLift_exp_size_lb blockOf F₀ hLB π) hsz

/-- Word-level exponential lower bound for `nsF2Verifier` on `blockLiftCNF blockOf F₀` from any
base-formula `NS` block-degree lower bound `≥ L`. -/
theorem nsF2_blockLift_exp_lb {n B L W Wc : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W) (hWc : ∀ c ∈ F₀, c.length ≤ Wc)
    (hLB : ∀ π' : AlgNSRefutation (ZMod 2) (F₀.map (clausePoly (ZMod 2))), L ≤ π'.bdeg blockOf)
    {pf : BWord}
    (h : nsF2Verifier.accepts (encodeFormula (blockLiftCNF blockOf F₀).toFormula) pf = true) :
    2 ^ ((L - max W 1) / 3) ≤ 64 * 2 ^ (W + Wc) *
      (pf.length + (encodeCNFW (blockLiftCNF blockOf F₀)).length + (2 * n + B) + 2) ^ 4 := by
  obtain ⟨π, hsz⟩ := nsF2Verifier_accepts_cnf_sound (blockLiftCNF_clause_length_le hW hWc) h
  exact le_trans (algNS_blockLift_exp_size_lb blockOf F₀ hW hLB π) hsz

end PNP.AlgebraicProofVerifiers
