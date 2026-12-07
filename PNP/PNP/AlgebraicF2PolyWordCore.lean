import PNP.AlgebraicBlockLifting
import PNP.DAGResolutionVerifier
import PNP.BinarySATToCanonicalCNF

/-!
# Canonical CNF Parser and Multilinear `𝔽₂` Polynomial Word Codec (`AlgebraicF2PolyWordCore`)

This module constructs the computable `CorePolyTimeFn` canonical CNF parser and multilinear `𝔽₂`
(`ZMod 2`) polynomial word codec underlying our clocked `BinaryMachine` Cook–Reckhow verifiers
`pcrF2Verifier` and `nsF2Verifier` in `PNP.AlgebraicProofVerifiers`.

Historical scope note (de Rezende, Göös, Nordström, Pitassi, Robere, and Sokolov, *STOC 2021* /
`ECCC TR20-064` Rev 2): Revision 1 of `ECCC TR20-064` initially claimed `NP`-hardness of
automating Sherali–Adams (`SA`), which was formally retracted in Revision 2 and the published
*STOC 2021* version. Our formalization strictly targets **Nullstellensatz (`NS`)** and
**Polynomial Calculus with Resolution (`PC` / `PCR`)**.

## Main Definitions and Theorems

1. **Canonical CNF Parser and Recognizer (`parseCanonCNFW`, `isAlgCanonCNFW`):**
   - `CorePolyTimeFn` left-to-right parser recovering `pairWord (unary n) (encodeCNFW cnf)` from
     any canonical formula word `encodeFormula cnf.toFormula`, paired with `checkRawCNFW` and
     `encodeCanonicalFormulaW` round-trip verification (`isAlgCanonCNFW_sound`) plus well-formed
     formula detection (`isWellFormedFormulaW`).
2. **Multilinear `𝔽₂` Projection (`setExp`, `mlRep`):**
   - Canonical multilinear representative `mlRep` modulo Boolean square axioms `X i ^ 2 - X i`,
     proved additive, idempotent, product-compatible (`mlRep_mul`), evaluation-preserving
     (`eval_mlRep`), and monomial-size non-increasing (`polySize_mlRep_le`).
3. **Sorted Monomial/Polynomial Word Codec and Parity Identity Testing (`f2PolyEqW`):**
   - Strictly sorted unary variable-list monomial words (`checkMonoW`), polynomial words
     (`checkPolyW`), `MvPolynomial` codec (`decodeF2Poly`, `encodeF2Poly`), `O(|pW + qW|^2)`
     even-multiplicity polynomial equality testing (`allEvenParityW`, `f2PolyEqW_iff`), and
     word-level variable, literal, clause, and twin-axiom operations (`mulVarF2PolyW`,
     `mulLitF2PolyW`, `pcrClauseMonoW`, `twinBoolPolyW`).
-/

namespace PNP.AlgebraicF2PolyWordCore

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: `CorePolyTimeFn` Canonical CNF Parser, Recognizer, and Non-Canonical Fallback -/

private def dropConstW : Nat → BWord → BWord
  | 0, w => w
  | k + 1, w => (dropConstW k w).tail

private theorem dropConstW_eq_drop (k : Nat) (w : BWord) :
    dropConstW k w = w.drop k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dropConstW, ih]

private theorem core_dropConstW (k : Nat) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => dropConstW k (f x)) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact core_tailW_of ih

private def hasPrefixAlgW : BWord → BWord → Bool
  | [], _ => true
  | b :: bs, w => (!w.isEmpty) && (w.headD false == b) && hasPrefixAlgW bs w.tail

private theorem hasPrefixAlgW_iff (p w : BWord) :
    hasPrefixAlgW p w = true ↔ ∃ suf : BWord, w = p ++ suf := by
  induction p generalizing w with
  | nil => simp [hasPrefixAlgW]
  | cons b bs ih =>
      dsimp only [hasPrefixAlgW]
      cases w with
      | nil => simp
      | cons hd tl =>
          simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, List.tail_cons,
            Bool.true_and, Bool.and_eq_true, beq_iff_eq, ih]
          constructor
          · rintro ⟨rfl, suf, rfl⟩
            exact ⟨suf, rfl⟩
          · rintro ⟨suf, h⟩
            simp only [List.cons_append, List.cons.injEq] at h
            exact ⟨h.1, suf, h.2⟩

private theorem dropConstW_append (p suf : BWord) :
    dropConstW p.length (p ++ suf) = suf := by
  rw [dropConstW_eq_drop, List.drop_left]

private theorem dropConstW_add_le_if_prefix {p w : BWord} (h : hasPrefixAlgW p w = true) :
    (dropConstW p.length w).length + p.length ≤ w.length := by
  obtain ⟨suf, rfl⟩ := (hasPrefixAlgW_iff p w).mp h
  rw [dropConstW_append]
  simp [Nat.add_comm]

private theorem core_hasPrefixAlgW (p : BWord) {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [hasPrefixAlgW p (f x)]) := by
  induction p generalizing f with
  | nil => exact core_const [true]
  | cons b bs ih =>
      have hne : CorePolyTimeFn (fun x => [!(f x).isEmpty]) :=
        (core_ite (core_isNil_of hf) (core_const [false]) (core_const [true])).of_eq fun x => by
          cases (f x).isEmpty <;> rfl
      have hhd := core_eq (core_headBit_of hf) (core_const [b])
      have htl := ih (core_tailW_of hf)
      exact (core_andW (core_andW hne hhd) htl).of_eq fun x => by
        dsimp only [hasPrefixAlgW]
        cases f x with
        | nil => rfl
        | cons hd _ => cases hd <;> cases b <;> rfl

private def mkParseAcc (st rem nU cnfRev clauseRev litSign varRev : BWord) : BWord :=
  pairWord (pairWord st rem)
    (pairWord (pairWord nU cnfRev) (pairWord clauseRev (pairWord litSign varRev)))

private def parseCanonStep (acc : BWord) : BWord :=
  let srem := fstWord acc
  let st := fstWord srem
  let rem := sndWord srem
  let data := sndWord acc
  let nc := fstWord data
  let nU := fstWord nc
  let cnfRev := sndWord nc
  let clv := sndWord data
  let clauseRev := fstWord clv
  let lv := sndWord clv
  let litSign := fstWord lv
  let varRev := sndWord lv
  if rem.isEmpty then acc
  else if st == unary 0 then
    if rem.headD false then
      mkParseAcc (unary 0) rem.tail (true :: nU) cnfRev clauseRev litSign varRev
    else
      mkParseAcc (unary 1) rem.tail nU cnfRev clauseRev litSign varRev
  else if st == unary 1 then
    if rem == [false, true, false, false] then
      mkParseAcc (unary 4) [] nU cnfRev clauseRev litSign varRev
    else if hasPrefixAlgW [true, false] rem then
      mkParseAcc (unary 2) (dropConstW 2 rem) nU cnfRev [] litSign varRev
    else
      mkParseAcc (unary 5) [] nU cnfRev clauseRev litSign varRev
  else if st == unary 2 then
    if hasPrefixAlgW [false, false] rem then
      mkParseAcc (unary 1) (dropConstW 2 rem) nU
        (pairWord (pairListReverseW clauseRev) cnfRev) [] litSign varRev
    else if hasPrefixAlgW [false, true, true, false, false, true, true, true, true] rem then
      mkParseAcc (unary 3) (dropConstW 9 rem) nU cnfRev clauseRev [true] []
    else if hasPrefixAlgW [false, true, true, false, false, true, false, true, true, true, true] rem then
      mkParseAcc (unary 3) (dropConstW 11 rem) nU cnfRev clauseRev [false] []
    else
      mkParseAcc (unary 5) [] nU cnfRev clauseRev litSign varRev
  else if st == unary 3 then
    if rem.headD false then
      mkParseAcc (unary 3) rem.tail nU cnfRev clauseRev litSign (true :: varRev)
    else if hasPrefixAlgW [false, false, true] rem then
      mkParseAcc (unary 2) (dropConstW 3 rem) nU cnfRev
        (pairWord (pairWord litSign (varRev ++ [false])) clauseRev) litSign []
    else
      mkParseAcc (unary 5) [] nU cnfRev clauseRev litSign varRev
  else
    mkParseAcc (unary 5) [] nU cnfRev clauseRev litSign varRev

/-- Left-to-right `CorePolyTimeFn` parser recovering `pairWord (unary n) (encodeCNFW cnf)` from
any canonical formula word `encodeFormula cnf.toFormula`. -/
def parseCanonCNFW (x : BWord) : BWord :=
  let init := mkParseAcc (unary 0) x [] [] [] [false] []
  let res := x.foldl (fun acc _ => parseCanonStep acc) init
  let srem := fstWord res
  let nc := fstWord (sndWord res)
  if fstWord srem == unary 4 && (sndWord srem).isEmpty then
    pairWord (fstWord nc ++ [false]) (pairListReverseW (sndWord nc))
  else
    pairWord [] []

private theorem core_parseCanonStep :
    CorePolyTimeFn (fun p => parseCanonStep (fstWord (sndWord p))) := by
  let p_acc := core_fst_of core_snd
  let p_srem := core_fst_of p_acc
  let p_st := core_fst_of p_srem
  let p_rem := core_snd_of p_srem
  let p_data := core_snd_of p_acc
  let p_nc := core_fst_of p_data
  let p_nU := core_fst_of p_nc
  let p_cnfRev := core_snd_of p_nc
  let p_clv := core_snd_of p_data
  let p_clauseRev := core_fst_of p_clv
  let p_lv := core_snd_of p_clv
  let p_litSign := core_fst_of p_lv
  let p_varRev := core_snd_of p_lv
  let mk {stF remF nUF cnfF clF lsF vrF : BWord → BWord}
      (hst : CorePolyTimeFn stF) (hrem : CorePolyTimeFn remF)
      (hnU : CorePolyTimeFn nUF) (hcnf : CorePolyTimeFn cnfF)
      (hcl : CorePolyTimeFn clF) (hls : CorePolyTimeFn lsF)
      (hvr : CorePolyTimeFn vrF) :=
    core_pair (core_pair hst hrem)
      (core_pair (core_pair hnU hcnf) (core_pair hcl (core_pair hls hvr)))
  let p_fail := mk (core_const (unary 5)) (core_const [])
    p_nU p_cnfRev p_clauseRev p_litSign p_varRev
  let p_st0 := core_ite (core_headBit_of p_rem)
    (mk (core_const (unary 0)) (core_tailW_of p_rem)
      (core_consBit_of p_nU true) p_cnfRev p_clauseRev p_litSign p_varRev)
    (mk (core_const (unary 1)) (core_tailW_of p_rem)
      p_nU p_cnfRev p_clauseRev p_litSign p_varRev)
  let p_st1 := core_ite (core_eq p_rem (core_const [false, true, false, false]))
    (mk (core_const (unary 4)) (core_const [])
      p_nU p_cnfRev p_clauseRev p_litSign p_varRev)
    (core_ite (core_hasPrefixAlgW [true, false] p_rem)
      (mk (core_const (unary 2)) (core_dropConstW 2 p_rem)
        p_nU p_cnfRev (core_const []) p_litSign p_varRev)
      p_fail)
  let p_st2 := core_ite (core_hasPrefixAlgW [false, false] p_rem)
    (mk (core_const (unary 1)) (core_dropConstW 2 p_rem)
      p_nU (core_pair (core_pairListReverseW_of p_clauseRev) p_cnfRev)
      (core_const []) p_litSign p_varRev)
    (core_ite
      (core_hasPrefixAlgW [false, true, true, false, false, true, true, true, true] p_rem)
      (mk (core_const (unary 3)) (core_dropConstW 9 p_rem)
        p_nU p_cnfRev p_clauseRev (core_const [true]) (core_const []))
      (core_ite
        (core_hasPrefixAlgW
          [false, true, true, false, false, true, false, true, true, true, true] p_rem)
        (mk (core_const (unary 3)) (core_dropConstW 11 p_rem)
          p_nU p_cnfRev p_clauseRev (core_const [false]) (core_const []))
        p_fail))
  let p_litBuilt := core_pair p_litSign (core_append p_varRev (core_const [false]))
  let p_st3 := core_ite (core_headBit_of p_rem)
    (mk (core_const (unary 3)) (core_tailW_of p_rem)
      p_nU p_cnfRev p_clauseRev p_litSign (core_consBit_of p_varRev true))
    (core_ite (core_hasPrefixAlgW [false, false, true] p_rem)
      (mk (core_const (unary 2)) (core_dropConstW 3 p_rem)
        p_nU p_cnfRev (core_pair p_litBuilt p_clauseRev) p_litSign (core_const []))
      p_fail)
  refine (core_ite (core_isNil_of p_rem) p_acc
    (core_ite (core_eq p_st (core_const (unary 0))) p_st0
      (core_ite (core_eq p_st (core_const (unary 1))) p_st1
        (core_ite (core_eq p_st (core_const (unary 2))) p_st2
          (core_ite (core_eq p_st (core_const (unary 3))) p_st3 p_fail))))).of_eq fun p => ?_
  dsimp only [parseCanonStep, mkParseAcc, mk, p_fail, p_st0, p_st1, p_st2, p_litBuilt, p_st3]
  cases sndWord (fstWord (fstWord (sndWord p))) with
  | nil => simp
  | cons hd _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 0 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 1 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 2 <;>
      cases fstWord (fstWord (fstWord (sndWord p))) == unary 3 <;>
      cases hd <;>
      simp

/-- `parseCanonCNFW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_parseCanonCNFW : CorePolyTimeFn parseCanonCNFW := by
  let p_init := core_pair (core_pair (core_const (unary 0)) core_id)
    (core_pair (core_pair (core_const []) (core_const []))
      (core_pair (core_const []) (core_pair (core_const [false]) (core_const []))))
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => parseCanonStep acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_parseCanonStep
  have hfold := core_loopBits_bounded core_id p_init hstep
    (fun x acc => ∃ st rem nU cnfRev clauseRev litSign varRev,
      acc = mkParseAcc st rem nU cnfRev clauseRev litSign varRev ∧
      st.length ≤ 6 ∧ litSign.length ≤ 1 ∧
      cnfRev.length + 2 * clauseRev.length + 4 * varRev.length +
        nU.length + 10 * rem.length ≤ 10 * x.length)
    200 1
    (fun x => ⟨unary 0, x, [], [], [], [false], [], rfl,
      by simp [unary_length], by simp, by simp⟩)
    (fun x _ acc ⟨st, rem, nU, cnfRev, clauseRev, litSign, varRev, ha, hst, hls, hpot⟩ => by
      subst ha
      refine ⟨by
        dsimp only [mkParseAcc]
        simp only [pairWord_length, Nat.pow_one]
        omega, ?_⟩
      dsimp only [step, parseCanonStep]
      simp only [mkParseAcc, fstWord_pairWord, sndWord_pairWord]
      split_ifs with he hs0 hhd0 hs1 he1 hp1 hs2 hp2a hp2b hp2c hs3 hhd3 hp3
      · exact ⟨st, rem, nU, cnfRev, clauseRev, litSign, varRev, rfl, hst, hls, hpot⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 0, tl, true :: nU, cnfRev, clauseRev, litSign, varRev, rfl,
              by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 1, tl, nU, cnfRev, clauseRev, litSign, varRev, rfl,
              by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · exact ⟨unary 4, [], nU, cnfRev, clauseRev, litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · have hd := dropConstW_add_le_if_prefix hp1
        exact ⟨unary 2, dropConstW 2 rem, nU, cnfRev, [], litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, cnfRev, clauseRev, litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · have hd := dropConstW_add_le_if_prefix hp2a
        have hrev := pairListReverseW_length_le clauseRev
        exact ⟨unary 1, dropConstW 2 rem, nU,
          pairWord (pairListReverseW clauseRev) cnfRev, [], litSign, varRev, rfl,
          by simp [unary_length], hls,
          by simp [pairWord_length] at hd hpot ⊢; omega⟩
      · have hd := dropConstW_add_le_if_prefix hp2b
        exact ⟨unary 3, dropConstW 9 rem, nU, cnfRev, clauseRev, [true], [], rfl,
          by simp [unary_length], by simp, by simp at hd hpot ⊢; omega⟩
      · have hd := dropConstW_add_le_if_prefix hp2c
        exact ⟨unary 3, dropConstW 11 rem, nU, cnfRev, clauseRev, [false], [], rfl,
          by simp [unary_length], by simp, by simp at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, cnfRev, clauseRev, litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · cases rem with
        | nil => simp at he
        | cons _ tl =>
            exact ⟨unary 3, tl, nU, cnfRev, clauseRev, litSign, true :: varRev, rfl,
              by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · have hd := dropConstW_add_le_if_prefix hp3
        exact ⟨unary 2, dropConstW 3 rem, nU, cnfRev,
          pairWord (pairWord litSign (varRev ++ [false])) clauseRev, litSign, [], rfl,
          by simp [unary_length], hls,
          by simp [pairWord_length] at hd hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, cnfRev, clauseRev, litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hpot ⊢; omega⟩
      · exact ⟨unary 5, [], nU, cnfRev, clauseRev, litSign, varRev, rfl,
          by simp [unary_length], hls, by simp at hpot ⊢; omega⟩)
  let p_srem := core_fst_of hfold
  let p_nc := core_fst_of (core_snd_of hfold)
  let p_cond := core_andW (core_eq (core_fst_of p_srem) (core_const (unary 4)))
    (core_isNil_of (core_snd_of p_srem))
  let p_ok := core_pair (core_append (core_fst_of p_nc) (core_const [false]))
    (core_pairListReverseW_of (core_snd_of p_nc))
  refine (core_ite p_cond p_ok (core_const (pairWord [] []))).of_eq fun x => ?_
  let r := x.foldl (fun acc _ => parseCanonStep acc)
    (mkParseAcc (unary 0) x [] [] [] [false] [])
  change (if ([fstWord (fstWord r) == unary 4 && (sndWord (fstWord r)).isEmpty].head? ==
      some true) = true then
      pairWord (fstWord (fstWord (sndWord r)) ++ [false])
        (pairListReverseW (sndWord (fstWord (sndWord r))))
    else pairWord [] []) =
    if (fstWord (fstWord r) == unary 4 && (sndWord (fstWord r)).isEmpty) = true then
      pairWord (fstWord (fstWord (sndWord r)) ++ [false])
        (pairListReverseW (sndWord (fstWord (sndWord r))))
    else pairWord [] []
  cases (fstWord (fstWord r) == unary 4 && (sndWord (fstWord r)).isEmpty) <;> rfl

private theorem parseCanonStep_stay (st nU cnfRev clauseRev litSign varRev : BWord) :
    parseCanonStep (mkParseAcc st [] nU cnfRev clauseRev litSign varRev) =
      mkParseAcc st [] nU cnfRev clauseRev litSign varRev := by
  dsimp only [parseCanonStep, mkParseAcc]
  simp [fstWord_pairWord, sndWord_pairWord]

private theorem parseCanonStep_foldl_stay
    (bits st nU cnfRev clauseRev litSign varRev : BWord) :
    bits.foldl (fun acc _ => parseCanonStep acc)
      (mkParseAcc st [] nU cnfRev clauseRev litSign varRev) =
      mkParseAcc st [] nU cnfRev clauseRev litSign varRev := by
  induction bits with
  | nil => rfl
  | cons _ bs ih => rw [List.foldl_cons, parseCanonStep_stay, ih]

private theorem parseCanonStep_unary_prefix
    (suf cnfRev clauseRev litSign varRev : BWord) :
    ∀ (k : Nat) (accNU bits : BWord),
      k + 1 ≤ bits.length →
      bits.foldl (fun acc _ => parseCanonStep acc)
        (mkParseAcc (unary 0) (unary k ++ suf) accNU cnfRev clauseRev litSign varRev) =
        (bits.drop (k + 1)).foldl (fun acc _ => parseCanonStep acc)
          (mkParseAcc (unary 1) suf (List.replicate k true ++ accNU)
            cnfRev clauseRev litSign varRev) := by
  intro k
  induction k with
  | zero =>
      intro accNU bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hs : parseCanonStep
              (mkParseAcc (unary 0) (unary 0 ++ suf) accNU cnfRev clauseRev litSign varRev) =
              mkParseAcc (unary 1) suf accNU cnfRev clauseRev litSign varRev := by
            dsimp only [parseCanonStep, mkParseAcc, unary]
            simp [fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, hs]
          rfl
  | succ k ih =>
      intro accNU bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne : (unary (k + 1) ++ suf).isEmpty = false := by
            simp [unary, List.replicate_succ]
          have hhd : (unary (k + 1) ++ suf).headD false = true := by
            simp [unary, List.replicate_succ]
          have hs : parseCanonStep
              (mkParseAcc (unary 0) (unary (k + 1) ++ suf)
                accNU cnfRev clauseRev litSign varRev) =
              mkParseAcc (unary 0) (unary k ++ suf)
                (true :: accNU) cnfRev clauseRev litSign varRev := by
            dsimp only [parseCanonStep, mkParseAcc]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, hhd]
            simp [unary, List.replicate_succ]
          rw [List.foldl_cons, hs, ih (true :: accNU) bs (by simp at hlen ⊢; omega)]
          have hrep : List.replicate k true ++ true :: accNU =
              List.replicate (k + 1) true ++ accNU := by
            simp [List.replicate_succ', List.append_assoc]
          rw [hrep]
          rfl

private theorem parseCanonStep_var_body
    (suf nU cnfRev clauseRev : BWord) (s : Bool) :
    ∀ (v : Nat) (accVar bits : BWord),
      v + 1 ≤ bits.length →
      bits.foldl (fun acc _ => parseCanonStep acc)
        (mkParseAcc (unary 3) (unary v ++ [false, true] ++ suf)
          nU cnfRev clauseRev [s] accVar) =
        (bits.drop (v + 1)).foldl (fun acc _ => parseCanonStep acc)
          (mkParseAcc (unary 2) suf nU cnfRev
            (pairWord (pairWord [s] (List.replicate v true ++ accVar ++ [false])) clauseRev)
            [s] []) := by
  intro v
  induction v with
  | zero =>
      intro accVar bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne : (unary 0 ++ [false, true] ++ suf).isEmpty = false := by simp [unary]
          have hhd : (unary 0 ++ [false, true] ++ suf).headD false = false := by simp [unary]
          have h01 : ((unary 3 == unary 0) = false) ∧ ((unary 3 == unary 1) = false) ∧
              ((unary 3 == unary 2) = false) := by decide
          have hp : hasPrefixAlgW [false, false, true] (unary 0 ++ [false, true] ++ suf) = true :=
            (hasPrefixAlgW_iff _ _).mpr ⟨suf, by simp [unary]⟩
          have hd : dropConstW 3 (unary 0 ++ [false, true] ++ suf) = suf := by
            simpa [unary] using dropConstW_append [false, false, true] suf
          have hs : parseCanonStep
              (mkParseAcc (unary 3) (unary 0 ++ [false, true] ++ suf)
                nU cnfRev clauseRev [s] accVar) =
              mkParseAcc (unary 2) suf nU cnfRev
                (pairWord (pairWord [s] (accVar ++ [false])) clauseRev) [s] [] := by
            dsimp only [parseCanonStep, mkParseAcc]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2.1, h01.2.2, beq_self_eq_true, hhd, hp, hd]
          rw [List.foldl_cons, hs]
          simp
  | succ v ih =>
      intro accVar bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          have hne : (unary (v + 1) ++ [false, true] ++ suf).isEmpty = false := by
            simp [unary, List.replicate_succ]
          have hhd : (unary (v + 1) ++ [false, true] ++ suf).headD false = true := by
            simp [unary, List.replicate_succ]
          have h01 : ((unary 3 == unary 0) = false) ∧ ((unary 3 == unary 1) = false) ∧
              ((unary 3 == unary 2) = false) := by decide
          have hs : parseCanonStep
              (mkParseAcc (unary 3) (unary (v + 1) ++ [false, true] ++ suf)
                nU cnfRev clauseRev [s] accVar) =
              mkParseAcc (unary 3) (unary v ++ [false, true] ++ suf)
                nU cnfRev clauseRev [s] (true :: accVar) := by
            dsimp only [parseCanonStep, mkParseAcc]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2.1, h01.2.2, beq_self_eq_true, hhd]
            simp [unary, List.replicate_succ]
          rw [List.foldl_cons, hs, ih (true :: accVar) bs (by simp at hlen ⊢; omega)]
          have hrep : List.replicate v true ++ (true :: accVar) =
              List.replicate (v + 1) true ++ accVar := by
            simp [List.replicate_succ', List.append_assoc]
          rw [hrep]
          rfl

private theorem parseCanonStep_clause_body {n : Nat}
    (c : Clause n) (suf nU cnfRev : BWord)
    (accCl : List BWord) (litSign bits : BWord)
    (hlen : (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ bits.length) :
    ∃ (bits' litSign' : BWord),
      bits.length - (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤
        bits'.length ∧
      bits.foldl (fun acc _ => parseCanonStep acc)
        (mkParseAcc (unary 2)
          (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++ suf)
          nU cnfRev (encodePairList accCl) litSign []) =
        bits'.foldl (fun acc _ => parseCanonStep acc)
          (mkParseAcc (unary 1) suf nU
            (pairWord (encodePairList (accCl.reverse ++ c.map encodeLitW)) cnfRev)
            [] litSign' []) := by
  induction c generalizing accCl litSign bits with
  | nil =>
      cases bits with
      | nil => simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hcb : encodeBody (PigeonholeTreeResolution.Clause.toFormula ([] : Clause n)) =
              [false, false] := rfl
          have hne : ([false, false] ++ suf).isEmpty = false := by simp
          have h01 : ((unary 2 == unary 0) = false) ∧ ((unary 2 == unary 1) = false) := by decide
          have hp : hasPrefixAlgW [false, false] ([false, false] ++ suf) = true :=
            (hasPrefixAlgW_iff _ _).mpr ⟨suf, rfl⟩
          have hd : dropConstW 2 ([false, false] ++ suf) = suf :=
            dropConstW_append [false, false] suf
          have hs : parseCanonStep
              (mkParseAcc (unary 2) ([false, false] ++ suf)
                nU cnfRev (encodePairList accCl) litSign []) =
              mkParseAcc (unary 1) suf nU
                (pairWord (encodePairList accCl.reverse) cnfRev) [] litSign [] := by
            dsimp only [parseCanonStep, mkParseAcc]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h01.1, h01.2, beq_self_eq_true, hp, hd, pairListReverseW_encode]
          refine ⟨bs, litSign, by rw [hcb]; simp, ?_⟩
          rw [hcb, List.foldl_cons, hs]
          simp
  | cons lt ls ih =>
      have hcb_eq : encodeBody (PigeonholeTreeResolution.Clause.toFormula (lt :: ls)) =
          [false, true, true, false, false, true] ++
            encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++
            [false, true] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) := by
        simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
          encodeBody, List.append_assoc]
      rw [hcb_eq] at hlen ⊢
      have h01 : ((unary 2 == unary 0) = false) ∧ ((unary 2 == unary 1) = false) := by decide
      cases bits with
      | nil => simp at hlen
      | cons b_hd bs =>
          let pref := if lt.sign then [false, true, true, false, false, true, true, true, true]
            else [false, true, true, false, false, true, false, true, true, true, true]
          have hlit_full : [false, true, true, false, false, true] ++
              encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) =
              pref ++ unary lt.var.val := by
            cases hsign : lt.sign <;>
              simp [pref, hsign, PigeonholeTreeResolution.Lit.toFormula, encodeBody]
          have hlit_len : (encodeBody (PigeonholeTreeResolution.Lit.toFormula lt)).length =
              (if lt.sign then 3 else 5) + (lt.var.val + 1) := by
            cases hsign : lt.sign <;>
              (simp [PigeonholeTreeResolution.Lit.toFormula, hsign, encodeBody, unary_length];
                try omega)
          let tailSuf := [false, true] ++
            encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf
          have hstep_full : [false, true, true, false, false, true] ++
              encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
              encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf =
              pref ++ (unary lt.var.val ++ tailSuf) := by
            simp only [tailSuf, List.append_assoc]
            rw [← List.append_assoc [false, true, true, false, false, true]
              (encodeBody (PigeonholeTreeResolution.Lit.toFormula lt)),
              hlit_full, List.append_assoc]
          have hs : parseCanonStep (mkParseAcc (unary 2)
              ([false, true, true, false, false, true] ++
                encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
                encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf)
              nU cnfRev (encodePairList accCl) litSign []) =
              mkParseAcc (unary 3) (unary lt.var.val ++ tailSuf)
                nU cnfRev (encodePairList accCl) [lt.sign] [] := by
            rw [hstep_full]
            cases hsign : lt.sign
            · have hne : (pref ++ (unary lt.var.val ++ tailSuf)).isEmpty = false := by
                simp [pref, hsign]
              have hf : hasPrefixAlgW [false, false]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixAlgW]
              have h9 : hasPrefixAlgW [false, true, true, false, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixAlgW]
              have h11 : hasPrefixAlgW
                  [false, true, true, false, false, true, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = true :=
                (hasPrefixAlgW_iff _ _).mpr ⟨unary lt.var.val ++ tailSuf, by simp [pref, hsign]⟩
              have hd11 : dropConstW 11 (pref ++ (unary lt.var.val ++ tailSuf)) =
                  unary lt.var.val ++ tailSuf := by
                simpa [pref, hsign] using dropConstW_append
                  [false, true, true, false, false, true, false, true, true, true, true]
                  (unary lt.var.val ++ tailSuf)
              dsimp only [parseCanonStep, mkParseAcc]
              simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
                h01.1, h01.2, beq_self_eq_true, hf, h9, h11, hd11]
            · have hne : (pref ++ (unary lt.var.val ++ tailSuf)).isEmpty = false := by
                simp [pref, hsign]
              have hf : hasPrefixAlgW [false, false]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = false := by
                simp [pref, hsign, hasPrefixAlgW]
              have h9 : hasPrefixAlgW [false, true, true, false, false, true, true, true, true]
                  (pref ++ (unary lt.var.val ++ tailSuf)) = true :=
                (hasPrefixAlgW_iff _ _).mpr ⟨unary lt.var.val ++ tailSuf, by simp [pref, hsign]⟩
              have hd9 : dropConstW 9 (pref ++ (unary lt.var.val ++ tailSuf)) =
                  unary lt.var.val ++ tailSuf := by
                simpa [pref, hsign] using dropConstW_append
                  [false, true, true, false, false, true, true, true, true]
                  (unary lt.var.val ++ tailSuf)
              dsimp only [parseCanonStep, mkParseAcc]
              simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
                h01.1, h01.2, beq_self_eq_true, hf, h9, hd9]
          have hlen_rem : lt.var.val + 1 ≤ bs.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len] at hlen
            cases lt.sign <;> simp at hlen <;> omega
          have hvar := parseCanonStep_var_body
            (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls) ++ suf)
            nU cnfRev (encodePairList accCl) lt.sign lt.var.val [] bs hlen_rem
          have hlitW : pairWord [lt.sign] (List.replicate lt.var.val true ++ ([] ++ [false])) =
              encodeLitW lt := by
            simp [encodeLitW, unary]
          have hcl_cons : pairWord (encodeLitW lt) (encodePairList accCl) =
              encodePairList (encodeLitW lt :: accCl) := rfl
          have hlen_tail : (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls)).length ≤
              (bs.drop (lt.var.val + 1)).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len,
              List.length_drop] at hlen ⊢
            cases lt.sign <;> simp at hlen <;> omega
          obtain ⟨bits', litSign', hlen', hres⟩ :=
            ih (encodeLitW lt :: accCl) [lt.sign] (bs.drop (lt.var.val + 1)) hlen_tail
          have hlen_bound : (b_hd :: bs).length -
              ([false, true, true, false, false, true] ++
                encodeBody (PigeonholeTreeResolution.Lit.toFormula lt) ++ [false, true] ++
                encodeBody (PigeonholeTreeResolution.Clause.toFormula ls)).length ≤
              bits'.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlit_len,
              List.length_drop] at hlen hlen' ⊢
            cases lt.sign <;> simp at hlen ⊢ <;> omega
          refine ⟨bits', litSign', hlen_bound, ?_⟩
          simp only [tailSuf, List.append_assoc] at hs hvar ⊢
          rw [List.foldl_cons, hs, hvar, hlitW, hcl_cons, hres]
          simp [List.reverse_cons, List.append_assoc]

private theorem parseCanonStep_cnf_body {n : Nat}
    (cnf : CNF n) (nU : BWord) (accCnf : List BWord) (litSign bits : BWord)
    (hlen : (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤ bits.length) :
    ∃ litSign' : BWord,
      bits.foldl (fun acc _ => parseCanonStep acc)
        (mkParseAcc (unary 1) (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf))
          nU (encodePairList accCnf) [] litSign []) =
        mkParseAcc (unary 4) [] nU
          (encodePairList ((cnf.map encodeClauseW).reverse ++ accCnf)) [] litSign' [] := by
  induction cnf generalizing accCnf litSign bits with
  | nil =>
      cases bits with
      | nil => simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody] at hlen
      | cons _ bs =>
          have hcf : encodeBody (PigeonholeTreeResolution.CNF.toFormula ([] : CNF n)) =
              [false, true, false, false] := rfl
          have h0 : (unary 1 == unary 0) = false := by decide
          have hs : parseCanonStep
              (mkParseAcc (unary 1) [false, true, false, false]
                nU (encodePairList accCnf) [] litSign []) =
              mkParseAcc (unary 4) [] nU (encodePairList accCnf) [] litSign [] := by
            dsimp only [parseCanonStep, mkParseAcc]
            simp [fstWord_pairWord, sndWord_pairWord, h0]
          refine ⟨litSign, ?_⟩
          rw [hcf, List.foldl_cons, hs, parseCanonStep_foldl_stay]
          simp
  | cons c cs ih =>
      have hce : encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)) =
          [true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
            encodeBody (PigeonholeTreeResolution.CNF.toFormula cs) := by
        simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody]
      cases bits with
      | nil => rw [hce] at hlen; simp at hlen
      | cons _ bs =>
          have hne : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))).isEmpty =
              false := by
            rw [hce]; simp
          have h0 : (unary 1 == unary 0) = false := by decide
          have he4 : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)) ==
              [false, true, false, false]) = false := by
            rw [hce]; simp
          have hp : hasPrefixAlgW [true, false]
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))) = true :=
            (hasPrefixAlgW_iff _ _).mpr ⟨_, by rw [hce, List.append_assoc]⟩
          have hd : dropConstW 2
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))) =
              encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
                encodeBody (PigeonholeTreeResolution.CNF.toFormula cs) := by
            rw [hce, List.append_assoc]
            exact dropConstW_append [true, false] _
          have hs : parseCanonStep (mkParseAcc (unary 1)
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs)))
              nU (encodePairList accCnf) [] litSign []) =
              mkParseAcc (unary 2)
                (encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
                  encodeBody (PigeonholeTreeResolution.CNF.toFormula cs))
                nU (encodePairList accCnf) (encodePairList []) litSign [] := by
            dsimp only [parseCanonStep, mkParseAcc, encodePairList]
            simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
              h0, beq_self_eq_true, he4, hp, hd]
          have hlen_c :
              (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ bs.length := by
            rw [hce] at hlen; simp at hlen; omega
          obtain ⟨bits1, litSign1, hlen1, hres1⟩ :=
            parseCanonStep_clause_body c
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs))
              nU (encodePairList accCnf) [] litSign bs hlen_c
          have hclW : pairWord (encodePairList ([].reverse ++ c.map encodeLitW))
              (encodePairList accCnf) =
              encodePairList (encodeClauseW c :: accCnf) := by
            simp [encodeClauseW, encodePairList]
          have hlen_cs :
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length ≤ bits1.length := by
            rw [hce] at hlen; simp at hlen; omega
          obtain ⟨litSign2, hres2⟩ := ih (encodeClauseW c :: accCnf) litSign1 bits1 hlen_cs
          refine ⟨litSign2, ?_⟩
          rw [List.foldl_cons, hs, hres1, hclW, hres2]
          simp [List.reverse_cons, List.append_assoc]

/-- Exact round-trip specification of `parseCanonCNFW` on any canonical CNF encoding
`encodeFormula cnf.toFormula`. -/
theorem parseCanonCNFW_encode {n : Nat} (cnf : CNF n) :
    parseCanonCNFW (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) =
      pairWord (unary n) (encodeCNFW cnf) := by
  dsimp only [parseCanonCNFW, encodeFormula]
  have h1 : n + 1 ≤ (unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length := by
    simp [unary_length]
  have hp := parseCanonStep_unary_prefix
    (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)) [] [] [false] [] n []
    (unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)) h1
  simp only [List.append_nil] at hp
  have hlen_body : (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤
      ((unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).drop (n + 1)).length := by
    simp [unary_length]
  obtain ⟨litSign', hcb⟩ := parseCanonStep_cnf_body cnf (List.replicate n true) [] [false]
    ((unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).drop (n + 1)) hlen_body
  have hcb' :
      ((unary n ++ encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf)).drop (n + 1)).foldl
        (fun acc _ => parseCanonStep acc)
        (mkParseAcc (unary 1) (encodeBody (PigeonholeTreeResolution.CNF.toFormula cnf))
          (List.replicate n true) [] [] [false] []) =
      mkParseAcc (unary 4) [] (List.replicate n true)
        (encodePairList ((cnf.map encodeClauseW).reverse ++ [])) [] litSign' [] := hcb
  rw [hp, hcb']
  simp only [mkParseAcc, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, List.isEmpty_nil,
    Bool.and_self, ↓reduceIte, List.append_nil, pairListReverseW_encode, List.reverse_reverse]
  rfl

/-- Computable `CorePolyTimeFn` canonical CNF recognizer backed by round-trip verification:
parses `nc := parseCanonCNFW x`, checks `checkRawCNFW`, and checks `encodeCanonicalFormulaW == x`. -/
def isAlgCanonCNFW (x : BWord) : Bool :=
  let nc := parseCanonCNFW x
  checkRawCNFW (fstWord nc) (sndWord nc) &&
    (encodeCanonicalFormulaW (fstWord nc) (sndWord nc) == x)

/-- `isAlgCanonCNFW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_isAlgCanonCNFW : CorePolyTimeFn (fun x => [isAlgCanonCNFW x]) := by
  let p_nc := core_parseCanonCNFW
  let p_nW := core_fst_of p_nc
  let p_cnfW := core_snd_of p_nc
  let p_raw := core_comp core_checkRawCNFW (core_pair p_nW p_cnfW)
  let p_enc := core_comp core_encodeCanonicalFormulaW (core_pair p_nW p_cnfW)
  exact (core_andW p_raw (core_eq p_enc core_id)).of_eq fun x => by
    dsimp only [isAlgCanonCNFW, p_raw, p_enc, p_nW, p_cnfW, p_nc]
    simp [fstWord_pairWord, sndWord_pairWord]

/-- Every canonical CNF encoding `encodeFormula cnf.toFormula` is accepted by `isAlgCanonCNFW`. -/
@[simp] theorem isAlgCanonCNFW_encodeCanonical {n : Nat} (cnf : CNF n) :
    isAlgCanonCNFW (encodeFormula cnf.toFormula) = true := by
  dsimp only [isAlgCanonCNFW]
  rw [parseCanonCNFW_encode, fstWord_pairWord, sndWord_pairWord]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩, encodeCanonicalFormulaW_eq cnf⟩

/-- Soundness of `isAlgCanonCNFW`: every accepted word `x` is the canonical formula encoding
`encodeFormula cnf.toFormula` of the exact `CNF n` decoded by `parseCanonCNFW x`. -/
theorem isAlgCanonCNFW_sound {x : BWord} (h : isAlgCanonCNFW x = true) :
    ∃ (n : Nat) (cnf : CNF n),
      x = encodeFormula cnf.toFormula ∧
      fstWord (parseCanonCNFW x) = unary n ∧
      sndWord (parseCanonCNFW x) = encodeCNFW cnf := by
  dsimp only [isAlgCanonCNFW] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp h.1
  refine ⟨n, cnf, ?_, hnW, hcnfW⟩
  have heq := h.2
  rw [hnW, hcnfW, encodeCanonicalFormulaW_eq] at heq
  exact heq.symm

/-- Computable `CorePolyTimeFn` well-formedness recognizer deciding `(decodeFormula x).isSome`. -/
def isWellFormedFormulaW (x : BWord) : Bool :=
  BinaryMachine.evaluate (runBoolBlock isWellFormedFormulaBlock) x
    (5000000 * (x.length + 1) ^ 3) == some true

private theorem isWellFormedFormulaW_eval (x : BWord) :
    BinaryMachine.evaluate (runBoolBlock isWellFormedFormulaBlock) x
      (5000000 * (x.length + 1) ^ 3) = some (decodeFormula x).isSome := by
  have hev := runBoolBlock_eval isWellFormedFormulaBlock_len_pos
    (x := x) (fuel := 4500 * (x.length + 10) ^ 3) (ans := (decodeFormula x).isSome)
    (fun hi => by
      obtain ⟨t, RF, ht, hex⟩ := isWellFormedFormulaBlock_exec hi x 0
      exact ⟨t, ([], none, RF), ht, hex⟩)
  have hle : 1 + (4500 * (x.length + 10) ^ 3 + 1) ≤ 5000000 * (x.length + 1) ^ 3 := by
    have hp3 := Nat.pow_le_pow_left (show x.length + 10 ≤ 10 * (x.length + 1) by omega) 3
    rw [Nat.mul_pow] at hp3
    have hm := Nat.mul_le_mul_left 4500 hp3
    rw [← Nat.mul_assoc] at hm
    have h1 : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow 3 (x.length + 1) (by omega)
    omega
  exact evaluate_mono_fuel hle hev

/-- `isWellFormedFormulaW x` agrees identically with `(decodeFormula x).isSome`. -/
@[simp] theorem isWellFormedFormulaW_eq (x : BWord) :
    isWellFormedFormulaW x = (decodeFormula x).isSome := by
  dsimp only [isWellFormedFormulaW]
  rw [isWellFormedFormulaW_eval]
  cases (decodeFormula x).isSome <;> rfl

/-- `isWellFormedFormulaW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_isWellFormedFormulaW : CorePolyTimeFn (fun x => [isWellFormedFormulaW x]) := by
  have htot : ∀ z : BWord, ∃ b : Bool,
      BinaryMachine.evaluate (runBoolBlock isWellFormedFormulaBlock) z
        (5000000 * (z.length + 1) ^ 3) = some b :=
    fun z => ⟨(decodeFormula z).isSome, isWellFormedFormulaW_eval z⟩
  exact (core_runTotalBMProgBool htot core_id).of_eq fun x => by
    dsimp only [isWellFormedFormulaW]
    rw [isWellFormedFormulaW_eval]
    cases (decodeFormula x).isSome <;> rfl

/-! ## Section 2: Multilinear `𝔽₂` Polynomial Word Codec, `mlRep`, and Parity Identity Testing -/

private theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem zmod2_ne_zero_eq_one {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

private theorem zmod2_pow_pos (a : ZMod 2) {k : Nat} (hk : k ≠ 0) : a ^ k = a := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ m =>
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      rcases ha with rfl | rfl <;> simp

private theorem zmod2_poly_add_self {σ : Type*} (p : MvPolynomial σ (ZMod 2)) : p + p = 0 := by
  have h11 : (1 : MvPolynomial σ (ZMod 2)) + 1 = 0 := by
    change MvPolynomial.C (1 : ZMod 2) + MvPolynomial.C 1 = 0
    rw [← MvPolynomial.C_add]
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, map_zero]
  calc
    p + p = (1 + 1) * p := by ring
    _ = 0 * p := by rw [h11]
    _ = 0 := zero_mul p

private theorem zmod2_poly_neg {σ : Type*} (p : MvPolynomial σ (ZMod 2)) : -p = p :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_poly_add_self p)

private theorem zmod2_poly_sub {σ : Type*} (p q : MvPolynomial σ (ZMod 2)) : p - q = p + q := by
  rw [sub_eq_add_neg, zmod2_poly_neg]

private theorem zmod2_poly_eq_iff_add_eq_zero {σ : Type*} (p q : MvPolynomial σ (ZMod 2)) :
    p = q ↔ p + q = 0 := by
  constructor
  · rintro rfl
    exact zmod2_poly_add_self p
  · intro h
    calc
      p = p + (p + q) := by rw [h, add_zero]
      _ = (p + p) + q := by rw [add_assoc]
      _ = q := by rw [zmod2_poly_add_self, zero_add]

/-- Multilinear `{0, 1}` exponent vector associated with a variable subset `S : Finset (Fin m)`. -/
noncomputable def setExp {m : Nat} (S : Finset (Fin m)) : Fin m →₀ Nat :=
  ∑ i ∈ S, Finsupp.single i 1

/-- Pointwise lookup formula for `setExp S`. -/
@[simp] theorem setExp_apply {m : Nat} (S : Finset (Fin m)) (i : Fin m) :
    setExp S i = if i ∈ S then 1 else 0 := by
  simp [setExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The support of `setExp S` is `S`. -/
@[simp] theorem support_setExp {m : Nat} (S : Finset (Fin m)) :
    (setExp S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff]

/-- Empty-subset exponent vector is `0`. -/
@[simp] theorem setExp_empty {m : Nat} :
    setExp (∅ : Finset (Fin m)) = 0 := by
  ext i
  simp

/-- Singleton-subset exponent vector is `Finsupp.single v 1`. -/
@[simp] theorem setExp_singleton {m : Nat} (v : Fin m) :
    setExp ({v} : Finset (Fin m)) = Finsupp.single v 1 := by
  simp [setExp]

/-- `setExp` is injective on variable subsets `Finset (Fin m)`. -/
theorem setExp_inj {m : Nat} {S₁ S₂ : Finset (Fin m)} (h : setExp S₁ = setExp S₂) :
    S₁ = S₂ := by
  rw [← support_setExp S₁, h, support_setExp]

/-- `monomial (setExp S) 1` equals the multilinear variable product `∏ i ∈ S, X i`. -/
theorem monomial_setExp_eq_prod {m : Nat} (S : Finset (Fin m)) :
    (MvPolynomial.monomial (setExp S) (1 : ZMod 2)) =
      ∏ i ∈ S, MvPolynomial.X i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
      have hexp : setExp (insert v T) = Finsupp.single v 1 + setExp T := by
        simp [setExp, Finset.sum_insert hv]
      rw [Finset.prod_insert hv, ← ih, hexp]
      have h1 : (1 : ZMod 2) = 1 * 1 := by ring
      conv_lhs => rw [h1]
      rw [← MvPolynomial.monomial_mul_monomial, MvPolynomial.X]

/-- Multilinear canonical representative of `p : MvPolynomial (Fin m) (ZMod 2)` modulo Boolean
squares `X i ^ 2 - X i`, replacing every exponent `d` with `setExp d.support`. -/
noncomputable def mlRep {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    MvPolynomial (Fin m) (ZMod 2) :=
  ∑ d ∈ p.support, MvPolynomial.monomial (setExp d.support) (p.coeff d)

private theorem mlRep_eq_sum_of_subset {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2))
    {T : Finset (Fin m →₀ Nat)} (hT : p.support ⊆ T) :
    mlRep p = ∑ d ∈ T, MvPolynomial.monomial (setExp d.support) (p.coeff d) := by
  dsimp only [mlRep]
  refine Finset.sum_subset hT fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.monomial_zero]

/-- `mlRep 0 = 0`. -/
@[simp] theorem mlRep_zero {m : Nat} :
    mlRep (0 : MvPolynomial (Fin m) (ZMod 2)) = 0 := by
  simp [mlRep]

/-- `mlRep` on a single monomial replaces `d` by `setExp d.support`. -/
@[simp] theorem mlRep_monomial {m : Nat} (d : Fin m →₀ Nat) (a : ZMod 2) :
    mlRep (MvPolynomial.monomial d a) = MvPolynomial.monomial (setExp d.support) a := by
  classical
  have hsub : (MvPolynomial.monomial d a).support ⊆ {d} := MvPolynomial.support_monomial_subset
  rw [mlRep_eq_sum_of_subset (MvPolynomial.monomial d a) hsub, Finset.sum_singleton]
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte]

/-- `mlRep` is additive on `MvPolynomial (Fin m) (ZMod 2)`. -/
@[simp] theorem mlRep_add {m : Nat} (p q : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (p + q) = mlRep p + mlRep q := by
  classical
  let T := p.support ∪ q.support
  rw [mlRep_eq_sum_of_subset (p + q) (le_trans MvPolynomial.support_add (le_refl T)),
    mlRep_eq_sum_of_subset p Finset.subset_union_left,
    mlRep_eq_sum_of_subset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hc : (p + q).coeff d = p.coeff d + q.coeff d := rfl
  rw [hc, map_add]

/-- `mlRep` preserves subtraction over `ZMod 2`. -/
@[simp] theorem mlRep_sub {m : Nat} (p q : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (p - q) = mlRep p - mlRep q := by
  rw [zmod2_poly_sub, zmod2_poly_sub, mlRep_add]

/-- `mlRep 1 = 1`. -/
@[simp] theorem mlRep_one {m : Nat} :
    mlRep (1 : MvPolynomial (Fin m) (ZMod 2)) = 1 := by
  change mlRep (MvPolynomial.monomial 0 (1 : ZMod 2)) = MvPolynomial.monomial 0 1
  rw [mlRep_monomial, Finsupp.support_zero, setExp_empty]

/-- `mlRep (C c) = C c`. -/
@[simp] theorem mlRep_C {m : Nat} (c : ZMod 2) :
    mlRep (MvPolynomial.C c : MvPolynomial (Fin m) (ZMod 2)) = MvPolynomial.C c := by
  change mlRep (MvPolynomial.monomial 0 c) = MvPolynomial.monomial 0 c
  rw [mlRep_monomial, Finsupp.support_zero, setExp_empty]

/-- `mlRep` preserves scalar multiplication `C c * p`. -/
@[simp] theorem mlRep_C_mul {m : Nat} (c : ZMod 2) (p : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (MvPolynomial.C c * p) = MvPolynomial.C c * mlRep p := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl <;> simp

private theorem support_single_pos {m : Nat} (v : Fin m) {k : Nat} (hk : k ≠ 0) :
    (Finsupp.single v k).support = {v} := by
  ext i
  by_cases h : i = v
  · subst h
    simp [hk]
  · simp [h, Finsupp.mem_support_iff]

/-- `mlRep (X v) = X v`. -/
@[simp] theorem mlRep_X {m : Nat} (v : Fin m) :
    mlRep (MvPolynomial.X v : MvPolynomial (Fin m) (ZMod 2)) = MvPolynomial.X v := by
  change mlRep (MvPolynomial.monomial (Finsupp.single v 1) 1) =
    MvPolynomial.monomial (Finsupp.single v 1) 1
  rw [mlRep_monomial, support_single_pos v one_ne_zero, setExp_singleton]

/-- Every Boolean square axiom `X v ^ 2 - X v` maps to `0` under `mlRep`. -/
@[simp] theorem mlRep_boolAx {m : Nat} (v : Fin m) :
    mlRep ((MvPolynomial.X v : MvPolynomial (Fin m) (ZMod 2)) ^ 2 - MvPolynomial.X v) = 0 := by
  have hsq : (MvPolynomial.X v : MvPolynomial (Fin m) (ZMod 2)) ^ 2 =
      MvPolynomial.monomial (Finsupp.single v 2) 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add, one_mul]
  rw [mlRep_sub, hsq, mlRep_monomial, support_single_pos v (by decide : (2 : Nat) ≠ 0),
    setExp_singleton, mlRep_X]
  change MvPolynomial.X v - MvPolynomial.X v = 0
  exact sub_self _

/-- Support of `mlRep p` is contained in the image of `p.support` under `d ↦ setExp d.support`. -/
theorem support_mlRep_subset {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    (mlRep p).support ⊆ p.support.image (fun d => setExp d.support) := by
  intro e he
  rw [MvPolynomial.mem_support_iff] at he
  dsimp only [mlRep] at he
  rw [MvPolynomial.coeff_sum] at he
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hdeq
  · exact Finset.mem_image.mpr ⟨d, hd, hdeq⟩
  · exact False.elim (hne rfl)

/-- Multilinearization `mlRep` never increases monomial count: `polySize (mlRep p) ≤ polySize p`. -/
theorem polySize_mlRep_le {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    polySize (mlRep p) ≤ polySize p :=
  le_trans (Finset.card_le_card (support_mlRep_subset p)) Finset.card_image_le

/-- Every exponent in `(mlRep p).support` equals `setExp e.support` with coefficient `1`. -/
theorem mem_support_mlRep {m : Nat} {p : MvPolynomial (Fin m) (ZMod 2)} {e : Fin m →₀ Nat}
    (he : e ∈ (mlRep p).support) :
    e = setExp e.support ∧ (mlRep p).coeff e = 1 := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (support_mlRep_subset p he)
  refine ⟨by rw [support_setExp], ?_⟩
  exact zmod2_ne_zero_eq_one (MvPolynomial.mem_support_iff.mp he)

/-- `mlRep` is idempotent: `mlRep (mlRep p) = mlRep p`. -/
@[simp] theorem mlRep_idem {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (mlRep p) = mlRep p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [mlRep_monomial, mlRep_monomial, support_setExp]
  | add p q ihp ihq =>
      rw [mlRep_add, mlRep_add, ihp, ihq]

private theorem support_single_add_nat {m : Nat} (v : Fin m) (d : Fin m →₀ Nat) :
    (Finsupp.single v 1 + d).support = insert v d.support := by
  ext i
  by_cases h : i = v
  · subst h
    simp [Finsupp.mem_support_iff]
  · simp [h, Finsupp.mem_support_iff]

/-- Multiplying by `X v` commutes with `mlRep`: `mlRep (X v * p) = mlRep (X v * mlRep p)`. -/
theorem mlRep_mul_X {m : Nat} (v : Fin m) (p : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (MvPolynomial.X v * p) = mlRep (MvPolynomial.X v * mlRep p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      by_cases ha : a = 0
      · subst ha
        simp
      · have hm1 : MvPolynomial.X v * MvPolynomial.monomial d a =
            MvPolynomial.monomial (Finsupp.single v 1 + d) a := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hm2 : MvPolynomial.X v * MvPolynomial.monomial (setExp d.support) a =
            MvPolynomial.monomial (Finsupp.single v 1 + setExp d.support) a := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [mlRep_monomial, hm1, hm2, mlRep_monomial, mlRep_monomial,
          support_single_add_nat, support_single_add_nat, support_setExp]
  | add p q ihp ihq =>
      rw [mul_add, mlRep_add, mlRep_add, mul_add, mlRep_add, ihp, ihq]

private theorem X_pow_eq_monomial_single {m : Nat} (v : Fin m) :
    ∀ r : Nat, (MvPolynomial.X v : MvPolynomial (Fin m) (ZMod 2)) ^ r =
      MvPolynomial.monomial (Finsupp.single v r) 1
  | 0 => by
      rw [pow_zero, Finsupp.single_zero]
      rfl
  | r + 1 => by
      rw [pow_succ, X_pow_eq_monomial_single v r, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add, one_mul]

private theorem mlRep_sq_mul {m : Nat} (v : Fin m) (p : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (MvPolynomial.X v ^ 2 * p) = mlRep (MvPolynomial.X v * p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      by_cases ha : a = 0
      · subst ha; simp
      · have hm2 : MvPolynomial.X v ^ 2 * MvPolynomial.monomial d a =
            MvPolynomial.monomial (Finsupp.single v 2 + d) a := by
          rw [X_pow_eq_monomial_single v 2, MvPolynomial.monomial_mul_monomial, one_mul]
        have hm1 : MvPolynomial.X v * MvPolynomial.monomial d a =
            MvPolynomial.monomial (Finsupp.single v 1 + d) a := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hs2 : (Finsupp.single v 2 + d).support = insert v d.support := by
          ext i
          by_cases h : i = v
          · subst h; simp
          · simp [h, Finsupp.mem_support_iff]
        rw [hm2, hm1, mlRep_monomial, mlRep_monomial, hs2, support_single_add_nat]
  | add p q ihp ihq =>
      rw [mul_add, mlRep_add, mul_add, mlRep_add, ihp, ihq]

private theorem mlRep_monomial_mul {m : Nat} (d : Fin m →₀ Nat) (a : ZMod 2)
    (q : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (MvPolynomial.monomial d a * q) =
      mlRep (MvPolynomial.monomial (setExp d.support) a * mlRep q) := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  rcases ha with rfl | rfl
  · simp
  · induction d using Finsupp.induction with
    | zero =>
        change mlRep (1 * q) =
          mlRep (MvPolynomial.monomial (setExp (0 : Fin m →₀ Nat).support) 1 * mlRep q)
        rw [Finsupp.support_zero, setExp_empty]
        change mlRep (1 * q) = mlRep (1 * mlRep q)
        rw [one_mul, one_mul, mlRep_idem]
    | @single_add v k d' hvd hk ih =>
        have hk_mon : MvPolynomial.monomial (Finsupp.single v k + d') (1 : ZMod 2) =
            MvPolynomial.X v ^ k * MvPolynomial.monomial d' 1 := by
          rw [X_pow_eq_monomial_single v k, MvPolynomial.monomial_mul_monomial, one_mul]
        have hpow_red : ∀ (r : Nat) (_hr : r ≠ 0) (u : MvPolynomial (Fin m) (ZMod 2)),
            mlRep (MvPolynomial.X v ^ r * u) = mlRep (MvPolynomial.X v * mlRep u) := by
          intro r hr u
          cases r with
          | zero => exact False.elim (hr rfl)
          | succ s =>
              induction s generalizing u with
              | zero =>
                  rw [pow_one, mlRep_mul_X]
              | succ t iht =>
                  rw [pow_succ', mul_assoc, mlRep_mul_X,
                    iht u (Nat.succ_ne_zero t),
                    ← mlRep_mul_X, ← mul_assoc, ← sq, mlRep_sq_mul]
        have hsupp : (Finsupp.single v k + d').support = insert v d'.support := by
          ext i
          by_cases h : i = v
          · subst h
            simp [hk]
          · simp [h, Finsupp.mem_support_iff]
        rw [hk_mon, mul_assoc, hpow_red k hk, ih, ← mlRep_mul_X, ← mul_assoc,
          MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hsupp]
        have hexp_eq : Finsupp.single v 1 + setExp d'.support = setExp (insert v d'.support) := by
          ext i
          by_cases h : i = v
          · subst h
            simp [hvd]
          · simp [h, eq_comm]
        rw [hexp_eq]

/-- Product compatibility of `mlRep`: `mlRep (p * q) = mlRep (mlRep p * mlRep q)`. -/
theorem mlRep_mul {m : Nat} (p q : MvPolynomial (Fin m) (ZMod 2)) :
    mlRep (p * q) = mlRep (mlRep p * mlRep q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [mlRep_monomial, mlRep_monomial_mul]
  | add p₁ p₂ ih₁ ih₂ =>
      rw [add_mul, mlRep_add, mlRep_add, add_mul, mlRep_add, ih₁, ih₂]

/-- Evaluating `mlRep p` at ANY point `x : Fin m → ZMod 2` equals `MvPolynomial.eval x p`
because every element of `ZMod 2` satisfies `y ^ k = y` for `k ≥ 1`. -/
@[simp] theorem eval_mlRep {m : Nat} (x : Fin m → ZMod 2)
    (p : MvPolynomial (Fin m) (ZMod 2)) :
    MvPolynomial.eval x (mlRep p) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [mlRep_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      congr 1
      simp only [Finsupp.prod, support_setExp]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [setExp_apply, hi, ↓reduceIte, pow_one]
      exact (zmod2_pow_pos (x i) (Finsupp.mem_support_iff.mp hi)).symm
  | add p q ihp ihq =>
      simp [ihp, ihq]

private theorem strictMono_list_unique {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (· < ·) →
      l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | a :: _, [], _, _, hmem => False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
  | a :: r₁, b :: r₂, h₁, h₂, hmem => by
      obtain ⟨ha₁, hr₁⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb₂, hr₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have h_ab := List.mem_cons.mp ((hmem a).mp List.mem_cons_self)
        have h_ba := List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)
        rcases h_ab with rfl | ha_in
        · rfl
        · rcases h_ba with hba | hb_in
          · exact hba.symm
          · exact False.elim (lt_asymm (hb₂ a ha_in) (ha₁ b hb_in))
      subst hab
      congr 1
      refine strictMono_list_unique hr₁ hr₂ fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := ne_of_gt (ha₁ x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := ne_of_gt (hb₂ x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

private theorem algFinRange_pairwise_lt (m : Nat) :
    (List.finRange m).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by simpa using hij

/-- Canonical sorted unary-list encoding of a multilinear monomial `S : Finset (Fin m)`. -/
def encodeF2Mono {m : Nat} (S : Finset (Fin m)) : BWord :=
  encodePairList (((List.finRange m).filter (· ∈ S)).map (fun v => unary v.val))

/-- Length bound for `encodeF2Mono S`: at most `4 * (m + 1) ^ 2`. -/
theorem encodeF2Mono_length_le {m : Nat} (S : Finset (Fin m)) :
    (encodeF2Mono S).length ≤ 4 * (m + 1) ^ 2 := by
  dsimp only [encodeF2Mono]
  set vs := (List.finRange m).filter (· ∈ S)
  have hvs_len : vs.length ≤ m := by
    calc
      vs.length ≤ (List.finRange m).length := List.length_filter_le _ _
      _ = m := List.length_finRange
  have hsum : ((vs.map fun v => unary v.val).map List.length).sum ≤ vs.length * m := by
    have hall : ∀ x ∈ (vs.map fun v => unary v.val).map List.length, x ≤ m := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨w, ⟨v, _, rfl⟩, rfl⟩ := hx
      rw [unary_length]
      exact v.isLt
    calc
      ((vs.map fun v => unary v.val).map List.length).sum
        ≤ ((vs.map fun v => unary v.val).map List.length).length * m :=
            List.sum_le_length_nsmul _ m hall
      _ = vs.length * m := by simp
  have henc := encodePairList_length_le (vs.map fun v => unary v.val)
  simp only [List.length_map] at henc
  have hvm : vs.length * m ≤ m * m := Nat.mul_le_mul_right m hvs_len
  have hsq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  omega

/-- Extract the underlying variable subset `Finset (Fin m)` from a monomial word `monoW`. -/
def decodeF2MonoSet (m : Nat) (monoW : BWord) : Finset (Fin m) :=
  Finset.univ.filter (fun v : Fin m => unary v.val ∈ (decodePairList monoW).getD [])

/-- Exact round-trip `decodeF2MonoSet m (encodeF2Mono S) = S`. -/
@[simp] theorem decodeF2MonoSet_encodeF2Mono {m : Nat} (S : Finset (Fin m)) :
    decodeF2MonoSet m (encodeF2Mono S) = S := by
  ext v
  simp only [decodeF2MonoSet, encodeF2Mono, decodePairList_encode, Option.getD_some,
    Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, heq⟩
    have huv : u = v := Fin.ext (unary_inj heq)
    subst huv
    exact hu
  · intro hv
    exact ⟨v, hv, rfl⟩

private def checkMonoStep (vW st mW : BWord) : BWord :=
  let ok := fstWord st == [true]
  let lastW := sndWord st
  let vOk := isUnaryWordBool vW && isUnaryWordBool mW && decide (vW.length < mW.length)
  let ordOk := lastW.isEmpty ||
    (isUnaryWordBool lastW && isUnaryWordBool vW && decide (lastW.length < vW.length))
  if ok && vOk && ordOk then pairWord [true] vW else pairWord [false] []

/-- Computable `CorePolyTimeFn` checker verifying that `monoW` is a strictly sorted unary variable
list over `mW = unary m`. -/
def checkMonoW (mW monoW : BWord) : Bool :=
  decide (decodePairList monoW |>.isSome) &&
    (fstWord (pairListStateFoldl checkMonoStep monoW (pairWord [true] []) mW) == [true])

/-- `checkMonoW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_checkMonoW {fm fmono : BWord → BWord}
    (hm : CorePolyTimeFn fm) (hmono : CorePolyTimeFn fmono) :
    CorePolyTimeFn (fun u => [checkMonoW (fm u) (fmono u)]) := by
  have hstep : CorePolyTimeFn
      (fun p => checkMonoStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_vW := core_fst
    let p_st := core_fst_of core_snd
    let p_mW := core_snd_of core_snd
    let p_ok := core_eq (core_fst_of p_st) (core_const [true])
    let p_lastW := core_snd_of p_st
    let p_vOk := core_unaryLT_of p_vW p_mW
    let p_ordLt := core_unaryLT_of p_lastW p_vW
    have p_ordOk : CorePolyTimeFn (fun x =>
        [(sndWord (fstWord (sndWord x))).isEmpty ||
          (isUnaryWordBool (sndWord (fstWord (sndWord x))) &&
            isUnaryWordBool (fstWord x) &&
            decide ((sndWord (fstWord (sndWord x))).length < (fstWord x).length))]) :=
      (core_ite (core_isNil_of p_lastW) (core_const [true]) p_ordLt).of_eq fun x => by
        cases (sndWord (fstWord (sndWord x))) <;> rfl
    let p_all := core_andW (core_andW p_ok p_vOk) p_ordOk
    refine (core_ite p_all (core_pair (core_const [true]) p_vW)
      (core_const (pairWord [false] []))).of_eq fun p => ?_
    let b1 := fstWord (fstWord (sndWord p)) == [true]
    let b2 := isUnaryWordBool (fstWord p) && isUnaryWordBool (sndWord (sndWord p)) &&
      decide ((fstWord p).length < (sndWord (sndWord p)).length)
    let b3 := (sndWord (fstWord (sndWord p))).isEmpty ||
      (isUnaryWordBool (sndWord (fstWord (sndWord p))) &&
        isUnaryWordBool (fstWord p) &&
        decide ((sndWord (fstWord (sndWord p))).length < (fstWord p).length))
    change (if ([b1 && b2 && b3].head? == some true) = true then pairWord [true] (fstWord p)
      else pairWord [false] []) =
      if (b1 && b2 && b3) = true then pairWord [true] (fstWord p) else pairWord [false] []
    cases (b1 && b2 && b3) <;> rfl
  obtain ⟨Cm, Dm, hCm⟩ := core_out_len_bound hmono
  have hfold := core_pairListStateFoldl hmono (core_const (pairWord [true] []))
    (itemStep := fun item st u => checkMonoStep item st (fm u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hm (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st _ => ∃ b lastW, st = pairWord [b] lastW ∧ lastW.length ≤ (fmono u).length)
    (Cm + 6) Dm
    (fun _ => ⟨true, [], rfl, Nat.zero_le _⟩)
    (fun u st _ _ ⟨b, lastW, hst, hll⟩ => by
      subst hst
      rw [pairWord_length]
      simp only [List.length_singleton]
      have h1 : 1 ≤ (u.length + 1) ^ Dm := Nat.pow_pos (Nat.succ_pos _)
      have hc := hCm u
      rw [Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt hrem ⟨_, _, _, _⟩ => by
      dsimp only [checkMonoStep]
      split_ifs
      · exact ⟨true, item, rfl, by omega⟩
      · exact ⟨false, [], rfl, Nat.zero_le _⟩)
  have hfold' : CorePolyTimeFn (fun u =>
      pairListStateFoldl checkMonoStep (fmono u) (pairWord [true] []) (fm u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_andW (core_isPairList_of hmono)
    (core_eq (core_fst_of hfold') (core_const [true]))).of_eq fun _ => rfl

private theorem checkMonoStep_foldl_false (mW : BWord) (ws : List BWord) :
    ws.foldl (fun st item => checkMonoStep item st mW) (pairWord [false] []) =
      pairWord [false] [] := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
      have hs : checkMonoStep w (pairWord [false] []) mW = pairWord [false] [] := by
        simp [checkMonoStep, fstWord_pairWord, sndWord_pairWord]
      rw [List.foldl_cons, hs, ih]

private def optVarW {m : Nat} : Option (Fin m) → BWord
  | none => []
  | some l => unary l.val

private theorem checkMonoStep_foldl_valid {m : Nat} :
    ∀ (vs : List (Fin m)) (lastOpt : Option (Fin m)),
      vs.Pairwise (· < ·) →
      (∀ l, lastOpt = some l → ∀ v ∈ vs, l < v) →
      (vs.map fun v => unary v.val).foldl
        (fun st item => checkMonoStep item st (unary m))
        (pairWord [true] (optVarW lastOpt)) =
      pairWord [true]
        (match vs.getLast? with
         | none => optVarW lastOpt
         | some z => unary z.val)
  | [], lastOpt, _, _ => by simp
  | v :: rest, lastOpt, hpw, hlo => by
      obtain ⟨hvr, hrest⟩ := List.pairwise_cons.mp hpw
      have hvU : isUnaryWordBool (unary v.val) = true := (isUnaryWordBool_iff _).mpr ⟨v.val, rfl⟩
      have hmU : isUnaryWordBool (unary m) = true := (isUnaryWordBool_iff _).mpr ⟨m, rfl⟩
      have hstep : checkMonoStep (unary v.val)
          (pairWord [true] (optVarW lastOpt))
          (unary m) = pairWord [true] (unary v.val) := by
        cases lastOpt with
        | none =>
            simp only [optVarW, checkMonoStep, fstWord_pairWord, sndWord_pairWord,
              beq_self_eq_true, hvU, hmU, unary_length, Nat.add_lt_add_iff_right,
              decide_eq_true v.isLt, List.isEmpty_nil, Bool.true_or, Bool.and_self, ↓reduceIte]
        | some l =>
            have hlU : isUnaryWordBool (unary l.val) = true :=
              (isUnaryWordBool_iff _).mpr ⟨l.val, rfl⟩
            have hlv : l.val < v.val := hlo l rfl v List.mem_cons_self
            simp only [optVarW, checkMonoStep, fstWord_pairWord, sndWord_pairWord,
              beq_self_eq_true, hvU, hmU, hlU, unary_length, Nat.add_lt_add_iff_right,
              decide_eq_true v.isLt, decide_eq_true hlv, Bool.or_true, Bool.and_self, ↓reduceIte]
      have ih := checkMonoStep_foldl_valid rest (some v) hrest
        (fun l hl u hu => by injection hl with hlv; subst hlv; exact hvr u hu)
      dsimp only [optVarW] at ih
      rw [List.map_cons, List.foldl_cons, hstep, ih]
      cases rest <;> rfl

private theorem checkMonoStep_foldl_sound {m : Nat} :
    ∀ (ws : List BWord) (lastOpt : Option (Fin m)),
      fstWord (ws.foldl (fun st item => checkMonoStep item st (unary m))
        (pairWord [true] (match lastOpt with | none => [] | some l => unary l.val))) = [true] →
      ∃ vs : List (Fin m),
        ws = vs.map (fun v => unary v.val) ∧
        vs.Pairwise (· < ·) ∧
        (∀ l, lastOpt = some l → ∀ v ∈ vs, l < v)
  | [], _, _ => ⟨[], rfl, List.Pairwise.nil, fun _ _ _ hv => False.elim (List.not_mem_nil hv)⟩
  | w :: rest, lastOpt, hok => by
      let prevW := match lastOpt with | none => ([] : BWord) | some l => unary l.val
      have hhead : checkMonoStep w (pairWord [true] prevW) (unary m) =
          if (isUnaryWordBool w && isUnaryWordBool (unary m) &&
                decide (w.length < (unary m).length)) &&
              (prevW.isEmpty ||
                (isUnaryWordBool prevW && isUnaryWordBool w &&
                  decide (prevW.length < w.length))) then
            pairWord [true] w
          else pairWord [false] [] := by
        dsimp only [checkMonoStep]
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, Bool.true_and]
      change fstWord ((w :: rest).foldl (fun st item => checkMonoStep item st (unary m))
        (pairWord [true] prevW)) = [true] at hok
      rw [List.foldl_cons, hhead] at hok
      split_ifs at hok with hcond
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hwU, _⟩, hwLt⟩, hord⟩ := hcond
        obtain ⟨k, rfl⟩ := (isUnaryWordBool_iff w).mp hwU
        have hkm : k < m := by simp [unary_length] at hwLt; omega
        let v : Fin m := ⟨k, hkm⟩
        have hlo_v : ∀ l, lastOpt = some l → l < v := by
          intro l hl
          subst hl
          dsimp only [prevW] at hord
          rcases hord with hemp | ⟨⟨_, _⟩, hlt⟩
          · simp [unary] at hemp
          · simp [unary_length] at hlt
            exact Fin.mk_lt_mk.mpr (by omega)
        have hstep_st : pairWord [true] (unary k) =
            pairWord [true] (match some v with | none => [] | some z => unary z.val) := rfl
        rw [hstep_st] at hok
        obtain ⟨vs', hws', hpw', hgt⟩ := checkMonoStep_foldl_sound rest (some v) hok
        refine ⟨v :: vs', by simp [v, hws'], List.pairwise_cons.mpr ⟨hgt v rfl, hpw'⟩, ?_⟩
        intro l hl u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hlo_v l hl
        · exact lt_trans (hlo_v l hl) (hgt v rfl u hu')
      · rw [checkMonoStep_foldl_false, fstWord_pairWord] at hok
        simp at hok

/-- Exact characterization of `checkMonoW (unary m) monoW`: valid iff `monoW = encodeF2Mono S`
for a unique variable subset `S = decodeF2MonoSet m monoW`. -/
theorem checkMonoW_iff (m : Nat) (monoW : BWord) :
    checkMonoW (unary m) monoW = true ↔
      ∃ S : Finset (Fin m), monoW = encodeF2Mono S := by
  constructor
  · intro h
    dsimp only [checkMonoW] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases hd : decodePairList monoW with _ | ws
    · rw [hd] at h; simp at h
    · have hm_eq := decodePairList_sound hd
      rw [hm_eq, pairListStateFoldl_encode] at h
      obtain ⟨vs, hws, hpw, _⟩ := checkMonoStep_foldl_sound ws none h.2
      classical
      let S := vs.toFinset
      have hvs_eq : vs = (List.finRange m).filter (· ∈ S) := by
        refine strictMono_list_unique hpw ((algFinRange_pairwise_lt m).filter _) fun x => ?_
        simp [S]
      refine ⟨S, ?_⟩
      rw [hm_eq, hws, hvs_eq]
      rfl
  · rintro ⟨S, rfl⟩
    dsimp only [checkMonoW, encodeF2Mono]
    rw [decodePairList_encode, pairListStateFoldl_encode]
    have hpw : ((List.finRange m).filter (· ∈ S)).Pairwise (· < ·) :=
      (algFinRange_pairwise_lt m).filter _
    have hfold := checkMonoStep_foldl_valid ((List.finRange m).filter (· ∈ S)) none hpw
      (fun _ h => by cases h)
    dsimp only [optVarW] at hfold
    rw [hfold]
    simp [fstWord_pairWord]

/-- Canonical form of any accepted monomial word: `monoW = encodeF2Mono (decodeF2MonoSet m monoW)`. -/
theorem checkMonoW_eq_encodeF2Mono {m : Nat} {monoW : BWord}
    (h : checkMonoW (unary m) monoW = true) :
    monoW = encodeF2Mono (decodeF2MonoSet m monoW) := by
  obtain ⟨S, rfl⟩ := (checkMonoW_iff m monoW).mp h
  rw [decodeF2MonoSet_encodeF2Mono]

/-- `encodeF2Mono S` is always accepted by `checkMonoW (unary m)`. -/
@[simp] theorem checkMonoW_encodeF2Mono {m : Nat} (S : Finset (Fin m)) :
    checkMonoW (unary m) (encodeF2Mono S) = true :=
  (checkMonoW_iff m _).mpr ⟨S, rfl⟩

/-- Computable `CorePolyTimeFn` checker verifying that `pW` is a pair-list of valid sorted
monomial words over `mW = unary m`. -/
def checkPolyW (mW pW : BWord) : Bool :=
  decide (decodePairList pW |>.isSome) &&
    (pairListStateFoldl
      (fun monoW st mW => if st == [true] && checkMonoW mW monoW then [true] else [false])
      pW [true] mW == [true])

/-- `checkPolyW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_checkPolyW {fm fp : BWord → BWord}
    (hm : CorePolyTimeFn fm) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun u => [checkPolyW (fm u) (fp u)]) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun monoW st mW => if st == [true] && checkMonoW mW monoW then [true] else [false]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_mono := core_fst
    let p_st := core_fst_of core_snd
    let p_mW := core_snd_of core_snd
    let p_cond := core_andW (core_eq p_st (core_const [true])) (core_checkMonoW p_mW p_mono)
    refine (core_ite p_cond (core_const [true]) (core_const [false])).of_eq fun q => ?_
    dsimp only [itemStep, p_cond, p_st, p_mono, p_mW]
    cases (fstWord (sndWord q) == [true]) <;>
    cases checkMonoW (sndWord (sndWord q)) (fstWord q) <;>
    rfl
  have hfold := core_pairListStateFoldl hp (core_const [true])
    (itemStep := fun item st u => itemStep item st (fm u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hm (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun _ st _ => st = [true] ∨ st = [false])
    2 0
    (fun _ => Or.inl rfl)
    (fun _ st _ _ h => by rcases h with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [itemStep]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl)
  have hfold' : CorePolyTimeFn (fun u => pairListStateFoldl itemStep (fp u) [true] (fm u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_andW (core_isPairList_of hp) (core_eq hfold' (core_const [true]))).of_eq fun _ => rfl

private theorem boolAllFold_eq (pred : BWord → Bool) (xs : List BWord) (init : Bool) :
    xs.foldl (fun st item => if st == [true] && pred item then [true] else [false]) [init] =
      [init && xs.all pred] := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x rest ih =>
      simp only [List.foldl_cons, List.all_cons]
      cases init
      · have h0 : (if ([false] == [true] && pred x) = true then [true] else [false]) =
            [false] := rfl
        rw [h0, ih false]
        rfl
      · cases hp : pred x
        · have h1 : (if ([true] == [true] && false) = true then [true] else [false]) =
              [false] := rfl
          rw [h1, ih false]
          rfl
        · have h2 : (if ([true] == [true] && true) = true then [true] else [false]) =
              [true] := rfl
          rw [h2, ih true]
          rfl

/-- Exact characterization of `checkPolyW (unary m) pW`. -/
theorem checkPolyW_iff (m : Nat) (pW : BWord) :
    checkPolyW (unary m) pW = true ↔
      ∃ monos : List BWord, pW = encodePairList monos ∧
        ∀ mw ∈ monos, checkMonoW (unary m) mw = true := by
  dsimp only [checkPolyW]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [decide_eq_true_eq] at h1
    rw [beq_iff_eq] at h2
    rcases hd : decodePairList pW with _ | monos
    · rw [hd] at h1; simp at h1
    · have hp_eq := decodePairList_sound hd
      rw [hp_eq, pairListStateFoldl_encode, boolAllFold_eq] at h2
      simp only [Bool.true_and, List.cons.injEq, and_true, List.all_eq_true] at h2
      exact ⟨monos, hp_eq, h2⟩
  · rintro ⟨monos, rfl, hall⟩
    rw [decodePairList_encode, pairListStateFoldl_encode, boolAllFold_eq]
    simp only [Option.isSome_some, decide_true, Bool.true_and, beq_iff_eq, List.cons.injEq,
      and_true, List.all_eq_true]
    exact hall

/-- Decode a polynomial word `pW` into `MvPolynomial (Fin m) (ZMod 2)` by summing the multilinear
monomials `monomial (setExp (decodeF2MonoSet m mw)) 1` over `mw` in `pW`. -/
noncomputable def decodeF2Poly (m : Nat) (pW : BWord) : MvPolynomial (Fin m) (ZMod 2) :=
  (((decodePairList pW).getD []).map fun mw =>
    MvPolynomial.monomial (setExp (decodeF2MonoSet m mw)) (1 : ZMod 2)).sum

/-- `decodeF2Poly m [] = 0`. -/
@[simp] theorem decodeF2Poly_nil (m : Nat) :
    decodeF2Poly m [] = 0 := by
  have hd : decodePairList [] = some [] := decodePairList_encode []
  simp [decodeF2Poly, hd]

/-- `decodeF2Poly m (encodePairList monos)` sums the decoded monomials of `monos`. -/
@[simp] theorem decodeF2Poly_encodePairList (m : Nat) (monos : List BWord) :
    decodeF2Poly m (encodePairList monos) =
      (monos.map fun mw =>
        MvPolynomial.monomial (setExp (decodeF2MonoSet m mw)) (1 : ZMod 2)).sum := by
  simp [decodeF2Poly]

/-- `decodeF2Poly m` converts `pairListConcatW` on valid polynomial words into addition `+`. -/
theorem decodeF2Poly_concat (m : Nat) (xs ys : List BWord) :
    decodeF2Poly m (pairListConcatW (encodePairList xs) (encodePairList ys)) =
      decodeF2Poly m (encodePairList xs) + decodeF2Poly m (encodePairList ys) := by
  rw [pairListConcatW_encode, decodeF2Poly_encodePairList, List.map_append, List.sum_append,
    decodeF2Poly_encodePairList, decodeF2Poly_encodePairList]

/-- Every polynomial produced by `decodeF2Poly` is already multilinear (`mlRep`-fixed). -/
@[simp] theorem mlRep_decodeF2Poly (m : Nat) (pW : BWord) :
    mlRep (decodeF2Poly m pW) = decodeF2Poly m pW := by
  dsimp only [decodeF2Poly]
  generalize ((decodePairList pW).getD []) = monos
  induction monos with
  | nil => simp
  | cons mw rest ih =>
      simp only [List.map_cons, List.sum_cons, mlRep_add, mlRep_monomial, support_setExp, ih]

/-- The monomial count `polySize (decodeF2Poly m pW)` never exceeds `pW.length`. -/
theorem polySize_decodeF2Poly_le (m : Nat) (pW : BWord) :
    polySize (decodeF2Poly m pW) ≤ pW.length := by
  let f : BWord → MvPolynomial (Fin m) (ZMod 2) :=
    fun mw => MvPolynomial.monomial (setExp (decodeF2MonoSet m mw)) (1 : ZMod 2)
  have hsum_le : ∀ ms : List BWord, polySize ((ms.map f).sum) ≤ ms.length := by
    intro ms
    induction ms with
    | nil => simp [polySize]
    | cons mw rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hadd : polySize (f mw + (rest.map f).sum) ≤
            polySize (f mw) + polySize ((rest.map f).sum) := by
          classical
          exact le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)
        have hm1 : polySize (f mw) ≤ 1 := by
          dsimp only [polySize, f]
          exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
        omega
  rcases hd : decodePairList pW with _ | ms
  · simp [decodeF2Poly, hd, polySize]
  · have hp_eq := decodePairList_sound hd
    have hlen := length_le_encodePairList ms
    rw [← hp_eq] at hlen
    dsimp only [decodeF2Poly]
    rw [hd, Option.getD_some]
    exact le_trans (hsum_le ms) hlen

/-- Canonical polynomial word encoding of `mlRep p` over `Fin m`. -/
noncomputable def encodeF2Poly {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) : BWord :=
  encodePairList ((mlRep p).support.toList.map (fun d => encodeF2Mono d.support))

/-- `encodeF2Poly p` is always accepted by `checkPolyW (unary m)`. -/
@[simp] theorem checkPolyW_encodeF2Poly {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    checkPolyW (unary m) (encodeF2Poly p) = true := by
  refine (checkPolyW_iff m _).mpr ⟨_, rfl, fun mw hmw => ?_⟩
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmw
  exact checkMonoW_encodeF2Mono d.support

/-- Decoding `encodeF2Poly p` recovers `mlRep p` identically. -/
@[simp] theorem decodeF2Poly_encodeF2Poly {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    decodeF2Poly m (encodeF2Poly p) = mlRep p := by
  dsimp only [encodeF2Poly]
  rw [decodeF2Poly_encodePairList, List.map_map]
  have hfun :
      ((fun mw => MvPolynomial.monomial (setExp (decodeF2MonoSet m mw)) (1 : ZMod 2)) ∘
        (fun d : Fin m →₀ Nat => encodeF2Mono d.support)) =
      fun d => MvPolynomial.monomial (setExp d.support) 1 := by
    funext d
    simp
  rw [hfun]
  have htl : (((mlRep p).support.toList.map
      fun d => MvPolynomial.monomial (setExp d.support) (1 : ZMod 2)).sum) =
      ∑ d ∈ (mlRep p).support, MvPolynomial.monomial (setExp d.support) (1 : ZMod 2) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [htl]
  conv_rhs => rw [(mlRep p).as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨he_eq, hc_eq⟩ := mem_support_mlRep he
  rw [← he_eq, hc_eq]

/-- Bit-length bound for `encodeF2Poly p`: at most `16 * (polySize p + 1) * (m + 1) ^ 2`. -/
theorem encodeF2Poly_length_le {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    (encodeF2Poly p).length ≤ 16 * (polySize p + 1) * (m + 1) ^ 2 := by
  dsimp only [encodeF2Poly]
  set xs := (mlRep p).support.toList.map (fun d => encodeF2Mono d.support)
  have hxs_len : xs.length ≤ polySize p := by
    simp only [xs, List.length_map, Finset.length_toList]
    exact polySize_mlRep_le p
  have hall : ∀ w ∈ xs.map List.length, w ≤ 4 * (m + 1) ^ 2 := by
    intro w hw
    simp only [xs, List.mem_map] at hw
    obtain ⟨mw, ⟨d, _, rfl⟩, rfl⟩ := hw
    exact encodeF2Mono_length_le d.support
  have hsum : (xs.map List.length).sum ≤ xs.length * (4 * (m + 1) ^ 2) := by
    calc
      (xs.map List.length).sum ≤ (xs.map List.length).length * (4 * (m + 1) ^ 2) :=
        List.sum_le_length_nsmul _ _ hall
      _ = xs.length * (4 * (m + 1) ^ 2) := by simp
  have henc := encodePairList_length_le xs
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos _)
  have hmul : xs.length * (4 * (m + 1) ^ 2) ≤ polySize p * (4 * (m + 1) ^ 2) :=
    Nat.mul_le_mul_right _ hxs_len
  have hxl : xs.length ≤ polySize p * (m + 1) ^ 2 := by
    calc
      xs.length ≤ polySize p * 1 := by omega
      _ ≤ polySize p * (m + 1) ^ 2 := Nat.mul_le_mul_left _ h1
  nlinarith

/-- Computable `CorePolyTimeFn` parity counter deciding whether `tgtW` occurs an even number of
times in `monosW`. -/
def evenCountInW (tgtW monosW : BWord) : Bool :=
  pairListStateFoldl
    (fun item st tgt => if item == tgt then [!(st.headD false)] else st)
    monosW [true] tgtW == [true]

private theorem core_evenCountInW {ftgt fms : BWord → BWord}
    (htgt : CorePolyTimeFn ftgt) (hms : CorePolyTimeFn fms) :
    CorePolyTimeFn (fun u => [evenCountInW (ftgt u) (fms u)]) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun item st tgt => if item == tgt then [!(st.headD false)] else st
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_item := core_fst
    let p_st := core_fst_of core_snd
    let p_tgt := core_snd_of core_snd
    let p_flip := core_ite (core_headBit_bool_of p_st) (core_const [false]) (core_const [true])
    refine (core_ite (core_eq p_item p_tgt) p_flip p_st).of_eq fun q => ?_
    dsimp only [itemStep, p_flip, p_item, p_st, p_tgt]
    cases (fstWord q == sndWord (sndWord q))
    · rfl
    · cases fstWord (sndWord q) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hfold := core_pairListStateFoldl hms (core_const [true])
    (itemStep := fun item st u => itemStep item st (ftgt u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp htgt (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun _ st _ => st = [true] ∨ st = [false])
    2 0
    (fun _ => Or.inl rfl)
    (fun _ st _ _ h => by rcases h with rfl | rfl <;> simp)
    (fun _ _ st _ _ _ _ h => by
      dsimp only [itemStep]
      rcases h with rfl | rfl <;> split_ifs <;> simp)
  have hfold' : CorePolyTimeFn (fun u => pairListStateFoldl itemStep (fms u) [true] (ftgt u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_eq hfold' (core_const [true])).of_eq fun _ => rfl

private theorem evenCountInW_encode (tgtW : BWord) (monos : List BWord) :
    evenCountInW tgtW (encodePairList monos) = decide (monos.count tgtW % 2 = 0) := by
  dsimp only [evenCountInW]
  rw [pairListStateFoldl_encode]
  suffices hgen : ∀ (xs : List BWord) (par : Bool),
      xs.foldl (fun st item => if item == tgtW then [!(st.headD false)] else st) [par] =
        [if xs.count tgtW % 2 = 0 then par else !par] by
    rw [hgen monos true]
    by_cases hev : monos.count tgtW % 2 = 0 <;> simp [hev]
  intro xs
  induction xs with
  | nil => intro par; simp
  | cons x rest ih =>
      intro par
      simp only [List.foldl_cons]
      by_cases hx : x = tgtW
      · subst hx
        simp only [beq_self_eq_true, ↓reduceIte, List.headD_cons, ih (!par), List.count_cons_self]
        rcases Nat.mod_two_eq_zero_or_one (rest.count x) with h0 | h1
        · have hmod : (rest.count x + 1) % 2 = 1 := by omega
          simp [h0, hmod]
        · have hmod : (rest.count x + 1) % 2 = 0 := by omega
          simp [h1, hmod]
      · have hxf : (x == tgtW) = false := beq_false_of_ne hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, ih par, List.count_cons_of_ne hx]

/-- Computable `CorePolyTimeFn` predicate checking that `monosW` is a valid pair-list in which
every occurring monomial word appears with even multiplicity. -/
def allEvenParityW (monosW : BWord) : Bool :=
  decide (decodePairList monosW |>.isSome) &&
    (pairListStateFoldl
      (fun item st msW => if st == [true] && evenCountInW item msW then [true] else [false])
      monosW [true] monosW == [true])

/-- `allEvenParityW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_allEvenParityW {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [allEvenParityW (f u)]) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun item st msW => if st == [true] && evenCountInW item msW then [true] else [false]
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_item := core_fst
    let p_st := core_fst_of core_snd
    let p_msW := core_snd_of core_snd
    let p_cond := core_andW (core_eq p_st (core_const [true])) (core_evenCountInW p_item p_msW)
    refine (core_ite p_cond (core_const [true]) (core_const [false])).of_eq fun q => ?_
    dsimp only [itemStep, p_cond, p_st, p_item, p_msW]
    cases (fstWord (sndWord q) == [true]) <;>
    cases evenCountInW (fstWord q) (sndWord (sndWord q)) <;>
    rfl
  have hfold := core_pairListStateFoldl hf (core_const [true])
    (itemStep := fun item st u => itemStep item st (f u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hf (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun _ st _ => st = [true] ∨ st = [false])
    2 0
    (fun _ => Or.inl rfl)
    (fun _ st _ _ h => by rcases h with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ _ => by
      dsimp only [itemStep]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl)
  have hfold' : CorePolyTimeFn (fun u => pairListStateFoldl itemStep (f u) [true] (f u)) :=
    hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_andW (core_isPairList_of hf) (core_eq hfold' (core_const [true]))).of_eq fun _ => rfl

/-- Exact multiplicity-parity characterization of `allEvenParityW` on `encodePairList monos`. -/
theorem allEvenParityW_encode (monos : List BWord) :
    allEvenParityW (encodePairList monos) = true ↔
      ∀ mw ∈ monos, monos.count mw % 2 = 0 := by
  dsimp only [allEvenParityW]
  rw [decodePairList_encode, pairListStateFoldl_encode,
    boolAllFold_eq (fun item => evenCountInW item (encodePairList monos)) monos true]
  simp only [Option.isSome_some, decide_true, Bool.true_and, beq_iff_eq, List.cons.injEq,
    and_true, List.all_eq_true, evenCountInW_encode, decide_eq_true_eq]

/-- Computable `CorePolyTimeFn` equality test for multilinear `𝔽₂` polynomial words. -/
def f2PolyEqW (pW qW : BWord) : Bool :=
  allEvenParityW (pairListConcatW pW qW)

/-- `f2PolyEqW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_f2PolyEqW {fp fq : BWord → BWord}
    (hp : CorePolyTimeFn fp) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun u => [f2PolyEqW (fp u) (fq u)]) :=
  core_allEvenParityW (core_pairListConcatW_of hp hq)

private theorem coeff_decodeF2Poly_encodePairList {m : Nat} {monos : List BWord}
    (hvalid : ∀ mw ∈ monos, checkMonoW (unary m) mw = true)
    (S : Finset (Fin m)) :
    (decodeF2Poly m (encodePairList monos)).coeff (setExp S) =
      ((monos.count (encodeF2Mono S) : Nat) : ZMod 2) := by
  induction monos with
  | nil =>
      rw [decodeF2Poly_encodePairList, List.map_nil, List.sum_nil]
      rfl
  | cons mw rest ih =>
      have hmw := hvalid mw List.mem_cons_self
      have hrest : ∀ u ∈ rest, checkMonoW (unary m) u = true :=
        fun u hu => hvalid u (List.mem_cons_of_mem mw hu)
      rw [decodeF2Poly_encodePairList, List.map_cons, List.sum_cons]
      have hc_add : ∀ (a b : MvPolynomial (Fin m) (ZMod 2)),
          (a + b).coeff (setExp S) = a.coeff (setExp S) + b.coeff (setExp S) :=
        fun _ _ => rfl
      rw [hc_add, ← decodeF2Poly_encodePairList, ih hrest, MvPolynomial.coeff_monomial]
      have hmw_eq := checkMonoW_eq_encodeF2Mono hmw
      by_cases hS : decodeF2MonoSet m mw = S
      · have hwS : mw = encodeF2Mono S := by rw [hmw_eq, hS]
        subst hwS
        simp only [decodeF2MonoSet_encodeF2Mono, ↓reduceIte, List.count_cons_self]
        push_cast
        ring
      · have hne_exp : setExp (decodeF2MonoSet m mw) ≠ setExp S :=
          fun he => hS (setExp_inj he)
        have hne_w : mw ≠ encodeF2Mono S := by
          intro he
          apply hS
          rw [he, decodeF2MonoSet_encodeF2Mono]
        simp only [hne_exp, ↓reduceIte, List.count_cons_of_ne hne_w, zero_add]

private theorem coeff_decodeF2Poly_non_setExp {m : Nat} (monos : List BWord)
    {d : Fin m →₀ Nat} (hd : ∀ S : Finset (Fin m), d ≠ setExp S) :
    (decodeF2Poly m (encodePairList monos)).coeff d = 0 := by
  induction monos with
  | nil =>
      rw [decodeF2Poly_encodePairList, List.map_nil, List.sum_nil]
      rfl
  | cons mw rest ih =>
      rw [decodeF2Poly_encodePairList, List.map_cons, List.sum_cons]
      have hc_add : ∀ (a b : MvPolynomial (Fin m) (ZMod 2)),
          (a + b).coeff d = a.coeff d + b.coeff d :=
        fun _ _ => rfl
      have hne : setExp (decodeF2MonoSet m mw) ≠ d := Ne.symm (hd _)
      rw [hc_add, ← decodeF2Poly_encodePairList, ih, MvPolynomial.coeff_monomial]
      simp [hne]

private theorem natCast_zmod2_eq_zero_iff (k : Nat) :
    ((k : ZMod 2) = 0) ↔ k % 2 = 0 := by
  have hmod : (k : ZMod 2) = ((k % 2 : Nat) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]
    ring
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide

/-- Exact soundness and completeness of `f2PolyEqW` on valid multilinear polynomial words:
`f2PolyEqW pW qW = true` iff `decodeF2Poly m pW = decodeF2Poly m qW` in
`MvPolynomial (Fin m) (ZMod 2)`. -/
theorem f2PolyEqW_iff {m : Nat} {pW qW : BWord}
    (hp : checkPolyW (unary m) pW = true) (hq : checkPolyW (unary m) qW = true) :
    f2PolyEqW pW qW = true ↔ decodeF2Poly m pW = decodeF2Poly m qW := by
  obtain ⟨xs, rfl, hxs⟩ := (checkPolyW_iff m pW).mp hp
  obtain ⟨ys, rfl, hys⟩ := (checkPolyW_iff m qW).mp hq
  have hzs : ∀ mw ∈ xs ++ ys, checkMonoW (unary m) mw = true := by
    intro mw hmw
    rcases List.mem_append.mp hmw with hx | hy
    · exact hxs mw hx
    · exact hys mw hy
  dsimp only [f2PolyEqW]
  rw [pairListConcatW_encode, allEvenParityW_encode, zmod2_poly_eq_iff_add_eq_zero,
    ← decodeF2Poly_concat, pairListConcatW_encode]
  constructor
  · intro hev
    ext d
    change (decodeF2Poly m (encodePairList (xs ++ ys))).coeff d = 0
    by_cases hS : ∃ S : Finset (Fin m), d = setExp S
    · obtain ⟨S, rfl⟩ := hS
      rw [coeff_decodeF2Poly_encodePairList hzs S]
      by_cases hmem : encodeF2Mono S ∈ xs ++ ys
      · exact (natCast_zmod2_eq_zero_iff _).mpr (hev (encodeF2Mono S) hmem)
      · rw [List.count_eq_zero_of_not_mem hmem]
        rfl
    · exact coeff_decodeF2Poly_non_setExp (xs ++ ys) (fun S h => hS ⟨S, h⟩)
  · intro hz mw hmw
    have hmw_eq := checkMonoW_eq_encodeF2Mono (hzs mw hmw)
    set S := decodeF2MonoSet m mw
    have hc0 : (decodeF2Poly m (encodePairList (xs ++ ys))).coeff (setExp S) = 0 := by
      rw [hz]
      rfl
    rw [coeff_decodeF2Poly_encodePairList hzs S, ← hmw_eq] at hc0
    exact (natCast_zmod2_eq_zero_iff _).mp hc0

private def partMonoStep (uW st vW : BWord) : BWord :=
  let ltRev := fstWord st
  let gtRev := sndWord st
  if isUnaryWordBool uW && isUnaryWordBool vW && decide (uW.length < vW.length) then
    pairWord (pairWord uW ltRev) gtRev
  else if isUnaryWordBool vW && isUnaryWordBool uW && decide (vW.length < uW.length) then
    pairWord ltRev (pairWord uW gtRev)
  else
    st

/-- Sorted idempotent insertion of unary variable `vW` into a sorted monomial word `monoW`. -/
def insertVarMonoW (vW monoW : BWord) : BWord :=
  let parts := pairListStateFoldl partMonoStep monoW (pairWord [] []) vW
  pairListConcatW (pairListReverseW (fstWord parts))
    (pairWord vW (pairListReverseW (sndWord parts)))

private theorem partMonoStep_parts_len_le (vW monoW : BWord) :
    let parts := pairListStateFoldl partMonoStep monoW (pairWord [] []) vW
    (fstWord parts).length + (sndWord parts).length ≤ monoW.length := by
  dsimp only [pairListStateFoldl]
  have hgen : ∀ (bits rem ltRev gtRev : BWord),
      ltRev.length + gtRev.length + rem.length ≤ monoW.length →
      let out := sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (partMonoStep (fstWord r) s vW))
        (pairWord rem (pairWord ltRev gtRev)))
      (fstWord out).length + (sndWord out).length ≤ monoW.length := by
    intro bits
    induction bits with
    | nil =>
        intro rem ltRev gtRev hle
        simp only [List.foldl_nil, sndWord_pairWord, fstWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem ltRev gtRev hle
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ih [] ltRev gtRev hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hpair : 2 * (fstWord (b :: br)).length + (sndWord (b :: br)).length + 1 ≤
                (b :: br).length := by
              rcases hu : unpairWord (b :: br) with _ | ⟨hd, tl⟩
              · simp [fstWord, sndWord, hu]
              · have hu' := hu
                dsimp only [unpairWord] at hu'
                rcases hp : parseUnary (b :: br) with _ | ⟨k, rest⟩
                · simp [hp] at hu'
                · simp only [hp] at hu'
                  split_ifs at hu' with hkr
                  simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                  rcases hu' with ⟨rfl, rfl⟩
                  have hps := parseUnary_sound hp
                  simp only [fstWord, sndWord, hu, Option.getD_some]
                  rw [hps, List.length_append, unary_length, List.length_take,
                    List.length_drop, Nat.min_eq_left hkr]
                  omega
            dsimp only [partMonoStep]
            simp only [fstWord_pairWord, sndWord_pairWord]
            split_ifs
            · exact ih (sndWord (b :: br)) (pairWord (fstWord (b :: br)) ltRev) gtRev
                (by rw [pairWord_length]; omega)
            · exact ih (sndWord (b :: br)) ltRev (pairWord (fstWord (b :: br)) gtRev)
                (by rw [pairWord_length]; omega)
            · exact ih (sndWord (b :: br)) ltRev gtRev (by omega)
  exact hgen monoW monoW [] [] (by simp)

/-- Additive bit-length bound for `insertVarMonoW vW monoW` (`≤ monoW.length + 2 * vW.length + 1`). -/
theorem insertVarMonoW_length_le (vW monoW : BWord) :
    (insertVarMonoW vW monoW).length ≤ monoW.length + 2 * vW.length + 1 := by
  dsimp only [insertVarMonoW]
  set parts := pairListStateFoldl partMonoStep monoW (pairWord [] []) vW
  have hp : (fstWord parts).length + (sndWord parts).length ≤ monoW.length :=
    partMonoStep_parts_len_le vW monoW
  have hc := pairListConcatW_length_le (pairListReverseW (fstWord parts))
    (pairWord vW (pairListReverseW (sndWord parts)))
  have hr1 := pairListReverseW_length_le (fstWord parts)
  have hr2 := pairListReverseW_length_le (sndWord parts)
  rw [pairWord_length] at hc
  omega

/-- `insertVarMonoW` preserves `CorePolyTimeFn`. -/
theorem core_insertVarMonoW_of {fv fmono : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hmono : CorePolyTimeFn fmono) :
    CorePolyTimeFn (fun u => insertVarMonoW (fv u) (fmono u)) := by
  have hstep : CorePolyTimeFn
      (fun q => partMonoStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_uW := core_fst
    let p_st := core_fst_of core_snd
    let p_vW := core_snd_of core_snd
    let p_lt := core_fst_of p_st
    let p_gt := core_snd_of p_st
    let c1 := core_unaryLT_of p_uW p_vW
    let c2 := core_unaryLT_of p_vW p_uW
    refine (core_ite c1 (core_pair (core_pair p_uW p_lt) p_gt)
      (core_ite c2 (core_pair p_lt (core_pair p_uW p_gt)) p_st)).of_eq fun q => ?_
    dsimp only [partMonoStep, c1, c2, p_lt, p_gt, p_st, p_uW, p_vW]
    cases (isUnaryWordBool (fstWord q) && isUnaryWordBool (sndWord (sndWord q)) &&
      decide ((fstWord q).length < (sndWord (sndWord q)).length)) <;>
    cases (isUnaryWordBool (sndWord (sndWord q)) && isUnaryWordBool (fstWord q) &&
      decide ((sndWord (sndWord q)).length < (fstWord q).length)) <;>
    rfl
  obtain ⟨Cm, Dm, hCm⟩ := core_out_len_bound hmono
  have hparts := core_pairListStateFoldl hmono (core_const (pairWord [] []))
    (itemStep := fun item st u => partMonoStep item st (fv u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hv (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st remLen => ∃ ltR gtR, st = pairWord ltR gtR ∧
      ltR.length + gtR.length + remLen ≤ (fmono u).length)
    (2 * Cm + 4) Dm
    (fun _ => ⟨[], [], rfl, by simp⟩)
    (fun u st remLen _ ⟨ltR, gtR, hst, hle⟩ => by
      subst hst
      rw [pairWord_length]
      have h1 : 1 ≤ (u.length + 1) ^ Dm := Nat.pow_pos (Nat.succ_pos _)
      have hc := hCm u
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
    (fun u item st remLen remNext hlt _ ⟨ltR, gtR, hst, hle⟩ => by
      subst hst
      dsimp only [partMonoStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨pairWord item ltR, gtR, rfl, by rw [pairWord_length]; omega⟩
      · exact ⟨ltR, pairWord item gtR, rfl, by rw [pairWord_length]; omega⟩
      · exact ⟨ltR, gtR, rfl, by omega⟩)
  have hparts' : CorePolyTimeFn (fun u =>
      pairListStateFoldl partMonoStep (fmono u) (pairWord [] []) (fv u)) :=
    hparts.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_pairListConcatW_of (core_pairListReverseW_of (core_fst_of hparts'))
    (core_pair hv (core_pairListReverseW_of (core_snd_of hparts')))).of_eq fun _ => rfl

/-- Exact action of `insertVarMonoW` on canonical monomial words:
`insertVarMonoW (unary v.val) (encodeF2Mono S) = encodeF2Mono (insert v S)`. -/
@[simp] theorem insertVarMonoW_encodeF2Mono {m : Nat} (v : Fin m) (S : Finset (Fin m)) :
    insertVarMonoW (unary v.val) (encodeF2Mono S) = encodeF2Mono (insert v S) := by
  dsimp only [insertVarMonoW, encodeF2Mono]
  rw [pairListStateFoldl_encode]
  set vs := (List.finRange m).filter (· ∈ S)
  have hgen : ∀ (us ltAcc gtAcc : List (Fin m)),
      (us.map fun u => unary u.val).foldl
        (fun st item => partMonoStep item st (unary v.val))
        (pairWord (encodePairList (ltAcc.map fun u => unary u.val))
          (encodePairList (gtAcc.map fun u => unary u.val))) =
      pairWord
        (encodePairList (((us.filter (· < v)).reverse ++ ltAcc).map fun u => unary u.val))
        (encodePairList (((us.filter (fun u => v < u)).reverse ++ gtAcc).map fun u => unary u.val)) := by
    intro us
    induction us with
    | nil => intro ltAcc gtAcc; simp
    | cons u rest ih =>
        intro ltAcc gtAcc
        simp only [List.map_cons, List.foldl_cons]
        have huU : isUnaryWordBool (unary u.val) = true := (isUnaryWordBool_iff _).mpr ⟨u.val, rfl⟩
        have hvU : isUnaryWordBool (unary v.val) = true := (isUnaryWordBool_iff _).mpr ⟨v.val, rfl⟩
        rcases lt_trichotomy u v with huv | rfl | hvu
        · have huv_v : u.val < v.val := huv
          have hs : partMonoStep (unary u.val)
              (pairWord (encodePairList (ltAcc.map fun x => unary x.val))
                (encodePairList (gtAcc.map fun x => unary x.val)))
              (unary v.val) =
              pairWord (encodePairList ((u :: ltAcc).map fun x => unary x.val))
                (encodePairList (gtAcc.map fun x => unary x.val)) := by
            simp only [partMonoStep, fstWord_pairWord, sndWord_pairWord, huU, hvU, unary_length,
              Nat.add_lt_add_iff_right, decide_eq_true huv_v, Bool.and_self, ↓reduceIte,
              List.map_cons, encodePairList]
          have hnotgt : ¬(v < u) := not_lt_of_gt huv
          rw [hs, ih (u :: ltAcc) gtAcc]
          simp [huv, hnotgt, List.reverse_cons, List.append_assoc]
        · have hs : partMonoStep (unary u.val)
              (pairWord (encodePairList (ltAcc.map fun x => unary x.val))
                (encodePairList (gtAcc.map fun x => unary x.val)))
              (unary u.val) =
              pairWord (encodePairList (ltAcc.map fun x => unary x.val))
                (encodePairList (gtAcc.map fun x => unary x.val)) := by
            simp only [partMonoStep, huU, unary_length,
              Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hs, ih ltAcc gtAcc]
          simp
        · have hvu_v : v.val < u.val := hvu
          have hnot_uv : ¬(u.val < v.val) := not_lt_of_gt hvu_v
          have hs : partMonoStep (unary u.val)
              (pairWord (encodePairList (ltAcc.map fun x => unary x.val))
                (encodePairList (gtAcc.map fun x => unary x.val)))
              (unary v.val) =
              pairWord (encodePairList (ltAcc.map fun x => unary x.val))
                (encodePairList ((u :: gtAcc).map fun x => unary x.val)) := by
            simp only [partMonoStep, fstWord_pairWord, sndWord_pairWord, huU, hvU, unary_length,
              Nat.add_lt_add_iff_right, decide_eq_false hnot_uv, decide_eq_true hvu_v,
              Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, encodePairList]
          have hnotlt : ¬(u < v) := not_lt_of_gt hvu
          rw [hs, ih ltAcc (u :: gtAcc)]
          simp [hvu, hnotlt, List.reverse_cons, List.append_assoc]
  have h0 := hgen vs [] []
  simp only [List.map_nil, encodePairList, List.append_nil] at h0
  rw [h0]
  simp only [fstWord_pairWord, sndWord_pairWord, ← List.map_reverse, pairListReverseW_encode,
    List.reverse_reverse]
  change pairListConcatW (encodePairList ((vs.filter (· < v)).map fun u => unary u.val))
    (encodePairList (unary v.val :: ((vs.filter (fun u => v < u)).map fun u => unary u.val))) = _
  rw [pairListConcatW_encode]
  have hmerge : ((vs.filter (· < v)).map fun u => unary u.val) ++
      unary v.val :: ((vs.filter (fun u => v < u)).map fun u => unary u.val) =
      (vs.filter (· < v) ++ v :: vs.filter (fun u => v < u)).map (fun u => unary u.val) := by
    simp [List.map_append]
  rw [hmerge]
  congr 2
  have hpw_vs : vs.Pairwise (· < ·) := (algFinRange_pairwise_lt m).filter _
  have hpw_lhs : (vs.filter (· < v) ++ v :: vs.filter (fun u => v < u)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hpw_vs.filter _, List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw_vs.filter _⟩, ?_⟩
    · exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro a ha b hb
      have hav : a < v := of_decide_eq_true (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hav
      · exact lt_trans hav (of_decide_eq_true (List.mem_filter.mp hb').2)
  refine strictMono_list_unique hpw_lhs ((algFinRange_pairwise_lt m).filter _) fun x => ?_
  simp only [vs, List.mem_append, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
    decide_eq_true_eq, Finset.mem_insert]
  constructor
  · rintro (⟨hxS, _⟩ | rfl | ⟨hxS, _⟩)
    · exact Or.inr hxS
    · exact Or.inl rfl
    · exact Or.inr hxS
  · rintro (rfl | hxS)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy x v with hxv | rfl | hvx
      · exact Or.inl ⟨hxS, hxv⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hxS, hvx⟩)

/-- Multiply a multilinear `𝔽₂` polynomial word `pW` by variable `vW` modulo `X v ^ 2 - X v`. -/
def mulVarF2PolyW (vW pW : BWord) : BWord :=
  pairListMapW (fun monoW vW => insertVarMonoW vW monoW) pW vW

/-- `mulVarF2PolyW` preserves `CorePolyTimeFn`. -/
theorem core_mulVarF2PolyW_of {fv fp : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun u => mulVarF2PolyW (fv u) (fp u)) := by
  obtain ⟨Cv, Dv, hCv⟩ := core_out_len_bound hv
  have hf_step : CorePolyTimeFn (fun q => insertVarMonoW (sndWord q) (fstWord q)) :=
    core_insertVarMonoW_of core_snd core_fst
  have hmap := core_pairListMapW_of hp
    (f := fun item u => insertVarMonoW (fv u) item)
    ((core_comp hf_step (core_pair core_fst (core_comp hv core_snd))).of_eq fun q => by
      simp [fstWord_pairWord, sndWord_pairWord])
    1 (2 * Cv + 1) Dv
    (fun u item => by
      have hi := insertVarMonoW_length_le (fv u) item
      have hc := hCv u
      have h1 : 1 ≤ (u.length + 1) ^ Dv := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
  exact hmap.of_eq fun u =>
    congrArg pairListReverseW (pairListStateFoldl_congr fun _ _ => rfl)

/-- `mulVarF2PolyW (unary v.val) pW` preserves `checkPolyW (unary m)`. -/
theorem checkPolyW_mulVarF2PolyW {m : Nat} (v : Fin m) {pW : BWord}
    (hp : checkPolyW (unary m) pW = true) :
    checkPolyW (unary m) (mulVarF2PolyW (unary v.val) pW) = true := by
  obtain ⟨monos, rfl, hmonos⟩ := (checkPolyW_iff m pW).mp hp
  dsimp only [mulVarF2PolyW]
  rw [pairListMapW_encode]
  refine (checkPolyW_iff m _).mpr ⟨_, rfl, fun mw hmw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmw
  obtain ⟨S, rfl⟩ := (checkMonoW_iff m u).mp (hmonos u hu)
  rw [insertVarMonoW_encodeF2Mono]
  exact checkMonoW_encodeF2Mono _

/-- Exact algebraic semantics of `mulVarF2PolyW`: decoding `mulVarF2PolyW (unary v.val) pW`
yields `mlRep (X v * decodeF2Poly m pW)`. -/
theorem decodeF2Poly_mulVarF2PolyW {m : Nat} (v : Fin m) {pW : BWord}
    (hp : checkPolyW (unary m) pW = true) :
    decodeF2Poly m (mulVarF2PolyW (unary v.val) pW) =
      mlRep (MvPolynomial.X v * decodeF2Poly m pW) := by
  obtain ⟨monos, rfl, hmonos⟩ := (checkPolyW_iff m pW).mp hp
  clear hp
  dsimp only [mulVarF2PolyW]
  rw [pairListMapW_encode]
  induction monos with
  | nil => simp
  | cons u rest ih =>
      have hu := hmonos u List.mem_cons_self
      have hrest : ∀ w ∈ rest, checkMonoW (unary m) w = true :=
        fun w hw => hmonos w (List.mem_cons_of_mem u hw)
      obtain ⟨S, rfl⟩ := (checkMonoW_iff m u).mp hu
      simp only [List.map_cons, decodeF2Poly_encodePairList, List.sum_cons,
        insertVarMonoW_encodeF2Mono, decodeF2MonoSet_encodeF2Mono, mul_add, mlRep_add]
      congr 1
      · have hxm : MvPolynomial.X v * MvPolynomial.monomial (setExp S) (1 : ZMod 2) =
            MvPolynomial.monomial (Finsupp.single v 1 + setExp S) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hxm, mlRep_monomial, support_single_add_nat, support_setExp]
      · have ih' := ih hrest
        rw [decodeF2Poly_encodePairList, decodeF2Poly_encodePairList] at ih'
        exact ih'

/-- Multiply a multilinear `𝔽₂` polynomial word `pW` by literal `litW = encodeLitW l`
(`1 + X v` when `l.sign = true`, `X v` when `l.sign = false`). -/
def mulLitF2PolyW (litW pW : BWord) : BWord :=
  if fstWord litW == [true] then
    pairListConcatW pW (mulVarF2PolyW (sndWord litW) pW)
  else
    mulVarF2PolyW (sndWord litW) pW

/-- `mulLitF2PolyW` preserves `CorePolyTimeFn`. -/
theorem core_mulLitF2PolyW_of {flit fp : BWord → BWord}
    (hlit : CorePolyTimeFn flit) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun u => mulLitF2PolyW (flit u) (fp u)) := by
  let p_mv := core_mulVarF2PolyW_of (core_snd_of hlit) hp
  refine (core_ite (core_eq (core_fst_of hlit) (core_const [true]))
    (core_pairListConcatW_of hp p_mv) p_mv).of_eq fun u => ?_
  dsimp only [mulLitF2PolyW, p_mv]
  cases (fstWord (flit u) == [true]) <;> rfl

/-- `mulLitF2PolyW (encodeLitW l) pW` preserves `checkPolyW (unary m)`. -/
theorem checkPolyW_mulLitF2PolyW {m : Nat} (l : Lit m) {pW : BWord}
    (hp : checkPolyW (unary m) pW = true) :
    checkPolyW (unary m) (mulLitF2PolyW (encodeLitW l) pW) = true := by
  dsimp only [mulLitF2PolyW, encodeLitW]
  rw [fstWord_pairWord, sndWord_pairWord]
  cases l.sign
  · simp [checkPolyW_mulVarF2PolyW l.var hp]
  · simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨xs, hxs_eq, hxs⟩ := (checkPolyW_iff m pW).mp hp
    obtain ⟨ys, hys_eq, hys⟩ := (checkPolyW_iff m _).mp (checkPolyW_mulVarF2PolyW l.var hp)
    rw [hys_eq, hxs_eq, pairListConcatW_encode]
    refine (checkPolyW_iff m _).mpr ⟨xs ++ ys, rfl, fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hx | hy
    · exact hxs w hx
    · exact hys w hy

/-- Exact algebraic semantics of `mulLitF2PolyW`: decoding `mulLitF2PolyW (encodeLitW l) pW`
yields `mlRep (litPoly (ZMod 2) l * decodeF2Poly m pW)`. -/
theorem decodeF2Poly_mulLitF2PolyW {m : Nat} (l : Lit m) {pW : BWord}
    (hp : checkPolyW (unary m) pW = true) :
    decodeF2Poly m (mulLitF2PolyW (encodeLitW l) pW) =
      mlRep (litPoly (ZMod 2) l * decodeF2Poly m pW) := by
  dsimp only [mulLitF2PolyW, encodeLitW]
  rw [fstWord_pairWord, sndWord_pairWord]
  cases hs : l.sign
  · simp only [Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, ↓reduceIte,
      litPoly, hs]
    exact decodeF2Poly_mulVarF2PolyW l.var hp
  · simp only [beq_self_eq_true, ↓reduceIte, litPoly, hs]
    obtain ⟨xs, hxs_eq, _⟩ := (checkPolyW_iff m pW).mp hp
    obtain ⟨ys, hys_eq, _⟩ := (checkPolyW_iff m _).mp (checkPolyW_mulVarF2PolyW l.var hp)
    conv_lhs => rw [hys_eq, hxs_eq]
    rw [decodeF2Poly_concat, ← hxs_eq, ← hys_eq, decodeF2Poly_mulVarF2PolyW l.var hp,
      sub_mul, one_mul, mlRep_sub, zmod2_poly_sub, mlRep_decodeF2Poly]

/-- Word-level `PCR` twin variable word `unary (pcrVar l.var (!l.sign)).val` for `litW = encodeLitW l`. -/
def pcrLitVarW (litW : BWord) : BWord :=
  let v2 := unaryAddW (sndWord litW) (sndWord litW)
  if fstWord litW == [true] then true :: v2 else v2

private theorem true_cons_unary (k : Nat) : true :: unary k = unary (k + 1) := by
  simp [unary, List.replicate_succ]

private theorem pcrLitVarW_encodeLitW {n : Nat} (l : Lit n) :
    pcrLitVarW (encodeLitW l) = unary (pcrVar l.var (!l.sign)).val := by
  dsimp only [pcrLitVarW, encodeLitW]
  rw [fstWord_pairWord, sndWord_pairWord, unaryAddW_eq]
  cases hs : l.sign
  · simp only [Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, ↓reduceIte,
      Bool.not_false, pcrVar]
    congr 1
    omega
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, pcrVar]
    have h2 : l.var.val + l.var.val = 2 * l.var.val := by omega
    rw [h2, true_cons_unary]
    rfl

private theorem core_pcrLitVarW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => pcrLitVarW (f u)) := by
  let p_v2 := core_unaryAdd_of (core_snd_of hf) (core_snd_of hf)
  refine (core_ite (core_eq (core_fst_of hf) (core_const [true]))
    (core_consBit_of p_v2 true) p_v2).of_eq fun u => ?_
  dsimp only [pcrLitVarW, p_v2]
  cases (fstWord (f u) == [true]) <;> rfl

/-- Word-level single-monomial polynomial `encodeF2Poly (pcrClausePoly (ZMod 2) c)` for `clauseW`. -/
def pcrClauseMonoW (clauseW : BWord) : BWord :=
  let monoW := pairListStateFoldl
    (fun litW st _ => insertVarMonoW (pcrLitVarW litW) st)
    clauseW [] []
  pairWord monoW []

private theorem pcrLitVarW_length_le (litW : BWord) :
    (pcrLitVarW litW).length ≤ 2 * litW.length + 2 := by
  dsimp only [pcrLitVarW]
  have hsnd : (sndWord litW).length ≤ litW.length := sndWord_length_le litW
  have hadd : (unaryAddW (sndWord litW) (sndWord litW)).length ≤ 2 * (sndWord litW).length + 1 := by
    simp only [unaryAddW, List.length_append, List.length_replicate, List.length_tail, Nat.mul_one]
    omega
  split_ifs with h
  · simp only [List.length_cons]
    omega
  · omega

/-- `pcrClauseMonoW` preserves `CorePolyTimeFn`. -/
theorem core_pcrClauseMonoW_of {fc : BWord → BWord} (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun u => pcrClauseMonoW (fc u)) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun litW st _ => insertVarMonoW (pcrLitVarW litW) st
  have hstep : CorePolyTimeFn
      (fun q => itemStep (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    core_insertVarMonoW_of (core_pcrLitVarW_of core_fst) (core_fst_of core_snd)
  obtain ⟨Cc, Dc, hCc⟩ := core_out_len_bound hc
  have hfold := core_pairListStateFoldl hc (core_const []) hstep
    (fun u st remLen => st.length + 5 * remLen ≤ 5 * (fc u).length)
    (5 * Cc) Dc
    (fun _ => by simp)
    (fun u st remLen _ hle => by
      have hm := Nat.mul_le_mul_left 5 (hCc u)
      rw [← Nat.mul_assoc] at hm
      omega)
    (fun u item st remLen remNext hlt _ hle => by
      dsimp only [itemStep]
      have hi := insertVarMonoW_length_le (pcrLitVarW item) st
      have hv := pcrLitVarW_length_le item
      have hdiff : 5 * remLen = 5 * (remLen - remNext) + 5 * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hrem_d : 2 * item.length + 1 ≤ remLen - remNext := by omega
      omega)
  exact (core_pair hfold (core_const [])).of_eq fun _ => rfl

/-- `pcrClauseMonoW (encodeClauseW c)` is a valid polynomial word over `2 * n` variables whose
decoded polynomial equals `mlRep (pcrClausePoly (ZMod 2) c)`. -/
theorem pcrClauseMonoW_spec {n : Nat} (c : Clause n) :
    checkPolyW (unary (2 * n)) (pcrClauseMonoW (encodeClauseW c)) = true ∧
      decodeF2Poly (2 * n) (pcrClauseMonoW (encodeClauseW c)) =
        mlRep (pcrClausePoly (ZMod 2) c) := by
  suffices hmono : ∃ S : Finset (Fin (2 * n)),
      pairListStateFoldl (fun litW st _ => insertVarMonoW (pcrLitVarW litW) st)
        (encodeClauseW c) [] [] = encodeF2Mono S ∧
      MvPolynomial.monomial (setExp S) (1 : ZMod 2) = mlRep (pcrClausePoly (ZMod 2) c) by
    obtain ⟨S, hS_eq, hpoly_eq⟩ := hmono
    dsimp only [pcrClauseMonoW]
    rw [hS_eq]
    change checkPolyW (unary (2 * n)) (encodePairList [encodeF2Mono S]) = true ∧
      decodeF2Poly (2 * n) (encodePairList [encodeF2Mono S]) = mlRep (pcrClausePoly (ZMod 2) c)
    refine ⟨(checkPolyW_iff (2 * n) _).mpr ⟨[encodeF2Mono S], rfl, ?_⟩, ?_⟩
    · intro mw hmw
      rcases List.mem_singleton.mp hmw with rfl
      exact checkMonoW_encodeF2Mono S
    · simp [hpoly_eq]
  dsimp only [encodeClauseW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ls : Clause n) (S₀ : Finset (Fin (2 * n))),
      ∃ S : Finset (Fin (2 * n)),
        (ls.map encodeLitW).foldl
          (fun st litW => insertVarMonoW (pcrLitVarW litW) st)
          (encodeF2Mono S₀) = encodeF2Mono S ∧
        MvPolynomial.monomial (setExp S) (1 : ZMod 2) =
          mlRep (MvPolynomial.monomial (setExp S₀) (1 : ZMod 2) *
            pcrClausePoly (ZMod 2) ls) := by
    intro ls
    induction ls with
    | nil =>
        intro S₀
        refine ⟨S₀, rfl, ?_⟩
        simp [pcrClausePoly]
    | cons l rest ih =>
        intro S₀
        simp only [List.map_cons, List.foldl_cons, pcrLitVarW_encodeLitW,
          insertVarMonoW_encodeF2Mono]
        obtain ⟨S, hfold, hml⟩ := ih (insert (pcrVar l.var (!l.sign)) S₀)
        refine ⟨S, hfold, ?_⟩
        rw [hml]
        dsimp only [pcrClausePoly]
        rw [List.map_cons, List.prod_cons, ← mul_assoc,
          mlRep_mul (MvPolynomial.monomial (setExp S₀) (1 : ZMod 2) *
            MvPolynomial.X (pcrVar l.var (!l.sign)))]
        have h1 : MvPolynomial.monomial (setExp S₀) (1 : ZMod 2) *
            (MvPolynomial.X (pcrVar l.var (!l.sign)) : MvPolynomial (Fin (2 * n)) (ZMod 2)) =
            MvPolynomial.monomial (Finsupp.single (pcrVar l.var (!l.sign)) 1 + setExp S₀) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul]
        have hml_eq : mlRep (MvPolynomial.monomial (setExp S₀) (1 : ZMod 2) *
            MvPolynomial.X (pcrVar l.var (!l.sign))) =
            MvPolynomial.monomial (setExp (insert (pcrVar l.var (!l.sign)) S₀)) (1 : ZMod 2) := by
          rw [h1, mlRep_monomial, support_single_add_nat, support_setExp]
        rw [hml_eq]
        conv_lhs => rw [mlRep_mul, mlRep_monomial, support_setExp]
  have h0 : ([] : BWord) = encodeF2Mono (∅ : Finset (Fin (2 * n))) := by
    simp [encodeF2Mono, encodePairList]
  rw [h0]
  obtain ⟨S, hS, hml⟩ := hgen c ∅
  refine ⟨S, hS, ?_⟩
  rw [setExp_empty] at hml
  have hm01 : (MvPolynomial.monomial 0 (1 : ZMod 2) : MvPolynomial (Fin (2 * n)) (ZMod 2)) = 1 := rfl
  rw [hm01, one_mul] at hml
  exact hml

/-- Word-level `PCR` twin complementary axiom `x_v + x̄_v - 1` (`1 + x_v + x̄_v` over `𝔽₂`). -/
def twinBoolPolyW (vW : BWord) : BWord :=
  let v2 := unaryAddW vW vW
  encodePairList [[], encodePairList [v2], encodePairList [true :: v2]]

/-- `twinBoolPolyW` preserves `CorePolyTimeFn`. -/
theorem core_twinBoolPolyW_of {fv : BWord → BWord} (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => twinBoolPolyW (fv u)) := by
  let p_v2 := core_unaryAdd_of hv hv
  let m0 := core_const ([] : BWord)
  let m1 := core_pair p_v2 (core_const [])
  let m2 := core_pair (core_consBit_of p_v2 true) (core_const [])
  exact (core_pair m0 (core_pair m1 (core_pair m2 (core_const [])))).of_eq fun _ => rfl

/-- `twinBoolPolyW (unary v.val)` is a valid polynomial word over `2 * n` variables whose decoded
polynomial equals `twinBoolAx (ZMod 2) v`. -/
theorem twinBoolPolyW_spec {n : Nat} (v : Fin n) :
    checkPolyW (unary (2 * n)) (twinBoolPolyW (unary v.val)) = true ∧
      decodeF2Poly (2 * n) (twinBoolPolyW (unary v.val)) = twinBoolAx (ZMod 2) v := by
  have hv2 : unaryAddW (unary v.val) (unary v.val) = unary (pcrVar v true).val := by
    rw [unaryAddW_eq]
    congr 1
    simp only [pcrVar, ↓reduceIte]
    omega
  have hv2s : (true :: unary (pcrVar v true).val) = unary (pcrVar v false).val := by
    simp only [pcrVar, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact true_cons_unary (2 * v.val)
  have hm0 : ([] : BWord) = encodeF2Mono (∅ : Finset (Fin (2 * n))) := by
    simp [encodeF2Mono, encodePairList]
  have hm_singleton : ∀ idx : Fin (2 * n),
      encodePairList [unary idx.val] = encodeF2Mono ({idx} : Finset (Fin (2 * n))) := by
    intro idx
    have hflt : (List.finRange (2 * n)).filter (· ∈ ({idx} : Finset (Fin (2 * n)))) = [idx] := by
      refine strictMono_list_unique ((algFinRange_pairwise_lt (2 * n)).filter _)
        (List.pairwise_singleton _ _) fun x => ?_
      simp
    dsimp only [encodeF2Mono]
    rw [hflt]
    rfl
  dsimp only [twinBoolPolyW]
  rw [hv2, hv2s, hm0, hm_singleton (pcrVar v true), hm_singleton (pcrVar v false)]
  refine ⟨(checkPolyW_iff (2 * n) _).mpr ⟨_, rfl, fun mw hmw => ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmw
    rcases hmw with rfl | rfl | rfl <;> exact checkMonoW_encodeF2Mono _
  · simp only [decodeF2Poly_encodePairList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, decodeF2MonoSet_encodeF2Mono, setExp_empty, setExp_singleton]
    dsimp only [twinBoolAx, MvPolynomial.X]
    change MvPolynomial.monomial 0 (1 : ZMod 2) +
        (MvPolynomial.monomial (Finsupp.single (pcrVar v true) 1) 1 +
          MvPolynomial.monomial (Finsupp.single (pcrVar v false) 1) 1) =
      MvPolynomial.monomial (Finsupp.single (pcrVar v true) 1) 1 +
        MvPolynomial.monomial (Finsupp.single (pcrVar v false) 1) 1 -
        MvPolynomial.monomial 0 1
    rw [zmod2_poly_sub]
    abel

end PNP.AlgebraicF2PolyWordCore
