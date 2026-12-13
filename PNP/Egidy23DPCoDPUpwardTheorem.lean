/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.Egidy23BHPrelimCore

/-!
# Upward Translation of `p`-Optimal Proof Systems from `DP` to `coDP` (`Egidy23` §3)

Formalizes Section 3 of Egidy, Glaßer, and Herold (*Upward Translation of Optimal and
P-Optimal Proof Systems in the Boolean Hierarchy over NP*, MFCS 2023, `arXiv:2304.14702`,
`doi:10.4230/LIPIcs.MFCS.2023.44`) strictly without black boxes:

1. Constructive `TotalPS` baseline systems `fBaseD` (`D_lang`) and `hBaseCoD` (`coD_lang`), plus
   fixed `BinaryMachine` constant-truth (`nTrue`) and constant-falsity (`nReject`) NTM indices.
2. Explicit boundary-condition verification of `Obs 8/10/15/18` at `a = 0, b = 0`, `Claim 24`
   (`\img(f) = D_lang`), and `Claim 25` (`z(y')` delimiter length `|⟨a, b, y'⟩| + 1` and `|c| + 1`).
3. Nondeterministic `Machine A` (`Obs 8`, `Claim 9`) and `fStar` (`Obs 10–12`, `Claims 13–14`).
4. Nondeterministic `Machine B` (`Obs 15`, `Claims 16–17`), `gAB` (`Obs 18–22`), and the main
   upward proof system `hTotalPS` (`Obs 23`, `Claims 24–25`, `Theorem 7`, `Corollary 26`).
-/

namespace PNP.Egidy23DPCoDPUpwardTheorem

open PNP.Egidy23BHPrelimCore
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.FK96InstanceAndKolmogorovModelCore
open PNP.BKM09AdviceAndSparseOracleProofCore
open PNP.BKM09OptimalAdviceAndNICCharTheorem
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP inBM_P_to_alt inBM_P_iff_corePolyTimeFn core_lenLe)

/-- Binary word (`List Bool`) used uniformly across `Egidy23` proofs. -/
abbrev Word := List Bool

section PolyTimeSubroutines

/-- Evaluate `F_a` given `a_w` (`bijNatToWord a`), `y'`, and precomputed unary budget `cap`. -/
def evalFWithCap (a_w y' cap : Word) : Word :=
  let prog := if isEncPair2 a_w then decPair_1 a_w else []
  let raw := (evalBMCodeOutput prog y' cap.length).getD []
  if raw.length ≤ cap.length then raw else []

/-- `evalFWithCap` lies in `CorePolyTimeFn`. -/
theorem core_evalFWithCap {fa fy fcap : Word → Word}
    (ha : CorePolyTimeFn fa) (hy : CorePolyTimeFn fy) (hcap : CorePolyTimeFn fcap) :
    CorePolyTimeFn (fun u => evalFWithCap (fa u) (fy u) (fcap u)) := by
  have hprog := core_cond_word (core_isEncPair2 ha) (core_decPair_1 ha) core_const_empty
  have hraw := (core_comp core_tailW
    (core_evalBMCodeOutput_of_budget hprog hy hcap)).of_eq fun u =>
      (getD_eq_tail_encodeOptWord _).symm
  exact (core_cond_word (core_lenLe hraw hcap) hraw core_const_empty).of_eq fun u => by
    simp [evalFWithCap]

/-- When `cap.length = T_F (wordToBijNat a_w) y'.length`, `evalFWithCap a_w y' cap` equals
`univEvalF (wordToBijNat a_w) y'`. -/
theorem evalFWithCap_eq_univEvalF {a_w y' cap : Word}
    (hcap : cap.length = T_F (wordToBijNat a_w) y'.length) :
    evalFWithCap a_w y' cap = univEvalF (wordToBijNat a_w) y' := by
  unfold evalFWithCap univEvalF extractFProg
  rw [bijNatToWord_wordToBijNat, hcap]

/-- Exact bounded `evalNTM` witness check for a raw encoded program `prog`. -/
def evalNTMCheck (prog x w pad : Word) : Bool :=
  decide (w.length ≤ pad.length) &&
    decide (evalBMCodeDecision prog (pairWord x w) pad.length = some true)

/-- `evalNTMCheck` lies in `CorePolyTimeFn`. -/
theorem core_evalNTMCheck {fprog fx fw fpad : Word → Word}
    (hp : CorePolyTimeFn fprog) (hx : CorePolyTimeFn fx)
    (hw : CorePolyTimeFn fw) (hpad : CorePolyTimeFn fpad) :
    CorePolyTimeFn (fun u => [evalNTMCheck (fprog u) (fx u) (fw u) (fpad u)]) := by
  have hlen := core_lenLe hw hpad
  have hev := core_eq_pred
    (core_evalBMCodeDecision_of_budget hp (core_pair hx hw) hpad) (core_const [true])
  refine (core_and_pred hlen hev).of_eq fun u => ?_
  dsimp only [evalNTMCheck]
  rw [encodeOptBool_eq_true_decide]

/-- `evalNTMCheck prog x w pad = true` iff `w.length ≤ pad.length` and `evalNTM` accepts. -/
theorem evalNTMCheck_eq_true_iff (prog x w pad : Word) :
    evalNTMCheck prog x w pad = true ↔
      w.length ≤ pad.length ∧ evalNTM (wordToBijNat prog) x w pad.length = true := by
  simp [evalNTMCheck, evalNTM, bijNatToWord_wordToBijNat]

end PolyTimeSubroutines

section BaseProofSystemsAndConstants

private theorem evalNTM_of_bmDecider {L : Word → Bool} (w : BMDeciderWitness L)
    (x arg : Word) (p : Nat) (hp : w.coeff * ((pairWord x arg).length + 1) ^ w.deg ≤ p)
    (hL : L (pairWord x arg) = true) :
    evalNTM (wordToBijNat (encBMProg w.prog)) x arg p = true := by
  simp only [evalNTM, bijNatToWord_wordToBijNat, decide_eq_true_eq]
  have hw0 : evalBMCodeDecision (encBMProg w.prog) (pairWord x arg)
      (w.coeff * ((pairWord x arg).length + 1) ^ w.deg) = some true := by
    rw [evalBMCodeDecision_encBMProg]
    have hwsp := w.spec (pairWord x arg)
    rw [hL] at hwsp
    exact hwsp
  exact evalBMCodeDecision_mono hw0 hp

private theorem evalNTM_sound_bmDecider {L : Word → Bool} (w : BMDeciderWitness L)
    (x arg : Word) (p : Nat)
    (hev : evalNTM (wordToBijNat (encBMProg w.prog)) x arg p = true) :
    L (pairWord x arg) = true := by
  simp only [evalNTM, bijNatToWord_wordToBijNat, decide_eq_true_eq] at hev
  let B := w.coeff * ((pairWord x arg).length + 1) ^ w.deg
  have h1 := evalBMCodeDecision_mono hev (le_max_left p B)
  have hw0 : evalBMCodeDecision (encBMProg w.prog) (pairWord x arg) B =
      some (L (pairWord x arg)) := by
    rw [evalBMCodeDecision_encBMProg]
    exact w.spec (pairWord x arg)
  have h2 := evalBMCodeDecision_mono hw0 (le_max_right p B)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-- Fixed `BinaryMachine` decider accepting all words, used as `nTrue` in `g_{a,b}`. -/
noncomputable def bmWitnessTrue : BMDeciderWitness (fun _ : Word => true) :=
  bmDeciderWitnessOfCore (core_const [true])

/-- Universal NTM index `nTrue` that accepts every input once budget reaches
`bmWitnessTrue.coeff * (2 * |x| + 3) ^ bmWitnessTrue.deg`. -/
noncomputable def nTrue : Nat :=
  wordToBijNat (encBMProg bmWitnessTrue.prog)

/-- Threshold `clockTrue n` sufficient for `nTrue` on `(x, [])` when `|x| = n`. -/
noncomputable def clockTrue (n : Nat) : Nat :=
  bmWitnessTrue.coeff * (2 * n + 2) ^ bmWitnessTrue.deg + 1

/-- `nTrue` accepts every word `x` using witness `[]` and any budget `p ≥ clockTrue |x|`. -/
theorem evalNTM_nTrue (x : Word) (p : Nat) (hp : clockTrue x.length ≤ p) :
    evalNTM nTrue x [] p = true := by
  have hle : bmWitnessTrue.coeff * ((pairWord x []).length + 1) ^ bmWitnessTrue.deg ≤ p := by
    have hplen : (pairWord x []).length + 1 = 2 * x.length + 2 := by
      rw [pairWord_length]
      simp
    rw [hplen]
    dsimp only [clockTrue] at hp
    omega
  exact evalNTM_of_bmDecider bmWitnessTrue x [] p hle rfl

/-- Fixed `BinaryMachine` decider rejecting all words, used as `nReject` in `f_*`. -/
noncomputable def bmWitnessReject : BMDeciderWitness (fun _ : Word => false) :=
  bmDeciderWitnessOfCore (core_const [false])

/-- Universal NTM index `nReject` (`0`-role in `[Egidy23]`) that rejects all witnesses and budgets. -/
noncomputable def nReject : Nat :=
  wordToBijNat (encBMProg bmWitnessReject.prog)

/-- `evalNTM nReject x w p` is `false` unconditionally for all `x`, `w`, and `p`. -/
theorem evalNTM_nReject (x w : Word) (p : Nat) :
    evalNTM nReject x w p = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hfalse := evalNTM_sound_bmDecider bmWitnessReject x w p h
  cases hfalse

/-- `ntmWitnessExists nReject x p` is `false` unconditionally for all `x` and `p`. -/
theorem ntmWitnessExists_nReject (x : Word) (p : Nat) :
    ntmWitnessExists nReject x p = false := by
  rw [Bool.eq_false_iff]
  intro h
  rcases (ntmWitnessExists_eq_true_iff _ _ _).mp h with ⟨w, _, hev⟩
  rw [evalNTM_nReject] at hev
  cases hev

/-- Constructive `TotalPS` proof system `fBaseD` for `D_lang` (`0`-BB). -/
noncomputable def fBaseD : TotalPS D_lang :=
  let pad0 := List.replicate (clockTrue 0) false
  let fallback : Word := encPair4 (bijNatToWord nTrue) (bijNatToWord nReject) [] pad0
  have hdef_A : D_A fallback = true := by
    have hd := decPair4_encPair4 (bijNatToWord nTrue) (bijNatToWord nReject) [] pad0
    dsimp only [D_A, fallback]
    rw [isEncPair4_encPair4, hd.1, hd.2.2.1, hd.2.2.2,
      (allFalse_eq_true_iff pad0).mpr (by simp [pad0]), Bool.and_self, Bool.true_and,
      wordToBijNat_bijNatToWord, ntmWitnessExists_eq_true_iff]
    exact ⟨[], Nat.zero_le _, evalNTM_nTrue [] pad0.length (by simp [pad0])⟩
  have hdef_B : D_B fallback = false := by
    have hd := decPair4_encPair4 (bijNatToWord nTrue) (bijNatToWord nReject) [] pad0
    dsimp only [D_B, fallback]
    rw [isEncPair4_encPair4, hd.2.1, hd.2.2.1, hd.2.2.2, wordToBijNat_bijNatToWord,
      ntmWitnessExists_nReject, Bool.and_false]
  have hfallback : D_lang fallback = true := by simp [D_lang, hdef_A, hdef_B]
  let fn : Word → Word := fun pf =>
    if isEncPair3 pf &&
        isEncPair4 (decPair_1 pf) && allFalse (decPair_4 (decPair_1 pf)) &&
        decide ((decPair_2 pf).length ≤ (decPair_4 (decPair_1 pf)).length) &&
        decide (evalBMCodeDecision (decPair_1 (decPair_1 pf))
          (pairWord (decPair_3 (decPair_1 pf)) (decPair_2 pf))
          (decPair_4 (decPair_1 pf)).length = some true) &&
        allNTMReject (decPair_2 (decPair_1 pf)) (decPair_3 (decPair_1 pf))
          (decPair_4 (decPair_1 pf)) (decPair_3 pf)
    then decPair_1 pf else fallback
  have hpoly : CorePolyTimeFn fn := by
    have hz := core_decPair_1 core_id
    have hev := core_eq_pred
      (core_evalBMCodeDecision_of_budget (core_decPair_1 hz)
        (core_pair (core_decPair_3 hz) (core_decPair_2 core_id)) (core_decPair_4 hz))
      (core_const [true])
    have hrej := core_allNTMReject (core_decPair_2 hz) (core_decPair_3 hz)
      (core_decPair_4 hz) (core_decPair_3 core_id)
    have hcond := core_and_pred (core_and_pred (core_and_pred (core_and_pred
      (core_and_pred (core_isEncPair3 core_id) (core_isEncPair4 hz))
      (core_allFalse (core_decPair_4 hz)))
      (core_lenLe (core_decPair_2 core_id) (core_decPair_4 hz))) hev) hrej
    refine (core_cond_word hcond hz (core_const fallback)).of_eq fun pf => ?_
    dsimp only [fn]
    rw [encodeOptBool_eq_true_decide]
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      dsimp only [fn]
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨_, h4⟩, hall⟩, hlen⟩, hev⟩, hrej⟩
        have hrej' := (allNTMReject_eq_true_iff _ _ _ _).mp hrej
        have hA : D_A (decPair_1 pf) = true := by
          simp only [D_A, h4, hall, Bool.and_self, Bool.true_and, ntmWitnessExists_eq_true_iff,
            evalNTM, bijNatToWord_wordToBijNat, decide_eq_true_eq]
          exact ⟨decPair_2 pf, hlen, hev⟩
        have hB : D_B (decPair_1 pf) = false := by
          simp [D_B, h4, hall, hrej'.2]
        simp [D_lang, hA, hB]
      · exact hfallback
    complete := fun z hz => by
      simp only [D_lang, Bool.and_eq_true, Bool.not_eq_true'] at hz
      rcases hz with ⟨hA, hB⟩
      simp only [D_A, Bool.and_eq_true, ntmWitnessExists_eq_true_iff, evalNTM,
        bijNatToWord_wordToBijNat, decide_eq_true_eq] at hA
      rcases hA with ⟨⟨h4, hall⟩, ⟨w, hw, hev⟩⟩
      have hB' : ntmWitnessExists (wordToBijNat (decPair_2 z)) (decPair_3 z) (decPair_4 z).length =
          false := by
        simp [D_B, h4, hall] at hB
        exact hB
      let bpad := List.replicate (2 ^ ((decPair_4 z).length + 1)) false
      let pf := encPair3 z w bpad
      refine ⟨pf, ?_⟩
      have hd := decPair3_encPair3 z w bpad
      have hrej : allNTMReject (decPair_2 z) (decPair_3 z) (decPair_4 z) bpad = true :=
        (allNTMReject_eq_true_iff _ _ _ _).mpr ⟨by simp [bpad], hB'⟩
      dsimp only [fn, pf]
      rw [isEncPair3_encPair3, hd.1, hd.2.1, hd.2.2, h4, hall, hrej]
      simp [hw, hev] }

/-- Constructive `TotalPS` proof system `hBaseCoD` for `coD_lang` (`0`-BB). -/
def hBaseCoD : TotalPS coD_lang :=
  let fallback : Word := []
  have hfallback : coD_lang fallback = true := by decide
  let fn : Word → Word := fun pf =>
    if pf.isEmpty then fallback
    else if pf.headD false then
      if isEncPair2 pf.tail then
        if isEncPair4 (decPair_1 pf.tail) && allFalse (decPair_4 (decPair_1 pf.tail)) then
          if (decPair_2 pf.tail).isEmpty then fallback
          else if (decPair_2 pf.tail).headD false then
            if allNTMReject (decPair_1 (decPair_1 pf.tail)) (decPair_3 (decPair_1 pf.tail))
                (decPair_4 (decPair_1 pf.tail)) (decPair_2 pf.tail).tail
            then decPair_1 pf.tail else fallback
          else
            if evalNTMCheck (decPair_2 (decPair_1 pf.tail)) (decPair_3 (decPair_1 pf.tail))
                (decPair_2 pf.tail).tail (decPair_4 (decPair_1 pf.tail))
            then decPair_1 pf.tail else fallback
        else fallback
      else fallback
    else if !(isEncPair4 pf.tail && allFalse (decPair_4 pf.tail)) then pf.tail else fallback
  have hpoly : CorePolyTimeFn fn := by
    have hz_tag0 := core_not_pred
      (core_and_pred (core_isEncPair4 core_tailW) (core_allFalse (core_decPair_4 core_tailW)))
    have hb0 := core_cond_word hz_tag0 core_tailW (core_const fallback)
    let rest := core_tailW
    have hz := core_decPair_1 rest
    have hcert := core_decPair_2 rest
    have hfmt := core_and_pred (core_isEncPair4 hz) (core_allFalse (core_decPair_4 hz))
    have hw := core_comp core_tailW hcert
    have hw_ok := core_evalNTMCheck (core_decPair_2 hz) (core_decPair_3 hz) hw (core_decPair_4 hz)
    have hrej := core_allNTMReject (core_decPair_1 hz) (core_decPair_3 hz) (core_decPair_4 hz) hw
    have hb1_inner := core_cond_word (core_isEmpty_pred hcert) (core_const fallback)
      (core_cond_word (core_headD_bool hcert)
        (core_cond_word hrej hz (core_const fallback))
        (core_cond_word hw_ok hz (core_const fallback)))
    have hb1 := core_cond_word (core_isEncPair2 rest)
      (core_cond_word hfmt hb1_inner (core_const fallback)) (core_const fallback)
    exact core_cond_word (core_isEmpty_pred core_id) (core_const fallback)
      (core_cond_word (core_headD_bool core_id) hb1 hb0)
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      cases pf with
      | nil => exact hfallback
      | cons b bs =>
          cases b <;> dsimp only [fn]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            by_cases h : (isEncPair4 bs && allFalse (decPair_4 bs)) = true
            · have hf : (!(isEncPair4 bs && allFalse (decPair_4 bs))) = false := by
                simp [h]
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              exact hfallback
            · have ht : (!(isEncPair4 bs && allFalse (decPair_4 bs))) = true := by
                simp [Bool.eq_false_iff.mpr h]
              simp only [ht, ↓reduceIte, coD_lang, D_lang, Bool.not_and, Bool.not_not]
              rw [Bool.or_eq_true]
              left
              simp only [Bool.and_eq_true, not_and] at h
              by_cases h4 : isEncPair4 bs = true
              · have hp : allFalse (decPair_4 bs) = false := Bool.eq_false_iff.mpr (h h4)
                dsimp only [D_A]; rw [hp, Bool.and_false, Bool.false_and]; rfl
              · have h4f : isEncPair4 bs = false := Bool.eq_false_iff.mpr h4
                dsimp only [D_A]; rw [h4f, Bool.false_and, Bool.false_and]; rfl
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            by_cases h2 : isEncPair2 bs = true
            · simp only [h2, ↓reduceIte]
              by_cases hf : (isEncPair4 (decPair_1 bs) && allFalse (decPair_4 (decPair_1 bs))) = true
              · simp only [hf, ↓reduceIte]
                have hf' := (Bool.and_eq_true _ _).mp hf
                by_cases he : (decPair_2 bs).isEmpty = true
                · simp only [he, ↓reduceIte]; exact hfallback
                · simp only [he, Bool.false_eq_true, ↓reduceIte]
                  by_cases hd : (decPair_2 bs).headD false = true
                  · simp only [hd, ↓reduceIte]
                    by_cases hrej : allNTMReject (decPair_1 (decPair_1 bs))
                        (decPair_3 (decPair_1 bs)) (decPair_4 (decPair_1 bs))
                        (decPair_2 bs).tail = true
                    · simp only [hrej, ↓reduceIte]
                      have hrej' := (allNTMReject_eq_true_iff (decPair_1 (decPair_1 bs))
                        (decPair_3 (decPair_1 bs)) (decPair_4 (decPair_1 bs))
                        (decPair_2 bs).tail).mp hrej
                      have hA : D_A (decPair_1 bs) = false := by
                        dsimp only [D_A]; rw [hf'.1, hf'.2, hrej'.2]; rfl
                      simp [coD_lang, D_lang, hA]
                    · have hrejf : allNTMReject (decPair_1 (decPair_1 bs))
                          (decPair_3 (decPair_1 bs)) (decPair_4 (decPair_1 bs))
                          (decPair_2 bs).tail = false := Bool.eq_false_iff.mpr hrej
                      simp only [hrejf, Bool.false_eq_true, ↓reduceIte]; exact hfallback
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                    by_cases hntm : evalNTMCheck (decPair_2 (decPair_1 bs))
                        (decPair_3 (decPair_1 bs)) (decPair_2 bs).tail
                        (decPair_4 (decPair_1 bs)) = true
                    · simp only [hntm, ↓reduceIte]
                      have hntm' := (evalNTMCheck_eq_true_iff (decPair_2 (decPair_1 bs))
                        (decPair_3 (decPair_1 bs)) (decPair_2 bs).tail
                        (decPair_4 (decPair_1 bs))).mp hntm
                      have hB : D_B (decPair_1 bs) = true := by
                        have hex := (ntmWitnessExists_eq_true_iff
                          (wordToBijNat (decPair_2 (decPair_1 bs)))
                          (decPair_3 (decPair_1 bs)) (decPair_4 (decPair_1 bs)).length).mpr
                          ⟨(decPair_2 bs).tail, hntm'.1, hntm'.2⟩
                        dsimp only [D_B]; rw [hf'.1, hf'.2, hex]; rfl
                      simp [coD_lang, D_lang, hB]
                    · have hntmf : evalNTMCheck (decPair_2 (decPair_1 bs))
                          (decPair_3 (decPair_1 bs)) (decPair_2 bs).tail
                          (decPair_4 (decPair_1 bs)) = false := Bool.eq_false_iff.mpr hntm
                      simp only [hntmf, Bool.false_eq_true, ↓reduceIte]; exact hfallback
              · have hff : (isEncPair4 (decPair_1 bs) &&
                    allFalse (decPair_4 (decPair_1 bs))) = false := Bool.eq_false_iff.mpr hf
                simp only [hff, Bool.false_eq_true, ↓reduceIte]; exact hfallback
            · have h2f : isEncPair2 bs = false := Bool.eq_false_iff.mpr h2
              simp only [h2f, Bool.false_eq_true, ↓reduceIte]; exact hfallback
    complete := fun z hz => by
      by_cases hfmt : isEncPair4 z = true ∧ allFalse (decPair_4 z) = true
      · simp only [coD_lang, D_lang, Bool.not_and, Bool.not_not] at hz
        rcases (Bool.or_eq_true _ _).mp hz with hA | hB
        · have hA' : ntmWitnessExists (wordToBijNat (decPair_1 z)) (decPair_3 z)
              (decPair_4 z).length = false := by
            dsimp only [D_A] at hA
            rw [hfmt.1, hfmt.2, Bool.and_self, Bool.true_and] at hA
            simpa using hA
          let bpad := List.replicate (2 ^ ((decPair_4 z).length + 1)) false
          refine ⟨true :: encPair2 z (true :: bpad), ?_⟩
          have hd := decPair2_encPair2 z (true :: bpad)
          have hrej : allNTMReject (decPair_1 z) (decPair_3 z) (decPair_4 z) bpad = true :=
            (allNTMReject_eq_true_iff _ _ _ _).mpr ⟨by simp [bpad], hA'⟩
          dsimp only [fn]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons, isEncPair2_encPair2, hd.1, hd.2,
            hfmt.1, hfmt.2, Bool.and_self, hrej]
        · have hB' : ntmWitnessExists (wordToBijNat (decPair_2 z)) (decPair_3 z)
              (decPair_4 z).length = true := by
            dsimp only [D_B] at hB
            rw [hfmt.1, hfmt.2, Bool.and_self, Bool.true_and] at hB
            exact hB
          rcases (ntmWitnessExists_eq_true_iff _ _ _).mp hB' with ⟨w, hw, hev⟩
          refine ⟨true :: encPair2 z (false :: w), ?_⟩
          have hd := decPair2_encPair2 z (false :: w)
          have hntm : evalNTMCheck (decPair_2 z) (decPair_3 z) w (decPair_4 z) = true :=
            (evalNTMCheck_eq_true_iff _ _ _ _).mpr ⟨hw, by
              simpa [bijNatToWord_wordToBijNat] using hev⟩
          dsimp only [fn]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons, isEncPair2_encPair2, hd.1, hd.2,
            hfmt.1, hfmt.2, Bool.and_self, hntm]
      · refine ⟨false :: z, ?_⟩
        dsimp only [fn]
        simp [hfmt] }

end BaseProofSystemsAndConstants

section ColdP2BoundaryFixes

/-- Cold-P2 fix (`Obs 8/10`): the corrected exponent `max 1 (3 * a)` is always positive even
when `a = 0`, preventing sublinear bound collapse `(|x| + 2)^0 = 1`. -/
theorem obs8_exponent_bound (a n : Nat) :
    1 ≤ max 1 (3 * a) ∧ 3 * a ≤ max 1 (3 * a) ∧ (n + 2) ^ 1 ≤ (n + 2) ^ (max 1 (3 * a)) :=
  ⟨le_max_left _ _, le_max_right _ _, Nat.pow_le_pow_right (by omega) (le_max_left _ _)⟩

/-- Cold-P2 fix (`Obs 15/18`): `9 * (max 1 a)^2 * (max 1 b) + 1` remains `≥ 1` and dominates
both `a` and `b` even at `a = 0`, `b = 0`, or `a = 1, b = 0`. -/
theorem obs15_exponent_bound (a b : Nat) :
    1 ≤ 9 * (max 1 a) ^ 2 * (max 1 b) + 1 ∧
      3 * max 1 a + max 1 b + 1 ≤ 9 * (max 1 a) ^ 2 * (max 1 b) + 1 := by
  have ha : 1 ≤ max 1 a := le_max_left _ _
  have hb : 1 ≤ max 1 b := le_max_left _ _
  have ha2 : max 1 a ≤ (max 1 a) ^ 2 := by nlinarith
  have h1 : 3 * max 1 a ≤ 3 * ((max 1 a) ^ 2 * max 1 b) := by nlinarith
  have h2 : max 1 b ≤ (max 1 a) ^ 2 * max 1 b := by nlinarith
  have h4 : 3 * max 1 a + max 1 b + 1 ≤ 4 * ((max 1 a) ^ 2 * max 1 b) + 1 := by omega
  have h5 : 4 * ((max 1 a) ^ 2 * max 1 b) ≤ 9 * (max 1 a) ^ 2 * max 1 b := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Cold-P2 fix (`Claim 24`): `\img(f) = D_lang` (not `\overline{D_lang}`), so if `u ∉ D_lang`
then `u ∉ \img(f)`. -/
theorem claim24_img_f_eq_D (f : TotalPS D_lang) :
    ∀ z : Word, (∃ pf : Word, f.fn pf = z) ↔ D_lang z = true :=
  fun z => ⟨fun ⟨pf, h⟩ => h ▸ f.sound pf, f.complete z⟩

/-- Cold-P2 fix (`Claim 25` / `z(y')` delimiter): the tagged input `q_c = false :: ⟨a_w, b_w, y'⟩`
for `F_c` includes the `<a_w, b_w,` fields and has exact length `2 * (|a_w| + |b_w| + |y'|) + 7`,
strictly dominating `|false :: y'|`. -/
theorem claim25_z_delimiter_length_bound (a b : Nat) (y' : Word) :
    let q_c := false :: encPair3 (bijNatToWord a) (bijNatToWord b) y'
    q_c.length = 2 * ((bijNatToWord a).length + (bijNatToWord b).length + y'.length) + 7 ∧
      (false :: y').length ≤ q_c.length := by
  intro q_c
  dsimp only [q_c]
  simp only [List.length_cons, encPair3_length]
  omega

/-- Cold-P2 fix (`h` unary pad exponent at `c = 0`): `max 1 (bijNatToWord c).length ≥ 1` and
never collapses to `0` when `c = 0` (`|bijNatToWord 0| = 0`), while remaining `≤ |c| + 1` and
`≤ c + 1`. -/
theorem h_pad_nonzero_at_c_zero (c : Nat) :
    1 ≤ max 1 (bijNatToWord c).length ∧
      max 1 (bijNatToWord c).length ≤ (bijNatToWord c).length + 1 ∧
      max 1 (bijNatToWord c).length ≤ c + 1 := by
  have hc := bijNatToWord_length_le c
  omega

end ColdP2BoundaryFixes

section MachineAAndFStar

/-- Verifier predicate `V_A` for `Machine A` (`[Egidy23]` Obs 8 / Claim 9).
On `pairWord x_A w_A`, expects `x_A = ⟨a_w, j_w, y'⟩` and `w_A = ⟨cap_Fa, u_Fa, w_j⟩` with:
- `cap_Fa` length `= T_F (wordToBijNat a_w) |y'|`,
- `u_Fa = F_a(y') = ⟨i_w, j_w, x', 0^p⟩`,
- `w_j` witnessing `x' ∈ L^p(N_j)`. -/
def vaPred (z : Word) : Bool :=
  isEncPair3 (fstWord z) && isEncPair3 (sndWord z) &&
    cappedCExpCheck (decPair_1 (sndWord z)) [] (decPair_1 (fstWord z))
      (decPair_3 (fstWord z) ++ [false]) &&
    (decPair_2 (sndWord z) ==
      evalFWithCap (decPair_1 (fstWord z)) (decPair_3 (fstWord z)) (decPair_1 (sndWord z))) &&
    isEncPair4 (decPair_2 (sndWord z)) && allFalse (decPair_4 (decPair_2 (sndWord z))) &&
    (decPair_2 (decPair_2 (sndWord z)) == decPair_2 (fstWord z)) &&
    evalNTMCheck (decPair_2 (fstWord z)) (decPair_3 (decPair_2 (sndWord z)))
      (decPair_3 (sndWord z)) (decPair_4 (decPair_2 (sndWord z)))

/-- `vaPred` lies in `CorePolyTimeFn`. -/
theorem core_vaPred : CorePolyTimeFn (fun z => [vaPred z]) := by
  have hx := core_fst
  have hw := core_snd
  have ha := core_decPair_1 hx
  have hj := core_decPair_2 hx
  have hy := core_decPair_3 hx
  have hcap := core_decPair_1 hw
  have hu := core_decPair_2 hw
  have hwj := core_decPair_3 hw
  have h1 := core_and_pred (core_isEncPair3 hx) (core_isEncPair3 hw)
  have h2 := core_cappedCExpCheck hcap (core_const [])
    ha (core_append hy (core_const [false]))
  have h3 := core_eq hu (core_evalFWithCap ha hy hcap)
  have h4 := core_isEncPair4 hu
  have h5 := core_allFalse (core_decPair_4 hu)
  have h6 := core_eq (core_decPair_2 hu) hj
  have h7 := core_evalNTMCheck hj (core_decPair_3 hu) hwj (core_decPair_4 hu)
  have h12 := core_and_pred h1 h2
  have h12_3 := core_and_pred h12 h3
  have h12_4 := core_and_pred h12_3 h4
  have h12_5 := core_and_pred h12_4 h5
  have h12_6 := core_and_pred h12_5 h6
  have h12_7 := core_and_pred h12_6 h7
  exact h12_7.of_eq fun z => by
    dsimp only [vaPred]

/-- Fixed `BinaryMachine` decider witness for `vaPred`. -/
noncomputable def bmWitnessA : BMDeciderWitness vaPred :=
  bmDeciderWitnessOfCore core_vaPred

/-- Fixed universal NTM index `a_1` of `Machine A` (`[Egidy23]` Obs 8). -/
noncomputable def a_1 : Nat :=
  wordToBijNat (encBMProg bmWitnessA.prog)

/-- Leading constant `K_cA` for `Machine A`'s uniform clock. -/
noncomputable def K_cA : Nat :=
  bmWitnessA.coeff * 29 ^ bmWitnessA.deg + 14

/-- Exponent factor `K_dA` for `Machine A`'s uniform clock (`≥ 1`). -/
noncomputable def K_dA : Nat :=
  bmWitnessA.deg + 1

/-- Exponent unary word `0^{K_dA * |a_w| + K_dA}` for `Machine A`'s `cappedCExpCheck` clock. -/
noncomputable def clockAExp (a_w : Word) : Word :=
  List.replicate (K_dA * a_w.length + K_dA) false

/-- `clockAExp` lies in `CorePolyTimeFn` as a function of `a_w`. -/
theorem core_clockAExp {fa : Word → Word} (ha : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun u => clockAExp (fa u)) := by
  have hmul := core_unaryLenMul (core_const (List.replicate K_dA false)) ha
  have hadd := core_append hmul (core_const (List.replicate K_dA false))
  have hf := core_unaryOfLen hadd
  refine hf.of_eq fun u => ?_
  simp [clockAExp, unaryOfLen]

/-- Exact unary length `clockALen a_w x_A` for `Machine A`'s clock (`Obs 8`). -/
noncomputable def clockALen (a_w x_A : Word) : Nat :=
  (K_cA + 1) * (x_A.length + 1) ^ (K_dA * a_w.length + K_dA)

/-- `clockA` check via `cappedCExpCheck` characterizes `pad.length = clockALen a_w x_A`. -/
theorem clockALen_eq_capLen (a_w x_A pad : Word) :
    cappedCExpCheck pad (List.replicate K_cA false) (clockAExp a_w) x_A = true ↔
      pad.length = clockALen a_w x_A := by
  rw [cappedCExpCheck_eq_true_iff]
  have hexp : 1 ≤ K_dA * a_w.length + K_dA := by simp [K_dA]; omega
  simp [clockALen, clockAExp, Nat.max_eq_right hexp]

private theorem clockALen_dominates_va {a_w j_w y' cap_Fa u_Fa w_j : Word}
    (hcap : cap_Fa.length = T_F (wordToBijNat a_w) y'.length)
    (hu : u_Fa = evalFWithCap a_w y' cap_Fa)
    (hwj : w_j.length ≤ (decPair_4 u_Fa).length) (h4 : isEncPair4 u_Fa = true) :
    (encPair3 cap_Fa u_Fa w_j).length ≤ clockALen a_w (encPair3 a_w j_w y') ∧
      bmWitnessA.coeff * ((pairWord (encPair3 a_w j_w y') (encPair3 cap_Fa u_Fa w_j)).length + 1) ^
          bmWitnessA.deg ≤ clockALen a_w (encPair3 a_w j_w y') := by
  let x_A := encPair3 a_w j_w y'
  let w_A := encPair3 cap_Fa u_Fa w_j
  let E := max 1 a_w.length
  have hxA_len : x_A.length = 2 * (a_w.length + j_w.length + y'.length) + 6 :=
    encPair3_length _ _ _
  have hy_le : y'.length + 2 ≤ x_A.length + 1 := by omega
  have h1x : 1 ≤ x_A.length + 1 := by omega
  have h1pow : 1 ≤ (x_A.length + 1) ^ E := Nat.one_le_pow _ _ h1x
  have hcap_le : cap_Fa.length ≤ (x_A.length + 1) ^ E := by
    rw [hcap, T_F, bijNatToWord_wordToBijNat]
    exact Nat.pow_le_pow_left hy_le E
  have hu_le : u_Fa.length ≤ (x_A.length + 1) ^ E := by
    rw [hu, evalFWithCap_eq_univEvalF hcap]
    exact le_trans (univEvalF_length_le _ _) (by
      rw [T_F, bijNatToWord_wordToBijNat]
      exact Nat.pow_le_pow_left hy_le E)
  have hd4_le : (decPair_4 u_Fa).length ≤ u_Fa.length := by
    rcases (isEncPair4_eq_true_iff u_Fa).mp h4 with ⟨a0, b0, c0, d0, rfl⟩
    rw [(decPair4_encPair4 _ _ _ _).2.2.2, encPair4_length]
    omega
  have hwj_le : w_j.length ≤ (x_A.length + 1) ^ E := le_trans (le_trans hwj hd4_le) hu_le
  have hwA_le : w_A.length ≤ 12 * (x_A.length + 1) ^ E := by
    dsimp only [w_A]
    rw [encPair3_length]
    omega
  have hx_pow : x_A.length ≤ (x_A.length + 1) ^ E :=
    le_trans (Nat.le_succ _) (Nat.le_self_pow (by simp [E]) (x_A.length + 1))
  have hpair_le : (pairWord x_A w_A).length + 1 ≤ 29 * (x_A.length + 1) ^ E := by
    rw [pairWord_length]
    omega
  have hE_exp : bmWitnessA.deg * E ≤ K_dA * a_w.length + K_dA := by
    dsimp only [K_dA, E]
    rcases Nat.le_total 1 a_w.length with h | h
    · have : max 1 a_w.length = a_w.length := max_eq_right h
      rw [this]
      nlinarith
    · have : max 1 a_w.length = 1 := max_eq_left h
      rw [this]
      omega
  have hpow_E : (x_A.length + 1) ^ E ≤ (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) :=
    Nat.pow_le_pow_right h1x (by
      dsimp only [E, K_dA]
      rcases Nat.le_total 1 a_w.length with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; omega)
  have hpow_deg : ((pairWord x_A w_A).length + 1) ^ bmWitnessA.deg ≤
      29 ^ bmWitnessA.deg * (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) := by
    calc
      ((pairWord x_A w_A).length + 1) ^ bmWitnessA.deg
          ≤ (29 * (x_A.length + 1) ^ E) ^ bmWitnessA.deg := Nat.pow_le_pow_left hpair_le _
      _ = 29 ^ bmWitnessA.deg * (x_A.length + 1) ^ (E * bmWitnessA.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 29 ^ bmWitnessA.deg * (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) := by
          rw [Nat.mul_comm E bmWitnessA.deg]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x hE_exp)
  constructor
  · dsimp only [clockALen, K_cA]
    calc
      w_A.length ≤ 12 * (x_A.length + 1) ^ E := hwA_le
      _ ≤ 12 * (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) := Nat.mul_le_mul_left _ hpow_E
      _ ≤ (bmWitnessA.coeff * 29 ^ bmWitnessA.deg + 14 + 1) *
            (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) :=
          Nat.mul_le_mul_right _ (by omega)
  · dsimp only [clockALen, K_cA]
    calc
      bmWitnessA.coeff * ((pairWord x_A w_A).length + 1) ^ bmWitnessA.deg
          ≤ bmWitnessA.coeff * (29 ^ bmWitnessA.deg *
              (x_A.length + 1) ^ (K_dA * a_w.length + K_dA)) := Nat.mul_le_mul_left _ hpow_deg
      _ = (bmWitnessA.coeff * 29 ^ bmWitnessA.deg) *
            (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) := by ring
      _ ≤ (bmWitnessA.coeff * 29 ^ bmWitnessA.deg + 14 + 1) *
            (x_A.length + 1) ^ (K_dA * a_w.length + K_dA) :=
          Nat.mul_le_mul_right _ (by omega)

-- Direct `a_1` acceptance helper avoiding `whnf` unfolding of `bmWitnessA`.
private theorem evalNTM_a1_of_vaPred (x_A w_A : Word) (p : Nat)
    (hp : bmWitnessA.coeff * ((pairWord x_A w_A).length + 1) ^ bmWitnessA.deg ≤ p)
    (hv : vaPred (pairWord x_A w_A) = true) :
    evalNTM a_1 x_A w_A p = true :=
  evalNTM_of_bmDecider bmWitnessA x_A w_A p hp hv

/-- `[Egidy23]` Claim 9 (`Machine A` semantic characterization): `Machine A` accepts
`x_A = ⟨a_w, j_w, y'⟩` within `clockALen a_w x_A` steps iff `F_{a}(y') = ⟨i_w, j_w, x', 0^p⟩`
for some `i_w, x', p` with `x' ∈ L^p(N_j)`. -/
theorem claim9_machineA_iff (a_w j_w y' : Word) :
    ntmWitnessExists a_1 (encPair3 a_w j_w y') (clockALen a_w (encPair3 a_w j_w y')) = true ↔
      ∃ i_w x' pad_w : Word,
        univEvalF (wordToBijNat a_w) y' = encPair4 i_w j_w x' pad_w ∧
          allFalse pad_w = true ∧
          ntmWitnessExists (wordToBijNat j_w) x' pad_w.length = true := by
  rw [ntmWitnessExists_eq_true_iff]
  constructor
  · rintro ⟨w_A, _, hev⟩
    have hv := evalNTM_sound_bmDecider bmWitnessA (encPair3 a_w j_w y') w_A
      (clockALen a_w (encPair3 a_w j_w y')) hev
    dsimp only [vaPred] at hv
    rw [fstWord_pairWord, sndWord_pairWord] at hv
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcap⟩, hu_eq⟩, h4⟩, hall⟩, hj_eq⟩, hntm⟩
    simp only [beq_iff_eq] at hu_eq hj_eq
    have hxj := decPair3_encPair3 a_w j_w y'
    rw [hxj.1, hxj.2.2] at hcap hu_eq
    rw [hxj.2.1] at hj_eq hntm
    rw [T_F_eq_capLen] at hcap
    rw [evalFWithCap_eq_univEvalF hcap] at hu_eq
    rcases (isEncPair4_eq_true_iff (decPair_2 w_A)).mp h4 with ⟨i_w, j_w', x', pad_w, hu4⟩
    have hd4 := decPair4_encPair4 i_w j_w' x' pad_w
    rw [hu4, hd4.2.1] at hj_eq
    rw [hj_eq] at hu4
    have hd4' := decPair4_encPair4 i_w j_w x' pad_w
    rw [hu4] at hu_eq hall hntm
    rw [hd4'.2.2.2] at hall
    rw [hd4'.2.2.2, hd4'.2.2.1] at hntm
    have hntm' := (evalNTMCheck_eq_true_iff j_w x' (decPair_3 w_A) pad_w).mp hntm
    refine ⟨i_w, x', pad_w, hu_eq.symm, hall, (ntmWitnessExists_eq_true_iff _ _ _).mpr ?_⟩
    exact ⟨decPair_3 w_A, hntm'.1, hntm'.2⟩
  · rintro ⟨i_w, x', pad_w, hF, hall, hntm⟩
    rcases (ntmWitnessExists_eq_true_iff _ _ _).mp hntm with ⟨w_j, hwj, hev⟩
    let cap_Fa := List.replicate (T_F (wordToBijNat a_w) y'.length) false
    have hcap_len : cap_Fa.length = T_F (wordToBijNat a_w) y'.length := by simp [cap_Fa]
    let u_Fa := encPair4 i_w j_w x' pad_w
    have hu_eq : u_Fa = evalFWithCap a_w y' cap_Fa := by
      rw [evalFWithCap_eq_univEvalF hcap_len, hF]
    have h4 : isEncPair4 u_Fa = true := isEncPair4_encPair4 _ _ _ _
    have hdom := clockALen_dominates_va (a_w := a_w) (j_w := j_w) (y' := y') (w_j := w_j)
      hcap_len hu_eq (by
        dsimp only [u_Fa]
        rw [(decPair4_encPair4 i_w j_w x' pad_w).2.2.2]
        exact hwj) h4
    have hvac : vaPred (pairWord (encPair3 a_w j_w y') (encPair3 cap_Fa u_Fa w_j)) = true := by
      have hx3 := decPair3_encPair3 a_w j_w y'
      have hw3 := decPair3_encPair3 cap_Fa u_Fa w_j
      have hcap_chk : cappedCExpCheck cap_Fa [] a_w (y' ++ [false]) = true :=
        (T_F_eq_capLen a_w y' cap_Fa).mpr hcap_len
      have hd4 := decPair4_encPair4 i_w j_w x' pad_w
      have hntm_chk : evalNTMCheck j_w x' w_j pad_w = true :=
        (evalNTMCheck_eq_true_iff j_w x' w_j pad_w).mpr ⟨hwj, hev⟩
      dsimp only [vaPred, u_Fa]
      rw [fstWord_pairWord, sndWord_pairWord, isEncPair3_encPair3, isEncPair3_encPair3,
        hx3.1, hx3.2.1, hx3.2.2, hw3.1, hw3.2.1, hw3.2.2, hcap_chk, ← hu_eq, h4,
        hd4.2.2.2, hall, hd4.2.1, hd4.2.2.1, hntm_chk]
      simp only [beq_self_eq_true, Bool.and_self]
    refine ⟨encPair3 cap_Fa u_Fa w_j, ?_, ?_⟩
    · exact hdom.1
    · exact evalNTM_a1_of_vaPred (encPair3 a_w j_w y') (encPair3 cap_Fa u_Fa w_j)
        (clockALen a_w (encPair3 a_w j_w y')) hdom.2 hvac

/-- Output constructor of `f_*` (`[Egidy23]` Obs 10) for fixed `a : Nat`. -/
noncomputable def fStarTarget (a_w j_w y' : Word) : Word :=
  let x_A := encPair3 a_w j_w y'
  encPair4 (bijNatToWord a_1) (bijNatToWord nReject) x_A
    (unaryPoly (K_cA + 1) (K_dA * a_w.length + K_dA) x_A)

/-- Function of `f_a` (`[Egidy23]` Obs 10) for fixed `a : Nat`.
Tag `true :: pf'` delegates to `fBaseD`; tag `false :: pf'` checks `pf' = ⟨a_w, y_w, y'⟩` with
`a_w = bijNatToWord a`, `u = univEvalF a y' = ⟨i_w, j_w, x', 0^p⟩`, and `y_w` witnessing
`x' ∈ L^p(N_i)`, emitting `fStarTarget a_w j_w y'`. -/
noncomputable def fStarFn (a : Nat) (pf : Word) : Word :=
  if pf.isEmpty then fBaseD.fn []
  else if pf.headD false then fBaseD.fn pf.tail
  else
    if isEncPair3 pf.tail && (decPair_1 pf.tail == bijNatToWord a) &&
        isEncPair4 (univEvalF a (decPair_3 pf.tail)) &&
        allFalse (decPair_4 (univEvalF a (decPair_3 pf.tail))) &&
        evalNTMCheck (decPair_1 (univEvalF a (decPair_3 pf.tail)))
          (decPair_3 (univEvalF a (decPair_3 pf.tail))) (decPair_2 pf.tail)
          (decPair_4 (univEvalF a (decPair_3 pf.tail)))
    then fStarTarget (decPair_1 pf.tail) (decPair_2 (univEvalF a (decPair_3 pf.tail)))
        (decPair_3 pf.tail)
    else fBaseD.fn []

/-- `fStarFn a` lies in `CorePolyTimeFn` (`[Egidy23]` Obs 10). -/
theorem core_fStarFn (a : Nat) : CorePolyTimeFn (fStarFn a) := by
  have ha_w := core_decPair_1 core_tailW
  have hy_w := core_decPair_2 core_tailW
  have hy' := core_decPair_3 core_tailW
  have hu := core_comp (prop1_univEvalF_core a) hy'
  have hcond := core_and_pred (core_and_pred (core_and_pred (core_and_pred
    (core_isEncPair3 core_tailW) (core_eq ha_w (core_const (bijNatToWord a))))
    (core_isEncPair4 hu)) (core_allFalse (core_decPair_4 hu)))
    (core_evalNTMCheck (core_decPair_1 hu) (core_decPair_3 hu) hy_w (core_decPair_4 hu))
  let xAFn : Word → Word := fun pf =>
    encPair3 (decPair_1 pf.tail) (decPair_2 (univEvalF a (decPair_3 pf.tail))) (decPair_3 pf.tail)
  have hxA : CorePolyTimeFn xAFn := core_encPair3 ha_w (core_decPair_2 hu) hy'
  have hpadA : CorePolyTimeFn (fun pf =>
      unaryPoly (K_cA + 1) (K_dA * (bijNatToWord a).length + K_dA) (xAFn pf)) :=
    core_unaryPoly (K_cA + 1) (K_dA * (bijNatToWord a).length + K_dA) hxA
  have htarg : CorePolyTimeFn (fun pf =>
      encPair4 (bijNatToWord a_1) (bijNatToWord nReject) (xAFn pf)
        (unaryPoly (K_cA + 1) (K_dA * (bijNatToWord a).length + K_dA) (xAFn pf))) :=
    core_encPair4 (core_const _) (core_const _) hxA hpadA
  have hb0 := core_cond_word hcond htarg (core_const (fBaseD.fn []))
  have hb1 := core_comp fBaseD.poly core_tailW
  have hmain := core_cond_word (core_isEmpty_pred core_id) (core_const (fBaseD.fn []))
    (core_cond_word (core_headD_bool core_id) hb1 hb0)
  refine hmain.of_eq fun pf => ?_
  by_cases he : pf.isEmpty = true
  · simp [fStarFn, he]
  · have hef : pf.isEmpty = false := Bool.eq_false_iff.mpr he
    by_cases hh : pf.headD false = true
    · simp only [fStarFn, hef, Bool.false_eq_true, ↓reduceIte, hh]
    · have hhf : pf.headD false = false := Bool.eq_false_iff.mpr hh
      simp only [fStarFn, hef, hhf, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : (isEncPair3 pf.tail && (decPair_1 pf.tail == bijNatToWord a) &&
          isEncPair4 (univEvalF a (decPair_3 pf.tail)) &&
          allFalse (decPair_4 (univEvalF a (decPair_3 pf.tail))) &&
          evalNTMCheck (decPair_1 (univEvalF a (decPair_3 pf.tail)))
            (decPair_3 (univEvalF a (decPair_3 pf.tail))) (decPair_2 pf.tail)
            (decPair_4 (univEvalF a (decPair_3 pf.tail)))) = true
      · simp only [hc, ↓reduceIte]
        have ha_eq : decPair_1 pf.tail = bijNatToWord a := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact hc.1.1.1.2
        dsimp only [fStarTarget, xAFn]
        rw [ha_eq]
      · have hcf : (isEncPair3 pf.tail && (decPair_1 pf.tail == bijNatToWord a) &&
            isEncPair4 (univEvalF a (decPair_3 pf.tail)) &&
            allFalse (decPair_4 (univEvalF a (decPair_3 pf.tail))) &&
            evalNTMCheck (decPair_1 (univEvalF a (decPair_3 pf.tail)))
              (decPair_3 (univEvalF a (decPair_3 pf.tail))) (decPair_2 pf.tail)
              (decPair_4 (univEvalF a (decPair_3 pf.tail)))) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-- Fast algebraic reduction of `D_A` on well-formed 4-tuples without `whnf` unfolding. -/
theorem d_A_encPair4 {i_w j_w x' pad_w : Word} (hp : allFalse pad_w = true) :
    D_A (encPair4 i_w j_w x' pad_w) =
      ntmWitnessExists (wordToBijNat i_w) x' pad_w.length := by
  have hd := decPair4_encPair4 i_w j_w x' pad_w
  dsimp only [D_A]
  rw [isEncPair4_encPair4, hd.1, hd.2.2.1, hd.2.2.2, hp, Bool.and_self, Bool.true_and]

/-- Fast algebraic reduction of `D_B` on well-formed 4-tuples without `whnf` unfolding. -/
theorem d_B_encPair4 {i_w j_w x' pad_w : Word} (hp : allFalse pad_w = true) :
    D_B (encPair4 i_w j_w x' pad_w) =
      ntmWitnessExists (wordToBijNat j_w) x' pad_w.length := by
  have hd := decPair4_encPair4 i_w j_w x' pad_w
  dsimp only [D_B]
  rw [isEncPair4_encPair4, hd.2.1, hd.2.2.1, hd.2.2.2, hp, Bool.and_self, Bool.true_and]

/-- When `univEvalF a` is sound for `coD_lang`, `fStar a` is a sound and complete `TotalPS D_lang`
(`[Egidy23]` Claim 13). -/
noncomputable def fStar (a : Nat) (hsound : ∀ y' : Word, coD_lang (univEvalF a y') = true) :
    TotalPS D_lang :=
  { fn := fStarFn a
    poly := core_fStarFn a
    sound := fun pf => by
      cases pf with
      | nil => exact fBaseD.sound []
      | cons b bs =>
          cases b
          · dsimp only [fStarFn]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            by_cases h : (isEncPair3 bs && (decPair_1 bs == bijNatToWord a) &&
                isEncPair4 (univEvalF a (decPair_3 bs)) &&
                allFalse (decPair_4 (univEvalF a (decPair_3 bs))) &&
                evalNTMCheck (decPair_1 (univEvalF a (decPair_3 bs)))
                  (decPair_3 (univEvalF a (decPair_3 bs))) (decPair_2 bs)
                  (decPair_4 (univEvalF a (decPair_3 bs)))) = true
            · simp only [h, ↓reduceIte]
              generalize hu_eq : univEvalF a (decPair_3 bs) = u at h ⊢
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨_, ha_eq⟩, h4⟩, hall⟩, hntm⟩
              rcases (isEncPair4_eq_true_iff u).mp h4 with ⟨i_w, j_w, x', pad_w, hu4⟩
              have hd4 := decPair4_encPair4 i_w j_w x' pad_w
              have hall_pad : allFalse pad_w = true := by rwa [hu4, hd4.2.2.2] at hall
              have hntm' := (evalNTMCheck_eq_true_iff (decPair_1 u) (decPair_3 u)
                (decPair_2 bs) (decPair_4 u)).mp hntm
              have hi_ntm : ntmWitnessExists (wordToBijNat i_w) x' pad_w.length = true :=
                (ntmWitnessExists_eq_true_iff _ _ _).mpr ⟨decPair_2 bs, by
                  rw [hu4, hd4.2.2.2] at hntm'; exact hntm'.1, by
                  rw [hu4, hd4.1, hd4.2.2.1, hd4.2.2.2] at hntm'; exact hntm'.2⟩
              have hDA_u : D_A u = true := by
                rw [hu4, d_A_encPair4 hall_pad, hi_ntm]
              have hco : coD_lang u = true := by rw [← hu_eq]; exact hsound (decPair_3 bs)
              simp only [coD_lang, D_lang, Bool.not_and, Bool.not_not] at hco
              have hDB_u : D_B u = true := by
                rcases Bool.or_eq_true _ _ |>.mp hco with hAf | hBt
                · rw [hDA_u] at hAf; cases hAf
                · exact hBt
              have hj_ntm : ntmWitnessExists (wordToBijNat j_w) x' pad_w.length = true := by
                rw [hu4, d_B_encPair4 hall_pad] at hDB_u
                exact hDB_u
              have hA_acc : ntmWitnessExists a_1 (encPair3 (decPair_1 bs) j_w (decPair_3 bs))
                  (clockALen (decPair_1 bs) (encPair3 (decPair_1 bs) j_w (decPair_3 bs))) =
                    true := by
                have hF_eq : univEvalF (wordToBijNat (decPair_1 bs)) (decPair_3 bs) =
                    encPair4 i_w j_w x' pad_w := by
                  rw [ha_eq, wordToBijNat_bijNatToWord, hu_eq, hu4]
                exact (claim9_machineA_iff (decPair_1 bs) j_w (decPair_3 bs)).mpr
                  ⟨i_w, x', pad_w, hF_eq, hall_pad, hj_ntm⟩
              let tPad := unaryPoly (K_cA + 1) (K_dA * (decPair_1 bs).length + K_dA)
                (encPair3 (decPair_1 bs) j_w (decPair_3 bs))
              have htLen : tPad.length =
                  clockALen (decPair_1 bs) (encPair3 (decPair_1 bs) j_w (decPair_3 bs)) := by
                simp [tPad, unaryPoly, clockALen]
              have htAll : allFalse tPad = true :=
                (allFalse_eq_true_iff _).mpr (by simp [tPad, unaryPoly])
              have hDA_out : D_A (fStarTarget (decPair_1 bs) (decPair_2 u) (decPair_3 bs)) =
                  true := by
                have hj2 : decPair_2 u = j_w := by rw [hu4, hd4.2.1]
                dsimp only [fStarTarget]
                rw [hj2, d_A_encPair4 htAll, wordToBijNat_bijNatToWord, htLen]
                exact hA_acc
              have hDB_out : D_B (fStarTarget (decPair_1 bs) (decPair_2 u) (decPair_3 bs)) =
                  false := by
                have hj2 : decPair_2 u = j_w := by rw [hu4, hd4.2.1]
                dsimp only [fStarTarget]
                rw [hj2, d_B_encPair4 htAll, wordToBijNat_bijNatToWord, ntmWitnessExists_nReject]
              dsimp only [D_lang]
              rw [hDA_out, hDB_out]
              rfl
            · have hneg : (isEncPair3 bs && (decPair_1 bs == bijNatToWord a) &&
                  isEncPair4 (univEvalF a (decPair_3 bs)) &&
                  allFalse (decPair_4 (univEvalF a (decPair_3 bs))) &&
                  evalNTMCheck (decPair_1 (univEvalF a (decPair_3 bs)))
                    (decPair_3 (univEvalF a (decPair_3 bs))) (decPair_2 bs)
                    (decPair_4 (univEvalF a (decPair_3 bs)))) = false :=
                Bool.eq_false_iff.mpr h
              simp only [hneg, Bool.false_eq_true, ↓reduceIte]
              exact fBaseD.sound []
          · exact fBaseD.sound bs
    complete := fun z hz => let ⟨pf, hpf⟩ := fBaseD.complete z hz; ⟨true :: pf, hpf⟩ }

/-- `[Egidy23]` Claim 14: when `f` is `p`-optimal for `D_lang` and `a` indexes a sound proof
system for `coD_lang`, there exists an index `b` such that `f ∘ F_b = fStar a`. -/
theorem claim14_fStar_sim {f : TotalPS D_lang} (hf : f.IsPOptimal)
    (a : Nat) (hsound : ∀ y' : Word, coD_lang (univEvalF a y') = true) :
    ∃ b : Nat, ∀ pf : Word, f.fn (univEvalF b pf) = (fStar a hsound).fn pf := by
  rcases hf (fStar a hsound) with ⟨t, ht, hsim⟩
  rcases prop1_univEvalF_complete ht with ⟨b, hb⟩
  exact ⟨b, fun pf => by rw [hb pf, hsim pf]⟩

end MachineAAndFStar

section MachineBAndG

/-- Verifier predicate `V_B` for `Machine B` parameterized by `f : TotalPS D_lang` (`[Egidy23]` Obs 15).
On `pairWord x_B w_B` where `x_B = ⟨a_w, b_w, y'⟩` and `w_B = ⟨cap_Fa, u_Fa, y_w, cap_Fb, pf_Fb, pad_A⟩`,
verifies `u_Fa = F_a(y')`, `y_w` witnessing `x' ∈ L^p(N_i)`, `pf_Fb = F_b(false :: ⟨a_w, y_w, y'⟩)`,
`pad_A = 0^{clockALen}`, and `f.fn pf_Fb ≠ ⟨a_1, nReject, ⟨a_w, j_w, y'⟩, pad_A⟩`. -/
noncomputable def vbPred (f : TotalPS D_lang) (z : Word) : Bool :=
  isEncPair3 (fstWord z) && isEncPair6 (sndWord z) &&
    cappedCExpCheck (decPair_1 (sndWord z)) [] (decPair_1 (fstWord z))
      (decPair_3 (fstWord z) ++ [false]) &&
    (decPair_2 (sndWord z) ==
      evalFWithCap (decPair_1 (fstWord z)) (decPair_3 (fstWord z)) (decPair_1 (sndWord z))) &&
    isEncPair4 (decPair_2 (sndWord z)) && allFalse (decPair_4 (decPair_2 (sndWord z))) &&
    evalNTMCheck (decPair_1 (decPair_2 (sndWord z))) (decPair_3 (decPair_2 (sndWord z)))
      (decPair_3 (sndWord z)) (decPair_4 (decPair_2 (sndWord z))) &&
    cappedCExpCheck (decPair_4 (sndWord z)) [] (decPair_2 (fstWord z))
      ((false :: encPair3 (decPair_1 (fstWord z)) (decPair_3 (sndWord z))
        (decPair_3 (fstWord z))) ++ [false]) &&
    (decPair_5 (sndWord z) ==
      evalFWithCap (decPair_2 (fstWord z))
        (false :: encPair3 (decPair_1 (fstWord z)) (decPair_3 (sndWord z))
          (decPair_3 (fstWord z))) (decPair_4 (sndWord z))) &&
    cappedCExpCheck (decPair_6 (sndWord z)) (List.replicate K_cA false)
      (clockAExp (decPair_1 (fstWord z)))
      (encPair3 (decPair_1 (fstWord z)) (decPair_2 (decPair_2 (sndWord z)))
        (decPair_3 (fstWord z))) &&
    allFalse (decPair_6 (sndWord z)) &&
    !(f.fn (decPair_5 (sndWord z)) ==
      encPair4 (bijNatToWord a_1) (bijNatToWord nReject)
        (encPair3 (decPair_1 (fstWord z)) (decPair_2 (decPair_2 (sndWord z)))
          (decPair_3 (fstWord z)))
        (decPair_6 (sndWord z)))

/-- `vbPred f` lies in `CorePolyTimeFn`. -/
theorem core_vbPred (f : TotalPS D_lang) : CorePolyTimeFn (fun z => [vbPred f z]) := by
  have hx := core_fst
  have hw := core_snd
  have ha := core_decPair_1 hx
  have hb := core_decPair_2 hx
  have hy := core_decPair_3 hx
  have hcapFa := core_decPair_1 hw
  have huFa := core_decPair_2 hw
  have hyw := core_decPair_3 hw
  have hcapFb := core_decPair_4 hw
  have hpfFb := core_decPair_5 hw
  have hpadA := core_decPair_6 hw
  have hqb : CorePolyTimeFn (fun z => false :: encPair3 (decPair_1 (fstWord z))
      (decPair_3 (sndWord z)) (decPair_3 (fstWord z))) :=
    core_append (core_const [false]) (core_encPair3 ha hyw hy)
  have hxA : CorePolyTimeFn (fun z => encPair3 (decPair_1 (fstWord z))
      (decPair_2 (decPair_2 (sndWord z))) (decPair_3 (fstWord z))) :=
    core_encPair3 ha (core_decPair_2 huFa) hy
  have c1 := core_and_pred (core_isEncPair3 hx) (core_isEncPair6 hw)
  have c2 := core_cappedCExpCheck hcapFa (core_const []) ha (core_append hy (core_const [false]))
  have c3 := core_eq huFa (core_evalFWithCap ha hy hcapFa)
  have c4 := core_isEncPair4 huFa
  have c5 := core_allFalse (core_decPair_4 huFa)
  have c6 := core_evalNTMCheck (core_decPair_1 huFa) (core_decPair_3 huFa) hyw
    (core_decPair_4 huFa)
  have c7 := core_cappedCExpCheck hcapFb (core_const []) hb (core_append hqb (core_const [false]))
  have c8 := core_eq hpfFb (core_evalFWithCap hb hqb hcapFb)
  have c9 := core_cappedCExpCheck hpadA (core_const (List.replicate K_cA false))
    (core_clockAExp ha) hxA
  have c10 := core_allFalse hpadA
  have htarg := core_encPair4 (core_const (bijNatToWord a_1)) (core_const (bijNatToWord nReject))
    hxA hpadA
  have c11 := core_not_pred (core_eq (core_comp f.poly hpfFb) htarg)
  have s1 := core_and_pred c1 c2
  have s2 := core_and_pred s1 c3
  have s3 := core_and_pred s2 c4
  have s4 := core_and_pred s3 c5
  have s5 := core_and_pred s4 c6
  have s6 := core_and_pred s5 c7
  have s7 := core_and_pred s6 c8
  have s8 := core_and_pred s7 c9
  have s9 := core_and_pred s8 c10
  have s10 := core_and_pred s9 c11
  exact s10.of_eq fun z => by
    dsimp only [vbPred]

/-- Fixed `BinaryMachine` decider witness for `vbPred f`. -/
noncomputable def bmWitnessB (f : TotalPS D_lang) : BMDeciderWitness (vbPred f) :=
  bmDeciderWitnessOfCore (core_vbPred f)

/-- Universal NTM index `b_1 f` of `Machine B` (`[Egidy23]` Obs 15). -/
noncomputable def b_1 (f : TotalPS D_lang) : Nat :=
  wordToBijNat (encBMProg (bmWitnessB f).prog)

-- Direct `b_1 f` acceptance helper avoiding `whnf` unfolding of `bmWitnessB f`.
private theorem evalNTM_b1_of_vbPred (f : TotalPS D_lang) (x_B w_B : Word) (p : Nat)
    (hp : (bmWitnessB f).coeff * ((pairWord x_B w_B).length + 1) ^ (bmWitnessB f).deg ≤ p)
    (hv : vbPred f (pairWord x_B w_B) = true) :
    evalNTM (b_1 f) x_B w_B p = true :=
  evalNTM_of_bmDecider (bmWitnessB f) x_B w_B p hp hv

/-- Leading constant `K_cB f` for `Machine B`'s uniform clock. -/
noncomputable def K_cB (f : TotalPS D_lang) : Nat :=
  (bmWitnessB f).coeff * (24 * (K_cA + 1) + 30) ^ (bmWitnessB f).deg +
    bmWitnessTrue.coeff + 24 * (K_cA + 1) + 30

/-- Exponent factor `K_dB f` for `Machine B`'s uniform clock (`≥ 2`). -/
noncomputable def K_dB (f : TotalPS D_lang) : Nat :=
  3 * K_dA * (max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg)) + 2

/-- Exponent unary word `0^{K_dB * (|a_w| + 1)^2 * (|b_w| + 1)}` for `Machine B`. -/
def clockBExp (kBd : Nat) (a_w b_w : Word) : Word :=
  List.replicate (kBd * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) false

/-- `clockBExp kBd` lies in `CorePolyTimeFn`. -/
theorem core_clockBExp (kBd : Nat) {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => clockBExp kBd (fa u) (fb u)) := by
  have ha1 := core_append ha (core_const [false])
  have hb1 := core_append hb (core_const [false])
  have p1 := core_unaryLenMul (core_const (List.replicate kBd false)) ha1
  have p2 := core_unaryLenMul p1 ha1
  have p3 := core_unaryLenMul p2 hb1
  refine (core_unaryOfLen p3).of_eq fun u => ?_
  simp [clockBExp, unaryOfLen]

/-- Exact unary length `clockBLen f a_w b_w x_B` for `Machine B` (`Obs 15`). -/
noncomputable def clockBLen (f : TotalPS D_lang) (a_w b_w x_B : Word) : Nat :=
  (K_cB f + 1) * (x_B.length + 1) ^
    (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1))

/-- `clockB` check via `cappedCExpCheck` characterizes `pad.length = clockBLen f a_w b_w x_B`. -/
theorem clockBLen_eq_capLen (f : TotalPS D_lang) (a_w b_w x_B pad : Word) :
    cappedCExpCheck pad (List.replicate (K_cB f) false)
        (clockBExp (K_dB f) a_w b_w) x_B = true ↔
      pad.length = clockBLen f a_w b_w x_B := by
  rw [cappedCExpCheck_eq_true_iff]
  have hexp : 1 ≤ K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1) := by
    have h1 : 1 ≤ K_dB f := by dsimp only [K_dB]; omega
    have h2 : 1 ≤ a_w.length + 1 := by omega
    have h3 : 1 ≤ b_w.length + 1 := by omega
    have h12 : 1 ≤ K_dB f * (a_w.length + 1) := Nat.mul_pos h1 h2
    have h123 : 1 ≤ K_dB f * (a_w.length + 1) * (a_w.length + 1) := Nat.mul_pos h12 h2
    exact Nat.mul_pos h123 h3
  simp [clockBLen, clockBExp, Nat.max_eq_right hexp]

/-- `T_F` is always dominated by `clockBLen` on `x_B = encPair3 a_w b_w y'`. -/
theorem T_F_le_clockBLen (f : TotalPS D_lang) (a_w b_w y' : Word) :
    T_F (wordToBijNat a_w) y'.length ≤ clockBLen f a_w b_w (encPair3 a_w b_w y') := by
  let x_B := encPair3 a_w b_w y'
  have hxlen : x_B.length = 2 * (a_w.length + b_w.length + y'.length) + 6 := encPair3_length _ _ _
  have hy_le : y'.length + 2 ≤ x_B.length + 1 := by omega
  have h1x : 1 ≤ x_B.length + 1 := by omega
  have hKd : 1 ≤ K_dB f := by dsimp only [K_dB]; omega
  have hexp : max 1 a_w.length ≤
      K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1) := by
    have hm : max 1 a_w.length ≤ a_w.length + 1 := by omega
    have h1a : 1 ≤ a_w.length + 1 := by omega
    have h1b : 1 ≤ b_w.length + 1 := by omega
    have ha1 : max 1 a_w.length ≤ K_dB f * (a_w.length + 1) := by nlinarith
    have ha2 : max 1 a_w.length ≤ K_dB f * (a_w.length + 1) * (a_w.length + 1) :=
      le_trans ha1 (Nat.le_mul_of_pos_right _ h1a)
    exact le_trans ha2 (Nat.le_mul_of_pos_right _ h1b)
  dsimp only [T_F, clockBLen]
  rw [bijNatToWord_wordToBijNat]
  calc
    (y'.length + 2) ^ max 1 a_w.length ≤ (x_B.length + 1) ^ max 1 a_w.length :=
      Nat.pow_le_pow_left hy_le _
    _ ≤ (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
      Nat.pow_le_pow_right h1x hexp
    _ = 1 * (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
      (Nat.one_mul _).symm
    _ ≤ (K_cB f + 1) *
          (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
      Nat.mul_le_mul_right _ (by omega)

/-- `clockTrue x_B.length` is always dominated by `clockBLen` on `x_B = encPair3 a_w b_w y'`. -/
theorem clockTrue_le_clockBLen (f : TotalPS D_lang) (a_w b_w y' : Word) :
    clockTrue (encPair3 a_w b_w y').length ≤ clockBLen f a_w b_w (encPair3 a_w b_w y') := by
  let x_B := encPair3 a_w b_w y'
  have hxlen : x_B.length = 2 * (a_w.length + b_w.length + y'.length) + 6 := encPair3_length _ _ _
  have hx_ge : 2 ≤ x_B.length + 1 := by omega
  have h1x : 1 ≤ x_B.length + 1 := by omega
  have h2x : 2 * x_B.length + 2 ≤ (x_B.length + 1) ^ 2 := by nlinarith
  have h2deg : 2 * bmWitnessTrue.deg ≤
      K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1) := by
    have hKd : 2 * bmWitnessTrue.deg ≤ K_dB f := by
      dsimp only [K_dB, K_dA]
      have hdm : bmWitnessTrue.deg ≤ max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      nlinarith
    have h1a : 1 ≤ a_w.length + 1 := by omega
    have h1b : 1 ≤ b_w.length + 1 := by omega
    have ha1 : 2 * bmWitnessTrue.deg ≤ K_dB f * (a_w.length + 1) :=
      le_trans hKd (Nat.le_mul_of_pos_right _ h1a)
    have ha2 : 2 * bmWitnessTrue.deg ≤ K_dB f * (a_w.length + 1) * (a_w.length + 1) :=
      le_trans ha1 (Nat.le_mul_of_pos_right _ h1a)
    exact le_trans ha2 (Nat.le_mul_of_pos_right _ h1b)
  have hpow : (2 * x_B.length + 2) ^ bmWitnessTrue.deg ≤
      (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) := by
    calc
      (2 * x_B.length + 2) ^ bmWitnessTrue.deg
          ≤ ((x_B.length + 1) ^ 2) ^ bmWitnessTrue.deg := Nat.pow_le_pow_left h2x _
      _ = (x_B.length + 1) ^ (2 * bmWitnessTrue.deg) := (Nat.pow_mul _ _ _).symm
      _ ≤ (x_B.length + 1) ^
            (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
          Nat.pow_le_pow_right h1x h2deg
  have h1pow : 1 ≤
      (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
    Nat.one_le_pow _ _ h1x
  dsimp only [clockTrue, clockBLen, K_cB]
  calc
    bmWitnessTrue.coeff * (2 * x_B.length + 2) ^ bmWitnessTrue.deg + 1
        ≤ bmWitnessTrue.coeff *
            (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) +
            1 * (x_B.length + 1) ^
              (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (by simpa using h1pow)
    _ = (bmWitnessTrue.coeff + 1) *
          (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) := by
          ring
    _ ≤ ((bmWitnessB f).coeff * (24 * (K_cA + 1) + 30) ^ (bmWitnessB f).deg +
            bmWitnessTrue.coeff + 24 * (K_cA + 1) + 30 + 1) *
          (x_B.length + 1) ^ (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) :=
        Nat.mul_le_mul_right _ (by omega)

private theorem clockBLen_dominates_vb (f : TotalPS D_lang)
    {a_w b_w y' cap_Fa u_Fa y_w cap_Fb pf_Fb pad_A : Word}
    (hcapFa : cap_Fa.length = T_F (wordToBijNat a_w) y'.length)
    (huFa : u_Fa = evalFWithCap a_w y' cap_Fa)
    (hyw : y_w.length ≤ (decPair_4 u_Fa).length) (h4 : isEncPair4 u_Fa = true)
    (hcapFb : cap_Fb.length =
      T_F (wordToBijNat b_w) (false :: encPair3 a_w y_w y').length)
    (hpfFb : pf_Fb = evalFWithCap b_w (false :: encPair3 a_w y_w y') cap_Fb)
    (hpadA : pad_A.length = clockALen a_w (encPair3 a_w (decPair_2 u_Fa) y')) :
    (encPair6 cap_Fa u_Fa y_w cap_Fb pf_Fb pad_A).length ≤
        clockBLen f a_w b_w (encPair3 a_w b_w y') ∧
      (bmWitnessB f).coeff *
          ((pairWord (encPair3 a_w b_w y')
            (encPair6 cap_Fa u_Fa y_w cap_Fb pf_Fb pad_A)).length + 1) ^ (bmWitnessB f).deg ≤
        clockBLen f a_w b_w (encPair3 a_w b_w y') := by
  let x_B := encPair3 a_w b_w y'
  let w_B := encPair6 cap_Fa u_Fa y_w cap_Fb pf_Fb pad_A
  let E_a := a_w.length + 1
  let E_b := b_w.length + 1
  let P_exp := 3 * K_dA * E_a * E_a * E_b
  let M_A := K_cA + 1
  have hxBlen : x_B.length = 2 * (a_w.length + b_w.length + y'.length) + 6 :=
    encPair3_length _ _ _
  have hn7 : 7 ≤ x_B.length + 1 := by omega
  have h1x : 1 ≤ x_B.length + 1 := by omega
  have hy_le : y'.length + 2 ≤ x_B.length + 1 := by omega
  have h1a : 1 ≤ E_a := by omega
  have h1b : 1 ≤ E_b := by omega
  have h1KdA : 1 ≤ K_dA := by dsimp only [K_dA]; omega
  have hPowE : 1 ≤ (x_B.length + 1) ^ E_a := Nat.one_le_pow _ _ h1x
  have hEa_le_P : E_a ≤ P_exp := by
    dsimp only [P_exp]
    have h1 : E_a ≤ 3 * K_dA * E_a := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : E_a ≤ 3 * K_dA * E_a * E_a := le_trans h1 (Nat.le_mul_of_pos_right _ h1a)
    exact le_trans h2 (Nat.le_mul_of_pos_right _ h1b)
  have hmaxEa : max 1 a_w.length ≤ E_a := by omega
  have hcapFa_le : cap_Fa.length ≤ (x_B.length + 1) ^ E_a := by
    rw [hcapFa, T_F, bijNatToWord_wordToBijNat]
    exact le_trans (Nat.pow_le_pow_left hy_le _) (Nat.pow_le_pow_right h1x hmaxEa)
  have huFa_le : u_Fa.length ≤ (x_B.length + 1) ^ E_a := by
    rw [huFa, evalFWithCap_eq_univEvalF hcapFa]
    exact le_trans (univEvalF_length_le _ _) (by
      rw [T_F, bijNatToWord_wordToBijNat]
      exact le_trans (Nat.pow_le_pow_left hy_le _) (Nat.pow_le_pow_right h1x hmaxEa))
  have hd4_le : (decPair_4 u_Fa).length ≤ u_Fa.length := by
    rcases (isEncPair4_eq_true_iff u_Fa).mp h4 with ⟨a0, b0, c0, d0, rfl⟩
    rw [(decPair4_encPair4 _ _ _ _).2.2.2, encPair4_length]
    omega
  have hd2_le : (decPair_2 u_Fa).length ≤ u_Fa.length := by
    rcases (isEncPair4_eq_true_iff u_Fa).mp h4 with ⟨a0, b0, c0, d0, rfl⟩
    rw [(decPair4_encPair4 _ _ _ _).2.1, encPair4_length]
    omega
  have hyw_le : y_w.length ≤ (x_B.length + 1) ^ E_a := le_trans (le_trans hyw hd4_le) huFa_le
  have hP7 : 7 ≤ (x_B.length + 1) ^ E_a := le_trans hn7 (Nat.le_self_pow (by omega) _)
  have hxBP : x_B.length + 1 ≤ (x_B.length + 1) ^ E_a := Nat.le_self_pow (by omega) _
  have hqb_le : (false :: encPair3 a_w y_w y').length + 2 ≤ (x_B.length + 1) ^ (E_a + 1) := by
    rw [List.length_cons, encPair3_length]
    have h7 : 2 * (a_w.length + y_w.length + y'.length) + 9 ≤ 7 * (x_B.length + 1) ^ E_a := by
      omega
    calc
      2 * (a_w.length + y_w.length + y'.length) + 6 + 1 + 2
          = 2 * (a_w.length + y_w.length + y'.length) + 9 := by omega
      _ ≤ 7 * (x_B.length + 1) ^ E_a := h7
      _ ≤ (x_B.length + 1) * (x_B.length + 1) ^ E_a := Nat.mul_le_mul_right _ hn7
      _ = (x_B.length + 1) ^ (E_a + 1) := Nat.pow_succ'.symm
  have h2EaEb_le_P : (E_a + 1) * E_b ≤ P_exp := by
    dsimp only [P_exp]
    have hEa2 : E_a + 1 ≤ 2 * E_a := by omega
    have h1 : 2 * E_a ≤ 3 * K_dA * E_a := Nat.mul_le_mul_right E_a (by omega)
    have h2 : 2 * E_a ≤ 3 * K_dA * E_a * E_a := le_trans h1 (Nat.le_mul_of_pos_right _ h1a)
    exact Nat.mul_le_mul_right E_b (le_trans hEa2 h2)
  have hmaxEb : max 1 b_w.length ≤ E_b := by omega
  have hcapFb_le : cap_Fb.length ≤ (x_B.length + 1) ^ P_exp := by
    rw [hcapFb, T_F, bijNatToWord_wordToBijNat]
    calc
      ((false :: encPair3 a_w y_w y').length + 2) ^ max 1 b_w.length
          ≤ ((x_B.length + 1) ^ (E_a + 1)) ^ max 1 b_w.length := Nat.pow_le_pow_left hqb_le _
      _ ≤ ((x_B.length + 1) ^ (E_a + 1)) ^ E_b :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ _ h1x) hmaxEb
      _ = (x_B.length + 1) ^ ((E_a + 1) * E_b) := (Nat.pow_mul _ _ _).symm
      _ ≤ (x_B.length + 1) ^ P_exp := Nat.pow_le_pow_right h1x h2EaEb_le_P
  have hpfFb_le : pf_Fb.length ≤ (x_B.length + 1) ^ P_exp := by
    rw [hpfFb, evalFWithCap_eq_univEvalF hcapFb]
    exact le_trans (univEvalF_length_le _ _) (by rw [← hcapFb]; exact hcapFb_le)
  have hxA_le : (encPair3 a_w (decPair_2 u_Fa) y').length + 1 ≤ (x_B.length + 1) ^ (E_a + 1) := by
    rw [encPair3_length]
    have hu2_le : (decPair_2 u_Fa).length ≤ (x_B.length + 1) ^ E_a := le_trans hd2_le huFa_le
    calc
      2 * (a_w.length + (decPair_2 u_Fa).length + y'.length) + 6 + 1
          ≤ 7 * (x_B.length + 1) ^ E_a := by omega
      _ ≤ (x_B.length + 1) * (x_B.length + 1) ^ E_a := Nat.mul_le_mul_right _ hn7
      _ = (x_B.length + 1) ^ (E_a + 1) := Nat.pow_succ'.symm
  have hAexp_le_P : (E_a + 1) * (K_dA * a_w.length + K_dA) ≤ P_exp := by
    have hmul : K_dA * a_w.length + K_dA = K_dA * E_a := by dsimp only [E_a]; ring
    rw [hmul]
    dsimp only [P_exp]
    calc
      (E_a + 1) * (K_dA * E_a) = (E_a + 1) * K_dA * E_a := by ring
      _ ≤ (2 * E_a) * K_dA * E_a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 * K_dA * E_a * E_a := by ring
      _ ≤ 3 * K_dA * E_a * E_a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ 3 * K_dA * E_a * E_a * E_b := Nat.le_mul_of_pos_right _ h1b
  have hpadA_le : pad_A.length ≤ M_A * (x_B.length + 1) ^ P_exp := by
    rw [hpadA, clockALen]
    calc
      (K_cA + 1) * ((encPair3 a_w (decPair_2 u_Fa) y').length + 1) ^ (K_dA * a_w.length + K_dA)
          ≤ M_A * ((x_B.length + 1) ^ (E_a + 1)) ^ (K_dA * a_w.length + K_dA) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxA_le _)
      _ = M_A * (x_B.length + 1) ^ ((E_a + 1) * (K_dA * a_w.length + K_dA)) := by
            rw [Nat.pow_mul]
      _ ≤ M_A * (x_B.length + 1) ^ P_exp :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x hAexp_le_P)
  have h1PowP : 1 ≤ (x_B.length + 1) ^ P_exp := Nat.one_le_pow _ _ h1x
  have hPowEa_P : (x_B.length + 1) ^ E_a ≤ (x_B.length + 1) ^ P_exp :=
    Nat.pow_le_pow_right h1x hEa_le_P
  have h1MA : 1 ≤ M_A := by dsimp only [M_A, K_cA]; omega
  have hwB_le : w_B.length ≤ (12 * M_A + 12) * (x_B.length + 1) ^ P_exp := by
    dsimp only [w_B]
    rw [encPair6_length]
    have hsum : cap_Fa.length + u_Fa.length + y_w.length + cap_Fb.length + pf_Fb.length + pad_A.length ≤
        5 * (x_B.length + 1) ^ P_exp + M_A * (x_B.length + 1) ^ P_exp := by
      have h1 := le_trans hcapFa_le hPowEa_P
      have h2 := le_trans huFa_le hPowEa_P
      have h3 := le_trans hyw_le hPowEa_P
      omega
    calc
      2 * (cap_Fa.length + u_Fa.length + y_w.length + cap_Fb.length + pf_Fb.length + pad_A.length) + 12
          ≤ 2 * (5 * (x_B.length + 1) ^ P_exp + M_A * (x_B.length + 1) ^ P_exp) +
              12 * (x_B.length + 1) ^ P_exp := by
            have h12 : 12 ≤ 12 * (x_B.length + 1) ^ P_exp := by omega
            omega
      _ = (2 * M_A + 22) * (x_B.length + 1) ^ P_exp := by ring
      _ ≤ (12 * M_A + 12) * (x_B.length + 1) ^ P_exp :=
          Nat.mul_le_mul_right _ (by omega)
  have hPpos : 1 ≤ P_exp := le_trans h1a hEa_le_P
  have hxB_powP : x_B.length ≤ (x_B.length + 1) ^ P_exp :=
    le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) (x_B.length + 1))
  have hpair_le : (pairWord x_B w_B).length + 1 ≤
      (24 * M_A + 30) * (x_B.length + 1) ^ P_exp := by
    rw [pairWord_length]
    calc
      2 * x_B.length + w_B.length + 1 + 1
          ≤ 2 * (x_B.length + 1) ^ P_exp + (12 * M_A + 12) * (x_B.length + 1) ^ P_exp +
              2 * (x_B.length + 1) ^ P_exp := by
            have h2p : 2 ≤ 2 * (x_B.length + 1) ^ P_exp := by omega
            omega
      _ = (12 * M_A + 16) * (x_B.length + 1) ^ P_exp := by ring
      _ ≤ (24 * M_A + 30) * (x_B.length + 1) ^ P_exp :=
          Nat.mul_le_mul_right _ (by omega)
  have hP_le_KdB : P_exp ≤ K_dB f * E_a * E_a * E_b := by
    dsimp only [P_exp, K_dB]
    have hKpos : 1 ≤ max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) := le_max_left _ _
    have hlead : 3 * K_dA ≤ 3 * K_dA * max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) + 2 :=
      le_trans (Nat.le_mul_of_pos_right _ hKpos) (Nat.le_add_right _ 2)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlead))
  have hdegP_le_KdB : (bmWitnessB f).deg * P_exp ≤ K_dB f * E_a * E_a * E_b := by
    dsimp only [P_exp, K_dB]
    have hdm : (bmWitnessB f).deg ≤ max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hlead : 3 * K_dA * (bmWitnessB f).deg ≤
        3 * K_dA * max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) + 2 :=
      le_trans (Nat.mul_le_mul_left _ hdm) (Nat.le_add_right _ 2)
    calc
      (bmWitnessB f).deg * (3 * K_dA * E_a * E_a * E_b)
          = (3 * K_dA * (bmWitnessB f).deg) * E_a * E_a * E_b := by ring
      _ ≤ (3 * K_dA * max 1 (max (bmWitnessB f).deg bmWitnessTrue.deg) + 2) *
            E_a * E_a * E_b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlead))
  have hpow_P : (x_B.length + 1) ^ P_exp ≤
      (x_B.length + 1) ^ (K_dB f * E_a * E_a * E_b) :=
    Nat.pow_le_pow_right h1x hP_le_KdB
  constructor
  · dsimp only [clockBLen, K_cB]
    calc
      w_B.length ≤ (12 * M_A + 12) * (x_B.length + 1) ^ P_exp := hwB_le
      _ ≤ (12 * M_A + 12) * (x_B.length + 1) ^ (K_dB f * E_a * E_a * E_b) :=
          Nat.mul_le_mul_left _ hpow_P
      _ ≤ (K_cB f + 1) * (x_B.length + 1) ^ (K_dB f * E_a * E_a * E_b) := by
          dsimp only [K_cB, M_A]
          exact Nat.mul_le_mul_right _ (by omega)
  · dsimp only [clockBLen]
    calc
      (bmWitnessB f).coeff * ((pairWord x_B w_B).length + 1) ^ (bmWitnessB f).deg
          ≤ (bmWitnessB f).coeff *
              ((24 * M_A + 30) * (x_B.length + 1) ^ P_exp) ^ (bmWitnessB f).deg :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _)
      _ = ((bmWitnessB f).coeff * (24 * M_A + 30) ^ (bmWitnessB f).deg) *
            (x_B.length + 1) ^ ((bmWitnessB f).deg * P_exp) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm P_exp]
          ring
      _ ≤ ((bmWitnessB f).coeff * (24 * M_A + 30) ^ (bmWitnessB f).deg) *
            (x_B.length + 1) ^ (K_dB f * E_a * E_a * E_b) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x hdegP_le_KdB)
      _ ≤ (K_cB f + 1) * (x_B.length + 1) ^ (K_dB f * E_a * E_a * E_b) := by
          dsimp only [K_cB, M_A]
          exact Nat.mul_le_mul_right _ (by omega)

private theorem fStarFn_eval_triple (a : Nat) (y_w y' u : Word)
    (hu : u = univEvalF a y') (h4 : isEncPair4 u = true)
    (hall : allFalse (decPair_4 u) = true)
    (hntm : evalNTMCheck (decPair_1 u) (decPair_3 u) y_w (decPair_4 u) = true) :
    fStarFn a (false :: encPair3 (bijNatToWord a) y_w y') =
      fStarTarget (bijNatToWord a) (decPair_2 u) y' := by
  have hd := decPair3_encPair3 (bijNatToWord a) y_w y'
  have h_u_eq : univEvalF a (decPair_3 (encPair3 (bijNatToWord a) y_w y')) = u := by
    rw [hd.2.2, hu]
  let t := encPair3 (bijNatToWord a) y_w y'
  let F : Word → Word → Word := fun z v =>
    if isEncPair3 z && (decPair_1 z == bijNatToWord a) &&
        isEncPair4 v && allFalse (decPair_4 v) &&
        evalNTMCheck (decPair_1 v) (decPair_3 v) (decPair_2 z) (decPair_4 v)
    then fStarTarget (decPair_1 z) (decPair_2 v) (decPair_3 z) else fBaseD.fn []
  have step1 : fStarFn a (false :: t) = F t (univEvalF a (decPair_3 t)) := by
    dsimp only [fStarFn, F, t]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    rfl
  have step2 : F t (univEvalF a (decPair_3 t)) = F t u := congrArg (F t) h_u_eq
  have step3 : F t u = fStarTarget (bijNatToWord a) (decPair_2 u) y' := by
    dsimp only [F, t]
    rw [isEncPair3_encPair3, hd.1, hd.2.1, hd.2.2]
    simp only [beq_self_eq_true, h4, hall, hntm, Bool.and_self, ↓reduceIte]
  exact step1.trans (step2.trans step3)

/-- `[Egidy23]` Claim 16 (`Machine B` rejects when `(a, b)` correctly simulates `fStar a`). -/
theorem claim16_machineB_good_rejects {f : TotalPS D_lang} (a b : Nat)
    (hsound : ∀ y' : Word, coD_lang (univEvalF a y') = true)
    (hsim : ∀ pf : Word, f.fn (univEvalF b pf) = (fStar a hsound).fn pf) (y' : Word) :
    let x_B := encPair3 (bijNatToWord a) (bijNatToWord b) y'
    ntmWitnessExists (b_1 f) x_B (clockBLen f (bijNatToWord a) (bijNatToWord b) x_B) = false := by
  intro x_B
  rw [Bool.eq_false_iff]
  intro hacc
  rcases (ntmWitnessExists_eq_true_iff _ _ _).mp hacc with ⟨w_B, _, hev⟩
  have hv := evalNTM_sound_bmDecider (bmWitnessB f) x_B w_B
    (clockBLen f (bijNatToWord a) (bijNatToWord b) x_B) hev
  dsimp only [vbPred] at hv
  rw [fstWord_pairWord, sndWord_pairWord] at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcapFa⟩, huFa⟩, h4⟩, hallFa⟩, hntm⟩, hcapFb⟩, hpfFb⟩, hpadA⟩,
    hallA⟩, hneq⟩
  simp only [beq_iff_eq, Bool.not_eq_true'] at huFa hpfFb hneq
  have hxb := decPair3_encPair3 (bijNatToWord a) (bijNatToWord b) y'
  rw [hxb.1, hxb.2.2] at hcapFa huFa hpadA hneq
  rw [hxb.1, hxb.2.1, hxb.2.2] at hcapFb hpfFb
  rw [T_F_eq_capLen, wordToBijNat_bijNatToWord] at hcapFa
  have hu_eq : decPair_2 w_B = univEvalF a y' := by
    rw [huFa, evalFWithCap_eq_univEvalF (by simpa [wordToBijNat_bijNatToWord] using hcapFa),
      wordToBijNat_bijNatToWord]
  rw [T_F_eq_capLen, wordToBijNat_bijNatToWord] at hcapFb
  let q_b := false :: encPair3 (bijNatToWord a) (decPair_3 w_B) y'
  have hpf_eq : decPair_5 w_B = univEvalF b q_b := by
    rw [hpfFb, evalFWithCap_eq_univEvalF (by simpa [q_b, wordToBijNat_bijNatToWord] using hcapFb),
      wordToBijNat_bijNatToWord]
  rw [clockALen_eq_capLen] at hpadA
  have hstar_lhs : f.fn (decPair_5 w_B) = (fStar a hsound).fn q_b := by
    rw [hpf_eq, hsim q_b]
  have hstar_rhs : (fStar a hsound).fn q_b =
      fStarTarget (bijNatToWord a) (decPair_2 (decPair_2 w_B)) y' := by
    dsimp only [fStar, q_b]
    have hntm' : evalNTMCheck (decPair_1 (decPair_2 w_B)) (decPair_3 (decPair_2 w_B))
        (decPair_3 w_B) (decPair_4 (decPair_2 w_B)) = true := hntm
    exact fStarFn_eval_triple a (decPair_3 w_B) y' (decPair_2 w_B) hu_eq h4 hallFa hntm'
  have hpad_eq : decPair_6 w_B =
      unaryPoly (K_cA + 1) (K_dA * (bijNatToWord a).length + K_dA)
        (encPair3 (bijNatToWord a) (decPair_2 (decPair_2 w_B)) y') := by
    apply (allFalse_eq_iff hallA ((allFalse_eq_true_iff _).mpr (by simp [unaryPoly]))).mpr
    rw [hpadA]
    simp [unaryPoly, clockALen]
  rw [hstar_lhs, hstar_rhs] at hneq
  dsimp only [fStarTarget] at hneq
  rw [← hpad_eq] at hneq
  simp only [beq_self_eq_true] at hneq
  cases hneq

/-- `[Egidy23]` Claim 17 (`Machine B` accepts for arbitrary `(a, b)` whenever `univEvalF a y' ∈ D_lang`). -/
theorem claim17_machineB_bogus_accepts (f : TotalPS D_lang) (a b : Nat) (y' : Word)
    (hD : D_lang (univEvalF a y') = true) :
    let x_B := encPair3 (bijNatToWord a) (bijNatToWord b) y'
    ntmWitnessExists (b_1 f) x_B (clockBLen f (bijNatToWord a) (bijNatToWord b) x_B) = true := by
  intro x_B
  let a_w := bijNatToWord a
  let b_w := bijNatToWord b
  obtain ⟨u, hu_def⟩ : ∃ w : Word, w = univEvalF a y' := ⟨_, rfl⟩
  rw [← hu_def] at hD
  have hD' := (Bool.and_eq_true _ _).mp hD
  have hDA : D_A u = true := hD'.1
  have hDB : D_B u = false := by simpa using hD'.2
  dsimp only [D_A] at hDA
  simp only [Bool.and_eq_true] at hDA
  rcases hDA with ⟨⟨h4, hall⟩, hntm⟩
  rcases (isEncPair4_eq_true_iff u).mp h4 with ⟨i_w, j_w, x', pad_w, hu4⟩
  have hd4 := decPair4_encPair4 i_w j_w x' pad_w
  have hall_pad : allFalse pad_w = true := by rwa [hu4, hd4.2.2.2] at hall
  have hj_false : ntmWitnessExists (wordToBijNat j_w) x' pad_w.length = false := by
    dsimp only [D_B] at hDB
    rw [hu4, isEncPair4_encPair4, hd4.2.1, hd4.2.2.1, hd4.2.2.2, hall_pad] at hDB
    simpa using hDB
  have hi_ntm : ntmWitnessExists (wordToBijNat i_w) x' pad_w.length = true := by
    rwa [hu4, hd4.1, hd4.2.2.1, hd4.2.2.2] at hntm
  rcases (ntmWitnessExists_eq_true_iff _ _ _).mp hi_ntm with ⟨y_w, hyw, hev_iw⟩
  let cap_Fa := List.replicate (T_F a y'.length) false
  have hcapFa : cap_Fa.length = T_F (wordToBijNat a_w) y'.length := by
    simp [cap_Fa, a_w, wordToBijNat_bijNatToWord]
  have hu_eq : u = evalFWithCap a_w y' cap_Fa := by
    rw [hu_def, evalFWithCap_eq_univEvalF hcapFa]
    dsimp only [a_w]
    rw [wordToBijNat_bijNatToWord]
  let q_b := false :: encPair3 a_w y_w y'
  let cap_Fb := List.replicate (T_F b q_b.length) false
  have hcapFb : cap_Fb.length = T_F (wordToBijNat b_w) q_b.length := by
    simp [cap_Fb, b_w, wordToBijNat_bijNatToWord]
  obtain ⟨pf_Fb, hpf_def⟩ : ∃ w : Word, w = univEvalF b q_b := ⟨_, rfl⟩
  have hpfFb : pf_Fb = evalFWithCap b_w q_b cap_Fb := by
    rw [hpf_def, evalFWithCap_eq_univEvalF hcapFb]
    dsimp only [b_w]
    rw [wordToBijNat_bijNatToWord]
  let x_A := encPair3 a_w j_w y'
  let pad_A := List.replicate (clockALen a_w x_A) false
  have hpadA_len : pad_A.length = clockALen a_w (encPair3 a_w (decPair_2 u) y') := by
    have : decPair_2 u = j_w := by rw [hu4, hd4.2.1]
    rw [this]
    simp [pad_A, x_A]
  have hdom := clockBLen_dominates_vb f (a_w := a_w) (b_w := b_w) (y' := y')
    (cap_Fa := cap_Fa) (u_Fa := u) (y_w := y_w) (cap_Fb := cap_Fb) (pf_Fb := pf_Fb)
    (pad_A := pad_A) hcapFa hu_eq (by
      have : decPair_4 u = pad_w := by rw [hu4, hd4.2.2.2]
      rwa [this]) h4 hcapFb hpfFb hpadA_len
  let w_B := encPair6 cap_Fa u y_w cap_Fb pf_Fb pad_A
  have hneq_val : f.fn pf_Fb ≠ encPair4 (bijNatToWord a_1) (bijNatToWord nReject) x_A pad_A := by
    intro heq
    have hD_t : D_lang (encPair4 (bijNatToWord a_1) (bijNatToWord nReject) x_A pad_A) = true := by
      rw [← heq]
      exact f.sound pf_Fb
    have hDA_t := ((Bool.and_eq_true _ _).mp hD_t).1
    have hpadA_all : allFalse pad_A = true := (allFalse_eq_true_iff _).mpr (by simp [pad_A])
    rw [d_A_encPair4 hpadA_all, wordToBijNat_bijNatToWord] at hDA_t
    have hc9 := (claim9_machineA_iff a_w j_w y').mp (by simpa [x_A, pad_A] using hDA_t)
    rcases hc9 with ⟨i_w', x'', pad_w', hFu', _, hntm_j'⟩
    have hFu_eq : encPair4 i_w j_w x' pad_w = encPair4 i_w' j_w x'' pad_w' := by
      rw [← hu4, hu_def]
      simpa [a_w, wordToBijNat_bijNatToWord] using hFu'
    have hinj := encPair4_inj hFu_eq
    rcases hinj with ⟨_, _, rfl, rfl⟩
    rw [hj_false] at hntm_j'
    cases hntm_j'
  rw [ntmWitnessExists_eq_true_iff]
  refine ⟨w_B, hdom.1, evalNTM_b1_of_vbPred f x_B w_B
    (clockBLen f a_w b_w x_B) hdom.2 ?_⟩
  have hxb := decPair3_encPair3 a_w b_w y'
  have hwb := decPair6_encPair6 cap_Fa u y_w cap_Fb pf_Fb pad_A
  have hchkFa : cappedCExpCheck cap_Fa [] a_w (y' ++ [false]) = true :=
    (T_F_eq_capLen a_w y' cap_Fa).mpr hcapFa
  have hchkFb : cappedCExpCheck cap_Fb [] b_w (q_b ++ [false]) = true :=
    (T_F_eq_capLen b_w q_b cap_Fb).mpr hcapFb
  have hchkA : cappedCExpCheck pad_A (List.replicate K_cA false) (clockAExp a_w) x_A = true :=
    (clockALen_eq_capLen a_w x_A pad_A).mpr (by simp [pad_A])
  have hntm_iw : evalNTMCheck i_w x' y_w pad_w = true :=
    (evalNTMCheck_eq_true_iff i_w x' y_w pad_w).mpr ⟨hyw, by
      simpa [bijNatToWord_wordToBijNat] using hev_iw⟩
  have hpadA_all : allFalse pad_A = true := (allFalse_eq_true_iff _).mpr (by simp [pad_A])
  have hneq_bool : (!(f.fn pf_Fb == encPair4 (bijNatToWord a_1) (bijNatToWord nReject)
      (encPair3 a_w j_w y') pad_A)) = true := by
    simpa [x_A] using hneq_val
  have hd2_u : decPair_2 u = j_w := by rw [hu4, hd4.2.1]
  have hd1_u : decPair_1 u = i_w := by rw [hu4, hd4.1]
  have hd3_u : decPair_3 u = x' := by rw [hu4, hd4.2.2.1]
  have hd4_u : decPair_4 u = pad_w := by rw [hu4, hd4.2.2.2]
  dsimp only [vbPred]
  rw [fstWord_pairWord, sndWord_pairWord, isEncPair3_encPair3, isEncPair6_encPair6,
    hxb.1, hxb.2.1, hxb.2.2, hwb.1, hwb.2.1, hwb.2.2.1, hwb.2.2.2.1, hwb.2.2.2.2.1,
    hwb.2.2.2.2.2, hchkFa, ← hu_eq, h4, hall, hd1_u, hd3_u, hd4_u, hntm_iw, hchkFb, ← hpfFb,
    hd2_u, hchkA, hpadA_all, hneq_bool]
  simp only [beq_self_eq_true, Bool.and_self]

/-- Target word emitted by `g_{a,b}` on `false :: x_B` where `x_B = ⟨a_w, b_w, y'⟩` (`[Egidy23]` Obs 18). -/
noncomputable def gABTarget (f : TotalPS D_lang) (a b : Nat) (x_B : Word) : Word :=
  let a_w := bijNatToWord a
  let b_w := bijNatToWord b
  encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f)) x_B
    (unaryPoly (K_cB f + 1) (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) x_B)

/-- Function of `g_{a,b}` (`[Egidy23]` Obs 18, `Claim 25` delimited input `false :: ⟨a_w, b_w, y'⟩`). -/
noncomputable def gABFn (f : TotalPS D_lang) (a b : Nat) (pf : Word) : Word :=
  if pf.isEmpty then fBaseD.fn []
  else if pf.headD false then fBaseD.fn pf.tail
  else
    let t := pf.tail
    if isEncPair3 t && (decPair_1 t == bijNatToWord a) && (decPair_2 t == bijNatToWord b)
    then gABTarget f a b t else fBaseD.fn []

/-- `gABFn f a b` lies in `CorePolyTimeFn` (`[Egidy23]` Obs 18). -/
theorem core_gABFn (f : TotalPS D_lang) (a b : Nat) : CorePolyTimeFn (gABFn f a b) := by
  let a_w := bijNatToWord a
  let b_w := bijNatToWord b
  have hcond := core_and_pred (core_and_pred (core_isEncPair3 core_tailW)
    (core_eq (core_decPair_1 core_tailW) (core_const a_w)))
    (core_eq (core_decPair_2 core_tailW) (core_const b_w))
  have hpad : CorePolyTimeFn (fun pf => unaryPoly (K_cB f + 1)
      (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) pf.tail) :=
    core_unaryPoly _ _ core_tailW
  have htrg := core_encPair4 (core_const (bijNatToWord nTrue)) (core_const (bijNatToWord (b_1 f)))
    core_tailW hpad
  have hb0 := core_cond_word hcond htrg (core_const (fBaseD.fn []))
  have hb1 := core_comp fBaseD.poly core_tailW
  refine (core_cond_word (core_isEmpty_pred core_id) (core_const (fBaseD.fn []))
    (core_cond_word (core_headD_bool core_id) hb1 hb0)).of_eq fun pf => by
      dsimp only [gABFn, gABTarget]

/-- When `(a, b)` simulates `fStar a` in `f`, `gAB` is a sound and complete `TotalPS D_lang`
(`[Egidy23]` Claims 21–22). -/
noncomputable def gAB (f : TotalPS D_lang) (a b : Nat)
    (hsound : ∀ y' : Word, coD_lang (univEvalF a y') = true)
    (hsim : ∀ pf : Word, f.fn (univEvalF b pf) = (fStar a hsound).fn pf) :
    TotalPS D_lang :=
  { fn := gABFn f a b
    poly := core_gABFn f a b
    sound := fun pf => by
      cases pf with
      | nil => exact fBaseD.sound []
      | cons hd t =>
          cases hd
          · dsimp only [gABFn, gABTarget]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            by_cases h : (isEncPair3 t && (decPair_1 t == bijNatToWord a) &&
                (decPair_2 t == bijNatToWord b)) = true
            · simp only [h, ↓reduceIte]
              have hc := h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              rcases (isEncPair3_eq_true_iff t).mp hc.1.1 with ⟨u1, u2, y', rfl⟩
              have hd3 := decPair3_encPair3 u1 u2 y'
              rw [hd3.1] at hc
              rw [hd3.2.1] at hc
              rcases hc with ⟨⟨_, hu1⟩, hu2⟩
              rw [hu1, hu2]
              let a_w := bijNatToWord a
              let b_w := bijNatToWord b
              let x_B := encPair3 a_w b_w y'
              let pad := unaryPoly (K_cB f + 1)
                (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) x_B
              have hpad_all : allFalse pad = true :=
                (allFalse_eq_true_iff _).mpr (by simp [pad, unaryPoly])
              have hpad_len : pad.length = clockBLen f a_w b_w x_B := by
                simp [pad, unaryPoly, clockBLen]
              have hDA : D_A (encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f)) x_B pad) = true := by
                rw [d_A_encPair4 hpad_all, wordToBijNat_bijNatToWord, ntmWitnessExists_eq_true_iff]
                refine ⟨[], Nat.zero_le _, evalNTM_nTrue x_B pad.length ?_⟩
                rw [hpad_len]
                exact clockTrue_le_clockBLen f a_w b_w y'
              have hDB : D_B (encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f)) x_B pad) = false := by
                rw [d_B_encPair4 hpad_all, wordToBijNat_bijNatToWord, hpad_len]
                exact claim16_machineB_good_rejects a b hsound hsim y'
              dsimp only [D_lang]
              rw [hDA, hDB]
              rfl
            · have hneg := Bool.eq_false_iff.mpr h
              simp only [hneg, Bool.false_eq_true, ↓reduceIte]
              exact fBaseD.sound []
          · exact fBaseD.sound t
    complete := fun z hz => let ⟨pf, hpf⟩ := fBaseD.complete z hz; ⟨true :: pf, hpf⟩ }

end MachineBAndG

section HSystemAndTheorem7

/-- Translator map `z_H` used by `hFn` to simulate any proof system `G` via `(a, b, c)`
(`[Egidy23]` Claim 25, including the Cold-P2 `<a, b,` delimiter inside `q_c`). -/
noncomputable def hSimTranslator (f : TotalPS D_lang) (a b c : Nat) (y' : Word) : Word :=
  let a_w := bijNatToWord a
  let b_w := bijNatToWord b
  let c_w := bijNatToWord c
  let x_B := encPair3 a_w b_w y'
  let pad₁ := unaryPoly (K_cB f + 1)
    (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) x_B
  let q_c := false :: x_B
  let pad₂ := unaryPoly 1 (max 1 c_w.length) (q_c ++ [false])
  false :: encPair6 a_w b_w c_w y' pad₁ pad₂

/-- `hSimTranslator f a b c` lies in `CorePolyTimeFn` (`[Egidy23]` Claim 25). -/
theorem core_hSimTranslator (f : TotalPS D_lang) (a b c : Nat) :
    CorePolyTimeFn (hSimTranslator f a b c) := by
  have hxB : CorePolyTimeFn (fun y' => encPair3 (bijNatToWord a) (bijNatToWord b) y') :=
    core_encPair3 (core_const _) (core_const _) core_id
  have hp1 := core_unaryPoly (K_cB f + 1)
    (K_dB f * ((bijNatToWord a).length + 1) * ((bijNatToWord a).length + 1) *
      ((bijNatToWord b).length + 1)) hxB
  have hqc := core_append (core_const [false]) hxB
  have hp2 := core_unaryPoly 1 (max 1 (bijNatToWord c).length)
    (core_append hqc (core_const [false]))
  exact core_append (core_const [false])
    (core_encPair6 (core_const _) (core_const _) (core_const _) core_id hp1 hp2)

/-- Main upward `coD_lang` proof system function `hFn f` (`[Egidy23]` Obs 23).
Tag `true :: pf'` delegates to `hBaseCoD`; tag `false :: pf'` unpacks `⟨a_w, b_w, c_w, y', pad₁, pad₂⟩`,
checks `pad₁ = 0^{clockBLen}`, `pad₂ = 0^{T_F c |q_c|}`, evaluates `u = F_a(y')` within `|pad₁|`,
evaluates `pf_c = F_c(false :: ⟨a_w, b_w, y'⟩)`, and verifies `f.fn pf_c = ⟨nTrue, b_1, x_B, pad₁⟩`. -/
noncomputable def hFn (f : TotalPS D_lang) (pf : Word) : Word :=
  if pf.isEmpty then hBaseCoD.fn []
  else if pf.headD false then hBaseCoD.fn pf.tail
  else
    let t := pf.tail
    let a_w := decPair_1 t
    let b_w := decPair_2 t
    let c_w := decPair_3 t
    let y' := decPair_4 t
    let pad₁ := decPair_5 t
    let pad₂ := decPair_6 t
    let x_B := encPair3 a_w b_w y'
    let q_c := false :: x_B
    let cap_Fa := cappedCExp pad₁ [] a_w (y' ++ [false])
    let u := evalFWithCap a_w y' cap_Fa
    let pf_c := evalFWithCap c_w q_c pad₂
    if isEncPair6 t &&
        cappedCExpCheck pad₁ (List.replicate (K_cB f) false)
          (clockBExp (K_dB f) a_w b_w) x_B &&
        allFalse pad₁ &&
        cappedCExpCheck pad₂ [] c_w (q_c ++ [false]) &&
        allFalse pad₂ &&
        (f.fn pf_c == encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f)) x_B pad₁)
    then u else hBaseCoD.fn []

/-- `hFn f` lies in `CorePolyTimeFn` (`[Egidy23]` Obs 23). -/
theorem core_hFn (f : TotalPS D_lang) : CorePolyTimeFn (hFn f) := by
  have ha := core_decPair_1 core_tailW
  have hb := core_decPair_2 core_tailW
  have hc := core_decPair_3 core_tailW
  have hy := core_decPair_4 core_tailW
  have hp1 := core_decPair_5 core_tailW
  have hp2 := core_decPair_6 core_tailW
  have hxB := core_encPair3 ha hb hy
  have hqc := core_append (core_const [false]) hxB
  have hcapFa := core_cappedCExp hp1 (core_const []) ha (core_append hy (core_const [false]))
  have hu := core_evalFWithCap ha hy hcapFa
  have hpfc := core_evalFWithCap hc hqc hp2
  have c1 := core_isEncPair6 core_tailW
  have c2 := core_cappedCExpCheck hp1 (core_const (List.replicate (K_cB f) false))
    (core_clockBExp (K_dB f) ha hb) hxB
  have c3 := core_allFalse hp1
  have c4 := core_cappedCExpCheck hp2 (core_const []) hc (core_append hqc (core_const [false]))
  have c5 := core_allFalse hp2
  have htarget := core_encPair4 (core_const (bijNatToWord nTrue))
    (core_const (bijNatToWord (b_1 f))) hxB hp1
  have c6 := core_eq (core_comp f.poly hpfc) htarget
  have s1 := core_and_pred c1 c2
  have s2 := core_and_pred s1 c3
  have s3 := core_and_pred s2 c4
  have s4 := core_and_pred s3 c5
  have s5 := core_and_pred s4 c6
  have hb0 := core_cond_word s5 hu (core_const (hBaseCoD.fn []))
  have hb1 := core_comp hBaseCoD.poly core_tailW
  have hmain := core_cond_word (core_isEmpty_pred core_id) (core_const (hBaseCoD.fn []))
    (core_cond_word (core_headD_bool core_id) hb1 hb0)
  exact hmain.of_eq fun pf => by
    dsimp only [hFn]
    rfl

/-- Constructive `p`-optimal proof system `hTotalPS f` for `coD_lang` built from any
`p`-optimal `f : TotalPS D_lang` (`[Egidy23]` Obs 23, Claims 24–25, Theorem 7). -/
noncomputable def hTotalPS (f : TotalPS D_lang) : TotalPS coD_lang :=
  { fn := hFn f
    poly := core_hFn f
    sound := fun pf => by
      cases pf with
      | nil => exact hBaseCoD.sound []
      | cons hd t =>
          cases hd
          · dsimp only [hFn]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            by_cases h : (isEncPair6 t &&
                cappedCExpCheck (decPair_5 t) (List.replicate (K_cB f) false)
                  (clockBExp (K_dB f) (decPair_1 t) (decPair_2 t))
                  (encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) &&
                allFalse (decPair_5 t) &&
                cappedCExpCheck (decPair_6 t) [] (decPair_3 t)
                  ((false :: encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) ++ [false]) &&
                allFalse (decPair_6 t) &&
                (f.fn (evalFWithCap (decPair_3 t)
                  (false :: encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) (decPair_6 t)) ==
                  encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f))
                    (encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) (decPair_5 t))) = true
            · simp only [h, ↓reduceIte]
              have hc := h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              rcases hc with ⟨⟨⟨⟨⟨_, hp1⟩, hall1⟩, _⟩, _⟩, hfeq⟩
              rw [clockBLen_eq_capLen] at hp1
              let a := wordToBijNat (decPair_1 t)
              let b := wordToBijNat (decPair_2 t)
              have haw : bijNatToWord a = decPair_1 t := bijNatToWord_wordToBijNat _
              have hbw : bijNatToWord b = decPair_2 t := bijNatToWord_wordToBijNat _
              have hTF_le : T_F a (decPair_4 t).length ≤ (decPair_5 t).length := by
                rw [hp1]
                exact T_F_le_clockBLen f (decPair_1 t) (decPair_2 t) (decPair_4 t)
              have hcapFa_len : (cappedCExp (decPair_5 t) [] (decPair_1 t)
                  (decPair_4 t ++ [false])).length = T_F (wordToBijNat (decPair_1 t)) (decPair_4 t).length := by
                rw [cappedCExp_length]
                simp only [List.length_nil, Nat.zero_add, Nat.one_mul, List.length_append,
                  List.length_singleton]
                have hTF_eq : T_F (wordToBijNat (decPair_1 t)) (decPair_4 t).length =
                    ((decPair_4 t).length + 2) ^ max 1 (decPair_1 t).length := by
                  simp [T_F, bijNatToWord_wordToBijNat]
                have hmin : ((decPair_4 t).length + 2) ^ max 1 (decPair_1 t).length ≤
                    (decPair_5 t).length + 1 := by
                  rw [← hTF_eq]
                  exact le_trans hTF_le (Nat.le_succ _)
                rw [hTF_eq]
                exact min_eq_right hmin
              have hu_eq : evalFWithCap (decPair_1 t) (decPair_4 t)
                  (cappedCExp (decPair_5 t) [] (decPair_1 t) (decPair_4 t ++ [false])) =
                  univEvalF a (decPair_4 t) :=
                evalFWithCap_eq_univEvalF hcapFa_len
              rw [hu_eq]
              have hDf : D_lang (encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f))
                  (encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) (decPair_5 t)) = true := by
                rw [← hfeq]
                exact f.sound _
              have hDB : D_B (encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f))
                  (encPair3 (decPair_1 t) (decPair_2 t) (decPair_4 t)) (decPair_5 t)) = false := by
                simpa using ((Bool.and_eq_true _ _).mp hDf).2
              rw [d_B_encPair4 hall1, wordToBijNat_bijNatToWord, hp1, ← haw, ← hbw] at hDB
              dsimp only [coD_lang]
              by_contra hD
              have hDt : D_lang (univEvalF a (decPair_4 t)) = true := by
                cases hv : D_lang (univEvalF a (decPair_4 t)) with
                | true => rfl
                | false => simp [hv] at hD
              have hacc := claim17_machineB_bogus_accepts f a b (decPair_4 t) hDt
              rw [hacc] at hDB
              cases hDB
            · have hneg := Bool.eq_false_iff.mpr h
              simp only [hneg, Bool.false_eq_true, ↓reduceIte]
              exact hBaseCoD.sound []
          · exact hBaseCoD.sound t
    complete := fun z hz => let ⟨pf, hpf⟩ := hBaseCoD.complete z hz; ⟨true :: pf, hpf⟩ }

/-- `[Egidy23]` Theorem 7: if `D_lang` admits a `p`-optimal proof system, then `hTotalPS f`
is a `p`-optimal proof system for `coD_lang`. -/
theorem dp_to_codp_pOptimal (hD : HasPOptimalPS D_lang) : HasPOptimalPS coD_lang := by
  rcases hD with ⟨f, hf⟩
  refine ⟨hTotalPS f, fun G => ?_⟩
  rcases prop1_univEvalF_complete G.poly with ⟨a, ha⟩
  have hsound_a : ∀ y' : Word, coD_lang (univEvalF a y') = true := fun y' => by
    rw [ha y']
    exact G.sound y'
  rcases claim14_fStar_sim hf a hsound_a with ⟨b, hb⟩
  rcases hf (gAB f a b hsound_a hb) with ⟨tc, htc, hsim_c⟩
  rcases prop1_univEvalF_complete htc with ⟨c, hc⟩
  refine ⟨hSimTranslator f a b c, core_hSimTranslator f a b c, fun y' => ?_⟩
  let a_w := bijNatToWord a
  let b_w := bijNatToWord b
  let c_w := bijNatToWord c
  let x_B := encPair3 a_w b_w y'
  obtain ⟨pad₁, hpad1_def⟩ : ∃ w : Word, w = unaryPoly (K_cB f + 1)
      (K_dB f * (a_w.length + 1) * (a_w.length + 1) * (b_w.length + 1)) x_B := ⟨_, rfl⟩
  let q_c := false :: x_B
  let pad₂ := unaryPoly 1 (max 1 c_w.length) (q_c ++ [false])
  have hd6 := decPair6_encPair6 a_w b_w c_w y' pad₁ pad₂
  have hpad1_len : pad₁.length = clockBLen f a_w b_w x_B := by
    rw [hpad1_def]
    simp [unaryPoly, clockBLen]
  have hchk1 : cappedCExpCheck pad₁ (List.replicate (K_cB f) false)
      (clockBExp (K_dB f) a_w b_w) x_B = true :=
    (clockBLen_eq_capLen f a_w b_w x_B pad₁).mpr hpad1_len
  have hall1 : allFalse pad₁ = true := by
    rw [hpad1_def]
    exact (allFalse_eq_true_iff _).mpr (by simp [unaryPoly])
  have hpad2_len : pad₂.length = T_F (wordToBijNat c_w) q_c.length := by
    simp [pad₂, unaryPoly, T_F, c_w, wordToBijNat_bijNatToWord]
  have hchk2 : cappedCExpCheck pad₂ [] c_w (q_c ++ [false]) = true :=
    (T_F_eq_capLen c_w q_c pad₂).mpr hpad2_len
  have hall2 : allFalse pad₂ = true := (allFalse_eq_true_iff _).mpr (by simp [pad₂, unaryPoly])
  have hpfc_eq : evalFWithCap c_w q_c pad₂ = univEvalF c q_c := by
    rw [evalFWithCap_eq_univEvalF hpad2_len, wordToBijNat_bijNatToWord]
  have hf_eq : f.fn (evalFWithCap c_w q_c pad₂) =
      encPair4 (bijNatToWord nTrue) (bijNatToWord (b_1 f)) x_B pad₁ := by
    rw [hpfc_eq, hc q_c, hsim_c q_c]
    have hd3 := decPair3_encPair3 (bijNatToWord a) (bijNatToWord b) y'
    dsimp only [gAB, gABFn, gABTarget, q_c, x_B, a_w, b_w]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
      isEncPair3_encPair3, hd3.1, hd3.2.1, beq_self_eq_true, Bool.and_self]
    conv_rhs => rw [hpad1_def]
  have hTF_le : T_F a y'.length ≤ pad₁.length := by
    rw [hpad1_len]
    calc
      T_F a y'.length = T_F (wordToBijNat a_w) y'.length := by
        dsimp only [a_w]
        rw [wordToBijNat_bijNatToWord]
      _ ≤ clockBLen f a_w b_w x_B := T_F_le_clockBLen f a_w b_w y'
  have hcapFa_len : (cappedCExp pad₁ [] a_w (y' ++ [false])).length =
      T_F (wordToBijNat a_w) y'.length := by
    rw [cappedCExp_length]
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, List.length_append,
      List.length_singleton]
    have hTF_eq : T_F a y'.length = (y'.length + 2) ^ max 1 a_w.length := by
      simp [T_F, a_w]
    have hmin : (y'.length + 2) ^ max 1 a_w.length ≤ pad₁.length + 1 := by
      rw [← hTF_eq]
      exact le_trans hTF_le (Nat.le_succ _)
    dsimp only [a_w]
    rw [wordToBijNat_bijNatToWord]
    dsimp only [a_w] at hTF_eq
    rw [hTF_eq]
    exact min_eq_right hmin
  have hu_eq : evalFWithCap a_w y' (cappedCExp pad₁ [] a_w (y' ++ [false])) = G.fn y' := by
    rw [evalFWithCap_eq_univEvalF hcapFa_len, wordToBijNat_bijNatToWord, ha y']
  have hsim_eq : hSimTranslator f a b c y' = false :: encPair6 a_w b_w c_w y' pad₁ pad₂ := by
    dsimp only [hSimTranslator]
    conv_rhs =>
      dsimp only [a_w, b_w, c_w, x_B, q_c, pad₂]
      rw [hpad1_def]
  rw [hsim_eq]
  dsimp only [hTotalPS, hFn]
  dsimp only [x_B, q_c] at hchk1 hchk2 hf_eq
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
    isEncPair6_encPair6, hd6.1, hd6.2.1, hd6.2.2.1, hd6.2.2.2.1, hd6.2.2.2.2.1, hd6.2.2.2.2.2,
    hchk1, hall1, hchk2, hall2, hf_eq, beq_self_eq_true, Bool.and_self]
  exact hu_eq

end HSystemAndTheorem7

section InterPSAndCorollary26

private def interPS {A B : Word → Bool} (fA : TotalPS A) (fB : TotalPS B) {x₀ : Word}
    (hx₀ : A x₀ = true ∧ B x₀ = true) : TotalPS (fun x => A x && B x) :=
  let fn : Word → Word := fun pf =>
    if isEncPair2 pf && (fA.fn (decPair_1 pf) == fB.fn (decPair_2 pf)) then
      fA.fn (decPair_1 pf) else x₀
  have hpoly : CorePolyTimeFn fn :=
    core_cond_word (core_and_pred (core_isEncPair2 core_id)
      (core_eq (core_comp fA.poly (core_decPair_1 core_id))
        (core_comp fB.poly (core_decPair_2 core_id))))
      (core_comp fA.poly (core_decPair_1 core_id)) (core_const x₀)
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      dsimp only [fn]
      split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp [fA.sound (decPair_1 pf), h.2 ▸ fB.sound (decPair_2 pf)]
      · simp [hx₀.1, hx₀.2]
    complete := fun x hx => by
      simp only [Bool.and_eq_true] at hx
      rcases fA.complete x hx.1 with ⟨pA, hpA⟩
      rcases fB.complete x hx.2 with ⟨pB, hpB⟩
      exact ⟨encPair2 pA pB, by
        have hd := decPair2_encPair2 pA pB
        simp [fn, isEncPair2_encPair2, hd.1, hd.2, hpA, hpB]⟩ }

private def interProjPS {A B : Word → Bool} (fA : TotalPS A) (g : TotalPS (fun x => A x && B x))
    (left : Bool) {x₀ : Word} (hx₀ : A x₀ = true) : TotalPS A :=
  let fn : Word → Word := fun pf =>
    match pf with
    | false :: y => if left then g.fn y else fA.fn y
    | true :: y => fA.fn y
    | [] => x₀
  have hpoly : CorePolyTimeFn fn := by
    have hb0 : CorePolyTimeFn (fun x => if left = true then g.fn x.tail else fA.fn x.tail) := by
      cases left
      · exact (core_comp fA.poly core_tailW).of_eq fun _ => rfl
      · exact (core_comp g.poly core_tailW).of_eq fun _ => rfl
    have hb1 := core_comp fA.poly core_tailW
    refine (core_cond_word (core_isEmpty_pred core_id) (core_const x₀)
      (core_cond_word (core_headD_bool core_id) hb1 hb0)).of_eq fun pf => ?_
    cases pf with
    | nil => rfl
    | cons b y => cases b <;> simp [fn]
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      cases pf with
      | nil => exact hx₀
      | cons b y =>
          cases b
          · dsimp only [fn]
            split_ifs
            · exact ((Bool.and_eq_true _ _).mp (g.sound y)).1
            · exact fA.sound y
          · exact fA.sound y
    complete := fun x hx => let ⟨y, hy⟩ := fA.complete x hx; ⟨true :: y, hy⟩ }

/-- Intersection preserves `HasPOptimalPS` whenever `A ∧ B` is nonempty. -/
theorem hasPOptimalPS_inter {A B : Word → Bool}
    (hA : HasPOptimalPS A) (hB : HasPOptimalPS B) {x₀ : Word}
    (hx₀ : A x₀ = true ∧ B x₀ = true) : HasPOptimalPS (fun x => A x && B x) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨interPS fA fB hx₀, fun g => ?_⟩
  let gA : TotalPS A := interProjPS fA g true hx₀.1
  let gB : TotalPS B :=
    { fn := fun pf => match pf with | false :: y => g.fn y | true :: y => fB.fn y | [] => x₀
      poly := (core_cond_word (core_isEmpty_pred core_id) (core_const x₀)
        (core_cond_word (core_headD_bool core_id) (core_comp fB.poly core_tailW)
          (core_comp g.poly core_tailW))).of_eq fun pf => by
            cases pf with | nil => rfl | cons b y => cases b <;> rfl
      sound := fun pf => by
        cases pf with
        | nil => exact hx₀.2
        | cons b y =>
            cases b
            · exact ((Bool.and_eq_true _ _).mp (g.sound y)).2
            · exact fB.sound y
      complete := fun x hx => let ⟨y, hy⟩ := fB.complete x hx; ⟨true :: y, hy⟩ }
  rcases hfA gA with ⟨tA, htA, hsimA⟩
  rcases hfB gB with ⟨tB, htB, hsimB⟩
  refine ⟨fun w => encPair2 (tA (false :: w)) (tB (false :: w)),
    core_encPair2 (core_comp htA (core_append (core_const [false]) core_id))
      (core_comp htB (core_append (core_const [false]) core_id)), fun w => ?_⟩
  have h1 : fA.fn (tA (false :: w)) = g.fn w := hsimA (false :: w)
  have h2 : fB.fn (tB (false :: w)) = g.fn w := hsimB (false :: w)
  have hd := decPair2_encPair2 (tA (false :: w)) (tB (false :: w))
  simp [interPS, isEncPair2_encPair2, hd.1, hd.2, h1, h2]

/-- Intersection preserves `HasOptimalPS` whenever `A ∧ B` is nonempty. -/
theorem hasOptimalPS_inter {A B : Word → Bool}
    (hA : HasOptimalPS A) (hB : HasOptimalPS B) {x₀ : Word}
    (hx₀ : A x₀ = true ∧ B x₀ = true) : HasOptimalPS (fun x => A x && B x) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨interPS fA fB hx₀, fun g => ?_⟩
  let gA : TotalPS A := interProjPS fA g true hx₀.1
  let gB : TotalPS B :=
    { fn := fun pf => match pf with | false :: y => g.fn y | true :: y => fB.fn y | [] => x₀
      poly := (core_cond_word (core_isEmpty_pred core_id) (core_const x₀)
        (core_cond_word (core_headD_bool core_id) (core_comp fB.poly core_tailW)
          (core_comp g.poly core_tailW))).of_eq fun pf => by
            cases pf with | nil => rfl | cons b y => cases b <;> rfl
      sound := fun pf => by
        cases pf with
        | nil => exact hx₀.2
        | cons b y =>
            cases b
            · exact ((Bool.and_eq_true _ _).mp (g.sound y)).2
            · exact fB.sound y
      complete := fun x hx => let ⟨y, hy⟩ := fB.complete x hx; ⟨true :: y, hy⟩ }
  rcases hfA gA with ⟨c1, d1, h1⟩
  rcases hfB gB with ⟨c2, d2, h2⟩
  refine ⟨(2 * (c1 + c2)) * 2 ^ max d1 d2 + 4, max d1 d2, fun w => ?_⟩
  rcases h1 (false :: w) with ⟨pA, hpA, hlen1⟩
  rcases h2 (false :: w) with ⟨pB, hpB, hlen2⟩
  have hpA' : fA.fn pA = g.fn w := hpA
  have hpB' : fB.fn pB = g.fn w := hpB
  refine ⟨encPair2 pA pB, ?_, ?_⟩
  · have hd := decPair2_encPair2 pA pB
    simp [interPS, isEncPair2_encPair2, hd.1, hd.2, hpA', hpB']
  · rw [encPair2_length]
    have hl1 : pA.length ≤ c1 * (w.length + 2) ^ d1 := by simpa using hlen1
    have hl2 : pB.length ≤ c2 * (w.length + 2) ^ d2 := by simpa using hlen2
    have hpow1 : (w.length + 2) ^ d1 ≤ 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by
      have : w.length + 2 ≤ 2 * (w.length + 1) := by omega
      calc
        (w.length + 2) ^ d1 ≤ (w.length + 2) ^ max d1 d2 :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        _ ≤ (2 * (w.length + 1)) ^ max d1 d2 := Nat.pow_le_pow_left this _
        _ = 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := Nat.mul_pow _ _ _
    have hpow2 : (w.length + 2) ^ d2 ≤ 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by
      have : w.length + 2 ≤ 2 * (w.length + 1) := by omega
      calc
        (w.length + 2) ^ d2 ≤ (w.length + 2) ^ max d1 d2 :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        _ ≤ (2 * (w.length + 1)) ^ max d1 d2 := Nat.pow_le_pow_left this _
        _ = 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := Nat.mul_pow _ _ _
    have h1pow : 1 ≤ (w.length + 1) ^ max d1 d2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm1 : pA.length ≤ c1 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by
      calc pA.length ≤ c1 * (w.length + 2) ^ d1 := hl1
      _ ≤ c1 * (2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2) := Nat.mul_le_mul_left _ hpow1
      _ = c1 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by ring
    have hm2 : pB.length ≤ c2 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by
      calc pB.length ≤ c2 * (w.length + 2) ^ d2 := hl2
      _ ≤ c2 * (2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2) := Nat.mul_le_mul_left _ hpow2
      _ = c2 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 := by ring
    calc
      2 * (pA.length + pB.length + 2)
          ≤ 2 * (c1 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2 +
              c2 * 2 ^ max d1 d2 * (w.length + 1) ^ max d1 d2) + 4 * (w.length + 1) ^ max d1 d2 := by
            omega
      _ = (2 * (c1 + c2) * 2 ^ max d1 d2 + 4) * (w.length + 1) ^ max d1 d2 := by ring

/-- Constructive `TotalPS A` pulled back along a `ManyOnePolyReduces A B` given `TotalPS B`
and a membership witness `A x₀ = true`. -/
noncomputable def totalPSOfManyOneReduces {A B : Word → Bool} (hred : ManyOnePolyReduces A B)
    (fB : TotalPS B) {x₀ : Word} (hx₀ : A x₀ = true) : TotalPS A :=
  let r := Classical.choose hred
  have hr_spec : CorePolyTimeFn r ∧ ∀ x, A x = B (r x) := Classical.choose_spec hred
  let fn : Word → Word := fun pf =>
    if isEncPair2 pf && (fB.fn (decPair_2 pf) == r (decPair_1 pf)) then decPair_1 pf else x₀
  have hpoly : CorePolyTimeFn fn :=
    core_cond_word (core_and_pred (core_isEncPair2 core_id)
      (core_eq (core_comp fB.poly (core_decPair_2 core_id))
        (core_comp hr_spec.1 (core_decPair_1 core_id))))
      (core_decPair_1 core_id) (core_const x₀)
  { fn := fn
    poly := hpoly
    sound := fun pf => by
      dsimp only [fn]
      split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [hr_spec.2 (decPair_1 pf), ← h.2]
        exact fB.sound (decPair_2 pf)
      · exact hx₀
    complete := fun x hx => by
      rw [hr_spec.2 x] at hx
      rcases fB.complete (r x) hx with ⟨p, hp⟩
      exact ⟨encPair2 x p, by
        have hd := decPair2_encPair2 x p
        simp [fn, isEncPair2_encPair2, hd.1, hd.2, hp]⟩ }

/-- `[Egidy23]` Corollary 26 (`DP ↔ coDP` `p`-optimal upward translation):
`DP` has `p`-optimal proof systems for all its nonempty languages if and only if `coDP` does. -/
theorem cor26_DP_iff_coDP_pOptimal :
    ClassHasPOptimalPS InBM_DP ↔ ClassHasPOptimalPS InBM_coDP := by
  constructor
  · intro hDP
    have hD_opt : HasPOptimalPS D_lang := hDP D_lang d_lang_in_DP ⟨_, fBaseD.sound []⟩
    have hcoD_opt : HasPOptimalPS coD_lang := dp_to_codp_pOptimal hD_opt
    exact (kmt03_cor3_complete_pOptimal ⟨coD_lang_in_coDP, fun _ hL => coD_lang_coDP_hard hL⟩
      ⟨_, hBaseCoD.sound []⟩
      (fun L hL ⟨x₀, hx₀⟩ => ⟨totalPSOfManyOneReduces (coD_lang_coDP_hard hL) hBaseCoD hx₀⟩)).mp
      hcoD_opt
  · intro hcoDP L hL ⟨x₀, hx₀⟩
    have hL_f : TotalPS L := totalPSOfManyOneReduces (d_lang_DP_hard hL) fBaseD hx₀
    rcases hL with ⟨A, B, hA, hB, hspec⟩
    have hT := (inBM_P_iff_corePolyTimeFn (fun _ => true)).mpr (core_const [true])
    have hF := (inBM_P_iff_corePolyTimeFn (fun _ => false)).mpr (core_const [false])
    have hA_coDP : InBM_coDP A :=
      ⟨fun _ => true, A, inBM_P_to_alt true 1 hT, hA, fun x => by simp⟩
    have hBc_coDP : InBM_coDP (fun x => !B x) :=
      ⟨B, fun _ => false, hB, inBM_P_to_alt true 1 hF, fun x => by simp⟩
    have hx₀_ab : A x₀ = true ∧ (!B x₀) = true := by
      have hx := hspec x₀
      rw [hx₀] at hx
      exact (Bool.and_eq_true _ _).mp hx.symm
    have hA_opt : HasPOptimalPS A := hcoDP A hA_coDP ⟨x₀, hx₀_ab.1⟩
    have hBc_opt : HasPOptimalPS (fun x => !B x) := hcoDP (fun x => !B x) hBc_coDP ⟨x₀, hx₀_ab.2⟩
    have hAB_opt := hasPOptimalPS_inter hA_opt hBc_opt hx₀_ab
    exact kmt03_prop2_pOptimal ⟨fun x => x, core_id, hspec⟩ hL_f hAB_opt

end InterPSAndCorollary26

end PNP.Egidy23DPCoDPUpwardTheorem
