/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Vino05WinWinCollapseAndKannanCore
import PNP.PolyTimeTransducerBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Vinodchandran (2005): `PP ⊄ SIZE(n^k)`, LFKN Collapse, and Fixed-Polynomial Sharpness

This module completes the proof of N. V. Vinodchandran's (2005) unconditional fixed-polynomial
circuit lower bound for `PP` (`doi:10.1016/j.tcs.2005.07.032`):

1. **LFKN Sum-Check over `ZMod p` & Cook–Levin Collapse (`vino05_pp_in_ppoly_implies_sigma2_in_ma`)**:
   arithmetizes `FiniteSearch.Formula` over finite prime fields `ZMod p`, constructs a single
   universal `PP` partial-sum threshold language (`lfknPartialSumThresh`), implements Lagrange
   interpolation and binary search in `CorePolyTimeFn`, and proves exact completeness (`1`) and
   polynomial-root soundness (`≤ 2 * D^2 / 2^(D+7) ≤ 1/3`) via `Polynomial.card_roots'`.
2. **Main Unconditional Lower Bound (`vinodchandran2005_pp_not_in_size_nk`)**: combines
   `MA ⊆ PP`, Kannan's `Σ₃^P` diagonalizer (`kannanDiagLang k ∉ SIZE(n^k)`), Karp–Lipton prefix
   self-reduction (`Σ₃^P ⊆ Σ₂^P`), and LFKN (`Σ₂^P ⊆ MA`) to prove unconditionally
   `∀ k ≥ 1, ∃ L, InPP L ∧ ¬ InSize (fun n => n ^ k) L`.
3. **Structural Win-Win Collapse (`vino05_pp_in_ppoly_collapses_ph_to_ma`)** and **Sharpness
   (`kannanDiagLang_inPPoly` + kernel-checked `decide`/`rfl` witnesses)**: proves that each
   diagonalizer `kannanDiagLang k` lies in `P/poly \ SIZE(n^k)`, isolating why the witness
   depends on `k` and why `PP ⊄ P/poly` remains open.
-/

namespace PNP.Vino05PPFixedPolyLBAndSharpnessTheorem

open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.Vino05PPAndMACircuitCore
open PNP.Vino05WinWinCollapseAndKannanCore
open PNP.FiniteSearch

/-!
## Section 1: Formula Arithmetization and `CorePolyTimeFn` Prime-Field Evaluator
-/

/-! ### `CorePolyTimeFn` Formula Parser, Tokenizer, and Prime-Field Stack Evaluator -/

private def tokStep (st : Word) (_ : Nat) : Word :=
  let ok := (fstWord st).headD false; let r1 := sndWord st; let rem := fstWord r1; let toks := sndWord r1
  if !ok || rem.isEmpty then
    st
  else
    match rem with
    | false :: false :: r => pairWord [true] (pairWord r (pairWord [false, false] toks))
    | false :: true :: r => pairWord [true] (pairWord r (pairWord [false, true] toks))
    | true :: false :: r => pairWord [true] (pairWord r (pairWord [true, false] toks))
    | true :: true :: true :: r =>
        let pu := parseUnaryW r; let pok := (fstWord pu).headD false
        let idxU := fstWord (sndWord pu); let r' := sndWord (sndWord pu)
        if pok then
          pairWord [true] (pairWord r' (pairWord (true :: true :: idxU) toks))
        else
          pairWord [false] (pairWord [] toks)
    | _ => pairWord [false] (pairWord [] toks)

/-- Left-to-right tokenizer for `SATCertificate.encodeBody`, producing a reversed `pairWord`-linked
token stack in `CorePolyTimeFn`. -/
def tokenizeBodyW (body : Word) : Word :=
  (List.range body.length).foldl tokStep (pairWord [true] (pairWord body []))

private theorem tokStep_idle (m : Nat) (ok : Bool) (rem toks : Word)
    (h : (!ok || rem.isEmpty) = true) :
    (List.range m).foldl tokStep (pairWord [ok] (pairWord rem toks)) =
      pairWord [ok] (pairWord rem toks) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp [tokStep, fstWord_pairWord, sndWord_pairWord, h]

private theorem tokStep_length_step (st : Word) (j : Nat) :
    let rem := fstWord (sndWord st); let toks := sndWord (sndWord st); let st' := tokStep st j
    (fstWord st').length ≤ max 1 (fstWord st).length ∧
    (fstWord (sndWord st')).length ≤ rem.length ∧
    (sndWord (sndWord st')).length ≤ toks.length + 2 * rem.length + 6 := by
  dsimp only; simp only [tokStep]
  by_cases hidle : (!(fstWord st).headD false || (fstWord (sndWord st)).isEmpty) = true
  · simp only [hidle, ↓reduceIte]
    exact ⟨le_max_right _ _, le_rfl, by omega⟩
  · simp only [hidle, Bool.false_eq_true, ↓reduceIte]
    cases hrem : fstWord (sndWord st) with
    | nil => simp [hrem] at hidle
    | cons b0 r0 =>
        cases r0 with
        | nil =>
            cases b0 <;> simp [fstWord_pairWord, sndWord_pairWord] <;> omega
        | cons b1 r1 =>
            cases b0 with
            | false =>
                cases b1 <;> simp [fstWord_pairWord, sndWord_pairWord, pairWord_length] <;> omega
            | true =>
                cases b1 with
                | false => simp [fstWord_pairWord, sndWord_pairWord, pairWord_length]; omega
                | true =>
                    cases r1 with
                    | nil => simp [fstWord_pairWord, sndWord_pairWord]; omega
                    | cons b2 r2 =>
                        cases b2 with
                        | false => simp [fstWord_pairWord, sndWord_pairWord]; omega
                        | true =>
                            by_cases hpok : (fstWord (parseUnaryW r2)).headD false = true
                            · simp only [hpok, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
                                pairWord_length, List.length_cons]
                              have hpu := parseUnaryW_sound hpok; have hlenEq := congrArg List.length hpu
                              simp only [List.length_append, SATCertificate.unary_length] at hlenEq
                              exact ⟨le_max_left _ _, by omega, by omega⟩
                            · simp only [hpok, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
                                sndWord_pairWord]
                              exact ⟨le_max_left _ _, Nat.zero_le _, by omega⟩

private theorem core_tokenizeBodyW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => tokenizeBodyW (f x)) := by
  rcases core_length_bound hf with ⟨cF, kF, hF⟩
  have hstep : CorePolyTimeFn (fun q => tokStep (fstWord (sndWord q)) (sndWord (sndWord q)).length) := by
    have hst := core_fst_of core_snd; have hok := core_headDefFalse (core_fst_of hst)
    have hr1 := core_snd_of hst; have hrem := core_fst_of hr1
    have htoks := core_snd_of hr1; have hidle := core_orBool (core_notBool hok) (core_isEmpty hrem)
    have hfail := core_pair (core_const [false]) (core_pair (core_const []) htoks)
    have hb0 := core_headDefFalse hrem; have hr0 := core_tailW_of hrem
    have hr0Nil := core_isEmpty hr0; have hb1 := core_headDefFalse hr0
    have hr1w := core_tailW_of hr0; have hr1Nil := core_isEmpty hr1w
    have hb2 := core_headDefFalse hr1w; have hr2w := core_tailW_of hr1w
    have hpu := core_parseUnaryW hr2w; have hpok := core_headDefFalse (core_fst_of hpu)
    have hidxU := core_fst_of (core_snd_of hpu); have hr' := core_snd_of (core_snd_of hpu)
    have hvar := core_iteBool hpok
      (core_pair (core_const [true])
        (core_pair hr' (core_pair (core_consBit_of (core_consBit_of hidxU true) true) htoks)))
      hfail
    have htt := core_iteBool hr1Nil hfail (core_iteBool hb2 hvar hfail)
    have htrueBranch := core_iteBool hb1 htt
      (core_pair (core_const [true]) (core_pair hr1w (core_pair (core_const [true, false]) htoks)))
    have hfalseBranch := core_iteBool hb1
      (core_pair (core_const [true]) (core_pair hr1w (core_pair (core_const [false, true]) htoks)))
      (core_pair (core_const [true]) (core_pair hr1w (core_pair (core_const [false, false]) htoks)))
    have hnonNil := core_iteBool hr0Nil hfail (core_iteBool hb0 htrueBranch hfalseBranch)
    exact (core_iteBool hidle hst hnonNil).of_eq fun q => by
      simp only [tokStep]
      cases h1 : (!(fstWord (fstWord (sndWord q))).headD false ||
          (fstWord (sndWord (fstWord (sndWord q)))).isEmpty) with
      | true => rfl
      | false =>
          cases hr : fstWord (sndWord (fstWord (sndWord q))) with
          | nil => simp [hr] at h1
          | cons b0 r0 =>
              cases r0 with
              | nil => cases b0 <;> rfl
              | cons b1 r1 =>
                  cases b0 with
                  | false => cases b1 <;> rfl
                  | true =>
                      cases b1 with
                      | false => rfl
                      | true =>
                          cases r1 with
                          | nil => rfl
                          | cons b2 r2 =>
                              cases b2 with
                              | false => rfl
                              | true =>
                                  cases (fstWord (parseUnaryW r2)).headD false <;> rfl
  have hbd : ∀ (body : Word) (j : Nat),
      let st := (List.range j).foldl tokStep (pairWord [true] (pairWord body []))
      (fstWord st).length ≤ 1 ∧
      (fstWord (sndWord st)).length ≤ body.length ∧
      (sndWord (sndWord st)).length ≤ j * (2 * body.length + 6) := by
    intro body j
    induction j with
    | zero => simp [fstWord_pairWord, sndWord_pairWord]
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih with ⟨h1, h2, h3⟩
        have hs := tokStep_length_step ((List.range j).foldl tokStep (pairWord [true] (pairWord body []))) j
        refine ⟨by have := hs.1; omega, Nat.le_trans hs.2.1 h2, ?_⟩
        have hstep3 := hs.2.2
        have hmul : (j + 1) * (2 * body.length + 6) = j * (2 * body.length + 6) + (2 * body.length + 6) := by ring
        omega
  exact core_rangeFold (nFn := f) (initFn := fun x => pairWord [true] (pairWord (f x) []))
    (step := fun _ st j => tokStep st j)
    hf (core_pair (core_const [true]) (core_pair hf (core_const []))) hstep
    (2 * cF * cF + 10 * cF + 10) (2 * kF) (fun x j hj => by
      have hst := hbd (f x) j; set st := (List.range j).foldl tokStep (pairWord [true] (pairWord (f x) []))
      have hstLen : st.length ≤ 2 * (fstWord st).length + 1 +
          (2 * (fstWord (sndWord st)).length + 1 + (sndWord (sndWord st)).length) := by
        -- Use exact pairWord structure of `st`
        have hpair : ∀ k, ∃ a b c,
            (List.range k).foldl tokStep (pairWord [true] (pairWord (f x) [])) =
              pairWord a (pairWord b c) := by
          intro k
          induction k with
          | zero => exact ⟨[true], f x, [], rfl⟩
          | succ k ihk =>
              rcases ihk with ⟨a, b, c, hEq⟩
              rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
              simp only [tokStep, fstWord_pairWord, sndWord_pairWord]
              by_cases h0 : (!a.headD false || b.isEmpty) = true
              · simp only [h0, ↓reduceIte]; exact ⟨a, b, c, rfl⟩
              · simp only [h0, Bool.false_eq_true, ↓reduceIte]
                cases b with
                | nil => exact ⟨[false], [], c, rfl⟩
                | cons b0 r0 =>
                    cases r0 with
                    | nil => cases b0 <;> exact ⟨[false], [], c, rfl⟩
                    | cons b1 r1 =>
                        cases b0 with
                        | false => cases b1 <;> exact ⟨[true], r1, _, rfl⟩
                        | true =>
                            cases b1 with
                            | false => exact ⟨[true], r1, _, rfl⟩
                            | true =>
                                cases r1 with
                                | nil => exact ⟨[false], [], c, rfl⟩
                                | cons b2 r2 =>
                                    cases b2 with
                                    | false => exact ⟨[false], [], c, rfl⟩
                                    | true =>
                                        by_cases hp : (fstWord (parseUnaryW r2)).headD false = true
                                        · simp only [hp, ↓reduceIte]; exact ⟨[true], _, _, rfl⟩
                                        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                                          exact ⟨[false], [], c, rfl⟩
        rcases hpair j with ⟨a, b, c, hEq⟩
        rw [show st = pairWord a (pairWord b c) from hEq, pairWord_length, pairWord_length,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        omega
      have h1 : 1 ≤ (x.length + 1) ^ kF := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow2 : ((x.length + 1) ^ kF) ^ 2 = (x.length + 1) ^ (2 * kF) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hle2 : (x.length + 1) ^ kF ≤ (x.length + 1) ^ (2 * kF) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hsq : j * (f x).length ≤ cF * cF * (x.length + 1) ^ (2 * kF) := by
        have hfx := hF x
        calc j * (f x).length ≤ (f x).length * (f x).length := Nat.mul_le_mul_right _ hj
          _ ≤ (cF * (x.length + 1) ^ kF) * (cF * (x.length + 1) ^ kF) := Nat.mul_le_mul hfx hfx
          _ = cF * cF * ((x.length + 1) ^ kF) ^ 2 := by ring
          _ = cF * cF * (x.length + 1) ^ (2 * kF) := by rw [hpow2]
      have hfx := hF x
      have hj' : j ≤ cF * (x.length + 1) ^ (2 * kF) :=
        Nat.le_trans hj (Nat.le_trans hfx (Nat.mul_le_mul_left cF hle2))
      have hfx' : (f x).length ≤ cF * (x.length + 1) ^ (2 * kF) :=
        Nat.le_trans hfx (Nat.mul_le_mul_left cF hle2)
      have h1' : 1 ≤ (x.length + 1) ^ (2 * kF) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hmul2 : j * (2 * (f x).length + 6) = 2 * (j * (f x).length) + 6 * j := by ring
      rcases hst with ⟨hst1, hst2, hst3⟩
      nlinarith)

/-- Reversed token list corresponding to `SATCertificate.encodeBody f`. -/
def formulaTokens {v : Nat} : Formula v → Word → Word
  | .falsum, acc => pairWord [false, false] acc
  | .neg g, acc => formulaTokens g (pairWord [false, true] acc)
  | .conj g₁ g₂, acc => formulaTokens g₂ (formulaTokens g₁ (pairWord [true, false] acc))
  | .var i, acc => pairWord (true :: true :: unaryWord i.val) acc

/-- Number of syntax-tree nodes in a `Formula v`. -/
def formulaNodes {v : Nat} : Formula v → Nat
  | .falsum => 1
  | .neg g => 1 + formulaNodes g
  | .conj g₁ g₂ => 1 + formulaNodes g₁ + formulaNodes g₂
  | .var _ => 1

private theorem formulaNodes_le_encodeBody {v : Nat} (f : Formula v) :
    formulaNodes f ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | falsum => simp [formulaNodes, SATCertificate.encodeBody]
  | neg g ih => simp [formulaNodes, SATCertificate.encodeBody]; omega
  | conj g₁ g₂ ih₁ ih₂ => simp [formulaNodes, SATCertificate.encodeBody]; omega
  | var i => simp [formulaNodes, SATCertificate.encodeBody, SATCertificate.unary]

private theorem tokStep_shift (a b : Nat) (st : Word) :
    (List.range (a + b)).foldl tokStep st =
      (List.range b).foldl tokStep ((List.range a).foldl tokStep st) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]; rfl

private theorem tokStep_encodeBody {v : Nat} (f : Formula v) :
    ∀ (rest toks : Word),
      (List.range (formulaNodes f)).foldl tokStep
        (pairWord [true] (pairWord (SATCertificate.encodeBody f ++ rest) toks)) =
      pairWord [true] (pairWord rest (formulaTokens f toks)) := by
  induction f with
  | falsum =>
      intro rest toks
      simp [formulaNodes, formulaTokens, SATCertificate.encodeBody, tokStep, fstWord_pairWord, sndWord_pairWord]
  | neg g ih =>
      intro rest toks; rw [show formulaNodes (.neg g) = 1 + formulaNodes g from rfl, tokStep_shift]
      simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append, List.range_one, List.foldl_cons,
        List.foldl_nil, tokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ih rest (pairWord [false, true] toks)
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest toks
      rw [show formulaNodes (.conj g₁ g₂) = 1 + (formulaNodes g₁ + formulaNodes g₂) by
        simp [formulaNodes]; omega, tokStep_shift, tokStep_shift]
      simp only [SATCertificate.encodeBody, List.append_assoc, List.cons_append, List.nil_append, List.range_one,
        List.foldl_cons, List.foldl_nil, tokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [ih₁ (SATCertificate.encodeBody g₂ ++ rest) (pairWord [true, false] toks)]
      exact ih₂ rest (formulaTokens g₁ (pairWord [true, false] toks))
  | var i =>
      intro rest toks
      simp only [formulaNodes, formulaTokens, SATCertificate.encodeBody,
        List.cons_append, List.nil_append, List.range_one, List.foldl_cons, List.foldl_nil,
        tokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
        List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte, parseUnaryW_append]

private theorem tokenizeBodyW_encodeBody {v : Nat} (f : Formula v) :
    tokenizeBodyW (SATCertificate.encodeBody f) =
      pairWord [true] (pairWord [] (formulaTokens f [])) := by
  have hle := formulaNodes_le_encodeBody f
  have hsp : (SATCertificate.encodeBody f).length =
      formulaNodes f + ((SATCertificate.encodeBody f).length - formulaNodes f) := by omega
  unfold tokenizeBodyW; rw [hsp, tokStep_shift]; have h1 := tokStep_encodeBody f [] []
  rw [List.append_nil] at h1
  rw [h1]; exact tokStep_idle _ true [] (formulaTokens f []) rfl

private def evalTokStep (v B : Nat) (pBits valsFlat : Word) (st : Word) (_ : Nat) : Word :=
  let ok := (fstWord st).headD false; let r1 := sndWord st; let remToks := fstWord r1; let stk := sndWord r1
  if !ok || remToks.isEmpty then
    st
  else
    let tok := fstWord remToks; let restToks := sndWord remToks
    match tok with
    | [false, false] =>
        pairWord [true] (pairWord restToks (pairWord (List.replicate B false) stk))
    | [false, true] =>
        if stk.isEmpty then
          pairWord [false] (pairWord [] [])
        else
          let a := fstWord stk; let stk' := sndWord stk; let res := modSubBits B (padWord B [true]) a pBits
          pairWord [true] (pairWord restToks (pairWord res stk'))
    | [true, false] =>
        if stk.isEmpty || (sndWord stk).isEmpty then
          pairWord [false] (pairWord [] [])
        else
          let a := fstWord stk; let stk1 := sndWord stk; let b := fstWord stk1; let stk2 := sndWord stk1
          let res := modMulBits B a b pBits
          pairWord [true] (pairWord restToks (pairWord res stk2))
    | true :: true :: idxU =>
        if idxU.length < v then
          let raw := padWord B (sliceChunk valsFlat B idxU.length); let res := modBits B raw pBits
          pairWord [true] (pairWord restToks (pairWord res stk))
        else
          pairWord [false] (pairWord [] [])
    | _ => pairWord [false] (pairWord [] [])

/-- Polynomial-time validator and prime-field evaluator for `SATCertificate.encodeFormula`:
returns `pairWord [isValid] valBits` where `valBits` has length `pBits.length`. -/
def evalFormulaModW (wForm pBits valsFlat : Word) : Word :=
  let B := pBits.length; let pu := parseUnaryW wForm
  let hok := (fstWord pu).headD false; let vU := fstWord (sndWord pu)
  let body := sndWord (sndWord pu); let tr := tokenizeBodyW body
  let tokOk := (fstWord tr).headD false; let remBody := fstWord (sndWord tr); let toks := sndWord (sndWord tr)
  let ev := (List.range body.length).foldl (evalTokStep vU.length B pBits valsFlat)
    (pairWord [true] (pairWord toks []))
  let evOk := (fstWord ev).headD false; let remToks := fstWord (sndWord ev); let stk := sndWord (sndWord ev)
  let valid := hok && tokOk && remBody.isEmpty && evOk && remToks.isEmpty &&
    !stk.isEmpty && (sndWord stk).isEmpty
  pairWord [valid] (padWord B (fstWord stk))

private theorem evalTokStep_idle (v B : Nat) (pBits valsFlat : Word) (m : Nat)
    (ok : Bool) (remToks stk : Word) (h : (!ok || remToks.isEmpty) = true) :
    (List.range m).foldl (evalTokStep v B pBits valsFlat) (pairWord [ok] (pairWord remToks stk)) =
      pairWord [ok] (pairWord remToks stk) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp [evalTokStep, fstWord_pairWord, sndWord_pairWord, h]

private theorem evalTokStep_shift (v B : Nat) (pBits valsFlat : Word) (a b : Nat) (st : Word) :
    (List.range (a + b)).foldl (evalTokStep v B pBits valsFlat) st =
      (List.range b).foldl (evalTokStep v B pBits valsFlat)
        ((List.range a).foldl (evalTokStep v B pBits valsFlat) st) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]; rfl

private theorem pairWord_ne_nil (a b : Word) : (pairWord a b).isEmpty = false := by
  have hlen : 1 ≤ (pairWord a b).length := by rw [pairWord_length]; omega
  cases h : pairWord a b with
  | nil => simp [h] at hlen
  | cons _ _ => rfl

private theorem evalTokStep_formulaTokens {v B pVal : Nat} (hB : 1 ≤ B) (hp2 : 2 ≤ pVal)
    (hpLt : pVal < 2 ^ B) (valsFlat : Word) (f : Formula v) :
    let pBits := wordOfNatLen B pVal
    let a : Fin v → ZMod pVal := fun j => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal)
    ∀ (restToks stk : Word),
      (List.range (formulaNodes f)).foldl (evalTokStep v B pBits valsFlat)
        (pairWord [true] (pairWord (formulaTokens f restToks) stk)) =
      pairWord [true] (pairWord restToks (pairWord (wordOfNatLen B (arithEval f a).val) stk)) := by
  have : NeZero pVal := ⟨by omega⟩
  have hpLen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  have hpNat : natOfWord (wordOfNatLen B pVal) = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLt]
  have hpPos : 0 < natOfWord (wordOfNatLen B pVal) := by rw [hpNat]; omega
  dsimp only
  induction f with
  | falsum =>
      intro restToks stk
      have h0 : wordOfNatLen B 0 = List.replicate B false := by
        have h := wordOfNatLen_natOfWord (List.replicate B false)
        simpa [natOfWord_replicate_false] using h
      simp [formulaNodes, formulaTokens, arithEval, evalTokStep, fstWord_pairWord,
        sndWord_pairWord, pairWord_ne_nil, h0]
  | var i =>
      intro restToks stk
      simp only [formulaNodes, formulaTokens, arithEval, List.range_one, List.foldl_cons, List.foldl_nil,
        evalTokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, pairWord_ne_nil,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, unaryWord_length, i.isLt]
      have hdiv := divModBits_spec (B := B)
        (a := padWord B (sliceChunk valsFlat B i.val)) (m := wordOfNatLen B pVal)
        (le_of_eq (padWord_length B _)) (le_of_eq hpLen) hpPos
      have hinv := wordOfNatLen_natOfWord
        (modBits B (padWord B (sliceChunk valsFlat B i.val)) (wordOfNatLen B pVal))
      rw [hdiv.2.1, hdiv.2.2.2, hpNat] at hinv
      have hz : ((natOfWord (padWord B (sliceChunk valsFlat B i.val)) : ZMod pVal)).val =
          natOfWord (padWord B (sliceChunk valsFlat B i.val)) % pVal := by
        rw [ZMod.val_natCast]
      rw [hz, hinv]
  | neg g ih =>
      intro restToks stk
      rw [show formulaNodes (.neg g) = formulaNodes g + 1 by simp [formulaNodes]; omega, evalTokStep_shift]
      simp only [formulaTokens]; rw [ih (pairWord [false, true] restToks) stk]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, evalTokStep, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons, Bool.not_true, pairWord_ne_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hsub := modSubBits_spec (B := B) (a := padWord B [true])
        (b := wordOfNatLen B (arithEval g (fun j =>
          (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal))).val)
        (m := wordOfNatLen B pVal)
        (le_of_eq (padWord_length B _)) (le_of_eq (wordOfNatLen_length B _)) (le_of_eq hpLen) hpPos
      have h1Val : natOfWord (padWord B [true]) = 1 := by
        rw [natOfWord_padWord_eq (by simp; omega)]; rfl
      set xZ := arithEval g (fun j => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal))
      have hxLt : xZ.val < pVal := ZMod.val_lt xZ
      have hxMod : natOfWord (wordOfNatLen B xZ.val) = xZ.val := by
        rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans hxLt hpLt)]
      have hsubVal : natOfWord (modSubBits B (padWord B [true]) (wordOfNatLen B xZ.val)
          (wordOfNatLen B pVal)) = (1 - xZ).val := by
        rw [hsub.2, h1Val, hxMod, hpNat, Nat.mod_eq_of_lt hxLt]
        have hcast : ((1 + (pVal - xZ.val) : Nat) : ZMod pVal) = 1 - xZ := by
          rw [Nat.cast_add, Nat.cast_sub (le_of_lt hxLt), ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val, Nat.cast_one, ← sub_eq_add_neg]
        rw [← hcast, ZMod.val_natCast]
      have hinv := wordOfNatLen_natOfWord
        (modSubBits B (padWord B [true]) (wordOfNatLen B xZ.val) (wordOfNatLen B pVal))
      rw [hsub.1, hsubVal] at hinv
      simp only [arithEval]; rw [← hinv]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro restToks stk
      rw [show formulaNodes (.conj g₁ g₂) = formulaNodes g₂ + (formulaNodes g₁ + 1) by
        simp [formulaNodes]; omega, evalTokStep_shift, evalTokStep_shift]
      simp only [formulaTokens]; rw [ih₂ (formulaTokens g₁ (pairWord [true, false] restToks)) stk]
      rw [ih₁ (pairWord [true, false] restToks) _]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, evalTokStep, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons, Bool.not_true, pairWord_ne_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      set x₁ := arithEval g₁ (fun j => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal))
      set x₂ := arithEval g₂ (fun j => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal))
      have hmul := modMulBits_spec (B := B) (a := wordOfNatLen B x₁.val) (b := wordOfNatLen B x₂.val)
        (m := wordOfNatLen B pVal) (le_of_eq (wordOfNatLen_length B _))
        (le_of_eq (wordOfNatLen_length B _)) (le_of_eq hpLen) hpPos
      have h1Mod : natOfWord (wordOfNatLen B x₁.val) = x₁.val := by
        rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt x₁) hpLt)]
      have h2Mod : natOfWord (wordOfNatLen B x₂.val) = x₂.val := by
        rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt x₂) hpLt)]
      have hmulVal : natOfWord (modMulBits B (wordOfNatLen B x₁.val) (wordOfNatLen B x₂.val)
          (wordOfNatLen B pVal)) = (x₁ * x₂).val := by
        rw [hmul.2, h1Mod, h2Mod, hpNat]; exact (ZMod.val_mul x₁ x₂).symm
      have hinv := wordOfNatLen_natOfWord
        (modMulBits B (wordOfNatLen B x₁.val) (wordOfNatLen B x₂.val) (wordOfNatLen B pVal))
      rw [hmul.1, hmulVal] at hinv
      simp only [arithEval]; rw [← hinv]

/-- Exact forward specification of `evalFormulaModW` on any valid encoded formula
`SATCertificate.encodeFormula f`. -/
theorem evalFormulaModW_encodeFormula {v B pVal : Nat} (hB : 1 ≤ B) (hp2 : 2 ≤ pVal)
    (hpLt : pVal < 2 ^ B) (valsFlat : Word) (f : Formula v) :
    evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) valsFlat =
      pairWord [true] (wordOfNatLen B
        (arithEval f (fun j => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal))).val) := by
  have hpLen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  have hle := formulaNodes_le_encodeBody f
  have hsp : (SATCertificate.encodeBody f).length =
      formulaNodes f + ((SATCertificate.encodeBody f).length - formulaNodes f) := by omega
  unfold evalFormulaModW
  simp only [SATCertificate.encodeFormula, hpLen, parseUnaryW_append, fstWord_pairWord,
    sndWord_pairWord, List.headD_cons, unaryWord_length, tokenizeBodyW_encodeBody]
  rw [hsp, evalTokStep_shift, evalTokStep_formulaTokens hB hp2 hpLt valsFlat f [] []]
  rw [evalTokStep_idle v B (wordOfNatLen B pVal) valsFlat _ true [] _ (by simp)]
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.isEmpty_nil,
    pairWord_ne_nil, Bool.not_false, Bool.and_true]
  congr 1
  simp [padWord, wordOfNatLen_length]

/-- Soundness of `evalFormulaModW`'s validity bit: if `valid = true`, then `wForm` decodes to some
valid `Formula v` (`SATCertificate.decodeFormula wForm ≠ none`). -/
theorem evalFormulaModW_valid_sound {wForm pBits valsFlat : Word}
    (hvalid : (fstWord (evalFormulaModW wForm pBits valsFlat)).headD false = true) :
    ∃ (v : Nat) (f : Formula v), wForm = SATCertificate.encodeFormula f := by
  simp only [evalFormulaModW, fstWord_pairWord, List.headD_cons, Bool.and_eq_true, Bool.not_eq_true'] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨hhok, htokOk⟩, hremBody⟩, hevOk⟩, hremToks⟩, hstkNe⟩, hstkSnd⟩
  have hwEq := parseUnaryW_sound hhok; set vU := fstWord (sndWord (parseUnaryW wForm))
  set body := sndWord (sndWord (parseUnaryW wForm))
  -- Track tokenized representation of consumed body bits
  let tokEnc : Word → Word := fun tok =>
    match tok with
    | [false, false] => [false, false]
    | [false, true] => [false, true]
    | [true, false] => [true, false]
    | true :: true :: idxU => [true, true, true] ++ SATCertificate.unary idxU.length
    | _ => []
  have htokInv : ∀ k, ∃ (ok : Bool) (rem : Word) (ts : List Word),
      (List.range k).foldl tokStep (pairWord [true] (pairWord body [])) =
        pairWord [ok] (pairWord rem (ts.foldl (fun acc t => pairWord t acc) [])) ∧
      (ok = true → body = (ts.flatMap tokEnc) ++ rem ∧
        ∀ t ∈ ts, t = [false, false] ∨ t = [false, true] ∨ t = [true, false] ∨
          ∃ idxU, t = true :: true :: idxU) := by
    intro k
    induction k with
    | zero => exact ⟨true, body, [], rfl, fun _ => ⟨rfl, fun _ h => by cases h⟩⟩
    | succ k ih =>
        rcases ih with ⟨ok, rem, ts, hrep, hinv⟩
        rw [List.range_succ, List.foldl_append, hrep, List.foldl_cons, List.foldl_nil]
        simp only [tokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        by_cases hidle : (!ok || rem.isEmpty) = true
        · simp only [hidle, ↓reduceIte]
          exact ⟨ok, rem, ts, rfl, hinv⟩
        · simp only [hidle, Bool.false_eq_true, ↓reduceIte]
          have hokT : ok = true := by cases ok <;> simp at hidle ⊢
          rcases hinv hokT with ⟨hbodyEq, htsOk⟩
          cases rem with
          | nil => simp at hidle
          | cons b0 r0 =>
              cases r0 with
              | nil =>
                  cases b0 <;> exact ⟨false, [], ts, rfl, fun h => by cases h⟩
              | cons b1 r1 =>
                  cases b0 with
                  | false =>
                      cases b1 with
                      | false =>
                          refine ⟨true, r1, ts ++ [[false, false]], by simp [List.foldl_append],
                            fun _ => ⟨?_, ?_⟩⟩
                          · simp [hbodyEq, tokEnc, List.flatMap_append]
                          · intro t ht
                            rcases List.mem_append.mp ht with ht1 | ht2
                            · exact htsOk t ht1
                            · simp at ht2; left; exact ht2
                      | true =>
                          refine ⟨true, r1, ts ++ [[false, true]], by simp [List.foldl_append],
                            fun _ => ⟨?_, ?_⟩⟩
                          · simp [hbodyEq, tokEnc, List.flatMap_append]
                          · intro t ht
                            rcases List.mem_append.mp ht with ht1 | ht2
                            · exact htsOk t ht1
                            · simp at ht2; right; left; exact ht2
                  | true =>
                      cases b1 with
                      | false =>
                          refine ⟨true, r1, ts ++ [[true, false]], by simp [List.foldl_append],
                            fun _ => ⟨?_, ?_⟩⟩
                          · simp [hbodyEq, tokEnc, List.flatMap_append]
                          · intro t ht
                            rcases List.mem_append.mp ht with ht1 | ht2
                            · exact htsOk t ht1
                            · simp at ht2; right; right; left; exact ht2
                      | true =>
                          cases r1 with
                          | nil => exact ⟨false, [], ts, rfl, fun h => by cases h⟩
                          | cons b2 r2 =>
                              cases b2 with
                              | false => exact ⟨false, [], ts, rfl, fun h => by cases h⟩
                              | true =>
                                  by_cases hpok : (fstWord (parseUnaryW r2)).headD false = true
                                  · simp only [hpok, ↓reduceIte]
                                    set idxU := fstWord (sndWord (parseUnaryW r2))
                                    set r' := sndWord (sndWord (parseUnaryW r2))
                                    have hr2Eq := parseUnaryW_sound hpok
                                    refine ⟨true, r', ts ++ [true :: true :: idxU],
                                      by simp [List.foldl_append], fun _ => ⟨?_, ?_⟩⟩
                                    · simp only [List.flatMap_append, List.flatMap_singleton,
                                        tokEnc, List.append_assoc]
                                      rw [hbodyEq]
                                      congr 1
                                      simpa [idxU, r'] using congrArg (fun u => true :: true :: true :: u) hr2Eq
                                    · intro t ht
                                      rcases List.mem_append.mp ht with ht1 | ht2
                                      · exact htsOk t ht1
                                      · simp at ht2; right; right; right; exact ⟨idxU, ht2⟩
                                  · simp only [hpok, Bool.false_eq_true, ↓reduceIte]
                                    exact ⟨false, [], ts, rfl, fun h => by cases h⟩
  rcases htokInv body.length with ⟨okT, remT, ts, htokRep, htokSpec⟩
  change (fstWord (tokenizeBodyW body)).headD false = true at htokOk
  change (fstWord (sndWord (tokenizeBodyW body))).isEmpty = true at hremBody
  unfold tokenizeBodyW at htokOk hremBody hevOk hremToks hstkNe hstkSnd
  simp only [htokRep, fstWord_pairWord, sndWord_pairWord, List.headD_cons] at htokOk hremBody
  subst htokOk
  have hremNil : remT = [] := List.isEmpty_iff.mp hremBody
  rcases htokSpec rfl with ⟨hbodyEq, _⟩
  rw [hremNil, List.append_nil] at hbodyEq
  -- Track a parallel Formula stack alongside `vStkList : List Word`
  have hevInv : ∀ k, ∀ (remList : List Word) (fStk : List (Formula vU.length)) (vStkList : List Word),
      vStkList.length = fStk.length →
      (fstWord ((List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat)
        (pairWord [true] (pairWord (remList.foldr pairWord []) (vStkList.foldr pairWord []))))).headD false = true →
      (fstWord (sndWord ((List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat)
        (pairWord [true] (pairWord (remList.foldr pairWord []) (vStkList.foldr pairWord [])))))).isEmpty = true →
      (sndWord (sndWord ((List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat)
        (pairWord [true] (pairWord (remList.foldr pairWord []) (vStkList.foldr pairWord [])))))).isEmpty = false →
      (sndWord (sndWord (sndWord ((List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat)
        (pairWord [true] (pairWord (remList.foldr pairWord []) (vStkList.foldr pairWord []))))))).isEmpty = true →
      ∃ f : Formula vU.length,
        remList.reverse.flatMap tokEnc ++ fStk.flatMap SATCertificate.encodeBody =
          SATCertificate.encodeBody f := by
    intro k
    induction k with
    | zero =>
        intro remList fStk vStkList hLen _ hRemE hStkN hStkS
        simp only [List.range_zero, List.foldl_nil, fstWord_pairWord, sndWord_pairWord] at hRemE hStkN hStkS
        have hremNil' : remList = [] := by
          cases remList with
          | nil => rfl
          | cons t ts' => simp [pairWord_ne_nil] at hRemE
        subst hremNil'
        cases fStk with
        | nil =>
            cases vStkList with
            | nil => simp at hStkN
            | cons _ _ => simp at hLen
        | cons f fs =>
            cases vStkList with
            | nil => simp at hLen
            | cons x xs =>
                simp only [List.foldr_cons, sndWord_pairWord] at hStkS
                have hxsNil : xs = [] := by
                  cases xs with
                  | nil => rfl
                  | cons _ _ => simp [pairWord_ne_nil] at hStkS
                subst hxsNil
                have hfsNil : fs = [] := List.eq_nil_of_length_eq_zero (by simpa using hLen.symm)
                subst hfsNil
                exact ⟨f, by simp⟩
    | succ k ih =>
        intro remList fStk vStkList hLen hEvOk hRemE hStkN hStkS
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map] at hEvOk hRemE hStkN hStkS
        have hdrop : ∀ st, (List.range k).foldl
            (fun a b => evalTokStep vU.length pBits.length pBits valsFlat a (b + 1)) st =
            (List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat) st := fun _ => rfl
        rw [hdrop] at hEvOk hRemE hStkN hStkS
        cases remList with
        | nil =>
            simp only [List.foldr_nil, evalTokStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              Bool.not_true, List.isEmpty_nil, Bool.false_or, ↓reduceIte] at hEvOk hRemE hStkN hStkS
            exact ih [] fStk vStkList hLen hEvOk hRemE hStkN hStkS
        | cons tok restT =>
            simp only [List.foldr_cons, evalTokStep, fstWord_pairWord, sndWord_pairWord,
              List.headD_cons, Bool.not_true, pairWord_ne_nil, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte] at hEvOk hRemE hStkN hStkS
            have hfail : ∀ {r s},
                (fstWord ((List.range k).foldl (evalTokStep vU.length pBits.length pBits valsFlat)
                  (pairWord [false] (pairWord r s)))).headD false = true → False := by
              intro r s h
              rw [evalTokStep_idle _ _ _ _ k false r s rfl, fstWord_pairWord] at h; cases h
            match tok with
            | [false, false] =>
                have hres := ih restT (.falsum :: fStk) (List.replicate pBits.length false :: vStkList)
                  (by simp [hLen]) hEvOk hRemE hStkN hStkS
                rcases hres with ⟨f, hfEq⟩
                refine ⟨f, ?_⟩
                simpa [tokEnc, SATCertificate.encodeBody, List.reverse_cons, List.flatMap_append] using hfEq
            | [false, true] =>
                cases vStkList with
                | nil =>
                    simp only [List.foldr_nil, List.isEmpty_nil, ↓reduceIte] at hEvOk
                    exact False.elim (hfail hEvOk)
                | cons a xs =>
                    cases fStk with
                    | nil => simp at hLen
                    | cons g gs =>
                        simp only [List.foldr_cons, pairWord_ne_nil, Bool.false_eq_true, ↓reduceIte,
                          fstWord_pairWord, sndWord_pairWord] at hEvOk hRemE hStkN hStkS
                        have hres := ih restT (.neg g :: gs)
                          (modSubBits pBits.length (padWord pBits.length [true]) a pBits :: xs)
                          (by simpa using hLen) hEvOk hRemE hStkN hStkS
                        rcases hres with ⟨f, hfEq⟩
                        refine ⟨f, ?_⟩
                        simpa [tokEnc, SATCertificate.encodeBody, List.reverse_cons, List.flatMap_append,
                          List.append_assoc] using hfEq
            | [true, false] =>
                cases vStkList with
                | nil =>
                    simp only [List.foldr_nil, List.isEmpty_nil, Bool.true_or, ↓reduceIte] at hEvOk
                    exact False.elim (hfail hEvOk)
                | cons a xs =>
                    cases xs with
                    | nil =>
                        simp only [List.foldr_cons, List.foldr_nil, pairWord_ne_nil, sndWord_pairWord,
                          List.isEmpty_nil, Bool.false_or, ↓reduceIte] at hEvOk
                        exact False.elim (hfail hEvOk)
                    | cons b ys =>
                        cases fStk with
                        | nil => simp at hLen
                        | cons g₁ gs1 =>
                            cases gs1 with
                            | nil => simp at hLen
                            | cons g₂ gs2 =>
                                simp only [List.foldr_cons, pairWord_ne_nil, sndWord_pairWord, fstWord_pairWord,
                                  Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hEvOk hRemE hStkN hStkS
                                have hres := ih restT (.conj g₁ g₂ :: gs2)
                                  (modMulBits pBits.length a b pBits :: ys)
                                  (by simp at hLen ⊢; omega) hEvOk hRemE hStkN hStkS
                                rcases hres with ⟨f, hfEq⟩
                                refine ⟨f, ?_⟩
                                simpa [tokEnc, SATCertificate.encodeBody, List.reverse_cons,
                                  List.flatMap_append, List.append_assoc] using hfEq
            | true :: true :: idxU =>
                by_cases hlt : idxU.length < vU.length
                · simp only [hlt, ↓reduceIte] at hEvOk hRemE hStkN hStkS
                  have hres := ih restT (.var ⟨idxU.length, hlt⟩ :: fStk)
                    (modBits pBits.length (padWord pBits.length
                      (sliceChunk valsFlat pBits.length idxU.length)) pBits :: vStkList)
                    (by simp [hLen]) hEvOk hRemE hStkN hStkS
                  rcases hres with ⟨f, hfEq⟩
                  refine ⟨f, ?_⟩
                  simpa [tokEnc, SATCertificate.encodeBody, List.reverse_cons, List.flatMap_append,
                    List.append_assoc] using hfEq
                · simp only [hlt, ↓reduceIte] at hEvOk; exact False.elim (hfail hEvOk)
            | [] => exact False.elim (hfail hEvOk)
            | [_] => exact False.elim (hfail (by simpa using hEvOk))
            | false :: _ :: _ :: _ => exact False.elim (hfail (by simpa using hEvOk))
            | true :: false :: _ :: _ => exact False.elim (hfail (by simpa using hEvOk))
  have hrevFold : ts.foldl (fun acc t => pairWord t acc) [] = ts.reverse.foldr pairWord [] := by
    have hgen : ∀ (l : List Word) (acc : Word),
        l.foldl (fun a t => pairWord t a) acc = l.reverse.foldr pairWord acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons a as ih =>
          intro acc; rw [List.foldl_cons, ih, List.reverse_cons, List.foldr_append]; rfl
    exact hgen ts []
  rw [htokRep, sndWord_pairWord, sndWord_pairWord, hrevFold] at hevOk hremToks hstkNe hstkSnd
  rcases hevInv body.length ts.reverse [] [] rfl hevOk hremToks hstkNe hstkSnd with ⟨f, hfEq⟩
  simp only [List.reverse_reverse, List.flatMap_nil, List.append_nil] at hfEq
  refine ⟨vU.length, f, ?_⟩
  rw [hwEq]
  change SATCertificate.unary vU.length ++ body = SATCertificate.unary vU.length ++ SATCertificate.encodeBody f
  rw [hbodyEq, hfEq]

/-- Certified `CorePolyTimeFn` computability of `evalFormulaModW`. -/
theorem core_evalFormulaModW {fw fp fvals : Word → Word}
    (hw : CorePolyTimeFn fw) (hp : CorePolyTimeFn fp) (hvals : CorePolyTimeFn fvals) :
    CorePolyTimeFn (fun x => evalFormulaModW (fw x) (fp x) (fvals x)) := by
  have hpu := core_parseUnaryW hw; have hhok := core_headDefFalse (core_fst_of hpu)
  have hvU := core_fst_of (core_snd_of hpu); have hbody := core_snd_of (core_snd_of hpu)
  have htr := core_tokenizeBodyW hbody; have htokOk := core_headDefFalse (core_fst_of htr)
  have hremBody := core_fst_of (core_snd_of htr); have htoks := core_snd_of (core_snd_of htr)
  rcases core_length_bound hbody with ⟨cD, kD, hD⟩
  rcases core_length_bound hp with ⟨cP, kP, hP⟩
  rcases core_length_bound htoks with ⟨cT, kT, hT⟩
  have hevStep : CorePolyTimeFn (fun q =>
      evalTokStep (fstWord (sndWord (parseUnaryW (fw (fstWord q))))).length
        (fp (fstWord q)).length (fp (fstWord q)) (fvals (fstWord q))
        (fstWord (sndWord q)) (sndWord (sndWord q)).length) := by
    have hx := core_fst; have hst := core_fst_of core_snd
    have hvUq := core_comp hvU hx; have hpq := core_comp hp hx
    have hvalsq := core_comp hvals hx; have hok := core_headDefFalse (core_fst_of hst)
    have hr1 := core_snd_of hst; have hrem := core_fst_of hr1
    have hstk := core_snd_of hr1; have hidle := core_orBool (core_notBool hok) (core_isEmpty hrem)
    have hfail := core_pair (core_const [false]) (core_pair (core_const []) (core_const []))
    have htok := core_fst_of hrem; have hrest := core_snd_of hrem
    have h0 := core_eqBool htok (core_const [false, false]); have h1 := core_eqBool htok (core_const [false, true])
    have h2 := core_eqBool htok (core_const [true, false])
    have hVarPref := core_andBool (core_notBool (core_isEmpty htok))
      (core_andBool (core_notBool (core_isEmpty (core_tailW_of htok)))
        (core_andBool (core_headDefFalse htok) (core_headDefFalse (core_tailW_of htok))))
    have hidxU := core_tailW_of (core_tailW_of htok)
    have hltV := core_notBool (core_isEmpty (core_dropLen hvUq hidxU))
    have hbr0 := core_pair (core_const [true])
      (core_pair hrest (core_pair (core_replicateFalse hpq) hstk))
    have hbr1 := core_iteBool (core_isEmpty hstk) hfail
      (core_pair (core_const [true])
        (core_pair hrest (core_pair
          (core_modSubBits hpq (core_padWord hpq (core_const [true])) (core_fst_of hstk) hpq)
          (core_snd_of hstk))))
    have hbr2 := core_iteBool (core_orBool (core_isEmpty hstk) (core_isEmpty (core_snd_of hstk))) hfail
      (core_pair (core_const [true])
        (core_pair hrest (core_pair
          (core_modMulBits hpq (core_fst_of hstk) (core_fst_of (core_snd_of hstk)) hpq)
          (core_snd_of (core_snd_of hstk)))))
    have hbrVar := core_iteBool hltV
      (core_pair (core_const [true])
        (core_pair hrest (core_pair
          (core_modBits hpq (core_padWord hpq (core_sliceChunk hvalsq hpq hidxU)) hpq) hstk)))
      hfail
    have hbodyStep := core_iteBool h0 hbr0
      (core_iteBool h1 hbr1 (core_iteBool h2 hbr2 (core_iteBool hVarPref hbrVar hfail)))
    exact (core_iteBool hidle hst hbodyStep).of_eq fun q => by
      simp only [evalTokStep]
      cases hI : (!(fstWord (fstWord (sndWord q))).headD false ||
          (fstWord (sndWord (fstWord (sndWord q)))).isEmpty) with
      | true => rfl
      | false =>
          cases htk : fstWord (fstWord (sndWord (fstWord (sndWord q)))) with
          | nil => rfl
          | cons b0 r0 =>
              cases r0 with
              | nil => cases b0 <;> rfl
              | cons b1 r1 =>
                  cases b0 with
                  | false =>
                      cases b1 with
                      | false =>
                          cases r1 with
                          | nil => rfl
                          | cons _ _ => rfl
                      | true =>
                          cases r1 with
                          | nil =>
                              cases (sndWord (sndWord (fstWord (sndWord q)))).isEmpty <;> rfl
                          | cons _ _ => rfl
                  | true =>
                      cases b1 with
                      | false =>
                          cases r1 with
                          | nil =>
                              cases ((sndWord (sndWord (fstWord (sndWord q)))).isEmpty ||
                                (sndWord (sndWord (sndWord (fstWord (sndWord q))))).isEmpty) <;> rfl
                          | cons _ _ => rfl
                      | true =>
                          have hltEq : (!(List.drop r1.length
                              (fstWord (sndWord (parseUnaryW (fw (fstWord q)))))).isEmpty) =
                              decide (r1.length < (fstWord (sndWord (parseUnaryW (fw (fstWord q))))).length) := by
                            cases h : List.drop r1.length (fstWord (sndWord (parseUnaryW (fw (fstWord q))))) with
                            | nil =>
                                have hle := List.drop_eq_nil_iff.mp h; simp [Nat.not_lt_of_ge hle]
                            | cons _ _ =>
                                have hpos : 0 < (List.drop r1.length
                                    (fstWord (sndWord (parseUnaryW (fw (fstWord q)))))).length := by
                                  rw [h]; simp
                                simp only [List.length_drop] at hpos
                                have hlt : r1.length <
                                    (fstWord (sndWord (parseUnaryW (fw (fstWord q))))).length := by omega
                                simp [hlt]
                          simp only [List.isEmpty_cons, Bool.not_false, List.tail_cons,
                            List.headD_cons, Bool.and_self, beq_iff_eq, hltEq]
                          by_cases hlt : r1.length < (fstWord (sndWord (parseUnaryW (fw (fstWord q))))).length
                          · simp [hlt]
                          · simp [hlt]
  -- Bound intermediate state length in `evalTokStep`
  have hstepLen : ∀ (v B : Nat) (pBits valsFlat st : Word) (j : Nat),
      let r1 := sndWord st; let rem := fstWord r1
      let stk := sndWord r1; let st' := evalTokStep v B pBits valsFlat st j
      (fstWord st').length ≤ max 1 (fstWord st).length ∧
      (fstWord (sndWord st')).length ≤ rem.length ∧
      (sndWord (sndWord st')).length ≤ stk.length + 2 * B + 4 := by
    intro v B pBits valsFlat st j; dsimp only; simp only [evalTokStep]
    by_cases hI : (!(fstWord st).headD false || (fstWord (sndWord st)).isEmpty) = true
    · simp only [hI, ↓reduceIte]; exact ⟨le_max_right _ _, le_rfl, by omega⟩
    · simp only [hI, Bool.false_eq_true, ↓reduceIte]
      have hrestLe : (sndWord (fstWord (sndWord st))).length ≤ (fstWord (sndWord st)).length :=
        sndWord_length_le _
      have hstkSndLe : (sndWord (sndWord (sndWord st))).length ≤ (sndWord (sndWord st)).length :=
        sndWord_length_le _
      have hstkSnd2Le : (sndWord (sndWord (sndWord (sndWord st)))).length ≤
          (sndWord (sndWord st)).length :=
        Nat.le_trans (sndWord_length_le _) hstkSndLe
      split
      · simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, List.length_replicate,
          List.length_singleton]
        exact ⟨le_max_left _ _, hrestLe, by omega⟩
      · by_cases hE : (sndWord (sndWord st)).isEmpty = true
        · simp only [hE, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.length_nil,
            List.length_singleton]
          exact ⟨le_max_left _ _, Nat.zero_le _, by omega⟩
        · simp only [hE, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_singleton]
          have hresLen : (modSubBits B (padWord B [true]) (fstWord (sndWord (sndWord st))) pBits).length ≤ B := by
            simp [modSubBits, modAddBits, List.length_take]
          exact ⟨le_max_left _ _, hrestLe, by omega⟩
      · by_cases hE : ((sndWord (sndWord st)).isEmpty || (sndWord (sndWord (sndWord st))).isEmpty) = true
        · simp only [hE, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.length_nil,
            List.length_singleton]
          exact ⟨le_max_left _ _, Nat.zero_le _, by omega⟩
        · simp only [hE, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_singleton]
          have hresLen : (modMulBits B (fstWord (sndWord (sndWord st)))
              (fstWord (sndWord (sndWord (sndWord st)))) pBits).length ≤ B := by
            simp [modMulBits, List.length_take]
          exact ⟨le_max_left _ _, hrestLe, by omega⟩
      · rename_i idxU _
        by_cases hlt : idxU.length < v
        · simp only [hlt, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, pairWord_length,
            List.length_singleton]
          have hresLen : (modBits B (padWord B (sliceChunk valsFlat B idxU.length)) pBits).length ≤ B := by
            simp [modBits, divModBits, sndWord_pairWord, List.length_take]
          exact ⟨le_max_left _ _, hrestLe, by omega⟩
        · simp only [hlt, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.length_nil,
            List.length_singleton]
          exact ⟨le_max_left _ _, Nat.zero_le _, by omega⟩
      · simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, List.length_singleton]
        exact ⟨le_max_left _ _, Nat.zero_le _, by omega⟩
  have hbd : ∀ (v B : Nat) (pBits valsFlat toks : Word) (j : Nat),
      let st := (List.range j).foldl (evalTokStep v B pBits valsFlat) (pairWord [true] (pairWord toks []))
      (∃ a b c, st = pairWord a (pairWord b c)) ∧
      (fstWord st).length ≤ 1 ∧
      (fstWord (sndWord st)).length ≤ toks.length ∧
      (sndWord (sndWord st)).length ≤ j * (2 * B + 4) := by
    intro v B pBits valsFlat toks j
    induction j with
    | zero => exact ⟨⟨[true], toks, [], rfl⟩, by simp [fstWord_pairWord],
        by simp [fstWord_pairWord, sndWord_pairWord], by simp [sndWord_pairWord]⟩
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih with ⟨⟨a, b, c, hEq⟩, h1, h2, h3⟩
        have hs := hstepLen v B pBits valsFlat
          ((List.range j).foldl (evalTokStep v B pBits valsFlat) (pairWord [true] (pairWord toks []))) j
        have hpair : ∃ a' b' c', evalTokStep v B pBits valsFlat (pairWord a (pairWord b c)) j =
            pairWord a' (pairWord b' c') := by
          simp only [evalTokStep, fstWord_pairWord, sndWord_pairWord]
          by_cases hI : (!a.headD false || b.isEmpty) = true
          · simp only [hI, ↓reduceIte]; exact ⟨a, b, c, rfl⟩
          · simp only [hI, Bool.false_eq_true, ↓reduceIte]
            split
            · exact ⟨[true], sndWord b, _, rfl⟩
            · by_cases hE : c.isEmpty = true
              · simp only [hE, ↓reduceIte]; exact ⟨[false], [], [], rfl⟩
              · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact ⟨[true], sndWord b, _, rfl⟩
            · by_cases hE : (c.isEmpty || (sndWord c).isEmpty) = true
              · simp only [hE, ↓reduceIte]; exact ⟨[false], [], [], rfl⟩
              · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact ⟨[true], sndWord b, _, rfl⟩
            · rename_i idxU _
              by_cases hlt : idxU.length < v
              · simp only [hlt, ↓reduceIte]; exact ⟨[true], sndWord b, _, rfl⟩
              · simp only [hlt, ↓reduceIte]; exact ⟨[false], [], [], rfl⟩
            · exact ⟨[false], [], [], rfl⟩
        refine ⟨hEq ▸ hpair, by have := hs.1; omega, Nat.le_trans hs.2.1 h2, ?_⟩
        have := hs.2.2
        have hmul : (j + 1) * (2 * B + 4) = j * (2 * B + 4) + (2 * B + 4) := by ring
        omega
  let K := max (kD + kP) kT
  have hev := core_rangeFold (nFn := fun x => sndWord (sndWord (parseUnaryW (fw x))))
    (initFn := fun x => pairWord [true]
      (pairWord (sndWord (sndWord (tokenizeBodyW (sndWord (sndWord (parseUnaryW (fw x))))))) []))
    (step := fun x st j => evalTokStep (fstWord (sndWord (parseUnaryW (fw x)))).length
      (fp x).length (fp x) (fvals x) st j)
    hbody (core_pair (core_const [true]) (core_pair htoks (core_const []))) hevStep
    (2 * cT + 2 * cD * cP + 4 * cD + 10) K (fun x j hj => by
      rcases hbd (fstWord (sndWord (parseUnaryW (fw x)))).length (fp x).length (fp x) (fvals x)
          (sndWord (sndWord (tokenizeBodyW (sndWord (sndWord (parseUnaryW (fw x))))))) j with
        ⟨⟨a, b, c, hEq⟩, h1, h2, h3⟩
      rw [hEq, pairWord_length, pairWord_length]
      simp only [hEq, fstWord_pairWord, sndWord_pairWord] at h1 h2 h3
      have hpowDP : (x.length + 1) ^ (kD + kP) ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hpowT : (x.length + 1) ^ kT ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have hpowD : (x.length + 1) ^ kD ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (Nat.le_add_right kD kP) (le_max_left _ _))
      have h1K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hjP : j * (fp x).length ≤ cD * cP * (x.length + 1) ^ K := by
        calc j * (fp x).length
            ≤ (sndWord (sndWord (parseUnaryW (fw x)))).length * (fp x).length :=
              Nat.mul_le_mul_right _ hj
          _ ≤ (cD * (x.length + 1) ^ kD) * (cP * (x.length + 1) ^ kP) := Nat.mul_le_mul (hD x) (hP x)
          _ = cD * cP * (x.length + 1) ^ (kD + kP) := by rw [Nat.pow_add]; ring
          _ ≤ cD * cP * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hpowDP
      have hjD : j ≤ cD * (x.length + 1) ^ K :=
        Nat.le_trans hj (Nat.le_trans (hD x) (Nat.mul_le_mul_left cD hpowD))
      have hTK : (sndWord (sndWord (tokenizeBodyW (sndWord (sndWord (parseUnaryW (fw x))))))).length ≤
          cT * (x.length + 1) ^ K :=
        Nat.le_trans (hT x) (Nat.mul_le_mul_left cT hpowT)
      have hmul : j * (2 * (fp x).length + 4) = 2 * (j * (fp x).length) + 4 * j := by ring
      nlinarith)
  have hevOk := core_headDefFalse (core_fst_of hev); have hremToks := core_fst_of (core_snd_of hev)
  have hstk := core_snd_of (core_snd_of hev)
  have hvalid := core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
    hhok htokOk) (core_isEmpty hremBody)) hevOk) (core_isEmpty hremToks))
    (core_notBool (core_isEmpty hstk))) (core_isEmpty (core_snd_of hstk))
  exact (core_pair hvalid (core_padWord hp (core_fst_of hstk))).of_eq fun _ => rfl

/-! ## Section 2: Universal `PP` Partial-Sum Threshold Language -/

/-- Canonical packed query to the universal `PP` partial-sum threshold language:
`(pad, wForm, pBits, iU, prefFlat, zBits, threshBits)`. The leading `pad` field is ignored by
membership and lets callers align query lengths above any threshold `N₀`. -/
def lfknQuery (pad wForm pBits iU prefFlat zBits threshBits : Word) : Word :=
  pairWord pad (pairWord wForm (pairWord pBits
    (pairWord iU (pairWord prefFlat (pairWord zBits threshBits)))))

/-- Partial-sum natural value given unpacked `(wForm, pBits, i, prefFlat, zBits)`. -/
def lfknPartialSumRaw (wForm pBits : Word) (i : Nat) (prefFlat zBits : Word) : Nat :=
  let B := pBits.length; let v := (fstWord (sndWord (parseUnaryW wForm))).length; let s := v - (i + 1)
  ∑ b : Fin (2 ^ s),
    let valsFlat := padWord (i * B) prefFlat ++ padWord B zBits ++
      expandBoolBits B (wordOfFin s b)
    let ev := evalFormulaModW wForm pBits valsFlat
    if (fstWord ev).headD false then natOfWord (sndWord ev) else 0

/-- Exact natural-number sum of the `B`-bit modular formula evaluations over all Boolean suffixes
`b ∈ {0, 1}^{v - (i + 1)}` for a packed query `q`. -/
def lfknPartialSumNat (q : Word) : Nat :=
  let r1 := sndWord q; let wForm := fstWord r1; let r2 := sndWord r1; let pBits := fstWord r2
  let r3 := sndWord r2; let iU := fstWord r3; let r4 := sndWord r3; let prefFlat := fstWord r4
  let r5 := sndWord r4; let zBits := fstWord r5
  lfknPartialSumRaw wForm pBits iU.length prefFlat zBits

/-- Universal `PP` partial-sum threshold language deciding
`natOfWord threshBits ≤ lfknPartialSumNat q`. -/
def lfknPartialSumThresh : Lang := fun q =>
  let threshBits := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord q)))))
  decide (natOfWord threshBits ≤ lfknPartialSumNat q)

private theorem lfknPartialSumNat_query (pad wForm pBits iU prefFlat zBits thresh : Word) :
    lfknPartialSumNat (lfknQuery pad wForm pBits iU prefFlat zBits thresh) =
      lfknPartialSumRaw wForm pBits iU.length prefFlat zBits := by
  simp only [lfknPartialSumNat, lfknQuery, fstWord_pairWord, sndWord_pairWord]

/-- Simplifies `lfknPartialSumNat` on a packed `lfknQuery` once the variable count `v` is known. -/
private theorem lfknPartialSumNat_eq_of_fields (wForm pBits iU prefFlat zBits : Word)
    (v i : Nat) (hv : (fstWord (sndWord (parseUnaryW wForm))).length = v)
    (hiU : iU.length = i) (pad thresh : Word) :
    lfknPartialSumNat (lfknQuery pad wForm pBits iU prefFlat zBits thresh) =
      ∑ b : Fin (2 ^ (v - (i + 1))),
        let valsFlat := padWord (i * pBits.length) prefFlat ++ padWord pBits.length zBits ++
          expandBoolBits pBits.length (wordOfFin (v - (i + 1)) b)
        let ev := evalFormulaModW wForm pBits valsFlat
        if (fstWord ev).headD false then natOfWord (sndWord ev) else 0 := by
  subst hv; subst hiU; rw [lfknPartialSumNat_query]; rfl

/-- Exact connection between `lfknPartialSumNat` and `sumPoly`: on a valid encoded formula `f`
and prime `p < 2 ^ B`, reducing `lfknPartialSumNat` modulo `p` yields `((sumPoly f i hi pref).eval z).val`. -/
theorem lfknPartialSumNat_mod_eq_eval_sumPoly {v B pVal i : Nat} (hB : 1 ≤ B) (hp2 : 2 ≤ pVal)
    (hpLt : pVal < 2 ^ B) (f : Formula v) (hi : i < v) (pad prefFlat threshBits : Word)
    (z : ZMod pVal) :
    let q := lfknQuery pad (SATCertificate.encodeFormula f) (wordOfNatLen B pVal)
      (unaryWord i) prefFlat (wordOfNatLen B z.val) threshBits
    let pref : Fin i → ZMod pVal :=
      fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)
    lfknPartialSumNat q % pVal = ((sumPoly f i hi pref).eval z).val := by
  have : NeZero pVal := ⟨by omega⟩
  dsimp only; rw [eval_sumPoly]
  have hvEq : (fstWord (sndWord (parseUnaryW (SATCertificate.encodeFormula f)))).length = v := by
    simp [SATCertificate.encodeFormula, parseUnaryW_append, unaryWord_length]
  have hBlen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  rw [lfknPartialSumNat_eq_of_fields _ _ _ _ _ v i hvEq (unaryWord_length i) pad threshBits]; simp only [hBlen]
  have hpadIdem : ∀ w : Word, padWord B (padWord B w) = padWord B w := fun w => by
    simp [padWord]
  have hterm : ∀ b : Fin (2 ^ (v - (i + 1))),
      (if (fstWord (evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal)
          (padWord (i * B) prefFlat ++ padWord B (wordOfNatLen B z.val) ++
            expandBoolBits B (wordOfFin (v - (i + 1)) b)))).headD false = true then
        natOfWord (sndWord (evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal)
          (padWord (i * B) prefFlat ++ padWord B (wordOfNatLen B z.val) ++
            expandBoolBits B (wordOfFin (v - (i + 1)) b))))
      else 0) =
      (arithEval f (lfknAssign
        (fun j : Fin i => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)) z b)).val := by
    intro b
    set valsFlat := padWord (i * B) prefFlat ++ padWord B (wordOfNatLen B z.val) ++
      expandBoolBits B (wordOfFin (v - (i + 1)) b)
    have hev := evalFormulaModW_encodeFormula hB hp2 hpLt valsFlat f
    rw [hev, fstWord_pairWord, sndWord_pairWord, List.headD_cons]; simp only [↓reduceIte]
    have haEq : (fun j : Fin v => (natOfWord (padWord B (sliceChunk valsFlat B j.val)) : ZMod pVal)) =
        lfknAssign (fun j : Fin i => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)) z b := by
      funext j
      have hlenPref : (padWord (i * B) prefFlat).length = i * B := padWord_length (i * B) prefFlat
      have hlenZ : (padWord B (wordOfNatLen B z.val)).length = B := padWord_length B _
      have hlenMid : (padWord (i * B) prefFlat ++ padWord B (wordOfNatLen B z.val)).length = (i + 1) * B := by
        rw [List.length_append, hlenPref, hlenZ]; ring
      by_cases hlt : j.val < i
      · simp only [lfknAssign, hlt, ↓reduceDIte]
        have hsc : sliceChunk valsFlat B j.val = padWord B (sliceChunk prefFlat B j.val) := by
          have h1 : (j.val + 1) * B ≤ i * B := Nat.mul_le_mul_right B hlt
          have hjb : (j.val + 1) * B = j.val * B + B := by ring
          unfold sliceChunk; simp only [valsFlat, List.append_assoc]
          rw [List.drop_append_of_le_length (by rw [hlenPref]; omega),
            List.take_append_of_le_length (by rw [List.length_drop, hlenPref]; omega)]
          have hlenL : (List.take B (List.drop (j.val * B) (padWord (i * B) prefFlat))).length = B := by
            rw [List.length_take, List.length_drop, hlenPref]; omega
          have hlenR : (padWord B (List.take B (List.drop (j.val * B) prefFlat))).length = B :=
            padWord_length B _
          refine List.ext_getElem (by rw [hlenL, hlenR]) fun t ht _ => ?_
          have htB : t < B := by rw [hlenL] at ht; exact ht
          have hgetPad : ∀ (K : Nat) (w : Word) (m : Nat) (hm : m < (padWord K w).length),
              (let pw := padWord K w; pw[m]'hm) = w.getD m false := by
            intro K w m hm; dsimp only
            have hmK : m < K := by rwa [padWord_length] at hm
            simp only [padWord, List.getElem_take]
            by_cases hmw : m < w.length
            · rw [List.getElem_append_left hmw, List.getD_eq_getElem _ _ hmw]
            · rw [List.getElem_append_right (Nat.le_of_not_lt hmw), List.getElem_replicate,
                List.getD_eq_default _ _ (Nat.le_of_not_lt hmw)]
          rw [List.getElem_take, List.getElem_drop,
            hgetPad (i * B) prefFlat (j.val * B + t) (by rw [hlenPref]; omega),
            hgetPad B (List.take B (List.drop (j.val * B) prefFlat)) t (by rw [hlenR]; exact htB)]
          by_cases hmw : j.val * B + t < prefFlat.length
          · have hlt2 : t < (List.take B (List.drop (j.val * B) prefFlat)).length := by
              rw [List.length_take, List.length_drop]; omega
            rw [List.getD_eq_getElem _ _ hmw, List.getD_eq_getElem _ _ hlt2, List.getElem_take, List.getElem_drop]
          · have hge2 : (List.take B (List.drop (j.val * B) prefFlat)).length ≤ t := by
              rw [List.length_take, List.length_drop]; omega
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hmw), List.getD_eq_default _ _ hge2]
        rw [hsc, hpadIdem]
      · by_cases heq : j.val = i
        · simp only [lfknAssign]
          simp only [hlt, ↓reduceDIte]; simp only [heq, ↓reduceIte]
          have hsc : sliceChunk valsFlat B i = wordOfNatLen B z.val := by
            have hib : (i + 1) * B = i * B + B := by ring
            unfold sliceChunk; simp only [valsFlat]
            rw [List.drop_append_of_le_length (by rw [hlenMid]; omega),
              List.take_append_of_le_length (by rw [List.length_drop, hlenMid]; omega)]
            rw [List.drop_append_of_le_length (by rw [hlenPref]),
              List.drop_eq_nil_of_le (by rw [hlenPref]), List.nil_append]
            simp [padWord, wordOfNatLen_length]
          rw [hsc]
          have hpadZ : padWord B (wordOfNatLen B z.val) = wordOfNatLen B z.val := by
            simp [padWord, wordOfNatLen_length]
          rw [hpadZ, natOfWord_wordOfNatLen,
            Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt z) hpLt), ZMod.natCast_zmod_val]
        · simp only [lfknAssign, hlt, heq, ↓reduceDIte, ↓reduceIte]
          have hidx : j.val - (i + 1) < (wordOfFin (v - (i + 1)) b).length := by
            rw [wordOfFin_length]; omega
          have hsc : sliceChunk valsFlat B j.val =
              padWord B [(wordOfFin (v - (i + 1)) b).getD (j.val - (i + 1)) false] := by
            have hmul : j.val * B = (i + 1) * B + (j.val - (i + 1)) * B := by
              rw [← Nat.add_mul]; congr 1; omega
            have hscE := sliceChunk_expandBoolBits B (wordOfFin (v - (i + 1)) b) hidx
            unfold sliceChunk at hscE ⊢
            simp only [valsFlat]
            rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlenMid, hmul]; omega),
              List.nil_append, hlenMid, show j.val * B - (i + 1) * B = (j.val - (i + 1)) * B by omega]
            exact hscE
          rw [hsc, hpadIdem]
          cases (wordOfFin (v - (i + 1)) b).getD (j.val - (i + 1)) false with
          | false =>
              have h0 : natOfWord (padWord B [false]) = 0 := by
                rw [natOfWord_padWord_eq (by simp; omega)]; rfl
              simp [h0]
          | true =>
              have h1 : natOfWord (padWord B [true]) = 1 := by
                rw [natOfWord_padWord_eq (by simp; omega)]; rfl
              simp [h1]
    rw [haEq, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLt)]
  have hcast : ((∑ b : Fin (2 ^ (v - (i + 1))),
      (arithEval f (lfknAssign
        (fun j : Fin i => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)) z b)).val : Nat) :
      ZMod pVal) =
      ∑ b : Fin (2 ^ (v - (i + 1))),
        arithEval f (lfknAssign
          (fun j : Fin i => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)) z b) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun b _ => ZMod.natCast_zmod_val _
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← hcast, ZMod.val_natCast]

/-- Membership of `lfknPartialSumThresh` in `InPP` via exact coin-splitting and threshold shift. -/
theorem lfknPartialSumThresh_inPP : InPP lfknPartialSumThresh := by
  let rPoly : PolyExpr := PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) PolyExpr.var) (PolyExpr.const 2)
  let V : Lang := fun qc =>
    let q := fstWord qc; let c := sndWord qc; let r1 := sndWord q; let wForm := fstWord r1
    let r2 := sndWord r1; let pBits := fstWord r2; let B := pBits.length; let r3 := sndWord r2
    let iU := fstWord r3; let i := iU.length; let r4 := sndWord r3; let prefFlat := fstWord r4
    let r5 := sndWord r4; let zBits := fstWord r5
    let threshBits := sndWord r5; let vU := fstWord (sndWord (parseUnaryW wForm))
    let sU := List.drop (i + 1) vU; let s := sU.length; let M := 2 * q.length + 2; let gap := M - (s + B)
    let isZero := !ltBits (List.replicate threshBits.length false) threshBits
    let hiBits := List.drop (s + B) threshBits; let inRange := !ltBits (List.replicate hiBits.length false) hiBits
    if isZero then true
    else if !inRange then false
    else
      let coin := c.headD false; let tail := c.tail
      if !coin then
        let b := List.take s tail; let u := List.take B (List.drop s tail)
        let valsFlat := padWord (i * B) prefFlat ++ padWord B zBits ++ expandBoolBits B b
        let ev := evalFormulaModW wForm pBits valsFlat
        (fstWord ev).headD false && ltBits u (sndWord ev)
      else
        let shiftT := List.replicate gap false ++ padWord (s + B) threshBits
        let threshM1 := subBits shiftT (padWord M [true])
        leBits threshM1 tail
  have hV : InP V := by
    have hq := core_fst; have hc := core_snd; have hr1 := core_snd_of hq; have hwForm := core_fst_of hr1
    have hr2 := core_snd_of hr1; have hpBits := core_fst_of hr2
    have hr3 := core_snd_of hr2; have hiU := core_fst_of hr3
    have hr4 := core_snd_of hr3; have hpref := core_fst_of hr4
    have hr5 := core_snd_of hr4; have hzBits := core_fst_of hr5
    have hthresh := core_snd_of hr5; have hvU := core_fst_of (core_snd_of (core_parseUnaryW hwForm))
    have hsU := core_dropLen hvU (core_consBit_of hiU false)
    have hmU := core_append (core_append hq hq) (core_const [false, false]); have hsbU := core_append hsU hpBits
    have hgapU := core_dropLen hmU hsbU
    have hisZero := core_notBool (core_ltBits (core_padWord hthresh (core_const [])) hthresh)
    have hhiBits := core_dropLen hthresh hsbU
    have hinRange := core_notBool (core_ltBits (core_padWord hhiBits (core_const [])) hhiBits)
    have hcoin := core_headDefFalse hc; have htail := core_tailW_of hc
    have hb := core_takeLen htail hsU; have hu := core_takeLen (core_dropLen htail hsU) hpBits
    have hiB := core_repeatUnaryMul hiU hpBits
    have hvals := core_append (core_append (core_padWord hiB hpref) (core_padWord hpBits hzBits))
      (core_expandBoolBits hpBits hb)
    have hev := core_evalFormulaModW hwForm hpBits hvals
    have hbrFalse := core_andBool (core_headDefFalse (core_fst_of hev)) (core_ltBits hu (core_snd_of hev))
    have hshiftT := core_append (core_padWord hgapU (core_const [])) (core_padWord hsbU hthresh)
    have hthreshM1 := core_subBits hshiftT (core_padWord hmU (core_const [true]))
    have hbrTrue := core_leBits hthreshM1 htail; have hinner := core_iteBool (core_notBool hcoin) hbrFalse hbrTrue
    have hfull := core_iteBool hisZero (core_const [true])
      (core_iteBool (core_notBool hinRange) (core_const [false]) hinner)
    change CorePolyTimeFn (fun qc => [V qc])
    exact hfull.of_eq fun qc => by
      have hpad0 : ∀ k : Nat, padWord k [] = List.replicate k false := fun k => by
        simp [padWord]
      simp only [V, hpad0, repeatUnaryMul_length, List.length_cons, List.length_append,
        List.length_drop, List.length_nil]
      have hhm : (fstWord qc).length + (fstWord qc).length + 2 = 2 * (fstWord qc).length + 2 := by omega
      simp only [hhm]; split_ifs <;> rfl
  refine ⟨rPoly, V, hV, fun q => ?_⟩
  have hrEval : rPoly.eval q.length = 2 * q.length + 2 := by simp [rPoly, PolyExpr.eval]
  rw [hrEval]; set r1 := sndWord q; set wForm := fstWord r1; set r2 := sndWord r1
  set pBits := fstWord r2; set B := pBits.length; set r3 := sndWord r2; set iU := fstWord r3
  set i := iU.length; set r4 := sndWord r3; set prefFlat := fstWord r4; set r5 := sndWord r4
  set zBits := fstWord r5; set threshBits := sndWord r5
  set vU := fstWord (sndWord (parseUnaryW wForm)); set s := vU.length - (i + 1)
  set M := 2 * q.length + 2; set gap := M - (s + B)
  have hsLe : s ≤ q.length := by
    have h1 : vU.length ≤ wForm.length := parseUnaryW_cnt_le wForm
    have h2 : wForm.length ≤ r1.length := fstWord_length_le r1
    have h3 : r1.length ≤ q.length := sndWord_length_le q; omega
  have hBLe : B ≤ q.length := by
    have h1 : pBits.length ≤ r2.length := fstWord_length_le r2
    have h2 : r2.length ≤ r1.length := sndWord_length_le r1; have h3 : r1.length ≤ q.length := sndWord_length_le q
    omega
  have hgapGe : 2 ≤ gap := by omega
  have hMsplit : s + B + gap = M := by omega
  have hZeroIff : (!ltBits (List.replicate threshBits.length false) threshBits) =
      decide (natOfWord threshBits = 0) := by
    rw [ltBits_eq_decide (by simp), natOfWord_replicate_false]
    by_cases h0 : natOfWord threshBits = 0
    · simp [h0]
    · simp [h0, Nat.pos_of_ne_zero h0]
  have hInRangeIff : (!ltBits (List.replicate (threshBits.length - (s + B)) false)
      (List.drop (s + B) threshBits)) = decide (natOfWord threshBits < 2 ^ (s + B)) := by
    rw [ltBits_eq_decide (by simp [List.length_drop]), natOfWord_replicate_false]
    have hdecomp : threshBits = List.take (s + B) threshBits ++ List.drop (s + B) threshBits :=
      (List.take_append_drop (s + B) threshBits).symm
    have hnat : natOfWord threshBits = natOfWord (List.take (s + B) threshBits) +
        2 ^ (List.take (s + B) threshBits).length * natOfWord (List.drop (s + B) threshBits) := by
      conv_lhs => rw [hdecomp]
      exact natOfWord_append _ _
    have hltTk : natOfWord (List.take (s + B) threshBits) < 2 ^ (s + B) :=
      Nat.lt_of_lt_of_le (natOfWord_lt _)
        (Nat.pow_le_pow_right (by omega) (List.length_take_le (s + B) threshBits))
    by_cases hdrop0 : natOfWord (List.drop (s + B) threshBits) = 0
    · have hlt : natOfWord threshBits < 2 ^ (s + B) := by rw [hnat, hdrop0]; omega
      simp [hdrop0, hlt]
    · have hle : s + B ≤ threshBits.length := by
        by_contra hlt'
        have hd : List.drop (s + B) threshBits = [] := List.drop_eq_nil_of_le (by omega)
        rw [hd] at hdrop0; exact hdrop0 rfl
      have htkLen : (List.take (s + B) threshBits).length = s + B := List.length_take_of_le hle
      have hge : 2 ^ (s + B) ≤ natOfWord threshBits := by
        rw [hnat, htkLen]
        have hpos : 1 ≤ natOfWord (List.drop (s + B) threshBits) := by omega
        have := Nat.mul_le_mul_left (2 ^ (s + B)) hpos
        omega
      simp [show 0 < natOfWord (List.drop (s + B) threshBits) by omega, Nat.not_lt_of_ge hge]
  have hsumLt : lfknPartialSumNat q < 2 ^ (s + B) := by
    have h1 : lfknPartialSumNat q ≤ ∑ _b : Fin (2 ^ s), (2 ^ B - 1) := by
      unfold lfknPartialSumNat lfknPartialSumRaw
      refine Finset.sum_le_sum fun b _ => ?_
      dsimp only
      split_ifs with hok
      · have hlen : (sndWord (evalFormulaModW wForm pBits
            (padWord (i * B) prefFlat ++ padWord B zBits ++ expandBoolBits B (wordOfFin s b)))).length = B := by
          simp only [evalFormulaModW, sndWord_pairWord, padWord_length]; rfl
        have hlt := natOfWord_lt (sndWord (evalFormulaModW wForm pBits
          (padWord (i * B) prefFlat ++ padWord B zBits ++ expandBoolBits B (wordOfFin s b))))
        rw [hlen] at hlt
        exact Nat.le_sub_one_of_lt hlt
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have hpow : 2 ^ (s + B) = 2 ^ s * 2 ^ B := Nat.pow_add 2 s B
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega); have hposB : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    have hsub : 2 ^ s * (2 ^ B - 1) + 2 ^ s = 2 ^ s * 2 ^ B := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hposB]
    omega
  -- Split on T = 0, T ≥ 2^(s+B), or 1 ≤ T < 2^(s+B)
  by_cases hT0 : natOfWord threshBits = 0
  · have hacc : acceptCount (fun u c => V (pairWord u c)) q (M + 1) = 2 ^ (M + 1) := by
      unfold acceptCount
      have hall : ∀ c : Fin (2 ^ (M + 1)), V (pairWord q (wordOfFin (M + 1) c)) = true := by
        intro c; simp only [V, fstWord_pairWord, sndWord_pairWord, List.length_drop]; rw [hZeroIff]; simp [hT0]
      simp [hall]
    have hltM : 2 ^ M < 2 ^ (M + 1) := by
      have h2M : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
      have := Nat.two_pow_pos M; omega
    unfold lfknPartialSumThresh; rw [hacc]
    change decide (natOfWord threshBits ≤ lfknPartialSumNat q) = true ↔ 2 ^ M < 2 ^ (M + 1)
    rw [hT0]; simp [hltM]
  · by_cases hTlt : natOfWord threshBits < 2 ^ (s + B)
    · -- Main case: 1 ≤ T < 2^(s+B)
      have hM1 : M + 1 = 1 + M := by omega
      let eCoin : Fin (2 ^ 1) × Fin (2 ^ M) ≃ Fin (2 ^ (M + 1)) :=
        (concatFinEquiv 1 M).symm.trans (Equiv.cast (by rw [hM1]))
      have hcountSplit : acceptCount (fun u c => V (pairWord u c)) q (M + 1) =
          (Finset.univ.filter fun t : Fin (2 ^ M) =>
            V (pairWord q (false :: wordOfFin M t)) = true).card +
          (Finset.univ.filter fun t : Fin (2 ^ M) =>
            V (pairWord q (true :: wordOfFin M t)) = true).card := by
        unfold acceptCount
        have hsum : ∀ {k : Nat} (P : Fin (2 ^ k) → Bool),
            (Finset.univ.filter fun c => P c = true).card =
            ∑ c : Fin (2 ^ k), if P c then 1 else 0 := fun P => by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hsum, hsum, hsum]; rw [← Equiv.sum_comp eCoin, Fintype.sum_prod_type]
        have h01 : ∀ g : Fin (2 ^ 1) → Nat, ∑ a : Fin (2 ^ 1), g a = g 0 + g 1 := fun g =>
          Fin.sum_univ_two (f := g)
        rw [h01]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun t _ => ?_)
          (Finset.sum_congr rfl fun t _ => ?_)
        · have hw : wordOfFin (M + 1) (eCoin (0, t)) = false :: wordOfFin M t := by
            simp only [eCoin, Equiv.trans_apply, concatFinEquiv, Equiv.coe_fn_symm_mk]
            rw [wordOfFin_cast hM1.symm, wordOfFin_joinFin]; rfl
          rw [hw]
        · have hw : wordOfFin (M + 1) (eCoin (1, t)) = true :: wordOfFin M t := by
            simp only [eCoin, Equiv.trans_apply, concatFinEquiv, Equiv.coe_fn_symm_mk]
            rw [wordOfFin_cast hM1.symm, wordOfFin_joinFin]; rfl
          rw [hw]
      -- Count on coin = false: exact `2 ^ gap * lfknPartialSumNat q`
      have hFalseCount : (Finset.univ.filter fun t : Fin (2 ^ M) =>
          V (pairWord q (false :: wordOfFin M t)) = true).card =
          2 ^ gap * lfknPartialSumNat q := by
        have hMsplit' : s + (B + gap) = M := by omega
        let eTail : Fin (2 ^ s) × (Fin (2 ^ B) × Fin (2 ^ gap)) ≃ Fin (2 ^ M) :=
          (Equiv.prodCongr (Equiv.refl _) (concatFinEquiv B gap).symm).trans
            ((concatFinEquiv s (B + gap)).symm.trans (Equiv.cast (by rw [hMsplit'])))
        rw [Finset.card_filter, ← Equiv.sum_comp eTail, Fintype.sum_prod_type]
        have hinner : ∀ b : Fin (2 ^ s),
            (∑ x : Fin (2 ^ B) × Fin (2 ^ gap),
              if V (pairWord q (false :: wordOfFin M (eTail (b, x)))) = true then 1 else 0) =
            2 ^ gap * (let valsFlat := padWord (i * B) prefFlat ++ padWord B zBits ++
                expandBoolBits B (wordOfFin s b)
              let ev := evalFormulaModW wForm pBits valsFlat
              if (fstWord ev).headD false then natOfWord (sndWord ev) else 0) := by
          intro b; rw [Fintype.sum_prod_type]
          set valsFlat := padWord (i * B) prefFlat ++ padWord B zBits ++
            expandBoolBits B (wordOfFin s b)
          set ev := evalFormulaModW wForm pBits valsFlat
          have hevLen : (sndWord ev).length = B := by
            simp only [ev, evalFormulaModW, sndWord_pairWord, padWord_length]; rfl
          have hstep : ∀ (u : Fin (2 ^ B)) (g : Fin (2 ^ gap)),
              V (pairWord q (false :: wordOfFin M (eTail (b, (u, g))))) =
                ((fstWord ev).headD false && decide (u.val < natOfWord (sndWord ev))) := by
            intro u g
            have hw : wordOfFin M (eTail (b, (u, g))) =
                wordOfFin s b ++ (wordOfFin B u ++ wordOfFin gap g) := by
              simp only [eTail, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
                Prod.map_apply, concatFinEquiv, Equiv.coe_fn_symm_mk]
              rw [wordOfFin_cast hMsplit', wordOfFin_joinFin, wordOfFin_joinFin]
            have htkB : List.take s (wordOfFin M (eTail (b, (u, g)))) = wordOfFin s b := by
              rw [hw, List.take_append_of_le_length (by rw [wordOfFin_length]),
                List.take_of_length_le (by rw [wordOfFin_length])]
            have htkU : List.take B (List.drop s (wordOfFin M (eTail (b, (u, g))))) =
                wordOfFin B u := by
              rw [hw, List.drop_append_of_le_length (by rw [wordOfFin_length]),
                List.drop_eq_nil_of_le (by rw [wordOfFin_length]), List.nil_append,
                List.take_append_of_le_length (by rw [wordOfFin_length]),
                List.take_of_length_le (by rw [wordOfFin_length])]
            simp only [V, fstWord_pairWord, sndWord_pairWord, List.length_drop,
              List.headD_cons, List.tail_cons, Bool.not_false, ↓reduceIte]
            rw [hZeroIff, hInRangeIff]
            simp only [hT0, hTlt, decide_false, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsDef : (fstWord (sndWord (parseUnaryW (fstWord (sndWord q))))).length -
                ((fstWord (sndWord (sndWord (sndWord q)))).length + 1) = s := rfl
            have hBDef : (fstWord (sndWord (sndWord q))).length = B := rfl
            simp only [hsDef, hBDef, htkB, htkU]
            rw [ltBits_eq_decide (by rw [wordOfFin_length, hevLen]), natOfWord_wordOfFin]
          simp only [hstep]
          change (∑ u : Fin (2 ^ B), ∑ _g : Fin (2 ^ gap),
              if ((fstWord ev).headD false && decide (u.val < natOfWord (sndWord ev))) = true then 1 else 0) =
            2 ^ gap * (if (fstWord ev).headD false = true then natOfWord (sndWord ev) else 0)
          by_cases hok : (fstWord ev).headD false = true
          · simp only [hok, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
            have hconst : ∀ u : Fin (2 ^ B),
                (∑ _g : Fin (2 ^ gap), if u.val < natOfWord (sndWord ev) then 1 else 0) =
                  2 ^ gap * (if u.val < natOfWord (sndWord ev) then 1 else 0) := fun u => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            simp only [hconst, ← Finset.mul_sum]
            congr 1
            have hltVal : natOfWord (sndWord ev) < 2 ^ B := by
              rw [← hevLen]; exact natOfWord_lt _
            rw [← Finset.card_filter]
            have hbij : (Finset.univ.filter fun u : Fin (2 ^ B) => u.val < natOfWord (sndWord ev)).card =
                natOfWord (sndWord ev) := by
              have hfin : (Finset.univ.filter fun u : Fin (2 ^ B) => u.val < natOfWord (sndWord ev)) =
                  (Finset.range (natOfWord (sndWord ev))).attach.image
                    (fun k => ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) hltVal⟩) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                constructor
                · intro h; exact ⟨u.val, h, Fin.ext rfl⟩
                · rintro ⟨k, hk, hEq⟩; rw [← hEq]; exact hk
              rw [hfin, Finset.card_image_of_injective _ (fun a b h => by
                apply Subtype.ext; exact congrArg Fin.val h),
                Finset.card_attach, Finset.card_range]
            exact hbij
          · have hokF : (fstWord ev).headD false = false := Bool.eq_false_iff.mpr hok
            simp only [hokF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, Nat.mul_zero]
        simp only [hinner, ← Finset.mul_sum]; rfl
      -- Count on coin = true: exact `2 ^ M - 2 ^ gap * T + 1`
      have hTrueCount : (Finset.univ.filter fun t : Fin (2 ^ M) =>
          V (pairWord q (true :: wordOfFin M t)) = true).card =
          2 ^ M - (2 ^ gap * natOfWord threshBits - 1) := by
        set shiftT := List.replicate gap false ++ padWord (s + B) threshBits
        have hshiftLen : shiftT.length = M := by
          simp only [shiftT, List.length_append, List.length_replicate, padWord_length]; omega
        have hpadT : natOfWord (padWord (s + B) threshBits) = natOfWord threshBits := by
          rw [natOfWord_padWord, Nat.mod_eq_of_lt hTlt]
        have hshiftNat : natOfWord shiftT = 2 ^ gap * natOfWord threshBits := by
          rw [natOfWord_append, natOfWord_replicate_false, List.length_replicate, hpadT, Nat.zero_add]
        have hshiftPos : 1 ≤ natOfWord shiftT := by
          rw [hshiftNat]; have h1 : 1 ≤ 2 ^ gap := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ natOfWord threshBits := by omega
          exact Nat.mul_le_mul h1 h2
        have hshiftLt : natOfWord shiftT < 2 ^ M := by
          rw [hshiftNat, ← hMsplit, show s + B + gap = gap + (s + B) by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_left hTlt (Nat.two_pow_pos gap)
        set threshM1 := subBits shiftT (padWord M [true])
        have htm1Len : threshM1.length = M := by rw [subBits_length (by rw [hshiftLen, padWord_length]), hshiftLen]
        have h1Val : natOfWord (padWord M [true]) = 1 := by
          rw [natOfWord_padWord_eq (by simp; omega)]; rfl
        have htm1Nat : natOfWord threshM1 = 2 ^ gap * natOfWord threshBits - 1 := by
          rw [natOfWord_subBits (by rw [hshiftLen, padWord_length]) (by rw [h1Val]; omega), hshiftNat, h1Val]
        have hpred : ∀ t : Fin (2 ^ M),
            V (pairWord q (true :: wordOfFin M t)) =
              decide (2 ^ gap * natOfWord threshBits - 1 ≤ t.val) := by
          intro t
          simp only [V, fstWord_pairWord, sndWord_pairWord, List.length_drop,
            List.headD_cons, List.tail_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hZeroIff, hInRangeIff]
          simp only [hT0, hTlt, decide_false, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [leBits_eq_decide (by rw [htm1Len, wordOfFin_length]), htm1Nat, natOfWord_wordOfFin]
        simp only [hpred, decide_eq_true_eq]; set K := 2 ^ gap * natOfWord threshBits - 1
        have hKLt : K < 2 ^ M := by omega
        have hcompl : (Finset.univ.filter fun t : Fin (2 ^ M) => K ≤ t.val).card +
            (Finset.univ.filter fun t : Fin (2 ^ M) => t.val < K).card = 2 ^ M := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ t : Fin (2 ^ M), (if K ≤ t.val then 1 else 0) + (if t.val < K then 1 else 0) = 1 := by
            intro t; by_cases h : K ≤ t.val
            · simp [h, Nat.not_lt_of_ge h]
            · simp [h, Nat.lt_of_not_ge h]
          simp [h1]
        have hltCard : (Finset.univ.filter fun t : Fin (2 ^ M) => t.val < K).card = K := by
          have hfin : (Finset.univ.filter fun t : Fin (2 ^ M) => t.val < K) =
              (Finset.range K).attach.image (fun j => ⟨j.1, Nat.lt_trans (Finset.mem_range.mp j.2) hKLt⟩) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro h; exact ⟨t.val, h, Fin.ext rfl⟩
            · rintro ⟨j, hj, hEq⟩; rw [← hEq]; exact hj
          rw [hfin, Finset.card_image_of_injective _ (fun a b h => by
            apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
        omega
      rw [hcountSplit, hFalseCount, hTrueCount]
      have hgapPow : 4 ≤ 2 ^ gap := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgapGe
        simpa using this
      have hTpos : 1 ≤ natOfWord threshBits := by omega
      have hprodPos : 1 ≤ 2 ^ gap * natOfWord threshBits :=
        Nat.mul_le_mul (by omega : 1 ≤ 2 ^ gap) hTpos
      have hprodLt : 2 ^ gap * natOfWord threshBits < 2 ^ M := by
        rw [← hMsplit, show s + B + gap = gap + (s + B) by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left hTlt (Nat.two_pow_pos gap)
      unfold lfknPartialSumThresh
      change decide (natOfWord threshBits ≤ lfknPartialSumNat q) = true ↔ _
      simp only [decide_eq_true_eq]
      constructor
      · intro hle
        have hmul : 2 ^ gap * natOfWord threshBits ≤ 2 ^ gap * lfknPartialSumNat q :=
          Nat.mul_le_mul_left _ hle
        omega
      · intro hgt
        by_contra hlt
        have hle1 : lfknPartialSumNat q + 1 ≤ natOfWord threshBits := by omega
        have hmul := Nat.mul_le_mul_left (2 ^ gap) hle1
        rw [Nat.mul_add_one] at hmul
        omega
    · -- Case T ≥ 2^(s+B): verifier rejects all coins and T > lfknPartialSumNat q
      have hacc : acceptCount (fun u c => V (pairWord u c)) q (M + 1) = 0 := by
        unfold acceptCount
        have hnone : ∀ c : Fin (2 ^ (M + 1)), V (pairWord q (wordOfFin (M + 1) c)) = false := by
          intro c; simp only [V, fstWord_pairWord, sndWord_pairWord, List.length_drop]
          rw [hZeroIff, hInRangeIff]; simp [hT0, hTlt]
        simp [hnone]
      have hnotLe : ¬ (natOfWord threshBits ≤ lfknPartialSumNat q) := by omega
      unfold lfknPartialSumThresh; rw [hacc]
      change decide (natOfWord threshBits ≤ lfknPartialSumNat q) = true ↔ _
      simp [hnotLe]

/-! ## Section 3: Lagrange Interpolation over `ZMod p` -/

/-- Single inner step of bitwise Lagrange numerator/denominator accumulation over `ZMod p`. -/
def lagrangeInnerStep (B : Nat) (pBits zBits tBits st : Word) (_s : Nat) : Word :=
  let num := fstWord st; let r1 := sndWord st; let den := fstWord r1; let sBits := sndWord r1
  let sNext := addBits sBits (padWord B [true])
  if sBits == tBits then
    pairWord num (pairWord den sNext)
  else
    let num' := modMulBits B num (modSubBits B zBits sBits pBits) pBits
    let den' := modMulBits B den (modSubBits B tBits sBits pBits) pBits
    pairWord num' (pairWord den' sNext)

/-- Single outer step of bitwise Lagrange interpolation evaluating `lagrangePoly` at `zBits`. -/
def lagrangeOuterStep (B : Nat) (pBits : Word) (D : Nat) (ysFlat zBits st : Word) (t : Nat) : Word :=
  let acc := fstWord st; let tBits := sndWord st
  let tNext := addBits tBits (padWord B [true]); let oneB := modBits B (padWord B [true]) pBits
  let initIn := pairWord oneB (pairWord oneB (List.replicate B false))
  let resIn := (List.range (D + 1)).foldl (lagrangeInnerStep B pBits zBits tBits) initIn; let num := fstWord resIn
  let den := fstWord (sndWord resIn); let pMinus2 := subBits pBits (padWord B [false, true])
  let invDen := modPowBits B den pMinus2 pBits; let yt := padWord B (sliceChunk ysFlat B t)
  let term := modMulBits B yt (modMulBits B num invDen pBits) pBits
  pairWord (modAddBits B acc term pBits) tNext

/-- Bitwise `CorePolyTimeFn`-realizable Lagrange interpolation over `ZMod p` from `D + 1`
flattened `B`-bit values `ysFlat` at `0, 1, ..., D`, evaluated at `zBits`. -/
def lagrangeEvalW (B : Nat) (pBits : Word) (D : Nat) (ysFlat zBits : Word) : Word :=
  let init := pairWord (List.replicate B false) (List.replicate B false)
  fstWord ((List.range (D + 1)).foldl (lagrangeOuterStep B pBits D ysFlat zBits) init)

private theorem lagrangeInnerStep_spec {B pVal D : Nat} [Fact (Nat.Prime pVal)]
    (hB : 2 ≤ B) (hDp : D < pVal) (hpLt : pVal < 2 ^ B)
    (z : ZMod pVal) (t : Fin (D + 1)) :
    ∀ (k : Nat), k ≤ D + 1 →
      let pBits := wordOfNatLen B pVal; let zBits := wordOfNatLen B z.val
      let tBits := wordOfNatLen B t.val; let oneB := modBits B (padWord B [true]) pBits
      let initIn := pairWord oneB (pairWord oneB (List.replicate B false))
      let res := (List.range k).foldl (lagrangeInnerStep B pBits zBits tBits) initIn
      let numZ : ZMod pVal := ∏ s ∈ (Finset.range k).filter (· ≠ t.val), (z - (s : ZMod pVal))
      let denZ : ZMod pVal := ∏ s ∈ (Finset.range k).filter (· ≠ t.val), ((t.val : ZMod pVal) - (s : ZMod pVal))
      res = pairWord (wordOfNatLen B numZ.val) (pairWord (wordOfNatLen B denZ.val) (wordOfNatLen B k)) := by
  have hpPrime : Nat.Prime pVal := Fact.out; have hp2 : 2 ≤ pVal := hpPrime.two_le
  have hpLen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  have hpNat : natOfWord (wordOfNatLen B pVal) = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLt]
  have hpPos : 0 < natOfWord (wordOfNatLen B pVal) := by rw [hpNat]; omega
  have h1Val : natOfWord (padWord B [true]) = 1 := by
    rw [natOfWord_padWord_eq (by simp; omega)]; rfl
  have honeB : modBits B (padWord B [true]) (wordOfNatLen B pVal) = wordOfNatLen B (1 : ZMod pVal).val := by
    have hd := divModBits_spec (B := B) (a := padWord B [true]) (m := wordOfNatLen B pVal)
      (le_of_eq (padWord_length B _)) (le_of_eq hpLen) hpPos
    have hinv := wordOfNatLen_natOfWord (modBits B (padWord B [true]) (wordOfNatLen B pVal))
    rw [hd.2.1, hd.2.2.2, h1Val, hpNat, Nat.mod_eq_of_lt (by omega)] at hinv
    have h1z : (1 : ZMod pVal).val = 1 := by
      have := ZMod.val_natCast (n := pVal) 1
      simpa [Nat.mod_eq_of_lt (by omega : 1 < pVal)] using this
    rw [h1z]; exact hinv.symm
  have h0B : List.replicate B false = wordOfNatLen B 0 := by
    have h := wordOfNatLen_natOfWord (List.replicate B false)
    simpa [natOfWord_replicate_false] using h.symm
  intro k hk
  induction k with
  | zero =>
      dsimp only; simp [honeB, h0B]
  | succ k ih =>
      dsimp only; rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      simp only [lagrangeInnerStep, fstWord_pairWord, sndWord_pairWord]
      have hkLt : k + 1 < 2 ^ B := by omega
      have haddNext : addBits (wordOfNatLen B k) (padWord B [true]) = wordOfNatLen B (k + 1) := by
        have hlen := addBits_length (a := wordOfNatLen B k) (b := padWord B [true])
          (by rw [wordOfNatLen_length, padWord_length])
        have hnat := natOfWord_addBits (a := wordOfNatLen B k) (b := padWord B [true])
          (by rw [wordOfNatLen_length, padWord_length])
        rw [wordOfNatLen_length] at hlen hnat
        rw [natOfWord_wordOfNatLen, h1Val, Nat.mod_eq_of_lt (show k < 2 ^ B by omega),
          Nat.mod_eq_of_lt hkLt] at hnat
        have hinv := wordOfNatLen_natOfWord (addBits (wordOfNatLen B k) (padWord B [true]))
        rw [hlen, hnat] at hinv; exact hinv.symm
      rw [haddNext]
      have hktEq : (wordOfNatLen B k == wordOfNatLen B t.val) = decide (k = t.val) := by
        by_cases h : k = t.val
        · simp [h]
        · have hne : wordOfNatLen B k ≠ wordOfNatLen B t.val := fun heq => by
            have hn := congrArg natOfWord heq
            rw [natOfWord_wordOfNatLen, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (show k < 2 ^ B by omega),
              Nat.mod_eq_of_lt (show t.val < 2 ^ B by omega)] at hn
            exact h hn
          simp [h, beq_eq_false_iff_ne.mpr hne]
      rw [hktEq]
      by_cases hkt : k = t.val
      · simp only [hkt, decide_true, ↓reduceIte]
        have hfilt : (Finset.range (t.val + 1)).filter (· ≠ t.val) =
            (Finset.range t.val).filter (· ≠ t.val) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      · simp only [hkt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hfilt : (Finset.range (k + 1)).filter (· ≠ t.val) =
            insert k ((Finset.range k).filter (· ≠ t.val)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · intro ⟨h1, h2⟩; by_cases hs : s = k
            · exact Or.inl hs
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by omega, hkt⟩
            · exact ⟨by omega, h2⟩
        have hnotMem : k ∉ (Finset.range k).filter (· ≠ t.val) := by simp
        have hmulStep : ∀ (a b c : ZMod pVal),
            modMulBits B (wordOfNatLen B a.val)
              (modSubBits B (wordOfNatLen B b.val) (wordOfNatLen B c.val) (wordOfNatLen B pVal))
              (wordOfNatLen B pVal) =
            wordOfNatLen B (a * (b - c)).val := by
          intro a b c
          have hsub := modSubBits_spec (B := B) (a := wordOfNatLen B b.val)
            (b := wordOfNatLen B c.val) (m := wordOfNatLen B pVal)
            (le_of_eq (wordOfNatLen_length B _)) (le_of_eq (wordOfNatLen_length B _))
            (le_of_eq hpLen) hpPos
          have hbMod : natOfWord (wordOfNatLen B b.val) = b.val := by
            rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt b) hpLt)]
          have hcMod : natOfWord (wordOfNatLen B c.val) = c.val := by
            rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt c) hpLt)]
          have hsubVal : natOfWord (modSubBits B (wordOfNatLen B b.val) (wordOfNatLen B c.val)
              (wordOfNatLen B pVal)) = (b - c).val := by
            rw [hsub.2, hbMod, hcMod, hpNat, Nat.mod_eq_of_lt (ZMod.val_lt c)]
            have hcast : ((b.val + (pVal - c.val) : Nat) : ZMod pVal) = b - c := by
              rw [Nat.cast_add, Nat.cast_sub (le_of_lt (ZMod.val_lt c)), ZMod.natCast_self,
                zero_sub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
            rw [← hcast, ZMod.val_natCast]
          have hmul := modMulBits_spec (B := B) (a := wordOfNatLen B a.val)
            (b := modSubBits B (wordOfNatLen B b.val) (wordOfNatLen B c.val) (wordOfNatLen B pVal))
            (m := wordOfNatLen B pVal) (le_of_eq (wordOfNatLen_length B _))
            (le_of_eq hsub.1) (le_of_eq hpLen) hpPos
          have haMod : natOfWord (wordOfNatLen B a.val) = a.val := by
            rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt a) hpLt)]
          have hmulVal : natOfWord (modMulBits B (wordOfNatLen B a.val)
              (modSubBits B (wordOfNatLen B b.val) (wordOfNatLen B c.val) (wordOfNatLen B pVal))
              (wordOfNatLen B pVal)) = (a * (b - c)).val := by
            rw [hmul.2, haMod, hsubVal, hpNat]; exact (ZMod.val_mul a (b - c)).symm
          have hinv := wordOfNatLen_natOfWord (modMulBits B (wordOfNatLen B a.val)
            (modSubBits B (wordOfNatLen B b.val) (wordOfNatLen B c.val) (wordOfNatLen B pVal))
            (wordOfNatLen B pVal))
          rw [hmul.1, hmulVal] at hinv; exact hinv.symm
        have hkVal : (k : ZMod pVal).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have htVal : (t.val : ZMod pVal).val = t.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hfilt, Finset.prod_insert hnotMem, Finset.prod_insert hnotMem, mul_comm (z - (k : ZMod pVal)),
          mul_comm ((t.val : ZMod pVal) - (k : ZMod pVal))]
        have h1 := hmulStep (∏ s ∈ (Finset.range k).filter (· ≠ t.val), (z - (s : ZMod pVal)))
          z (k : ZMod pVal)
        have h2 := hmulStep (∏ s ∈ (Finset.range k).filter (· ≠ t.val), ((t.val : ZMod pVal) - (s : ZMod pVal)))
          (t.val : ZMod pVal) (k : ZMod pVal)
        rw [hkVal] at h1 h2; rw [htVal] at h2
        rw [h1, h2]

/-- Exact bit-level specification of `lagrangeEvalW` over prime `ZMod p`. -/
theorem lagrangeEvalW_spec {B pVal D : Nat} [Fact (Nat.Prime pVal)]
    (hB : 2 ≤ B) (hp3 : 3 ≤ pVal) (hDp : D < pVal) (hpLt : pVal < 2 ^ B)
    (ysFlat : Word) (z : ZMod pVal) :
    let y : Fin (D + 1) → ZMod pVal :=
      fun t => (natOfWord (padWord B (sliceChunk ysFlat B t.val)) : ZMod pVal)
    lagrangeEvalW B (wordOfNatLen B pVal) D ysFlat (wordOfNatLen B z.val) =
      wordOfNatLen B ((lagrangePoly pVal D y).eval z).val := by
  have hpPrime : Nat.Prime pVal := Fact.out
  have hpLen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  have hpNat : natOfWord (wordOfNatLen B pVal) = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLt]
  have hpPos : 0 < natOfWord (wordOfNatLen B pVal) := by rw [hpNat]; omega
  have h1Val : natOfWord (padWord B [true]) = 1 := by
    rw [natOfWord_padWord_eq (by simp; omega)]; rfl
  have h2Val : natOfWord (padWord B [false, true]) = 2 := by
    rw [natOfWord_padWord_eq (by simp; omega)]; rfl
  have h0B : List.replicate B false = wordOfNatLen B 0 := by
    have h := wordOfNatLen_natOfWord (List.replicate B false)
    simpa [natOfWord_replicate_false] using h.symm
  dsimp only
  let y : Fin (D + 1) → ZMod pVal :=
    fun t => (natOfWord (padWord B (sliceChunk ysFlat B t.val)) : ZMod pVal)
  let termZ : Fin (D + 1) → ZMod pVal := fun t =>
    y t * ∏ s ∈ Finset.univ.erase t, (((t.val : ZMod pVal) - (s.val : ZMod pVal))⁻¹ * (z - (s.val : ZMod pVal)))
  have houter : ∀ k (hk : k ≤ D + 1),
      let sumZ : ZMod pVal := ∑ t ∈ (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k), termZ t
      (List.range k).foldl (lagrangeOuterStep B (wordOfNatLen B pVal) D ysFlat (wordOfNatLen B z.val))
        (pairWord (List.replicate B false) (List.replicate B false)) =
      pairWord (wordOfNatLen B sumZ.val) (wordOfNatLen B k) := by
    intro k
    induction k with
    | zero =>
        intro _; dsimp only
        have hempty : (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < 0) = ∅ := by
          ext t; simp
        rw [hempty, Finset.sum_empty, ZMod.val_zero, h0B]; rfl
    | succ k ih =>
        intro hk; dsimp only
        rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        simp only [lagrangeOuterStep, fstWord_pairWord, sndWord_pairWord]
        let tFin : Fin (D + 1) := ⟨k, hk⟩
        have haddNext : addBits (wordOfNatLen B k) (padWord B [true]) = wordOfNatLen B (k + 1) := by
          have hlen := addBits_length (a := wordOfNatLen B k) (b := padWord B [true])
            (by rw [wordOfNatLen_length, padWord_length])
          have hnat := natOfWord_addBits (a := wordOfNatLen B k) (b := padWord B [true])
            (by rw [wordOfNatLen_length, padWord_length])
          rw [wordOfNatLen_length] at hlen hnat
          rw [natOfWord_wordOfNatLen, h1Val, Nat.mod_eq_of_lt (show k < 2 ^ B by omega),
            Nat.mod_eq_of_lt (show k + 1 < 2 ^ B by omega)] at hnat
          have hinv := wordOfNatLen_natOfWord (addBits (wordOfNatLen B k) (padWord B [true]))
          rw [hlen, hnat] at hinv; exact hinv.symm
        rw [haddNext]
        have hin := lagrangeInnerStep_spec (B := B) (pVal := pVal) (D := D) hB hDp hpLt z tFin (D + 1) le_rfl
        dsimp only at hin
        rw [hin, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]
        set numZ : ZMod pVal := ∏ s ∈ (Finset.range (D + 1)).filter (· ≠ k), (z - (s : ZMod pVal))
        set denZ : ZMod pVal := ∏ s ∈ (Finset.range (D + 1)).filter (· ≠ k), ((k : ZMod pVal) - (s : ZMod pVal))
        have hdenNe : denZ ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          intro h0
          have heq : (k : ZMod pVal) = (s : ZMod pVal) := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact hs.2 hv.symm
        have hpm2Nat : natOfWord (subBits (wordOfNatLen B pVal) (padWord B [false, true])) = pVal - 2 := by
          rw [natOfWord_subBits (by rw [hpLen, padWord_length]) (by rw [hpNat, h2Val]; omega), hpNat, h2Val]
        set invW := modPowBits B (wordOfNatLen B denZ.val)
          (subBits (wordOfNatLen B pVal) (padWord B [false, true])) (wordOfNatLen B pVal)
        have hpow := modPowBits_spec (B := B) (by omega) (base := wordOfNatLen B denZ.val)
          (e := subBits (wordOfNatLen B pVal) (padWord B [false, true])) (m := wordOfNatLen B pVal)
          (le_of_eq (wordOfNatLen_length B _)) (le_of_eq hpLen) hpPos
        have hinvVal : natOfWord invW = denZ⁻¹.val := by
          rw [hpow.2, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt denZ) hpLt),
            hpm2Nat, hpNat]
          have hflt : denZ ^ (pVal - 2) = denZ⁻¹ := by
            have h1 : denZ ^ (pVal - 1) = 1 := ZMod.pow_card_sub_one_eq_one hdenNe
            have h2 : denZ ^ (pVal - 2) * denZ = 1 := by rw [← pow_succ, show pVal - 2 + 1 = pVal - 1 by omega, h1]
            exact mul_right_cancel₀ hdenNe (by rw [h2, inv_mul_cancel₀ hdenNe])
          have hcast : ((denZ.val ^ (pVal - 2) : Nat) : ZMod pVal) = denZ⁻¹ := by
            rw [Nat.cast_pow, ZMod.natCast_zmod_val, hflt]
          rw [← hcast, ZMod.val_natCast]
        set m1W := modMulBits B (wordOfNatLen B numZ.val) invW (wordOfNatLen B pVal)
        have hmul1 := modMulBits_spec (B := B) (a := wordOfNatLen B numZ.val) (b := invW)
          (m := wordOfNatLen B pVal) (le_of_eq (wordOfNatLen_length B _)) (le_of_eq hpow.1) (le_of_eq hpLen) hpPos
        have hmul1Val : natOfWord m1W = (numZ * denZ⁻¹).val := by
          rw [hmul1.2, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt numZ) hpLt),
            hinvVal, hpNat]
          exact (ZMod.val_mul numZ denZ⁻¹).symm
        set m2W := modMulBits B (padWord B (sliceChunk ysFlat B k)) m1W (wordOfNatLen B pVal)
        have hmul2 := modMulBits_spec (B := B) (a := padWord B (sliceChunk ysFlat B k)) (b := m1W)
          (m := wordOfNatLen B pVal) (le_of_eq (padWord_length B _)) (le_of_eq hmul1.1) (le_of_eq hpLen) hpPos
        have hbijProd : ∀ g : Nat → ZMod pVal,
            ∏ s ∈ Finset.univ.erase tFin, g s.val = ∏ s ∈ (Finset.range (D + 1)).filter (· ≠ k), g s := fun g =>
          Finset.prod_bij (fun s _ => s.val)
            (fun s hs => by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.isLt, fun h => hs (Fin.ext h)⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun s hs => by
              simp only [Finset.mem_filter, Finset.mem_range] at hs
              exact ⟨⟨s, hs.1⟩, Finset.mem_erase.mpr ⟨fun h => hs.2 (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        have hprodEq : numZ * denZ⁻¹ =
            ∏ s ∈ Finset.univ.erase tFin,
              (((tFin.val : ZMod pVal) - (s.val : ZMod pVal))⁻¹ * (z - (s.val : ZMod pVal))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
          exact congrArg₂ (· * ·)
            (congrArg Inv.inv (hbijProd fun s => (k : ZMod pVal) - (s : ZMod pVal)).symm)
            (hbijProd fun s => z - (s : ZMod pVal)).symm
        have hmul2Val : natOfWord m2W = (termZ tFin).val := by
          rw [hmul2.2, hmul1Val, hpNat]
          have hcast : ((natOfWord (padWord B (sliceChunk ysFlat B k)) * (numZ * denZ⁻¹).val : Nat) :
              ZMod pVal) = termZ tFin := by rw [Nat.cast_mul, ZMod.natCast_zmod_val, hprodEq]
          rw [← hcast, ZMod.val_natCast]
        set prevSum : ZMod pVal :=
          ∑ t ∈ (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k), termZ t
        have hadd := modAddBits_spec (B := B) (a := wordOfNatLen B prevSum.val) (b := m2W)
          (m := wordOfNatLen B pVal) (le_of_eq (wordOfNatLen_length B _)) (le_of_eq hmul2.1) (le_of_eq hpLen) hpPos
        have hfiltSucc : (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k + 1) =
            insert tFin ((Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tFin]; omega
        have hnotIn : tFin ∉ (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k) := by simp [tFin]
        have haddVal : natOfWord (modAddBits B (wordOfNatLen B prevSum.val) m2W (wordOfNatLen B pVal)) =
            (∑ t ∈ (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < k + 1), termZ t).val := by
          rw [hadd.2, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt prevSum) hpLt),
            hmul2Val, hpNat, hfiltSucc, Finset.sum_insert hnotIn, add_comm]
          exact (ZMod.val_add (termZ tFin) prevSum).symm
        have hinv := wordOfNatLen_natOfWord (modAddBits B (wordOfNatLen B prevSum.val) m2W (wordOfNatLen B pVal))
        rw [hadd.1, haddVal] at hinv; rw [hinv]
  have hfinal := houter (D + 1) le_rfl
  dsimp only at hfinal
  unfold lagrangeEvalW; dsimp only; rw [hfinal, fstWord_pairWord]
  have hall : (Finset.univ : Finset (Fin (D + 1))).filter (fun t => t.val < D + 1) = Finset.univ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact t.isLt
  rw [hall]
  congr 2
  unfold lagrangePoly; rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]; dsimp only [termZ, y]
  congr 1
  refine Finset.prod_congr rfl fun s _ => by simp

/-- Certified `CorePolyTimeFn` computability of `lagrangeEvalW`. -/
theorem core_lagrangeEvalW {fp fd fys fz : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd)
    (hys : CorePolyTimeFn fys) (hz : CorePolyTimeFn fz) :
    CorePolyTimeFn (fun x => lagrangeEvalW (fp x).length (fp x) (fd x).length (fys x) (fz x)) := by
  rcases core_length_bound hp with ⟨cP, kP, hP⟩
  -- Inner loop: `CorePolyTimeFn` computing the `(num, den, sBits)` fold from `(x, tBits)`
  have hinner : CorePolyTimeFn (fun xt =>
      let x := fstWord xt; let tBits := sndWord xt; let pBits := fp x; let B := pBits.length
      let oneB := modBits B (padWord B [true]) pBits
      (List.range ((fd x).length + 1)).foldl
        (lagrangeInnerStep B pBits (fz x) tBits)
        (pairWord oneB (pairWord oneB (List.replicate B false)))) := by
    have hx := core_fst; have hpX := core_comp hp hx
    have h1B := core_modBits hpX (core_padWord hpX (core_const [true])) hpX
    have h0B := core_padWord hpX (core_const [])
    have hinit : CorePolyTimeFn (fun xt =>
        let oneB := modBits (fp (fstWord xt)).length (padWord (fp (fstWord xt)).length [true]) (fp (fstWord xt))
        pairWord oneB (pairWord oneB (List.replicate (fp (fstWord xt)).length false))) :=
      (core_pair h1B (core_pair h1B h0B)).of_eq fun xt => by
        simp [padWord]
    have hstep : CorePolyTimeFn (fun q =>
        let xt := fstWord q; let st := fstWord (sndWord q); let x := fstWord xt; let tBits := sndWord xt
        lagrangeInnerStep (fp x).length (fp x) (fz x) tBits st (sndWord (sndWord q)).length) := by
      have hxt := core_fst; have hst := core_fst_of core_snd
      have hx' := core_fst_of hxt; have ht' := core_snd_of hxt
      have hp' := core_comp hp hx'; have hz' := core_comp hz hx'
      have hnum := core_fst_of hst; have hr1 := core_snd_of hst
      have hden := core_fst_of hr1; have hs := core_snd_of hr1
      have hsNext := core_addBits hs (core_padWord hp' (core_const [true]))
      have hnum' := core_modMulBits hp' hnum (core_modSubBits hp' hz' hs hp') hp'
      have hden' := core_modMulBits hp' hden (core_modSubBits hp' ht' hs hp') hp'
      exact (core_iteBool (core_eqBool hs ht')
        (core_pair hnum (core_pair hden hsNext))
        (core_pair hnum' (core_pair hden' hsNext))).of_eq fun q => by
          simp only [lagrangeInnerStep]
    have hinvLen : ∀ (B : Nat) (pBits zBits tBits : Word) (j : Nat),
        let oneB := modBits B (padWord B [true]) pBits
        let st := (List.range j).foldl (lagrangeInnerStep B pBits zBits tBits)
          (pairWord oneB (pairWord oneB (List.replicate B false)))
        st.length ≤ 6 * B + 4 := by
      intro B pBits zBits tBits j
      have hpair : ∀ k, ∃ a b c,
          (List.range k).foldl (lagrangeInnerStep B pBits zBits tBits)
            (pairWord (modBits B (padWord B [true]) pBits)
              (pairWord (modBits B (padWord B [true]) pBits) (List.replicate B false))) =
            pairWord a (pairWord b c) ∧
          a.length ≤ B ∧ b.length ≤ B ∧ c.length = B := by
        intro k
        induction k with
        | zero =>
            refine ⟨_, _, _, rfl, ?_, ?_, by simp⟩
            · simp [modBits, divModBits, sndWord_pairWord, List.length_take]
            · simp [modBits, divModBits, sndWord_pairWord, List.length_take]
        | succ k ih =>
            rcases ih with ⟨a, b, c, hEq, ha, hb, hc⟩
            rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
            simp only [lagrangeInnerStep, fstWord_pairWord, sndWord_pairWord]
            have hsn : (addBits c (padWord B [true])).length = B := by
              rw [addBits_length (by rw [hc, padWord_length]), hc]
            by_cases h : (c == tBits) = true
            · simp only [h, ↓reduceIte]; exact ⟨a, b, _, rfl, ha, hb, hsn⟩
            · simp only [h, Bool.false_eq_true, ↓reduceIte]
              refine ⟨_, _, _, rfl, ?_, ?_, hsn⟩
              · simp [modMulBits, List.length_take]
              · simp [modMulBits, List.length_take]
      rcases hpair j with ⟨a, b, c, hEq, ha, hb, hc⟩
      dsimp only; rw [hEq, pairWord_length, pairWord_length]; omega
    exact core_rangeFold (nFn := fun xt => false :: fd (fstWord xt))
      (initFn := fun xt =>
        let oneB := modBits (fp (fstWord xt)).length (padWord (fp (fstWord xt)).length [true]) (fp (fstWord xt))
        pairWord oneB (pairWord oneB (List.replicate (fp (fstWord xt)).length false)))
      (step := fun xt st j => lagrangeInnerStep (fp (fstWord xt)).length (fp (fstWord xt))
        (fz (fstWord xt)) (sndWord xt) st j)
      (core_consBit_of (core_comp hd hx) false) hinit hstep (6 * cP + 4) kP (fun xt j _ => by
        have hlen := hinvLen (fp (fstWord xt)).length (fp (fstWord xt)) (fz (fstWord xt)) (sndWord xt) j
        have hpx := hP (fstWord xt); have hfst : (fstWord xt).length ≤ xt.length := fstWord_length_le xt
        have hpow' : ((fstWord xt).length + 1) ^ kP ≤ (xt.length + 1) ^ kP :=
          Nat.pow_le_pow_left (by omega) kP
        have h1 : 1 ≤ (xt.length + 1) ^ kP := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
  -- Outer loop: `CorePolyTimeFn` over `t ∈ range (D + 1)`
  have houterStep : CorePolyTimeFn (fun q =>
      lagrangeOuterStep (fp (fstWord q)).length (fp (fstWord q)) (fd (fstWord q)).length
        (fys (fstWord q)) (fz (fstWord q)) (fstWord (sndWord q)) (sndWord (sndWord q)).length) := by
    have hx := core_fst; have hst := core_fst_of core_snd
    have htU := core_snd_of core_snd; have hpX := core_comp hp hx
    have hysX := core_comp hys hx; have hacc := core_fst_of hst
    have htBits := core_snd_of hst; have htNext := core_addBits htBits (core_padWord hpX (core_const [true]))
    have hresIn := core_comp hinner (core_pair hx htBits); have hnum := core_fst_of hresIn
    have hden := core_fst_of (core_snd_of hresIn)
    have hpm2 := core_subBits hpX (core_padWord hpX (core_const [false, true]))
    have hinvDen := core_modPowBits hpX hden hpm2 hpX; have hyt := core_padWord hpX (core_sliceChunk hysX hpX htU)
    have hterm := core_modMulBits hpX hyt (core_modMulBits hpX hnum hinvDen hpX) hpX
    exact (core_pair (core_modAddBits hpX hacc hterm hpX) htNext).of_eq fun q => by
      simp [lagrangeOuterStep, fstWord_pairWord, sndWord_pairWord]
  have houterInit : CorePolyTimeFn (fun x =>
      pairWord (List.replicate (fp x).length false) (List.replicate (fp x).length false)) :=
    (core_pair (core_padWord hp (core_const [])) (core_padWord hp (core_const []))).of_eq
      fun x => by simp [padWord]
  have houterInv : ∀ (B : Nat) (pBits : Word) (D : Nat) (ysFlat zBits : Word) (j : Nat),
      ((List.range j).foldl (lagrangeOuterStep B pBits D ysFlat zBits)
        (pairWord (List.replicate B false) (List.replicate B false))).length ≤ 4 * B + 2 := by
    intro B pBits D ysFlat zBits j
    have hpair : ∀ k, ∃ a b,
        (List.range k).foldl (lagrangeOuterStep B pBits D ysFlat zBits)
          (pairWord (List.replicate B false) (List.replicate B false)) = pairWord a b ∧
        a.length ≤ B ∧ b.length = B := by
      intro k
      induction k with
      | zero => exact ⟨_, _, rfl, by simp, by simp⟩
      | succ k ih =>
          rcases ih with ⟨a, b, hEq, _, hb⟩
          rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
          simp only [lagrangeOuterStep, fstWord_pairWord, sndWord_pairWord]
          refine ⟨_, _, rfl, ?_, ?_⟩
          · simp [modAddBits, List.length_take]
          · rw [addBits_length (by rw [hb, padWord_length]), hb]
    rcases hpair j with ⟨a, b, hEq, ha, hb⟩
    rw [hEq, pairWord_length]; omega
  have hfold := core_rangeFold (nFn := fun x => false :: fd x)
    (initFn := fun x => pairWord (List.replicate (fp x).length false) (List.replicate (fp x).length false))
    (step := fun x st t => lagrangeOuterStep (fp x).length (fp x) (fd x).length (fys x) (fz x) st t)
    (core_consBit_of hd false) houterInit houterStep (4 * cP + 2) kP (fun x j _ => by
      have hlen := houterInv (fp x).length (fp x) (fd x).length (fys x) (fz x) j; have hpx := hP x
      have h1 : 1 ≤ (x.length + 1) ^ kP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
  exact (core_fst_of hfold).of_eq fun x => by simp [lagrangeEvalW]

/-! ## Section 4: LFKN Sum-Check Verifier & `PP ⊆ P/poly → Σ₂^P ⊆ MA` -/

/-- Single binary-search step recovering bit `M - 1 - j` of `lfknPartialSumNat` from a circuit
`code` deciding `lfknPartialSumThresh` on length-`N` queries. -/
def lfknBinSearchStep (N S w M : Nat) (code wForm pBits iU prefFlat zBits lo : Word) (j : Nat) : Word :=
  let k := M - 1 - j; let stepPow := padWord M (List.replicate k false ++ [true])
  let cand := addBits lo stepPow; let q0 := lfknQuery [] wForm pBits iU prefFlat zBits cand
  let q := lfknQuery [] wForm pBits iU prefFlat zBits (cand ++ List.replicate (N - q0.length) false)
  if evalCircuitRaw N S w code q then cand else lo

/-- `M`-bit binary search recovering the exact natural-number partial sum `lfknPartialSumNat`
using `M` queries to the circuit `code`. -/
def lfknBinSearchW (N S w M : Nat) (code wForm pBits iU prefFlat zBits : Word) : Word :=
  (List.range M).foldl (lfknBinSearchStep N S w M code wForm pBits iU prefFlat zBits)
    (List.replicate M false)

private theorem lfknQuery_pad_length (wForm pBits iU prefFlat zBits cand : Word) (K : Nat) :
    (lfknQuery [] wForm pBits iU prefFlat zBits (cand ++ List.replicate K false)).length =
      (lfknQuery [] wForm pBits iU prefFlat zBits cand).length + K := by
  simp only [lfknQuery, pairWord_length, List.length_append, List.length_replicate]; omega

private theorem lfknPartialSumNat_eq_of_thresh (wForm pBits iU prefFlat zBits t₁ t₂ : Word) :
    lfknPartialSumNat (lfknQuery [] wForm pBits iU prefFlat zBits t₁) =
      lfknPartialSumNat (lfknQuery [] wForm pBits iU prefFlat zBits t₂) := by
  rw [lfknPartialSumNat_query, lfknPartialSumNat_query]

/-- Exact correctness of `lfknBinSearchW` when `code` decides `lfknPartialSumThresh` on length-`N`
queries and the true partial sum is `< 2 ^ M`. -/
theorem lfknBinSearchW_spec {N S w M : Nat} {code wForm pBits iU prefFlat zBits : Word}
    (hcode : ∀ q : Word, q.length = N → evalCircuitRaw N S w code q = lfknPartialSumThresh q)
    (hN : ∀ cand : Word, cand.length = M → (lfknQuery [] wForm pBits iU prefFlat zBits cand).length ≤ N)
    (hLt : lfknPartialSumNat (lfknQuery [] wForm pBits iU prefFlat zBits []) < 2 ^ M) :
    (lfknBinSearchW N S w M code wForm pBits iU prefFlat zBits).length = M ∧
    natOfWord (lfknBinSearchW N S w M code wForm pBits iU prefFlat zBits) =
      lfknPartialSumNat (lfknQuery [] wForm pBits iU prefFlat zBits []) := by
  set Strue := lfknPartialSumNat (lfknQuery [] wForm pBits iU prefFlat zBits [])
  have hinv : ∀ j ≤ M,
      let lo := (List.range j).foldl (lfknBinSearchStep N S w M code wForm pBits iU prefFlat zBits)
        (List.replicate M false)
      lo.length = M ∧ natOfWord lo ≤ Strue ∧ Strue < natOfWord lo + 2 ^ (M - j) ∧
        natOfWord lo + 2 ^ (M - j) ≤ 2 ^ M := by
    intro j
    induction j with
    | zero =>
        intro _; simp [natOfWord_replicate_false, hLt]
    | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨hlen, hle, hlt, hcap⟩
        dsimp only; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set lo := (List.range j).foldl (lfknBinSearchStep N S w M code wForm pBits iU prefFlat zBits)
          (List.replicate M false)
        set k := M - 1 - j
        have hMj : M - j = k + 1 := by omega
        have hMj1 : M - (j + 1) = k := by omega
        have hpow2 : 2 ^ (M - j) = 2 ^ k + 2 ^ k := by rw [hMj, Nat.pow_succ]; omega
        set stepPow := padWord M (List.replicate k false ++ [true])
        have hspLen : stepPow.length = M := padWord_length M _
        have hspNat : natOfWord stepPow = 2 ^ k := by
          rw [natOfWord_padWord_eq (by simp; omega), natOfWord_append, natOfWord_replicate_false,
            List.length_replicate]; simp [natOfWord]
        set cand := addBits lo stepPow
        have hcandLen : cand.length = M := by rw [addBits_length (by rw [hlen, hspLen]), hlen]
        have hcandNat : natOfWord cand = natOfWord lo + 2 ^ k := by
          rw [natOfWord_addBits (by rw [hlen, hspLen]), hlen, hspNat, Nat.mod_eq_of_lt (by omega)]
        set q0 := lfknQuery [] wForm pBits iU prefFlat zBits cand
        set q := lfknQuery [] wForm pBits iU prefFlat zBits (cand ++ List.replicate (N - q0.length) false)
        have hqLen : q.length = N := by
          have h1 : q0.length ≤ N := hN cand hcandLen; simp only [q, lfknQuery_pad_length]
          change q0.length + (N - q0.length) = N; omega
        have hev : evalCircuitRaw N S w code q = decide (natOfWord cand ≤ Strue) := by
          rw [hcode q hqLen]; unfold lfknPartialSumThresh
          have hth : sndWord (sndWord (sndWord (sndWord (sndWord (sndWord q))))) =
              cand ++ List.replicate (N - q0.length) false := by
            simp only [q, lfknQuery, sndWord_pairWord]
          rw [hth]; dsimp only; rw [natOfWord_append, natOfWord_replicate_false, Nat.mul_zero, Nat.add_zero]
          have hsum : lfknPartialSumNat q = Strue := lfknPartialSumNat_eq_of_thresh _ _ _ _ _ _ _
          rw [hsum]
        simp only [lfknBinSearchStep]
        change (if evalCircuitRaw N S w code q = true then cand else lo).length = M ∧
          natOfWord (if evalCircuitRaw N S w code q = true then cand else lo) ≤ Strue ∧
          Strue < natOfWord (if evalCircuitRaw N S w code q = true then cand else lo) + 2 ^ (M - (j + 1)) ∧
          natOfWord (if evalCircuitRaw N S w code q = true then cand else lo) + 2 ^ (M - (j + 1)) ≤ 2 ^ M
        rw [hev, hMj1]
        by_cases hc : natOfWord cand ≤ Strue
        · simp only [hc, decide_true, ↓reduceIte]
          exact ⟨hcandLen, trivial, by omega, by omega⟩
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hlen, hle, by omega, by omega⟩
  rcases hinv M le_rfl with ⟨hlen, hle, hlt, _⟩
  simp only [Nat.sub_self, Nat.pow_zero] at hlt
  unfold lfknBinSearchW
  exact ⟨hlen, by omega⟩

private theorem core_lfknBinSearchW {fn fs fw fm fcode fwForm fp fiU fpref fz : Word → Word}
    (hn : CorePolyTimeFn fn) (hs : CorePolyTimeFn fs) (hw : CorePolyTimeFn fw)
    (hm : CorePolyTimeFn fm) (hcode : CorePolyTimeFn fcode) (hwForm : CorePolyTimeFn fwForm)
    (hp : CorePolyTimeFn fp) (hiU : CorePolyTimeFn fiU) (hpref : CorePolyTimeFn fpref)
    (hz : CorePolyTimeFn fz) :
    CorePolyTimeFn (fun x => lfknBinSearchW (fn x).length (fs x).length (fw x).length (fm x).length
      (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) (fz x)) := by
  rcases core_length_bound hm with ⟨cM, kM, hM⟩
  have hstep : CorePolyTimeFn (fun q =>
      let x := fstWord q; let lo := fstWord (sndWord q); let j := (sndWord (sndWord q)).length
      lfknBinSearchStep (fn x).length (fs x).length (fw x).length (fm x).length
        (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) (fz x) lo j) := by
    have hx := core_fst; have hlo := core_fst_of core_snd; have hjU := core_snd_of core_snd
    have hnX := core_comp hn hx; have hsX := core_comp hs hx; have hwX := core_comp hw hx
    have hmX := core_comp hm hx; have hcodeX := core_comp hcode hx; have hwFX := core_comp hwForm hx
    have hpX := core_comp hp hx; have hiUX := core_comp hiU hx; have hprefX := core_comp hpref hx
    have hzX := core_comp hz hx; have hkU := core_dropLen hmX (core_consBit_of hjU false)
    have hsp := core_padWord hmX (core_append (core_padWord hkU (core_const [])) (core_const [true]))
    have hcand := core_addBits hlo hsp
    have hq0 := core_pair (core_const []) (core_pair hwFX (core_pair hpX
      (core_pair hiUX (core_pair hprefX (core_pair hzX hcand)))))
    have hpadTail := core_padWord (core_dropLen hnX hq0) (core_const [])
    have hq := core_pair (core_const []) (core_pair hwFX (core_pair hpX
      (core_pair hiUX (core_pair hprefX (core_pair hzX (core_append hcand hpadTail))))))
    have hev := core_evalCircuitRaw hnX hsX hwX hcodeX hq
    exact (core_iteBool hev hcand hlo).of_eq fun q => by
      have hpad0 : ∀ k : Nat, padWord k [] = List.replicate k false := fun k => by simp [padWord]
      simp only [lfknBinSearchStep, lfknQuery, hpad0, List.length_drop, List.length_cons]
      have hkEq : (fm (fstWord q)).length - ((sndWord (sndWord q)).length + 1) =
          (fm (fstWord q)).length - 1 - (sndWord (sndWord q)).length := by omega
      rw [hkEq]; rfl
  have hinit : CorePolyTimeFn (fun x => List.replicate (fm x).length false) :=
    (core_padWord hm (core_const [])).of_eq fun x => by simp [padWord]
  exact core_rangeFold (nFn := fm) (initFn := fun x => List.replicate (fm x).length false)
    (step := fun x lo j => lfknBinSearchStep (fn x).length (fs x).length (fw x).length (fm x).length
      (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) (fz x) lo j)
    hm hinit hstep cM kM (fun x j _ => by
      have hlen : ∀ k, ((List.range k).foldl
          (lfknBinSearchStep (fn x).length (fs x).length (fw x).length (fm x).length
            (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) (fz x))
          (List.replicate (fm x).length false)).length = (fm x).length := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp only [lfknBinSearchStep]
            split_ifs
            · rw [addBits_length (by rw [ih, padWord_length]), ih]
            · exact ih
      rw [hlen j]; exact hM x)

/-- Single step computing `(ysFlat ++ [y_t], tBits + 1)` for `t = 0, ..., D` in round `i`. -/
def lfknYsStep (N S w M B : Nat) (code wForm pBits iU prefFlat st : Word) (_t : Nat) : Word :=
  let ysFlat := fstWord st; let tBits := sndWord st
  let raw := lfknBinSearchW N S w M code wForm pBits iU prefFlat tBits; let yt := padWord B (modBits M raw pBits)
  pairWord (ysFlat ++ yt) (addBits tBits (padWord B [true]))

/-- Computes the `(D + 1) * B`-bit flattened evaluation table `[y_0, ..., y_D]` for round `i`. -/
def lfknYsW (N S w M B D : Nat) (code wForm pBits iU prefFlat : Word) : Word :=
  fstWord ((List.range (D + 1)).foldl
    (lfknYsStep N S w M B code wForm pBits iU prefFlat)
    (pairWord [] (List.replicate B false)))

private theorem lfknYsW_length (N S w M B D : Nat) (code wForm pBits iU prefFlat : Word) :
    (lfknYsW N S w M B D code wForm pBits iU prefFlat).length = (D + 1) * B := by
  have hinv : ∀ k, ∃ a b,
      (List.range k).foldl (lfknYsStep N S w M B code wForm pBits iU prefFlat)
        (pairWord [] (List.replicate B false)) = pairWord a b ∧
      a.length = k * B ∧ b.length = B := by
    intro k
    induction k with
    | zero => exact ⟨[], List.replicate B false, rfl, by simp, by simp⟩
    | succ k ih =>
        rcases ih with ⟨a, b, hEq, ha, hb⟩
        rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
        simp only [lfknYsStep, fstWord_pairWord, sndWord_pairWord]
        refine ⟨_, _, rfl, ?_, ?_⟩
        · rw [List.length_append, ha, padWord_length]; ring
        · rw [addBits_length (by rw [hb, padWord_length]), hb]
  rcases hinv (D + 1) with ⟨a, b, hEq, ha, _⟩
  simp [lfknYsW, hEq, fstWord_pairWord, ha]

private theorem core_lfknYsW {fn fs fw fm fcode fwForm fp fd fiU fpref : Word → Word}
    (hn : CorePolyTimeFn fn) (hs : CorePolyTimeFn fs) (hw : CorePolyTimeFn fw)
    (hm : CorePolyTimeFn fm) (hcode : CorePolyTimeFn fcode) (hwForm : CorePolyTimeFn fwForm)
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hiU : CorePolyTimeFn fiU)
    (hpref : CorePolyTimeFn fpref) :
    CorePolyTimeFn (fun x => lfknYsW (fn x).length (fs x).length (fw x).length (fm x).length
      (fp x).length (fd x).length (fcode x) (fwForm x) (fp x) (fiU x) (fpref x)) := by
  rcases core_length_bound hp with ⟨cP, kP, hP⟩
  rcases core_length_bound hd with ⟨cD, kD, hD⟩
  have hstep : CorePolyTimeFn (fun q =>
      let x := fstWord q; let st := fstWord (sndWord q)
      lfknYsStep (fn x).length (fs x).length (fw x).length (fm x).length (fp x).length
        (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) st (sndWord (sndWord q)).length) := by
    have hx := core_fst; have hst := core_fst_of core_snd; have hys := core_fst_of hst; have ht := core_snd_of hst
    have hpX := core_comp hp hx; have hmX := core_comp hm hx
    have hraw := core_lfknBinSearchW (core_comp hn hx) (core_comp hs hx) (core_comp hw hx)
      hmX (core_comp hcode hx) (core_comp hwForm hx) hpX (core_comp hiU hx)
      (core_comp hpref hx) ht
    have hyt := core_padWord hpX (core_modBits hmX hraw hpX)
    have htNext := core_addBits ht (core_padWord hpX (core_const [true]))
    exact (core_pair (core_append hys hyt) htNext).of_eq fun _ => rfl
  have hinit : CorePolyTimeFn (fun x => pairWord [] (List.replicate (fp x).length false)) :=
    (core_pair (core_const []) (core_padWord hp (core_const []))).of_eq fun x => by simp [padWord]
  have hfold := core_rangeFold (nFn := fun x => false :: fd x)
    (initFn := fun x => pairWord [] (List.replicate (fp x).length false))
    (step := fun x st t => lfknYsStep (fn x).length (fs x).length (fw x).length (fm x).length
      (fp x).length (fcode x) (fwForm x) (fp x) (fiU x) (fpref x) st t)
    (core_consBit_of hd false) hinit hstep (2 * cD * cP + 3 * cP + 2) (kD + kP) (fun x j hj => by
      have hinv : ∀ k, ((List.range k).foldl
          (lfknYsStep (fn x).length (fs x).length (fw x).length (fm x).length (fp x).length
            (fcode x) (fwForm x) (fp x) (fiU x) (fpref x))
          (pairWord [] (List.replicate (fp x).length false))).length = 2 * (k * (fp x).length) + 1 + (fp x).length := by
        intro k
        have hp2 : ∀ m, ∃ a b,
            (List.range m).foldl (lfknYsStep (fn x).length (fs x).length (fw x).length (fm x).length
              (fp x).length (fcode x) (fwForm x) (fp x) (fiU x) (fpref x))
              (pairWord [] (List.replicate (fp x).length false)) = pairWord a b ∧
            a.length = m * (fp x).length ∧ b.length = (fp x).length := by
          intro m
          induction m with
          | zero => exact ⟨[], _, rfl, by simp, by simp⟩
          | succ m ihm =>
              rcases ihm with ⟨a, b, hEq, ha, hb⟩
              rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
              simp only [lfknYsStep, fstWord_pairWord, sndWord_pairWord]
              refine ⟨_, _, rfl, ?_, ?_⟩
              · rw [List.length_append, ha, padWord_length]; ring
              · rw [addBits_length (by rw [hb, padWord_length]), hb]
        rcases hp2 k with ⟨a, b, hEq, ha, hb⟩
        rw [hEq, pairWord_length, ha, hb]; omega
      rw [hinv j]
      simp only [List.length_cons] at hj
      have hjp : j * (fp x).length ≤ ((fd x).length + 1) * (fp x).length := Nat.mul_le_mul_right _ hj
      have hdp : (fd x).length * (fp x).length ≤ cD * cP * (x.length + 1) ^ (kD + kP) := by
        calc (fd x).length * (fp x).length
            ≤ (cD * (x.length + 1) ^ kD) * (cP * (x.length + 1) ^ kP) := Nat.mul_le_mul (hD x) (hP x)
          _ = cD * cP * (x.length + 1) ^ (kD + kP) := by rw [Nat.pow_add]; ring
      have h1 : 1 ≤ (x.length + 1) ^ (kD + kP) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpK : (fp x).length ≤ cP * (x.length + 1) ^ (kD + kP) :=
        Nat.le_trans (hP x) (Nat.mul_le_mul_left cP (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      have hmul : ((fd x).length + 1) * (fp x).length = (fd x).length * (fp x).length + (fp x).length := by ring
      nlinarith)
  exact (core_fst_of hfold).of_eq fun _ => rfl

/-- Single round `i` of the LFKN sum-check verifier: queries `y_0, ..., y_D` via binary search on
`code`, checks `y_0 + y_1 ≡ claim (mod p)`, interpolates `claim' = P_i(r_i)` at Arthur's challenge
`r_i`, and appends `r_i` to `prefFlat`. -/
def lfknRoundStep (N S w M B D : Nat) (code wForm pBits coins st : Word) (i : Nat) : Word :=
  let ok := (fstWord st).headD false; let claimBits := fstWord (sndWord st); let prefFlat := sndWord (sndWord st)
  if !ok then st
  else
    let ysFlat := lfknYsW N S w M B D code wForm pBits (List.replicate i false) prefFlat
    let y0 := padWord B (sliceChunk ysFlat B 0); let y1 := padWord B (sliceChunk ysFlat B 1)
    let ok' := modAddBits B y0 y1 pBits == claimBits
    let riRaw := padWord B (List.take (D + 7) (sliceChunk coins B i)); let ri := modBits B riRaw pBits
    let claim' := lagrangeEvalW B pBits D ysFlat ri
    pairWord [ok'] (pairWord claim' (prefFlat ++ ri))

/-- Runs all `v` rounds of the LFKN sum-check protocol starting from initial claim `0`. -/
def lfknRunRounds (N S w M B D v : Nat) (code wForm pBits coins : Word) : Word :=
  (List.range v).foldl (lfknRoundStep N S w M B D code wForm pBits coins)
    (pairWord [true] (pairWord (List.replicate B false) []))

private theorem lfknRoundStep_idle (N S w M B D : Nat) (code wForm pBits coins claim pref : Word) :
    ∀ k, (List.range k).foldl (lfknRoundStep N S w M B D code wForm pBits coins)
      (pairWord [false] (pairWord claim pref)) = pairWord [false] (pairWord claim pref)
  | 0 => rfl
  | k + 1 => by
      rw [List.range_succ, List.foldl_append, lfknRoundStep_idle N S w M B D code wForm pBits coins claim pref k,
        List.foldl_cons, List.foldl_nil]
      simp [lfknRoundStep, fstWord_pairWord]

private theorem core_lfknRunRounds {fn fs fw fm fcode fwForm fp fd fv fcoins : Word → Word}
    (hn : CorePolyTimeFn fn) (hs : CorePolyTimeFn fs) (hw : CorePolyTimeFn fw)
    (hm : CorePolyTimeFn fm) (hcode : CorePolyTimeFn fcode) (hwForm : CorePolyTimeFn fwForm)
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hv : CorePolyTimeFn fv)
    (hcoins : CorePolyTimeFn fcoins) :
    CorePolyTimeFn (fun x => lfknRunRounds (fn x).length (fs x).length (fw x).length (fm x).length
      (fp x).length (fd x).length (fv x).length (fcode x) (fwForm x) (fp x) (fcoins x)) := by
  rcases core_length_bound hp with ⟨cP, kP, hP⟩
  rcases core_length_bound hv with ⟨cV, kV, hV⟩
  have hstep : CorePolyTimeFn (fun q =>
      let x := fstWord q; let st := fstWord (sndWord q); let i := (sndWord (sndWord q)).length
      lfknRoundStep (fn x).length (fs x).length (fw x).length (fm x).length
        (fp x).length (fd x).length (fcode x) (fwForm x) (fp x) (fcoins x) st i) := by
    have hx := core_fst; have hst := core_fst_of core_snd; have hiU := core_snd_of core_snd
    have hpX := core_comp hp hx; have hdX := core_comp hd hx; have hcX := core_comp hcoins hx
    have hok := core_headDefFalse (core_fst_of hst); have hclaim := core_fst_of (core_snd_of hst)
    have hpref := core_snd_of (core_snd_of hst); have hiF := core_padWord hiU (core_const [])
    have hys := core_lfknYsW (core_comp hn hx) (core_comp hs hx) (core_comp hw hx)
      (core_comp hm hx) (core_comp hcode hx) (core_comp hwForm hx) hpX hdX hiF hpref
    have hy0 := core_padWord hpX (core_sliceChunk hys hpX (core_const []))
    have hy1 := core_padWord hpX (core_sliceChunk hys hpX (core_const [true]))
    have hok' := core_eqBool (core_modAddBits hpX hy0 hy1 hpX) hclaim
    have hd7 := core_append hdX (core_const (List.replicate 7 false))
    have hriRaw := core_padWord hpX (core_takeLen (core_sliceChunk hcX hpX hiU) hd7)
    have hri := core_modBits hpX hriRaw hpX; have hclaim' := core_lagrangeEvalW hpX hdX hys hri
    have hbranch := core_pair hok' (core_pair hclaim' (core_append hpref hri))
    exact (core_iteBool (core_notBool hok) hst hbranch).of_eq fun q => by
      have hpad0 : ∀ k : Nat, padWord k [] = List.replicate k false := fun k => by simp [padWord]
      simp only [lfknRoundStep, hpad0, List.length_append, List.length_replicate, List.length_nil,
        List.length_singleton]
  have hinit : CorePolyTimeFn (fun x => pairWord [true] (pairWord (List.replicate (fp x).length false) [])) :=
    (core_pair (core_const [true]) (core_pair (core_padWord hp (core_const [])) (core_const []))).of_eq
      fun x => by simp [padWord]
  exact core_rangeFold (nFn := fv)
    (initFn := fun x => pairWord [true] (pairWord (List.replicate (fp x).length false) []))
    (step := fun x st i => lfknRoundStep (fn x).length (fs x).length (fw x).length (fm x).length
      (fp x).length (fd x).length (fcode x) (fwForm x) (fp x) (fcoins x) st i)
    hv hinit hstep (cV * cP + 2 * cP + 8) (kV + kP) (fun x j hj => by
      have hinv : ∀ k, ∃ a b c,
          (List.range k).foldl (lfknRoundStep (fn x).length (fs x).length (fw x).length (fm x).length
            (fp x).length (fd x).length (fcode x) (fwForm x) (fp x) (fcoins x))
            (pairWord [true] (pairWord (List.replicate (fp x).length false) [])) =
            pairWord a (pairWord b c) ∧
          a.length ≤ 1 ∧ b.length ≤ (fp x).length ∧ c.length ≤ k * (fp x).length := by
        intro k
        induction k with
        | zero => exact ⟨[true], _, [], rfl, le_rfl, by simp, by simp⟩
        | succ k ihk =>
            rcases ihk with ⟨a, b, c, hEq, ha, hb, hc⟩
            rw [List.range_succ, List.foldl_append, hEq, List.foldl_cons, List.foldl_nil]
            simp only [lfknRoundStep, fstWord_pairWord, sndWord_pairWord]
            by_cases hI : (!a.headD false) = true
            · simp only [hI, ↓reduceIte]
              refine ⟨a, b, c, rfl, ha, hb, Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
            · simp only [hI, Bool.false_eq_true, ↓reduceIte]
              have hlLen : ∀ ysF zB,
                  (lagrangeEvalW (fp x).length (fp x) (fd x).length ysF zB).length ≤ (fp x).length := by
                intro ysF zB
                have hpairL : ∀ m, ∃ u v', (List.range m).foldl (lagrangeOuterStep (fp x).length (fp x)
                    (fd x).length ysF zB) (pairWord (List.replicate (fp x).length false)
                      (List.replicate (fp x).length false)) = pairWord u v' ∧ u.length ≤ (fp x).length := by
                  intro m; induction m with
                  | zero => exact ⟨_, _, rfl, by simp⟩
                  | succ m ihm =>
                      rcases ihm with ⟨u, v', hE, _⟩
                      rw [List.range_succ, List.foldl_append, hE, List.foldl_cons, List.foldl_nil]
                      simp only [lagrangeOuterStep, fstWord_pairWord, sndWord_pairWord]
                      exact ⟨_, _, rfl, by simp [modAddBits, List.length_take]⟩
                rcases hpairL ((fd x).length + 1) with ⟨u, v', hE, hu⟩
                simp only [lagrangeEvalW, hE, fstWord_pairWord]; exact hu
              have hmLen : ∀ a : Word, (modBits (fp x).length a (fp x)).length ≤ (fp x).length := fun a => by
                simp [modBits, divModBits, sndWord_pairWord, List.length_take]
              refine ⟨_, _, _, rfl, by simp, hlLen _ _, ?_⟩
              have := hmLen (padWord (fp x).length (List.take ((fd x).length + 7)
                (sliceChunk (fcoins x) (fp x).length k)))
              rw [List.length_append, Nat.succ_mul]; omega
      rcases hinv j with ⟨a, b, c, hEq, ha, hb, hc⟩
      rw [hEq, pairWord_length, pairWord_length]
      have hvp : j * (fp x).length ≤ cV * cP * (x.length + 1) ^ (kV + kP) := by
        calc j * (fp x).length ≤ (fv x).length * (fp x).length := Nat.mul_le_mul_right _ hj
          _ ≤ (cV * (x.length + 1) ^ kV) * (cP * (x.length + 1) ^ kP) := Nat.mul_le_mul (hV x) (hP x)
          _ = cV * cP * (x.length + 1) ^ (kV + kP) := by rw [Nat.pow_add]; ring
      have h1 : 1 ≤ (x.length + 1) ^ (kV + kP) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpK : (fp x).length ≤ cP * (x.length + 1) ^ (kV + kP) :=
        Nat.le_trans (hP x) (Nat.mul_le_mul_left cP (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      nlinarith)

private theorem lfknPartialSumNat_eq_of_iU (wForm pBits iU₁ iU₂ prefFlat zBits t : Word)
    (hlen : iU₁.length = iU₂.length) :
    lfknPartialSumNat (lfknQuery [] wForm pBits iU₁ prefFlat zBits t) =
      lfknPartialSumNat (lfknQuery [] wForm pBits iU₂ prefFlat zBits t) := by
  rw [lfknPartialSumNat_query, lfknPartialSumNat_query, hlen]

private def lfknStepAt (N S w M B D : Nat) (code wForm pBits : Word)
    (st : Word) (idx : Nat) (rVal : Fin (2 ^ (D + 7))) : Word :=
  let ok := (fstWord st).headD false; let claimBits := fstWord (sndWord st); let pf := sndWord (sndWord st)
  if !ok then st
  else
    let ysFlat := lfknYsW N S w M B D code wForm pBits (List.replicate idx false) pf
    let y0 := padWord B (sliceChunk ysFlat B 0); let y1 := padWord B (sliceChunk ysFlat B 1)
    let ok' := modAddBits B y0 y1 pBits == claimBits; let ri := modBits B (padWord B (wordOfFin (D + 7) rVal)) pBits
    let claim' := lagrangeEvalW B pBits D ysFlat ri
    pairWord [ok'] (pairWord claim' (pf ++ ri))

private def lfknRunFrom (N S w M B D : Nat) (code wForm pBits : Word) :
    ∀ (k : Nat), Nat → Word → (Fin k → Fin (2 ^ (D + 7))) → Word
  | 0, _, st, _ => st
  | k + 1, idx, st, rs =>
      lfknRunFrom N S w M B D code wForm pBits k (idx + 1)
        (lfknStepAt N S w M B D code wForm pBits st idx (rs 0)) (fun j => rs j.succ)

private theorem lfknRunFrom_false (N S w M B D : Nat) (code wForm pBits : Word) :
    ∀ (k idx : Nat) (claim' pref' : Word) (rs : Fin k → Fin (2 ^ (D + 7))),
      (fstWord (lfknRunFrom N S w M B D code wForm pBits k idx
        (pairWord [false] (pairWord claim' pref')) rs)).headD false = false
  | 0, _, _, _, _ => by simp [lfknRunFrom, fstWord_pairWord]
  | k + 1, idx, claim', pref', rs => by
      simp only [lfknRunFrom, lfknStepAt, fstWord_pairWord, List.headD_cons, Bool.not_false, ↓reduceIte]
      exact lfknRunFrom_false N S w M B D code wForm pBits k (idx + 1) claim' pref' (fun j => rs j.succ)

/-- Core LFKN soundness bound over `m` remaining rounds (`Fin m → Fin (2 ^ (D + 7))`): whenever
the current claim disagrees with the true partial sum `H_i(pref)`, at most
`m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1)` coin tuples cause the sum-check verifier to accept. -/
private theorem lfkn_soundness_card {v N S w M B D pVal : Nat} [Fact (Nat.Prime pVal)]
    (hB : 2 ≤ B) (hp3 : 3 ≤ pVal) (hDp : D < pVal) (hpLt : pVal < 2 ^ B)
    (hlo : 2 ^ (D + 6) < pVal) (hD1 : 1 ≤ D) (f : Formula v) (hDeg : arithDeg f ≤ D)
    (code : Word) :
    let pBits := wordOfNatLen B pVal; let wForm := SATCertificate.encodeFormula f
    ∀ (m : Nat) (hm : m ≤ v) (prefFlat : Word) (claim : ZMod pVal),
      prefFlat.length = (v - m) * B →
      (claim ≠ ∑ b : Fin (2 ^ m), arithEval f (lfknAssignStart (i := v - m)
        (fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal))
        (Equiv.cast (by rw [show v - (v - m) = m by omega]) b))) →
      let accepts : (Fin m → Fin (2 ^ (D + 7))) → Bool := fun rs =>
        let st := lfknRunFrom N S w M B D code wForm pBits m (v - m)
          (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) rs
        let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
        (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))
      (Finset.univ.filter fun rs : Fin m → Fin (2 ^ (D + 7)) => accepts rs = true).card ≤
        m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1) := by
  have hpLen : (wordOfNatLen B pVal).length = B := wordOfNatLen_length B pVal
  have hpNat : natOfWord (wordOfNatLen B pVal) = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLt]
  have hpPos : 0 < natOfWord (wordOfNatLen B pVal) := by rw [hpNat]; omega
  dsimp only; intro m
  induction m with
  | zero =>
      intro hm prefFlat claim hpfLen hneq
      have hnone : ∀ rs : Fin 0 → Fin (2 ^ (D + 7)),
          (let st := lfknRunFrom N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) 0 (v - 0)
             (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) rs
           let ev := evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) (sndWord (sndWord st))
           (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = false := by
        intro _; simp only [lfknRunFrom, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and]
        rw [evalFormulaModW_encodeFormula (by omega) (by omega) hpLt prefFlat f,
          fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and]
        have htrue : (∑ b : Fin (2 ^ 0), arithEval f (lfknAssignStart (i := v - 0)
            (fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal))
            (Equiv.cast (by rw [show v - (v - 0) = 0 by omega]) b))) =
            arithEval f (fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)) := by
          simp only [Nat.pow_zero]; rw [Fin.sum_univ_one]
          congr 1; funext j; simp [lfknAssignStart, j.isLt]
        rw [htrue] at hneq
        have hneW : wordOfNatLen B (arithEval f (fun j =>
            (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal))).val ≠
            wordOfNatLen B claim.val := fun heq => by
          have hn := congrArg natOfWord heq
          rw [natOfWord_wordOfNatLen, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLt),
            Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLt)] at hn
          exact hneq (ZMod.val_injective pVal hn.symm)
        exact beq_eq_false_iff_ne.mpr hneW
      have hfilt : (Finset.univ.filter fun rs : Fin 0 → Fin (2 ^ (D + 7)) =>
          (let st := lfknRunFrom N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) 0 (v - 0)
             (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) rs
           let ev := evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) (sndWord (sndWord st))
           (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = true) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun rs _ => by rw [hnone rs]; exact Bool.false_ne_true
      rw [hfilt]; simp
  | succ m ih =>
      intro hm prefFlat claim hpfLen hneq; set i := v - (m + 1)
      have hi : i < v := by omega
      have hi1 : i + 1 = v - m := by omega
      set pBits := wordOfNatLen B pVal; set wForm := SATCertificate.encodeFormula f
      set pref : Fin i → ZMod pVal :=
        fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)
      set ysFlat := lfknYsW N S w M B D code wForm pBits (List.replicate i false) prefFlat
      set y : Fin (D + 1) → ZMod pVal :=
        fun t => (natOfWord (padWord B (sliceChunk ysFlat B t.val)) : ZMod pVal)
      set P : Polynomial (ZMod pVal) := lagrangePoly pVal D y
      have hriMod : ∀ r0 : Fin (2 ^ (D + 7)),
          modBits B (padWord B (wordOfFin (D + 7) r0)) pBits =
            wordOfNatLen B (r0.val : ZMod pVal).val := by
        intro r0
        have hltB : D + 7 ≤ B := by
          by_contra hgt
          have hpow : 2 ^ B ≤ 2 ^ (D + 6) := Nat.pow_le_pow_right (by omega) (by omega); omega
        have hdiv := divModBits_spec (B := B) (a := padWord B (wordOfFin (D + 7) r0)) (m := pBits)
          (le_of_eq (padWord_length B _)) (le_of_eq hpLen) hpPos
        have hnatR : natOfWord (padWord B (wordOfFin (D + 7) r0)) = r0.val := by
          rw [natOfWord_padWord_eq (by rw [wordOfFin_length]; exact hltB), natOfWord_wordOfFin]
        have hinv := wordOfNatLen_natOfWord (modBits B (padWord B (wordOfFin (D + 7) r0)) pBits)
        rw [hdiv.2.1, hdiv.2.2.2, hnatR, hpNat, ← ZMod.val_natCast (n := pVal) r0.val] at hinv
        exact hinv.symm
      set y0 := padWord B (sliceChunk ysFlat B 0); set y1 := padWord B (sliceChunk ysFlat B 1)
      have haddSpec := modAddBits_spec (B := B) (a := y0) (b := y1) (m := pBits)
        (le_of_eq (padWord_length B _)) (le_of_eq (padWord_length B _)) (le_of_eq hpLen) hpPos
      have hsumP : P.eval 0 + P.eval 1 = y ⟨0, by omega⟩ + y ⟨1, by omega⟩ := by
        have h0 := eval_lagrangePoly_nat hDp y ⟨0, by omega⟩
        have h1 := eval_lagrangePoly_nat hDp y ⟨1, by omega⟩
        simpa using congrArg₂ (· + ·) h0 h1
      have haddEq : (modAddBits B y0 y1 pBits == wordOfNatLen B claim.val) =
          decide (P.eval 0 + P.eval 1 = claim) := by
        have hvalAdd : natOfWord (modAddBits B y0 y1 pBits) = (P.eval 0 + P.eval 1).val := by
          rw [haddSpec.2, hpNat, hsumP]
          have hcast : ((natOfWord y0 + natOfWord y1 : Nat) : ZMod pVal) = y ⟨0, by omega⟩ + y ⟨1, by omega⟩ := by
            rw [Nat.cast_add]
          rw [← hcast, ZMod.val_natCast]
        have hwordAdd : modAddBits B y0 y1 pBits = wordOfNatLen B (P.eval 0 + P.eval 1).val := by
          have hinv := wordOfNatLen_natOfWord (modAddBits B y0 y1 pBits)
          rw [haddSpec.1, hvalAdd] at hinv; exact hinv.symm
        rw [hwordAdd]
        by_cases he : P.eval 0 + P.eval 1 = claim
        · simp [he]
        · have hneW : wordOfNatLen B (P.eval 0 + P.eval 1).val ≠ wordOfNatLen B claim.val := fun h => by
            have hn := congrArg natOfWord h
            rw [natOfWord_wordOfNatLen, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLt),
              Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLt)] at hn
            exact he (ZMod.val_injective pVal hn)
          simp [he, beq_eq_false_iff_ne.mpr hneW]
      by_cases hcons : P.eval 0 + P.eval 1 = claim
      · have htrueSum : (sumPoly f i hi pref).eval 0 + (sumPoly f i hi pref).eval 1 =
            ∑ b : Fin (2 ^ (m + 1)), arithEval f (lfknAssignStart (i := i) pref
              (Equiv.cast (by rw [show v - i = m + 1 by omega]) b)) := by
          rw [sumPoly_zero_add_one f i hi pref]
          exact (Equiv.sum_comp (Equiv.cast (by rw [show v - i = m + 1 by omega])) _).symm
        have hPne : P ≠ sumPoly f i hi pref := by
          intro hEq; rw [hEq, htrueSum] at hcons; exact hneq hcons.symm
        set Q := P - sumPoly f i hi pref; have hQne : Q ≠ 0 := sub_ne_zero.mpr hPne
        have hQdeg : Q.natDegree ≤ D :=
          Nat.le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (natDegree_lagrangePoly_le pVal D y) (Nat.le_trans (natDegree_sumPoly_le f i hi pref) hDeg))
        let eSplit : (Fin (2 ^ (D + 7))) × (Fin m → Fin (2 ^ (D + 7))) ≃ (Fin (m + 1) → Fin (2 ^ (D + 7))) :=
          (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (2 ^ (D + 7))))
        rw [Finset.card_filter, ← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        have hperR : ∀ r0 : Fin (2 ^ (D + 7)),
            (∑ rest : Fin m → Fin (2 ^ (D + 7)),
              if (let st := lfknRunFrom N S w M B D code wForm pBits (m + 1) i
                    (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) (eSplit (r0, rest))
                  let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
                  (fstWord st).headD false && (fstWord ev).headD false &&
                    (sndWord ev == fstWord (sndWord st))) = true then 1 else 0) ≤
              if Q.eval (r0.val : ZMod pVal) = 0 then (2 ^ (D + 7)) ^ m
              else m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1) := by
          intro r0
          by_cases hroot : Q.eval (r0.val : ZMod pVal) = 0
          · simp only [hroot, ↓reduceIte]
            calc ∑ rest : Fin m → Fin (2 ^ (D + 7)), _ ≤ ∑ _rest : Fin m → Fin (2 ^ (D + 7)), 1 :=
                  Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = (2 ^ (D + 7)) ^ m := by simp
          · simp only [hroot, ↓reduceIte]
            set z : ZMod pVal := (r0.val : ZMod pVal); set ri := modBits B (padWord B (wordOfFin (D + 7) r0)) pBits
            have hriW : ri = wordOfNatLen B z.val := hriMod r0
            have hlag : lagrangeEvalW B pBits D ysFlat ri = wordOfNatLen B (P.eval z).val := by
              rw [hriW]; exact lagrangeEvalW_spec hB hp3 hDp hpLt ysFlat z
            have hpfNextLen : (prefFlat ++ ri).length = (v - m) * B := by
              rw [List.length_append, hpfLen, hriW, wordOfNatLen_length, ← hi1, Nat.succ_mul]
            have hprefEq : (fun j : Fin (v - m) =>
                (natOfWord (padWord B (sliceChunk (prefFlat ++ ri) B j.val)) : ZMod pVal)) =
                fun j : Fin (v - m) => if hlt : j.val < i then pref ⟨j.val, hlt⟩ else z := by
              funext j
              by_cases hlt : j.val < i
              · simp only [hlt, ↓reduceDIte]
                have hjb : (j.val + 1) * B = j.val * B + B := by ring
                have h1 : (j.val + 1) * B ≤ i * B := Nat.mul_le_mul_right B hlt
                have hsc : sliceChunk (prefFlat ++ ri) B j.val = sliceChunk prefFlat B j.val := by
                  unfold sliceChunk
                  rw [List.drop_append_of_le_length (by rw [hpfLen]; omega),
                    List.take_append_of_le_length (by rw [List.length_drop, hpfLen]; omega)]
                rw [hsc]
              · simp only [hlt, ↓reduceDIte]
                have heq : j.val = i := by omega
                have hsc : sliceChunk (prefFlat ++ ri) B j.val = ri := by
                  unfold sliceChunk
                  rw [heq, List.drop_append_of_le_length (by rw [hpfLen]), List.drop_eq_nil_of_le (by rw [hpfLen]),
                    List.nil_append, hriW, List.take_of_length_le (by rw [wordOfNatLen_length])]
                rw [hsc, hriW, show padWord B (wordOfNatLen B z.val) = wordOfNatLen B z.val by simp [padWord,
                  wordOfNatLen_length], natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt z) hpLt),
                  ZMod.natCast_zmod_val]
            have hsumNext : (sumPoly f i hi pref).eval z =
                ∑ b : Fin (2 ^ m), arithEval f (lfknAssignStart (i := v - m)
                  (fun j => (natOfWord (padWord B (sliceChunk (prefFlat ++ ri) B j.val)) : ZMod pVal))
                  (Equiv.cast (by rw [show v - (v - m) = m by omega]) b)) := by
              rw [eval_sumPoly, hprefEq]
              have heqSub : v - (i + 1) = m := by omega
              rw [← Equiv.sum_comp (Equiv.cast (by rw [heqSub]))]
              refine Finset.sum_congr rfl fun b _ => ?_
              congr 1; funext j
              by_cases hlt : j.val < i
              · simp [lfknAssign, lfknAssignStart, hlt, show j.val < v - m by omega]
              · by_cases heq : j.val = i
                · unfold lfknAssign lfknAssignStart
                  simp only [↓reduceDIte, heq, ↓reduceIte, show i < v - m by omega, show ¬ i < i by omega]
                · have hge : ¬ j.val < v - m := by omega
                  simp only [lfknAssign, lfknAssignStart, hlt, heq, hge, ↓reduceDIte, ↓reduceIte]
                  rw [wordOfFin_cast (by omega : m = v - (v - m)), wordOfFin_cast (by omega : m = v - (i + 1))]
                  simp [hi1]
            have hneqNext : P.eval z ≠ ∑ b : Fin (2 ^ m), arithEval f (lfknAssignStart (i := v - m)
                (fun j => (natOfWord (padWord B (sliceChunk (prefFlat ++ ri) B j.val)) : ZMod pVal))
                (Equiv.cast (by rw [show v - (v - m) = m by omega]) b)) := by
              rw [← hsumNext]; exact sub_ne_zero.mp (by simpa [Q, Polynomial.eval_sub] using hroot)
            have hih := ih (by omega) (prefFlat ++ ri) (P.eval z) hpfNextLen hneqNext
            rw [Finset.card_filter] at hih
            have hstep1 : lfknStepAt N S w M B D code wForm pBits
                (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) i r0 =
                pairWord [true] (pairWord (wordOfNatLen B (P.eval z).val) (prefFlat ++ ri)) := by
              unfold lfknStepAt
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              change pairWord [modAddBits B y0 y1 pBits == wordOfNatLen B claim.val]
                (pairWord (lagrangeEvalW B pBits D ysFlat ri) (prefFlat ++ ri)) = _
              rw [haddEq, decide_eq_true hcons, hlag]
            refine Nat.le_trans (le_of_eq (Finset.sum_congr rfl fun rest _ => ?_)) hih
            simp only [lfknRunFrom, eSplit, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, hstep1, hi1]
        have htot := Finset.sum_le_sum (s := Finset.univ) fun r0 _ => hperR r0
        refine Nat.le_trans htot ?_
        have hsplitSum : (∑ r0 : Fin (2 ^ (D + 7)),
            if Q.eval (r0.val : ZMod pVal) = 0 then (2 ^ (D + 7)) ^ m
            else m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1)) ≤
            (Finset.univ.filter fun r0 : Fin (2 ^ (D + 7)) => Q.eval (r0.val : ZMod pVal) = 0).card *
              (2 ^ (D + 7)) ^ m +
            2 ^ (D + 7) * (m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1)) := by
          have h1 : ∀ r0 : Fin (2 ^ (D + 7)),
              (if Q.eval (r0.val : ZMod pVal) = 0 then (2 ^ (D + 7)) ^ m
               else m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1)) ≤
              (if Q.eval (r0.val : ZMod pVal) = 0 then (2 ^ (D + 7)) ^ m else 0) +
              m * (2 * D) * (2 ^ (D + 7)) ^ (m - 1) := fun r0 => by split_ifs <;> omega
          refine Nat.le_trans (Finset.sum_le_sum fun r0 _ => h1 r0) ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        refine Nat.le_trans hsplitSum ?_
        have hroots := lfkn_roots_fin_card_le hlo hQne hQdeg
        have hterm1 := Nat.mul_le_mul_right ((2 ^ (D + 7)) ^ m) hroots
        cases m with
        | zero => simp at hterm1 ⊢; exact hterm1
        | succ m' =>
            have hpow : 2 ^ (D + 7) * (2 ^ (D + 7)) ^ m' = (2 ^ (D + 7)) ^ (m' + 1) := by ring
            have hterm2 : 2 ^ (D + 7) * ((m' + 1) * (2 * D) * (2 ^ (D + 7)) ^ m') =
                (m' + 1) * (2 * D) * (2 ^ (D + 7)) ^ (m' + 1) := by
              calc 2 ^ (D + 7) * ((m' + 1) * (2 * D) * (2 ^ (D + 7)) ^ m')
                  = (m' + 1) * (2 * D) * (2 ^ (D + 7) * (2 ^ (D + 7)) ^ m') := by ring
                _ = (m' + 1) * (2 * D) * (2 ^ (D + 7)) ^ (m' + 1) := by rw [hpow]
            simp only [Nat.add_sub_cancel] at hterm1 hterm2 ⊢
            nlinarith
      · have hnone : ∀ rs : Fin (m + 1) → Fin (2 ^ (D + 7)),
            (let st := lfknRunFrom N S w M B D code wForm pBits (m + 1) i
               (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) rs
             let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
             (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = false := by
          intro rs
          have hstep1 : lfknStepAt N S w M B D code wForm pBits
              (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) i (rs 0) =
              pairWord [false] (pairWord
                (lagrangeEvalW B pBits D ysFlat (modBits B (padWord B (wordOfFin (D + 7) (rs 0))) pBits))
                (prefFlat ++ modBits B (padWord B (wordOfFin (D + 7) (rs 0))) pBits)) := by
            unfold lfknStepAt
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            change pairWord [modAddBits B y0 y1 pBits == wordOfNatLen B claim.val] _ = _
            rw [haddEq, decide_eq_false hcons]
          dsimp only; rw [lfknRunFrom, hstep1, lfknRunFrom_false]; rfl
        have hfilt : (Finset.univ.filter fun rs : Fin (m + 1) → Fin (2 ^ (D + 7)) =>
            (let st := lfknRunFrom N S w M B D code wForm pBits (m + 1) i
               (pairWord [true] (pairWord (wordOfNatLen B claim.val) prefFlat)) rs
             let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
             (fstWord st).headD false && (fstWord ev).headD false &&
               (sndWord ev == fstWord (sndWord st))) = true) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun rs _ => by rw [hnone rs]; exact Bool.false_ne_true
        rw [hfilt]; simp

/-- Standalone completeness helper for `lfknRunRounds`: given an unsatisfiable formula `f : Formula v`,
a valid prime `pVal` with `2^(D+6) < pVal < 2^B`, and an exact `#SAT` partial-sum threshold circuit
`code`, running `v` rounds of `lfknRunRounds` on any coin string `coins` produces an accepting final
state matching `evalFormulaModW`. -/
private theorem lfkn_completeness_rounds {v N S w M B D dMax pVal : Nat} [Fact (Nat.Prime pVal)]
    (hB : 2 ≤ B) (hp3 : 3 ≤ pVal) (hDp : D < pVal) (hpLtB : pVal < 2 ^ B)
    (hpLo : 2 ^ (D + 6) < pVal) (hDle : D ≤ dMax) (hvLeD : v ≤ D) (hMge : dMax + B ≤ M)
    (f : Formula v) (hDegLeD : arithDeg f ≤ D) (hunsat : ¬ Satisfiable f)
    (code wForm pBits : Word)
    (hwForm : wForm = SATCertificate.encodeFormula f) (hpBits : pBits = wordOfNatLen B pVal)
    (hcodeSpec : ∀ q : Word, q.length = N → evalCircuitRaw N S w code q = lfknPartialSumThresh q)
    (hQueryLeN : ∀ (wForm pBits iU prefFlat zBits cand : Word),
      wForm.length ≤ dMax → pBits.length = B → iU.length ≤ dMax →
      prefFlat.length ≤ dMax * B → zBits.length = B → cand.length = M →
      (lfknQuery [] wForm pBits iU prefFlat zBits cand).length ≤ N)
    (hDlen : wForm.length = D) (coins : Word) :
    let st := lfknRunRounds N S w M B D v code wForm pBits coins
    let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
    ((fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = true := by
  subst hwForm; subst hpBits; dsimp only; set wForm := SATCertificate.encodeFormula f
  set pBits := wordOfNatLen B pVal
  have hpBitsLen : pBits.length = B := wordOfNatLen_length B pVal
  have hpNat : natOfWord pBits = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLtB]
  have hpPos : 0 < natOfWord pBits := by rw [hpNat]; omega
  have hvEq : (fstWord (sndWord (parseUnaryW wForm))).length = v := by
    rw [show wForm = SATCertificate.encodeFormula f from rfl, SATCertificate.encodeFormula,
      parseUnaryW_append, sndWord_pairWord, fstWord_pairWord, unaryWord_length]
  have h2vLtP : 2 ^ v < pVal :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : v ≤ D + 6)) hpLo
  have hzeroSum : ∑ b : Fin (2 ^ v), arithEval f (lfknAssignStart (p := pVal) (i := 0) Fin.elim0 b) = 0 :=
    (sharpSat_zmod_zero_iff h2vLtP f).mpr hunsat
  have hroundInv : ∀ k (hk : k ≤ v),
      let st := (List.range k).foldl (lfknRoundStep N S w M B D code wForm pBits coins)
        (pairWord [true] (pairWord (List.replicate B false) []))
      ∃ prefFlat : Word,
        prefFlat.length = k * B ∧
        let pref : Fin k → ZMod pVal :=
          fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)
        let Hk : ZMod pVal := ∑ b : Fin (2 ^ (v - k)), arithEval f (lfknAssignStart pref b)
        st = pairWord [true] (pairWord (wordOfNatLen B Hk.val) prefFlat) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨[], by simp, ?_⟩
        dsimp only
        have h0B : List.replicate B false = wordOfNatLen B 0 := by
          have h := wordOfNatLen_natOfWord (List.replicate B false)
          simpa [natOfWord_replicate_false] using h.symm
        have hH0 : (∑ b : Fin (2 ^ (v - 0)), arithEval f (lfknAssignStart (p := pVal)
            (fun j : Fin 0 => (natOfWord (padWord B (sliceChunk [] B j.val)) : ZMod pVal)) b)) = 0 := by
          convert hzeroSum using 2 with b
          exact congrArg (arithEval f) (congrArg (fun g => lfknAssignStart g b) (Subsingleton.elim _ _))
        simp only [List.range_zero, List.foldl_nil, hH0, ZMod.val_zero, h0B]
    | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨prefFlat, hpfLen, hstEq⟩
        set pref : Fin k → ZMod pVal :=
          fun j => (natOfWord (padWord B (sliceChunk prefFlat B j.val)) : ZMod pVal)
        set Hk : ZMod pVal := ∑ b : Fin (2 ^ (v - k)), arithEval f (lfknAssignStart pref b)
        dsimp only at hstEq ⊢
        rw [List.range_succ, List.foldl_append, hstEq, List.foldl_cons, List.foldl_nil]
        simp only [lfknRoundStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hysSpec : ∀ t : Fin (D + 1),
            (natOfWord (padWord B (sliceChunk
              (lfknYsW N S w M B D code wForm pBits (List.replicate k false) prefFlat) B t.val)) : ZMod pVal) =
            (sumPoly f k hk pref).eval (t.val : ZMod pVal) := by
          intro t
          have hfoldYs : ∀ m ≤ D + 1,
              (List.range m).foldl (lfknYsStep N S w M B code wForm pBits (List.replicate k false) prefFlat)
                (pairWord [] (List.replicate B false)) =
              pairWord
                ((List.range m).foldl (fun acc (s : Nat) =>
                  acc ++ wordOfNatLen B ((sumPoly f k hk pref).eval (s : ZMod pVal)).val) [])
                (wordOfNatLen B m) := by
            intro m hm
            induction m with
            | zero =>
                have h0B : List.replicate B false = wordOfNatLen B 0 := by
                  have h := wordOfNatLen_natOfWord (List.replicate B false)
                  simpa [natOfWord_replicate_false] using h.symm
                simp [h0B]
            | succ m ihm =>
                rw [List.range_succ, List.foldl_append, List.foldl_append, ihm (by omega),
                  List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
                simp only [lfknYsStep, fstWord_pairWord, sndWord_pairWord]
                have hmLtP : m < pVal := by omega
                have hmVal : (m : ZMod pVal).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmLtP]
                have h1Val : natOfWord (padWord B [true]) = 1 := by
                  rw [natOfWord_padWord_eq (by simp; omega)]; rfl
                have haddM : addBits (wordOfNatLen B m) (padWord B [true]) = wordOfNatLen B (m + 1) := by
                  have hlen := addBits_length (a := wordOfNatLen B m) (b := padWord B [true])
                    (by rw [wordOfNatLen_length, padWord_length])
                  have hnat := natOfWord_addBits (a := wordOfNatLen B m) (b := padWord B [true])
                    (by rw [wordOfNatLen_length, padWord_length])
                  rw [wordOfNatLen_length] at hlen hnat
                  rw [natOfWord_wordOfNatLen, h1Val, Nat.mod_eq_of_lt (show m < 2 ^ B by omega),
                    Nat.mod_eq_of_lt (show m + 1 < 2 ^ B by omega)] at hnat
                  have hinv := wordOfNatLen_natOfWord (addBits (wordOfNatLen B m) (padWord B [true]))
                  rw [hlen, hnat] at hinv; exact hinv.symm
                have hpfLe : prefFlat.length ≤ dMax * B := by
                  rw [hpfLen]; exact Nat.mul_le_mul_right B (by omega)
                have hsumLtM : lfknPartialSumNat (lfknQuery [] wForm pBits (List.replicate k false)
                    prefFlat (wordOfNatLen B m) []) < 2 ^ M := by
                  have h1 : lfknPartialSumNat (lfknQuery [] wForm pBits (List.replicate k false)
                      prefFlat (wordOfNatLen B m) []) ≤ ∑ _b : Fin (2 ^ (v - (k + 1))), (2 ^ B - 1) := by
                    rw [lfknPartialSumNat_eq_of_fields _ _ _ _ _ v k hvEq (by simp) [] []]
                    refine Finset.sum_le_sum fun b _ => ?_
                    dsimp only; split_ifs
                    · have hl : ∀ vals, (sndWord (evalFormulaModW wForm pBits vals)).length = B := fun vals => by
                        simp [evalFormulaModW, sndWord_pairWord, padWord_length, hpBitsLen]
                      have hleB : ∀ vals, natOfWord (sndWord (evalFormulaModW wForm pBits vals)) ≤ 2 ^ B - 1 :=
                        fun vals => Nat.le_sub_one_of_lt (by rw [← hl vals]; exact natOfWord_lt _)
                      exact hleB _
                    · exact Nat.zero_le _
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
                  have hpow : 2 ^ (v - (k + 1)) * 2 ^ B ≤ 2 ^ M := by
                    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
                  have hposB : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
                  have hposS : 1 ≤ 2 ^ (v - (k + 1)) := Nat.one_le_pow _ _ (by omega)
                  have hsub : 2 ^ (v - (k + 1)) * (2 ^ B - 1) + 2 ^ (v - (k + 1)) =
                      2 ^ (v - (k + 1)) * 2 ^ B := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel hposB]
                  omega
                have hbs := lfknBinSearchW_spec hcodeSpec
                  (fun cand hcLen => hQueryLeN wForm pBits (List.replicate k false) prefFlat
                    (wordOfNatLen B m) cand (by rw [hDlen]; exact hDle) hpBitsLen (by simp; omega) hpfLe
                    (wordOfNatLen_length B m) hcLen) hsumLtM
                have hmodSpec := divModBits_spec (B := M)
                  (a := lfknBinSearchW N S w M code wForm pBits (List.replicate k false)
                    prefFlat (wordOfNatLen B m))
                  (m := pBits) (le_of_eq hbs.1) (by rw [hpBitsLen]; omega) hpPos
                have hsumMod : lfknPartialSumNat (lfknQuery [] wForm pBits (List.replicate k false)
                    prefFlat (wordOfNatLen B m) []) % pVal =
                    ((sumPoly f k hk pref).eval (m : ZMod pVal)).val := by
                  rw [lfknPartialSumNat_eq_of_iU wForm pBits (List.replicate k false) (unaryWord k)
                    prefFlat (wordOfNatLen B m) [] (by simp [unaryWord_length])]
                  have h := lfknPartialSumNat_mod_eq_eval_sumPoly (by omega) (by omega) hpLtB f hk []
                    prefFlat [] (m : ZMod pVal)
                  dsimp only at h
                  rw [hmVal] at h
                  exact h
                have hytVal : natOfWord (padWord B (modBits M
                    (lfknBinSearchW N S w M code wForm pBits (List.replicate k false) prefFlat (wordOfNatLen B m))
                    pBits)) = ((sumPoly f k hk pref).eval (m : ZMod pVal)).val := by
                  rw [natOfWord_padWord, hmodSpec.2.2.2, hbs.2, hpNat, hsumMod,
                    Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLtB)]
                have hytEq : padWord B (modBits M
                    (lfknBinSearchW N S w M code wForm pBits (List.replicate k false) prefFlat (wordOfNatLen B m))
                    pBits) = wordOfNatLen B ((sumPoly f k hk pref).eval (m : ZMod pVal)).val := by
                  have hinv := wordOfNatLen_natOfWord (padWord B (modBits M
                    (lfknBinSearchW N S w M code wForm pBits (List.replicate k false) prefFlat (wordOfNatLen B m))
                    pBits))
                  rw [padWord_length, hytVal] at hinv; exact hinv.symm
                rw [hytEq, haddM]
          have hysEq := hfoldYs (D + 1) le_rfl; unfold lfknYsW
          rw [hysEq, fstWord_pairWord, sliceChunk_foldl_append_chunks B
            (fun s : Nat => wordOfNatLen B ((sumPoly f k hk pref).eval (s : ZMod pVal)).val)
            (fun _ => wordOfNatLen_length B _) (D + 1) t.val t.isLt]
          rw [show padWord B (wordOfNatLen B ((sumPoly f k hk pref).eval (t.val : ZMod pVal)).val) =
              wordOfNatLen B ((sumPoly f k hk pref).eval (t.val : ZMod pVal)).val by
                simp [padWord, wordOfNatLen_length],
            natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt _) hpLtB),
            ZMod.natCast_zmod_val]
        have hD1 : 1 ≤ D := by omega
        set ysFlat := lfknYsW N S w M B D code wForm pBits (List.replicate k false) prefFlat
        have hy0Val : (natOfWord (padWord B (sliceChunk ysFlat B 0)) : ZMod pVal) =
            (sumPoly f k hk pref).eval 0 := by simpa using hysSpec ⟨0, by omega⟩
        have hy1Val : (natOfWord (padWord B (sliceChunk ysFlat B 1)) : ZMod pVal) =
            (sumPoly f k hk pref).eval 1 := by simpa using hysSpec ⟨1, by omega⟩
        have haddSpec := modAddBits_spec (B := B)
          (a := padWord B (sliceChunk ysFlat B 0)) (b := padWord B (sliceChunk ysFlat B 1))
          (m := pBits) (le_of_eq (padWord_length B _)) (le_of_eq (padWord_length B _))
          (le_of_eq hpBitsLen) hpPos
        have hokEq : (modAddBits B (padWord B (sliceChunk ysFlat B 0))
            (padWord B (sliceChunk ysFlat B 1)) pBits == wordOfNatLen B Hk.val) = true := by
          have hvAdd : natOfWord (modAddBits B (padWord B (sliceChunk ysFlat B 0))
              (padWord B (sliceChunk ysFlat B 1)) pBits) = Hk.val := by
            rw [haddSpec.2, hpNat]
            have hcast : ((natOfWord (padWord B (sliceChunk ysFlat B 0)) +
                natOfWord (padWord B (sliceChunk ysFlat B 1)) : Nat) : ZMod pVal) = Hk := by
              rw [Nat.cast_add, hy0Val, hy1Val, sumPoly_zero_add_one f k hk pref]
            rw [← hcast, ZMod.val_natCast]
          have hinv := wordOfNatLen_natOfWord (modAddBits B (padWord B (sliceChunk ysFlat B 0))
            (padWord B (sliceChunk ysFlat B 1)) pBits)
          rw [haddSpec.1, hvAdd] at hinv
          simp [hinv.symm]
        set ri := modBits B (padWord B (List.take (D + 7) (sliceChunk coins B k))) pBits
        have hriDiv := divModBits_spec (B := B)
          (a := padWord B (List.take (D + 7) (sliceChunk coins B k))) (m := pBits)
          (le_of_eq (padWord_length B _)) (le_of_eq hpBitsLen) hpPos
        set rZ : ZMod pVal := (natOfWord (padWord B (List.take (D + 7) (sliceChunk coins B k))) : ZMod pVal)
        have hriW : ri = wordOfNatLen B rZ.val := by
          have hinv := wordOfNatLen_natOfWord ri
          rw [hriDiv.2.1, hriDiv.2.2.2, hpNat, ← ZMod.val_natCast (n := pVal)] at hinv
          exact hinv.symm
        have hlagPolyEq : lagrangePoly pVal D
            (fun t : Fin (D + 1) => (natOfWord (padWord B (sliceChunk ysFlat B t.val)) : ZMod pVal)) =
            sumPoly f k hk pref :=
          lagrangePoly_eq_of_natDegree_le hDp (Nat.le_trans (natDegree_sumPoly_le f k hk pref) hDegLeD)
            _ (fun t => (hysSpec t).symm)
        have hlagEval : lagrangeEvalW B pBits D ysFlat ri =
            wordOfNatLen B ((sumPoly f k hk pref).eval rZ).val := by
          rw [hriW, lagrangeEvalW_spec hB hp3 hDp hpLtB ysFlat rZ, hlagPolyEq]
        have hpfNextLen : (prefFlat ++ ri).length = (k + 1) * B := by
          rw [List.length_append, hpfLen, hriW, wordOfNatLen_length]; ring
        refine ⟨prefFlat ++ ri, hpfNextLen, ?_⟩
        have hHnext : (sumPoly f k hk pref).eval rZ =
            ∑ b : Fin (2 ^ (v - (k + 1))), arithEval f (lfknAssignStart (p := pVal)
              (fun j : Fin (k + 1) =>
                (natOfWord (padWord B (sliceChunk (prefFlat ++ ri) B j.val)) : ZMod pVal)) b) := by
          rw [eval_sumPoly]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; funext j
          by_cases hlt : j.val < k
          · have hjb : (j.val + 1) * B = j.val * B + B := by ring
            have h1 : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B hlt
            have hsc : sliceChunk (prefFlat ++ ri) B j.val = sliceChunk prefFlat B j.val := by
              unfold sliceChunk
              rw [List.drop_append_of_le_length (by rw [hpfLen]; omega),
                List.take_append_of_le_length (by rw [List.length_drop, hpfLen]; omega)]
            simp [lfknAssign, lfknAssignStart, hlt, show j.val < k + 1 by omega, hsc, pref]
          · by_cases heq : j.val = k
            · have hsc : sliceChunk (prefFlat ++ ri) B j.val = ri := by
                unfold sliceChunk
                rw [heq, List.drop_append_of_le_length (by rw [hpfLen]), List.drop_eq_nil_of_le (by rw [hpfLen]),
                  List.nil_append, hriW, List.take_of_length_le (by rw [wordOfNatLen_length])]
              unfold lfknAssign lfknAssignStart
              simp only [↓reduceDIte, heq, ↓reduceIte, show k < k + 1 by omega, show ¬ k < k by omega]
              rw [← heq, hsc, hriW, show padWord B (wordOfNatLen B rZ.val) = wordOfNatLen B rZ.val by simp [padWord,
                wordOfNatLen_length], natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt rZ) hpLtB),
                ZMod.natCast_zmod_val]
            · simp [lfknAssign, lfknAssignStart, hlt, heq, show ¬ j.val < k + 1 by omega]
        rw [hokEq, hlagEval, hHnext]
  rcases hroundInv v le_rfl with ⟨prefFinal, _, hstFinal⟩
  dsimp only at hstFinal
  unfold lfknRunRounds
  rw [hstFinal, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, fstWord_pairWord, List.headD_cons,
    Bool.true_and, show wForm = SATCertificate.encodeFormula f from rfl, show pBits = wordOfNatLen B pVal from rfl,
    evalFormulaModW_encodeFormula (by omega) (by omega) hpLtB prefFinal f, fstWord_pairWord, sndWord_pairWord,
    List.headD_cons, Bool.true_and]
  have hHv : (∑ b : Fin (2 ^ (v - v)), arithEval f (lfknAssignStart (p := pVal)
      (fun j : Fin v => (natOfWord (padWord B (sliceChunk prefFinal B j.val)) : ZMod pVal)) b)) =
      arithEval f (fun j : Fin v => (natOfWord (padWord B (sliceChunk prefFinal B j.val)) : ZMod pVal)) := by
    have h0 : 2 ^ (v - v) = 1 := by simp
    rw [← Equiv.sum_comp (Equiv.cast (by rw [h0])), Fin.sum_univ_one]
    congr 1; funext j; simp [lfknAssignStart, j.isLt]
  rw [hHv]; simp

/-- Concrete polynomial-time `MA` verifier parameterized by polynomial budgets and Cook–Levin
reduction `fRed` for `vino05_pp_in_ppoly_implies_sigma2_in_ma`. -/
private def lfknMaVerifier (m₁ bP mBinP nQP sQP wQP certLenP : PolyExpr)
    (fRed : Word → Word) : Lang := fun xyc =>
  let x := fstWord xyc; let yc := sndWord xyc; let y := fstWord yc; let c := sndWord yc
  let n := x.length; let uLen := m₁.eval n; let B := bP.eval n; let M := mBinP.eval n
  let N := nQP.eval n; let S := sQP.eval n; let w := wQP.eval n
  let cLen := certLenP.eval n; let u := List.take uLen y
  let pBits := padWord B (List.take B (List.drop uLen y)); let cert := List.take cLen (List.drop (uLen + B) y)
  let code := List.drop (uLen + B + cLen) y; let wForm := fRed (pairWord x u)
  let D := wForm.length; let v := (fstWord (sndWord (parseUnaryW wForm))).length
  let valid0 := (fstWord (evalFormulaModW wForm pBits [])).headD false
  if !valid0 then true
  else
    let powLo := padWord B (List.replicate (D + 6) false ++ [true])
    let powHi := padWord B (List.replicate (D + 7) false ++ [true])
    let pOk := prattCertValid B cert pBits && ltBits powLo pBits && leBits pBits powHi
    if !pOk then false
    else
      let st := lfknRunRounds N S w M B D v code wForm pBits c
      let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
      (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))

private theorem lfknMaVerifier_inP (m₁ bP mBinP nQP sQP wQP certLenP : PolyExpr)
    {fRed : Word → Word} (hfRed : CorePolyTimeFn fRed) :
    InP (lfknMaVerifier m₁ bP mBinP nQP sQP wQP certLenP fRed) := by
  have hx := core_fst; have hyc := core_snd; have hy := core_fst_of hyc; have hc := core_snd_of hyc
  have huU := core_comp (core_polyExpr_unary m₁) hx; have hbU := core_comp (core_polyExpr_unary bP) hx
  have hmU := core_comp (core_polyExpr_unary mBinP) hx; have hnU := core_comp (core_polyExpr_unary nQP) hx
  have hsU := core_comp (core_polyExpr_unary sQP) hx; have hwU := core_comp (core_polyExpr_unary wQP) hx
  have hcLenU := core_comp (core_polyExpr_unary certLenP) hx; have hu := core_takeLen hy huU
  have hpBits := core_padWord hbU (core_takeLen (core_dropLen hy huU) hbU); have huB := core_append huU hbU
  have hcert := core_takeLen (core_dropLen hy huB) hcLenU; have hcode := core_dropLen hy (core_append huB hcLenU)
  have hwForm := core_comp hfRed (core_pair hx hu); have hvU := core_fst_of (core_snd_of (core_parseUnaryW hwForm))
  have hvalid0 := core_headDefFalse (core_fst_of (core_evalFormulaModW hwForm hpBits (core_const [])))
  have hpowLo := core_padWord hbU (core_append
    (core_padWord (core_append hwForm (core_const (List.replicate 6 false))) (core_const []))
    (core_const [true]))
  have hpowHi := core_padWord hbU (core_append
    (core_padWord (core_append hwForm (core_const (List.replicate 7 false))) (core_const []))
    (core_const [true]))
  have hpOk := core_andBool (core_andBool (core_prattCertValid hbU hcert hpBits)
    (core_ltBits hpowLo hpBits)) (core_leBits hpBits hpowHi)
  have hst := core_lfknRunRounds hnU hsU hwU hmU hcode hwForm hpBits hwForm hvU hc
  have hev := core_evalFormulaModW hwForm hpBits (core_snd_of (core_snd_of hst))
  have hfin := core_andBool (core_andBool (core_headDefFalse (core_fst_of hst))
    (core_headDefFalse (core_fst_of hev))) (core_eqBool (core_snd_of hev) (core_fst_of (core_snd_of hst)))
  have hfull := core_iteBool (core_notBool hvalid0) (core_const [true])
    (core_iteBool (core_notBool hpOk) (core_const [false]) hfin)
  change CorePolyTimeFn (fun xyc => [lfknMaVerifier m₁ bP mBinP nQP sQP wQP certLenP fRed xyc])
  exact hfull.of_eq fun xyc => by
    have hpad0 : ∀ k : Nat, padWord k [] = List.replicate k false := fun k => by simp [padWord]
    simp only [lfknMaVerifier, hpad0, unaryWord_length, padWord_length, List.length_append, List.length_replicate]
    split_ifs <;> rfl

/-- **Flagship Theorem 3 (`PP ⊆ P/poly → Σ₂^P ⊆ MA`)**: if every language in `PP` has
polynomial-size Boolean circuits, then every `Σ₂^P` language lies in `MA` via Cook–Levin
reduction, binary search on the `PP` partial-sum threshold circuit, Pratt primality
verification, and the LFKN sum-check protocol over `ZMod p`. -/
theorem vino05_pp_in_ppoly_implies_sigma2_in_ma
    (hPP : ∀ L' : Lang, InPP L' → InPPoly L') {L : Lang} (hL : InSigma2 L) :
    InMA L := by
  classical
  rcases hL with ⟨m₁, m₂, V, hV, hSpec⟩
  rcases hPP lfknPartialSumThresh lfknPartialSumThresh_inPP with ⟨kC, N₀, hCfam⟩
  -- Define inner NP language `L_bad (pairWord x u) ↔ ∃ v, v.length = m₂.eval x.length ∧ V(x, (u, v)) = false`
  let L_bad : Lang := fun z =>
    decide (∃ v : Word, v.length = m₂.eval (fstWord z).length ∧
      V (pairWord (fstWord z) (pairWord (sndWord z) v)) = false)
  have hLbad_NP : InNP L_bad := by
    let V_bad : Lang := fun zw =>
      let z := fstWord zw; let w := sndWord zw; let v := List.take (m₂.eval (fstWord z).length) w
      !V (pairWord (fstWord z) (pairWord (sndWord z) v))
    have hVbad : InP V_bad := by
      have hz := core_fst; have hw := core_snd; have hx := core_fst_of hz; have hu := core_snd_of hz
      have hv := core_takeLen hw (core_comp (core_polyExpr_unary m₂) hx)
      have hvEval := core_comp hV (core_pair hx (core_pair hu hv))
      exact (core_notBool hvEval).of_eq fun zw => by
        simp [V_bad, unaryWord_length]
    refine ⟨m₂, V_bad, hVbad, fun z => ?_⟩
    have hle : (fstWord z).length ≤ z.length := fstWord_length_le z
    have hmono : m₂.eval (fstWord z).length ≤ m₂.eval z.length := m₂.eval_mono hle
    simp only [L_bad, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hvLen, hvF⟩
      refine ⟨v ++ List.replicate (m₂.eval z.length - v.length) false, by simp; omega, ?_⟩
      simp only [V_bad, fstWord_pairWord, sndWord_pairWord]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hvF]; rfl
    · rintro ⟨w, hwLen, hwT⟩
      simp only [V_bad, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true'] at hwT
      refine ⟨List.take (m₂.eval (fstWord z).length) w, by rw [List.length_take]; omega, hwT⟩
  rcases PNP.PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction (inNP_implies_inBM_NP hLbad_NP) with
    ⟨fRed, hfRed, hfSpec⟩
  rcases core_length_bound hfRed with ⟨cR, kR, hR⟩
  -- Polynomial parameter budgets in `n = x.length`
  let zLenP : PolyExpr := PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) PolyExpr.var)
    (PolyExpr.add (PolyExpr.const 1) m₁)
  let dMaxP : PolyExpr := PolyExpr.add (PolyExpr.const 2)
    (PolyExpr.mul (PolyExpr.const cR) ((PolyExpr.add zLenP (PolyExpr.const 1)).pow kR))
  let bP : PolyExpr := PolyExpr.add dMaxP (PolyExpr.const 8); let mBinP : PolyExpr := PolyExpr.add dMaxP bP
  let nQP : PolyExpr := PolyExpr.add (PolyExpr.const (N₀ + 20))
    (PolyExpr.add (PolyExpr.mul (PolyExpr.const 6) (PolyExpr.mul dMaxP bP))
      (PolyExpr.mul (PolyExpr.const 20) bP))
  let sQP : PolyExpr := (PolyExpr.add nQP (PolyExpr.const 2)).pow kC
  let wQP : PolyExpr := PolyExpr.add nQP (PolyExpr.add sQP (PolyExpr.const 3))
  let certLenP : PolyExpr := PolyExpr.mul (PolyExpr.mul (PolyExpr.const 2) bP)
    (PolyExpr.mul (PolyExpr.add bP (PolyExpr.const 2)) bP)
  let codeLenP : PolyExpr := PolyExpr.mul (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) sQP)
    (PolyExpr.const 1)) wQP
  let witP : PolyExpr := PolyExpr.add m₁ (PolyExpr.add bP (PolyExpr.add certLenP codeLenP))
  let coinP : PolyExpr := PolyExpr.mul dMaxP bP
  let V_ma : Lang := lfknMaVerifier m₁ bP mBinP nQP sQP wQP certLenP fRed
  have hVma : InP V_ma := lfknMaVerifier_inP m₁ bP mBinP nQP sQP wQP certLenP hfRed
  refine ⟨witP, coinP, V_ma, hVma, fun x => ?_⟩
  set n := x.length; set uLen := m₁.eval n; set dMax := dMaxP.eval n; set B := bP.eval n; set M := mBinP.eval n
  set N := nQP.eval n; set S := sQP.eval n; set w := wQP.eval n; set cLen := certLenP.eval n
  set codeLen := codeLenP.eval n
  have hdMaxGe : 2 ≤ dMax := by simp [dMax, dMaxP, PolyExpr.eval]
  have hBDef : B = dMax + 8 := by simp [B, bP, dMax, PolyExpr.eval]
  have hMDef : M = dMax + B := by simp [M, mBinP, dMax, B, PolyExpr.eval]
  have hNDef : N = N₀ + 20 + (6 * (dMax * B) + 20 * B) := by simp [N, nQP, dMax, B, PolyExpr.eval]
  have hSDef : S = (N + 2) ^ kC := by simp [S, sQP, N, PolyExpr.eval]
  have hwDef : w = N + (S + 3) := by simp [w, wQP, N, S, PolyExpr.eval]
  have hcLenDef : cLen = 2 * B * ((B + 2) * B) := by simp [cLen, certLenP, B, PolyExpr.eval]
  have hcodeLenDef : codeLen = (2 * S + 1) * w := by simp [codeLen, codeLenP, S, w, PolyExpr.eval]
  have hwitDef : witP.eval n = uLen + (B + (cLen + codeLen)) := by
    simp [witP, uLen, B, cLen, codeLen, PolyExpr.eval]
  have hcoinDef : coinP.eval n = dMax * B := by simp [coinP, dMax, B, PolyExpr.eval]
  have hfRedBound : ∀ u : Word, u.length = uLen → (fRed (pairWord x u)).length ≤ dMax := by
    intro u hu; have h1 := hR (pairWord x u)
    have hz : (pairWord x u).length = zLenP.eval n := by
      simp [zLenP, PolyExpr.eval, pairWord_length, n, uLen, hu]; omega
    rw [hz] at h1
    have hdDef : dMax = 2 + cR * (zLenP.eval n + 1) ^ kR := by simp [dMax, dMaxP, PolyExpr.eval]
    omega
  -- Helper unpacking `y` when `y = u ++ pBits ++ cert ++ code`
  have hsplitY : ∀ (u pBits cert code : Word),
      u.length = uLen → pBits.length = B → cert.length = cLen → code.length = codeLen →
      let y := u ++ pBits ++ cert ++ code
      y.length = witP.eval n ∧
      List.take uLen y = u ∧
      padWord B (List.take B (List.drop uLen y)) = pBits ∧
      List.take cLen (List.drop (uLen + B) y) = cert ∧
      List.drop (uLen + B + cLen) y = code := by
    intro u pBits cert code hu hp hc hcd
    refine ⟨by simp [hwitDef, hu, hp, hc, hcd], ?_, ?_, ?_, ?_⟩
    · simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · simp only [List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp [padWord, hp]
    · have h1 : (u ++ pBits).length = uLen + B := by simp [hu, hp]
      simp only [List.append_assoc]
      rw [← List.append_assoc u pBits, List.drop_append_of_le_length (by rw [h1]),
        List.drop_eq_nil_of_le (by rw [h1]), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · have h2 : (u ++ pBits ++ cert).length = uLen + B + cLen := by simp [hu, hp, hc, Nat.add_assoc]
      rw [List.drop_append_of_le_length (by rw [h2]), List.drop_eq_nil_of_le (by rw [h2]), List.nil_append]
  -- Helper: query length fits inside `N`
  have hQueryLeN : ∀ (wForm pBits iU prefFlat zBits cand : Word),
      wForm.length ≤ dMax → pBits.length = B → iU.length ≤ dMax →
      prefFlat.length ≤ dMax * B → zBits.length = B → cand.length = M →
      (lfknQuery [] wForm pBits iU prefFlat zBits cand).length ≤ N := by
    intro wForm pBits iU prefFlat zBits cand hwF hpB hiU hpf hzB hcd
    simp only [lfknQuery, pairWord_length, List.length_nil]; omega
  constructor
  · -- COMPLETENESS: `L x = true` => honest witness makes `V_ma` accept on ALL `2 ^ (dMax * B)` coins
    intro hLx
    rcases (hSpec x).mp hLx with ⟨u, huLen, huAll⟩
    have hLbadF : L_bad (pairWord x u) = false := by
      simp only [L_bad, fstWord_pairWord, sndWord_pairWord, decide_eq_false_iff_not]
      rintro ⟨v, hvLen, hvF⟩
      have hvT := huAll v hvLen
      rw [hvT] at hvF; cases hvF
    have hsatF : SATCertificate.satWord (fRed (pairWord x u)) = false := by rw [← hfSpec (pairWord x u), hLbadF]
    set wForm := fRed (pairWord x u); set D := wForm.length; have hDle : D ≤ dMax := hfRedBound u huLen
    rcases exists_lfkn_prime D with ⟨pVal, hpPrime, hpLo, hpHi⟩
    have : Fact (Nat.Prime pVal) := ⟨hpPrime⟩
    have hpLtB : pVal < 2 ^ B := by
      have hpow : 2 ^ (D + 7) < 2 ^ B := Nat.pow_lt_pow_right (by omega) (by omega); omega
    have hp3 : 3 ≤ pVal := by
      have : 64 ≤ 2 ^ (D + 6) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 6 ≤ D + 6 by omega)
        simpa using this
      omega
    have hDp : D < pVal := by
      have hpow : D < 2 ^ (D + 6) := Nat.lt_trans (Nat.lt_two_pow_self)
        (Nat.pow_lt_pow_right (by omega) (by omega))
      omega
    rcases prattCert_exists (B := B) (p := pVal) (by omega) hpPrime hpLtB with ⟨cert, hcertLen, hcertOk⟩
    rcases hCfam N (by omega) with ⟨C_N, hCNsz, hCNev⟩
    have hCNsz' : C_N.size ≤ S := by rw [hSDef]; exact hCNsz
    have hwCap : N + 2 + S ≤ 2 ^ w := by
      have := Nat.lt_two_pow_self (n := w); omega
    set pBits := wordOfNatLen B pVal; set code := encCircuit S w C_N
    have hpBitsLen : pBits.length = B := wordOfNatLen_length B pVal
    have hcodeLen : code.length = codeLen := by
      rw [encCircuit_length, hcodeLenDef]; ring
    have hcodeSpec : ∀ q : Word, q.length = N → evalCircuitRaw N S w code q = lfknPartialSumThresh q := by
      intro q hqLen; rw [evalCircuitRaw_encCircuit C_N hCNsz' (by omega) hwCap q, hCNev q hqLen]
    set y := u ++ pBits ++ cert ++ code
    rcases hsplitY u pBits cert code huLen hpBitsLen (by rw [hcertLen, hcLenDef]) hcodeLen with
      ⟨hyLen, hyU, hyP, hyCert, hyCode⟩
    refine ⟨y, hyLen, ?_⟩
    have hall : ∀ c : Fin (2 ^ (coinP.eval n)),
        V_ma (pairWord x (pairWord y (wordOfFin (coinP.eval n) c))) = true := by
      intro c; simp only [V_ma, lfknMaVerifier, fstWord_pairWord, sndWord_pairWord]
      change (if (!((fstWord (evalFormulaModW (fRed (pairWord x (List.take uLen y)))
          (padWord B (List.take B (List.drop uLen y))) [])).headD false)) = true then true
        else if (!(prattCertValid B (List.take cLen (List.drop (uLen + B) y))
            (padWord B (List.take B (List.drop uLen y))) &&
          ltBits (padWord B (List.replicate ((fRed (pairWord x (List.take uLen y))).length + 6) false ++ [true]))
            (padWord B (List.take B (List.drop uLen y))) &&
          leBits (padWord B (List.take B (List.drop uLen y)))
            (padWord B (List.replicate ((fRed (pairWord x (List.take uLen y))).length + 7) false ++ [true])))) = true
        then false
        else
          let st := lfknRunRounds N S w M B (fRed (pairWord x (List.take uLen y))).length
            (fstWord (sndWord (parseUnaryW (fRed (pairWord x (List.take uLen y)))))).length
            (List.drop (uLen + B + cLen) y) (fRed (pairWord x (List.take uLen y)))
            (padWord B (List.take B (List.drop uLen y))) (wordOfFin (coinP.eval n) c)
          let ev := evalFormulaModW (fRed (pairWord x (List.take uLen y)))
            (padWord B (List.take B (List.drop uLen y))) (sndWord (sndWord st))
          (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = true
      rw [hyU, hyP, hyCert, hyCode]
      change (if (!((fstWord (evalFormulaModW wForm pBits [])).headD false)) = true then true
        else if (!(prattCertValid B cert pBits &&
          ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
          leBits pBits (padWord B (List.replicate (D + 7) false ++ [true])))) = true then false
        else
          let st := lfknRunRounds N S w M B D (fstWord (sndWord (parseUnaryW wForm))).length
            code wForm pBits (wordOfFin (coinP.eval n) c)
          let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
          (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) = true
      clear_value dMax B M N S w cLen codeLen
      by_cases hval0 : (fstWord (evalFormulaModW wForm pBits [])).headD false = true
      · simp only [hval0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hpNat : natOfWord pBits = pVal := by rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hpLtB]
        have hloVal : natOfWord (padWord B (List.replicate (D + 6) false ++ [true])) = 2 ^ (D + 6) := by
          rw [natOfWord_padWord_eq (by simp; omega), natOfWord_append, natOfWord_replicate_false,
            List.length_replicate]; simp [natOfWord]
        have hhiVal : natOfWord (padWord B (List.replicate (D + 7) false ++ [true])) = 2 ^ (D + 7) := by
          rw [natOfWord_padWord_eq (by simp; omega), natOfWord_append, natOfWord_replicate_false,
            List.length_replicate]; simp [natOfWord]
        have hpOkT : (prattCertValid B cert pBits &&
            ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
            leBits pBits (padWord B (List.replicate (D + 7) false ++ [true]))) = true := by
          rw [hcertOk, ltBits_eq_decide (by rw [padWord_length, hpBitsLen]),
            leBits_eq_decide (by rw [hpBitsLen, padWord_length]), hloVal, hhiVal, hpNat]
          simp [hpLo, hpHi]
        simp only [hpOkT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases evalFormulaModW_valid_sound hval0 with ⟨v, f, hfEq⟩
        have hvEq : (fstWord (sndWord (parseUnaryW wForm))).length = v := by
          rw [hfEq, SATCertificate.encodeFormula, parseUnaryW_append, sndWord_pairWord,
            fstWord_pairWord, unaryWord_length]
        have hvLeD : v ≤ D := by
          have := parseUnaryW_cnt_le wForm; rwa [hvEq] at this
        have hDegLeD : arithDeg f ≤ D := by
          have h1 := arithDeg_le_encodeBody f
          have h2 : (SATCertificate.encodeBody f).length ≤ D := by
            have := congrArg List.length hfEq
            simp only [SATCertificate.encodeFormula, List.length_append] at this; omega
          omega
        have hunsat : ¬ Satisfiable f := by
          intro hsat
          rw [hfEq, SATCertificate.satWord_encodeFormula] at hsatF
          exact absurd ((sat_iff_satisfiable f).mpr hsat) (by rw [hsatF]; exact Bool.false_ne_true)
        rw [hvEq]
        exact lfkn_completeness_rounds (N := N) (S := S) (w := w) (M := M) (B := B)
          (D := D) (dMax := dMax) (pVal := pVal) (by omega) hp3 hDp hpLtB hpLo hDle hvLeD (by omega)
          f hDegLeD hunsat code wForm pBits hfEq rfl hcodeSpec hQueryLeN rfl (wordOfFin (coinP.eval n) c)
      · have hval0F : (fstWord (evalFormulaModW wForm pBits [])).headD false = false :=
          Bool.eq_false_iff.mpr hval0
        simp only [hval0F, Bool.not_false, ↓reduceIte]
    have haccEq : acceptCount (fun u c => V_ma (pairWord u (pairWord y c))) x (coinP.eval n) = 2 ^ (coinP.eval n) := by
      unfold acceptCount; simp [hall]
    rw [haccEq]; omega
  · -- SOUNDNESS: `L x = false` => for every `y`, `3 * acceptCount ≤ 2 ^ (dMax * B)`
    intro hLx y hyLen; set u := List.take uLen y
    set pBits := padWord B (List.take B (List.drop uLen y)); set cert := List.take cLen (List.drop (uLen + B) y)
    set code := List.drop (uLen + B + cLen) y
    have huLen : u.length = uLen := by rw [List.length_take]; omega
    have hpBitsLen : pBits.length = B := padWord_length B _
    have hLbadT : L_bad (pairWord x u) = true := by
      by_contra hF
      have hF' : L_bad (pairWord x u) = false := Bool.eq_false_iff.mpr hF
      have hallV : ∀ v : Word, v.length = m₂.eval n → V (pairWord x (pairWord u v)) = true := by
        intro v hvLen
        by_contra hvF
        have hvF' : V (pairWord x (pairWord u v)) = false := Bool.eq_false_iff.mpr hvF
        have hT : L_bad (pairWord x u) = true := by
          simp only [L_bad, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]; exact ⟨v, hvLen, hvF'⟩
        rw [hT] at hF'; cases hF'
      have hLxT : L x = true := (hSpec x).mpr ⟨u, huLen, hallV⟩
      rw [hLxT] at hLx; cases hLx
    set wForm := fRed (pairWord x u); set D := wForm.length; have hDle : D ≤ dMax := hfRedBound u huLen
    have hsatT : SATCertificate.satWord wForm = true := by rw [← hfSpec (pairWord x u), hLbadT]
    have hdecEx : ∃ (v : Nat) (f : Formula v), wForm = SATCertificate.encodeFormula f ∧ Satisfiable f := by
      unfold SATCertificate.satWord at hsatT
      cases hdec : SATCertificate.decodeFormula wForm with
      | none => simp [hdec] at hsatT
      | some p =>
          rcases p with ⟨v, f⟩
          simp only [hdec] at hsatT
          exact ⟨v, f, SATCertificate.decodeFormula_sound hdec, (sat_iff_satisfiable f).mp hsatT⟩
    rcases hdecEx with ⟨v, f, hfEq, hsat⟩
    have hvEq : (fstWord (sndWord (parseUnaryW wForm))).length = v := by
      rw [hfEq, SATCertificate.encodeFormula, parseUnaryW_append, sndWord_pairWord,
        fstWord_pairWord, unaryWord_length]
    have hvLeD : v ≤ D := by have := parseUnaryW_cnt_le wForm; rwa [hvEq] at this
    have hDegLeD : arithDeg f ≤ D := by
      have h1 := arithDeg_le_encodeBody f
      have h2 : (SATCertificate.encodeBody f).length ≤ D := by
        have := congrArg List.length hfEq
        simp only [SATCertificate.encodeFormula, List.length_append] at this; omega
      omega
    -- Check `valid0` and `pOk`
    by_cases hcond : (fstWord (evalFormulaModW wForm pBits [])).headD false = true ∧
        (prattCertValid B cert pBits &&
          ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
          leBits pBits (padWord B (List.replicate (D + 7) false ++ [true]))) = true
    · rcases hcond with ⟨hval0, hpOk⟩
      simp only [Bool.and_eq_true] at hpOk
      rcases hpOk with ⟨⟨hcertOk, hltLoB⟩, hleHiB⟩
      have hltLo := hltLoB; have hleHi := hleHiB; set pVal := natOfWord pBits
      have hpPrime : Nat.Prime pVal := prattCertValid_sound (by omega) (le_of_eq hpBitsLen) hcertOk
      have : Fact (Nat.Prime pVal) := ⟨hpPrime⟩
      have hloVal : natOfWord (padWord B (List.replicate (D + 6) false ++ [true])) = 2 ^ (D + 6) := by
        rw [natOfWord_padWord_eq (by simp; omega), natOfWord_append, natOfWord_replicate_false,
          List.length_replicate]; simp [natOfWord]
      have hhiVal : natOfWord (padWord B (List.replicate (D + 7) false ++ [true])) = 2 ^ (D + 7) := by
        rw [natOfWord_padWord_eq (by simp; omega), natOfWord_append, natOfWord_replicate_false,
          List.length_replicate]; simp [natOfWord]
      rw [ltBits_eq_decide (by rw [padWord_length, hpBitsLen]), hloVal, decide_eq_true_eq] at hltLo
      rw [leBits_eq_decide (by rw [hpBitsLen, padWord_length]), hhiVal, decide_eq_true_eq] at hleHi
      have hpLtB : pVal < 2 ^ B :=
        Nat.lt_of_le_of_lt hleHi (Nat.pow_lt_pow_right (by omega) (by omega))
      have hp3 : 3 ≤ pVal := by
        have : 64 ≤ 2 ^ (D + 6) := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 6 ≤ D + 6 by omega); simpa using this
        omega
      have hDp : D < pVal :=
        Nat.lt_trans (Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))) hltLo
      have hpBitsEq : pBits = wordOfNatLen B pVal := by
        have h := wordOfNatLen_natOfWord pBits; rw [hpBitsLen] at h; exact h.symm
      have h2vLtP : 2 ^ v < pVal :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : v ≤ D + 6)) hltLo
      have hinitNeq : (0 : ZMod pVal) ≠
          ∑ b : Fin (2 ^ v), arithEval f (lfknAssignStart (i := v - v)
            (fun j => (natOfWord (padWord B (sliceChunk [] B j.val)) : ZMod pVal))
            (Equiv.cast (by rw [show v - (v - v) = v by omega]) b)) := by
        intro h0
        rw [sum_lfknAssignStart_zero f _] at h0
        exact ((sharpSat_zmod_zero_iff h2vLtP f).mp h0.symm) hsat
      -- If `v = 0`, `D` could be `1`, still `1 ≤ D` holds because `wForm = unary v ++ body` has length `≥ 1`
      have hD1 : 1 ≤ D := by
        have := congrArg List.length hfEq
        simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length] at this
        omega
      -- Factor `Fin (2 ^ (dMax * B))` into active `(Fin v → Fin (2 ^ (D + 7)))` × unused bits
      have hvDmax : v ≤ dMax := le_trans hvLeD hDle
      have hBD : D + 7 ≤ B := by omega
      have hBsplit : (D + 7) + (B - (D + 7)) = B := by omega
      have hdSplit : v + (dMax - v) = dMax := by omega
      let eB : Fin (2 ^ B) ≃ Fin (2 ^ (D + 7)) × Fin (2 ^ (B - (D + 7))) :=
        (Equiv.cast (by rw [hBsplit])).trans (concatFinEquiv (D + 7) (B - (D + 7)))
      let eSplitFun := finSplitArrowEquiv v dMax (2 ^ B) hvDmax
      let eProd : (Fin v → Fin (2 ^ (D + 7)) × Fin (2 ^ (B - (D + 7)))) ≃
          (Fin v → Fin (2 ^ (D + 7))) × (Fin v → Fin (2 ^ (B - (D + 7)))) :=
        { toFun := fun g => (fun i => (g i).1, fun i => (g i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eFull : Fin (2 ^ (dMax * B)) ≃
          (Fin v → Fin (2 ^ (D + 7))) ×
          ((Fin v → Fin (2 ^ (B - (D + 7)))) × (Fin (dMax - v) → Fin (2 ^ B))) :=
        (tupleFinEquiv B dMax).trans
          (eSplitFun.trans
            ((Equiv.prodCongr
              ((Equiv.piCongrRight (fun _ => eB)).trans eProd)
              (Equiv.refl _)).trans
            (Equiv.prodAssoc _ _ _)))
      -- Match `lfknRunRounds` on `wordOfFin (dMax * B) c` with `lfknRunFrom` on `(eFull c).1`
      let accRed : (Fin v → Fin (2 ^ (D + 7))) → Bool := fun rs =>
        let st := lfknRunFrom N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) v 0
          (pairWord [true] (pairWord (wordOfNatLen B (0 : ZMod pVal).val) [])) rs
        let ev := evalFormulaModW (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) (sndWord (sndWord st))
        (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))
      have hrunMatch : ∀ c : Fin (2 ^ (dMax * B)),
          V_ma (pairWord x (pairWord y (wordOfFin (dMax * B) c))) = accRed (eFull c).1 := by
        intro c; simp only [V_ma, lfknMaVerifier, fstWord_pairWord, sndWord_pairWord]
        change (if (!((fstWord (evalFormulaModW wForm pBits [])).headD false)) = true then true
          else if (!(prattCertValid B cert pBits &&
            ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
            leBits pBits (padWord B (List.replicate (D + 7) false ++ [true])))) = true then false
          else
            let st := lfknRunRounds N S w M B D (fstWord (sndWord (parseUnaryW wForm))).length
              code wForm pBits (wordOfFin (dMax * B) c)
            let ev := evalFormulaModW wForm pBits (sndWord (sndWord st))
            (fstWord st).headD false && (fstWord ev).headD false && (sndWord ev == fstWord (sndWord st))) =
          accRed (eFull c).1
        clear_value dMax B M N S w cLen codeLen
        rw [hval0, hcertOk, hltLoB, hleHiB]
        simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hvEq, hfEq, hpBitsEq]
        have hchunk : ∀ i : Fin v,
            List.take (D + 7) (sliceChunk (wordOfFin (dMax * B) c) B i.val) =
              wordOfFin (D + 7) ((eFull c).1 i) := by
          intro i; have hsc := sliceChunk_wordOfFin_tupleFinEquiv B dMax c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hvDmax⟩
          rw [hsc]
          have heval : (eFull c).1 i = (eB (tupleFinEquiv B dMax c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hvDmax⟩)).1 := rfl
          rw [heval]
          have hsplit := wordOfFin_splitFin (D + 7) (B - (D + 7))
            (Equiv.cast (by rw [hBsplit]) (tupleFinEquiv B dMax c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hvDmax⟩))
          rw [wordOfFin_cast hBsplit.symm] at hsplit
          rw [hsplit, List.take_append_of_le_length (by rw [wordOfFin_length]),
            List.take_of_length_le (by rw [wordOfFin_length])]
          rfl
        have hfoldEq : ∀ (k : Nat) (hk : k ≤ v) (st : Word) (rs : Fin k → Fin (2 ^ (D + 7))),
            (∀ j : Fin k, rs j = (eFull c).1 ⟨v - k + j.val, by omega⟩) →
            ((List.range k).map (fun t => v - k + t)).foldl
              (lfknRoundStep N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal)
                (wordOfFin (dMax * B) c)) st =
            lfknRunFrom N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal) k (v - k) st rs := by
          intro k
          induction k with
          | zero => intro _ st _ _; rfl
          | succ k ihk =>
              intro hk st rs hrs
              rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map, Nat.add_zero]
              have hmapEq : (List.map ((fun t => v - (k + 1) + t) ∘ Nat.succ) (List.range k)) =
                  (List.range k).map (fun t => v - k + t) := by
                refine List.map_congr_left fun t _ => ?_; simp only [Function.comp_apply]; omega
              rw [hmapEq]
              have hstepEq : lfknRoundStep N S w M B D code (SATCertificate.encodeFormula f)
                  (wordOfNatLen B pVal) (wordOfFin (dMax * B) c) st (v - (k + 1)) =
                  lfknStepAt N S w M B D code (SATCertificate.encodeFormula f) (wordOfNatLen B pVal)
                    st (v - (k + 1)) (rs 0) := by
                simp only [lfknRoundStep, lfknStepAt]
                have h0 := hrs 0; simp only [Fin.val_zero, Nat.add_zero] at h0
                rw [h0, hchunk ⟨v - (k + 1), by omega⟩]
              rw [hstepEq, lfknRunFrom, show v - (k + 1) + 1 = v - k by omega]
              exact ihk (by omega) _ (fun j => rs j.succ) (fun j => by
                rw [hrs j.succ]; exact congrArg (eFull c).1 (Fin.ext (by dsimp; omega)))
        have hrun0 := hfoldEq v le_rfl
          (pairWord [true] (pairWord (List.replicate B false) [])) (eFull c).1
          (fun j => congrArg (eFull c).1 (Fin.ext (by simp)))
        have hmapId : (List.range v).map (fun t => v - v + t) = List.range v := by simp
        rw [hmapId] at hrun0
        have h0B : List.replicate B false = wordOfNatLen B (0 : ZMod pVal).val := by
          have h := wordOfNatLen_natOfWord (List.replicate B false)
          simpa [natOfWord_replicate_false, ZMod.val_zero] using h.symm
        unfold lfknRunRounds accRed; rw [hrun0, Nat.sub_self, h0B]
      have hcardEq : acceptCount (fun u c => V_ma (pairWord u (pairWord y c))) x (coinP.eval n) =
          (Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card *
            (2 ^ (v * (B - (D + 7))) * 2 ^ ((dMax - v) * B)) := by
        unfold acceptCount; rw [hcoinDef]
        simp only [hrunMatch]; rw [Finset.card_filter, ← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.card_filter, Nat.mul_comm, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm (B - (D + 7)) v, Nat.mul_comm B (dMax - v)]
      have hsound := lfkn_soundness_card (v := v) (N := N) (S := S) (w := w) (M := M) (B := B)
        (D := D) (pVal := pVal) (by omega) hp3 hDp hpLtB hltLo hD1 f hDegLeD code v le_rfl [] 0
        (by simp) hinitNeq
      have hsound' : (Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card ≤
          v * (2 * D) * (2 ^ (D + 7)) ^ (v - 1) := by
        simpa only [accRed, Nat.sub_self] using hsound
      rw [hcardEq, hcoinDef]
      clear_value dMax B M N S w cLen codeLen
      by_cases hv0 : v = 0
      · have hzero : (Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card = 0 :=
          Nat.eq_zero_of_le_zero (Nat.le_trans hsound' (by rw [hv0]; simp))
        rw [hzero]; simp
      · have hvPos : 1 ≤ v := by omega
        have h3bad : 3 * (v * (2 * D) * (2 ^ (D + 7)) ^ (v - 1)) ≤ (2 ^ (D + 7)) ^ v := by
          have h6 := lfkn_6D2_le_pow D
          have h1 : 3 * (v * (2 * D)) ≤ 6 * D ^ 2 := by
            calc 3 * (v * (2 * D)) = 6 * (v * D) := by ring
              _ ≤ 6 * (D * D) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right D hvLeD)
              _ = 6 * D ^ 2 := by ring
          have hpow : 2 ^ (D + 7) * (2 ^ (D + 7)) ^ (v - 1) = (2 ^ (D + 7)) ^ v := by
            rw [← Nat.pow_succ']; congr 1; omega
          calc 3 * (v * (2 * D) * (2 ^ (D + 7)) ^ (v - 1))
              = (3 * (v * (2 * D))) * (2 ^ (D + 7)) ^ (v - 1) := by ring
            _ ≤ 2 ^ (D + 7) * (2 ^ (D + 7)) ^ (v - 1) := Nat.mul_le_mul_right _ (Nat.le_trans h1 h6)
            _ = (2 ^ (D + 7)) ^ v := hpow
        have h3card : 3 * (Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card ≤
            (2 ^ (D + 7)) ^ v :=
          Nat.le_trans (Nat.mul_le_mul_left 3 hsound') h3bad
        have hpowEq : (2 ^ (D + 7)) ^ v * (2 ^ (v * (B - (D + 7))) * 2 ^ ((dMax - v) * B)) =
            2 ^ (dMax * B) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have h1 : (D + 7) * v + v * (B - (D + 7)) = v * B := by
            rw [Nat.mul_comm (D + 7), ← Nat.mul_add, Nat.add_sub_cancel' hBD]
          have h2 : v * B + (dMax - v) * B = dMax * B := by rw [← Nat.add_mul, Nat.add_sub_cancel' hvDmax]
          omega
        calc 3 * ((Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card *
              (2 ^ (v * (B - (D + 7))) * 2 ^ ((dMax - v) * B)))
            = (3 * (Finset.univ.filter fun rs : Fin v → Fin (2 ^ (D + 7)) => accRed rs = true).card) *
              (2 ^ (v * (B - (D + 7))) * 2 ^ ((dMax - v) * B)) := by ring
          _ ≤ (2 ^ (D + 7)) ^ v * (2 ^ (v * (B - (D + 7))) * 2 ^ ((dMax - v) * B)) :=
              Nat.mul_le_mul_right _ h3card
          _ = 2 ^ (dMax * B) := hpowEq
    · -- On valid `encodeFormula f`, `valid0 = true` unconditionally, so `pOk = false` and `V_ma` rejects all coins
      have hval0 : (fstWord (evalFormulaModW wForm pBits [])).headD false = true := by
        have hevValid : ∀ (f' : Formula v) (restToks stk : Word),
            ∃ val : Word,
              (List.range (formulaNodes f')).foldl (evalTokStep v B pBits [])
                (pairWord [true] (pairWord (formulaTokens f' restToks) stk)) =
              pairWord [true] (pairWord restToks (pairWord val stk)) := by
          intro f'
          induction f' with
          | falsum =>
              intro r s
              exact ⟨List.replicate B false, by
                simp [formulaNodes, formulaTokens, evalTokStep, fstWord_pairWord,
                  sndWord_pairWord, pairWord_ne_nil]⟩
          | var i =>
              intro r s
              refine ⟨modBits B (padWord B (sliceChunk [] B i.val)) pBits, ?_⟩
              simp only [formulaNodes, formulaTokens, List.range_one, List.foldl_cons, List.foldl_nil, evalTokStep,
                fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, pairWord_ne_nil, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte, unaryWord_length, i.isLt]
          | neg g ihg =>
              intro r s
              rw [show formulaNodes (.neg g) = formulaNodes g + 1 by simp [formulaNodes]; omega, evalTokStep_shift]
              rcases ihg (pairWord [false, true] r) s with ⟨val, hEq⟩
              rw [formulaTokens, hEq]
              refine ⟨modSubBits B (padWord B [true]) val pBits, ?_⟩
              simp only [List.range_one, List.foldl_cons, List.foldl_nil, evalTokStep,
                fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
                pairWord_ne_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          | conj g₁ g₂ ih₁ ih₂ =>
              intro r s
              rw [show formulaNodes (.conj g₁ g₂) = formulaNodes g₂ + (formulaNodes g₁ + 1) by
                  simp [formulaNodes]; omega, evalTokStep_shift, evalTokStep_shift]
              rcases ih₂ (formulaTokens g₁ (pairWord [true, false] r)) s with ⟨v₂, h₂⟩
              rcases ih₁ (pairWord [true, false] r) (pairWord v₂ s) with ⟨v₁, h₁⟩
              rw [formulaTokens, h₂, h₁]
              refine ⟨modMulBits B v₁ v₂ pBits, ?_⟩
              simp only [List.range_one, List.foldl_cons, List.foldl_nil, evalTokStep,
                fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true,
                pairWord_ne_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hle := formulaNodes_le_encodeBody f
        have hsp : (SATCertificate.encodeBody f).length =
            formulaNodes f + ((SATCertificate.encodeBody f).length - formulaNodes f) := by omega
        rcases hevValid f [] [] with ⟨val, hvalEq⟩
        rw [hfEq]; unfold evalFormulaModW
        simp only [SATCertificate.encodeFormula, hpBitsLen, parseUnaryW_append, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, unaryWord_length, tokenizeBodyW_encodeBody]
        rw [hsp, evalTokStep_shift, hvalEq, evalTokStep_idle v B pBits [] _ true [] _ (by simp)]
        simp [fstWord_pairWord, sndWord_pairWord, pairWord_ne_nil]
      have hpOkF : (prattCertValid B cert pBits &&
          ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
          leBits pBits (padWord B (List.replicate (D + 7) false ++ [true]))) = false :=
        Bool.eq_false_iff.mpr fun hT => hcond ⟨hval0, hT⟩
      have hnone : ∀ c : Fin (2 ^ (coinP.eval n)),
          V_ma (pairWord x (pairWord y (wordOfFin (coinP.eval n) c))) = false := by
        intro c; simp only [V_ma, lfknMaVerifier, fstWord_pairWord, sndWord_pairWord]
        change (if (!((fstWord (evalFormulaModW wForm pBits [])).headD false)) = true then true
          else if (!(prattCertValid B cert pBits &&
            ltBits (padWord B (List.replicate (D + 6) false ++ [true])) pBits &&
            leBits pBits (padWord B (List.replicate (D + 7) false ++ [true])))) = true then false
          else _) = false
        rw [hval0, hpOkF]; rfl
      unfold acceptCount; simp [hnone]

/-! ## Section 5: Main Theorem (`PP ⊄ SIZE(n^k)`) & Structural Collapse Corollaries -/

/-- **Flagship Theorem 4 (Vinodchandran 2005, `doi:10.1016/j.tcs.2005.07.032`)**: unconditionally,
for every fixed constant `k ≥ 1`, there exists a language `L ∈ PP` not computable by Boolean
circuits of size `n ^ k` (`PP ⊄ SIZE(n^k)`). -/
theorem vinodchandran2005_pp_not_in_size_nk (k : Nat) (hk : 1 ≤ k) :
    ∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L := by
  by_contra hAll
  push Not at hAll
  have hPP_ppoly : ∀ L : Lang, InPP L → InPPoly L :=
    fun L hL => inSize_pow_implies_inPPoly (hAll L hL)
  have hNP_ppoly : ∀ L : Lang, InNP L → InPPoly L :=
    fun L hL => hPP_ppoly L (vino05_np_subset_pp hL)
  have hSig3 : InSigma3 (kannanDiagLang k) := kannanDiagLang_inSigma3 k hk
  have hSig2 : InSigma2 (kannanDiagLang k) := vino05_karp_lipton_sigma3_to_sigma2 hNP_ppoly hSig3
  have hMA : InMA (kannanDiagLang k) := vino05_pp_in_ppoly_implies_sigma2_in_ma hPP_ppoly hSig2
  have hPP : InPP (kannanDiagLang k) := vino05_ma_subset_pp hMA
  exact kannanDiagLang_not_inSize k hk (hAll (kannanDiagLang k) hPP)

/-- **Flagship Theorem 5a (Structural Win-Win Collapse)**: if `PP ⊆ P/poly`, then `Σ₂^P`, `Σ₃^P`,
and `Σ₄^P` all collapse into `MA` (and hence into `PP`). -/
theorem vino05_pp_in_ppoly_collapses_ph_to_ma
    (hPP : ∀ L : Lang, InPP L → InPPoly L) :
    (∀ L : Lang, InSigma2 L → InMA L) ∧
    (∀ L : Lang, InSigma3 L → InMA L) ∧
    (∀ L : Lang, InSigma4 L → InMA L) ∧
    (∀ L : Lang, InSigma4 L → InPP L) := by
  have hNP : ∀ L : Lang, InNP L → InPPoly L := fun L hL => hPP L (vino05_np_subset_pp hL)
  refine ⟨fun L h => vino05_pp_in_ppoly_implies_sigma2_in_ma hPP h,
    fun L h => vino05_pp_in_ppoly_implies_sigma2_in_ma hPP (vino05_karp_lipton_sigma3_to_sigma2 hNP h),
    fun L h => vino05_pp_in_ppoly_implies_sigma2_in_ma hPP (vino05_karp_lipton_sigma4_to_sigma2 hNP h),
    fun L h => vino05_ma_subset_pp
      (vino05_pp_in_ppoly_implies_sigma2_in_ma hPP (vino05_karp_lipton_sigma4_to_sigma2 hNP h))⟩

/-- **Flagship Theorem 5b (`MA`/`Σ₂^P` Collapse Summary)**: unconditional `MA ⊆ PP` paired with
the conditional collapse `PP ⊆ P/poly → Σ₂^P ⊆ MA ⊆ PP` and the unconditional `PP ⊄ SIZE(n^k)`
fixed-polynomial circuit lower bound. -/
theorem vino05_ma_and_sigma2_collapse_summary :
    (∀ L : Lang, InMA L → InPP L) ∧
    ((∀ L : Lang, InPP L → InPPoly L) → ∀ L : Lang, InSigma2 L → InMA L) ∧
    (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L) :=
  ⟨fun _ h => vino05_ma_subset_pp h,
   fun hPP _ h => vino05_pp_in_ppoly_implies_sigma2_in_ma hPP h,
   fun k hk => vinodchandran2005_pp_not_in_size_nk k hk⟩

/-! ## Section 6: Fixed-vs-Arbitrary Polynomial Sharpness & Kernel-Checked Witnesses -/

/-- **Flagship Theorem 6a (`kannanDiagLang k ∈ P/poly`)**: for every `k ≥ 1`, Kannan's fixed-`k`
diagonalizer has polynomial-size circuits of exponent `2 * k + 10` (specifically `O(2^(kannanM k n))`). -/
theorem kannanDiagLang_inPPoly (k : Nat) (hk : 1 ≤ k) : InPPoly (kannanDiagLang k) := by
  refine ⟨2 * k + 10, kannanThreshold k, fun n hn => ?_⟩
  have hpar := kannan_params_ok hk hn
  let C := circuitOfTT n (kannanM k n) hpar.1 (firstHardTT k n)
  refine ⟨C, ?_, fun x hx => ?_⟩
  · have hsz := circuitOfTT_size n (kannanM k n) hpar.1 (firstHardTT k n)
    have hT := (kannanT_bounds k n).2
    simp only [kannanT] at hT
    have hpow2 : 64 * 2 ^ (k + 2) ≤ (n + 2) ^ (k + 8) := by
      have h2le : 2 ≤ n + 2 := by omega
      have h6 : 64 ≤ (n + 2) ^ 6 := by
        have := Nat.pow_le_pow_left h2le 6; simpa using this
      have hk2 : 2 ^ (k + 2) ≤ (n + 2) ^ (k + 2) := Nat.pow_le_pow_left h2le (k + 2)
      calc 64 * 2 ^ (k + 2) ≤ (n + 2) ^ 6 * (n + 2) ^ (k + 2) := Nat.mul_le_mul h6 hk2
        _ = (n + 2) ^ (k + 8) := by rw [← Nat.pow_add]; congr 1; omega
    calc C.size ≤ 4 * 2 ^ kannanM k n := hsz
      _ ≤ 4 * (16 * 2 ^ (k + 2) * (n + 2) ^ (k + 2)) := Nat.mul_le_mul_left 4 hT
      _ = (64 * 2 ^ (k + 2)) * (n + 2) ^ (k + 2) := by ring
      _ ≤ (n + 2) ^ (k + 8) * (n + 2) ^ (k + 2) := Nat.mul_le_mul_right _ hpow2
      _ = (n + 2) ^ (2 * k + 10) := by rw [← Nat.pow_add]; congr 1; omega
  · rw [circuitOfTT_eval n (kannanM k n) hpar.1 (firstHardTT k n) x hx]
    unfold kannanDiagLang; rw [hx]; simp [hn]

/-- **Flagship Theorem 6b (Fixed-vs-Arbitrary Polynomial Sharpness)**: for every fixed `k ≥ 1`,
`kannanDiagLang k` lies in `P/poly \ SIZE(n^k)` while `PP ⊄ SIZE(n^k)` holds unconditionally;
this isolates why the witness language depends on `k` and why `PP ⊄ P/poly` remains open. -/
theorem vino05_fixed_vs_arbitrary_poly_sharpness (k : Nat) (hk : 1 ≤ k) :
    (InPPoly (kannanDiagLang k) ∧ ¬ InSize (fun n => n ^ k) (kannanDiagLang k)) ∧
    (∃ L : Lang, InPP L ∧ ¬ InSize (fun n => n ^ k) L) :=
  ⟨⟨kannanDiagLang_inPPoly k hk, kannanDiagLang_not_inSize k hk⟩,
   vinodchandran2005_pp_not_in_size_nk k hk⟩

/-- Kernel-checked `decide` witness 1 (`MA → PP` exact threshold-offset counting on `w = 2`,
`r' = 4`, `2 ^ 4 = 16` coins): offset `2^6 - 2^3 = 56`, yes-branch `≥ 56 + 13 = 69 > 64`,
no-branch `≤ 56 + 4 = 60 < 64`. -/
theorem ma_to_pp_threshold_witness_w2_r4 :
    let w := 2; let r' := 4; let offset := 2 ^ (w + r') - 2 ^ (r' - 1)
    offset = 56 ∧ offset + 13 > 2 ^ (w + r') ∧ offset + 2 ^ w * 1 < 2 ^ (w + r') := by
  decide

/-- Kernel-checked `decide` witness 2 (2-variable LFKN sum-check over `ZMod 11` for
`f(x₀, x₁) = x₀ · (1 - x₁)`): `#SAT(f) = 1`, `g₀(0) + g₀(1) = 0 + 1 = 1`, and at challenge
`r₀ = 3`, `g₀(3) = 3 = g₁(0) + g₁(1) = 3 + 0 (mod 11)`. -/
theorem lfkn_zmod11_sumcheck_witness :
    let f : ZMod 11 → ZMod 11 → ZMod 11 := fun x₀ x₁ => x₀ * (1 - x₁)
    let g₀ : ZMod 11 → ZMod 11 := fun x => f x 0 + f x 1
    g₀ 0 + g₀ 1 = 1 ∧ g₀ 3 = f 3 0 + f 3 1 := by
  decide

/-- Kernel-checked `decide` witness 3 (Shannon circuit-counting inequality at `m = 4, S = 1`):
`(1 + 4 + 2) ^ (2 * 1 + 2) = 2401 < 65536 = 2 ^ (2 ^ 4)`. -/
theorem shannon_m4_S1_witness :
    (1 + 4 + 2) ^ (2 * 1 + 2) < 2 ^ (2 ^ 4) := by
  decide

end PNP.Vino05PPFixedPolyLBAndSharpnessTheorem
